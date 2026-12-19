"""Authenticate and extract an already downloaded GitHub artifact archive."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import sys
import zipfile

archive_path = Path(sys.argv[1])
metadata_path = Path(sys.argv[2])
metadata = json.loads(metadata_path.read_text())
raw = archive_path.read_bytes()
digest = hashlib.sha256(raw).hexdigest()
assert metadata['digest'] == 'sha256:' + digest, 'Artifact digest mismatch'
assert metadata['size_in_bytes'] == len(raw), 'Artifact size mismatch'
assert metadata['workflow_run']['head_sha'] == 'cf1a277b67c791970108a5e9e37e7e857b26b2bb'
assert not metadata['expired']
target = archive_path.with_suffix('')
target.mkdir(exist_ok=True)
members = []
seen = set()
with zipfile.ZipFile(archive_path) as archive:
    assert sum(x.file_size for x in archive.infolist()) < 1024**3
    for info in archive.infolist():
        path = PurePosixPath(info.filename)
        assert not path.is_absolute() and '..' not in path.parts
        assert '\\' not in info.filename and ':' not in info.filename
        assert stat.S_IFMT(info.external_attr >> 16) != stat.S_IFLNK
        assert info.filename not in seen, 'Duplicate ZIP member'
        seen.add(info.filename)
        if info.is_dir():
            continue
        body = archive.read(info)
        destination = target / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            assert destination.is_file() and not destination.is_symlink()
            assert destination.read_bytes() == body
        else:
            destination.write_bytes(body)
        members.append({'path': info.filename, 'bytes': len(body),
                        'sha256': hashlib.sha256(body).hexdigest()})
manifest = {'schema': 1, 'artifact': metadata, 'zip_sha256': digest,
            'zip_bytes': len(raw), 'extracted_members': members}
archive_path.with_suffix('.manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'archive': str(archive_path), 'sha256': digest,
                  'members': len(members), 'extracted_bytes': sum(x['bytes'] for x in members),
                  'json_files': [x['path'] for x in members if x['path'].endswith('.json')]}, indent=2))

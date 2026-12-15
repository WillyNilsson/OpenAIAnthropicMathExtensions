#!/usr/bin/env python3
"""Acquire the primary source for private analysis; verify every original archive.

No third-party source is included in our research deliverables. The authors have
not supplied a licence. This script obtains the files from their public source.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tarfile
import time
import urllib.request

BASE = 'https://math.mit.edu/~drew/alpoge-anon-claude/'

def get(url):
    with urllib.request.urlopen(url, timeout=90) as r:
        return r.read()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--cache', type=Path, default=Path('/tmp/alpoge_primary_cache'))
    p.add_argument('--out', type=Path, default=Path(__file__).resolve().parents[1] / 'data')
    args = p.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    args.out.mkdir(parents=True, exist_ok=True)
    manifest = get(BASE + 'source/tarballs.sha256').decode()
    (args.out / 'tarballs.sha256').write_text(manifest)
    expected = [(line.split()[1], line.split()[0]) for line in manifest.splitlines() if line.strip()]

    def download(item):
        name, digest = item
        dest = args.cache / name
        if dest.exists() and hashlib.file_digest(dest.open('rb'), 'sha256').hexdigest() == digest:
            return name, digest, dest.stat().st_size
        h = hashlib.sha256()
        part = dest.with_suffix('.partial')
        with urllib.request.urlopen(BASE + 'source/' + name, timeout=90) as r, part.open('wb') as f:
            while b := r.read(1024 * 1024):
                h.update(b)
                f.write(b)
        if h.hexdigest() != digest:
            part.unlink()
            raise RuntimeError('SHA-256 mismatch: ' + name)
        os.replace(part, dest)
        print('verified', name, dest.stat().st_size, flush=True)
        return name, digest, dest.stat().st_size

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        verified = list(pool.map(download, expected))
    file_records = []
    for name, digest, size in verified:
        with tarfile.open(args.cache / name, 'r:gz') as tf:
            for m in tf:
                path = PurePosixPath(m.name)
                if path.is_absolute() or '..' in path.parts or path.parts[0] != 'Arithmetic':
                    raise ValueError('Unsafe archive member ' + m.name)
                if m.isdir():
                    continue
                if not m.isfile():
                    raise ValueError('Non-regular archive member ' + m.name)
                dest = args.cache / str(path)
                dest.parent.mkdir(parents=True, exist_ok=True)
                b = tf.extractfile(m).read()
                if dest.exists() and dest.read_bytes() != b:
                    raise RuntimeError('Conflicting file ' + m.name)
                dest.write_bytes(b)
                file_records.append({'path': m.name, 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'archive': name})
        print('extracted', name, flush=True)
    (args.out / 'acquisition.json').write_text(json.dumps({
        'source': BASE + 'source/index.html', 'retrieved_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        'archives': [{'name':n,'sha256':h,'bytes':s} for n,h,s in verified],
        'files': len(file_records), 'expanded_bytes':sum(r['bytes'] for r in file_records),
        'rights':'No licence found in mirror README; inspect original archive before redistribution. Source is excluded from our package.'
    }, indent=2))
    import gzip
    with gzip.open(args.out / 'file_manifest.jsonl.gz', 'wt') as f:
        for r in file_records:
            f.write(json.dumps(r, separators=(',',':')) + '\n')
    print('complete', len(file_records), sum(r['bytes'] for r in file_records), flush=True)

if __name__ == '__main__':
    main()

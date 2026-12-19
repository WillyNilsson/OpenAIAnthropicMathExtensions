#!/usr/bin/env python3
"""Authenticate a completed local four-laboratory run and retain its evidence.

Inputs are read-only. The output must be new/empty and receives verbatim
JSON/TXT/log copies plus a separate derived source-binding.json. No compiler,
dependency installer, or cache fetch is run. Counts come from frozen imports
and actual logs, never from a hardcoded expected theorem count.

The adjacent bind_four_lab_hosted_evidence.py supplies only shared frozen-Git
and hashing utilities; its exact approved bytes are pinned and recorded.
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys


SUPPORT_PATH = Path(__file__).resolve().with_name("bind_four_lab_hosted_evidence.py")
SUPPORT_SHA256 = "f268b848e6a5e951b6ebdd54f3fa58b4fa7efe14c9ef339b72ed77e775792937"
if hashlib.sha256(SUPPORT_PATH.read_bytes()).hexdigest() != SUPPORT_SHA256:
    raise SystemExit("The approved adjacent evidence utility differs from its pinned SHA-256")
spec = importlib.util.spec_from_file_location("four_lab_evidence_utilities", SUPPORT_PATH)
common = importlib.util.module_from_spec(spec)
spec.loader.exec_module(common)
require, file_sha, digest = common.require, common.file_sha, common.digest
ALLOWED_AXIOMS = common.ALLOWED_AXIOMS


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def timestamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def main_receipt_checkpoints(main, original_bytes):
    """Authenticate raw/main overlap using exact canonical verifier checkpoints.

    The frozen verifier writes a running receipt after the final source stage,
    then after fresh replay, and finally writes the passed receipt. The raw
    runner may legitimately observe either running checkpoint. Reconstructed
    bytes are not represented as newly retained original observations.
    """
    before_fresh = copy.deepcopy(main)
    before_fresh["result"] = "running"
    before_fresh["stages"] = before_fresh["stages"][:-1]
    for name in ["finished_utc", "theorems_sha256", "exported_theorems", "inspected_declarations"]:
        before_fresh.pop(name, None)
    after_fresh = copy.deepcopy(main)
    after_fresh["result"] = "running"
    for name in ["finished_utc", "theorems_sha256"]:
        after_fresh.pop(name, None)
    return [
        {"status": "running", "checkpoint": "after_all_strict_project_stages_before_fresh_replay",
         "sha256": digest(json_bytes(before_fresh)), "reconstructed_from_final_receipt": True},
        {"status": "running", "checkpoint": "after_fresh_replay_before_final_guards",
         "sha256": digest(json_bytes(after_fresh)), "reconstructed_from_final_receipt": True},
        {"status": "passed", "checkpoint": "retained_final_passed_receipt",
         "sha256": digest(original_bytes), "reconstructed_from_final_receipt": False},
    ]


def collect(args):
    require(sys.flags.optimize == 0, "Run normal Python, without -O or PYTHONOPTIMIZE")
    root = args.repo.resolve()
    packet = args.packet
    common.relative_path(packet)
    source = common.full_oid(args.source_commit)
    main_dir, raw_dir, out = args.main_build.resolve(), args.raw_build.resolve(), args.output.resolve()
    require(not out.exists() or not any(out.iterdir()), "Output directory must be new or empty")
    require(not out.is_relative_to(main_dir) and not out.is_relative_to(raw_dir),
            "Output cannot be inside either original verification build")
    require(main_dir.is_dir() and raw_dir.is_dir(), "Both original build directories are required")
    script_path = Path(__file__).resolve()
    guards = {script_path: file_sha(script_path), SUPPORT_PATH: SUPPORT_SHA256}

    def read(path):
        path = Path(path)
        require(path.is_file(), f"Missing evidence input: {path}")
        data = path.read_bytes()
        h = digest(data)
        require(path not in guards or guards[path] == h, f"Input changed during collection: {path}")
        guards[path] = h
        return data

    def check_hash(path, expected, regular=False):
        path = Path(path)
        if regular:
            require(path.is_file() and not path.is_symlink(), f"Expected original regular artifact: {path}")
        common.sha256_value(expected)
        require(file_sha(path) == expected, f"Recorded artifact/hash mismatch: {path}")
        require(path not in guards or guards[path] == expected, f"Input changed: {path}")
        guards[path] = expected

    main_bytes = read(main_dir / "verification.json")
    raw_bytes = read(raw_dir / "verification.json")
    hm, hr = json.loads(main_bytes), json.loads(raw_bytes)
    require(hm["result"] == hr["result"] == "passed", "Both actual final receipts must have passed")
    stem = packet.rsplit("/", 1)[-1]
    require(hm["schema"] == stem + "-verification-v1" and
            hr["schema"] == stem + "-raw-axiom-audit-v1", "Wrong verification receipt schema")
    require(hm["checkout_base"] == hr["proof_source_commit"] == hr["main_checkout_base"] == source,
            "Source commit differs from the actual main/raw run")
    require(Path(hr["main_receipt"]).resolve() == main_dir / "verification.json",
            "Raw audit refers to a different original main receipt")
    require(hr["exit_code"] == 0 and hr["python_optimize"] == 0,
            "Raw audit did not pass with normal Python execution")
    checkpoints = main_receipt_checkpoints(hm, main_bytes)
    temporal = {}
    for when in ["before", "after"]:
        matches = [c for c in checkpoints if c["sha256"] == hr["main_receipt_sha256_" + when]
                   and c["status"] == hr["main_result_" + when]]
        require(len(matches) == 1, f"Cannot authenticate the main-receipt checkpoint observed by raw audit: {when}")
        temporal[when] = matches[0]

    git = common.FrozenGit(root)
    tree = git.git("rev-parse", source + "^{tree}").decode().strip()
    git.commit(source, tree)
    constants = common.frozen_constants(git.read(source, packet + "/verify.py"))
    audit = constants["AUDIT"]
    modules, mathlib_roots = git.closure(source, packet, audit)
    scientific = [r for r in hm["inputs"] if "module" in r]
    configs = [r for r in hm["inputs"] if "module" not in r]
    require(len({r['path'] for r in hm['inputs']}) == len(hm['inputs']), "Duplicate main input paths")
    expected_scientific = {"Extensions." + n: p for n, p in modules.items()}
    require(len(scientific) == len(modules) and
            {r['module']: r['path'] for r in scientific} == expected_scientific,
            "Recorded sources differ from the exact frozen import closure")
    config_paths = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", packet + "/verify.py", packet + "/UPSTREAM.json"}
    require(len(configs) == len(config_paths) and {r['path'] for r in configs} == config_paths,
            "Missing or extra main configuration input")
    supplemental = hr["supplemental_inputs"]
    supplemental_paths = {packet + "/verification-extra/RawAxiomAudit.lean",
                          packet + "/verification-extra/run_raw_audit.py", ".github/workflows/" + stem + ".yml"}
    require(len(supplemental) == 3 and {r['path'] for r in supplemental} == supplemental_paths,
            "Wrong supplemental checker/workflow input set")
    require(hr["proof_inputs"] == scientific and hr["main_configuration_inputs"] == configs,
            "Raw audit inputs differ from the actual main inputs")
    bindings = []
    for row in hm["inputs"] + supplemental:
        common.relative_path(row['path'])
        original = root / row['path']
        data = read(original)
        require(data == git.read(source, row['path']) and digest(data) == row['sha256'] and
                git.blob(data) == row['git_blob'], f"Input differs from frozen source: {row['path']}")
        bindings.append(dict(row, matches_frozen_source=True))
        if "module" in row:
            snap = main_dir / "source/Extensions" / (row['module'].removeprefix("Extensions.") + ".lean")
            require(not snap.is_symlink() and read(snap) == data, f"Checked source snapshot differs: {row['module']}")
    raw_source = packet + "/verification-extra/RawAxiomAudit.lean"
    raw_runner = packet + "/verification-extra/run_raw_audit.py"
    require(hr["raw_audit_sha256"] == digest(git.read(source, raw_source)) and
            hr["runner_sha256"] == digest(git.read(source, raw_runner)), "Raw checker/runner digest mismatch")
    require(read(raw_dir / "source/RawAxiomAudit.lean") == git.read(source, raw_source),
            "Raw source snapshot differs from frozen source")

    upstream = json.loads(git.read(source, packet + "/UPSTREAM.json"))['sources']
    require(hm['upstream_sources'] == upstream, "Recorded upstream rows differ from frozen manifest")
    require(len({r['module'] for r in upstream}) == len({r['path'] for r in upstream}) == len(upstream),
            "Duplicate upstream source rows")
    inherited = {n: p for n, p in expected_scientific.items() if not p.startswith(packet + "/Extensions/")}
    require(inherited == {r['module']: r['path'] for r in upstream}, "Inherited source/pin closure mismatch")
    require(hm['inherited_pin_check'] == {'inherited_source_count':len(inherited), 'unique_pin_count':len(upstream),
            'exact_module_and_path_match':True, 'modules':sorted(inherited)}, "Invalid recorded inherited pin check")
    for row in upstream:
        data = git.read(row['source_commit'], row['source_path'])
        require(data == git.read(source, row['path']) and digest(data) == row['sha256'] and
                git.blob(data) == row['git_blob'], f"Invalid exact upstream provenance: {row['module']}")
    require(hm['mathlib_roots'] == mathlib_roots, "Direct Mathlib root mismatch")

    manifest = json.loads(git.read(source, 'lake-manifest.json'))['packages']
    require(len(hm['dependencies']) == len(manifest), "Wrong dependency count")
    present = []
    for actual, locked in zip(hm['dependencies'], manifest):
        require(actual['name'] == locked['name'] and actual['actual'] == actual['expected'] == locked['rev'] and
                actual['tracked_sources_clean'] is True and type(actual['compiled_import_directory_present']) is bool,
                f"Wrong locked dependency record: {locked['name']}")
        if actual['compiled_import_directory_present']: present.append(actual)
    require(next(p['rev'] for p in manifest if p['name'] == 'mathlib') == constants['MATHLIB_COMMIT'],
            "Mathlib differs from checker pin")
    require(hm['lean_path'][0] == str(main_dir / 'lean') and len(hm['lean_path']) == len(present)+1,
            "Main Lean search path is not the original isolated build")
    candidates = set()
    for value, dep in zip(hm['lean_path'][1:], present):
        path = Path(value)
        require(path.is_absolute() and path.parts[-5:] == (dep['name'],'.lake','build','lib','lean') and path.is_dir(),
                f"Unexpected or missing compiled dependency path: {value}")
        candidates.add(path.parents[4])
    require(len(candidates) == 1, "Cannot identify the original common dependency root")
    deps = args.deps_root.resolve() if args.deps_root else next(iter(candidates)).resolve()
    require({p.resolve() for p in candidates} == {deps}, "Supplied dependency root differs from original import paths")

    def check_dependencies():
        result=[]
        for row in hm['dependencies']:
            path=deps/row['name']
            actual=subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()
            dirty=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=path,text=True).strip()
            require(actual == row['expected'] and not dirty, f"Dependency changed after replay: {row['name']}")
            result.append({'name':row['name'],'path':str(path),'revision':actual,'tracked_sources_clean_after_replay':True})
        return result
    dependency_after=check_dependencies()
    require(hr['dependencies'] == hm['dependencies'] and hr['lean_path'] == hm['lean_path'] and
            hr['toolchain'] == hm['toolchain'], "Main/raw dependency or toolchain snapshots differ")
    require(git.read(source,'lean-toolchain').decode().strip() == 'leanprover/lean4:v'+constants['LEAN_VERSION'] and
            'version '+constants['LEAN_VERSION'] in hm['toolchain'] and constants['LEAN_COMMIT'][:12] in hm['toolchain'],
            "Recorded Lean version differs from the frozen toolchain")
    require(read(main_dir/'toolchain.txt') == (hm['toolchain']+'\n').encode() and hm['lean_num_threads'] == 1,
            "Toolchain text or replay thread configuration differs")

    stages=hm['stages']
    require([s['name'] for s in stages] == [*modules,'fresh-kernel'], "Missing/duplicate/out-of-order strict stages")
    main_logs=set()
    for stage in stages:
        require(stage['exit_code'] == 0 and isinstance(stage['seconds'],(int,float)) and stage['seconds'] >= 0,
                f"Unsuccessful actual stage: {stage['name']}")
        name=stage['name']
        require(stage['log'] == name+'.log', "Unexpected stage log name")
        main_logs.add(stage['log'])
        require(digest(read(main_dir/stage['log'])) == stage['log_sha256'], f"Changed stage log: {name}")
        command=['leanchecker','--fresh','-v','Extensions.'+audit] if name=='fresh-kernel' else [
            'lean','-DautoImplicit=false','-DwarningAsError=true','-R',str(main_dir/'source'),'-o',
            str(main_dir/'lean/Extensions'/(name+'.olean')),str(main_dir/'source/Extensions'/(name+'.lean'))]
        require(stage['command'] == command, f"Unexpected checking command: {name}")
    require('replaying Extensions.'+audit+' with --fresh' in read(main_dir/'fresh-kernel.log').decode(),
            "Actual fresh replay marker is missing")
    lines=read(main_dir/(audit+'.log')).decode().splitlines()
    rows=[json.loads(s[6:]) for s in lines if s.startswith('AUDIT ')]
    totals=[int(s[6:]) for s in lines if re.fullmatch(r'TOTAL \d+',s)]
    inspected=[int(s[10:]) for s in lines if re.fullmatch(r'INSPECTED \d+',s)]
    audited=[s[7:] for s in lines if s.startswith('MODULE ')]
    expected_audited={'Extensions.'+n for n in modules if n!=audit}
    require(len(audited)==len(expected_audited) and set(audited)==expected_audited, "Wrong actual main audit module set")
    require(rows and totals==[len(rows)] and len({r['name'] for r in rows})==len(rows), "Invalid theorem audit counts")
    require(inspected==[hm['inspected_declarations']] and inspected[0]>=len(rows), "Invalid inspected declaration count")
    require(all(set(r['axioms'])<=ALLOWED_AXIOMS and r['module'] in expected_audited and
                isinstance(r['statement'],str) and r['statement'] for r in rows), "Invalid theorem statement/axiom record")
    theorem_bytes=read(main_dir/'theorems.json')
    require(json.loads(theorem_bytes)==rows and hm['exported_theorems']==len(rows) and
            hm['theorems_sha256']==digest(theorem_bytes), "Retained theorem rows differ from the actual audit")
    require({p.name for p in main_dir.glob('*.log')}==main_logs, "Unbound extra/missing main log")

    raw_log=read(raw_dir/'RawAxiomAudit.log')
    require(digest(raw_log)==hr['log_sha256'], "Raw audit log digest mismatch")
    require(hr['command']==['lean','-DautoImplicit=false','-DwarningAsError=true','-R',str(raw_dir/'source'),
                           '-o',str(raw_dir/'RawAxiomAudit.olean'),str(raw_dir/'source/RawAxiomAudit.lean')],
            "Raw audit command does not use the strict isolated source snapshot")
    raw_lines=raw_log.decode().splitlines()
    roots=[json.loads(s[10:]) for s in raw_lines if s.startswith('RAW_ROOTS ')]
    summaries=[json.loads(s[12:]) for s in raw_lines if s.startswith('RAW_SUMMARY ')]
    require(len(summaries)==1 and summaries[0]==hr['summary'], "Raw summary differs from the actual log")
    summary=summaries[0]
    require(len(roots)==len(modules) and {r['module'] for r in roots}==set(expected_scientific)==set(summary['modules'])
            and len(summary['modules'])==len(modules), "Raw module roots differ from frozen closure")
    names={n for row in roots for n in row['names']}
    require(summary['root_declarations']==len(names)>0 and summary['reachable_declarations']>=len(names),
            "Invalid raw traversal counts")
    require(set(summary['reachable_axioms'])<=ALLOWED_AXIOMS and raw_lines.count('RAW_AXIOM_AUDIT_PASSED')==1,
            "Raw audit did not complete with permitted axioms")
    require({p.name for p in raw_dir.glob('*.log')}=={'RawAxiomAudit.log'}, "Unbound extra/missing raw log")
    require(read(main_dir/'SUCCESS.txt') ==
            b'Strict source rebuild, environment axiom audit and full-closure fresh kernel replay passed.\n',
            "Main success marker differs")
    require(read(raw_dir/'SUCCESS.txt') ==
            b'Supplemental direct-ConstantInfo axiom audit passed against the hash-bound compiled proof inputs.\n'
            b'The main verifier receipt separately determines the strict rebuild and fresh replay result.\n',
            "Raw success marker differs")

    compiled=hr['compiled_inputs']
    require(len({r['path'] for r in compiled})==len(compiled), "Duplicate guarded compiled artifact")
    actual_compiled={str(p) for p in (main_dir/'lean/Extensions').glob('*.olean*') if p.is_file()}
    require({r['path'] for r in compiled}==actual_compiled and all(
        str(main_dir/'lean/Extensions'/(n+'.olean')) in actual_compiled for n in modules),
        "Recorded/current compiled project artifact set differs")
    for row in compiled:
        path=Path(row['path'])
        require(path.parent==main_dir/'lean/Extensions' and
                any(path.name.startswith(n+'.olean') for n in modules), "Unexpected compiled module artifact")
        check_hash(path,row['sha256'],regular=True)
    check_hash(raw_dir/'RawAxiomAudit.olean',hr['raw_audit_olean_sha256'],regular=True)

    runtime_bytes=read(args.runtime_before.resolve())
    runtime=json.loads(runtime_bytes)
    require(runtime['lean_version']==hm['toolchain'], "Runtime-before version differs from actual build")
    require(timestamp(runtime['captured_utc'])<=timestamp(hm['started_utc']), "Runtime-before snapshot was captured after the build started")
    require(len(runtime['executables'])==2 and {r['command'] for r in runtime['executables']}=={'lean','leanchecker'},
            "Runtime snapshot must cover Lean and leanchecker")
    runtime_after=[]
    for row in runtime['executables']:
        entry, executable=Path(row['path_entry']),Path(row['toolchain_executable'])
        require(str(entry.resolve())==row['path_entry_realpath'], f"Runtime entry-point target changed: {row['command']}")
        require(shutil.which(row['command'])==str(entry), f"Current command lookup differs from runtime snapshot: {row['command']}")
        check_hash(entry,row['path_entry_sha256'])
        check_hash(executable,row['toolchain_executable_sha256'])
        runtime_after.append(dict(row,unchanged_after_replay=True))
    lean=next(r for r in runtime_after if r['command']=='lean')
    require(Path(hr['lean_executable']['path']).resolve()==Path(lean['toolchain_executable']).resolve() and
            hr['lean_executable']['sha256']==lean['toolchain_executable_sha256'], "Raw audit used a different Lean executable")
    require(hm['trust_boundary']['compiled_cache_authenticated_from_source'] is False and
            hm['trust_boundary']['independently_implemented_verifier'] is False and
            hr['trust_boundary']['compiled_dependency_cache_authenticated_from_source'] is False and
            hr['trust_boundary']['independently_implemented_kernel'] is False, "Unsupported runtime/cache trust claim")

    # Complete validation precedes all output retention. Only original top-level
    # JSON/TXT/log files are copied; no receipt is edited or promoted to passed.
    retained=[]
    out.mkdir(parents=True,exist_ok=True)
    for original,label in [(main_dir,'main'),(raw_dir,'raw')]:
        destination=out/'local'/label
        destination.mkdir(parents=True)
        for path in sorted(original.iterdir()):
            if not path.is_file() or path.suffix not in {'.json','.txt','.log'}: continue
            data=read(path)
            target=destination/path.name
            with target.open('xb') as stream: stream.write(data)
            require(file_sha(target)==digest(data), f"Retained copy differs: {target}")
            retained.append({'path':str(target.relative_to(out)),'original_path':str(path),'sha256':digest(data),'bytes':len(data)})
    with (out/'runtime-before.json').open('xb') as stream: stream.write(runtime_bytes)
    retained.append({'path':'runtime-before.json','original_path':str(args.runtime_before.resolve()),
                     'sha256':digest(runtime_bytes),'bytes':len(runtime_bytes)})
    require(check_dependencies()==dependency_after, "Dependencies changed during collection")
    for path,expected in guards.items():
        require(file_sha(path)==expected, f"Input changed during evidence collection: {path}")
    for row in retained:
        require(file_sha(out/row['path'])==row['sha256'], f"Retained copy changed: {row['path']}")
    report={'schema':'four-lab-local-source-binding-v2','result':'passed',
            'checked_utc':datetime.now(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z'),
            'packet':packet,'proof_source_commit':source,'proof_source_tree':tree,
            'main_receipt':'local/main/verification.json','main_receipt_sha256':digest(main_bytes),
            'raw_receipt':'local/raw/verification.json','raw_receipt_sha256':digest(raw_bytes),
            'main_receipt_temporal_binding':temporal,
            'main_receipt_source_note':'Original final receipts are retained verbatim. Earlier running main-receipt digests, if observed by the raw runner, are authenticated against exact canonical verifier checkpoints without promoting them to success.',
            'inputs':bindings,'all_inputs_match_frozen_source':True,
            'all_source_snapshots_and_stage_log_hashes_match':True,
            'compiled_project_inputs':compiled,'raw_audit_olean_sha256':hr['raw_audit_olean_sha256'],
            'compiled_project_inputs_unchanged_after_replay':True,
            'upstream_pin_count':len(upstream),'upstream_sources':upstream,
            'mathlib_root_count':len(mathlib_roots),'strict_rebuild_modules':len(modules),
            'strict_rebuild_seconds':round(sum(s['seconds'] for s in stages[:-1]),3),
            'fresh_replay_seconds':stages[-1]['seconds'],'raw_audit_seconds':hr['seconds'],
            'public_theorem_records':len(rows),'inspected_declarations':inspected[0],
            'theorems_sha256':digest(theorem_bytes),'raw_summary':summary,
            'runtime_entry_points':runtime_after,'dependencies_after_replay':dependency_after,
            'retained_files':retained,'collector_sha256':guards[script_path],
            'support_utility':{'path':str(SUPPORT_PATH),'sha256':SUPPORT_SHA256},
            'runner_trust_boundary':hm['trust_boundary'],
            'trust_boundary':{'external_compiled_cache_authenticated_from_source':False,
                              'independently_implemented_kernel':False,
                              'runtime_distribution_authenticated_from_source':False,
                              'compiled_project_objects_retained_with_report':False,
                              'scope':'Authenticates the actual successful local receipts, frozen source and checked snapshots, project compiled hashes, all retained logs, runtime entry-point snapshots, and locked dependency source revisions/cleanliness. It runs no compiler and preserves original evidence verbatim.'}}
    with (out/'source-binding.json').open('x') as stream:
        json.dump(report,stream,indent=2,ensure_ascii=False); stream.write('\n')
    print(json.dumps({k:report[k] for k in ['result','proof_source_commit','strict_rebuild_modules',
                      'public_theorem_records','inspected_declarations','upstream_pin_count']},indent=2))
    print('Retained evidence:',out)


def main():
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--packet',default='research/four-lab-exact-fidelity')
    p.add_argument('--source-commit',required=True)
    p.add_argument('--main-build',type=Path,required=True)
    p.add_argument('--raw-build',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime-before',type=Path,required=True)
    p.add_argument('--deps-root',type=Path)
    collect(p.parse_args())


if __name__=='__main__':
    try: main()
    except Exception as error:
        print('Local evidence collection failed:',error,file=sys.stderr)
        raise SystemExit(1)

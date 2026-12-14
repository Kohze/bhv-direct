"""Verify the alternate signed supremum and several intentional mismatches."""
from pathlib import Path
import hashlib, os, subprocess, sys, tempfile
here = Path(__file__).resolve().parent
cwd = here.parent / "lean"
prefix = [] if "--on-path" in sys.argv else ["lake","env"]
def read(*cmd):
    return subprocess.check_output(prefix+list(cmd),cwd=cwd,encoding="utf-8").strip()
tools = Path(read("lean","--print-prefix")) / "bin"
print(read("lean","--version"), flush=True)
paths = read(sys.executable,"-c",'import os; print(os.environ["LEAN_PATH"])')
paths = os.pathsep.join(str((cwd / part).resolve()) for part in paths.split(os.pathsep) if part)
with tempfile.TemporaryDirectory() as work:
    src = Path(work)/"Statement.lean"
    src.write_bytes((here/src.name).read_bytes())
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    env = dict(os.environ,LEAN_PATH=work+os.pathsep+paths,LEAN_NUM_THREADS="2")
    def run(program,*args,invalid=False):
        print("Running",program,*args,flush=True)
        cmd = [str(tools/program)+(".exe" if os.name=="nt" else ""),*args]
        job = subprocess.run(cmd,cwd=work,env=env,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(job.stdout,flush=True)
        if invalid:
            if job.returncode == 0: raise SystemExit("False acceptance in controls")
        else:
            job.check_returncode()
        return job.stdout
    out = run("lean","-j2","-DwarningAsError=true","-o","Statement.olean",src.name)
    if "'Check.signed_statement' depends on axioms: [propext, Classical.choice, Quot.sound]" not in out:
        raise SystemExit("Review signed statement")
    run("leanchecker","-v","Statement")
    print("Signed statement replay passed.",flush=True)
    bad = Path(work)/"Mutations.lean"
    bad.write_text("""import BHV
open Direct MeasureTheory
noncomputable def P (x : ℝ) := tau (fun q : ℕ => (padicNorm 2 (q : ℚ) : ℝ)) x
noncomputable def O (x : ℝ) := tau (fun _ => 1) x
example : dimH {x : ℝ | P x < O x} = 1 := bhv 2 Nat.prime_two
example : dimH {x : ℝ | O x + 1/10 < P x} = 1 := bhv 2 Nat.prime_two
example : dimH {x : ℝ | O x < tau (fun _ => 1) x} = 1 := bhv 2 Nat.prime_two
""",encoding="utf-8")
    print("Expected errors for reversed comparison, uniform gap and absent weight.",flush=True)
    out = run("lean","-j2",bad.name,invalid=True)
    if out.count("Mutations.lean:") != 3 or out.count("Type mismatch") != 3 or any("Mutations.lean:"+str(i)+":" not in out for i in [5,6,7]):
        raise SystemExit("Unexpected rejection reason")
    print("All three deliberate mismatches rejected.",flush=True)

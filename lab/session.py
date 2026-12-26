"""One runner as a workbench.  Watches the branch lab-cmd of this fork; for every new commit it runs
cmd.sh from that commit and pushes what it printed to the branch lab-out."""
import os, subprocess, sys, time, signal

REPO = os.environ["GITHUB_WORKSPACE"]
END = time.time() + float(sys.argv[1]) * 3600
WORK, OUT = "/mnt/w/cmd", "/mnt/w/out"
B = sys.argv[2] if len(sys.argv) > 2 else ""      # name of this workbench
CMD, RES = "lab-cmd" + B, "lab-out" + B


def sh(*a, cwd=REPO, check=False):
    r = subprocess.run(a, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode:
        raise SystemExit(r.stdout + r.stderr)
    return r.stdout.strip()


def push_out(msg):
    sh("git", "add", "-A", cwd=OUT)
    sh("git", "commit", "-q", "-m", msg, cwd=OUT)
    for _ in range(4):
        if subprocess.run(["git", "push", "-q", "-f", "origin", "HEAD:" + RES], cwd=OUT).returncode == 0:
            return
        time.sleep(3)


sh("git", "config", "user.name", "lab"); sh("git", "config", "user.email", "lab@localhost")
sh("git", "worktree", "add", "--detach", WORK, check=True)
sh("git", "worktree", "add", "--detach", OUT, check=True)
sh("git", "checkout", "--orphan", "outtmp", cwd=OUT); sh("git", "rm", "-rfq", ".", cwd=OUT)
last = ""
open(OUT + "/ready", "w").write(time.ctime()); push_out("ready")
while time.time() < END:
    sh("git", "fetch", "-q", "origin", f"+refs/heads/{CMD}:refs/remotes/origin/{CMD}")
    c = sh("git", "rev-parse", "-q", "--verify", f"refs/remotes/origin/{CMD}")
    if not c or c == last:
        time.sleep(5); continue
    last = c
    sh("git", "checkout", "-q", "-f", "--detach", c, cwd=WORK)
    print("run", c, flush=True)
    log = open(OUT + "/log", "wb"); t = time.time(); shown = 0
    env = dict(os.environ, FLT_ROOT=REPO, OUT=OUT)
    p = subprocess.Popen(["bash", "cmd.sh"], cwd=WORK, stdout=log, stderr=subprocess.STDOUT, env=env, start_new_session=True,
                         preexec_fn=lambda: open("/proc/self/oom_score_adj", "w").write("600"))
    while p.poll() is None:
        time.sleep(1)
        if int(time.time() - t) // 40 > shown:         # something to read while it runs, and stop on request
            shown = int(time.time() - t) // 40
            open(OUT + "/state", "w").write(f"{c} running {time.time()-t:.0f}s"); push_out("running " + c)
            sh("git", "fetch", "-q", "origin", f"+refs/heads/{CMD}:refs/remotes/origin/{CMD}")
            if sh("git", "rev-parse", f"refs/remotes/origin/{CMD}") != c:
                os.killpg(p.pid, signal.SIGKILL)
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    open(OUT + "/state", "w").write(f"{c} done exit {p.returncode} {time.time()-t:.0f}s"); push_out("done " + c)

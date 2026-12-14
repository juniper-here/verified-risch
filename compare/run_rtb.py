#!/usr/bin/env python3
"""Run the rtb executable on `E | formula` lines and record its answers.

Usage: run_rtb.py RTB_BINARY INPUT OUTPUT.jsonl [--chunk N] [--timeout S]

verdict: E (elementary), N (not elementary), U (no decision / unsupported / outside),
T (no answer within rtb's own time limit, or the chunk timed out).
cert: the bracketed provenance lines rtb prints (which theorem backs the answer), if any.
"""
import json, subprocess, sys, argparse, os

def parse_blocks(text):
    blocks, cur = [], None
    for line in text.splitlines():
        if line.startswith("∫ "):
            if cur:
                blocks.append(cur)
            cur = {"head": line, "lines": []}
        elif cur is not None:
            cur["lines"].append(line.strip())
    if cur:
        blocks.append(cur)
    return blocks

def classify(b):
    body = [l for l in b["lines"] if l]
    cert = [l for l in body if l.startswith("[") and not l.endswith("ms]")]
    txt = " ".join(body)
    plain = [l for l in body if not l.startswith("[")]
    v = "U"
    for l in plain:
        if l.startswith("not elementary"):
            v = "N"; break
        if l.startswith("elementary"):
            v = "E"; break
        if "no answer within the time limit" in l:
            v = "T"; break
    anti = [l for l in body if l.startswith("antiderivative") or l.startswith("level ") or l.startswith("base ")]
    return {"verdict": v, "cert": cert[:3], "detail": " ".join(anti)[:300] if anti else txt[:300]}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("rtb"); ap.add_argument("input"); ap.add_argument("output")
    ap.add_argument("--chunk", type=int, default=25); ap.add_argument("--timeout", type=float, default=900)
    ap.add_argument("--shard", default="0/1", help="k/n: only items with index %% n == k")
    a = ap.parse_args()
    items = []
    for line in open(a.input, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#") or "|" not in line:
            continue
        e, f = [s.strip() for s in line.split("|", 1)]
        items.append((len(items), e, f))
    done = set()
    if os.path.exists(a.output):
        done = {json.loads(l)["i"] for l in open(a.output) if l.strip().endswith("}")}
    k_, n_ = (int(v) for v in a.shard.split("/"))
    items = [it for it in items if it[0] not in done and it[0] % n_ == k_]
    with open(a.output, "a") as out:
        for k in range(0, len(items), a.chunk):
            chunk = items[k:k + a.chunk]
            inp = "".join(f + "\n" for _, _, f in chunk)
            try:
                p = subprocess.run([a.rtb, "--time"], input=inp, capture_output=True, text=True,
                                   timeout=a.timeout)
                blocks = parse_blocks(p.stdout)
            except subprocess.TimeoutExpired as ex:
                blocks = parse_blocks((ex.stdout or b"").decode() if isinstance(ex.stdout, bytes) else (ex.stdout or ""))
            for j, (i, e, f) in enumerate(chunk):
                r = classify(blocks[j]) if j < len(blocks) else {"verdict": "T", "detail": "chunk timeout or crash"}
                out.write(json.dumps({"i": i, "expect": e, "formula": f, "rtb": r}) + "\n")
            out.flush()

if __name__ == "__main__":
    main()

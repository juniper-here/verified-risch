import subprocess,re,sys,os
FR={'master':(['/home/claude/fricas-master-inst/bin/fricas','-nosman'],dict(os.environ)),'1.4.0':(['/home/claude/fricas140/root/usr/local/bin/fricas','-nosman'],dict(os.environ,FRICAS_PREFIX='/home/claude/fricas140/root/usr/local')),
    '1.3.10':(['fricas','-nosman'],dict(os.environ))}
def run(ver,expr,mode):
    cmd,env=FR[ver]
    if mode=='D': e="unparse(integrate(D(%s, x), x)::InputForm)"%expr
    else: e="unparse(integrate(%s, x)::InputForm)"%expr
    p=subprocess.run(cmd,input=e+"\n)quit\n",capture_output=True,text=True,env=env,timeout=600)
    out=p.stdout
    m=re.search(r'\(1\)\s*"(.*?)"\s*Type:',out,re.S)
    if m: return re.sub(r'\s+','',m.group(1))
    m=re.search(r'(Error.*|implementation incomplete.*|>> .*)',out)
    return 'ERR: '+(m.group(1)[:200] if m else out[-300:].replace('\n',' '))
for line in sys.stdin:
    line=line.strip()
    if not line: continue
    mode,expr=line.split(' ',1)
    for ver in sys.argv[1:]:
        r=run(ver,expr,mode)
        tag='UNEVAL' if 'integral(' in r else ('ERR' if r.startswith('ERR') else 'ANSWER')
        print(f"{ver}\t{mode}\t{expr}\t{tag}\t{r[:160]}",flush=True)

import re,subprocess,sys
p,start=sys.argv[1],int(sys.argv[2]); ns=re.search(r"^namespace (\S+)",open(p).read(),re.M).group(1)
s=open(p).read(); m=re.search(r"\n\n(?=/--|theorem)",s[s.index("local notation"):]); h=s.index("local notation")+m.end(); head=s[:h]; body=s[h:s.index("\n#print axioms")]
parts=re.split(r"\n\n(?=/--|theorem|def|include|omit)",body); tail=f"\nend\nend {ns}\n"
for k in range(start,len(parts)+1):
    open('/tmp/q1/d3/Bis.lean','w').write(head+"\n\n".join(parts[:k])+tail)
    r=subprocess.run(['bash','/tmp/q1/lcq.sh','/tmp/q1/d3/Bis.lean'],capture_output=True,text=True); o=r.stdout+r.stderr
    print(k,parts[k-1].strip()[:70].replace("\n"," "),r.returncode,o[:900],flush=True)
    if r.returncode: break

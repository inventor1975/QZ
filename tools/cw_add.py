#!/usr/bin/env python3
"""Append Crosswalk rows for a ported Lean file: maps every Lean declaration to the Agda name (kebab-case) if that
name is defined in the given Agda module; reports the ones it cannot find (to be mapped by hand).
usage: cw_add.py <lean-file-relative-label> <lean-path> <agda-module-path> [Name=AgdaName ...]"""
import re,sys
label,lean,agda=sys.argv[1:4]
manual=dict(a.split('=',1) for a in sys.argv[4:])
src=re.sub(r'/-.*?-/','',open(lean).read(),flags=re.S)
ns=re.findall(r'^namespace\s+(\S+)',src,flags=re.M)
names=re.findall(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)',src,flags=re.M)
at=open(agda).read()
mod=agda[:-5].replace('/','.')
rows=[];miss=[]
def defined(c):
    e=re.escape(c)
    return re.search(r'^(record|data)\s+'+e+r'\b',at,flags=re.M) or re.search(r'^(\S+ )*'+e+r'( \S+)* :',at,flags=re.M)
for n in names:
    b=n.split('.')[-1]
    if n in manual or b in manual:
        t=manual.get(n,manual.get(b)); rows.append(f"{label}:{n}\t{t}\tported"); continue
    c=b.replace('_','-')
    if defined(c): rows.append(f"{label}:{n}\t{mod}.{c}\tported")
    elif defined(b): rows.append(f"{label}:{n}\t{mod}.{b}\tported")
    else: miss.append(n)
open('Crosswalk.tsv','a').write(''.join(r+'\n' for r in rows))
print(len(rows),'rows;','MISSING:',miss)

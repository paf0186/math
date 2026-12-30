"""Build meta.json for a Hexagon submission from a paper's main.tex.

python3 -I mkmeta.py MAIN.TEX OUT.json TITLE COMMENTS 'tag1|tag2' 'MSC1,MSC2' 'cross1,cross2'

The abstract is taken from the abstract environment with citations
removed. Read the printed abstract before submitting: fix dangling
punctuation and accent macros by hand.
"""
import json, re, sys
tex, out, title, comments, tags, msc, cross = sys.argv[1:8]
s = open(tex).read()
ab = s[s.index('\\begin{abstract}') + len('\\begin{abstract}'):s.index('\\end{abstract}')].strip()
ab = ab.replace('\\tr', '^T').replace('~', ' ')
ab = re.sub(r'\\cite\[[^\]]*\]\{[^}]*\}', '', ab)
ab = re.sub(r'\\cite\{[^}]*\}', '', ab)
ab = re.sub(r'\s+([.,;])', r'\1', ab)
ab = re.sub(r'\s*\n\s*', ' ', ab)
ab = re.sub(r'  +', ' ', ab)
meta = {
 "title": title, "abstract": ab, "comments": comments,
 "subject": "math.CO", "crossListSubjects": [c for c in cross.split(',') if c],
 "tags": tags.split('|'), "mscCodes": msc.split(','),
 "authorshipMode": "no-human-author-claimed",
 "authors": [{"name": "Patrick Farrell", "orcid": "0009-0007-8779-3988", "affiliation": None}],
 "submittingContributorIndex": 0, "sponsorName": "Patrick Farrell",
 "aiSystems": [{"provider": "OpenAI", "model": "gpt-6.3-astra"},
               {"provider": "OpenAI", "model": "gpt-6.2-sol"},
               {"provider": "Anthropic", "model": "claude-opus-5-5"}],
 "submittingOrganizationId": None, "humanUnderstanding": "none",
 "correctnessConfirmed": True, "communityInterestConfirmed": True,
 "citationsConfirmed": True, "license": "CC BY 4.0", "rightsConfirmed": True}
json.dump(meta, open(out, 'w'), indent=1)
print(ab); print('abstract chars', len(ab))

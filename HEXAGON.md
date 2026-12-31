# Depositing a paper on Hexagon

This is the procedure for posting one of Patrick's papers on Hexagon
(hexagonmath.org). It adjoins [AGENTS.md](AGENTS.md), whose rule
stands: deposit only when Patrick asks. The helper scripts are in
[tools/hexagon/](tools/hexagon/).

## The credential

The API credential is a header file, `/home/paf/.config/hexagon/auth.hdr`
(the bare token is beside it in `token`). Pass it to curl with
`-H @file` and never print, log, copy or commit it. The scripts write
every response to a JSON file and print only HTTP status codes. Do not
echo the header, and do not put it in a command line.

## Before depositing

1. The paper is one self-contained `main.tex` (no `\input`, figures or
   external bibliography), compiled locally with `pdflatex main.tex`
   twice, ASCII source.
2. Every Lean result the paper cites is at a commit already pushed to
   `paf0186/math` on GitHub, and the paper's links use that full
   commit hash. Check with `git branch -r --contains HASH`.
3. The numbered results have passed an independent statement check
   against the Lean, and Patrick has read the paper or asked for it to
   be posted.

## Metadata

`mkmeta.py` builds `meta.json` from `main.tex`. These are the values
Patrick uses:

| Field | Value |
|---|---|
| `title` | The paper's title; TeX math in `$...$` is allowed |
| `abstract` | The abstract environment with citations removed. Read it before submitting: fix punctuation left by removed citations and replace accent macros (`Alp\"oge` becomes `Alpoge`) |
| `comments` | Page count and the GitHub URL of the Lean at its commit |
| `subject` | `math.CO`; cross-lists as fitting (`math.NT`, `cs.IT`) |
| `tags` | Up to 12 short tags |
| `mscCodes` | One to five MSC2020 codes, for example `05B20`, `15B34`, `03B35`, `11N36`, `94B35` |
| `authorshipMode` | `no-human-author-claimed` |
| `authors` | Patrick Farrell, ORCID 0009-0007-8779-3988, no affiliation |
| `submittingContributorIndex`, `sponsorName` | `0`, `Patrick Farrell` |
| `aiSystems` | The models that did the work, as `{provider, model}`: OpenAI `gpt-6.3-astra` and `gpt-6.2-sol`, Anthropic `claude-opus-5-5` |
| `humanUnderstanding` | `none` |
| `correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed` | `true` |
| `license` | `CC BY 4.0` |

The schema is at https://hexagonmath.org/api/v1/openapi.json
(`SubmissionMetadata`). Check it if a field is refused.

## Steps

Work in a scratch directory with one subdirectory per paper holding
`main.tex`, the local PDF as `local.pdf`, and `meta.json`.

1. **Stage** (`tools/hexagon/stage.sh DIR`): create the draft with
   `POST /submissions` and an `Idempotency-Key` header; register the
   upload (`POST /submissions/{draft}/uploads`, kind `source`,
   filename `main.tex`); send it (`PUT .../parts/1`); complete it
   (`POST .../complete`); start the preview (`POST
   /submissions/{draft}/preview`) and poll `GET .../preview` until it
   leaves `queued` and `running`; download `preview/pdf` and
   `preview/log`.
2. **Compare** the preview with the local PDF: the same page count, no
   `??` in `pdftotext preview.pdf -`, and a text diff that shows only
   glyph placement (the not-equal sign moves). The log's "undefined
   reference" warnings come from latexmk's earlier passes; the `??`
   check is the one that matters.
3. **Commit** (`tools/hexagon/commit.sh DIR`): `POST
   /submissions/{draft}/commit`. The response gives the identifier
   (`versionId`, for example `2612.12644v1`) at once. The script then
   polls `GET /submissions/{draft}` while the status is `processing`,
   `compiling`, `screening`, `queued` or `under_review`, and prints the
   final status, the work identifier and any rejection reason.

Several papers can be staged and committed in parallel, one directory
each. A submission under review is not yet public.

## After depositing

1. Copy the paper's scratch directory (`meta.json`, `draft.id` and the
   JSON responses, never the credential) to
   `/home/paf/hadamard-work/deposits/<identifier>-<name>/`. A later
   version starts from the first deposit's draft id with
   `POST /submissions/{draftId}/revise`.
2. Add a "Submitted version" section to the paper's README in the form
   of `hadamard/near-miss-threshold/paper/README.md`: date, licence, the
   source as deposited, and the Lean link at its commit.
3. Update `hadamard/README.md`: the paper row with its Hexagon link,
   and remove "Not deposited" from the result folders it covers.
4. Merge the paper's branch into `main` and push.
5. Do not edit the deposited `main.tex` afterwards. A correction is a
   new version on Hexagon.

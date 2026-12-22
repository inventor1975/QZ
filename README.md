# QZ — a system of two logics, quantum logic and ZTL, in one judge; and the Agda twin of ZTL and VR

QZ joins two logics without merging them: quantum logic (the lattice of subspaces) and
[ZTL](https://github.com/inventor1975/ZTL), the zero-trust logic. One judge reads a quantum document — a state, the
questions asked of it, the answers recorded, and a claim — in both, and says which reading gives which verdict:

- **strict** — the kernel's own verdict, with nothing assumed about questions nobody asked;
- **if stable** — as if every answer existed before it was asked (one joint table of values);
- **in the lattice** — the quantum reading: the claim as a subspace, the state as a subspace, and whether the
  state lies inside the claim.

Where the readings disagree, the disagreement is the finding: for example, Kochen–Specker sets are refuted if
stable and true in the lattice.

The paper: *QZ: a system of two logics — quantum logic and ZTL — in one judge*, v1.1.0,
[10.5281/zenodo.25446649](https://doi.org/10.5281/zenodo.25446649); all versions:
[10.5281/zenodo.24730387](https://doi.org/10.5281/zenodo.24730387). The text and the PDF are in `publications/`.

The readable account is on [ztljudge.com/qz](https://ztljudge.com/qz/).

## What is here

    Prelude/ ZTL/ VR/ Q/   the Agda twin: ZTL, the VR mathematics and the quantum layer Q
    Everything.agda        every module, checked together
    qz.agda-lib            flags for every file: --safe --without-K --exact-split
    Crosswalk.tsv          Lean name <-> Agda name <-> status
    research/qz/           the QZ judge (qz_judge.py), its certificates and tests
    research/chsh/         CHSH and Tsirelson through the judge
    research/pigeonhole/   the quantum pigeonhole through the judge
    calib/                 calibration: published exact answers the judge must reproduce (RESULTS.md)
    publications/          the paper, every version (md and PDF)
    LITERATURE.md          the published values the work leans on, recomputed independently
    tools/                 the guard and the generators

**Lean and Agda.** The Lean proofs of the QZ layer live in the ZTL repository (`lean/QZ*.lean`, `lean/ZFine*.lean`
and others), checked by its CI with zero axioms. The Agda files here are their twins under the strictest flags:
`--safe` (no postulate) and `--without-K` (no uniqueness of identity proofs), so a result does not lean on what
Lean's own logic supplies. `Crosswalk.tsv` pairs every Lean name with its Agda twin.

## How to check

Agda 2.9.0 (no standard library needed; `Prelude/` is our own):

    sh tools/guard.sh

The Python judge needs the ZTL repository cloned **next to** this one (`../ZTL`):

    python3 research/qz/test_qz_judge.py
    python3 research/qz/test_qz_guard.py
    python3 research/qz/test_qz_cert.py
    python3 research/qz/test_qz_scert.py     # the certificates need ../ZTL/lean built (lake build)

Each calibration script in `calib/` prints its comparison against an independent computation (numpy, exact
fractions) and runs a deliberately wrong declaration that must change the verdict.

## Author

Vitaly Reznik.

*AI participation: the code, the proofs and the text were written with AI (Claude, Anthropic) in a dialogue with the
author; file headers name which assistant wrote what.*

## License

Dual-licensed under Apache 2.0 or MIT, at your option — see `LICENSE-DUAL-NOTICE.txt`.

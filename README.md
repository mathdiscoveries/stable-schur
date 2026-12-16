# Generalized 3-Color Schur Numbers `S(3; 4, 7, u) = 20u - 1` (`SchurT2`)

Pure core Lean 4 (`v4.35.0`, **zero external dependencies / zero Mathlib imports**, `0 sorry` in `Solution.lean` and the proved library while `Challenge.lean` holds Palomar Comparator `sorry` placeholders, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalization targeting Ahmed and Schaal's conjecture $S(3; s, t, u) = stu - tu - u - 1$ (Conjecture 2.1 in the authors' preprint; Conjecture 2 in Song and Mao) at the pair $(4, 7)$:

$$S(3; 4, 7, u) = 20u - 1 \quad \text{for every integer } u \ge 7,$$

where $S(3; s, t, u)$ is the least positive integer $N$ such that every 3-colouring of $\{1, \dots, N\}$ contains a monochromatic solution of $x_1 + \dots + x_{k-1} = x_k$ (with repetition allowed) in colour 0 for $k = s$, colour 1 for $k = t$, or colour 2 for $k = u$.

## Scope and Trust Boundary

- **Checked by the Lean 4 kernel (7 of 8 main results, plus 2 calibration propositions, making 9 compared theorems; 135 axiom-audited declarations in `SchurT2/Verify.lean`). The 8th main result, the unconditional equality for every $u \ge 7$, also needs the 25 external SAT checks described below and is provisional:**
  1. `SchurT2.main`: Well-formedness of the symbolic CNF formula `encF ()` ($F(4, 7, 30, 3)$) and every direct CNF formula `encD u` ($D(20u - 1; 4, 7, u)$), plus the master implication that unsatisfiability of `encF ()` and of `encD u` for $7 \le u < 31$ implies $S(3; 4, 7, u) = 20u - 1$ for every $u \ge 7$.
  2. `SchurT2.symbolic_tail`: For every $U \ge 31$, `encF ()` is well-formed and unsatisfiability of `encF ()` implies $S(3; 4, 7, U) = 20U - 1$.
  3. `SchurT2.cell_D`: For every $u \ge 7$, `encD u` is well-formed and unsatisfiability of `encD u` implies $S(3; 4, 7, u) = 20u - 1$.
  4. `SchurT2.lower_holds`: Unconditional explicit Ahmed–Schaal 3-colouring `colOf (lowF u)` on $[1, 20u - 2]$ for every $u \ge 7$, avoiding solutions of $L(4)$, $L(7)$, $L(u)$ in colours $0$, $1$, $2$, respectively.
  5. `SchurT2.dir_model`: Unconditional soundness of the direct SAT encoder `dirClauses N [4, 7, u]` for every $N$ and $u \ge 2$.
  6. `SchurT2.restricts`: Unconditional interval restriction monotonicity of `Good` for $N \le N'$.
  7. `SchurT2.smallValue`: Unconditional calibration check $S(3; 3, 3, 2) = 5$ (the classical 2-colour Schur number $S(2) = 5$).
  8. `SchurT2.control_sat`: Unconditional satisfiability of every control formula $F_{\mathrm{ctl}}(4, 7, B, J)$ for $B, J \ge 1$.
  9. `SchurT2.block_sat`: Unconditional satisfiability of $F(s, t, B, J)$ for $4 \le s \le t$ and $B, J \ge 1$ whenever $B \le M - 1$ or $J(B - M) \le M - 2$, where $M = st - t - 1$.
- **Outside the Lean 4 kernel (external SAT UNSAT certificates):** The unsatisfiability of the 25 SAT instances — the 24 direct formulas $D(20u - 1; 4, 7, u)$ ($7 \le u \le 30$) and the single symbolic formula $F(4, 7, 30, 3)$ (112,148 variables, 36,567,039 clauses) — is **not** checked inside the Lean 4 kernel. It enters the Lean theorems as explicit `¬ Satisfiable` hypotheses. The checker `cake_lpr` accepted an LRAT proof for each of the 25 formula files; this package carries its 25 run records (exit 0, `s VERIFIED UNSAT`, SHA-256 of each formula and proof file) in `sources/external-checks/links/`. The DIMACS text written from this package's own `encF ()` and `encD u` has the same 25 SHA-256 values (`sources/external-checks/encoder-match.tsv`). The proof files are not included and have no DOI; `sources/external-checks/files.tsv` gives their SHA-256 and sizes.

## Prior Work and Antecedents

- **Issai Schur**, *Über die Kongruenz $x^m + y^m \equiv z^m \pmod p$*, Jahresbericht der Deutschen Mathematiker-Vereinigung 25 (1916), 114–117, `Zbl 46.0193.02` (origin of classical Schur numbers).
- **Aaron Robertson and Daniel Schaal**, *Off-diagonal generalized Schur numbers*, Advances in Applied Mathematics 26 (2001), no. 3, 252–257, `doi:10.1006/aama.2000.0718` (2-colour threshold $S(2; s, t) = st - t - 1$; paywalled full text unavailable, theorem quoted via Song–Mao 2026 and Myers 2015).
- **Kellen John Myers**, *Computational Advances in Rado Numbers*, Ph.D. dissertation, Rutgers, The State University of New Jersey (May 2015), `doi:10.7282/T3GH9KTT` (Table 4.9, p. 56 gives the off-diagonal 3-colour Rado number $R_3(E_2; E_5; E_5) = 140$; the conjectured Ahmed–Schaal value is $S(3; 4, 7, 7) = 139$, which our external $u = 7$ UNSAT check together with `SchurT2.cell_D` provisionally gives, so $140 > 139$).
- **Tanbir Ahmed and Daniel J. Schaal**, *On generalized Schur numbers*, Experimental Mathematics 25 (2016), no. 2, 213–218, `doi:10.1080/10586458.2015.1070776`, `Zbl 1403.11018`, and author preprint at `https://tanbir.github.io/files/preprints/ahmed_schaal_gen_schur.pdf` (poses $S(3; s, t, u) = stu - tu - u - 1$ for $4 \le s \le t \le u$ as Conjecture 2.1 on p. 8 of the author preprint, called Conjecture 2 in Song and Mao 2026; author preprint pp. 1 and 6–8 read directly, journal metadata only for the paywalled published version).
- **Marijn J. H. Heule**, *Schur Number Five*, Proceedings of the AAAI Conference on Artificial Intelligence 32 (2018), no. 1, `doi:10.1609/aaai.v32i1.12209`, `arXiv:1711.08076v1` (SAT-based Schur number verification benchmark).
- **L. Boza, J. M. Marín, M. P. Revuelta, and M. I. Sanz**, *3-color Schur numbers*, Discrete Applied Mathematics 263 (2019), 59–68, `doi:10.1016/j.dam.2018.06.030` (diagonal 3-colour generalized Schur numbers $S(3; m, m, m) = m^3 - m^2 - m - 1$; paywalled full text unavailable, theorem statement quoted via Song–Mao 2026 and Chang–De Loera–Wesley 2022).
- **Yong Kiam Tan, Marijn J. H. Heule, and Magnus O. Myreen**, *`cake_lpr`: Verified Propagation Redundancy Checking in CakeML*, TACAS 2021, LNCS 12652, pp. 223–241, `doi:10.1007/978-3-030-72013-1_12` (the LRAT/LPR checker run on the 25 UNSAT proofs; run records in `sources/external-checks/links/`).
- **Yuan Chang, Jesús A. De Loera, and William J. Wesley**, *Rado Numbers and SAT Computations*, Proc. ISSAC 2022, pp. 333–342, `doi:10.1145/3476446.3535494`, `arXiv:2210.03262v1` (polynomial-indexed symbolic SAT for 3-variable Rado equations and diagonal $S(3; m, m, m)$).
- **Amir Khamseh and Mohammad Hassan Safareh**, *A 33-polynomial proof of a three-color Rado number formula*, `arXiv:2611.01714v2` (November 2026; full text read: a fixed 33-polynomial, 144-identity certificate for the diagonal Rado equation $x + (k - 1)y = z$, $k \ge 3$, in every colour, smaller than Chang–De Loera–Wesley's 685-polynomial, 9,468-triple certificate).
- **Yanyan Song and Yaping Mao**, *On two conjectures for generalized off-diagonal Schur numbers*, `arXiv:2604.11030v1` (April 2026; confirms Conjecture 1, proves recursive lower bound and asymptotic upper bound, and tabulates 46 exact finite values).
- **Collier Gaiser**, *Restricted generalized Schur numbers*, `arXiv:2608.08789v1` (August 2026; contrasts distinct-summand restricted generalized Schur numbers against the unrestricted convention).
- **Jerry Yong**, *Certificate archive part 2: Ahmed-Schaal Conjecture 2 certificates (SAT/LRAT)* and companion manuscript *Four infinite families of the Ahmed–Schaal conjecture on generalized Schur numbers*, `doi:10.5281/zenodo.23519512` (and `10.5281/zenodo.23519447`), GitHub `jerryj6/book-ramsey-schur` (October 2026, unrefereed deposit; introduces $c$-padding symbolic SAT for $(4, 4), (4, 5), (4, 6), (5, 5)$).

## Provenance & Review Status

- **Author:** Tyler B. Hughes (`https://mathdiscoveries.org/results/stable-schur`)
- **Discovery & formalization:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.

## Build & Verify

Run `lake build SchurT2 Challenge Solution SchurT2.Sanity SchurT2.Verify && lake env lean SchurT2/Verify.lean` with Lean 4.35.0 to replay all proofs and compare the axiom footprint against `SchurT2/axioms.out` (with `comparator.json` specifying the `Challenge`/`Solution` comparison surface for Palomar Comparator replay). Companion archive: https://mathdiscoveries.org/results/stable-schur.

## Layout

- `Challenge.lean`: Self-contained definitions (40 declarations) and 9 compared theorem statements (`SchurT2.*`) for Palomar comparison.
- `Solution.lean`: Re-exports the proved `SchurT2` library matching `Challenge.lean`.
- `SchurT2/Statement.lean`, `SchurT2/Enc.lean`: Core definitions, explicit lower-bound colouring `lowF`, and direct/symbolic CNF encoders.
- `SchurT2/Lower.lean`: Unconditional lower bound, `restricts_holds`, and `smallValue_holds`.
- `SchurT2/Direct.lean`, `SchurT2/DirectWf.lean`: Direct SAT encoding soundness, well-formedness, and universal `cell_D`.
- `SchurT2/Symbolic.lean`, `SchurT2/SymbolicWf.lean`, `SchurT2/Results.lean`: Symbolic SAT encoding soundness (`u ≥ 31`), well-formedness, and compared exports.
- `SchurT2/SymGen.lean`, `SchurT2/Control.lean`, `SchurT2/Block.lean`: The symbolic clauses for general parameters, and the proofs of `control_sat` and `block_sat`.
- `SchurT2/Sanity.lean`: 7 hypothesis-satisfiability witnesses for binder-bearing theorems, 5 concrete application witnesses (`lower_holds_witness`, `restricts_witness`, and 3 SAT-application tests), and 72 paired definition calibration tests covering all 36 parametric definitions (84 sanity theorems total).
- `SchurT2/Verify.lean`: `#print axioms` audit for all 135 axiom-audited declarations.
- `sources/external-checks/`: Records of the 25 `cake_lpr` runs and of the encoder comparison, with a README stating what they do not show.
- `comparator.json` & `formalization.yaml`: Palomar Registry v0.4 metadata.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

# Checks made outside Lean: the 25 unsatisfiability statements

The theorems `SchurT2.main`, `SchurT2.symbolic_tail` and `SchurT2.cell_D` take the
unsatisfiability of CNF formulas as hypotheses. There are 25 of them: `encF ()`, which is
`F(4, 7, 30, 3)`, and `encD u`, which is `D(20u - 1; 4, 7, u)`, for `7 <= u <= 30`. The Lean
kernel does not check these 25 statements. This folder holds the records of the checks that
were made outside Lean.

## What each file records

- `files.tsv`: one row per formula. It gives the number of variables and clauses, the SHA-256 of
  the DIMACS file, and the SHA-256 and size in bytes of the uncompressed LRAT proof.
- `links/<name>.json`: the record of one `cake_lpr` run (17 November 2026). Each has
  `cake_lpr.exit` 0 and `cake_lpr.last_line` equal to `s VERIFIED UNSAT`, with the SHA-256 of the
  formula file and of the proof file that the checker read.
- `chain.json`, `links.log`: the summary of the same run, 25 of 25 certified.
- `versions.txt`: the tools of that run, with the SHA-256 of the `cake_lpr` program.
- `encoder-match.tsv`: for each formula, the SHA-256 of the DIMACS text written from this
  package's own `encF ()` or `encD u`, beside the SHA-256 in `files.tsv`.
- `encoder-match-sources.sha256`, `encoder-match-versions.txt`: the hashes of the Lean files
  compiled for that comparison, and the Lean version.
- `EmitDimacs.lean.txt`: the program that wrote the DIMACS text. It is not a module of the package.
- `SHA256SUMS`: the hashes of every file in this folder, itself excepted.

## What the records do not show

- The proof files are not in this package and have no DOI. They are identified by SHA-256 only, so
  a reader cannot repeat the `cake_lpr` runs from this package alone.
- The number of variables in each DIMACS header is read from `files.tsv`, not computed by Lean.
  The clauses come from the Lean definitions.
- The comparison covers the exact Lean files whose hashes are listed. After a change to
  `SchurT2/Statement.lean` or `SchurT2/Enc.lean` it has to be run again.
- No Lean theorem connects these records to the hypotheses. The step from "`cake_lpr` accepted a
  proof for a file with this hash" to "`encF ()` is unsatisfiable" is made outside Lean.

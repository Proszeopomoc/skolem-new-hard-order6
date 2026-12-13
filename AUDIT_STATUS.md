# Publication audit

- [x] Exact source instance and recurrence identified.
- [x] Source commits pinned; successful EffectiveABC run identified.
- [x] Four dependency report SHA256 values match.
- [x] Latest stored residue length checked: 11367 decimal digits, not 5478.
- [x] Archived eight-coordinate Lean verification located.
- [x] Re-run the mixed Newton script in an isolated python-flint environment; all five exact fields reproduced. The separate direct checker avoids relying on the full dependency chain.
- [x] Independently check the CRT finite premises and derive an elementary valuation proof of necessity and uniqueness.
- [ ] Reconcile the archived proof with upstream EffectiveABC build instructions in a clean environment (maximum two concurrent Lean processes).
- [ ] Review selected exploratory audit folders and remove nonessential comparison artifacts before public release.
- [ ] Review literature and priority; prepare final manuscript and reproduction instructions.
- [ ] Obtain a usable cutoff or global obstruction. This is research, not a condition for clearly labeled partial-result publication.

No first-publication repository or engine working tree modified. No private source repository made public.

## Combined vector / CRT update (2026-12-13)

All first 256 candidates of the certified latest CRT class have been excluded. New exact lower cutoff r+256M: 11370 digits, floor(log2)=37767, ratio 258.412710358 to the old cutoff. 170 negative Jacobi witnesses, 86 direct residues; a separate original-recurrence verifier independently checks all 256 exclusions. See vector-crt/README.md and report.json. The new finite certificate is not yet reflected in Lean. Global nonvanishing remains open.

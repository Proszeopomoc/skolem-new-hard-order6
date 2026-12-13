# Formal lower-bound audit, 2026-12-13

Pinned archived lower-bound source: Proszeopomoc/skolem-new-hard-order6
commit ff766aa944a0a08a1e42662393f6bc2bf68d591b.
Exact archived lower bound r+256M (11370 digits) unchanged.

## Verified in Lean 4.35.0
- FinitePrefixCore: table256 (kernel decision, no axioms),
  exclude256 (only propext, Classical.choice, Quot.sound).
  PC LEAN_EXIT=0; OLEAN_EXIT=0; DOAM CI 49158303837 SUCCESS.
  This proves all 256 exclusions for any r,M with the six
  required small residues, not yet the full archived CRT premise.
- PrimeLiftCore: lifted_seed, unique_digits, unique_shift,
  PC LEAN_EXIT=0, 3.79 s, standard axioms only.
- ArchiveCRTCore: pair_mod, trace_projection, split5_unique,
  split13_unique, PC LEAN_EXIT=0, 3.55 s, standard axioms only.
- FastModCore: fastG_correct, fastI_correct, fast_small_check,
  PC LEAN_EXIT=0, 3.08 s, standard axioms only.

No sorryAx in any of these verified reports.
Their DOAM source commit is 887e3a4d64a5c9e81d9e86f85b501041188876ba.
CI initially failed because the root LiftingCore file was
compiled from a nested directory. Corrected in DOAM commit
0d77b19f4b9a25b04c9b72d4ce30f7579d636dd8; new CI
49159661236 was in progress at the end of this audit.
The four files here and LiftingCore are copies of the verified sources;
reproduce using the DOAM research/global-separation workflow at that
pinned commit (other imported dependencies reside there).

## Still a draft
ArchiveBoundCore.lean.draft.txt: proposed composition of the
modulo-48 gate, small prefix, five prime-power uniqueness
conditions, CRT and 256 exclusions. Its compilation was
stopped after prolonged computation without an exit verdict.
ArchiveConstants.lean.draft.txt: earlier version with the
actual decimal r,M literals; its computation was also stopped.
Neither file is a checked theorem. Do not count as PASS.
Even if the composition passes, the five huge modular value
checks and concrete input hypotheses still need Lean verification.
The independent Python/FLINT replay remains valid evidence,
not a substitute for kernel verification.

See ../vojta-specialization/ for the candidate typed input and
remaining geometric obligations. No new effective upper cutoff
or global zero exclusion is claimed.

## Subsequent verified composition
The prior draft is superseded by ArchiveBoundCore.lean (standard axioms only) and ConcreteArchiveNative.lean (compiler-trusted finite checks). See CONCRETE_ARCHIVE.md for exact verification status. DOAM commit 1c5ef27499925fafc26e18e9fb3b6209c57b2280.

# Concrete archived lower bound (2026-12-13)

The target is the exact r+256*M in the pinned archive
Proszeopomoc/skolem-new-hard-order6@ff766aa944a0a08a1e42662393f6bc2bf68d591b.
M=2^4096*3^2048*5^4096*7^2048*13^4096.
The bound has 11370 digits and bit length 37768.

ArchiveBoundCore.lean was repaired by replacing the fixed huge
exponents in the CRT combination lemma with symbolic exponents.
Small-prefix exclusion uses fast modular exponentiation.
Local Lean 4.35.0: exit 0, 4.40 s; small_prefix, archive_class
and certified_lower depend only on standard axioms.
The theorem certified_lower exposes ArchiveData and ArchivedChecks.

ConcreteBridgeCore.lean: exit 0, 3.13 s; all three printed
theorems standard axioms only. These connect the fast
modular checks to the exact original Gaussian expression.

ConcreteArchiveNative.lean instantiates the actual archived
r,M and Hensel roots. The generator reads vector-crt/report.json
and computes the roots, then embeds all exact decimal literals.
Local Lean: exit 0, 16.48 s; no sorryAx.
no_zero_below proves hard(n)!=0 for n<lower.
Its arithmetic premises were discharged with native_decide.
The printed axioms include 18 generated native_decide axioms
in no_zero_below (nine ArchiveData, nine ArchivedChecks), in
addition to the standard axioms. lower_exact and lower_bits
each have another native_decide axiom. Thus this is a
compiler-trusted concrete Lean certificate, NOT a proof using
only the kernel and standard axioms. Independent Python/FLINT
replay at the pinned archive verifies the same premises.
Do not claim zero additional axioms or a kernel-only proof.
The symbolic inference is kernel-checked without those axioms.
No change to the numeric lower or upper bounds.

Reproduction: pinned Lean 4.35.0, linked research check
chain as in checks.yml, including ArchiveBoundCore and
ConcreteBridgeCore, then lean ConcreteArchiveNative.lean.
The checked generated file is committed, so the generator
is optional for replay. To regenerate, give the path to the
archive's report.json to generate_concrete_archive.py.

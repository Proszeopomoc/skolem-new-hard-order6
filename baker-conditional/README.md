# Baker-conditional zero exclusion for New Hard (Lean 4, 2026-12-18)

Target: SKOLEM-tool "New Hard" order six,
u(n) = n + 68 Re((8+i)^n) + 2 Re((4+i)(-4+7i)^n), 76, 499, 4134, ...

## Main theorem (machine-checked, standard axioms only)

    BakerConditional.no_zero_of_abc
      (rad : Nat → Nat) (laws : RadicalLaws rad)
      (abc : AbcTenNinths rad (2^257)) : ∀ n, hard n ≠ 0

AbcTenNinths rad H: every coprime a+b=c with c ≥ 4^H has c^9 < rad(abc)^10.
RadicalLaws: the repository's explicit five-field interface to the
natural radical (to be instantiated, e.g. from Mathlib). Neither is an axiom.

Pieces:
- LowerBound257.no_zero_below: no zero for n < 2^257. The Lean kernel
  evaluates the binary candidate digits (structural fast exponentiation)
  and finds digit 255 ≠ digit 256; with BinaryOrbit.exact_digits this
  excludes every n < D 255 = 2^257. About 50 s, no native_decide.
- AbcSide.hard_upper_from_abc: the existing repository bridge
  (HardABCBridge.lean) from the zero triple k^2+w^2 = 13^n N(D);
  rebuilt under namespace AbcSide only to avoid a name clash.
- BakerConditional.hard_agree: both definitions of hard coincide.
- DescentStep.lean: the Frobenius descent step of SCHANUEL_LOW_DESCENT.md
  (split: u(p+m) ≡ m+S(m+1); inert: u(p+m+1) ≡ (m+1)+65 S(m) mod p),
  proved from the Frobenius congruences taken as explicit hypotheses;
  checked instances p = 17 (split) and p = 7 (inert).

## From Baker's explicit abc conjecture to AbcTenNinths (paper lemma)

Baker: c < (6/5) N (log N)^w / w!, N = rad(abc), w = ω(N).
Since (log N)^w/w! ≤ N, c < 1.2 N^2, so c ≥ 4^(2^257) gives
log log N ≥ 177.77. Robin: w ≤ 1.3841 log N / log log N; with
w! ≥ (w/e)^w and (eL/x)^x increasing for x < L = log N,
(log N)^w/w! ≤ N^0.0456. Hence c < 1.2 N^1.0456 < N^(10/9).
Not formalized (Robin's bound is not in this library).

## Reproduce

    bash build.sh      # Lean 4.34.1 on PATH, no Mathlib, about 70 s; sources in src/

Expected: every module PASS, and the axiom lines
[propext, Classical.choice, Quot.sound] for no_zero_below,
no_zero_of_abc and the DescentStep theorems.

## Scope and honesty notes

- Conditional on Baker's explicit abc conjecture (open), or on any abc
  bound with exponent 10/9 for c ≥ 4^(2^257).
- No dependence on the archived 2^37767 lower bound or on native_decide.
- ZeroPhase.lean still uses native_decide for its own theorems
  (zero_phase); the results above do not depend on them (see axioms).
- Not a solution of the Skolem problem at order six.
Sources copied from Proszeopomoc/doam-engine, branch research/global-separation
(commit f9d454b); the Abc*.lean files are the repository abc chain with the
namespace renamed GlobalSeparation -> AbcSide. Attribution: doam-engine
research/global_separation/ATTRIBUTION.md (Claude wrote LowerBound257,
BakerConditional, DescentStep; the rest is the author's work with ChatGPT).

Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026, CC BY 4.0, AI label ai-derived). Public mirror: https://github.com/Proszeopomoc/skolem-order6-lean/tree/new-hard-baker-conditional

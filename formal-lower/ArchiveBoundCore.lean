import ArchiveCRTCore
import FastModCore
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 256
namespace DOAMArchiveBound
open GlobalSeparation DOAMArchiveCRT DOAMFinitePrefix

structure ArchiveData (r M : Nat) : Prop where
  factor : M=2^4096*3^2048*5^4096*7^2048*13^4096
  gate : r%48=4
  range : 0<r ∧ r<M
  r11 : r%264=100
  m11 : M%264=240
  r17 : r%272=20
  m17 : M%272=256
  r19 : r%2280=1204
  m19 : M%2280=1920

def fmhard (p : Int) (n : Nat) : Int :=
  ((n:Int)+68*(DOAMFastMod.fastG p ⟨8,1⟩ n).re+
    2*(mul ⟨4,1⟩ (DOAMFastMod.fastG p ⟨-4,7⟩ n)).re)%p

theorem fmhard_eq (p : Int) (n : Nat) : fmhard p n=mhard p n := by
  simp [fmhard,mhard,DOAMFastMod.fastG_correct,mgp_correct]

theorem gate_table : ∀ j : Fin 48, mhard 48 j.val=0 → j.val=4 := by decide +kernel
theorem gate (n : Nat) (hz : hard n=0) : n%48=4 := by
  have H := period_reduce_zero 48 48 n (by decide)
    (close_of_mod 48 _ 48 (by decide +kernel) (by decide))
    (close_of_mod 48 _ 48 (by decide +kernel) (by decide)) hz
  exact gate_table ⟨n%48,Nat.mod_lt _ (by decide)⟩ H

theorem small_table_fast : ∀ j : Fin 86,
    fmhard 11 ((4+48*j.val)%264) ≠0 ∨
    fmhard 17 ((4+48*j.val)%272) ≠0 := by decide +kernel

theorem small_table (j : Fin 86) :
    mhard 11 ((4+48*j.val)%264) ≠0 ∨
    mhard 17 ((4+48*j.val)%272) ≠0 := by
  simpa only [fmhard_eq] using small_table_fast j

theorem small_prefix (n : Nat) (hn : n<4096) : hard n≠0 := by
  intro hz
  have H := gate n hz
  have E : n=4+48*(n/48) := by omega
  have J : n/48<86 := by omega
  have A := period_reduce_zero 11 264 n (by decide)
    (close_of_mod 11 _ 264 (by decide +kernel) (by decide))
    (close_of_mod 11 _ 264 (by decide +kernel) (by decide)) hz
  have B := period_reduce_zero 17 272 n (by decide)
    (close_of_mod 17 _ 272 (by decide +kernel) (by decide))
    (close_of_mod 17 _ 272 (by decide +kernel) (by decide)) hz
  have T := small_table ⟨n/48,J⟩
  have E1 : (4+48*(n/48))%264=n%264 := by rw [← E]
  have E2 : (4+48*(n/48))%272=n%272 := by rw [← E]
  change mhard 11 ((4+48*(n/48))%264)≠0 ∨ mhard 17 ((4+48*(n/48))%272)≠0 at T
  rw [E1,E2] at T
  rcases T with h|h
  · exact h A
  · exact h B

theorem seed (p : Int) (a : DOAMLift.G)
    (hr : ((DOAMLift.gp a 48).re-1)%p=0) (hi : (DOAMLift.gp a 48).im%p=0) :
    DOAMLift.Cong p (DOAMLift.gp a 48) DOAMLift.one := by
  obtain ⟨x,hx⟩ := Int.dvd_iff_emod_eq_zero.mpr hr
  obtain ⟨y,hy⟩ := Int.dvd_iff_emod_eq_zero.mpr hi
  exact ⟨x,y,by change (DOAMLift.gp a 48).re=1+p*x; omega,
    by change (DOAMLift.gp a 48).im=0+p*y; omega⟩

theorem ordinary_unique (r : Nat) (r_gate : r%48=4) (p v l j : Nat) (hp : 0<p) (hL : 48=p^v*l)
    (hl : Nat.Coprime p l)
    (sa : DOAMLift.Cong ((p:Int)^(v+1)) (DOAMLift.gp ⟨8,1⟩ 48) DOAMLift.one)
    (sb : DOAMLift.Cong ((p:Int)^(v+1)) (DOAMLift.gp ⟨-4,7⟩ 48) DOAMLift.one)
    (n : Nat) (hz : hard n=0) (hr : (p:Int)^(v+j)∣hard r) :
    n%(p^(v+j))=r%(p^(v+j)) := by
  apply pair_mod p v l j hp hL hl ⟨8,1⟩ ⟨-4,7⟩ 68 0 8 (-2) sa sb n r
  · rw [gate n hz,r_gate]
  · rw [hard_readout,hz]; exact Int.dvd_zero _
  · rw [hard_readout]; exact hr

theorem crt_dvd (e2 e3 e5 e7 e13 M : Nat) (M_factor : M=2^e2*3^e3*5^e5*7^e7*13^e13) (x : Nat) (h2 : 2^e2∣x) (h3 : 3^e3∣x)
    (h5 : 5^e5∣x) (h7 : 7^e7∣x) (h13 : 13^e13∣x) : M∣x := by
  have c23 := Nat.Coprime.pow e2 e3 (by decide : Nat.Coprime 2 3)
  have c25 := Nat.Coprime.pow e2 e5 (by decide : Nat.Coprime 2 5)
  have c35 := Nat.Coprime.pow e3 e5 (by decide : Nat.Coprime 3 5)
  have c27 := Nat.Coprime.pow e2 e7 (by decide : Nat.Coprime 2 7)
  have c37 := Nat.Coprime.pow e3 e7 (by decide : Nat.Coprime 3 7)
  have c57 := Nat.Coprime.pow e5 e7 (by decide : Nat.Coprime 5 7)
  have c213 := Nat.Coprime.pow e2 e13 (by decide : Nat.Coprime 2 13)
  have c313 := Nat.Coprime.pow e3 e13 (by decide : Nat.Coprime 3 13)
  have c513 := Nat.Coprime.pow e5 e13 (by decide : Nat.Coprime 5 13)
  have c713 := Nat.Coprime.pow e7 e13 (by decide : Nat.Coprime 7 13)
  have H23 := c23.mul_dvd_of_dvd_of_dvd h2 h3
  have H235 := (c25.mul_left c35).mul_dvd_of_dvd_of_dvd H23 h5
  have H2357 := ((c27.mul_left c37).mul_left c57).mul_dvd_of_dvd_of_dvd H235 h7
  rw [M_factor]
  exact (((c213.mul_left c313).mul_left c513).mul_left c713).mul_dvd_of_dvd_of_dvd H2357 h13

theorem dvd_difference (q x y : Nat) (hxy : x≤y) (h : x%q=y%q) : q∣y-x := by
  have A := Nat.mod_le x q
  have B := Nat.mod_le y q
  have E : y-x=(y-y%q)-(x-x%q) := by omega
  rw [E]
  exact Nat.dvd_sub (Nat.dvd_sub_mod y) (Nat.dvd_sub_mod x)

theorem combined (e2 e3 e5 e7 e13 r M : Nat) (hR : r<M) (factor : M=2^e2*3^e3*5^e5*7^e7*13^e13) (n : Nat) (h2 : n%2^e2=r%2^e2) (h3 : n%3^e3=r%3^e3)
    (h5 : n%5^e5=r%5^e5) (h7 : n%7^e7=r%7^e7)
    (h13 : n%13^e13=r%13^e13) : n%M=r := by
  by_cases hn : r≤n
  · obtain ⟨t,ht⟩ := crt_dvd e2 e3 e5 e7 e13 M factor (n-r)
      (dvd_difference _ _ _ hn h2.symm) (dvd_difference _ _ _ hn h3.symm)
      (dvd_difference _ _ _ hn h5.symm) (dvd_difference _ _ _ hn h7.symm)
      (dvd_difference _ _ _ hn h13.symm)
    have E : n=r+M*t := by omega
    rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hR]
  · obtain ⟨t,ht⟩ := crt_dvd e2 e3 e5 e7 e13 M factor (r-n)
      (dvd_difference _ _ _ (by omega) h2) (dvd_difference _ _ _ (by omega) h3)
      (dvd_difference _ _ _ (by omega) h5) (dvd_difference _ _ _ (by omega) h7)
      (dvd_difference _ _ _ (by omega) h13)
    have H : t≠0 := by intro H; rw [H,Nat.mul_zero] at ht; omega
    have D := Nat.mul_le_mul_left M (show 1≤t by omega)
    rw [Nat.mul_one,← ht] at D
    omega

-- These five finite congruences are the only remaining computational
-- premises of the archived certificate. The independent Python/FLINT
-- replay checks all five. They are NOT axioms of this module.
structure ArchivedChecks (r : Nat) (I J : Int) : Prop where
  ordinary2 : (2:Int)^4096∣hard r
  ordinary3 : (3:Int)^2048∣hard r
  ordinary7 : (7:Int)^2048∣hard r
  root5 : (5:Int)^4096∣I*I+1
  base5 : (5:Int)∣I-2
  value5 : (5:Int)^4096∣split5 I r
  root13 : (13:Int)^4096∣J*J+1
  base13 : (13:Int)∣J-5
  value13 : (13:Int)^4096∣split13 J r

theorem archive_class (r M : Nat) (data : ArchiveData r M) (I J : Int) (cert : ArchivedChecks r I J) (n : Nat)
    (hz : hard n=0) : n%M=r := by
  have hn : 4096≤n := by
    by_cases h : n<4096
    · exact False.elim (small_prefix n h hz)
    · omega
  have h2 := ordinary_unique r data.gate 2 4 3 4092 (by decide) (by decide) (by decide)
    (seed 32 _ (by decide) (by decide)) (seed 32 _ (by decide) (by decide)) n hz cert.ordinary2
  have h3 := ordinary_unique r data.gate 3 1 16 2047 (by decide) (by decide) (by decide)
    (seed 9 _ (by decide) (by decide)) (seed 9 _ (by decide) (by decide)) n hz cert.ordinary3
  have h7 := ordinary_unique r data.gate 7 0 48 2048 (by decide) (by decide) (by decide)
    (seed 7 _ (by decide) (by decide)) (seed 7 _ (by decide) (by decide)) n hz cert.ordinary7
  have hg : n%48=r%48 := by rw [gate n hz,data.gate]
  have h5 := split5_unique I n r hn hg cert.root5 cert.base5 hz cert.value5
  have h13 := split13_unique J n r hn hg cert.root13 cert.base13 hz cert.value13
  exact combined 4096 2048 4096 2048 4096 r M data.range.2 data.factor n h2 h3 h5 h7 h13

theorem lower_from_class (r M : Nat) (data : ArchiveData r M) (n : Nat)
    (hc : n%M=r) (hz : hard n=0) : r+256*M≤n := by
  have E : n=r+(n/M)*M := by rw [Nat.mul_comm,← hc]; exact (Nat.mod_add_div n M).symm
  have j : 256≤n/M := by
    by_cases h : n/M<256
    · exact False.elim (exclude256 r M (n/M) h data.r11 data.m11 data.r17 data.m17
          data.r19 data.m19 (by rw [← E]; exact hz))
    · omega
  have H := Nat.mul_le_mul_right M j
  omega

theorem certified_lower (r M : Nat) (data : ArchiveData r M) (I J : Int)
    (cert : ArchivedChecks r I J) (n : Nat) (hz : hard n=0) : r+256*M≤n :=
  lower_from_class r M data n (archive_class r M data I J cert n hz) hz

end DOAMArchiveBound
#print axioms DOAMArchiveBound.small_prefix
#print axioms DOAMArchiveBound.archive_class
#print axioms DOAMArchiveBound.certified_lower

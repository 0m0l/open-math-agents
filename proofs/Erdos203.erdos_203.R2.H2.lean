import OMAReductions.R_Erdos203_erdos_203_R2
import Mathlib.Data.Nat.ChineseRemainder

/-! Combine the supplied local roots, impose the class 1 modulo 6, and then
translate by a full period to put all the prime divisors below the power. -/

open Finset

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2.H2 := by
  intro D n p alpha beta r hD hp h6 hinj hlocal
  let P := ∏ i, p i
  have hP : P.Coprime 6 :=
    Nat.coprime_prod_left_iff.mpr fun i _ => (hp i).coprime_iff_not_dvd.mpr (h6 i)
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset r p univ
    (fun i _ => (hp i).ne_zero)
    (fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij))
  obtain ⟨b, hb, hb₆⟩ := Nat.chineseRemainder hP a 1
  let x := b + P * 6
  have hPpos : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have hx : 5 ≤ x := by dsimp [x]; omega
  have hx₆ : x ≡ 1 [MOD 6] := by
    simpa [x, Nat.ModEq] using hb₆
  have hcop : x.Coprime 6 := Nat.coprime_of_mul_modEq_one 1 (by simpa using hx₆)
  refine ⟨x, hx, hcop, ?_, ?_⟩
  · intro i
    have hi : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    have hle := Nat.le_of_dvd hPpos hi
    have hlt : p i < x := by dsimp [x]; omega
    exact hlt.trans_le ((pow_one x).ge.trans (Nat.pow_le_pow_right (by omega) hD))
  · intro i
    have hi : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    have hxP : x ≡ b [MOD P] := by simp [Nat.ModEq, x]
    have hxr := ((hxP.trans hb).of_dvd hi).trans (ha i (mem_univ i))
    have hpoly := ((hxr.pow D).mul_left (2 ^ alpha i * 3 ^ beta i)).add_right 1
    exact (hpoly.dvd_iff (dvd_refl _)).mpr (hlocal i)


import OMAReductions.R_oeis_a145040_R1
import Mathlib

namespace WangHalf

lemma half_mersenne (m : ℕ) (hm : 1 ≤ m) : (2 ^ m - 1) / 2 = 2 ^ (m - 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have : 0 < 2 ^ k := by positivity
  omega

end WangHalf

theorem OMA.solution : OMA.R_oeis_a145040_R1.H1 := by
  unfold OMA.R_oeis_a145040_R1.H1
  intro n hn
  obtain ⟨hnp, hqp, hq120⟩ := hn
  unfold OMA.S_oeis_a145040.M
  have hn2 := hnp.two_le
  have hhalf := WangHalf.half_mersenne n (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ n - 1 := ⟨_, rfl⟩
  rw [← hq] at hqp hq120 hhalf ⊢
  have h120 : Nat.factorial 5 = 120 := by decide
  rw [h120] at hq120
  haveI : Fact q.Prime := ⟨hqp⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hq2 : q ≠ 2 := by omega
  have hq5 : q % 5 = 1 := by omega
  have key : IsSquare ((q : ℕ) : ZMod 5) ↔ IsSquare ((5 : ℕ) : ZMod q) :=
    ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num) hq2
  have hsq5 : IsSquare ((5 : ℕ) : ZMod q) := by
    rw [← key, ← ZMod.natCast_mod q 5, hq5]
    exact ⟨1, by norm_num⟩
  have h5ne : ((5 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by norm_num) h0
    omega
  have he := (ZMod.euler_criterion q h5ne).mp hsq5
  rw [hhalf] at he
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact_mod_cast he

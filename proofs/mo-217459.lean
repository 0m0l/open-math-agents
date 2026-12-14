import OMAStatements.S_mo_217459
import Mathlib

-- Problem: c1^2 > 2 c2 for complete intersection surfaces (MathOverflow 217459, comments)
-- Credit: @yhay81
-- 2 h₂ = s² + ∑ dᵢ² and 2 C(n+1,2) = (n+1) n give c₁² - 2c₂ = (n+1-∑dᵢ²) D with D > 0;
-- ∑ dᵢ² = n - 2 if all dᵢ = 1 and ≥ n + 1 otherwise.

namespace OMA.S_mo_217459.Pf

lemma two_h2 {m : ℕ} (f : Fin m → ℤ) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i * f j =
      (∑ i, f i) ^ 2 + ∑ i, f i ^ 2 := by
  simp only [Finset.sum_filter]
  have hswap : ∑ i, ∑ j, (if i ≤ j then f i * f j else 0) =
      ∑ i, ∑ j, (if j ≤ i then f i * f j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hpt : ∀ i j : Fin m, (if i ≤ j then f i * f j else 0) + (if j ≤ i then f i * f j else 0) =
      f i * f j + (if i = j then f i * f j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h.le, not_le.mpr h, h.ne]
    · subst h; simp
    · simp [h.le, not_le.mpr h, h.ne']
  rw [two_mul]
  nth_rw 2 [hswap]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, sq, Finset.sum_mul_sum]

lemma choose_two (n : ℕ) : ((n + 1).choose 2 : ℤ) * 2 = ((n : ℤ) + 1) * n := by
  have : (n + 1).choose 2 * 2 = (n + 1) * n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_mul, ih]
      ring
  exact_mod_cast this

end OMA.S_mo_217459.Pf

open OMA.S_mo_217459 OMA.S_mo_217459.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_217459.main := by
  intro n d hn hd
  have hid : c1sq n d - 2 * c2 n d = ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) := by
    have h1 := two_h2 (fun i => (d i : ℤ))
    have h2 := choose_two n
    simp only [c1sq, c2]
    linear_combination (-(∏ i, (d i : ℤ))) * h1 + (-(∏ i, (d i : ℤ))) * h2
  refine ⟨hid, ?_⟩
  have hD : (0 : ℤ) < ∏ i, (d i : ℤ) :=
    Finset.prod_pos fun i _ => by have := hd i; positivity
  have hiff : 2 * c2 n d < c1sq n d ↔ ∑ i, (d i : ℤ) ^ 2 < (n : ℤ) + 1 := by
    constructor
    · intro h
      have : 0 < ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) := by linarith
      have := (pos_of_mul_pos_left this hD.le)
      linarith
    · intro h
      have : 0 < ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) :=
        mul_pos (by linarith) hD
      linarith
  rw [hiff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hj2 : 2 ≤ d j := by have := hd j; omega
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (n - 2))),
        (1 : ℤ) + (if i = j then 3 else 0) ≤ (d i : ℤ) ^ 2 := by
      intro i _
      by_cases hij : i = j
      · subst hij; simp; nlinarith
      · simp [hij]; have := hd i; nlinarith
    have hs := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs
    simp at hs
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by push_cast [Nat.cast_sub hn]; ring
    linarith
  · intro h
    have : ∑ i, (d i : ℤ) ^ 2 = ∑ _i : Fin (n - 2), (1 : ℤ) :=
      Finset.sum_congr rfl fun i _ => by rw [h i]; norm_num
    rw [this]
    simp

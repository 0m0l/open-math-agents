import OMAStatements.S_mo_226619
import Mathlib
-- Credit: @pankajarm

open scoped Matrix

namespace X213b

open OMA.S_mo_226619

theorem two_ne (n : ℕ) (hn : 2 ≤ n) : (2 : ZMod (n + 1)) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod (n + 1)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem one_ne (n : ℕ) (hn : 2 ≤ n) : (1 : ZMod (n + 1)) ≠ 0 := by
  intro h
  apply two_ne n hn
  linear_combination 2 * h

theorem row (n : ℕ) (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) :
    (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
  have h1 : i + 1 ≠ i := fun h => one_ne n hn (by linear_combination h)
  have h2 : i - 1 ≠ i := fun h => one_ne n hn (by linear_combination -h)
  have h3 : i + 1 ≠ i - 1 := fun h => two_ne n hn (by linear_combination h)
  have hp : ∀ j, affineCartanA n i j * v j =
      ((if j = i then 2 * v j else 0) + (if j = i + 1 then -v j else 0)) +
        (if j = i - 1 then -v j else 0) := by
    intro j
    simp only [affineCartanA]
    by_cases hji : j = i
    · subst hji
      simp [h1.symm, h2.symm]
    · by_cases hj1 : j = i + 1
      · subst hj1
        simp [h1, h3, one_ne n hn]
      · by_cases hj2 : j = i - 1
        · subst hj2
          simp [h2, h3.symm, h2.symm]
        · simp [hji, hj1, hj2, Ne.symm hji]
  simp only [Matrix.mulVec, dotProduct, hp, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem quad (n : ℕ) (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) :
    dotProduct v (affineCartanA n *ᵥ v) = ∑ i, (v i - v (i + 1)) ^ 2 := by
  simp only [dotProduct, row n hn]
  have e1 : ∑ i, v (i + 1) ^ 2 = ∑ i, v i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have e2 : ∑ i, v i * v (i - 1) = ∑ i, v (i + 1) * v i :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => by simp)).symm
  have : ∑ i, (v i - v (i + 1)) ^ 2 =
      ∑ i, v i ^ 2 + ∑ i, v (i + 1) ^ 2 - 2 * ∑ i, v i * v (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, e1]
  have : ∑ i, v i * (2 * v i - v (i + 1) - v (i - 1)) =
      2 * ∑ i, v i ^ 2 - ∑ i, v i * v (i + 1) - ∑ i, v i * v (i - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, e2]
  have : ∑ i, v (i + 1) * v i = ∑ i, v i * v (i + 1) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [this]
  ring

theorem const_of (n : ℕ) (v : ZMod (n + 1) → ℝ) (h : ∀ i, v i = v (i + 1)) :
    ∀ i, v i = v 0 := by
  have hk : ∀ k : ℕ, v (k : ZMod (n + 1)) = v 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← h, ih]
  intro i
  have := hk i.val
  rwa [ZMod.natCast_zmod_val] at this

theorem ker_eq (n : ℕ) (hn : 2 ≤ n) :
    LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) := by
  ext v
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have h0 : ∑ i, (v i - v (i + 1)) ^ 2 = 0 := by
      rw [← quad n hn, hv]; simp
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0
    have hc : ∀ i, v i = v (i + 1) := fun i => by
      have := hall i (Finset.mem_univ _)
      have : v i - v (i + 1) = 0 := by simpa using this
      linarith
    refine ⟨v 0, ?_⟩
    funext i
    simp [const_of n v hc i]
  · rintro ⟨a, rfl⟩
    funext i
    rw [row n hn]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply]
    ring

theorem sol (n : ℕ) (hn : 2 ≤ n) :
      (affineCartanA n).IsSymm ∧
      (∀ v : ZMod (n + 1) → ℝ, 0 ≤ dotProduct v (affineCartanA n *ᵥ v)) ∧
      LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
        Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (affineCartanA n))) = 1 := by
  refine ⟨?_, ?_, ker_eq n hn, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, affineCartanA]
    have e1 : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
      constructor
      · rintro (h | h)
        · right; rw [h]; ring
        · left; rw [h]; ring
      · rintro (h | h)
        · right; rw [h]; ring
        · left; rw [h]; ring
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
      by_cases h' : j = i + 1 ∨ j = i - 1
      · rw [if_pos h', if_pos (e1.mpr h')]
      · rw [if_neg h', if_neg (fun hh => h' (e1.mp hh))]
  · intro v
    rw [quad n hn]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · rw [ker_eq n hn, finrank_span_singleton]
    intro h
    have := congrFun h 0
    simp at this

end X213b

theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  exact X213b.sol n hn

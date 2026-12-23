import OMAStatements.S_mo_244041

open OMA.S_mo_244041

namespace OMA.P_mo_244041

@[simp] lemma ray_zero (k : ℤ) : ray k 0 = (1, 0) := rfl
@[simp] lemma ray_one (k : ℤ) : ray k 1 = (0, 1) := rfl
@[simp] lemma ray_two (k : ℤ) : ray k 2 = (-1, k) := rfl
@[simp] lemma ray_three (k : ℤ) : ray k 3 = (0, -1) := rfl

lemma weak_eq (k : ℤ) : weakData k = ({(0, 0)}, 1) := by
  unfold weakData
  congr 1
  ext m
  change (∀ i : Fin 4, i ≠ 1 → pair m (ray k i) = 0) ↔ m = (0, 0)
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h3 := h 3 (by decide)
    norm_num [pair] at h0 h3
    exact Prod.ext h0 (by omega)
  · rintro rfl i hi
    simp [pair]

lemma inter_eq (k : ℤ) (J : Fin 4 → ℤ) :
    intersects k J ↔ J = ![1, -k, 1, 0] := by
  constructor
  · rintro ⟨h0, h2, h3, h⟩
    have h1 := h (0, 1)
    norm_num [Fin.sum_univ_four, pair, h0, h2, h3] at h1
    funext i
    fin_cases i
    · exact h0
    · change J 1 = -k
      omega
    · exact h2
    · exact h3
  · rintro rfl
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro m
    norm_num [Fin.sum_univ_succ, ray, pair] <;> ring

end OMA.P_mo_244041

open OMA.P_mo_244041

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  constructor
  · intro k
    refine ⟨?_, ?_, weak_eq k, inter_eq k, ?_⟩
    · intro i
      fin_cases i
      · change det2 (ray k 0) (ray k 1) = 1
        norm_num [det2]
      · change det2 (ray k 1) (ray k 2) = 1
        norm_num [det2]
      · change det2 (ray k 2) (ray k 3) = 1
        norm_num [det2]
      · change det2 (ray k 3) (ray k 0) = 1
        norm_num [det2]
    · intro x y
      by_cases hx : 0 ≤ x
      · by_cases hy : 0 ≤ y
        · exact ⟨0, x, y, hx, hy, by norm_num [show (0 : Fin 4) + 1 = 1 from rfl], by norm_num [show (0 : Fin 4) + 1 = 1 from rfl]⟩
        · refine ⟨3, -y, x, by linarith, hx, ?_, ?_⟩ <;>
            norm_num [show (3 : Fin 4) + 1 = 0 from rfl]
      · by_cases hy : 0 ≤ y + x * (k : ℝ)
        · refine ⟨1, y + x * (k : ℝ), -x, hy, by linarith, ?_, ?_⟩ <;>
            norm_num [show (1 : Fin 4) + 1 = 2 from rfl] <;> ring
        · refine ⟨2, -x, -(x * (k : ℝ)) - y, by linarith, by linarith, ?_, ?_⟩ <;>
            norm_num [show (2 : Fin 4) + 1 = 3 from rfl] <;> ring
    · intro J hJ hk n m
      rw [(inter_eq k J).mp hJ]
      have hsum : 0 ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg (fun i _ => Int.natCast_nonneg (m i))
      change -k ≠ _
      omega
  · rintro ⟨rule, h⟩
    have h1 := h 1 (by decide) _ ((inter_eq 1 _).mpr rfl)
    have h2 := h 2 (by decide) _ ((inter_eq 2 _).mpr rfl)
    rw [weak_eq] at h1 h2
    change rule ({(0, 0)}, 1) = -1 at h1
    change rule ({(0, 0)}, 1) = -2 at h2
    omega

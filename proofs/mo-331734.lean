import OMAStatements.S_mo_331734
import Mathlib
-- Credit: @pankajarm

namespace OMA.T331734b

open PowerSeries

/-- Explicit inverse of `(X + C c)^(m+1)`. -/
lemma coeff_inv_pow {k : Type} [Field k] (c : k) (hc : c ≠ 0) (m n : ℕ) :
    coeff n (((X + C c) ^ (m + 1))⁻¹ : k⟦X⟧) =
      ((m + n).choose m : k) * ((-c⁻¹) ^ n * (c⁻¹) ^ (m + 1)) := by
  have h1 : (X + C c : k⟦X⟧) = C c * rescale (-c⁻¹) (1 - X) := by
    rw [map_sub, map_one, rescale_X, mul_sub, ← mul_assoc, ← map_mul]
    simp [hc]; ring
  have h2 : ((1 - X : k⟦X⟧) ^ (m + 1)) * mk (fun n => ((m + n).choose m : k)) = 1 := by
    rw [mul_comm]; exact mk_add_choose_mul_one_sub_pow_eq_one k m
  have h3 : ((X + C c : k⟦X⟧) ^ (m + 1)) *
      (C ((c⁻¹) ^ (m + 1)) * rescale (-c⁻¹) (mk (fun n => ((m + n).choose m : k)))) = 1 := by
    rw [h1, mul_pow, ← map_pow, ← map_pow, mul_mul_mul_comm, ← map_mul, ← map_mul, h2]
    rw [← mul_pow, mul_inv_cancel₀ hc]; simp
  have h4 : constantCoeff ((X + C c : k⟦X⟧) ^ (m + 1)) ≠ 0 := by
    simp [hc]
  rw [(PowerSeries.inv_eq_iff_mul_eq_one h4).2 (by rw [mul_comm]; exact h3)]
  rw [coeff_C_mul, coeff_rescale, coeff_mk]; ring

lemma choose_zero_iff {k : Type} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] (a b : ℕ)
    (ha : a + 1 < p) (hb : b + 1 < p) : (((a + b).choose a : ℕ) : k) = 0 ↔ p ≤ a + b := by
  rw [CharP.cast_eq_zero_iff k p]
  constructor
  · intro h
    have h2 : p ∣ (a + b).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    exact hp.dvd_factorial.1 h2
  · intro h
    exact hp.dvd_choose_add (by omega) (by omega) h

lemma two {k : Type} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] (e : Fin 2 → ℕ)
    (he : ∀ i, 1 < e i ∧ e i < p) (P : Fin 2 → k) (hP : Function.Injective P) :
    (∀ j, OMA.S_mo_331734.res e P j = 0) ↔ p + 2 ≤ e 0 + e 1 := by
  obtain ⟨a, ha⟩ : ∃ a, e 0 = a + 1 := ⟨e 0 - 1, by have := he 0; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, e 1 = b + 1 := ⟨e 1 - 1, by have := he 1; omega⟩
  have h01 : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (fun h => by simpa using hP h)
  have h10 : P 1 - P 0 ≠ 0 := sub_ne_zero.2 (fun h => by simpa using hP h)
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have h0 := he 0
  have h1 := he 1
  have key0 : OMA.S_mo_331734.res e P 0 = 0 ↔ p ≤ b + a := by
    rw [OMA.S_mo_331734.res, e0, Finset.prod_singleton, hb, coeff_inv_pow _ h01, ha,
      Nat.add_sub_cancel, ← choose_zero_iff (k := k) p hp b a (by omega) (by omega)]
    simp [h01]
  have key1 : OMA.S_mo_331734.res e P 1 = 0 ↔ p ≤ a + b := by
    rw [OMA.S_mo_331734.res, e1, Finset.prod_singleton, ha, coeff_inv_pow _ h10, hb,
      Nat.add_sub_cancel, ← choose_zero_iff (k := k) p hp a b (by omega) (by omega)]
    simp [h10]
  rw [Fin.forall_fin_two, key0, key1]
  omega

lemma coeff_one_inv {k : Type} [Field k] (F : k⟦X⟧) (hF : constantCoeff F ≠ 0)
    (h : coeff 1 F⁻¹ = 0) : coeff 1 F = 0 := by
  have h1 := congrArg (coeff 1) (PowerSeries.mul_inv_cancel F hF)
  rw [coeff_mul, Finset.Nat.antidiagonal_succ] at h1
  simp [h, coeff_one] at h1
  exact h1.resolve_right hF

lemma three {k : Type} [Field k] [CharP k 5] (x y z : k) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : coeff 1 (((X + C x) ^ 2)⁻¹ * (((X + C y) ^ 2)⁻¹ * ((X + C z) ^ 4)⁻¹) : k⟦X⟧) = 0) :
    y * z + x * z + 2 * x * y = 0 := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k 5 2).1 (by exact_mod_cast h)
    omega
  have e : (((X + C x) ^ 2)⁻¹ * (((X + C y) ^ 2)⁻¹ * ((X + C z) ^ 4)⁻¹) : k⟦X⟧)
      = ((X + C z) ^ 4 * (X + C y) ^ 2 * (X + C x) ^ 2)⁻¹ := by
    rw [PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev]
  rw [e] at h
  have h3 := coeff_one_inv _ (by simp [hx, hy, hz]) h
  simp [pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X, coeff_C] at h3
  have h4 : 2 * (x * y * z ^ 3) * (y * z + x * z + 2 * x * y) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h4).resolve_left (by simp [hx, hy, hz, h2])

lemma four {k : Type} [Field k] [CharP k 5] (P : Fin 4 → k) (hP : Function.Injective P)
    (h : ∀ j, OMA.S_mo_331734.res ![2, 2, 2, 4] P j = 0) : False := by
  have ne : ∀ i j, i ≠ j → P i - P j ≠ 0 := fun i j hij => sub_ne_zero.2 (fun h => hij (hP h))
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [OMA.S_mo_331734.res, e0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h0
  rw [OMA.S_mo_331734.res, e1, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h1
  rw [OMA.S_mo_331734.res, e2, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h2
  have k0 := three _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) h0
  have k1 := three _ _ _ (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) h1
  have k2 := three _ _ _ (ne 2 0 (by decide)) (ne 2 1 (by decide)) (ne 2 3 (by decide)) h2
  have five : (5 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 5
  have s01 : (P 0 - P 1) * (P 0 + P 1 - 2 * P 3) = 0 := by
    linear_combination k1 - k0 + ((P 0 - P 1) * (P 0 + P 1 - 2 * P 3) + (P 0 - P 1) * (P 3 - P 2)) * five
  have s02 : (P 0 - P 2) * (P 0 + P 2 - 2 * P 3) = 0 := by
    linear_combination k2 - k0 + ((P 0 - P 2) * (P 0 + P 2 - 2 * P 3) + (P 0 - P 2) * (P 3 - P 1)) * five
  have t1 := (mul_eq_zero.1 s01).resolve_left (ne 0 1 (by decide))
  have t2 := (mul_eq_zero.1 s02).resolve_left (ne 0 2 (by decide))
  exact ne 1 2 (by decide) (by linear_combination t1 - t2)

end OMA.T331734b

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  refine ⟨fun e he => ⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨P, hP, h⟩
    exact (OMA.T331734b.two p hp e he P hP).1 h
  · have hP : Function.Injective (![0, 1] : Fin 2 → k) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨_, hP, (OMA.T331734b.two p hp e he _ hP).2 h⟩
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    rintro ⟨P, hP, h⟩
    exact OMA.T331734b.four P hP h

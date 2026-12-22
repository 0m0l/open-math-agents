import OMAStatements.S_mo_383627
import Mathlib

private theorem count44 :
    Fintype.card {w : Fin 4 → Fin 4 //
      w ≠ 0 ∧ Even ((Finset.univ.filter (fun i => w i ≠ 0)).card)} = 45 * 3 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  classical
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hp2 : p = 2 := by
    have h4 : p ∣ 2 ^ 2 := by
      have := dvd_pow_self p (n.ne_zero)
      rw [← hcard, hF] at this
      simpa using this
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4)
  subst hp2
  have hcube : ∀ x : F, x * x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hF] at this
      rw [← this]
      ring
  have hsum : ∀ v : Fin 4 → F, (∑ i, v i * v i ^ 2 = 0) ↔
      Even ((Finset.univ.filter (fun i => v i ≠ 0)).card) := by
    intro v
    simp_rw [hcube]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero_iff F 2, even_iff_two_dvd]
  obtain e0 := Fintype.equivFinOfCardEq hF
  let e : F ≃ Fin 4 := e0.trans (Equiv.swap (e0 0) 0)
  have he0 : ∀ x : F, e x = 0 ↔ x = 0 := by
    intro x
    have h00 : e 0 = 0 := by simp [e]
    constructor
    · intro hx
      exact e.injective (hx.trans h00.symm)
    · rintro rfl
      exact h00
  have hne : ∀ v : Fin 4 → F, v ≠ 0 ↔ (fun i => e (v i)) ≠ 0 := by
    intro v
    apply not_congr
    constructor
    · rintro rfl
      funext i
      exact (he0 0).mpr rfl
    · intro h
      funext i
      exact (he0 (v i)).mp (congrFun h i)
  have hfilt : ∀ v : Fin 4 → F, (Finset.univ.filter (fun i => v i ≠ 0)) =
      (Finset.univ.filter (fun i => e (v i) ≠ 0)) := by
    intro v
    ext i
    simp [he0]
  rw [← count44]
  apply Fintype.card_congr
  refine (Equiv.arrowCongr (Equiv.refl (Fin 4)) e).subtypeEquiv ?_
  intro v
  rw [hsum, hne, hfilt]
  rfl

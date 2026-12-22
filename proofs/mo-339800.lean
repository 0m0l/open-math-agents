import OMAStatements.S_mo_339800
import Mathlib

namespace OMA.MO339800

open OMA.S_mo_339800

open OMA.S_mo_339800

theorem main' : 
    ∀ (d : ℕ) (_ : 4 ≤ d) (a : Fin d → ℂ), Function.Injective a →
    (∀ A B C D : ℂ, (∃ s t : ℂ, form a (A*s+B*t) (C*s+D*t) ≠ 0) →
      (single d (fun s t => form a (A*s+B*t) (C*s+D*t)) ↔ A*D-B*C = 0)) ∧
    (∀ s t : ℂ, form a 0 s = (1:ℂ) * (1*s+0*t)^d) ∧
    ¬ single d (form a)
    := by
  intro d hd a ha
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin d, i0 ≠ i1 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩
  have hne : a i0 ≠ a i1 := fun h => h01 (ha h)
  have hF : ∀ r u v : ℂ, OMA.S_mo_339800.form a (r*u) (r*v) = r^d * OMA.S_mo_339800.form a u v := by
    intro r u v
    show ∏ i, (r*v - a i * (r*u)) = r^d * ∏ i, (v - a i * u)
    rw [show (∏ i, (r*v - a i * (r*u))) = ∏ i, (r * (v - a i * u)) from Finset.prod_congr rfl (fun i _ => by ring)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hK : ∀ c l m : ℂ, (∀ x y : ℂ, OMA.S_mo_339800.form a x y = c * (l*x + m*y)^d) → c ≠ 0 → l = 0 ∧ m = 0 := by
    intro c l m h hc
    have z : ∀ i : Fin d, OMA.S_mo_339800.form a 1 (a i) = 0 := by
      intro i
      show ∏ j, (a i - a j * 1) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have q : ∀ i : Fin d, l + m * a i = 0 := by
      intro i
      have h1 := h 1 (a i)
      rw [z i] at h1
      have h2 : (l*1 + m * a i)^d = 0 := (mul_eq_zero.mp h1.symm).resolve_left hc
      have h3 := (pow_eq_zero_iff (by omega : d ≠ 0)).mp h2
      linear_combination h3
    have hm : m = 0 := by
      have h4 : m * (a i0 - a i1) = 0 := by linear_combination q i0 - q i1
      exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hne)
    refine ⟨?_, hm⟩
    have h5 := q i0
    rw [hm, zero_mul, add_zero] at h5
    exact h5
  refine ⟨?_, ?_, ?_⟩
  · rintro A B C D ⟨s0, t0, hnz⟩
    constructor
    · rintro ⟨c, l, m, hc, hlm, h⟩
      by_contra hdet
      have hinv : (A*D - B*C) * (A*D - B*C)⁻¹ = 1 := mul_inv_cancel₀ hdet
      obtain ⟨k1, k2⟩ := hK c ((l*D - m*C)*(A*D - B*C)⁻¹) ((m*A - l*B)*(A*D - B*C)⁻¹) (by
        intro x y
        have e1 : A*((D*x - B*y)*(A*D - B*C)⁻¹) + B*((-C*x + A*y)*(A*D - B*C)⁻¹) = x := by linear_combination x * hinv
        have e2 : C*((D*x - B*y)*(A*D - B*C)⁻¹) + D*((-C*x + A*y)*(A*D - B*C)⁻¹) = y := by linear_combination y * hinv
        have e3 : l*((D*x - B*y)*(A*D - B*C)⁻¹) + m*((-C*x + A*y)*(A*D - B*C)⁻¹) = (l*D - m*C)*(A*D - B*C)⁻¹ * x + (m*A - l*B)*(A*D - B*C)⁻¹ * y := by ring
        have h1 := h ((D*x - B*y)*(A*D - B*C)⁻¹) ((-C*x + A*y)*(A*D - B*C)⁻¹)
        simp only [e1, e2, e3] at h1
        exact h1) hc
      have k1b : l*D - m*C = 0 := (mul_eq_zero.mp k1).resolve_right (inv_ne_zero hdet)
      have k2b : m*A - l*B = 0 := (mul_eq_zero.mp k2).resolve_right (inv_ne_zero hdet)
      have hl : l = 0 := by
        have h6 : l * (A*D - B*C) = 0 := by linear_combination A * k1b + C * k2b
        exact (mul_eq_zero.mp h6).resolve_right hdet
      have hm : m = 0 := by
        have h6 : m * (A*D - B*C) = 0 := by linear_combination B * k1b + D * k2b
        exact (mul_eq_zero.mp h6).resolve_right hdet
      rcases hlm with hq | hq
      · exact hq hl
      · exact hq hm
    · intro hdet
      obtain ⟨u, hu⟩ : ∃ u : ℂ, u = A*s0+B*t0 := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : ℂ, v = C*s0+D*t0 := ⟨_, rfl⟩
      rw [← hu, ← hv] at hnz
      have hid : ∀ s t : ℂ, u*(C*s+D*t) = v*(A*s+B*t) := by
        intro s t
        rw [hu, hv]
        linear_combination (s0*t - t0*s) * hdet
      by_cases hu0 : u = 0
      · have hv0 : v ≠ 0 := by
          intro hv1
          apply hnz
          rw [hu0, hv1]
          show ∏ i, ((0:ℂ) - a i * 0) = 0
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
        refine ⟨OMA.S_mo_339800.form a u v, C*v⁻¹, D*v⁻¹, hnz, ?_, ?_⟩
        · by_contra hcon
          have hl : C*v⁻¹ = 0 := not_not.mp (fun hq => hcon (Or.inl hq))
          have hm : D*v⁻¹ = 0 := not_not.mp (fun hq => hcon (Or.inr hq))
          have h1 : C*v⁻¹*s0 + D*v⁻¹*t0 = 1 := by
            have h2 := mul_inv_cancel₀ hv0
            linear_combination h2 - v⁻¹ * hv
          rw [hl, hm] at h1
          simp at h1
        · intro s t
          show OMA.S_mo_339800.form a (A*s+B*t) (C*s+D*t) = _
          have hz : A*s+B*t = 0 := by
            have h2 := hid s t
            rw [hu0, zero_mul] at h2
            exact (mul_eq_zero.mp h2.symm).resolve_left hv0
          have e1 : A*s+B*t = (C*v⁻¹*s + D*v⁻¹*t) * u := by rw [hz, hu0, mul_zero]
          have e2 : C*s+D*t = (C*v⁻¹*s + D*v⁻¹*t) * v := by
            have h2 := inv_mul_cancel₀ hv0
            linear_combination -(C*s+D*t) * h2
          rw [e1, e2, hF]
          exact mul_comm _ _
      · refine ⟨OMA.S_mo_339800.form a u v, A*u⁻¹, B*u⁻¹, hnz, ?_, ?_⟩
        · by_contra hcon
          have hl : A*u⁻¹ = 0 := not_not.mp (fun hq => hcon (Or.inl hq))
          have hm : B*u⁻¹ = 0 := not_not.mp (fun hq => hcon (Or.inr hq))
          have h1 : A*u⁻¹*s0 + B*u⁻¹*t0 = 1 := by
            have h2 := mul_inv_cancel₀ hu0
            linear_combination h2 - u⁻¹ * hu
          rw [hl, hm] at h1
          simp at h1
        · intro s t
          show OMA.S_mo_339800.form a (A*s+B*t) (C*s+D*t) = _
          have h2 := inv_mul_cancel₀ hu0
          have e1 : A*s+B*t = (A*u⁻¹*s + B*u⁻¹*t) * u := by linear_combination -(A*s+B*t) * h2
          have e2 : C*s+D*t = (A*u⁻¹*s + B*u⁻¹*t) * v := by linear_combination u⁻¹ * hid s t - (C*s+D*t) * h2
          rw [e2, e1, hF]
          exact mul_comm _ _
  · intro s t
    simp [OMA.S_mo_339800.form]
  · rintro ⟨c, l, m, hc, hlm, h⟩
    obtain ⟨hl, hm⟩ := hK c l m h hc
    rcases hlm with hq | hq
    · exact hq hl
    · exact hq hm

end OMA.MO339800

theorem OMA.solution : type_of% @OMA.S_mo_339800.main := by
  exact OMA.MO339800.main'

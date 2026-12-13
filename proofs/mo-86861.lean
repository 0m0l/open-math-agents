import OMAStatements.S_mo_86861
import Mathlib

namespace OMA.S_mo_86861

theorem val_rename {V V' : Type} (k : V → V') (p : RPoly V) (y : V' → ℚ) :
    val (MvPolynomial.rename k p) y = val p (y ∘ k) := by
  simp [val, MvPolynomial.eval₂_rename]

theorem elim_comp_map_inl {V Wa Wb : Type} (x : V → ℚ) (w : Wa ⊕ Wb → ℚ) :
    Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) := by
  funext z
  cases z <;> rfl

theorem elim_comp_map_inr {V Wa Wb : Type} (x : V → ℚ) (w : Wa ⊕ Wb → ℚ) :
    Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) := by
  funext z
  cases z <;> rfl

theorem cond_poly {V : Type} (c : Cond V) :
    ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)),
      ∀ x : V → ℚ, holds c x ↔ ∃ w : W → ℚ, val p (Sum.elim x w) = 0 := by
  induction c with
  | zero p =>
    refine ⟨Empty, inferInstance, MvPolynomial.rename Sum.inl p, fun x => ?_⟩
    simp only [val_rename, Sum.elim_comp_inl, holds]
    exact ⟨fun h => ⟨fun e => e.elim, h⟩, fun ⟨_, h⟩ => h⟩
  | nonzero p =>
    refine ⟨Unit, inferInstance,
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1, fun x => ?_⟩
    have hv : ∀ w : Unit → ℚ, val (MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1)
        (Sum.elim x w) = val p x * w () - 1 := by
      intro w
      have := val_rename (Sum.inl : V → V ⊕ Unit) p (Sum.elim x w)
      rw [Sum.elim_comp_inl] at this
      simp only [val, map_sub, map_mul, map_one, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr] at this ⊢
      rw [this]
    simp only [hv, holds]
    constructor
    · intro h
      exact ⟨fun _ => (val p x)⁻¹, by rw [mul_inv_cancel₀ h, sub_self]⟩
    · rintro ⟨w, hw⟩ h0
      rw [h0, zero_mul] at hw
      norm_num at hw
  | conj a b iha ihb =>
    obtain ⟨Wa, _, pa, ha⟩ := iha
    obtain ⟨Wb, _, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      (MvPolynomial.rename (Sum.map id Sum.inl) pa) ^ 2 +
        (MvPolynomial.rename (Sum.map id Sum.inr) pb) ^ 2, fun x => ?_⟩
    have hv : ∀ w : Wa ⊕ Wb → ℚ, val ((MvPolynomial.rename (Sum.map id Sum.inl) pa) ^ 2 +
        (MvPolynomial.rename (Sum.map id Sum.inr) pb) ^ 2) (Sum.elim x w) =
        (val pa (Sum.elim x (w ∘ Sum.inl))) ^ 2 + (val pb (Sum.elim x (w ∘ Sum.inr))) ^ 2 := by
      intro w
      have h1 := val_rename (Sum.map id Sum.inl : V ⊕ Wa → V ⊕ (Wa ⊕ Wb)) pa (Sum.elim x w)
      have h2 := val_rename (Sum.map id Sum.inr : V ⊕ Wb → V ⊕ (Wa ⊕ Wb)) pb (Sum.elim x w)
      rw [elim_comp_map_inl] at h1
      rw [elim_comp_map_inr] at h2
      rw [← h1, ← h2]
      simp only [val, map_add, map_pow]
    simp only [hv, holds, ha, hb]
    constructor
    · rintro ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩
      refine ⟨Sum.elim wa wb, ?_⟩
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, hwa, hwb]
      ring
    · rintro ⟨w, hw⟩
      have h1 : (val pa (Sum.elim x (w ∘ Sum.inl))) ^ 2 = 0 := by
        nlinarith [sq_nonneg (val pa (Sum.elim x (w ∘ Sum.inl))),
          sq_nonneg (val pb (Sum.elim x (w ∘ Sum.inr)))]
      have h2 : (val pb (Sum.elim x (w ∘ Sum.inr))) ^ 2 = 0 := by
        nlinarith [sq_nonneg (val pa (Sum.elim x (w ∘ Sum.inl))),
          sq_nonneg (val pb (Sum.elim x (w ∘ Sum.inr)))]
      exact ⟨⟨_, pow_eq_zero_iff (two_ne_zero) |>.mp h1⟩, ⟨_, pow_eq_zero_iff (two_ne_zero) |>.mp h2⟩⟩
  | disj a b iha ihb =>
    obtain ⟨Wa, _, pa, ha⟩ := iha
    obtain ⟨Wb, _, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance,
      (MvPolynomial.rename (Sum.map id Sum.inl) pa) *
        (MvPolynomial.rename (Sum.map id Sum.inr) pb), fun x => ?_⟩
    have hv : ∀ w : Wa ⊕ Wb → ℚ, val ((MvPolynomial.rename (Sum.map id Sum.inl) pa) *
        (MvPolynomial.rename (Sum.map id Sum.inr) pb)) (Sum.elim x w) =
        (val pa (Sum.elim x (w ∘ Sum.inl))) * (val pb (Sum.elim x (w ∘ Sum.inr))) := by
      intro w
      have h1 := val_rename (Sum.map id Sum.inl : V ⊕ Wa → V ⊕ (Wa ⊕ Wb)) pa (Sum.elim x w)
      have h2 := val_rename (Sum.map id Sum.inr : V ⊕ Wb → V ⊕ (Wa ⊕ Wb)) pb (Sum.elim x w)
      rw [elim_comp_map_inl] at h1
      rw [elim_comp_map_inr] at h2
      rw [← h1, ← h2]
      simp only [val, map_mul]
    simp only [hv, holds, ha, hb]
    constructor
    · rintro (⟨wa, hwa⟩ | ⟨wb, hwb⟩)
      · refine ⟨Sum.elim wa 0, ?_⟩
        rw [Sum.elim_comp_inl, hwa, zero_mul]
      · refine ⟨Sum.elim 0 wb, ?_⟩
        rw [Sum.elim_comp_inr, hwb, mul_zero]
    · rintro ⟨w, hw⟩
      rcases mul_eq_zero.mp hw with h | h
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩

end OMA.S_mo_86861

open OMA.S_mo_86861 in
theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  constructor
  · intro n c H
    obtain ⟨W, hW, p, hp⟩ := cond_poly c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [H t, not_not]
    simp only [hp]
  · intro n m c H
    obtain ⟨W, hW, p, hp⟩ := cond_poly c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [H t]
    simp only [hp]

import OMAStatements.S_mo_206789
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_206789.main := by
  intro G K J _ _ _ _ _ _ α hs heq pull avg W
  have hne : ∀ j : J, ((univ.filter (fun k => α k = j)).card : ℝ) ≠ 0 := by
    intro j
    obtain ⟨k, hk⟩ := hs j
    have : k ∈ univ.filter (fun k => α k = j) := by simp [hk]
    exact_mod_cast (Finset.card_pos.2 ⟨k, this⟩).ne'
  have hret : ∀ f : J → ℝ, avg (pull f) = f := by
    intro f
    ext j
    show (∑ k ∈ univ.filter (fun k => α k = j), f (α k)) / _ = f j
    rw [Finset.sum_congr rfl (g := fun _ => f j) (fun k hk => by rw [(Finset.mem_filter.1 hk).2]),
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (hne j)]
  have hav : ∀ (g : G) (f : K → ℝ) (j : J), avg (fun k => f (g⁻¹ • k)) j = avg f (g⁻¹ • j) := by
    intro g f j
    show (∑ k ∈ univ.filter (fun k => α k = j), f (g⁻¹ • k)) / ((univ.filter (fun k => α k = j)).card : ℝ)
      = (∑ k ∈ univ.filter (fun k => α k = g⁻¹ • j), f k) / ((univ.filter (fun k => α k = g⁻¹ • j)).card : ℝ)
    have h1 : ∑ k ∈ univ.filter (fun k => α k = j), f (g⁻¹ • k)
        = ∑ k ∈ univ.filter (fun k => α k = g⁻¹ • j), f k := by
      refine Finset.sum_equiv (MulAction.toPerm g⁻¹) (fun k => ?_) (fun k _ => rfl)
      simp [heq]
    have h2 : (univ.filter (fun k => α k = j)).card
        = (univ.filter (fun k => α k = g⁻¹ • j)).card := by
      refine Finset.card_equiv (MulAction.toPerm g⁻¹) (fun k => ?_)
      simp [heq]
    rw [h1, h2]
  have hW : ∀ f : K → ℝ, f ∈ W ↔ ∀ j : J, ∑ k ∈ univ.filter (fun k => α k = j), f k = 0 := by
    intro f
    show avg f = 0 ↔ _
    rw [funext_iff]
    refine forall_congr' (fun j => ?_)
    show _ / _ = (0:ℝ) ↔ _
    rw [div_eq_zero_iff, or_iff_left (hne j)]
  have hinj : Function.Injective pull := Function.LeftInverse.injective hret
  have hc : IsCompl (LinearMap.range pull) W := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨f, rfl⟩ hx
      have : avg (pull f) = 0 := hx
      rw [hret] at this
      rw [this, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨pull (avg x), ⟨_, rfl⟩, x - pull (avg x), ?_, by abel⟩
      show avg (x - pull (avg x)) = 0
      rw [map_sub, hret, sub_self]
  refine ⟨hinj, ?_, hav, hret, hW, ?_, ?_, hc, ?_⟩
  · intro g f k
    show f (g⁻¹ • α k) = f (α (g⁻¹ • k))
    rw [heq]
  · intro g f hf
    show avg _ = 0
    ext j
    rw [hav]
    have : avg f = 0 := hf
    rw [this]; rfl
  · intro f₁ f₂ hf
    rw [← Finset.sum_fiberwise univ α]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.sum_congr rfl (g := fun k => f₁ j * f₂ k)
      (fun k hk => by rw [← (Finset.mem_filter.1 hk).2]; rfl), ← Finset.mul_sum,
      (hW f₂).1 hf j, mul_zero]
  · have h := Submodule.finrank_add_eq_of_isCompl hc
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    omega

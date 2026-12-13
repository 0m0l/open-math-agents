import OMAStatements.S_mo_177746

open OMA.S_mo_177746

namespace OMA

private lemma l177746_act_single {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Setoid (Fin N)) (c : ℂ) :
    act σ (Finsupp.single s c) = Finsupp.single (Setoid.comap (⇑σ⁻¹) s) c := by
  simp [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma l177746_swap_rel {N : ℕ} (s : Setoid (Fin N)) (x y : Fin N) (h : s x y) (a : Fin N) :
    s (Equiv.swap x y a) a := by
  by_cases hax : a = x
  · subst hax
    rw [Equiv.swap_apply_left]
    exact s.symm h
  · by_cases hay : a = y
    · subst hay
      rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hax hay]

private lemma l177746_swap_iff {N : ℕ} (s : Setoid (Fin N)) (x y : Fin N) (h : s x y)
    (a b : Fin N) : s (Equiv.swap x y a) (Equiv.swap x y b) ↔ s a b := by
  have ha := l177746_swap_rel s x y h a
  have hb := l177746_swap_rel s x y h b
  constructor
  · intro hab
    exact s.trans (s.symm ha) (s.trans hab hb)
  · intro hab
    exact s.trans ha (s.trans hab (s.symm hb))

private lemma l177746_comap_swap {N : ℕ} (s : Setoid (Fin N)) (x y : Fin N) (h : s x y)
    (σ : Equiv.Perm (Fin N)) :
    Setoid.comap (⇑((σ * Equiv.swap x y)⁻¹)) s = Setoid.comap (⇑σ⁻¹) s := by
  ext a b
  have e : ((σ * Equiv.swap x y)⁻¹ : Equiv.Perm (Fin N)) =
      Equiv.swap x y * σ⁻¹ := by
    rw [mul_inv_rev, Equiv.swap_inv]
  rw [e]
  simp only [Setoid.comap_rel, Equiv.Perm.coe_mul, Function.comp_apply]
  exact l177746_swap_iff s x y h _ _

private lemma l177746_colSum_zero {r k n : ℕ} {l : Fin r → ℕ} (hl : ∀ i, 0 < l i) (hnr : n < r)
    (t : Cell l ≃ Fin (k * n)) (s : Setoid (Fin (k * n))) (hs : IsUniform k n s) (c : ℂ) :
    colSum t (Finsupp.single s c) = 0 := by
  classical
  let q : Fin r → Quotient s := fun i => Quotient.mk s (t ⟨i, ⟨0, hl i⟩⟩)
  have hcard : Nat.card (Quotient s) < Nat.card (Fin r) := by
    rw [hs.1]
    simpa using hnr
  have hnoninj : ¬ Function.Injective q := by
    intro hqinj
    exact (not_le_of_gt hcard) (Nat.card_le_card_of_injective q hqinj)
  have hn2 : ∃ i j, q i = q j ∧ i ≠ j := by
    by_contra hcon
    apply hnoninj
    intro i j hq
    by_contra hij
    exact hcon ⟨i, j, hq, hij⟩
  obtain ⟨i, j, hq, hij⟩ := hn2
  set x : Fin (k * n) := t ⟨i, ⟨0, hl i⟩⟩ with hx
  set y : Fin (k * n) := t ⟨j, ⟨0, hl j⟩⟩ with hy
  have hxy : x ≠ y := by
    intro h
    have := t.injective h
    exact hij (congrArg Sigma.fst this)
  have hsxy : s x y := Quotient.exact hq
  let τ : Equiv.Perm (Fin (k * n)) := Equiv.swap x y
  have e1 : t.symm x = ⟨i, ⟨0, hl i⟩⟩ := by
    rw [hx]; exact t.symm_apply_apply _
  have e2 : t.symm y = ⟨j, ⟨0, hl j⟩⟩ := by
    rw [hy]; exact t.symm_apply_apply _
  have hτ : ∀ z, ((t.symm (τ z)).2 : ℕ) = (t.symm z).2 := by
    intro z
    by_cases hzx : z = x
    · rw [hzx, show τ x = y from Equiv.swap_apply_left x y, e1, e2]
    · by_cases hzy : z = y
      · rw [hzy, show τ y = x from Equiv.swap_apply_right x y, e1, e2]
      · rw [show τ z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hsgn : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hxy
  let S := Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (k * n)) => ∀ x, ((t.symm (σ x)).2 : ℕ) = (t.symm x).2)
  let g : Equiv.Perm (Fin (k * n)) → (Setoid (Fin (k * n)) →₀ ℂ) := fun σ =>
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • Finsupp.single (Setoid.comap (⇑σ⁻¹) s) c
  have hcol : colSum t (Finsupp.single s c) = ∑ σ ∈ S, g σ := by
    simp [colSum, S, g, l177746_act_single]
  have hneg : ∀ σ, g (σ * τ) = - g σ := by
    intro σ
    simp only [g]
    rw [l177746_comap_swap s x y hsxy σ, map_mul, hsgn]
    simp
  have hmem : ∀ σ ∈ S, σ * τ ∈ S := by
    intro σ hσ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun z => ?_⟩
    have h1 := (Finset.mem_filter.mp hσ).2 (τ z)
    rw [Equiv.Perm.coe_mul, Function.comp_apply, h1, hτ z]
  have hsum : ∑ σ ∈ S, g σ = ∑ σ ∈ S, g (σ * τ) := by
    refine Finset.sum_nbij' (fun σ => σ * τ) (fun σ => σ * τ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ; exact hmem σ hσ
    · intro σ hσ; exact hmem σ hσ
    · intro σ _
      show σ * τ * τ = σ
      simp [τ]
    · intro σ _
      show σ * τ * τ = σ
      simp [τ]
    · intro σ _
      show g σ = g (σ * τ * τ)
      simp [τ]
  have h2 : (2 : ℂ) • (∑ σ ∈ S, g σ) = 0 := by
    have : ∑ σ ∈ S, g σ = - ∑ σ ∈ S, g σ := by
      conv_lhs => rw [hsum]
      simp [hneg]
    rw [two_smul]
    nth_rewrite 1 [this]
    simp
  rw [hcol]
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_177746.main := by
  intro k n r l hl _ _ hnr t
  classical
  have hzero : ∀ f ∈ Finsupp.supported ℂ ℂ {s : Setoid (Fin (k * n)) | IsUniform k n s},
      (rowSum t ∘ₗ colSum t) f = 0 := by
    intro f hf
    have hB : colSum t f = 0 := by
      rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
      apply Finset.sum_eq_zero
      intro s hs
      have hf' := hf
      rw [Finsupp.mem_supported] at hf'
      exact OMA.l177746_colSum_zero hl hnr t s (hf' hs) (f s)
    simp [hB]
  have hbot : Submodule.map (rowSum t ∘ₗ colSum t)
      (Finsupp.supported ℂ ℂ {s : Setoid (Fin (k * n)) | IsUniform k n s}) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨f, hf, rfl⟩
    rw [hzero f hf]
    exact Submodule.zero_mem _
  rw [hbot]
  exact finrank_bot ℂ _

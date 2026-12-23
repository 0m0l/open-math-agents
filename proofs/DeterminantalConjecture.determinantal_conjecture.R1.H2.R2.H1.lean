-- Credit: @longvvy
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2

/-! Proof of `DeterminantalConjecture.determinantal_conjecture.R1.H2.R2.H1` (3D block-span reduction). -/

namespace OMA.Proof_DeterminantalConjecture_R1_H2_R2_H1

open scoped NNReal BigOperators

/-- For a 3-element type, `Equiv.Perm n` splits into 3 even and 3 odd permutations. -/
private lemma card_even_odd_three {n : Type} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 3) :
    (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = 1).card = 3 ∧
    (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = -1).card = 3 := by
  have h2 : 2 ≤ Fintype.card n := by omega
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card n)
  let τ : Equiv.Perm n := Equiv.swap x y
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hxy
  have hbij :
      (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = 1).card =
      (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = -1).card := by
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ, hσ, mul_one]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ * σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hτ, hσ]
        decide
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum :
      (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = 1).card +
      (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = -1).card =
      Fintype.card (Equiv.Perm n) := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = 1) ∪
          (Finset.univ.filter fun σ : Equiv.Perm n => Equiv.Perm.sign σ = -1) = Finset.univ := by
        ext σ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Int.units_eq_one_or (Equiv.Perm.sign σ)
      rw [huniv, Finset.card_univ]
    · rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
  have htot : Fintype.card (Equiv.Perm n) = 6 := by
    rw [Fintype.card_perm, hcard]; decide
  omega

/-- Every pair `(α, β)` of an even and an odd permutation on a 3-element type agrees at a unique
point `i`, and `{σ | σ i = α i} = {α, β}`. -/
private lemma exists_block_pair_three {n : Type} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 3) {α β : Equiv.Perm n}
    (hα : Equiv.Perm.sign α = 1) (hβ : Equiv.Perm.sign β = -1) :
    ∃ i j : n, ∀ σ : Equiv.Perm n, (σ i = j ↔ σ = α ∨ σ = β) := by
  have hne : α ≠ β := fun h => by rw [h, hβ] at hα; exact absurd hα (by decide)
  have hsign : Equiv.Perm.sign (α⁻¹ * β) = -1 := by
    rw [map_mul, map_inv, hα, hβ]; decide
  have hfix : ∃ i : n, (α⁻¹ * β) i = i := by
    let e : Fin 3 ≃ n := (Fintype.equivFinOfCardEq hcard).symm
    let π : Equiv.Perm (Fin 3) := e.trans ((α⁻¹ * β).trans e.symm)
    have hπsign : Equiv.Perm.sign π = -1 := by
      have hconj : π = Equiv.permCongr e.symm (α⁻¹ * β) := by
        ext x; simp [π, Equiv.permCongr_apply]
      rw [hconj, Equiv.Perm.sign_permCongr, hsign]
    have hfin : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p = -1 → ∃ x : Fin 3, p x = x := by
      decide
    obtain ⟨x, hx⟩ := hfin π hπsign
    refine ⟨e x, ?_⟩
    have h1 : e (π x) = e x := congrArg e hx
    simpa [π] using h1
  obtain ⟨i, hi⟩ := hfix
  have hαβ : α i = β i := by
    have h1 := congrArg α hi
    simpa [Equiv.Perm.mul_apply] using h1.symm
  refine ⟨i, α i, fun σ => ?_⟩
  constructor
  · intro hσ
    let S : Finset (Equiv.Perm n) := Finset.univ.filter fun τ => τ i = α i
    have hcardS : S.card = 2 := by
      let e : Fin 3 ≃ n := (Fintype.equivFinOfCardEq hcard).symm
      let eP : Equiv.Perm (Fin 3) ≃ Equiv.Perm n := Equiv.permCongr e
      let i0 : Fin 3 := e.symm i
      let j0 : Fin 3 := e.symm (α i)
      have hcard0 : ∀ a0 b0 : Fin 3,
          (Finset.univ.filter fun p : Equiv.Perm (Fin 3) => p a0 = b0).card = 2 := by
        decide
      rw [← hcard0 i0 j0]
      refine Finset.card_bij (fun τ _ => eP.symm τ) ?_ ?_ ?_
      · intro τ hτ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [eP, i0, j0, hτ]
      · intro τ₁ _ τ₂ _ h
        exact eP.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨eP p, ?_, eP.symm_apply_apply p⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, eP, Equiv.permCongr_apply]
        simpa [i0, j0] using congrArg e hp
    have hsub : ({α, β} : Finset (Equiv.Perm n)) ⊆ S := by
      intro τ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hτ with rfl | rfl
      · rfl
      · exact hαβ.symm
    have hpair : ({α, β} : Finset (Equiv.Perm n)).card = 2 := Finset.card_pair hne
    have heq : ({α, β} : Finset (Equiv.Perm n)) = S :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : σ ∈ ({α, β} : Finset (Equiv.Perm n)) := by
      rw [heq]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hσ
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  · rintro (rfl | rfl)
    · rfl
    · exact hαβ.symm

/-- For `Fintype.card n = 3`, the signed sum of `p σ` over all `σ : Equiv.Perm n` vanishes,
and so does the signed sum of `b (σ k) * p σ`. -/
private lemma signed_sum_v_zero {n : Type} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 3) (a b : n → ℂ) (k : n) :
    let p (σ : Equiv.Perm n) : ℂ := ∏ i ∈ Finset.univ.erase k, (a i + b (σ i))
    (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * p σ = 0) ∧
    (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * p σ) = 0) := by
  intro p
  have hswap_zero : ∀ (φ : Equiv.Perm n → ℂ) (x y : n), x ≠ y →
      (∀ σ, φ (σ * Equiv.swap x y) = φ σ) →
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ = 0 := by
    intro φ x y hxy hinv
    let τ : Equiv.Perm n := Equiv.swap x y
    have hτ : ((Equiv.Perm.sign τ : ℤ) : ℂ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hxy]
    have h1 :
        (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ) =
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) * φ (σ * τ) := by
      symm
      exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
    have h2 :
        (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) * φ (σ * τ)) =
        -(∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, Units.val_mul, Int.cast_mul, hτ, hinv σ]
      ring
    have h3 : (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ) =
        -(∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ) := h1.trans h2
    have h4 : (2 : ℂ) * (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hcard_erase : (Finset.univ.erase k).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hcard]
  obtain ⟨k₁, k₂, hk12, herase⟩ := Finset.card_eq_two.mp hcard_erase
  have hk1_ne : k₁ ≠ k := by
    have hmem : k₁ ∈ Finset.univ.erase k := by rw [herase]; simp
    exact (Finset.mem_erase.mp hmem).1
  have hk2_ne : k₂ ≠ k := by
    have hmem : k₂ ∈ Finset.univ.erase k := by rw [herase]; simp
    exact (Finset.mem_erase.mp hmem).1
  have hp_eq : ∀ σ : Equiv.Perm n, p σ = (a k₁ + b (σ k₁)) * (a k₂ + b (σ k₂)) := by
    intro σ
    simp only [p, herase, Finset.prod_pair hk12]
  have hconst0 : ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (1 : ℂ) = 0 :=
    hswap_zero (fun _ => 1) k₁ k₂ hk12 (fun _ => rfl)
  have hb_one : ∀ x : n, ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * b (σ x) = 0 := by
    intro x
    have hcard_ex : (Finset.univ.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
    obtain ⟨u, v, huv, hex⟩ := Finset.card_eq_two.mp hcard_ex
    have hxu : x ≠ u := by
      have hm : u ∈ Finset.univ.erase x := by rw [hex]; simp
      exact (Finset.mem_erase.mp hm).1.symm
    have hxv : x ≠ v := by
      have hm : v ∈ Finset.univ.erase x := by rw [hex]; simp
      exact (Finset.mem_erase.mp hm).1.symm
    exact hswap_zero (fun σ => b (σ x)) u v huv fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hb_two : ∀ x y : n, x ≠ y →
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ x) * b (σ y)) = 0 := by
    intro x y hxy
    exact hswap_zero (fun σ => b (σ x) * b (σ y)) x y hxy fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  have hb_three :
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * b (σ k₁) * b (σ k₂)) = 0 := by
    exact hswap_zero (fun σ => b (σ k) * b (σ k₁) * b (σ k₂)) k₁ k₂ hk12 fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hk1_ne.symm hk2_ne.symm]
      ring
  constructor
  · have hexp : ∀ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * p σ =
        a k₁ * a k₂ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * 1) +
        a k₁ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * b (σ k₂)) +
        a k₂ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * b (σ k₁)) +
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k₁) * b (σ k₂))) := by
      intro σ; rw [hp_eq σ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hconst0, hb_one k₂, hb_one k₁, hb_two k₁ k₂ hk12]
    ring
  · have hexp : ∀ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * p σ) =
        a k₁ * a k₂ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * b (σ k)) +
        a k₁ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * b (σ k₂))) +
        a k₂ * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * b (σ k₁))) +
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (b (σ k) * b (σ k₁) * b (σ k₂))) := by
      intro σ; rw [hp_eq σ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hb_one k, hb_two k k₂ hk2_ne.symm, hb_two k k₁ hk1_ne.symm, hb_three]
    ring

end OMA.Proof_DeterminantalConjecture_R1_H2_R2_H1

open scoped NNReal BigOperators

theorem OMA.solution :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2.H1 := by
  intro n _ _ a b U k hcard w v block f s _ hmax _ _ hblock
  exfalso
  apply hblock
  let E : Finset (Equiv.Perm n) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let O : Finset (Equiv.Perm n) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  have hEO_card := OMA.Proof_DeterminantalConjecture_R1_H2_R2_H1.card_even_odd_three hcard
  have hE_card : E.card = 3 := hEO_card.1
  have hO_card : O.card = 3 := hEO_card.2
  have hEO_disj : Disjoint E O := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have hEO_univ : E ∪ O = Finset.univ := by
    ext σ
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  -- Show `∑ σ ∈ E, v σ = ∑ σ ∈ O, v σ` from `signed_sum_v_zero`.
  have hv_eq : ∑ σ ∈ E, v σ = ∑ σ ∈ O, v σ := by
    have hzero := OMA.Proof_DeterminantalConjecture_R1_H2_R2_H1.signed_sum_v_zero hcard a b k
    have hsplit : ∀ (φ : Equiv.Perm n → ℂ),
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ = 0 →
        ∑ σ ∈ E, φ σ = ∑ σ ∈ O, φ σ := by
      intro φ hφ
      rw [← hEO_univ, Finset.sum_union hEO_disj] at hφ
      have h1 : ∑ σ ∈ E, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ = ∑ σ ∈ E, φ σ := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
        simp [hs]
      have h2 : ∑ σ ∈ O, ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ σ = -(∑ σ ∈ O, φ σ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hs : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hσ).2
        simp [hs]
      rw [h1, h2] at hφ
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hφ)
    ext
    · simpa [Prod.fst_sum] using hsplit (fun σ => (v σ).1) hzero.1
    · simpa [Prod.snd_sum] using hsplit (fun σ => (v σ).2) hzero.2
  let g : Equiv.Perm n → ℝ := fun σ => f (v s) - f (v σ)
  have hg_nonneg : ∀ σ, 0 ≤ g σ := fun σ => sub_nonneg.mpr (hmax σ)
  have hf_eq : ∑ σ ∈ E, f (v σ) = ∑ σ ∈ O, f (v σ) := by
    rw [← map_sum, ← map_sum, hv_eq]
  have hg_eq : ∑ σ ∈ E, g σ = ∑ σ ∈ O, g σ := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hE_card, hO_card, hf_eq]
  set S : ℝ := ∑ σ ∈ E, g σ
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun σ _ => hg_nonneg σ
  by_cases hS0 : S = 0
  · have hg0 : g = 0 := by
      funext σ
      have hE0 : ∀ α ∈ E, g α = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun α _ => hg_nonneg α).mp hS0
      have hO0 : ∀ β ∈ O, g β = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun β _ => hg_nonneg β).mp (hg_eq.symm.trans hS0)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · exact hE0 σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact hO0 σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    change g ∈ Submodule.span ℝ≥0 (Set.range block)
    rw [hg0]
    exact Submodule.zero_mem _
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    -- Express `g` as a nonnegative linear combination of single-entry block indicators.
    have hpair : ∀ α ∈ E, ∀ β ∈ O, ∃ IJ : Finset n × Finset n,
        ∀ σ : Equiv.Perm n, block IJ σ = if σ = α ∨ σ = β then 1 else 0 := by
      intro α hα β hβ
      obtain ⟨i, j, hij⟩ := OMA.Proof_DeterminantalConjecture_R1_H2_R2_H1.exists_block_pair_three
        hcard (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2
      refine ⟨({i}, {j}), fun σ => ?_⟩
      simp only [block, Finset.mem_singleton, forall_eq, hij σ]
    choose IJ hIJ using hpair
    have hmem_term : ∀ α (hα : α ∈ E), ∀ β (hβ : β ∈ O),
        (⟨g α * g β / S, div_nonneg (mul_nonneg (hg_nonneg α) (hg_nonneg β)) hS_pos.le⟩ : ℝ≥0) •
          block (IJ α hα β hβ) ∈ Submodule.span ℝ≥0 (Set.range block) := by
      intro α hα β hβ
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨IJ α hα β hβ, rfl⟩)
    have hmem_sum :
        (∑ α ∈ E.attach, ∑ β ∈ O.attach,
          (⟨g α.1 * g β.1 / S,
            div_nonneg (mul_nonneg (hg_nonneg α.1) (hg_nonneg β.1)) hS_pos.le⟩ : ℝ≥0) •
            block (IJ α.1 α.2 β.1 β.2)) ∈ Submodule.span ℝ≥0 (Set.range block) :=
      Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β _ => hmem_term α.1 α.2 β.1 β.2
    have hfun_eq :
        (∑ α ∈ E.attach, ∑ β ∈ O.attach,
          (⟨g α.1 * g β.1 / S,
            div_nonneg (mul_nonneg (hg_nonneg α.1) (hg_nonneg β.1)) hS_pos.le⟩ : ℝ≥0) •
            block (IJ α.1 α.2 β.1 β.2)) = g := by
      funext σ
      simp only [Finset.sum_apply, Pi.smul_apply]
      change (∑ α ∈ E.attach, ∑ β ∈ O.attach,
        g α.1 * g β.1 / S * block (IJ α.1 α.2 β.1 β.2) σ) = g σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · have hσE : σ ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hσnotO : σ ∉ O := Finset.disjoint_left.mp hEO_disj hσE
        have hterm : ∀ α ∈ E.attach,
            (∑ β ∈ O.attach, g α.1 * g β.1 / S * block (IJ α.1 α.2 β.1 β.2) σ) =
            if α.1 = σ then g σ else 0 := by
          intro α _
          by_cases hα : α.1 = σ
          · rw [if_pos hα]
            have h1' : ∀ β ∈ O.attach,
                g α.1 * g β.1 / S * block (IJ α.1 α.2 β.1 β.2) σ = g σ / S * g β.1 := by
              intro β _
              rw [hIJ α.1 α.2 β.1 β.2 σ, if_pos (Or.inl hα.symm), hα]
              ring
            rw [Finset.sum_congr rfl h1', ← Finset.mul_sum, Finset.sum_attach O g, ← hg_eq]
            change g σ / S * S = g σ
            field_simp [hS_pos.ne']
          · rw [if_neg hα]
            refine Finset.sum_eq_zero fun β _ => ?_
            have hσβ : σ ≠ β.1 := fun h => hσnotO (h ▸ β.2)
            rw [hIJ α.1 α.2 β.1 β.2 σ, if_neg (not_or.mpr ⟨Ne.symm hα, hσβ⟩), mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_attach E (fun x => if x = σ then g σ else 0),
          Finset.sum_ite_eq', if_pos hσE]
      · have hσO : σ ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hσnotE : σ ∉ E := Finset.disjoint_right.mp hEO_disj hσO
        have hterm : ∀ α ∈ E.attach,
            (∑ β ∈ O.attach, g α.1 * g β.1 / S * block (IJ α.1 α.2 β.1 β.2) σ) =
            g α.1 * (g σ / S) := by
          intro α _
          have hσα : σ ≠ α.1 := fun h => hσnotE (h ▸ α.2)
          have hinner : ∀ β ∈ O.attach,
              g α.1 * g β.1 / S * block (IJ α.1 α.2 β.1 β.2) σ =
              if β.1 = σ then g α.1 * (g σ / S) else 0 := by
            intro β _
            by_cases hβ : β.1 = σ
            · rw [if_pos hβ, hIJ α.1 α.2 β.1 β.2 σ, if_pos (Or.inr hβ.symm), hβ]
              ring
            · rw [if_neg hβ, hIJ α.1 α.2 β.1 β.2 σ, if_neg (not_or.mpr ⟨hσα, Ne.symm hβ⟩), mul_zero]
          rw [Finset.sum_congr rfl hinner]
          simp [Finset.sum_attach O (fun x => if x = σ then g α.1 * (g σ / S) else 0), hσO]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_attach E g]
        change S * (g σ / S) = g σ
        field_simp [hS_pos.ne']
    change g ∈ Submodule.span ℝ≥0 (Set.range block)
    rwa [← hfun_eq]

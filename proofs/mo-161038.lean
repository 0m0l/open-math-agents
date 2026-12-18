import OMAStatements.S_mo_161038
import Mathlib
open OMA.S_mo_161038

theorem mob161038 {V : Type} [DecidableEq V] (ρ σ : Finset V) (hρ : ρ.Nonempty) :
    ∑ t ∈ σ.powerset.filter (fun t => ρ ⊆ t), (-1 : ℤ) ^ (t.card - 1) =
      if ρ = σ then (-1) ^ (σ.card - 1) else 0 := by
  by_cases h : ρ ⊆ σ
  · have hI : σ.powerset.filter (fun t => ρ ⊆ t) = (σ \ ρ).powerset.image (ρ ∪ ·) := by
      rw [← Finset.Icc_eq_image_powerset h]
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
      constructor
      · rintro ⟨a, b⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a⟩
    rw [hI, Finset.sum_image]
    · have e : ∀ u ∈ (σ \ ρ).powerset,
          (-1 : ℤ) ^ ((ρ ∪ u).card - 1) = (-1) ^ (ρ.card - 1) * (-1) ^ u.card := by
        intro u hu
        have hd : Disjoint ρ u := by
          rw [Finset.mem_powerset] at hu
          exact Finset.disjoint_of_subset_right hu Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hd, ← pow_add]
        congr 1
        have := hρ.card_pos
        omega
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
      by_cases hs : ρ = σ
      · subst hs; simp
      · have : σ \ ρ ≠ ∅ := by
          intro h'
          exact hs (le_antisymm h (Finset.sdiff_eq_empty_iff_subset.1 h'))
        simp [hs, this]
    · intro u hu u' hu' huu
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset,
        Finset.mem_coe, Finset.mem_powerset] at hu hu'
      have huu' : ρ ∪ u = ρ ∪ u' := huu
      ext x
      constructor
      · intro hx
        have : x ∈ ρ ∪ u' := huu' ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd h1 (Finset.mem_sdiff.1 (hu hx)).2
        · exact h1
      · intro hx
        have : x ∈ ρ ∪ u := huu' ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd h1 (Finset.mem_sdiff.1 (hu' hx)).2
        · exact h1
  · rw [if_neg (fun e : ρ = σ => h e.subset), Finset.filter_false_of_mem]
    · simp
    · intro t ht h2
      exact h (h2.trans (Finset.mem_powerset.1 ht))
theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  intro V K x
  classical
  have hI1 : ∀ σ : K.faces, I K (Finsupp.single σ 1) =
      ∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces), Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1)) := by
    intro σ
    simp only [I, Finsupp.linearCombination_single, one_smul]
  have key : ∀ σ : K.faces, I K (I K (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
    intro σ
    rw [hI1, map_sum]
    have h2 : ∀ τ : K.faces, I K (Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1))) =
        (-1 : ℤ) ^ (τ.1.card - 1) • ∑ ρ ∈ τ.1.powerset.subtype (· ∈ K.faces),
          Finsupp.single ρ ((-1 : ℤ) ^ (ρ.1.card - 1)) := by
      intro τ
      rw [← Finsupp.smul_single_one, map_smul, hI1]
    simp only [h2]
    ext ρ0
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_subtype, Finset.mem_powerset]
    have hne : ρ0.1.Nonempty := (K.isRelLowerSet_faces ρ0.2).1
    have e := Finset.sum_subtype_eq_sum_filter (s := σ.1.powerset) (p := (· ∈ K.faces))
      (fun t => if ρ0.1 ⊆ t then (-1 : ℤ) ^ (t.card - 1) * (-1 : ℤ) ^ (ρ0.1.card - 1) else 0)
    try simp only at e
    rw [e]
    have e2 : ∑ t ∈ σ.1.powerset with t ∈ K.faces,
        (if ρ0.1 ⊆ t then (-1 : ℤ) ^ (t.card - 1) * (-1 : ℤ) ^ (ρ0.1.card - 1) else 0) =
        ∑ t ∈ σ.1.powerset with ρ0.1 ⊆ t, (-1 : ℤ) ^ (t.card - 1) * (-1 : ℤ) ^ (ρ0.1.card - 1) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hρt : ρ0.1 ⊆ t
      · have hf : t ∈ K.faces :=
          (K.isRelLowerSet_faces σ.2).2 (Finset.mem_powerset.1 ht) (hne.mono hρt)
        simp [hf, hρt]
      · simp [hρt]
    rw [e2, ← Finset.sum_mul, mob161038 ρ0.1 σ.1 hne]
    by_cases hq : σ = ρ0
    · subst hq
      simp only [if_true]
      rw [← mul_pow]; norm_num
    · have : ρ0.1 ≠ σ.1 := fun h => hq (Subtype.ext h.symm)
      simp [hq, this]
  have hcomp : (I K).comp (I K) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ b
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← Finsupp.smul_single_one, map_smul, map_smul, key]
  exact LinearMap.congr_fun hcomp x

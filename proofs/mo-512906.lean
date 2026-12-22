import OMAStatements.S_mo_512906

open OMA.S_mo_512906

namespace OMA.P_mo_512906

private lemma regular_fst_eq_zero_or_one (p : Regular) : p.val.1 = 0 ∨ p.val.1 = 1 := by
  rcases mul_eq_zero.mp p.property.1 with h | h
  · exact Or.inl h
  · right
    have hs := p.property.2
    rw [h, add_zero] at hs
    exact hs

private lemma regular_eq_left_or_right (p : Regular) :
    (p.val.1 = 0 ∧ p = right p.val.2.2) ∨ (p.val.1 ≠ 0 ∧ p = left p.val.2.2) := by
  rcases mul_eq_zero.mp p.property.1 with h1 | h2
  · left
    refine ⟨h1, Subtype.ext ?_⟩
    have hs := p.property.2
    rw [h1, zero_add] at hs
    exact Prod.ext h1 (Prod.ext hs rfl)
  · right
    have hs := p.property.2
    rw [h2, add_zero] at hs
    refine ⟨by rw [hs]; exact one_ne_zero, Subtype.ext ?_⟩
    exact Prod.ext hs (Prod.ext h2 rfl)

private lemma part1 :
    ∀ x y z : ℂ, x * y = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ∃! r : ℂ, r ≠ 0 ∧ ∃ p : Regular, p.val = (r * x, r * y, r * z) := by
  intro x y z hmul hne
  have hsum : x + y ≠ 0 := by
    rcases mul_eq_zero.mp hmul with hx | hy
    · rw [hx, zero_add]
      exact hne.resolve_left (not_not.mpr hx)
    · rw [hy, add_zero]
      exact hne.resolve_right (not_not.mpr hy)
  refine ⟨(x + y)⁻¹, ?_, ?_⟩
  · refine ⟨inv_ne_zero hsum, ⟨((x + y)⁻¹ * x, (x + y)⁻¹ * y, (x + y)⁻¹ * z), ?_, ?_⟩, rfl⟩
    · calc
        (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = (x + y)⁻¹ * (x + y)⁻¹ * (x * y) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    · calc
        (x + y)⁻¹ * x + (x + y)⁻¹ * y = (x + y)⁻¹ * (x + y) := by ring
        _ = 1 := inv_mul_cancel₀ hsum
  · rintro r ⟨_, p, hp⟩
    have hs := p.property.2
    rw [hp] at hs
    have hmul1 : r * (x + y) = 1 := by
      calc
        r * (x + y) = r * x + r * y := by ring
        _ = 1 := hs
    exact eq_inv_of_mul_eq_one_left hmul1

private lemma part2 :
    ∀ a b : ℤ, cocycle (classes a b) ∧ classes a b (left 0) = a ∧
      classes a b (right 0) = b := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    let S : Set unitInterval := {t | (γ t).val.1 = 0}
    have hfst : Continuous (fun t : unitInterval => (γ t).val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp hγ)
    have hclosed : IsClosed S := isClosed_singleton.preimage hfst
    have hcomp : Sᶜ = (fun t : unitInterval => (γ t).val.1) ⁻¹' {1} := by
      ext t
      simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rcases regular_fst_eq_zero_or_one (γ t) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hopen : IsOpen S := by
      rw [← isClosed_compl_iff, hcomp]
      exact isClosed_singleton.preimage hfst
    have hclopen : IsClopen S := ⟨hclosed, hopen⟩
    have hiff : (γ 0).val.1 = 0 ↔ (γ 1).val.1 = 0 := by
      rcases isClopen_iff.mp hclopen with hempty | huniv
      · have h0 : (0 : unitInterval) ∉ S := by simp [hempty]
        have h1 : (1 : unitInterval) ∉ S := by simp [hempty]
        simp only [S, Set.mem_setOf_eq] at h0 h1
        exact iff_of_false h0 h1
      · have h0 : (0 : unitInterval) ∈ S := by simp [huniv]
        have h1 : (1 : unitInterval) ∈ S := by simp [huniv]
        simp only [S, Set.mem_setOf_eq] at h0 h1
        exact iff_of_true h0 h1
    simp only [classes]
    by_cases h0 : (γ 0).val.1 = 0
    · simp [h0, hiff.mp h0]
    · simp [h0, mt hiff.mpr h0]
  · simp [classes, left]
  · simp [classes, right]

private lemma part3 :
    ∀ f : Regular → ℤ, cocycle f → f = classes (f (left 0)) (f (right 0)) := by
  intro f hf
  funext p
  rcases regular_eq_left_or_right p with ⟨h0, hp⟩ | ⟨hnz, hp⟩
  · have hcls : classes (f (left 0)) (f (right 0)) p = f (right 0) := by
      simp only [classes, if_pos h0]
    rw [hcls, hp]
    let γ : unitInterval → Regular := fun t => right (((t : ℝ) : ℂ) * p.val.2.2)
    have hcont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_const.prodMk (continuous_const.prodMk ?_)
      exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
    have h := hf γ hcont
    have hg0 : γ 0 = right 0 := congrArg right (by simp)
    have hg1 : γ 1 = right p.val.2.2 := congrArg right (by simp)
    rw [hg0, hg1] at h
    exact h.symm
  · have hcls : classes (f (left 0)) (f (right 0)) p = f (left 0) := by
      simp only [classes, if_neg hnz]
    rw [hcls, hp]
    let γ : unitInterval → Regular := fun t => left (((t : ℝ) : ℂ) * p.val.2.2)
    have hcont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_const.prodMk (continuous_const.prodMk ?_)
      exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
    have h := hf γ hcont
    have hg0 : γ 0 = left 0 := congrArg left (by simp)
    have hg1 : γ 1 = left p.val.2.2 := congrArg left (by simp)
    rw [hg0, hg1] at h
    exact h.symm

private lemma cone_ne_zero_left (t : unitInterval) :
    ((1 - ((t : ℝ) : ℂ)), (0 : ℂ), ((t : ℝ) : ℂ)) ≠ (0, 0, 0) := by
  intro h
  have h1 : (1 - ((t : ℝ) : ℂ)) = 0 := congrArg Prod.fst h
  have h3 : ((t : ℝ) : ℂ) = 0 := congrArg (fun q => q.2.2) h
  rw [h3, sub_zero] at h1
  exact one_ne_zero h1

private lemma cone_ne_zero_right (t : unitInterval) :
    ((0 : ℂ), (1 - ((t : ℝ) : ℂ)), ((t : ℝ) : ℂ)) ≠ (0, 0, 0) := by
  intro h
  have h2 : (1 - ((t : ℝ) : ℂ)) = 0 := congrArg (fun q => q.2.1) h
  have h3 : ((t : ℝ) : ℂ) = 0 := congrArg (fun q => q.2.2) h
  rw [h3, sub_zero] at h2
  exact one_ne_zero h2

private lemma part4 :
    ¬ ∃ g : Cone → ℤ, cocycle g ∧
      ∀ (p : Regular) (q : Cone), q.val = p.val → g q = classes 1 0 p := by
  rintro ⟨g, hcoc, hext⟩
  let γ₁ : unitInterval → Cone := fun t =>
    ⟨(1 - ((t : ℝ) : ℂ), 0, ((t : ℝ) : ℂ)), by simp, cone_ne_zero_left t⟩
  let γ₂ : unitInterval → Cone := fun t =>
    ⟨(0, 1 - ((t : ℝ) : ℂ), ((t : ℝ) : ℂ)), by simp, cone_ne_zero_right t⟩
  have hc₁ : Continuous γ₁ := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).prodMk ?_
    exact continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_subtype_val)
  have hc₂ : Continuous γ₂ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.prodMk ?_
    exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).prodMk
      (Complex.continuous_ofReal.comp continuous_subtype_val)
  have h1 : g (γ₁ 0) = g (γ₁ 1) := hcoc γ₁ hc₁
  have h2 : g (γ₂ 0) = g (γ₂ 1) := hcoc γ₂ hc₂
  have hmid : γ₁ 1 = γ₂ 1 := by
    apply Subtype.ext
    simp [γ₁, γ₂]
  have h10 : g (γ₁ 0) = 1 := by
    have := hext (left 0) (γ₁ 0) (by simp [γ₁, left])
    simpa [classes, left] using this
  have h00 : g (γ₂ 0) = 0 := by
    have := hext (right 0) (γ₂ 0) (by simp [γ₂, right])
    simpa [classes, right] using this
  have : (1 : ℤ) = 0 := by
    calc
      (1 : ℤ) = g (γ₁ 0) := h10.symm
      _ = g (γ₁ 1) := h1
      _ = g (γ₂ 1) := by rw [hmid]
      _ = g (γ₂ 0) := h2.symm
      _ = 0 := h00
  omega

end OMA.P_mo_512906

theorem OMA.solution : type_of% @OMA.S_mo_512906.main :=
  ⟨OMA.P_mo_512906.part1, OMA.P_mo_512906.part2, OMA.P_mo_512906.part3, OMA.P_mo_512906.part4⟩

import OMAStatements.S_mo_359914

-- Credit: @mjkang-estrella

namespace OMA.P_mo_359914

open OMA.S_mo_359914

lemma corr_equivariant {G X Z : Type} [Group G] [MulAction G X] [MulAction G Z] [Fintype Z]
    [DecidableEq X] (c₁ c₂ : Z → X)
    (h₁ : ∀ (g : G) (z : Z), c₁ (g • z) = g • c₁ z) (h₂ : ∀ (g : G) (z : Z), c₂ (g • z) = g • c₂ z)
    (g : G) (x y : X) : corrMatrix c₁ c₂ (g • x) (g • y) = corrMatrix c₁ c₂ x y := by
  unfold corrMatrix
  congr 1
  refine Finset.card_bij' (fun z _ => g⁻¹ • z) (fun z _ => g • z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [h₁, h₂, hz.1, hz.2]; simp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [h₁, h₂, hz.1, hz.2]; simp
  · intro z _; simp
  · intro z _; simp

/-- The `G`-action on a level set of a `G`-invariant matrix. -/
abbrev levelAction {G X : Type} [Group G] [MulAction G X] (A : Matrix X X ℚ)
    (hA : ∀ (g : G) (x y : X), A (g • x) (g • y) = A x y) (c : ℚ) :
    MulAction G {q : X × X // A q.1 q.2 = c} where
  smul g q := ⟨g • q.1, by simp only [Prod.smul_fst, Prod.smul_snd]; rw [hA]; exact q.2⟩
  one_smul q := Subtype.ext (one_smul G q.1)
  mul_smul g h q := Subtype.ext (mul_smul g h q.1)

lemma corr_level {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℚ) (x y : X) :
    corrMatrix (X := X) (Z := {q : X × X // A q.1 q.2 = A x y})
      (fun q => q.1.2) (fun q => q.1.1) x y = 1 := by
  classical
  unfold corrMatrix
  rw [Finset.card_eq_one.mpr ⟨⟨(x, y), rfl⟩, ?_⟩]; · simp
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)
  · rintro rfl; simp

lemma corr_level_ne {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℚ) (x y : X) (c : ℚ)
    (hc : A x y ≠ c) :
    corrMatrix (X := X) (Z := {q : X × X // A q.1 q.2 = c})
      (fun q => q.1.2) (fun q => q.1.1) x y = 0 := by
  classical
  unfold corrMatrix
  rw [Finset.card_eq_zero.mpr]; · simp
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩
  apply hc
  have := q.2
  rw [← h1, ← h2]; exact this

end OMA.P_mo_359914

open OMA.S_mo_359914 OMA.P_mo_359914 in
theorem OMA.solution : type_of% @OMA.S_mo_359914.main := by
  intro G _ X _ _ _ A
  classical
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨Z, _, _, c₁, c₂, h₁, h₂, rfl⟩ := hM
      intro g x y
      exact corr_equivariant c₁ c₂ h₁ h₂ g x y
    | zero => intro g x y; simp
    | add M N _ _ hM hN => intro g x y; simp [hM g x y, hN g x y]
    | smul a M _ hM => intro g x y; simp [hM g x y]
  · intro hA
    have key : A = ∑ c ∈ Finset.univ.image (fun q : X × X => A q.1 q.2),
        c • corrMatrix (X := X) (Z := {q : X × X // A q.1 q.2 = c})
          (fun q => q.1.2) (fun q => q.1.1) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (A x y)]
      · rw [corr_level A x y]; simp
      · intro c _ hc
        rw [corr_level_ne A x y c (Ne.symm hc)]; simp
      · intro h
        exact absurd (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩) h
    rw [key]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, inferInstance, levelAction A hA c, _, _, fun g z => rfl, fun g z => rfl, rfl⟩


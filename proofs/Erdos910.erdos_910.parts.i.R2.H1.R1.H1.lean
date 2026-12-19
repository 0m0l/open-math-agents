import OMAReductions.R_Erdos910_erdos_910_parts_i_R2_H1_R1

-- Step Erdos910.erdos_910.parts.i.R2.H1.R1.H1: hypothesis H1 of reduction Erdos910.erdos_910.parts.i.R2.H1.R1
-- Credit: @eitan654

open Set in
theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R1.H1 := by
  intro n X _ _ _ _ ⟨A, hAX, hAconn, hAnt, hcard⟩
  by_contra hno
  push Not at hno
  let B : Set (EuclideanSpace ℝ (Fin n)) := (X ∩ closure A) \ A
  let Y : Set B → Set (EuclideanSpace ℝ (Fin n)) := fun S => A ∪ Subtype.val '' S
  have hYX : ∀ S : Set B, Y S ⊆ X := by
    intro S
    refine union_subset hAX ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.1
  have hYconn : ∀ S : Set B, IsConnected (Y S) := by
    intro S
    refine ⟨hAconn.nonempty.mono subset_union_left,
      hAconn.isPreconnected.subset_closure subset_union_left ?_⟩
    refine union_subset subset_closure ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.2
  have hYnt : ∀ S : Set B, (Y S).Nontrivial := fun S => hAnt.mono subset_union_left
  let e : ∀ S : Set B, ↥X ≃ₜ ↥(Y S) :=
    fun S => (Classical.choice (hno (Y S) (hYX S) (hYconn S) (hYnt S))).symm
  let f : Set B → C(↥X, EuclideanSpace ℝ (Fin n)) :=
    fun S => ⟨fun x => (e S x : EuclideanSpace ℝ (Fin n)),
      continuous_subtype_val.comp (e S).continuous⟩
  have hrange : ∀ S : Set B, range (f S) = Y S := by
    intro S
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e S y).2
    · intro hx
      refine ⟨(e S).symm ⟨x, hx⟩, ?_⟩
      simp [f]
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    have hYeq : Y S₁ = Y S₂ := by rw [← hrange S₁, ← hrange S₂, h]
    ext b
    have hmem : ∀ S : Set B, b ∈ S ↔ (b : EuclideanSpace ℝ (Fin n)) ∈ Y S := by
      intro S
      constructor
      · intro hb
        exact Or.inr ⟨b, hb, rfl⟩
      · rintro (hbA | ⟨b', hb', hEq⟩)
        · exact (b.2.2 hbA).elim
        · have : b' = b := Subtype.ext hEq
          rwa [← this]
    rw [hmem S₁, hmem S₂, hYeq]
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ↥X
  let res : C(↥X, EuclideanSpace ℝ (Fin n)) → (D → EuclideanSpace ℝ (Fin n)) :=
    fun g d => g d
  have hres : Function.Injective res := by
    intro g₁ g₂ h
    apply DFunLike.ext
    intro x
    have heq : (g₁ : ↥X → EuclideanSpace ℝ (Fin n)) = g₂ :=
      g₁.continuous.ext_on hDdense g₂.continuous (fun d hd => congr_fun h ⟨d, hd⟩)
    exact congr_fun heq x
  have hmk_D : Cardinal.mk D ≤ Cardinal.aleph0 := by
    have : Countable D := hDcount.to_subtype
    exact Cardinal.mk_le_aleph0
  have hmk_E : Cardinal.mk (EuclideanSpace ℝ (Fin n)) ≤ Cardinal.continuum := by
    have heq : EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ) := WithLp.equiv 2 (Fin n → ℝ)
    rw [Cardinal.mk_congr heq, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fin,
      Cardinal.mk_real, Cardinal.lift_id, Cardinal.lift_id]
    calc Cardinal.continuum ^ (n : Cardinal)
        ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.natCast_lt_aleph0.le
      _ = Cardinal.continuum := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hmk_C : Cardinal.mk C(↥X, EuclideanSpace ℝ (Fin n)) ≤ Cardinal.continuum := by
    calc Cardinal.mk C(↥X, EuclideanSpace ℝ (Fin n))
        ≤ Cardinal.mk (D → EuclideanSpace ℝ (Fin n)) := Cardinal.mk_le_of_injective hres
      _ = Cardinal.mk (EuclideanSpace ℝ (Fin n)) ^ Cardinal.mk D := by simp
      _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          le_trans (Cardinal.power_le_power_right hmk_E)
            (Cardinal.power_le_power_left Cardinal.continuum_ne_zero hmk_D)
      _ = Cardinal.continuum := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hlt : Cardinal.continuum < Cardinal.continuum := by
    calc Cardinal.continuum
        < (2 : Cardinal) ^ Cardinal.continuum := Cardinal.cantor _
      _ ≤ (2 : Cardinal) ^ Cardinal.mk B := Cardinal.power_le_power_left (by norm_num) hcard
      _ = Cardinal.mk (Set B) := (Cardinal.mk_set).symm
      _ ≤ Cardinal.mk C(↥X, EuclideanSpace ℝ (Fin n)) := Cardinal.mk_le_of_injective hf
      _ ≤ Cardinal.continuum := hmk_C
  exact lt_irrefl _ hlt

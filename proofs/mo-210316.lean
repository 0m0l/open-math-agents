import OMAStatements.S_mo_210316

-- Answer: yes, with G = ℚ. The set B = A + ℚ is invariant under rational translations, so its
-- image in the circle ℝ/ℤ is invariant under a dense set of rotations, hence null or conull
-- (ergodicity of rotations). It is not null since it contains A.

namespace OMA.P210316

open MeasureTheory Set

def B (A : Set ℝ) : Set ℝ := {t | ∃ q : ℚ, t + q ∈ A}

theorem B_add (A : Set ℝ) (t : ℝ) (r : ℚ) : t + r ∈ B A ↔ t ∈ B A := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨r + q, by push_cast; rwa [← add_assoc]⟩
  · rintro ⟨q, h⟩
    exact ⟨q - r, by push_cast; convert h using 1; ring⟩

theorem B_meas {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (B A) := by
  have : B A = ⋃ q : ℚ, (fun t : ℝ => t + (q : ℝ)) ⁻¹' A := by ext; simp [B]
  rw [this]
  exact MeasurableSet.iUnion fun q => measurable_add_const (q : ℝ) hA

theorem A_sub_B (A : Set ℝ) : A ⊆ B A := fun t ht => ⟨0, by simpa using ht⟩

noncomputable def S (A : Set ℝ) : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' B A

theorem pre_S (A : Set ℝ) : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S A = B A := by
  ext t
  constructor
  · rintro ⟨s, hs, hst⟩
    have h0 : (((t - s : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, ← hst, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have : t = s + ((n : ℚ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn; push_cast; linarith
    rw [this, B_add]; exact hs
  · intro ht; exact ⟨t, ht, rfl⟩

theorem mem_S (A : Set ℝ) (x : ℝ) : ((x : AddCircle (1 : ℝ))) ∈ S A ↔ x ∈ B A := by
  rw [← pre_S A]; rfl

theorem main_true : ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → MeasurableSet A → 0 < volume A →
      ∃ G : AddSubgroup ℝ, (G : Set ℝ).Countable ∧
        volume {t ∈ Set.Icc (0 : ℝ) 1 | ∃ g ∈ G, t + g ∈ A} = 1 := by
  intro A hA hAm hApos
  let G : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  refine ⟨G, ?_, ?_⟩
  · rw [AddMonoidHom.coe_range]; exact Set.countable_range _
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | ∃ g ∈ G, t + g ∈ A} = Icc 0 1 ∩ B A := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, B, G, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨h1, g, ⟨q, rfl⟩, h⟩; exact ⟨h1, q, h⟩
    · rintro ⟨h1, q, h⟩; exact ⟨h1, q, ⟨q, rfl⟩, h⟩
  rw [hset]
  have hSm : MeasurableSet (S A) := by
    show MeasurableSet (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S A)
    rw [pre_S]; exact B_meas hAm
  have hinv : ∀ q : ℚ, ((((q : ℝ)) : AddCircle (1 : ℝ)) +ᵥ ·) ⁻¹' S A = S A := by
    intro q
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [mem_preimage, vadd_eq_add]
    rw [← QuotientAddGroup.mk_add]
    erw [mem_S, mem_S]
    rw [add_comm, B_add]
  have hdense : Dense {g : AddCircle (1 : ℝ) | (g +ᵥ ·) ⁻¹' S A = S A} := by
    have hd : DenseRange (fun q : ℚ => (((q : ℝ)) : AddCircle (1 : ℝ))) :=
      (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast
        (AddCircle.continuous_mk' 1)
    exact hd.mono (by rintro _ ⟨q, rfl⟩; exact hinv q)
  have hconst := aeconst_of_dense_setOfPred_preimage_vadd_eq (μ := volume) hSm.nullMeasurableSet hdense
  have hvol : volume (Icc (0 : ℝ) 1 ∩ B A) = volume (S A) := by
    rw [AddCircle.add_projection_respects_measure 1 0 hSm, pre_S, zero_add, inter_comm (B A)]
    exact measure_congr (Ioc_ae_eq_Icc.symm.inter Filter.EventuallyEq.rfl)
  rw [hvol]
  rcases Filter.eventuallyConst_set'.mp hconst with h | h
  · have hpos := hApos.trans_le (measure_mono (subset_inter hA (A_sub_B A)))
    rw [hvol, measure_congr h, measure_empty] at hpos
    exact (lt_irrefl _ hpos).elim
  · rw [measure_congr h, AddCircle.measure_univ, ENNReal.ofReal_one]

end OMA.P210316

theorem OMA.solution : type_of% @OMA.S_mo_210316.main := OMA.P210316.main_true

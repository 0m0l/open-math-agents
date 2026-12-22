import OMAStatements.S_mo_162640

open Filter MeasureTheory OMA.S_mo_162640
open scoped ZeroAtInfty

namespace OMA.P_mo_162640

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable abbrev E (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :=
  GroupL1 G

noncomputable abbrev D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :=
  StrongDual ℂ (GroupL1 G)

noncomputable abbrev B (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :=
  StrongDual ℂ (StrongDual ℂ (GroupL1 G))

lemma compLp_congr {a b : G → G} (h : a = b)
    (ha : MeasurePreserving a (Measure.haar : Measure G) Measure.haar)
    (hb : MeasurePreserving b (Measure.haar : Measure G) Measure.haar) (u : E G) :
    Lp.compMeasurePreserving a ha u = Lp.compMeasurePreserving b hb u := by
  subst b
  rfl

lemma translate_one (u : E G) : translate (1 : G) u = u := by
  change Lp.compMeasurePreserving (fun y : G => (1 : G)⁻¹ * y) _ u = u
  have h : (fun y : G => (1 : G)⁻¹ * y) = id := by
    funext y
    simp
  exact (compLp_congr h _ (.id _) u).trans (Lp.compMeasurePreserving_id_apply u)

lemma translate_mul (g x : G) (u : E G) :
    translate (g * x) u = translate g (translate x u) := by
  let μ : Measure G := Measure.haar
  have hg := measurePreserving_mul_left μ g⁻¹
  have hx := measurePreserving_mul_left μ x⁻¹
  have h : (fun y : G => (g * x)⁻¹ * y) =
      (fun y : G => x⁻¹ * y) ∘ (fun y : G => g⁻¹ * y) := by
    funext y
    simp [mul_assoc]
  change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (g * x)⁻¹) u =
    Lp.compMeasurePreserving _ hg (Lp.compMeasurePreserving _ hx u)
  rw [← Lp.compMeasurePreserving_comp_apply u hx hg]
  exact compLp_congr h _ _ u

lemma dualTranslate_one (f : D G) : dualTranslate (1 : G) f = f := by
  apply ContinuousLinearMap.ext
  intro u
  change f (translate (1 : G) u) = f u
  rw [translate_one]

lemma dualTranslate_mul (g x : G) (f : D G) :
    dualTranslate x (dualTranslate g f) = dualTranslate (g * x) f := by
  apply ContinuousLinearMap.ext
  intro u
  change f (translate g (translate x u)) = f (translate (g * x) u)
  rw [translate_mul]

lemma norm_dualTranslate_le (g : G) (f : D G) : ‖dualTranslate g f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  change ‖f (translate g u)‖ ≤ ‖f‖ * ‖u‖
  calc
    _ ≤ ‖f‖ * ‖translate g u‖ := f.le_opNorm _
    _ = _ := by
      change ‖f‖ * ‖Lp.compMeasurePreserving _ (measurePreserving_mul_left
        Measure.haar g⁻¹) u‖ = ‖f‖ * ‖u‖
      rw [Lp.norm_compMeasurePreserving]

lemma value_of_represents {n : B G} {T : D G →L[ℂ] C₀(G, ℂ)} (hT : Represents n T)
    (f : D G) (g : G) : T f g = coefficient n f g := by
  calc
    T f g = T (dualTranslate g f) 1 := by simpa only [mul_one] using (hT.2 f g 1).symm
    _ = coefficient n f g := hT.1 _

lemma norm_coefficient_le (n : B G) (f : D G) (g : G) :
    ‖coefficient n f g‖ ≤ ‖n‖ * ‖f‖ := by
  exact (n.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_dualTranslate_le g f) (norm_nonneg n))

noncomputable def coefficientLinear (n : B G) (hn : HasC0Coefficients n) : D G →ₗ[ℂ] C₀(G, ℂ) where
  toFun f :=
    { toFun := coefficient n f
      continuous_toFun := (hn f).1
      zero_at_infty' := (hn f).2 }
  map_add' f h := by
    apply ZeroAtInftyContinuousMap.ext
    intro g
    change n (dualTranslate g (f + h)) = n (dualTranslate g f) + n (dualTranslate g h)
    have hd : dualTranslate g (f + h) = dualTranslate g f + dualTranslate g h := by
      apply ContinuousLinearMap.ext
      intro u
      rfl
    rw [hd, map_add]
  map_smul' c f := by
    apply ZeroAtInftyContinuousMap.ext
    intro g
    change n (dualTranslate g (c • f)) = c • n (dualTranslate g f)
    have hd : dualTranslate g (c • f) = c • dualTranslate g f := by
      apply ContinuousLinearMap.ext
      intro u
      rfl
    rw [hd, map_smul]

lemma exists_represents (n : B G) (hn : HasC0Coefficients n) :
    ∃ T : D G →L[ℂ] C₀(G, ℂ), Represents n T := by
  let T := (coefficientLinear n hn).mkContinuous ‖n‖ fun f => by
    change ‖(coefficientLinear n hn f).toBCF‖ ≤ ‖n‖ * ‖f‖
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    exact norm_coefficient_le n f
  refine ⟨T, ?_, ?_⟩
  · intro f
    change n (dualTranslate (1 : G) f) = n f
    rw [dualTranslate_one]
  · intro f g x
    change n (dualTranslate x (dualTranslate g f)) = n (dualTranslate (g * x) f)
    rw [dualTranslate_mul]

lemma stabilizer_compact (n : B G) (h : HasC0Coefficients n) (hn : n ≠ 0) :
    IsCompact {g : G | ∀ f, coefficient n f g = n f} := by
  obtain ⟨f, hf⟩ : ∃ f : D G, n f ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hn (ContinuousLinearMap.ext hnone)
  have hclosed : IsClosed {g : G | ∀ f, coefficient n f g = n f} := by
    have hset : {g : G | ∀ f, coefficient n f g = n f} =
        ⋂ f : D G, {g : G | coefficient n f g = n f} := by
      ext g
      simp
    rw [hset]
    exact isClosed_iInter fun f => isClosed_eq (h f).1 continuous_const
  have hnhds : {z : ℂ | z ≠ n f} ∈ nhds 0 := by
    change ({n f} : Set ℂ)ᶜ ∈ nhds 0
    exact isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hf)
  have hev : ∀ᶠ g in cocompact G, coefficient n f g ≠ n f :=
    (h f).2.eventually hnhds
  obtain ⟨K, hK, hsub⟩ := mem_cocompact'.mp hev
  exact hK.of_isClosed_subset hclosed (fun g hg => hsub (by simpa using hg f))

end OMA.P_mo_162640

open OMA.P_mo_162640

theorem OMA.solution : type_of% @OMA.S_mo_162640.main := by
  intro G _ _ _ _ _ _ _ n
  refine ⟨?_, ?_, stabilizer_compact n⟩
  · constructor
    · intro hn
      obtain ⟨T, hT⟩ := exists_represents n hn
      refine ⟨T, hT, ?_⟩
      intro S hS
      apply ContinuousLinearMap.ext
      intro f
      apply ZeroAtInftyContinuousMap.ext
      intro g
      rw [value_of_represents hS, value_of_represents hT]
    · rintro ⟨T, hT, _⟩ f
      have heq : coefficient n f = T f := funext (fun g => (value_of_represents hT f g).symm)
      rw [heq]
      exact ⟨map_continuous (T f), zero_at_infty (T f)⟩
  · intro T hT
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg n)
      intro f
      change ‖(T f).toBCF‖ ≤ ‖n‖ * ‖f‖
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro g
      change ‖T f g‖ ≤ ‖n‖ * ‖f‖
      rw [value_of_represents hT]
      exact norm_coefficient_le n f g
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
      intro f
      rw [← hT.1 f]
      exact ((T f).toBCF.norm_coe_le_norm 1).trans (T.le_opNorm f)

import OMAStatements.S_mo_403581

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_403581_R1

open OMA.S_mo_403581 TopologicalSpace
open scoped Manifold ContDiff

private theorem smoothable_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) : Smoothable Y → Smoothable X := by
  rintro ⟨d, a, h⟩
  letI := a
  letI := h
  let H := Fin d → ℝ
  let C : ChartedSpace H X :=
    { atlas := f.transOpenPartialHomeomorph '' atlas H Y
      chartAt := fun x => f.transOpenPartialHomeomorph (chartAt H (f x))
      mem_chart_source := fun x => by simpa using (mem_chart_source H (f x))
      chart_mem_atlas := fun x => ⟨chartAt H (f x), chart_mem_atlas H (f x), rfl⟩ }
  letI := C
  refine ⟨d, C, ?_⟩
  let G := contDiffGroupoid ∞ 𝓘(ℝ, H)
  haveI : HasGroupoid X G := by
    constructor
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have compat : e.symm.trans e' ∈ G := HasGroupoid.compatible he he'
    have cancel : f.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl Y := by
      rw [← Homeomorph.symm_toOpenPartialHomeomorph,
        ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
        Homeomorph.refl_toOpenPartialHomeomorph]
    simp only [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, ← OpenPartialHomeomorph.trans_assoc]
    rwa [OpenPartialHomeomorph.trans_assoc e.symm f.toOpenPartialHomeomorph.symm
        f.toOpenPartialHomeomorph, cancel, OpenPartialHomeomorph.trans_refl]
  exact IsManifold.mk' _ _ _

private theorem smoothable_of_openEmbedding {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    Smoothable Y → Smoothable X := by
  rintro ⟨d, a, h⟩
  letI := a
  letI := h
  let U : Opens Y := ⟨Set.range f, hf.isOpen_range⟩
  exact smoothable_of_homeomorph
    (show X ≃ₜ U from hf.toIsEmbedding.toHomeomorph) ⟨d, inferInstance, inferInstance⟩

private theorem assemble {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin 6 → ℝ) X] [ChartedSpace (Fin 6 → ℝ) Y]
    [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompactSpace X] [CompactSpace Y] [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (hX : ¬ Smoothable X) (hFX : MulAction.fixedPoints Circle X = ∅)
    (hY : (MulAction.fixedPoints Circle Y).ncard = 2) :
    HasExample (fun F _ => Finite F) := by
  letI : MulAction Circle (X ⊕ Y) :=
    { smul g := Sum.map (fun x : X => g • x) (fun y : Y => g • y)
      one_smul x := by cases x <;> simp [one_smul]
      mul_smul g h x := by cases x <;> simp [mul_smul] }
  have hcont : ContinuousSMul Circle (X ⊕ Y) := by
    let f : (Circle × X) ⊕ (Circle × Y) → X ⊕ Y :=
      Sum.elim (fun p => Sum.inl (p.1 • p.2)) (fun p => Sum.inr (p.1 • p.2))
    have hf : Continuous f := continuous_sumElim.mpr
      ⟨continuous_inl.comp continuous_smul, continuous_inr.comp continuous_smul⟩
    constructor
    convert hf.comp (Homeomorph.prodSumDistrib :
      Circle × (X ⊕ Y) ≃ₜ (Circle × X) ⊕ (Circle × Y)).continuous using 1
    funext p
    rcases p with ⟨g, x | y⟩ <;> rfl
  have hfixed : MulAction.fixedPoints Circle (X ⊕ Y) =
      Sum.inr '' MulAction.fixedPoints Circle Y := by
    ext z
    cases z with
    | inl x =>
      constructor
      · intro hz
        have hx : x ∈ MulAction.fixedPoints Circle X := fun g => Sum.inl.inj (hz g)
        rw [hFX] at hx
        exact hx.elim
      · rintro ⟨y, _, hy⟩
        cases hy
    | inr y =>
      constructor
      · intro hz
        exact ⟨y, fun g => Sum.inr.inj (hz g), rfl⟩
      · rintro ⟨y', hy', hy⟩
        cases Sum.inr.inj hy
        exact fun g => congrArg Sum.inr (hy' g)
  obtain ⟨u, v, _, huv⟩ := Set.ncard_eq_two.mp hY
  refine ⟨6, X ⊕ Y, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, hcont, ?_, ?_⟩
  · exact fun h => hX (smoothable_of_openEmbedding Topology.IsOpenEmbedding.inl h)
  · rw [hfixed, huv]
    exact Set.Nonempty.image _ ⟨u, by simp⟩
  · rw [hfixed, huv]
    exact ((Set.finite_singleton v).insert u |>.image Sum.inr).to_subtype

private theorem product_charts (m n : ℕ) (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin m → ℝ) X] [ChartedSpace (Fin n → ℝ) Y] :
    Nonempty (ChartedSpace (Fin (m + n) → ℝ) (X × Y)) := by
  let e : ModelProd (Fin m → ℝ) (Fin n → ℝ) ≃ₜ (Fin (m + n) → ℝ) :=
    (Homeomorph.sumPiEquivProdPi (Fin m) (Fin n) (fun _ => ℝ)).symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
  let := e.isOpenEmbedding.singletonChartedSpace
  exact ⟨ChartedSpace.comp _ (ModelProd (Fin m → ℝ) (Fin n → ℝ)) _⟩

/- Classically H1 follows from Freedman's closed E8 manifold. The
Kirby–Siebenmann product formula with the smooth torus gives the pullback
of the nonzero class of E8. Restriction to a slice recovers that class. -/
def H1 : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin 4 → ℝ) N),
    T2Space N ∧ SecondCountableTopology N ∧ CompactSpace N ∧
    ¬ Smoothable (N × (Circle × Circle))

/- H2 is realized by the unit sphere in ℂ³ ⊕ ℝ: scalar multiplication
on ℂ³ fixes precisely the two points on the real axis. -/
def H2 : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (Fin 6 → ℝ) Y)
    (_ : MulAction Circle Y),
    T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧
    ContinuousSMul Circle Y ∧ (MulAction.fixedPoints Circle Y).ncard = 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_403581.main := by
  rintro ⟨N, tN, cN, sepN, countN, compN, hn⟩ ⟨Y, tY, cY, aY, sepY, countY, compY, contY, hy⟩
  let := tN
  let := cN
  let := sepN
  let := countN
  let := compN
  let := tY
  let := cY
  let := aY
  let := sepY
  let := countY
  let := compY
  let := contY
  let e := PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)
  letI := e.isOpenEmbedding.singletonChartedSpace
  letI : ChartedSpace (Fin 1 → ℝ) Circle := ChartedSpace.comp _ (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨cT⟩ := product_charts 1 1 Circle Circle
  letI := cT
  obtain ⟨cX⟩ := product_charts 4 2 N (Circle × Circle)
  letI := cX
  letI : MulAction Circle (N × (Circle × Circle)) :=
    { smul g x := (x.1, g * x.2.1, x.2.2)
      one_smul x := by
        rcases x with ⟨a, b, c⟩
        change (a, (1 : Circle) * b, c) = (a, b, c)
        rw [one_mul]
      mul_smul g h x := by
        change (x.1, (g * h) * x.2.1, x.2.2) = (x.1, g * (h * x.2.1), x.2.2)
        rw [mul_assoc] }
  haveI : ContinuousSMul Circle (N × (Circle × Circle)) := by
    constructor
    change Continuous (fun p : Circle × (N × (Circle × Circle)) =>
      (p.2.1, p.1 * p.2.2.1, p.2.2.2))
    fun_prop
  have hf : MulAction.fixedPoints Circle (N × (Circle × Circle)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hm := congrArg (fun y : N × (Circle × Circle) => y.2.1) (hx (-1 : Circle))
    change (-1 : Circle) * x.2.1 = x.2.1 at hm
    have hc : (-1 : Circle) = 1 := mul_right_cancel (hm.trans (one_mul _).symm)
    have hh := congrArg (fun g : Circle => (g : ℂ)) hc
    norm_num at hh
  exact assemble hn hf hy

end OMA.R_mo_403581_R1

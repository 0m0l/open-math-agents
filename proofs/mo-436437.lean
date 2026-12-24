import OMAStatements.S_mo_436437

-- Crux. For every pair of open sets U,V in R², every smooth local diffeomorphism
-- f with source in U and target in V, every smooth real gauge g on the source,
-- and every pair of smooth real one-forms A on U and B on V satisfying
-- B(f(x))(Df(x)v) = A(x)(v) + Dg(x)v for every source point x and vector v,
-- one has dB(f(x))(Df(x)v,Df(x)w) = dA(x)(v,w) for every source point x
-- and every pair of vectors v,w in R².

open scoped Manifold ContDiff
open Set TopologicalSpace ContinuousAlternatingMap
open OMA.S_mo_436437

universe u v

private abbrev q0 := ULift.{u} ℝ
private abbrev q1 := ULift.{v} (Multiplicative ℝ)

private def q2 : q1.{v} ≃ₜ ℝ :=
  (Homeomorph.ulift (X := Multiplicative ℝ)).trans (Homeomorph.refl ℝ)

private def q3 : q1.{v} ≃ₜ q0.{u} :=
  q2.trans (ContinuousLinearEquiv.ulift : q0.{u} ≃L[ℝ] ℝ).toHomeomorph.symm

private theorem q4 (a b : q1.{v}) :
    q3.{u,v} (a * b) = q3.{u,v} a + q3.{u,v} b := rfl

private theorem q5 (a : q1.{v}) :
    q3.{u,v} a⁻¹ = -q3.{u,v} a := rfl

local instance : FiniteDimensional ℝ q0.{u} :=
  FiniteDimensional.of_surjective
    (ContinuousLinearEquiv.ulift : q0.{u} ≃L[ℝ] ℝ).symm.toLinearEquiv.toLinearMap
    (ContinuousLinearEquiv.ulift : q0.{u} ≃L[ℝ] ℝ).symm.surjective

local instance : T2Space q1.{v} := q2.isEmbedding.t2Space
local instance : SecondCountableTopology q1.{v} := q2.isEmbedding.secondCountableTopology

noncomputable local instance : ChartedSpace q0.{u} q1.{v} :=
  q3.{u,v}.isOpenEmbedding.singletonChartedSpace

private theorem q6 :
    ContMDiff 𝓘(ℝ, q0.{u}) 𝓘(ℝ, q0.{u}) ∞ q3.{u,v} :=
  contMDiff_isOpenEmbedding q3.isOpenEmbedding

local instance : LieGroup 𝓘(ℝ, q0.{u}) ∞ q1.{v} := by
  refine { compatible := ?_, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · exact (q3.{u,v}.isOpenEmbedding.isManifold_singleton
      (I := 𝓘(ℝ, q0.{u})) (n := ∞)).compatible
  · apply ContMDiff.of_comp_isOpenEmbedding q3.{u,v}.isOpenEmbedding
    change ContMDiff _ _ ∞ (fun p : q1.{v} × q1.{v} => q3.{u,v} (p.1 * p.2))
    simp only [q4]
    exact (q6.comp contMDiff_fst).add (q6.comp contMDiff_snd)
  · apply ContMDiff.of_comp_isOpenEmbedding q3.{u,v}.isOpenEmbedding
    change ContMDiff _ _ ∞ (fun g : q1.{v} => q3.{u,v} g⁻¹)
    simp only [q5]
    exact contDiff_neg.contMDiff.comp q6

namespace OMA
namespace AbelianConnection

private abbrev q7 := Coordinates 2
private abbrev q8 (k : ℕ) := q7 [⋀^Fin k]→L[ℝ] q0.{u}

private theorem q9 (g : q1.{v}) :
    ⇑(extChartAt 𝓘(ℝ, q0.{u}) g) = q3.{u,v} := rfl

private theorem q10 (g : q1.{v}) :
    ⇑(extChartAt 𝓘(ℝ, q0.{u}) g).symm = q3.{u,v}.symm := by
  funext y
  apply q3.{u,v}.injective
  rw [Homeomorph.apply_symm_apply]
  exact q3.{u,v}.isOpenEmbedding.toOpenPartialHomeomorph_right_inv
    q3.{u,v} (q3.{u,v}.surjective y)

private theorem q11 {g : q7 → q1.{v}} {S : Set q7} {x : q7}
    (hg : ContMDiffOn 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) ∞ g S) (hx : x ∈ S) :
    (mfderivWithin 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) g S x : q7 →L[ℝ] q0.{u}) =
      fderivWithin ℝ (fun z => q3.{u,v} (g z)) S x := by
  have hd := (hg x hx).mdifferentiableWithinAt (by simp)
  simp only [mfderivWithin, hd, if_true, writtenInExtChartAt, q9,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, Function.comp_def, id_eq]
  exact @if_pos True _ True.intro _ _ _

private theorem q12 (g : q1.{v}) (dg : q7 →L[ℝ] q0.{u}) (v : q7) (a : q0.{u}) :
    pushGauge g dg v a = dg v + a := by
  have hs : ContMDiff 𝓘(ℝ, q0.{u}) 𝓘(ℝ, q0.{u}) ∞ (fun h : q1.{v} => h * g⁻¹) :=
    contMDiff_id.mul contMDiff_const
  have hd := (hs g).mdifferentiableAt (by simp)
  have h₁ : (mfderiv 𝓘(ℝ, q0.{u}) 𝓘(ℝ, q0.{u}) (fun h : q1.{v} => h * g⁻¹) g) =
      ContinuousLinearMap.id ℝ q0.{u} := by
    simp only [mfderiv, hd, if_true, writtenInExtChartAt, q9, q10,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, Function.comp_def,
      q4, Homeomorph.apply_symm_apply]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (q3.{u,v} g)).add_const (q3.{u,v} g⁻¹)).fderiv
  have he : (fun h : q1.{v} => g * h * g⁻¹) = id := funext fun h => by
    simp [mul_comm g h, mul_assoc]
  have h₂ : (mfderiv 𝓘(ℝ, q0.{u}) 𝓘(ℝ, q0.{u}) (fun h : q1.{v} => g * h * g⁻¹) 1) =
      ContinuousLinearMap.id ℝ q0.{u} := by
    rw [he, mfderiv_id]
    rfl
  simp only [pushGauge, h₁, h₂]
  rfl

private theorem q13 {g : q7 → q1.{v}} {S : Set q7} {x : q7}
    (hg : ContMDiffOn 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) ∞ g S) (hx : x ∈ S)
    (v : q7) (a : q0.{u}) :
    pushGauge (g x) (mfderivWithin 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) g S x) v a =
      fderivWithin ℝ (fun z => q3.{u,v} (g z)) S x v + a := by
  erw [q12]
  exact congrArg (fun L : q7 →L[ℝ] q0.{u} => L v + a) (q11 hg hx)

private noncomputable def q14 : (q7 →L[ℝ] q0.{u}) ≃ₗᵢ[ℝ] q8.{u} 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := q7) (F := q0.{u}) (0 : Fin 1)

private theorem q15 : ContDiff ℝ ∞ (fun L : q7 →L[ℝ] q0.{u} => q14.{u} L) :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := q7 →L[ℝ] q0.{u}) (F := q8.{u} 1) q14.{u}

private noncomputable def q16 {U : Opens q7} (A : LocalConnections q0.{u} U) (x : q7) :
    q8.{u} 1 := q14 (extendByZero U A.vertical x)

private theorem q17 {U : Opens q7} (A : LocalConnections q0.{u} U) :
    ContDiffOn ℝ ∞ (q16 A) U :=
  q15.comp_contDiffOn A.smoothVertical

private noncomputable def q18 {U : Opens q7} (A : LocalConnections q0.{u} U) (x : q7) :
    q8.{u} 2 := extDerivWithin (q16 A) U x

private theorem q19 {U V : Opens q7}
    {A : LocalConnections q0.{u} U} {B : LocalConnections q0.{u} V}
    {f : OpenPartialHomeomorph q7 q7} {g : q7 → q1.{v}}
    {hU : f.source ⊆ U} {hV : f.target ⊆ V}
    (hf : ContDiffOn ℝ ∞ f f.source) (hg : ContMDiffOn 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) ∞ g f.source)
    (h : RelatedInputs A B f g hU hV)
    {x : q7} (hx : x ∈ f.source) :
    (q18 B (f x)).compContinuousLinearMap (fderivWithin ℝ f f.source x) =
      q18 A x := by
  let gR : q7 → q0.{u} := fun y => q3.{u,v} (g y)
  have hgs : ContDiffOn ℝ ∞ gR f.source := contMDiffOn_iff_contDiffOn.mp (q6.comp_contMDiffOn hg)
  let g₀ : q7 → q8.{u} 0 := fun y => constOfIsEmpty ℝ q7 (Fin 0) (gR y)
  have h₀ : ContDiffOn ℝ ∞ g₀ f.source :=
    (constOfIsEmptyLIE ℝ q7 q0.{u} (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      |>.comp_contDiffOn hgs
  have hs := f.open_source.uniqueDiffOn (𝕜 := ℝ)
  have hmem : x ∈ closure (interior f.source) := by
    rw [f.open_source.interior_eq]
    exact subset_closure hx
  have hmap : MapsTo f f.source (V : Set q7) := fun y hy => hV (f.map_source hy)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hpb := extDerivWithin_pullback
    («ω» := q16 B) (f := (f : q7 → q7)) (s := f.source) (t := (V : Set q7))
    ((q17 B (f x) (hmap hx)).differentiableWithinAt (by simp))
    (hf x hx) h2 hs hmem hx hmap
  have hform : EqOn
      (fun y => (q16 B (f y)).compContinuousLinearMap (fderivWithin ℝ f f.source y))
      (fun y => q16 A y + extDerivWithin g₀ f.source y) f.source := by
    intro y hy
    apply ContinuousAlternatingMap.ext
    intro m
    dsimp only [g₀]
    rw [extDerivWithin_constOfIsEmpty gR (hs y hy)]
    have hv := (h y hy (m 0) 0).2
    erw [q13 hg hy] at hv
    simp only [compContinuousLinearMap_apply, q16, q14, ofSubsingletonLIE_apply,
      ofSubsingleton_apply_apply, extendByZero, ContinuousAlternatingMap.add_apply,
      Function.comp_apply]
    rw [dif_pos (show f y ∈ V from hmap hy), dif_pos (show y ∈ U from hU hy)]
    exact hv.trans (add_comm _ _)
  have hD : ContDiffOn ℝ ∞ (extDerivWithin g₀ f.source) f.source :=
    (alternatizeUncurryFinCLM ℝ q7 q0.{u}).contDiff.comp_contDiffOn
      (h₀.fderivWithin hs (by simp))
  have hzero := extDerivWithin_extDerivWithin_apply (h₀ x hx)
    h2 hs hmem hx
  calc
    _ = extDerivWithin
        (fun y => (q16 B (f y)).compContinuousLinearMap (fderivWithin ℝ f f.source y))
        f.source x := hpb.symm
    _ = extDerivWithin (fun y => q16 A y + extDerivWithin g₀ f.source y) f.source x :=
      extDerivWithin_congr' hform hx
    _ = extDerivWithin (q16 A) f.source x := by
      rw [extDerivWithin_fun_add (hs x hx)
        ((q17 A x (hU hx)).differentiableWithinAt (by simp) |>.mono hU)
        ((hD x hx).differentiableWithinAt (by simp)), hzero, add_zero]
    _ = q18 A x := by
      unfold q18 extDerivWithin
      rw [fderivWithin_of_isOpen f.open_source hx, fderivWithin_of_isOpen U.isOpen (hU hx)]

private noncomputable def q20 :
    q8.{u} 2 →L[ℝ] q7 →L[ℝ] q7 →L[ℝ] q0.{u} :=
  (ContinuousLinearMap.compL ℝ q7 (q8.{u} 1) (q7 →L[ℝ] q0.{u})
    q14.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (curryLeftLI (𝕜 := ℝ) (E := q7) (F := q0.{u}) (n := 1)).toContinuousLinearMap

private theorem q21 (c : q8.{u} 2) (v w : q7) :
    q20 c v w = c ![v, w] := by
  have he := q14.apply_symm_apply (c.curryLeft v)
  have hm := congrArg (fun l : q8.{u} 1 => l (fun _ => w)) he
  simpa [q20, q14, show Matrix.vecCons v (fun _ : Fin 1 => w) = ![v, w] by
    funext i
    fin_cases i <;> rfl] using hm

private noncomputable def q22 :
    q8.{u} 2 →L[ℝ] q7 →L[ℝ] (q7 [×1]→L[ℝ] q0.{u}) :=
  (ContinuousLinearMap.compL ℝ q7 (q8.{u} 1) (q7 [×1]→L[ℝ] q0.{u})
    (toContinuousMultilinearMapCLM ℝ)).comp
    (curryLeftLI (𝕜 := ℝ) (E := q7) (F := q0.{u}) (n := 1)).toContinuousLinearMap

private noncomputable def q23 (k : Fin 2) :
    q8.{u} 2 →L[ℝ] q7 →L[ℝ] (q7 [×k.val]→L[ℝ] q0.{u}) :=
  if h : k = 1 then h.symm ▸ q22 else 0

private theorem q24 (c : q8.{u} 2) (v : q7) :
    q23 0 c v = 0 := by simp [q23]

private theorem q25 (c : q8.{u} 2) (v : q7) (m : Fin 1 → q7) :
    q23 1 c v m = q20 c v (m 0) := by
  rw [q21]
  simp only [q23, dif_pos rfl, q22, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
    curryLeftLI_apply]
  change c (Matrix.vecCons v m) = c ![v, m 0]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem q26 {U : Opens q7} (A : LocalConnections q0.{u} U) :
    ContDiffOn ℝ ∞ (q18 A) U :=
  (alternatizeUncurryFinCLM ℝ q7 q0.{u}).contDiff.comp_contDiffOn
    ((q17 A).fderivWithin U.isOpen.uniqueDiffOn (by simp))

private theorem q27
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : Opens T} {U : Opens q7} (A : D → LocalConnections q0.{u} U)
    (hA : SmoothFamily D U (fun t => (A t).vertical)) :
    SmoothFamily D U (fun t x => q18 (A t) x) := by
  let S : Set (T × q7) := (D : Set T) ×ˢ (U : Set q7)
  let F : T × q7 → q8.{u} 1 := fun z =>
    q14 (extendByZero D (fun t => extendByZero U (A t).vertical z.2) z.1)
  have hS : IsOpen S := D.isOpen.prod U.isOpen
  have hF : ContDiffOn ℝ ∞ F S :=
    q15.comp_contDiffOn hA
  let i := ContinuousLinearMap.inr ℝ T q7
  let L : ((T × q7) →L[ℝ] q8.{u} 1) →L[ℝ] (q7 →L[ℝ] q8.{u} 1) :=
    (ContinuousLinearMap.compL ℝ q7 (T × q7) (q8.{u} 1)).flip i
  apply ((alternatizeUncurryFinCLM ℝ q7 q0.{u}).comp L).contDiff.comp_contDiffOn
    (hF.fderivWithin hS.uniqueDiffOn (by simp)) |>.congr
  rintro ⟨t, x⟩ (h : t ∈ D ∧ x ∈ U)
  rcases h with ⟨ht, hx⟩
  change extendByZero D (fun t => extendByZero U (fun z => q18 (A t) z) x) t = _
  simp only [extendByZero, dif_pos ht, dif_pos hx, q18]
  change alternatizeUncurryFin (fderivWithin ℝ (q16 (A ⟨t, ht⟩)) U x) =
    alternatizeUncurryFin ((fderivWithin ℝ F S (t, x)).comp i)
  congr 1
  have he : EqOn (q16 (A ⟨t, ht⟩)) (fun z => F (t, z)) U := by
    intro z hz
    simp [q16, F, extendByZero, ht, hz]
  rw [fderivWithin_congr he (he hx)]
  have hi : HasFDerivAt (fun z : q7 => (t, z)) i x := by
    change HasFDerivAt (fun z : q7 => (t, id z))
      ((0 : q7 →L[ℝ] T).prod (ContinuousLinearMap.id ℝ q7)) x
    exact (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have hMaps : MapsTo (fun z : q7 => (t, z)) (U : Set q7) S := fun z hz => ⟨ht, hz⟩
  exact (((hF (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
    x hi.hasFDerivWithinAt hMaps).fderivWithin (U.isOpen.uniqueDiffWithinAt hx)

private theorem q28 {S : Set q7} {f : q7 → q7}
    (hf : ContDiffOn ℝ ∞ f S) (x : q7) (L : q7 →L[ℝ] q0.{u}) :
    ContDiffOn ℝ ∞ (fun z => L (f z - f x)) S :=
  L.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)

private theorem q29 {S : Set q7} (hS : IsOpen S) {x : q7} (hx : x ∈ S)
    {f : q7 → q7} (hf : ContDiffOn ℝ ∞ f S)
    (c : q8.{u} 2) (v : q7) (L : q7 →L[ℝ] q0.{u})
    (hL : L.comp (fderivWithin ℝ f S x) = q20 c v) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => L (f z - f x)) S x = q23 k c v := by
  have hu := hS.uniqueDiffWithinAt (𝕜 := ℝ) hx
  fin_cases k
  · change iteratedFDerivWithin ℝ 0 (fun z => L (f z - f x)) S x = q23 0 c v
    rw [q24]
    ext m
    simp
  · have hd : HasFDerivWithinAt (fun z => L (f z - f x))
        (L.comp (fderivWithin ℝ f S x)) S x :=
      L.hasFDerivAt.comp_hasFDerivWithinAt x
        (((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.sub_const (f x))
    apply ContinuousMultilinearMap.ext
    intro m
    change iteratedFDerivWithin ℝ 1 (fun z => L (f z - f x)) S x m = q23 1 c v m
    rw [iteratedFDerivWithin_one_apply hu, hd.fderivWithin hu, hL, q25]

private theorem q30 {S : Set q7} (hS : IsOpen S) {x : q7} (hx : x ∈ S)
    (c : q8.{u} 2) (v : q7) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => q20 c v (z - x)) S x = q23 k c v :=
  q29 hS hx (f := id) contDiff_id.contDiffOn c v (q20 c v)
    (by rw [fderivWithin_id (hS.uniqueDiffWithinAt hx), ContinuousLinearMap.comp_id]) k

private theorem q31 {S : Set q7} (hS : IsOpen S) {x : q7} (hx : x ∈ S)
    {a b : q7 → q0.{u}} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => a z + b z) S x =
      iteratedFDerivWithin ℝ k.val a S x + iteratedFDerivWithin ℝ k.val b S x := by
  have hk : (k.val : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (k.val : ℕ∞) ≤ ⊤ from le_top)
  exact fun_iteratedFDerivWithin_add_apply (i := k.val)
    ((ha x hx).of_le hk) ((hb x hx).of_le hk) hS.uniqueDiffOn hx

private theorem q32 {S : Set q7} (hS : IsOpen S) {x : q7} (hx : x ∈ S)
    {a b : q7 → q0.{u}} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => a z - b z) S x =
      iteratedFDerivWithin ℝ k.val a S x - iteratedFDerivWithin ℝ k.val b S x := by
  have hk : (k.val : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (k.val : ℕ∞) ≤ ⊤ from le_top)
  exact fun_iteratedFDerivWithin_sub_apply (i := k.val)
    ((ha x hx).of_le hk) ((hb x hx).of_le hk) hS.uniqueDiffOn hx

private noncomputable def q33 {U : Opens q7}
    (A : LocalConnections q0.{u} U) (L : LiftCoefficients q0.{u} 1 1 U) : LiftCoefficients q0.{u} 1 1 U where
  base := L.base
  gauge k x := L.gauge k x + q23 k (q18 A x)
  smoothBase := L.smoothBase
  smoothGauge k := by
    refine ((L.smoothGauge k).add
      ((q23 k).contDiff.comp_contDiffOn (q26 A))).congr ?_
    intro x hx
    change x ∈ U at hx
    simp only [extendByZero, dif_pos hx, Function.comp_apply]
  realizes x v := by
    obtain ⟨ξ, a, hξ, ha, hξ₀, hξJ, haJ⟩ := L.realizes x v
    let b : q7 → q0.{u} := fun z => q20 (q18 A x) v (z - x)
    have hb : ContDiffOn ℝ ∞ b U :=
      q28 (f := id) contDiff_id.contDiffOn (x : q7) (q20 (q18 A x) v)
    refine ⟨ξ, fun z => a z + b z, hξ, ha.add hb, hξ₀, hξJ, fun k => ?_⟩
    rw [q31 U.isOpen x.property ha hb, haJ k,
      q30 U.isOpen x.property (q18 A x) v k]
    rfl

private theorem q34
    (L : ∀ U : Opens q7, LocalConnections q0.{u} U → LiftCoefficients q0.{u} 1 1 U)
    (hL : IsGaugeNatural q1.{v} L) :
    IsGaugeNatural q1.{v} (fun U A => q33 A (L U A)) := by
  constructor
  · intro U V A B f g hU hV hf hfi hg hAB x hx v ξ a hξ ha hξJ haJ
    let y : q7 := f x
    let df := fderivWithin ℝ f f.source x
    let δ := q20 (q18 B y) (df v)
    let b : q7 → q0.{u} := fun z => δ (f z - f x)
    let a₀ : q7 → q0.{u} := fun z => a z - b z
    have hy : y ∈ f.target := f.map_source hx
    have hb := q28 hf x δ
    have hc := q19 hf hg hAB hx
    have hd : δ.comp df = q20 (q18 A x) v := by
      apply ContinuousLinearMap.ext
      intro w
      change q20 (q18 B y) (df v) (df w) = q20 (q18 A x) v w
      rw [q21, q21, ← hc, compContinuousLinearMap_apply]
      congr 1
      funext i
      fin_cases i <;> rfl
    have ha₀ : ContDiffOn ℝ ∞ a₀ f.source := ha.sub hb
    have ha₀J : ∀ k : Fin 2, iteratedFDerivWithin ℝ k.val a₀ f.source x =
        (L U A).gauge k ⟨x, hU hx⟩ v := by
      intro k
      change iteratedFDerivWithin ℝ k.val (fun z => a z - b z) f.source x = _
      rw [q32 f.open_source hx ha hb, haJ k,
        q29 f.open_source hx hf (q18 A x) v δ hd k]
      change (L U A).gauge k ⟨x, hU hx⟩ v + q23 k (q18 A x) v
        - q23 k (q18 A x) v = _
      exact add_sub_cancel_right _ _
    obtain ⟨hbase, hgauge⟩ :=
      hL.1 U V A B f g hU hV hf hfi hg hAB x hx v ξ a₀ hξ ha₀ hξJ ha₀J
    let b' : q7 → q0.{u} := fun z => δ (z - y)
    let push : (q7 → q0.{u}) → q7 → q0.{u} := fun a z =>
      pushGauge (g (f.symm z)) (mfderivWithin 𝓘(ℝ, q7) 𝓘(ℝ, q0.{u}) g f.source (f.symm z))
        (ξ (f.symm z)) (a (f.symm z))
    have hb' : ContDiffOn ℝ ∞ b' f.target :=
      q28 (f := id) contDiff_id.contDiffOn y δ
    have hp : ContDiffOn ℝ ∞ (push a₀) f.target := by
      let gR : q7 → q0.{u} := fun z => q3.{u,v} (g z)
      have hgs : ContDiffOn ℝ ∞ gR f.source := contMDiffOn_iff_contDiffOn.mp (q6.comp_contMDiffOn hg)
      have hgm := hgs.fderivWithin f.open_source.uniqueDiffOn (m := ∞) (by simp)
      have hm : MapsTo f.symm f.target f.source := fun z hz => f.symm.map_source hz
      refine (((hgm.clm_apply hξ).add ha₀).comp hfi hm).congr ?_
      intro z hz
      dsimp only [push]
      erw [q13 hg (f.symm.map_source hz)]
      rfl
    have heq : EqOn (push a) (fun z => push a₀ z + b' z) f.target := by
      intro z hz
      dsimp only [push]
      erw [q12, q12]
      dsimp only [a₀, b, b']
      rw [f.right_inv hz]
      abel
    refine ⟨hbase, fun k => ?_⟩
    change iteratedFDerivWithin ℝ k.val (push a) f.target y =
      (q33 B (L V B)).gauge k ⟨y, hV hy⟩ (df v)
    rw [iteratedFDerivWithin_congr heq hy, q31 f.open_target hy hp hb',
      hgauge k, q30 f.open_target hy (q18 B y) (df v) k]
    rfl
  · intro p D U A hΓ hA
    obtain ⟨hbase, hgauge⟩ := hL.2 p D U A hΓ hA
    refine ⟨hbase, fun k => ?_⟩
    have hF := q27 A hA
    refine ((hgauge k).add ((q23 k).contDiff.comp_contDiffOn hF)).congr ?_
    rintro ⟨t, x⟩ (h : t ∈ D ∧ x ∈ U)
    rcases h with ⟨ht, hx⟩
    simp [extendByZero, ht, hx, q33]

private noncomputable def q35 : q7 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 0

private noncomputable def q36 : q7 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 1

private noncomputable def q37 : q7 →L[ℝ] q7 →L[ℝ] q0.{u} :=
  q35.smulRight (q36.smulRight (ULift.up (1 : ℝ)))

private noncomputable def q38 : LocalConnections q0.{u} (⊤ : Opens q7) where
  christoffel := fun _ => 0
  vertical := fun x => q37.{u} (x : q7)
  smoothChristoffel := by
    refine (contDiffOn_const (c := (0 : q7 →L[ℝ] q7 →L[ℝ] q7))).congr ?_
    intro x hx
    simp [extendByZero]
  smoothVertical := by
    refine q37.{u}.contDiff.contDiffOn.congr ?_
    intro x hx
    simp [extendByZero]
  symmetric _ _ _ := rfl

private theorem q39 (v w : q7) :
    q18 q38.{u} 0 ![v, w] =
      q35 v • (q36 w • (ULift.up (1 : ℝ) : q0.{u})) -
        q35 w • (q36 v • (ULift.up (1 : ℝ) : q0.{u})) := by
  let L := q14.toContinuousLinearEquiv.toContinuousLinearMap.comp
    q37.{u}
  have he : EqOn (q16 q38) L (⊤ : Opens q7) := by
    intro x hx
    simp [q16, q38, L, extendByZero]
  unfold q18
  rw [extDerivWithin_congr' he (by simp : (0 : q7) ∈ (⊤ : Opens q7))]
  simp only [Opens.coe_top, extDerivWithin_univ, extDeriv, L.fderiv]
  simp [alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth, L, q14, q37, sub_eq_add_neg]

private theorem q40 :
    ¬ ∃! L : ∀ U : Opens q7, LocalConnections q0.{u} U → LiftCoefficients q0.{u} 1 1 U,
      IsGaugeNatural q1.{v} L := by
  rintro ⟨L, hL, hunique⟩
  have he := hunique (fun U A => q33 A (L U A)) (q34 L hL)
  let x : (⊤ : Opens q7) := ⟨0, by simp⟩
  let v : q7 := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let w : q7 := PiLp.single 2 (1 : Fin 2) (1 : ℝ)
  have he' := congrArg
    (fun K : ∀ U : Opens q7, LocalConnections q0.{u} U → LiftCoefficients q0.{u} 1 1 U =>
      (K ⊤ q38).gauge 1 x v (fun _ => w)) he
  change (L ⊤ q38).gauge 1 x v (fun _ => w) +
      q23 1 (q18 q38 0) v (fun _ => w) =
      (L ⊤ q38).gauge 1 x v (fun _ => w) at he'
  rw [q25, q21, q39] at he'
  have hvw :
      q35 v • (q36 w • (ULift.up (1 : ℝ) : q0.{u})) -
        q35 w • (q36 v • (ULift.up (1 : ℝ) : q0.{u})) =
          ULift.up (1 : ℝ) := by
    simp [q35, q36, v, w]
  rw [hvw] at he'
  have hreal := congrArg ULift.down he'
  change _ + (1 : ℝ) = _ at hreal
  linarith

end AbelianConnection
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436437.main) := by
  intro h
  exact OMA.AbelianConnection.q40 (h 2 (ULift ℝ) (ULift (Multiplicative ℝ)) 1 1 le_rfl)

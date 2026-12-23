import Mathlib

/-!
# Two natural maps associated with the nerve of a cover

MathOverflow question by Roberto Frigerio.
Source: https://mathoverflow.net/questions/236223
Credit: @evnsnclr

In every degree, the real singular cohomology pullback along the map given by a
subordinate partition of unity agrees with the map through the total
Čech–singular complex of the sheafified real singular cochains.

The opening sentence gives paracompactness and local contractibility as
examples. The sentence beginning «Since X is nice enough» requires the
global singular-to-sheaf cochain map to induce an isomorphism. This is
expressed by lifting sheaf cocycles modulo coboundaries and reflecting
coboundaries of singular cocycles, in every degree. The supplied subordinate
partition of unity gives the stated exactness of the augmented Čech rows:
multiplication of a cochain by a partition weight evaluated at the first
vertex defines multiplication on germs. Each resulting local section
extends by zero off the support of its weight. The locally finite sum
of these operators gives the usual Čech contraction by insertion of an index.
The strict inequalities in the Čech product use an arbitrary linear order
on the index type. All intersections are included, with the zero space of
sections on each empty intersection.
The topological realization uses the weak topology of its closed simplices,
as in Frigerio and Maffei, and the formula for the first map gives its
barycentric coordinates. Subordinate has the usual closed-support meaning
from Mathlib's partition of unity.

The associated sheaf in the second map is represented by locally compatible
germs of singular cochains. Equality of sections is checked at every point.
The two differentials in the question give the total differential
horizontal plus (-1)^p times vertical on input bidegree (p,q), the
convention of Frigerio and Maffei. The canonical comparison to simplicial
cochains evaluates on the affine singular simplex with the vertices in
increasing order. The restriction column represents φ ∘ ψ, and the
constant row after that comparison represents j. Applying φ ∘ ψ to the
equality asked in the final sentence gives (φ ∘ ψ) ∘ f* = j. In degree n
this says that the difference on every real singular n-cocycle is a total
coboundary. The previous total degree is zero when n is zero.

Frigerio and Maffei prove the comparison for ordinary singular cochains on
the intersections in Theorem 1.1. The componentwise maps to sheaf sections
preserve the constant row and the restriction of global cochains, so the
ordinary total coboundary maps to the sheafified one.
https://doi.org/10.4310/HHA.2021.v23.n2.a4

Controls. In the open-star cover of the triangular circle, sampled at
quarter-edge steps, exact rational arithmetic checked the vertical local
primitive differences against pulled-back edge integrals and the horizontal
differences against the negatives of the ordered nerve edge values. All
125 integral assignments from -2 through 2 on the three oriented edges
agreed, including 106 with nonzero circulation. In degree zero the
restriction column and constant row agreed on all six incidences of the
three-point discrete cover by pairs for each constant value from -2 to 2.
For the domain check, every singular simplex in an open subset of the
Cantor set is constant by connectedness of the simplex. Cochains in each
degree are therefore arbitrary functions on the open subset. These already
form a sheaf, so the global comparison is an isomorphism in this case.
-/

namespace OMA.S_mo_236223

open Set Function Filter
open scoped BigOperators Topology

noncomputable section

variable {X I : Type*} [TopologicalSpace X]

abbrev StandardSimplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

abbrev SingularSimplex (Y : Type*) [TopologicalSpace Y] (n : ℕ) :=
  C(StandardSimplex n, Y)

abbrev Cochain (Y : Type*) [TopologicalSpace Y] (n : ℕ) :=
  SingularSimplex Y n → ℝ

def simplexFace {q : ℕ} (k : Fin (q + 2)) :
    C(StandardSimplex q, StandardSimplex (q + 1)) :=
  ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map k.succAbove⟩

def coboundary {Y : Type*} [TopologicalSpace Y] {n : ℕ} (a : Cochain Y n) :
    Cochain Y (n + 1) :=
  fun s => ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * a (s.comp (simplexFace k))

def barycentric (U : I → Set X) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
    (∃ F : Finset I, support w ⊆ (F : Set I) ∧ (∑ i ∈ F, w i) = 1) ∧
    (∃ x : X, ∀ i ∈ support w, x ∈ U i)

def Nerve (U : I → Set X) := {w : I → ℝ // barycentric U w}

abbrev FaceChart (U : I → Set X) (F : Finset I) :=
  {w : I → ℝ // barycentric U w ∧ support w ⊆ (F : Set I)}

def chartInclusion (U : I → Set X) (F : Finset I) (w : FaceChart U F) : Nerve U :=
  ⟨w.val, w.property.1⟩

instance (U : I → Set X) : TopologicalSpace (Nerve U) :=
  ⨆ F : Finset I, TopologicalSpace.coinduced (chartInclusion U F) inferInstance

abbrev chartContinuous (U : I → Set X) (F : Finset I) :
    Continuous (chartInclusion U F) :=
  continuous_iSup_rng (i := F) continuous_coinduced_rng

def partitionPoint (U : I → Set X) (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (x : X) : Nerve U :=
  ⟨fun i => ρ i x, fun i => ρ.nonneg i x,
    ⟨ρ.finsupport x, (ρ.coe_finsupport x).superset, ρ.sum_finsupport (mem_univ x)⟩,
    ⟨x, fun i hi => hρ i (subset_closure hi)⟩⟩

def nerveMap (U : I → Set X) (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U) :
    C(X, Nerve U) := by
  refine ⟨partitionPoint U ρ hρ, continuous_iff_continuousAt.2 fun x => ?_⟩
  obtain ⟨F, hF⟩ := ρ.exists_finset_nhds x
  let W : Set X := {y | support (ρ · y) ⊆ (F : Set I)}
  have hW : W ∈ 𝓝 x := hF.mono fun _ hy => hy.2
  have hchart : Continuous (fun y : W =>
      (⟨fun i => ρ i y.val, (partitionPoint U ρ hρ y.val).property, y.property⟩ :
        FaceChart U F)) :=
    (continuous_pi fun i => (ρ i).continuous.comp continuous_subtype_val).subtype_mk _
  have hOn : ContinuousOn (partitionPoint U ρ hρ) W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y : W => partitionPoint U ρ hρ y.val)
    exact (chartContinuous U F).comp hchart
  exact (hOn x (mem_of_mem_nhds hW)).continuousAt hW

variable [LinearOrder I]

abbrev Tuple (I : Type*) [LinearOrder I] (p : ℕ) := Fin (p + 1) ↪o I

def intersection (U : I → Set X) {p : ℕ} (t : Tuple I p) : Set X :=
  {x | ∀ i, x ∈ U (t i)}

def deleteVertex {p : ℕ} (t : Tuple I (p + 1)) (k : Fin (p + 2)) : Tuple I p :=
  (Fin.succAboveOrderEmb k).trans t

abbrev intersectionSubset (U : I → Set X) {p : ℕ} (t : Tuple I (p + 1))
    (k : Fin (p + 2)) : intersection U t ⊆ intersection U (deleteVertex t k) :=
  fun _ hx i => hx (k.succAbove i)

abbrev NerveSimplex (U : I → Set X) (p : ℕ) :=
  {t : Tuple I p // (intersection U t).Nonempty}

def faceWeights {p : ℕ} (t : Tuple I p) (z : StandardSimplex p) (i : I) : ℝ :=
  if hi : i ∈ Set.range t then z.val (Classical.choose hi) else 0

abbrev faceWeightsAt {p : ℕ} (t : Tuple I p) (z : StandardSimplex p)
    (j : Fin (p + 1)) : faceWeights t z (t j) = z.val j := by
  have hj : t j ∈ Set.range t := ⟨j, rfl⟩
  rw [faceWeights, dif_pos hj]
  exact congrArg (fun k => z.val k) (t.injective (Classical.choose_spec hj))

def characteristic (U : I → Set X) {p : ℕ} (t : NerveSimplex U p) :
    SingularSimplex (Nerve U) p := by
  classical
  let F := Finset.univ.image t.val
  have hs (z : StandardSimplex p) : support (faceWeights t.val z) ⊆ (F : Set I) := by
    intro i hi
    by_cases hr : i ∈ Set.range t.val
    · obtain ⟨j, rfl⟩ := hr
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · exact (hi (dif_neg hr)).elim
  have hb (z : StandardSimplex p) : barycentric U (faceWeights t.val z) := by
    refine ⟨fun i => ?_, ⟨F, hs z, ?_⟩, ?_⟩
    · by_cases hi : i ∈ Set.range t.val
      · rw [faceWeights, dif_pos hi]
        exact z.property.1 _
      · simp [faceWeights, hi]
    · change ∑ i ∈ Finset.univ.image t.val, faceWeights t.val z i = 1
      rw [Finset.sum_image (fun _ _ _ _ h => t.val.injective h)]
      simp_rw [faceWeightsAt]
      exact z.property.2
    · obtain ⟨x, hx⟩ := t.property
      refine ⟨x, fun i hi => ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs z hi)
      exact hx j
  refine ⟨fun z => chartInclusion U F ⟨faceWeights t.val z, hb z, hs z⟩,
    (chartContinuous U F).comp ((continuous_pi fun i => ?_).subtype_mk _)⟩
  by_cases hi : i ∈ Set.range t.val
  · simp only [faceWeights, dif_pos hi]
    exact (continuous_apply (Classical.choose hi)).comp continuous_subtype_val
  · simp only [faceWeights, dif_neg hi]
    exact continuous_const

abbrev SimplexIn (V : Set X) (q : ℕ) :=
  {s : SingularSimplex X q // ∀ z, s z ∈ V}

abbrev CochainIn (V : Set X) (q : ℕ) := SimplexIn V q → ℝ

def enlarge {V W : Set X} {q : ℕ} (h : V ⊆ W) (s : SimplexIn V q) :
    SimplexIn W q :=
  ⟨s.val, fun z => h (s.property z)⟩

def faceIn {V : Set X} {q : ℕ} (s : SimplexIn V (q + 1)) (k : Fin (q + 2)) :
    SimplexIn V q :=
  ⟨s.val.comp (simplexFace k), fun z => s.property (simplexFace k z)⟩

/-- Representatives identify when they agree on all simplices in some open
neighborhood of the point inside the given open set. -/
def germEq {V : Set X} {q : ℕ} (x : V) (a b : CochainIn V q) : Prop :=
  ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧
    ∃ h : W ⊆ V, ∀ s : SimplexIn W q, a (enlarge h s) = b (enlarge h s)

/-- A section of the associated sheaf represented by a cochain for each germ.
The local compatibility condition says that these germs come locally from
one cochain. A representative on a smaller open extends by zero on the
other simplices, so representatives can be taken on the entire open V. -/
def SectionReps (V : Set X) (q : ℕ) :=
  {a : V → CochainIn V q //
    ∀ x : V, ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧ W ⊆ V ∧
      ∀ y : V, y.val ∈ W → germEq y (a x) (a y)}

def sectionCoboundaryAt {V : Set X} {q : ℕ} (a : SectionReps V q) (x : V) :
    CochainIn V (q + 1) :=
  fun s => ∑ k : Fin (q + 2), (-1 : ℝ) ^ k.val * a.val x (faceIn s k)

def IsSectionCoboundary (V : Set X) :
    (n : ℕ) → (V → CochainIn V n) → Prop
  | 0, a => ∀ x, germEq x (a x) 0
  | n + 1, a => ∃ b : SectionReps V n, ∀ x,
      germEq x (a x) (sectionCoboundaryAt b x)

def IsSingularCoboundary (X : Type*) [TopologicalSpace X] :
    (n : ℕ) → Cochain X n → Prop
  | 0, a => a = 0
  | n + 1, a => ∃ b : Cochain X n, a = coboundary b

/-- Surjectivity and injectivity on cohomology for the canonical map from
singular cochains to global sections of their associated sheaf. -/
def SingularSheafComparisonIsIso (X : Type*) [TopologicalSpace X] : Prop :=
  (∀ n (a : SectionReps (univ : Set X) n),
    (∀ x, germEq x (sectionCoboundaryAt a x) 0) →
    ∃ c : Cochain X n, coboundary c = 0 ∧
      IsSectionCoboundary univ n (fun x s => a.val x s - c s.val)) ∧
  (∀ n (c : Cochain X n), coboundary c = 0 →
    IsSectionCoboundary (univ : Set X) n (fun _ s => c s.val) →
    IsSingularCoboundary X n c)

abbrev TotalPrimitive (U : I → Set X) (n : ℕ) :=
  ∀ p q : ℕ, p + q + 1 = n → (t : Tuple I p) → SectionReps (intersection U t) q

def horizontal {U : I → Set X} {n : ℕ} (b : TotalPrimitive U n) :
    ∀ p q : ℕ, p + q = n → (t : Tuple I p) →
      intersection U t → CochainIn (intersection U t) q
  | 0, _, _, _, _, _ => 0
  | p + 1, q, h, t, x, s =>
    ∑ k : Fin (p + 2), (-1 : ℝ) ^ k.val *
      (b p q (by omega) (deleteVertex t k)).val
        ⟨x.val, intersectionSubset U t k x.property⟩
        (enlarge (intersectionSubset U t k) s)

def vertical {U : I → Set X} {n : ℕ} (b : TotalPrimitive U n) :
    ∀ p q : ℕ, p + q = n → (t : Tuple I p) →
      intersection U t → CochainIn (intersection U t) q
  | _, 0, _, _, _, _ => 0
  | p, q + 1, h, t, x, s =>
    ∑ k : Fin (q + 2), (-1 : ℝ) ^ k.val *
      (b p q (by omega) t).val x (faceIn s k)

def restrictionColumn {U : I → Set X} {n : ℕ} (a : Cochain X n) :
    ∀ p q : ℕ, p + q = n → (t : Tuple I p) → CochainIn (intersection U t) q
  | 0, q, h, _, s => a ((show q = n by omega) ▸ s.val)
  | _ + 1, _, _, _, _ => 0

def constantRow (U : I → Set X) {n : ℕ} (a : Cochain (Nerve U) n) :
    ∀ p q : ℕ, p + q = n → (t : Tuple I p) →
      intersection U t → CochainIn (intersection U t) q
  | p, 0, h, t, x, _ =>
    a ((show p = n by omega) ▸ characteristic U ⟨t, ⟨x.val, x.property⟩⟩)
  | _, _ + 1, _, _, _, _ => 0

theorem main : ∀ {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    (hX : SingularSheafComparisonIsIso X)
    (U : I → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ⋃ i, U i = univ)
    (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (n : ℕ) (a : Cochain (Nerve U) n) (ha : coboundary a = 0),
    ∃ b : TotalPrimitive U n, ∀ p q (h : p + q = n) (t : Tuple I p)
      (x : intersection U t),
      germEq x
        (fun s => restrictionColumn (fun σ => a ((nerveMap U ρ hρ).comp σ)) p q h t s -
          constantRow U a p q h t x s)
        (fun s => horizontal b p q h t x s + (-1 : ℝ) ^ p * vertical b p q h t x s) := by
  sorry

end

end OMA.S_mo_236223

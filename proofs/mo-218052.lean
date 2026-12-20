import OMAStatements.S_mo_218052
import Mathlib

-- Counterexample to MathOverflow 218052, David Richter.
-- Credit: @simondev-yt-bot

section

/-! Exact arithmetic behind the 24-vertex counterexample to MO 218052. -/

namespace SteinitzianCounterexample

abbrev Point := Fin 4 → ℤ
abbrev Signs := Fin 4 → Bool
abbrev Vertex := (Fin 4 × Bool) ⊕ Signs

def sign (b : Bool) : ℤ := if b then 1 else -1

def axisPoint (p : Fin 4 × Bool) : Point :=
  fun i => if i = p.1 then 7 * sign p.2 else 0

def cubePoint (s : Signs) : Point := fun i => 2 * sign (s i)

def point : Vertex → Point := Sum.elim axisPoint cubePoint

def signedSum (s : Signs) (v : Point) : ℤ := ∑ i, sign (s i) * v i

theorem vertexCount : Fintype.card Vertex = 24 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem axisPoint_exposed : ∀ p : Fin 4 × Bool,
    sign p.2 * point (Sum.inl p) p.1 = 7 ∧
      ∀ v : Vertex, v ≠ Sum.inl p → sign p.2 * point v p.1 < 7 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cubePoint_exposed : ∀ s : Signs,
    signedSum s (point (Sum.inr s)) = 8 ∧
      ∀ v : Vertex, v ≠ Sum.inr s → signedSum s (point v) < 8 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- The sum has ℓ¹ norm at most 12, so its half is strictly within the radius-7 cross-polytope. -/
theorem cubeMidpoint_bound : ∀ s t : Signs, s ≠ t →
    (∑ i, (cubePoint s i + cubePoint t i).natAbs) ≤ 12 := by decide

theorem bipartiteEdgeCount_obstruction : 2 * 24 - 4 < 3 * 16 := by decide


end SteinitzianCounterexample

end

section

namespace SteinitzianWitness

open Set BigOperators
open OMA.S_mo_218052
open SteinitzianCounterexample

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)

def pointR (v : Vertex) : E := WithLp.toLp 2 fun i => (point v i : ℝ)

def S : Set E := Set.range pointR

abbrev Hull := convexHull ℝ S

def coord (i : Fin 4) : E →ₗ[ℝ] ℝ :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap

@[simp] theorem coord_apply (i : Fin 4) (x : E) : coord i x = x i := rfl

@[simp] theorem pointR_apply (v : Vertex) (i : Fin 4) : pointR v i = (point v i : ℝ) := rfl

def score : Vertex → E →ₗ[ℝ] ℝ
  | .inl (i, b) => (sign b : ℝ) • coord i
  | .inr s => ∑ i, (sign (s i) : ℝ) • coord i

theorem score_strict (v w : Vertex) (hne : w ≠ v) : score v (pointR w) < score v (pointR v) := by
  cases v with
  | inl p =>
    rcases p with ⟨i, b⟩
    have h := (axisPoint_exposed (i, b)).2 w hne
    have h' := (axisPoint_exposed (i, b)).1
    rw [← h'] at h
    simpa [score] using (show ((sign b * point w i : ℤ) : ℝ) <
      ((sign b * point (Sum.inl (i, b)) i : ℤ) : ℝ) by exact_mod_cast h)
  | inr s =>
    have h := (cubePoint_exposed s).2 w hne
    rw [← (cubePoint_exposed s).1] at h
    simpa [score, signedSum, LinearMap.sum_apply] using
      (show (signedSum s (point w) : ℝ) < (signedSum s (point (Sum.inr s)) : ℝ) by exact_mod_cast h)

theorem pointR_injective : Function.Injective pointR := by
  intro v w h
  by_contra hne
  have hs := score_strict v w (Ne.symm hne)
  rw [h] at hs
  exact (lt_irrefl _ hs)

private theorem point_mem_hull (v : Vertex) : pointR v ∈ Hull :=
  subset_convexHull ℝ S ⟨v, rfl⟩

theorem isPolytope : IsPolytope S := by
  refine ⟨Set.finite_range _, ?_⟩
  let A := affineSpan ℝ S
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty (s := A)
    ⟨pointR (.inl (0, true)), subset_affineSpan ℝ S ⟨_, rfl⟩⟩).mp
  refine top_unique (show (⊤ : Submodule ℝ E) ≤ A.direction from ?_)
  rw [← (PiLp.basisFun 2 ℝ (Fin 4)).span_eq, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  have hv : pointR (.inl (i, true)) -ᵥ pointR (.inl (i, false)) ∈ A.direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S ⟨_, rfl⟩) (subset_affineSpan ℝ S ⟨_, rfl⟩)
  have hv' := A.direction.smul_mem (1 / 14 : ℝ) hv
  have heq : PiLp.basisFun 2 ℝ (Fin 4) i =
      (1 / 14 : ℝ) • (pointR (.inl (i, true)) -ᵥ pointR (.inl (i, false))) := by
    ext j
    by_cases h : j = i
    · subst j
      norm_num [PiLp.basisFun_apply, PiLp.single_apply, vsub_eq_sub, point, axisPoint, sign]
    · have h' : i ≠ j := Ne.symm h
      norm_num [PiLp.basisFun_apply, PiLp.single_apply, vsub_eq_sub, point, axisPoint, sign, h, h']
  rwa [heq]

private theorem point_extreme (v : Vertex) : pointR v ∈ Hull.extremePoints ℝ := by
  let f := score v
  let p := pointR v
  have hmax : ∀ x ∈ Hull, f x ≤ f p := by
    change Hull ⊆ {x | f x ≤ f p}
    refine convexHull_min ?_ (convex_halfSpace_le f.isLinear (f p))
    rintro x ⟨w, rfl⟩
    change f (pointR w) ≤ f p
    by_cases hw : w = v
    · rw [hw]
    · exact (score_strict v w hw).le
  have huniq : ∀ x ∈ Hull, f p ≤ f x → x = p := by
    intro x hx hpx
    obtain ⟨ι, hi, w, z, hw, hsum, hz, hmean⟩ := mem_convexHull_iff_exists_fintype.mp hx
    let _ := hi
    have hzle (i : ι) : f (z i) ≤ f p := hmax _ (subset_convexHull ℝ S (hz i))
    have hmap : ∑ i, w i * f (z i) = f x := by
      simpa [map_sum] using congrArg f hmean
    have hsel (i : ι) (hwi : 0 < w i) : z i = p := by
      by_contra hne
      obtain ⟨u, hu⟩ := hz i
      have huv : u ≠ v := by rintro rfl; exact hne hu.symm
      have hstrict : f (z i) < f p := hu ▸ score_strict v u huv
      have hall : ∑ j, w j * f (z j) < ∑ j, w j * f p :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hzle j) (hw j))
          ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hstrict hwi⟩
      rw [hmap, ← Finset.sum_mul, hsum, one_mul] at hall
      exact (not_lt_of_ge hpx) hall
    calc
      x = ∑ i, w i • z i := hmean.symm
      _ = ∑ i, w i • p := by
        apply Finset.sum_congr rfl
        intro i _
        rcases eq_or_lt_of_le (hw i) with hz | hp
        · simp [← hz]
        · rw [hsel i hp]
      _ = p := by rw [← Finset.sum_smul, hsum, one_smul]
  apply exposedPoints_subset_extremePoints
  refine ⟨point_mem_hull v, f.toContinuousLinearMap, ?_⟩
  intro x hx
  exact ⟨hmax x hx, huniq x hx⟩

def vertexEquiv : Vertex ≃ ↥(Hull.extremePoints ℝ) :=
  Equiv.ofBijective (fun v => ⟨pointR v, point_extreme v⟩) ⟨
    fun _ _ h => pointR_injective (congrArg Subtype.val h), by
      intro v
      obtain ⟨w, hw⟩ := extremePoints_convexHull_subset v.property
      exact ⟨w, Subtype.ext hw⟩⟩

theorem vertexCount : Nat.card ↥(Hull.extremePoints ℝ) = 24 := by
  rw [← Nat.card_congr vertexEquiv, Nat.card_eq_fintype_card]
  exact SteinitzianCounterexample.vertexCount

private abbrev weightNumerator (s t : Signs) (a : Fin 4 × Bool) : ℤ :=
  let midNumerator (i : Fin 4) := cubePoint s i + cubePoint t i
  8 * max (sign a.2 * midNumerator a.1) 0 + 14 - ∑ i, ((midNumerator i).natAbs : ℤ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem weight_spec : ∀ s t : Signs, s ≠ t →
    (∀ a, 0 < weightNumerator s t a) ∧ (∑ a, weightNumerator s t a) = 112 ∧
    ∀ j : Fin 4, (∑ a, weightNumerator s t a * axisPoint a j) =
      56 * (cubePoint s j + cubePoint t j) := by decide

theorem cubeIndependent (s t : Signs) :
    ¬ (edgeGraph S).Adj (vertexEquiv (.inr s)) (vertexEquiv (.inr t)) := by
  intro hadj
  have hne : s ≠ t := by intro h; subst t; exact hadj.1 rfl
  have hface : IsExposed ℝ Hull (segment ℝ (pointR (.inr s)) (pointR (.inr t))) := hadj.2
  let m := (1 / 2 : ℝ) • pointR (.inr s) + (1 / 2 : ℝ) • pointR (.inr t)
  have hm : m ∈ segment ℝ (pointR (.inr s)) (pointR (.inr t)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  let w (a : Fin 4 × Bool) : ℝ := (weightNumerator s t a : ℝ) / 112
  obtain ⟨hw0, hw1, hwcoord⟩ := weight_spec s t hne
  have hpos (a : Fin 4 × Bool) : 0 < w a := div_pos (by exact_mod_cast hw0 a) (by norm_num)
  have htotal : ∑ a, w a = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    have hw1' : ∑ a, (weightNumerator s t a : ℝ) = 112 := by exact_mod_cast hw1
    rw [hw1']; norm_num
  have hmean : ∑ a, w a • pointR (.inl a) = m := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
    funext j
    change coord j (∑ a, w a • pointR (.inl a)) = coord j m
    simp only [m, map_sum, map_add, map_smul, smul_eq_mul, coord_apply, pointR_apply, point,
      Sum.elim_inl, Sum.elim_inr]
    have hwcoord' : (∑ a, (weightNumerator s t a : ℝ) * (axisPoint a j : ℝ)) =
      56 * ((cubePoint s j : ℝ) + (cubePoint t j : ℝ)) := by exact_mod_cast hwcoord j
    have hk : (∑ a, w a * (axisPoint a j : ℝ)) =
        ((cubePoint s j : ℝ) + (cubePoint t j : ℝ)) / 2 := by
      simp_rw [w, div_mul_eq_mul_div, ← Finset.sum_div, hwcoord']
      ring
    rw [hk]
    ring
  obtain ⟨l, heq⟩ := hface ⟨m, hm⟩
  rw [heq] at hm
  have hmax (a : Fin 4 × Bool) : l (pointR (.inl a)) ≤ l m := hm.2 _ (point_mem_hull _)
  let a₀ : Fin 4 × Bool := (0, true)
  have haxisMax : l m ≤ l (pointR (.inl a₀)) := by
    by_contra! hlt
    have hs : (∑ a, w a * l (pointR (.inl a))) < ∑ a, w a * l m :=
      Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hmax a) (hpos a).le)
        ⟨a₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hpos a₀)⟩
    have hmap : ∑ a, w a * l (pointR (.inl a)) = l m := by
      simpa [map_sum] using congrArg l hmean
    rw [hmap, ← Finset.sum_mul, htotal, one_mul] at hs
    exact (lt_irrefl _ hs)
  have haxisMem : pointR (.inl a₀) ∈ segment ℝ (pointR (.inr s)) (pointR (.inr t)) := by
    rw [heq]
    exact ⟨point_mem_hull _, fun x hx => (hm.2 x hx).trans haxisMax⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := haxisMem
  have hcoord (u : Signs) : coord 0 (pointR (.inr u)) ≤ 2 := by
    cases hu : u 0 <;> norm_num [point, cubePoint, sign, hu]
  have haxis : coord 0 (pointR (.inl a₀)) = 7 := by norm_num [a₀, point, axisPoint, sign]
  have he' : a * coord 0 (pointR (.inr s)) + b * coord 0 (pointR (.inr t)) = 7 := by
    simpa only [map_add, map_smul, smul_eq_mul, haxis] using congrArg (coord 0) he
  linarith [mul_le_mul_of_nonneg_left (hcoord s) ha, mul_le_mul_of_nonneg_left (hcoord t) hb]

def cubeVertices : Set ↥(Hull.extremePoints ℝ) := Set.range (fun s : Signs => vertexEquiv (.inr s))

def axisVertices : Set ↥(Hull.extremePoints ℝ) :=
  Set.range (fun a : Fin 4 × Bool => vertexEquiv (.inl a))

theorem cubeVertexCount : Nat.card ↥cubeVertices = 16 := by
  let f (s : Signs) := vertexEquiv (.inr s)
  have hf : Function.Injective f := fun _ _ h => Sum.inr.inj (vertexEquiv.injective h)
  change Nat.card ↥(Set.range f) = 16
  rw [← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_eq_fintype_card]
  decide

theorem cubeVertices_independent : cubeVertices.Pairwise fun u v => ¬ (edgeGraph S).Adj u v := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact cubeIndependent s t

theorem axisVertexCount : Nat.card ↥axisVertices = 8 := by
  let f (a : Fin 4 × Bool) := vertexEquiv (.inl a)
  have hf : Function.Injective f := fun _ _ h => Sum.inl.inj (vertexEquiv.injective h)
  change Nat.card ↥(Set.range f) = 8
  rw [← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_eq_fintype_card]
  decide

theorem axis_eq_cube_compl : axisVertices = cubeVerticesᶜ := by
  ext v
  obtain ⟨a | s, rfl⟩ := vertexEquiv.surjective v
  · constructor
    · rintro _ ⟨s, he⟩
      cases vertexEquiv.injective he
    · intro _
      exact ⟨a, rfl⟩
  · constructor
    · rintro ⟨a, he⟩
      cases vertexEquiv.injective he
    · intro hn
      exact (hn ⟨s, rfl⟩).elim


end
end SteinitzianWitness

end

section

open Set

namespace SteinitzianEdges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexHull_extremePoints (S : Set E) (hS : S.Finite) :
    convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S := by
  have hV := hS.subset (extremePoints_convexHull_subset (𝕜 := ℝ) (A := S))
  rw [← (hV.isClosed_convexHull (𝕜 := ℝ)).closure_eq]
  exact closure_convexHull_extremePoints (hS.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ S)

theorem strictly_exposed_vertex {V : Set E} (hV : V.Finite)
    {x : E} (hx : x ∈ (convexHull ℝ V).extremePoints ℝ) :
    ∃ f : StrongDual ℝ E, ∀ y ∈ V, y ≠ x → f y < f x := by
  have hnot : x ∉ convexHull ℝ (V \ {x}) := by
    apply fun h => ((convex_convexHull ℝ V).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2 ?_
    exact convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ V)) h
  obtain ⟨f, r, hfr, hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (V \ {x}))
    ((hV.subset (sdiff_subset : V \ ({x} : Set E) ⊆ V)).isClosed_convexHull (𝕜 := ℝ)) hnot
  refine ⟨f, ?_⟩
  intro y hy hne
  exact (hfr _ (subset_convexHull ℝ _ ⟨hy, hne⟩)).trans hr

theorem exposed_segment_of_strict_max {V : Set E} (hV : V.Finite)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) (f : StrongDual ℝ E)
    (heq : f x = f y) (hlt : ∀ z ∈ V, z ≠ x → z ≠ y → f z < f x) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ x y) := by
  let P := convexHull ℝ V
  let F := f.toExposed P
  have hface : IsExposed ℝ P F := fun _ => ⟨f, rfl⟩
  have hle : ∀ z ∈ P, f z ≤ f x := by
    apply convexHull_min _ ((convex_Iic _).linear_preimage f.toLinearMap)
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    by_cases hzy : z = y
    · simp [hzy, heq]
    exact (hlt z hz hzx hzy).le
  have hxF : x ∈ F := ⟨subset_convexHull ℝ V hx, hle⟩
  have hyF : y ∈ F := ⟨subset_convexHull ℝ V hy, by simpa only [heq] using hle⟩
  have hfs : F.extremePoints ℝ ⊆ ({x, y} : Set E) := by
    intro z hz
    have hzV : z ∈ V := extremePoints_convexHull_subset (hface.isExtreme.extremePoints_subset_extremePoints hz)
    have hzF : z ∈ F := extremePoints_subset hz
    by_contra h
    have hne : z ≠ x ∧ z ≠ y := by simpa using h
    exact (hlt z hzV hne.1 hne.2).not_ge (hzF.2 x hxF.1)
  have hextfinite : (F.extremePoints ℝ).Finite := ((finite_singleton y).insert x).subset hfs
  have hF : convexHull ℝ (F.extremePoints ℝ) = F := by
    rw [← (hextfinite.isClosed_convexHull (𝕜 := ℝ)).closure_eq]
    exact closure_convexHull_extremePoints (hface.isCompact (hV.isCompact_convexHull (𝕜 := ℝ)))
      (hface.convex (convex_convexHull ℝ V))
  have hseg : F = segment ℝ x y := by
    rw [← convexHull_pair]
    apply Subset.antisymm
    · rw [← hF]
      exact convexHull_mono hfs
    · exact convexHull_min (pair_subset hxF hyF) (hface.convex (convex_convexHull ℝ V))
  rwa [← hseg]

theorem exposed_segment_of_runner_up {V : Set E} (hV : V.Finite)
    {x y : E} (hx : x ∈ V) (hy : y ∈ (convexHull ℝ V).extremePoints ℝ)
    (f : StrongDual ℝ E) (hxy : f y < f x)
    (hrunner : ∀ z ∈ V, z ≠ x → f z ≤ f y) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ x y) := by
  have hyV : y ∈ V := extremePoints_convexHull_subset hy
  have hne : x ≠ y := fun h => hxy.ne' (congrArg f h)
  obtain ⟨g, hg⟩ := strictly_exposed_vertex hV hy
  let a := g y - g x
  let b := f x - f y
  have ha : 0 < a := sub_pos.mpr (hg _ hx hne)
  have hb : 0 < b := sub_pos.mpr hxy
  let l : StrongDual ℝ E := a • f + b • g
  have hl (z : E) : l z = a * f z + b * g z := rfl
  have htie : l x = l y := by simp only [hl, a, b]; ring
  refine exposed_segment_of_strict_max hV hx hyV l htie ?_
  intro z hz hzx hzy
  rw [htie, hl, hl]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hrunner z hz hzx) ha.le)
    (mul_lt_mul_of_pos_left (hg z hz hzy) hb)

/-! A strict linear superlevel set containing two vertices contains an exposed edge. -/
theorem exists_edge_above {V : Set E} (hV : V.Finite)
    (hext : V ⊆ (convexHull ℝ V).extremePoints ℝ)
    (f : StrongDual ℝ E) (r : ℝ) {u v : E} (hu : u ∈ V) (hv : v ∈ V)
    (hne : u ≠ v) (hfu : r < f u) (hfv : r < f v) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ r < f x ∧ r < f y ∧
      IsExposed ℝ (convexHull ℝ V) (segment ℝ x y) := by
  classical
  obtain ⟨x, hx, hmax⟩ := hV.toFinset.exists_max_image f ⟨u, by simpa⟩
  have hxV : x ∈ V := hV.mem_toFinset.mp hx
  have hmax' (z : E) (hz : z ∈ V) : f z ≤ f x := hmax z (hV.mem_toFinset.mpr hz)
  have hxAbove : r < f x := hfu.trans_le (hmax' u hu)
  obtain ⟨w, hwV, hwx, hwAbove⟩ : ∃ w ∈ V, w ≠ x ∧ r < f w := by
    by_cases h : u = x
    · exact ⟨v, hv, fun hvx => hne (h.trans hvx.symm), hfv⟩
    · exact ⟨u, hu, h, hfu⟩
  obtain ⟨g, hg⟩ := strictly_exposed_vertex hV (hext hxV)
  let d := g x - g w
  have hd : 0 ≤ d := (sub_pos.mpr (hg w hwV hwx)).le
  let ε := (f w - r) / (d + 1)
  have hd1 : 0 < d + 1 := by linarith
  have heps : 0 < ε := div_pos (sub_pos.mpr hwAbove) hd1
  have hepsd : ε * d < f w - r := by
    have hmul : ε * (d + 1) = f w - r := div_mul_cancel₀ _ hd1.ne'
    linarith
  let F : StrongDual ℝ E := f + ε • g
  have hF (z : E) : F z = f z + ε * g z := rfl
  have hxStrict (z : E) (hz : z ∈ V) (hzx : z ≠ x) : F z < F x := by
    simp only [hF]
    exact add_lt_add_of_le_of_lt (hmax' z hz) (mul_lt_mul_of_pos_left (hg z hz hzx) heps)
  have hwBeats (z : E) (hz : z ∈ V) (hzr : f z ≤ r) : F z < F w := by
    have hzx : z ≠ x := fun h => hxAbove.not_ge (h ▸ hzr)
    have hgzx := mul_le_mul_of_nonneg_left (hg z hz hzx).le heps.le
    rw [show ε * d = ε * g x - ε * g w by simp [d, mul_sub]] at hepsd
    simp only [hF]
    linarith
  obtain ⟨y, hy, hymax⟩ := (hV.toFinset.erase x).exists_max_image F
    ⟨w, Finset.mem_erase.mpr ⟨hwx, hV.mem_toFinset.mpr hwV⟩⟩
  have hyV := hV.mem_toFinset.mp (Finset.mem_erase.mp hy).2
  have hyx := (Finset.mem_erase.mp hy).1
  have hrank (z : E) (hz : z ∈ V) (hzx : z ≠ x) : F z ≤ F y :=
    hymax z (Finset.mem_erase.mpr ⟨hzx, hV.mem_toFinset.mpr hz⟩)
  have hyAbove : r < f y := lt_of_not_ge fun h => (hwBeats y hyV h).not_ge (hrank w hwV hwx)
  exact ⟨x, hxV, y, hyV, hyx.symm, hxAbove, hyAbove,
    exposed_segment_of_runner_up hV hxV (hext hyV) F (hxStrict y hyV hyx) hrank⟩

theorem no_two_white_above {R W : Set E} (hV : (R ∪ W).Finite)
    (hext : R ∪ W ⊆ (convexHull ℝ (R ∪ W)).extremePoints ℝ)
    (hind : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ¬ IsExposed ℝ (convexHull ℝ (R ∪ W)) (segment ℝ x y))
    (f : StrongDual ℝ E) (r : ℝ) (hR : ∀ x ∈ R, f x ≤ r)
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v)
    (hfu : r < f u) (hfv : r < f v) : False := by
  obtain ⟨x, hx, y, hy, hxy, hfx, hfy, he⟩ := exists_edge_above hV hext f r
    (Or.inr hu) (Or.inr hv) hne hfu hfv
  have hxW := hx.resolve_left fun h => hfx.not_ge (hR x h)
  have hyW := hy.resolve_left fun h => hfy.not_ge (hR y h)
  exact hind x hxW y hyW hxy he

theorem white_segment_hits {R W : Set E} (hV : (R ∪ W).Finite)
    (hext : R ∪ W ⊆ (convexHull ℝ (R ∪ W)).extremePoints ℝ)
    (hind : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ¬ IsExposed ℝ (convexHull ℝ (R ∪ W)) (segment ℝ x y))
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
    (convexHull ℝ R ∩ segment ℝ u v).Nonempty := by
  by_contra h
  have hR : R.Finite := hV.subset subset_union_left
  have hdis : Disjoint (convexHull ℝ R) (segment ℝ u v) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hclosed : IsClosed (segment ℝ u v) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hconvex : Convex ℝ (segment ℝ u v) := by
    rw [← convexHull_pair]
    exact convex_convexHull ℝ _
  obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ R) (hR.isCompact_convexHull (𝕜 := ℝ)) hconvex hclosed hdis
  apply no_two_white_above hV hext hind f a (fun x hx => (hfa x (subset_convexHull ℝ R hx)).le)
    hu hv hne
  · exact hab.trans (hfb u (left_mem_segment ℝ u v))
  · exact hab.trans (hfb v (right_mem_segment ℝ u v))


end SteinitzianEdges

end

section

open Set Submodule

namespace SteinitzianFacets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A feasible linear functional with spanning active constraints. Tightening one
more constraint would contradict the maximal number of tight constraints. -/
theorem exists_spanning_tight (A : Finset E) (hspan : span ℝ (↑A : Set E) = ⊤)
    (f₀ : E →ₗ[ℝ] ℝ) (hf₀ : ∀ a ∈ A, f₀ a ≤ -1) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ a ∈ A, f a ≤ -1) ∧
      span ℝ {a | a ∈ A ∧ f a = -1} = ⊤ := by
  classical
  let active (f : E →ₗ[ℝ] ℝ) := A.filter (fun a => f a = -1)
  let counts : Set ℕ := {n | ∃ f : E →ₗ[ℝ] ℝ, (∀ a ∈ A, f a ≤ -1) ∧ (active f).card = n}
  have hfinite : counts.Finite := (finite_Iic A.card).subset (by
    rintro n ⟨f, _, rfl⟩
    exact Finset.card_filter_le _ _)
  obtain ⟨_, ⟨f, hf, rfl⟩, hmax⟩ := counts.exists_max_image id hfinite
    ⟨(active f₀).card, f₀, hf₀, rfl⟩
  refine ⟨f, hf, ?_⟩
  let P := span ℝ {a | a ∈ A ∧ f a = -1}
  by_contra hP
  obtain ⟨g, hg, hker⟩ := P.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hP)
  have hnonzero : ∃ a ∈ A, g a ≠ 0 := by
    by_contra! hn
    have hle : span ℝ (↑A : Set E) ≤ LinearMap.ker g := span_le.mpr (by
      intro a ha
      exact LinearMap.mem_ker.mpr (hn a ha))
    exact hg (LinearMap.ker_eq_top.mp (top_le_iff.mp (hspan ▸ hle)))
  obtain ⟨a₀, ha₀, hga₀⟩ := hnonzero
  let q := if 0 < g a₀ then g else -g
  have hqpos : 0 < q a₀ := by
    by_cases h : 0 < g a₀
    · simp [q, h]
    · simp only [q, h, if_false, LinearMap.neg_apply]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hga₀)
  have hqzero (a : E) (ha : a ∈ A) (hfₐ : f a = -1) : q a = 0 := by
    have hga : g a = 0 := LinearMap.mem_ker.mp (hker (subset_span ⟨ha, hfₐ⟩))
    by_cases h : 0 < g a₀ <;> simp [q, h, hga]
  let candidates := A.filter (fun a => 0 < q a)
  obtain ⟨b, hb, hmin⟩ := candidates.exists_min_image (fun a => (-1 - f a) / q a)
    ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hqpos⟩⟩
  obtain ⟨hbA, hbP⟩ := Finset.mem_filter.mp hb
  let t := (-1 - f b) / q b
  have htn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hf _ hbA)) hbP.le
  let f' : E →ₗ[ℝ] ℝ := f + t • q
  have happly (a : E) : f' a = f a + t * q a := rfl
  have hfb : f' b = -1 := by
    rw [happly, div_mul_cancel₀ _ hbP.ne']
    ring
  have hfeasible (a : E) (ha : a ∈ A) : f' a ≤ -1 := by
    rw [happly]
    by_cases hap : 0 < q a
    · have hh := hmin a (Finset.mem_filter.mpr ⟨ha, hap⟩)
      have htq := (le_div_iff₀ hap).mp hh
      linarith
    · have htq := mul_nonpos_of_nonneg_of_nonpos htn (le_of_not_gt hap)
      linarith [hf a ha]
  have hsub : active f ⊆ active f' := by
    intro a ha
    obtain ⟨haA, hfa⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haA, by simp [happly, hfa, hqzero a haA hfa]⟩
  have hbIn : b ∈ active f' := Finset.mem_filter.mpr ⟨hbA, hfb⟩
  have hbOut : b ∉ active f := fun hb' => hbP.ne'
    (hqzero b hbA (Finset.mem_filter.mp hb').2)
  exact (Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨b, hbIn, hbOut⟩)).not_ge
    (hmax _ ⟨f', hfeasible, rfl⟩)

/-! A point outside the hull of a finite full-dimensional set in dimension three
lies strictly beyond a supporting plane containing three affinely independent points. -/
theorem exists_visible_triple (A : Finset E) (hdim : Module.finrank ℝ E = 3)
    (hspan : affineSpan ℝ (↑A : Set E) = ⊤) {w : E} (hw : w ∉ convexHull ℝ (↑A : Set E)) :
    ∃ f : StrongDual ℝ E, ∃ r : ℝ, (∀ a ∈ A, f a ≤ r) ∧ r < f w ∧
      ∃ p : Fin 3 → E, (∀ i, p i ∈ A ∧ f (p i) = r) ∧ AffineIndependent ℝ p := by
  classical
  let B := A.image (fun a => a - w)
  have hB : span ℝ (↑B : Set E) = ⊤ := by
    have hi : affineSpan ℝ (insert w (↑A : Set E)) = ⊤ := top_unique (by
      rw [← hspan]
      exact affineSpan_mono ℝ (subset_insert w _))
    have ht := vectorSpan_eq_span_vsub_set_right ℝ (mem_insert w (↑A : Set E))
    rw [← direction_affineSpan, hi, AffineSubspace.direction_top] at ht
    simpa only [Finset.coe_image, B, Set.image_insert_eq, vsub_eq_sub, sub_self, span_insert_zero] using ht.symm
  obtain ⟨g, r, hgr, hrw⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (↑A : Set E)) (A.finite_toSet.isClosed_convexHull (𝕜 := ℝ)) hw
  let g₀ : E →ₗ[ℝ] ℝ := (g w - r)⁻¹ • g.toLinearMap
  have hgap : 0 < g w - r := sub_pos.mpr hrw
  have hg₀ (b : E) (hb : b ∈ B) : g₀ b ≤ -1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have hga := hgr a (subset_convexHull ℝ _ ha)
    change (g w - r)⁻¹ * g (a - w) ≤ -1
    rw [← div_eq_inv_mul, div_le_iff₀ hgap, map_sub]
    linarith
  obtain ⟨f, hf, htight⟩ := exists_spanning_tight B hB g₀ hg₀
  let F : StrongDual ℝ E := f.toContinuousLinearMap
  have hF (x : E) : F x = f x := rfl
  refine ⟨F, F w - 1, ?_, by linarith, ?_⟩
  · intro a ha
    have hh := hf (a - w) (Finset.mem_image_of_mem _ ha)
    rw [map_sub] at hh
    simpa only [hF, le_sub_iff_add_le] using (show f a + 1 ≤ f w by linarith)
  obtain ⟨C, hC, hcard, _, hind⟩ := exists_finset_span_eq_linearIndepOn ℝ {b | b ∈ B ∧ f b = -1}
  rw [htight, finrank_top, hdim] at hcard
  let e : Fin 3 ≃ C := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin 3 → E := fun i => (e i : E) + w
  refine ⟨p, ?_, ?_⟩
  · intro i
    have hi := hC (e i).2
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hi.1
    have hpa : p i = a := by simp [p, ← he]
    refine ⟨hpa ▸ ha, ?_⟩
    simp [p, hF, hi.2]
    ring
  · have hl : LinearIndependent ℝ (fun i : Fin 3 => (e i : E)) := hind.comp e e.injective
    have ha := hl.affineIndependent.vadd (v := w)
    change AffineIndependent ℝ (fun i : Fin 3 => w + (e i : E)) at ha
    simpa only [p, add_comm w] using ha


end SteinitzianFacets

end

section

namespace RedHullEnlarge

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If every segment between two white points meets the red convex hull, and
all the points together affinely span the space, then the red points already
span it or adjoining one white point makes them span it. -/
theorem enlarge_red [DecidableEq E] {R W : Finset E}
    (hspan : affineSpan ℝ ((↑R : Set E) ∪ ↑W) = ⊤)
    (hmeet : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (segment ℝ x y ∩ convexHull ℝ (↑R : Set E)).Nonempty) :
    affineSpan ℝ (↑R : Set E) = ⊤ ∨
      ∃ x ∈ W, x ∉ R ∧ affineSpan ℝ (↑(insert x R) : Set E) = ⊤ := by
  classical
  let A := affineSpan ℝ (↑R : Set E)
  by_cases hA : A = ⊤
  · exact Or.inl hA
  have houtside : ∃ x ∈ W, x ∉ A := by
    by_contra! h
    apply hA
    apply top_unique
    rw [← hspan]
    exact affineSpan_le.mpr (Set.union_subset (subset_affineSpan ℝ _) h)
  obtain ⟨x, hxW, hxA⟩ := houtside
  have hxR : x ∉ R := fun hx => hxA (subset_affineSpan ℝ _ hx)
  refine Or.inr ⟨x, hxW, hxR, ?_⟩
  let B := affineSpan ℝ (↑(insert x R) : Set E)
  have hAB : A ≤ B := affineSpan_mono ℝ (by simp [Finset.coe_insert])
  have hxB : x ∈ B := subset_affineSpan ℝ _ (by simp)
  change B = ⊤
  apply top_unique
  rw [← hspan]
  apply affineSpan_le.mpr
  rintro y (hy | hy)
  · exact hAB (subset_affineSpan ℝ _ hy)
  · by_cases hyx : y = x
    · simpa [hyx] using hxB
    obtain ⟨z, hzseg, hzred⟩ := hmeet x hxW y hy (Ne.symm hyx)
    have hzA : z ∈ A := convexHull_subset_affineSpan _ hzred
    rw [segment_eq_image_lineMap] at hzseg
    obtain ⟨t, _, rfl⟩ := hzseg
    have ht : t ≠ 0 := by
      intro he
      apply hxA
      simpa [he] using hzA
    have hrecover := B.smul_vsub_vadd_mem t⁻¹ (hAB hzA) hxB hxB
    change t⁻¹ • (AffineMap.lineMap x y t - x) + x ∈ B at hrecover
    rwa [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht,
      one_smul, sub_add_cancel] at hrecover

/-- Recoloring preserves the segment intersection property for the remaining
white points. -/
theorem recolor_preserves_meeting [DecidableEq E] {R W : Finset E} (x : E)
    (hmeet : ∀ y ∈ W, ∀ z ∈ W, y ≠ z →
      (segment ℝ y z ∩ convexHull ℝ (↑R : Set E)).Nonempty) :
    ∀ y ∈ W.erase x, ∀ z ∈ W.erase x, y ≠ z →
      (segment ℝ y z ∩ convexHull ℝ (↑(insert x R) : Set E)).Nonempty := by
  intro y hy z hz hyz
  obtain ⟨p, hpseg, hpred⟩ := hmeet y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
  exact ⟨p, hpseg, convexHull_mono (by simp [Finset.coe_insert]) hpred⟩

theorem exists_injective_height (R : Finset E) :
    ∃ height : E →ₗ[ℝ] ℝ, InjOn height (↑R : Set E) := by
  classical
  let D := {ab : (↑R : Set E) × (↑R : Set E) // ab.1 ≠ ab.2}
  let diff (ab : D) : E := (ab.val.1 : E) - (ab.val.2 : E)
  have hdiff (ab : D) : diff ab ≠ 0 := fun h => ab.property (Subtype.ext (sub_eq_zero.mp h))
  obtain ⟨height, hheight⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) diff hdiff
  refine ⟨height, fun a ha b hb heq => ?_⟩
  by_contra hne
  have hpair : (⟨a, ha⟩ : (↑R : Set E)) ≠ ⟨b, hb⟩ := fun h =>
    hne (congrArg Subtype.val h)
  exact hheight ⟨(⟨a, ha⟩, ⟨b, hb⟩), hpair⟩ (by simp [diff, heq])

/-- Taking the extreme vertices does not change the affine span when those vertices
generate the original hull. -/
theorem vertices_affineSpan {S : Set E}
    (hHull : convexHull ℝ (extremePoints ℝ (convexHull ℝ S)) = convexHull ℝ S) :
    affineSpan ℝ (extremePoints ℝ (convexHull ℝ S)) = affineSpan ℝ S := by
  calc
    affineSpan ℝ (extremePoints ℝ (convexHull ℝ S)) =
        affineSpan ℝ (convexHull ℝ (extremePoints ℝ (convexHull ℝ S))) :=
      (affineSpan_convexHull _).symm
    _ = affineSpan ℝ (convexHull ℝ S) := congrArg (affineSpan ℝ) hHull
    _ = affineSpan ℝ S := affineSpan_convexHull _


end RedHullEnlarge

end

section

namespace RedHullFacets

open Set Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Three supporting rays with pairwise strict supporting functionals cannot occur
in a two-dimensional section. The evaluation matrix has nonzero determinant. -/
theorem no_three_slice_rays (height : E →ₗ[ℝ] ℝ) (height_ne : height ≠ 0)
    (dim : finrank ℝ E ≤ 3) (ray : Fin 3 → E) (normal : Fin 3 → E →ₗ[ℝ] ℝ)
    (level : ∀ i, height (ray i) = 0) (diag : ∀ i, normal i (ray i) = 0)
    (cross : ∀ i j, i ≠ j → normal i (ray j) < 0) : False := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => normal i (ray j)
  have det : M.det < 0 := by
    rw [Matrix.det_fin_three]
    simp only [M, diag, zero_mul, mul_zero, zero_add, sub_zero]
    have n01 := cross 0 1 (by decide)
    have n12 := cross 1 2 (by decide)
    have n20 := cross 2 0 (by decide)
    have n02 := cross 0 2 (by decide)
    have n21 := cross 2 1 (by decide)
    have n10 := cross 1 0 (by decide)
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n01 n12) n20)
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n02 n10) n21)
  let r : Fin 3 → LinearMap.ker height := fun i => ⟨ray i, level i⟩
  let f : LinearMap.ker height →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun i => (normal i).comp (LinearMap.ker height).subtype
  have indep : LinearIndependent ℝ r :=
    LinearIndependent.of_comp f (show LinearIndependent ℝ M.col from
      Matrix.linearIndependent_cols_of_det_ne_zero det.ne)
  have cr := indep.fintype_card_le_finrank
  simp only [Fintype.card_fin] at cr
  have ck := Submodule.finrank_lt (show LinearMap.ker height ≠ ⊤ from
    fun h => height_ne (LinearMap.ker_eq_top.mp h))
  omega

/-- Normal and height inequalities for a section ray at its middle vertex. -/
def sliceRay (h : E →ₗ[ℝ] ℝ) (l m u : E) : E :=
  (h u - h m) • (l - m) + (h m - h l) • (u - m)

omit [FiniteDimensional ℝ E] in
theorem sliceRay_height (h : E →ₗ[ℝ] ℝ) (l m u : E) : h (sliceRay h l m u) = 0 := by
  simp [sliceRay]
  ring

omit [FiniteDimensional ℝ E] in
theorem sliceRay_eq_zero (h f : E →ₗ[ℝ] ℝ) {l m u : E}
    (hl : f l = f m) (hu : f u = f m) : f (sliceRay h l m u) = 0 := by
  simp [sliceRay, hl, hu]

omit [FiniteDimensional ℝ E] in
theorem sliceRay_neg (h f : E →ₗ[ℝ] ℝ) {l m u : E}
    (hl : h l < h m) (hu : h m < h u) (fl : f l ≤ f m) (fu : f u ≤ f m)
    (strict : f l < f m ∨ f u < f m) : f (sliceRay h l m u) < 0 := by
  simp only [sliceRay, map_add, map_smul, map_sub, smul_eq_mul]
  rcases strict with lt | lt
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu) (sub_neg.mpr lt))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr fu))
  · exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) (sub_nonpos.mpr fl))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr lt))

/-- Three faces cannot be charged to the same middle vertex of their support triangles. -/
theorem no_three_charges (dim : finrank ℝ E ≤ 3) (h : E →ₗ[ℝ] ℝ) (v : E)
    (l u : Fin 3 → E) (f : Fin 3 → E →ₗ[ℝ] ℝ)
    (lower : ∀ i, h (l i) < h v) (upper : ∀ i, h v < h (u i))
    (own : ∀ i, f i (l i) = f i v ∧ f i (u i) = f i v)
    (weak : ∀ i j, f i (l j) ≤ f i v ∧ f i (u j) ≤ f i v)
    (distinct : ∀ i j, i ≠ j → f i (l j) < f i v ∨ f i (u j) < f i v) : False := by
  have hn : h ≠ 0 := by
    intro hz
    simpa [hz] using lower 0
  exact no_three_slice_rays h hn dim (fun i => sliceRay h (l i) v (u i)) f
    (fun i => sliceRay_height ..) (fun i => sliceRay_eq_zero h (f i) (own i).1 (own i).2)
    (fun i j ne => sliceRay_neg h (f i) (lower j) (upper j) (weak i j).1 (weak i j).2
      (distinct i j ne))


/-- A finite family of distinct support triangles has at most two middle
vertices per level vertex, with the top and bottom points excluded. -/
theorem facet_count {I : Type*} (R : Finset E) (W : Finset I) (dim : finrank ℝ E ≤ 3)
    (h : E →ₗ[ℝ] ℝ) (lo mid hi : I → E) (f : I → E →ₗ[ℝ] ℝ)
    (mem : ∀ i ∈ W, lo i ∈ R ∧ mid i ∈ R ∧ hi i ∈ R)
    (ordered : ∀ i ∈ W, h (lo i) < h (mid i) ∧ h (mid i) < h (hi i))
    (own : ∀ i ∈ W, f i (lo i) = f i (mid i) ∧ f i (hi i) = f i (mid i))
    (support : ∀ i ∈ W, ∀ x ∈ R, f i x ≤ f i (mid i))
    (distinct : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → mid i = mid j →
      f i (lo j) < f i (mid i) ∨ f i (hi j) < f i (mid i)) :
    W.card ≤ 2 * (R.card - 2) := by
  classical
  by_cases hn : W.Nonempty
  · obtain ⟨j,hj⟩ := hn
    have rn : R.Nonempty := ⟨mid j, (mem j hj).2.1⟩
    obtain ⟨a,ha,least⟩ := R.exists_min_image h rn
    obtain ⟨b,hb,greatest⟩ := R.exists_max_image h rn
    have between (i : I) (hi' : i ∈ W) : h a < h (mid i) ∧ h (mid i) < h b :=
      ⟨(least _ (mem i hi').1).trans_lt (ordered i hi').1,
        (ordered i hi').2.trans_le (greatest _ (mem i hi').2.2)⟩
    have ba : b ≠ a := fun eq => (lt_irrefl (h a)) (eq ▸ (between j hj).1.trans (between j hj).2)
    let free := (R.erase a).erase b
    have size : free.card = R.card - 2 := by
      simp [free, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ba,hb⟩),
        Finset.card_erase_of_mem ha, Nat.sub_sub]
    have maps (i : I) (hi' : i ∈ W) : mid i ∈ free :=
      Finset.mem_erase.mpr ⟨fun eq => (between i hi').2.ne (congrArg h eq),
        Finset.mem_erase.mpr ⟨fun eq => (between i hi').1.ne (congrArg h eq.symm),
          (mem i hi').2.1⟩⟩
    rw [← size]
    apply Finset.card_le_mul_card_image_of_maps_to maps
    intro v _
    by_contra! many
    let S := W.filter fun i => mid i = v
    have big : 3 ≤ Fintype.card S := by
      rw [Fintype.card_coe]
      dsimp [S]
      omega
    obtain ⟨e⟩ : Nonempty (Fin 3 ↪ S) := Function.Embedding.nonempty_of_card_le
      (by simpa using big)
    let q (k : Fin 3) : I := (e k).1
    have qmem (k : Fin 3) : q k ∈ W := (Finset.mem_filter.mp (e k).2).1
    have qmid (k : Fin 3) : mid (q k) = v := (Finset.mem_filter.mp (e k).2).2
    have inj : Function.Injective q := fun _ _ eq => e.injective (Subtype.ext eq)
    apply no_three_charges dim h v (lo ∘ q) (hi ∘ q) (f ∘ q)
    · intro k; simpa [Function.comp_apply, ← qmid k] using (ordered _ (qmem k)).1
    · intro k; simpa [Function.comp_apply, ← qmid k] using (ordered _ (qmem k)).2
    · intro k; simpa [Function.comp_apply, ← qmid k] using own _ (qmem k)
    · intro i k
      simpa [Function.comp_apply, ← qmid i] using
        And.intro (support _ (qmem i) _ (mem _ (qmem k)).1)
          (support _ (qmem i) _ (mem _ (qmem k)).2.2)
    · intro i k ne
      simpa [Function.comp_apply, ← qmid i] using
        distinct _ (qmem i) _ (qmem k) (fun eq => ne (inj eq)) ((qmid i).trans (qmid k).symm)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


/-- If two supporting planes contain the same independent triangle, their normals
are proportional; pointing to the same side of a point off the plane fixes the sign. -/
theorem strict_across_triangle (dim : finrank ℝ E = 3)
    (f g : E →ₗ[ℝ] ℝ) {l v u r w : E}
    (indep : LinearIndependent ℝ ![l-v,u-v])
    (own : f l = f v ∧ f u = f v)
    (weak : g l ≤ g v ∧ g u ≤ g v)
    (off : f r < f v) (gr : g r ≤ g v)
    (white : f v < f w) (gw : g w ≤ g v) (gn : g ≠ 0) :
    g l < g v ∨ g u < g v := by
  by_contra! fail
  have ties : g l = g v ∧ g u = g v :=
    ⟨le_antisymm weak.1 fail.1, le_antisymm weak.2 fail.2⟩
  let pts : Fin 2 → E := ![l-v,u-v]
  let S := Submodule.span ℝ (Set.range pts)
  have fs : finrank ℝ S = 2 := by simpa [S,pts] using finrank_span_eq_card indep
  have fa : finrank ℝ S.dualAnnihilator = 1 := by
    have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    omega
  have mem (L : E →ₗ[ℝ] ℝ) (ht : L l = L v ∧ L u = L v) : L ∈ S.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator L).mpr
    have sub : S ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> simp [pts, ht.1, ht.2, LinearMap.mem_ker]
    exact fun z hz => sub hz
  let F : S.dualAnnihilator := ⟨f, mem f own⟩
  let G : S.dualAnnihilator := ⟨g, mem g ties⟩
  have fn : F ≠ 0 := by
    intro z
    have zz : f = 0 := congrArg Subtype.val z
    simp [zz] at white
  obtain ⟨c, ceq⟩ := exists_smul_eq_of_finrank_eq_one fa fn G
  have gf : c • f = g := congrArg Subtype.val ceq
  have rwg (x : E) : g x = c * f x := by rw [← gf]; rfl
  have cn : c ≠ 0 := by
    intro eq
    exact gn (by simpa [eq] using gf.symm)
  rcases lt_or_gt_of_ne cn with neg | pos
  · have bad := mul_lt_mul_of_neg_left off neg
    rw [rwg, rwg] at gr
    linarith
  · have bad := mul_lt_mul_of_pos_left white pos
    rw [rwg, rwg] at gw
    linarith

omit [FiniteDimensional ℝ E] in
/-- Order the vertices of an independent triangle by an injective height, and
take the two independent differences from the middle vertex. -/
theorem ordered_triple (p : Fin 3 → E) (indep : AffineIndependent ℝ p)
    (h : E →ₗ[ℝ] ℝ) (inj : Set.InjOn h (Set.range p)) :
    ∃ l ∈ Set.range p, ∃ v ∈ Set.range p, ∃ u ∈ Set.range p,
      h l < h v ∧ h v < h u ∧ LinearIndependent ℝ ![l-v,u-v] := by
  classical
  let t : Fin 3 → ℝ := h ∘ p
  let σ := Tuple.sort t
  let q := p ∘ σ
  have ti : Function.Injective t := fun i j eq =>
    indep.injective (inj ⟨i,rfl⟩ ⟨j,rfl⟩ eq)
  have hs : StrictMono (t ∘ σ) := (Tuple.monotone_sort t).strictMono_of_injective
    (ti.comp σ.injective)
  have qi : AffineIndependent ℝ q := indep.comp_embedding σ.toEmbedding
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ q 1).mp qi
  let pick : Fin 2 → {i : Fin 3 // i ≠ 1} := ![⟨0,by decide⟩, ⟨2,by decide⟩]
  have picki : Function.Injective pick := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [pick]
  refine ⟨q 0,⟨σ 0,rfl⟩,q 1,⟨σ 1,rfl⟩,q 2,⟨σ 2,rfl⟩,hs (by decide : (0:Fin 3) < 1),
    hs (by decide : (1:Fin 3) < 2),?_⟩
  have families : ![q 0-q 1,q 2-q 1] = (fun i : {i : Fin 3 // i ≠ 1} => q i-q 1) ∘ pick := by
    funext i
    fin_cases i <;> rfl
  rw [families]
  exact li.comp pick picki

end RedHullFacets

end

section

open Set
open OMA.S_mo_218052

namespace SteinitzianDisproof

abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem dimension : Module.finrank ℝ E = 3 := by simp [E]

private theorem off_support {R : Finset E} (hspan : affineSpan ℝ (↑R : Set E) = ⊤)
    (f : StrongDual ℝ E) {r : ℝ} {m w : E} (hm : f m = r) (hw : r < f w)
    (hle : ∀ x ∈ R, f x ≤ r) : ∃ x ∈ R, f x < r := by
  by_contra! hn
  let P := AffineSubspace.mk' m (LinearMap.ker f.toLinearMap)
  have hP : affineSpan ℝ (↑R : Set E) ≤ P := affineSpan_le.mpr (by
    intro x hx
    apply AffineSubspace.mem_mk'.mpr
    change f (x - m) = 0
    rw [map_sub, hm, le_antisymm (hle x hx) (hn x hx), sub_self])
  have hwP : w ∈ P := hP (by simp [hspan])
  have hwEq : f (w - m) = 0 := AffineSubspace.mem_mk'.mp hwP
  rw [map_sub, hm] at hwEq
  linarith

private theorem white_count (R W : Finset E) (hspan : affineSpan ℝ (↑R : Set E) = ⊤)
    (hout : ∀ w ∈ W, w ∉ convexHull ℝ (↑R : Set E))
    (hsep : ∀ (f : StrongDual ℝ E) (r : ℝ), (∀ x ∈ R, f x ≤ r) →
      ∀ w ∈ W, ∀ u ∈ W, w ≠ u → r < f w → f u ≤ r) :
    W.card ≤ 2 * (R.card - 2) := by
  classical
  obtain ⟨h, hh⟩ := RedHullEnlarge.exists_injective_height R
  have hvisible (i : ↥W) := SteinitzianFacets.exists_visible_triple R dimension hspan (hout i.1 i.2)
  choose f r hsupport habove p hpmem hpi using hvisible
  have ho (i : ↥W) : ∃ l ∈ Set.range (p i), ∃ m ∈ Set.range (p i), ∃ u ∈ Set.range (p i),
      h l < h m ∧ h m < h u ∧ LinearIndependent ℝ ![l - m, u - m] := by
    apply RedHullFacets.ordered_triple (p i) (hpi i) h
    exact hh.mono (by rintro _ ⟨j, rfl⟩; exact (hpmem i j).1)
  choose l hl m hm u hu horder₁ horder₂ hlin using ho
  have hsupports (i : ↥W) (z : E) (hz : z ∈ Set.range (p i)) : z ∈ R ∧ f i z = r i := by
    rcases hz with ⟨j, rfl⟩
    exact hpmem i j
  have hmemL (i : ↥W) := hsupports i (l i) (hl i)
  have hmemM (i : ↥W) := hsupports i (m i) (hm i)
  have hmemU (i : ↥W) := hsupports i (u i) (hu i)
  have hineq (i : ↥W) (z : E) (hz : z ∈ R) : f i z ≤ f i (m i) := by
    rw [(hmemM i).2]
    exact hsupport i z hz
  have hdistinct (i j : ↥W) (hne : i ≠ j) (heq : m i = m j) :
      f i (l j) < f i (m i) ∨ f i (u j) < f i (m i) := by
    obtain ⟨a, ha, hlt⟩ := off_support hspan (f j) (hmemM j).2 (habove j) (hsupport j)
    have hother : f i (j : E) ≤ r i := hsep (f i) (r i) (hsupport i) i.1 i.2 j.1 j.2
      (fun he => hne (Subtype.ext he)) (habove i)
    have hfn : (f i).toLinearMap ≠ 0 := by
      intro he
      have hzero (x : E) : f i x = 0 := congrArg (fun g : E →ₗ[ℝ] ℝ => g x) he
      linarith [habove i, (hmemM i).2, hzero i.1, hzero (m i)]
    have hstrict := RedHullFacets.strict_across_triangle dimension (f j).toLinearMap (f i).toLinearMap
      (l := l j) (v := m j) (u := u j) (r := a) (w := j.1)
      (hlin j) ⟨(hmemL j).2.trans (hmemM j).2.symm, (hmemU j).2.trans (hmemM j).2.symm⟩
      ⟨heq ▸ hineq i (l j) (hmemL j).1, heq ▸ hineq i (u j) (hmemU j).1⟩
      ((hmemM j).2.symm ▸ hlt) (heq ▸ hineq i a ha)
      ((hmemM j).2.symm ▸ habove j) (heq ▸ (hmemM i).2.symm ▸ hother) hfn
    exact heq.symm ▸ hstrict
  have hcount := RedHullFacets.facet_count R (Finset.univ : Finset ↥W) dimension.le h l m u
    (fun i => (f i).toLinearMap)
    (fun i _ => ⟨(hmemL i).1, (hmemM i).1, (hmemU i).1⟩)
    (fun i _ => ⟨horder₁ i, horder₂ i⟩)
    (fun i _ => ⟨(hmemL i).2.trans (hmemM i).2.symm, (hmemU i).2.trans (hmemM i).2.symm⟩)
    (fun i _ => hineq i)
    (fun i _ j _ => hdistinct i j)
  simpa using hcount

private theorem graph_not_3polytope {T : Set E} (hT : IsPolytope T)
    (R W : Finset E) (hV : (↑R : Set E) ∪ ↑W = (convexHull ℝ T).extremePoints ℝ)
    (hdis : Disjoint R W) (hRcard : R.card = 8) (hWcard : W.card = 16)
    (hind : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ IsExposed ℝ (convexHull ℝ T) (segment ℝ x y)) :
    False := by
  classical
  have hHull : convexHull ℝ ((↑R : Set E) ∪ ↑W) = convexHull ℝ T := by
    rw [hV, SteinitzianEdges.convexHull_extremePoints T hT.1]
  have hvFin : ((↑R : Set E) ∪ ↑W).Finite := R.finite_toSet.union W.finite_toSet
  have hExt : (↑R : Set E) ∪ ↑W ⊆
      (convexHull ℝ ((↑R : Set E) ∪ ↑W)).extremePoints ℝ := by rw [hHull, hV]
  have hspan : affineSpan ℝ ((↑R : Set E) ∪ ↑W) = ⊤ := by
    rw [← affineSpan_convexHull, hHull, affineSpan_convexHull, hT.2]
  have hInd : ∀ x ∈ (↑W : Set E), ∀ y ∈ (↑W : Set E), x ≠ y →
      ¬ IsExposed ℝ (convexHull ℝ ((↑R : Set E) ∪ ↑W)) (segment ℝ x y) := by
    intro x hx y hy hne
    rw [hHull]
    exact hind x hx y hy hne
  have hmeet (x : E) (hx : x ∈ W) (y : E) (hy : y ∈ W) (hne : x ≠ y) :
      (segment ℝ x y ∩ convexHull ℝ (↑R : Set E)).Nonempty := by
    rw [Set.inter_comm]
    exact SteinitzianEdges.white_segment_hits hvFin hExt hInd hx hy hne
  have hout (R' : Finset E) (W' : Finset E) (hR' : R' ⊆ R ∪ W) (hW' : W' ⊆ W)
      (hd : Disjoint R' W') (w : E) (hw : w ∈ W') : w ∉ convexHull ℝ (↑R' : Set E) := by
    have hwExt : w ∈ (convexHull ℝ T).extremePoints ℝ := by
      rw [← hV]
      exact Or.inr (hW' hw)
    apply fun he => ((convex_convexHull ℝ T).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hwExt).2 ?_
    apply convexHull_mono _ he
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [← hHull]
      apply subset_convexHull
      exact Finset.mem_union.mp (hR' hz)
    · intro hz'
      have heq : z = w := hz'
      exact Finset.disjoint_left.mp hd (heq ▸ hz) hw
  have hsep (R' W' : Finset E) (hRR' : R ⊆ R') (hWW' : W' ⊆ W)
      (f : StrongDual ℝ E) (r : ℝ) (hf : ∀ x ∈ R', f x ≤ r)
      (x : E) (hx : x ∈ W') (y : E) (hy : y ∈ W') (hne : x ≠ y)
      (hfx : r < f x) : f y ≤ r := by
    by_contra! hfy
    exact SteinitzianEdges.no_two_white_above hvFin hExt hInd f r (fun z hz => hf z (hRR' hz))
      (hWW' hx) (hWW' hy) hne hfx hfy
  rcases RedHullEnlarge.enlarge_red hspan hmeet with hRspan | ⟨x, hxW, hxR, hRspan⟩
  · have hc := white_count R W hRspan (hout R W Finset.subset_union_left le_rfl hdis)
      (hsep R W le_rfl le_rfl)
    omega
  · have hRR' : insert x R ⊆ R ∪ W := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzR
      · exact Finset.mem_union_right R hxW
      · exact Finset.mem_union_left W hzR
    have hWW' : W.erase x ⊆ W := Finset.erase_subset x W
    have hd : Disjoint (insert x R) (W.erase x) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      rcases Finset.mem_insert.mp hz with rfl | hzR
      · exact (Finset.notMem_erase _ _) hz'
      · exact Finset.disjoint_left.mp hdis hzR (hWW' hz')
    have hc := white_count (insert x R) (W.erase x) hRspan (hout _ _ hRR' hWW' hd)
      (hsep _ _ (Finset.subset_insert x R) hWW')
    rw [Finset.card_insert_of_notMem hxR, Finset.card_erase_of_mem hxW] at hc
    omega

theorem disproof : ¬ (type_of% @OMA.S_mo_218052.main) := by
  classical
  intro h
  obtain ⟨H, hH, T, hT, ⟨iso⟩⟩ := h SteinitzianWitness.S SteinitzianWitness.isPolytope
  let point (i : SteinitzianCounterexample.Vertex) : E := (iso (SteinitzianWitness.vertexEquiv i)).1
  have hinj : Function.Injective point := Subtype.val_injective.comp
    (iso.injective.comp SteinitzianWitness.vertexEquiv.injective)
  let R : Finset E := Finset.univ.image (point ∘ Sum.inl)
  let W : Finset E := Finset.univ.image (point ∘ Sum.inr)
  have hRcard : R.card = 8 := by
    rw [Finset.card_image_of_injective _ (hinj.comp Sum.inl_injective), Finset.card_univ]
    decide
  have hWcard : W.card = 16 := by
    rw [Finset.card_image_of_injective _ (hinj.comp Sum.inr_injective), Finset.card_univ]
    decide
  have hV : (↑R : Set E) ∪ ↑W = (convexHull ℝ T).extremePoints ℝ := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact (iso (SteinitzianWitness.vertexEquiv (.inl a))).2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact (iso (SteinitzianWitness.vertexEquiv (.inr a))).2
    · intro hx
      obtain ⟨v, hv⟩ := (iso.surjective.comp SteinitzianWitness.vertexEquiv.surjective) ⟨x, hx⟩
      cases v with
      | inl a => exact Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Subtype.val hv⟩)
      | inr a => exact Or.inr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Subtype.val hv⟩)
  have hdis : Disjoint R W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    exact Sum.inl_ne_inr (hinj (ha.trans hb.symm))
  apply graph_not_3polytope hT R W hV hdis hRcard hWcard
  intro x hx y hy hxy he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  have hadj : (edgeGraph T).Adj (iso (SteinitzianWitness.vertexEquiv (.inr a)))
      (iso (SteinitzianWitness.vertexEquiv (.inr b))) :=
    ⟨fun heq => hxy (congrArg Subtype.val heq), he⟩
  exact SteinitzianWitness.cubeIndependent a b (hH (iso.map_rel_iff.mp hadj))

end SteinitzianDisproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218052.main) :=
  SteinitzianDisproof.disproof

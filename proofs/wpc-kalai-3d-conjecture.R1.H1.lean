import OMAReductions.R_wpc_kalai_3d_conjecture_R1
import Mathlib

-- Step wpc-kalai-3d-conjecture.R1.H1
-- Credit: @longvvy

/-!
# Kalai's `3^d` Theorem in Dimensions `d = 2, 3, 4`

We prove `OMA.R_wpc_kalai_3d_conjecture_R1.H1`: every origin-symmetric `d`-polytope
`P = convexHull ℝ S ⊆ ℝ^d` (`2 ≤ d ≤ 4`) with nonempty interior has at least `3^d` nonempty
exposed faces.

## Elementary Self-Contained Proof Outline (Zero Rigidity, Zero Toric Cohomology)
1. **Polytope Face Lattice & Polar Duality (`P ↦ P°`)**:
   For any finite-dimensional real inner product space `E` and polytope `P = convexHull ℝ S`
   with `0 ∈ interior P`, every extreme point of `P° = {y | ∀ x ∈ P, inner ℝ (x) (y) ≤ 1}` exposes a
   full-rank subset of `verts P`, forcing `verts P°` finite, `P°` a polytope, and
   `G ↦ G* = {y ∈ P° | ∀ x ∈ G, inner ℝ (x) (y) = 1}` an order-reversing involution on proper faces
   with `dim G + dim G* = d - 1`. This yields H-representation, the diamond property
   (every ridge lies in exact 2 facets), and vertex-figure duality (`deg_P(v) = f_{d-2}({v}*)`).
2. **Euler–Poincaré Formula for All Convex Polytopes**:
   By induction on `d = finrank ℝ E`: pick a linear functional `c` injective on `verts P` and
   group faces by their `c`-maximizer `m(F)`. The global minimizer contributes `+1`; for every
   other vertex `v`, intersecting the vertex figure `P_v` with `{c ≤ c v}` yields a `(d-1)`-polytope
   whose boundary faces on `{c = c v}` pair bijectively with crossing faces of opposite sign,
   giving `∑_{F ∈ nonemptyFaces P} (-1)^(dim F) = 1`.
3. **Crosspolytope, Bipyramid, and `d = 2, 3`**:
   Central symmetry gives `0 ∈ interior P`, `Even (f_k P)`, `f_0, f_{d-1} ≥ 2d`, and
   `f_0 = 2d ⇒ s(P) ≥ 3^d, f_{d-1} = 2^d`. This immediately proves `d = 2` (`≥ 9`) and `d = 3` (`≥ 27`).
4. **Degree-4 Vertex Peeling & Twisted Prisms (`d = 4`, `s(P) ≥ 81`)**:
   WLOG `f_0 ≤ f_3` by polarity. Euler gives `s(P) = 1 + 2(f_0 + f_2) ≥ 1 + 2(f_0 + 2 f_3)`.
   All pairs `(f_0, f_3)` with `f_0 + 2 f_3 ≥ 40` finish immediately, leaving only
   `f_0 = 8` (crosspolytope), `f_0 = 10` (`f_3 ≤ 14`), and `(f_0, f_3) = (12, 12)`.
   - **Degree-4 Peeling Lemma**: If `deg_P(v) = 4`, then `P' = conv(verts P \ {v, -v})` is a
     full-dimensional cs 4-polytope with `f_0(P') = f_0(P) - 2`, and `f_3(P) + 2k = f_3(P') + 6`
     for `k ≤ 4` with at least `2k` facets of `P` having `≥ 5` vertices.
   - **Twisted Prisms (`f_0 = 10` with a 5-vertex facet `F`)**: Either `f_2(F) = 5` (square
     pyramid ⇒ `P` is a bipyramid over a cs 3-polytope, so `s(P) ≥ 3 · 27 = 81` and `f_3 ≥ 12`)
     or `f_2(F) = 6` (triangular bipyramid ⇒ `f_3 ≥ 14` and `2 f_2 ≥ 6 + 6 + 4(f_3 - 2) ≥ 60`,
     so `s(P) ≥ 81`).
   - Combining Peeling + Twisted Prisms rules out `(10, 10)`, closes `f_0 = 10`, and closes
     `(12, 12)` without invoking rigidity theory or toric `h`-vectors.
-/

namespace OMA.Kalai3d

open Set Filter
open scoped BigOperators RealInnerProductSpace

section Section1_PolytopeBasics

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonempty exposed faces of a set `P` in any finite-dimensional real inner product space. -/
def nonemptyFacesE (P : Set E) : Set (Set E) :=
  {F | F.Nonempty ∧ IsExposed ℝ P F}

/-- Affine dimension of a nonempty set `F` as the finrank of its `vectorSpan`. -/
noncomputable def faceDim (F : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

/-- Number of `k`-dimensional nonempty exposed faces of `P`. -/
noncomputable def fNum (P : Set E) (k : ℕ) : ℕ :=
  {F ∈ nonemptyFacesE P | faceDim F = k}.ncard

/-- A set `P` is a polytope if it is the convex hull of a finite set. -/
def IsPolytope (P : Set E) : Prop :=
  ∃ S : Finset E, P = convexHull ℝ (S : Set E)

/-- The vertices (extreme points) of `P`. -/
abbrev verts (P : Set E) : Set E :=
  P.extremePoints ℝ

lemma isPolytope_isCompact {P : Set E} (hP : IsPolytope P) : IsCompact P := by
  rcases hP with ⟨S, rfl⟩
  exact S.finite_toSet.isCompact_convexHull ℝ

lemma isPolytope_isClosed {P : Set E} (hP : IsPolytope P) : IsClosed P :=
  (isPolytope_isCompact hP).isClosed

lemma isPolytope_convex {P : Set E} (hP : IsPolytope P) : Convex ℝ P := by
  rcases hP with ⟨S, rfl⟩
  exact convex_convexHull ℝ _

lemma verts_finite {P : Set E} (hP : IsPolytope P) : (verts P).Finite := by
  rcases hP with ⟨S, rfl⟩
  exact S.finite_toSet.subset extremePoints_convexHull_subset

lemma convexHull_verts_eq {P : Set E} (hP : IsPolytope P) :
    convexHull ℝ (verts P) = P := by
  have hcomp := isPolytope_isCompact hP
  have hconv := isPolytope_convex hP
  have hcl := closure_convexHull_extremePoints hcomp hconv
  have hclosed : IsClosed (convexHull ℝ (verts P)) :=
    ((verts_finite hP).isCompact_convexHull ℝ).isClosed
  rwa [hclosed.closure_eq] at hcl

lemma mem_convexHull_iff_exists_finset_sum {s : Set E} (hs : s.Finite) {x : E} :
    x ∈ convexHull ℝ s ↔
      ∃ w : E → ℝ, (∀ v ∈ hs.toFinset, 0 ≤ w v) ∧
        (∑ v ∈ hs.toFinset, w v = 1) ∧ ∑ v ∈ hs.toFinset, w v • v = x := by
  conv_lhs => rw [← hs.coe_toFinset, Finset.convexHull_eq]
  simp only [Finset.centerMass, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hsum⟩
    refine ⟨w, hw0, hw1, ?_⟩
    simpa [hw1] using hsum
  · rintro ⟨w, hw0, hw1, hsum⟩
    exact ⟨w, hw0, hw1, by simpa [hw1] using hsum⟩

/-- Every linear functional attaining a bound `M` on `verts P` attains it on `P`,
and achieves equality on `x ∈ P` iff `x ∈ convexHull ℝ {v ∈ verts P | l v = M}`. -/
lemma exposed_eq_convexHull_verts {P : Set E} (hP : IsPolytope P)
    (l : StrongDual ℝ E) {M : ℝ} (hM : ∀ v ∈ verts P, l v ≤ M) :
    {x ∈ P | l x = M} = convexHull ℝ {v ∈ verts P | l v = M} := by
  have hfin := verts_finite hP
  apply Subset.antisymm
  · intro x ⟨hxP, hlx⟩
    rw [← convexHull_verts_eq hP, mem_convexHull_iff_exists_finset_sum hfin] at hxP
    obtain ⟨w, hw0, hw1, hsum⟩ := hxP
    have hzero : ∀ v ∈ hfin.toFinset, l v < M → w v = 0 := by
      intro v hv hlt
      by_contra hne
      have hpos : 0 < w v := lt_of_le_of_ne (hw0 v hv) (Ne.symm hne)
      have hstrict : ∑ u ∈ hfin.toFinset, w u * l u < ∑ u ∈ hfin.toFinset, w u * M := by
        apply Finset.sum_lt_sum
        · intro u hu
          exact mul_le_mul_of_nonneg_left (hM u (hfin.mem_toFinset.mp hu)) (hw0 u hu)
        · exact ⟨v, hv, mul_lt_mul_of_pos_left hlt hpos⟩
      have hl_sum : ∑ u ∈ hfin.toFinset, w u * l u = l x := by
        rw [← hsum, map_sum]
        simp [map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, hw1, one_mul, hl_sum, hlx] at hstrict
      exact lt_irrefl M hstrict
    have hsub : hfin.toFinset.filter (fun v => l v = M) ⊆ hfin.toFinset := Finset.filter_subset _ _
    have hsum1 : ∑ v ∈ hfin.toFinset.filter (fun v => l v = M), w v = 1 := by
      rw [← hw1]
      apply Finset.sum_subset hsub
      intro v hv hnot
      have hne : l v ≠ M := by simpa [hv] using hnot
      exact hzero v hv (lt_of_le_of_ne (hM v (hfin.mem_toFinset.mp hv)) hne)
    have hsumx : ∑ v ∈ hfin.toFinset.filter (fun v => l v = M), w v • v = x := by
      rw [← hsum]
      apply Finset.sum_subset hsub
      intro v hv hnot
      have hne : l v ≠ M := by simpa [hv] using hnot
      rw [hzero v hv (lt_of_le_of_ne (hM v (hfin.mem_toFinset.mp hv)) hne), zero_smul]
    have hfin' : ({v ∈ verts P | l v = M}).Finite := hfin.subset (fun _ h => h.1)
    rw [mem_convexHull_iff_exists_finset_sum hfin']
    have hset : hfin'.toFinset = hfin.toFinset.filter (fun v => l v = M) := by
      ext v; simp
    rw [hset]
    exact ⟨w, fun v hv => hw0 v (hsub hv), hsum1, hsumx⟩
  · have hsub : {v ∈ verts P | l v = M} ⊆ {x ∈ P | l x = M} :=
      fun v ⟨hv, hlv⟩ => ⟨extremePoints_subset hv, hlv⟩
    have hconv : Convex ℝ {x ∈ P | l x = M} := by
      refine (isPolytope_convex hP).inter ?_
      intro x hx y hy a b _ _ hab
      change l (a • x + b • y) = M
      change l x = M at hx
      change l y = M at hy
      rw [map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
    exact convexHull_min hsub hconv

lemma verts_of_face {P F : Set E} (hF : F ∈ nonemptyFacesE P) :
    verts F = verts P ∩ F := by
  rw [verts, verts, hF.2.isExtreme.extremePoints_eq, Set.inter_comm]

lemma face_isPolytope {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) :
    IsPolytope F := by
  have hfin : (verts F).Finite := (verts_finite hP).subset (by rw [verts_of_face hF]; exact inter_subset_left)
  refine ⟨hfin.toFinset, ?_⟩
  have hFcomp : IsCompact F := hF.2.isCompact (isPolytope_isCompact hP)
  have hFconv : Convex ℝ F := hF.2.convex (isPolytope_convex hP)
  have hcl := closure_convexHull_extremePoints hFcomp hFconv
  have hclosed : IsClosed (convexHull ℝ (verts F)) := (hfin.isCompact_convexHull ℝ).isClosed
  rw [hclosed.closure_eq] at hcl
  simpa using hcl.symm

lemma face_eq_convexHull_verts {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) :
    F = convexHull ℝ (verts P ∩ F) := by
  rw [← verts_of_face hF]
  exact (convexHull_verts_eq (face_isPolytope hP hF)).symm

lemma nonemptyFacesE_finite {P : Set E} (hP : IsPolytope P) : (nonemptyFacesE P).Finite := by
  have hfin := verts_finite hP
  have hinj : InjOn (fun F : Set E => verts P ∩ F) (nonemptyFacesE P) := by
    intro F₁ hF₁ F₂ hF₂ heq
    dsimp only at heq
    rw [face_eq_convexHull_verts hP hF₁, face_eq_convexHull_verts hP hF₂, heq]
  have himg : (fun F : Set E => verts P ∩ F) '' nonemptyFacesE P ⊆ (verts P).powerset := by
    rintro _ ⟨F, _, rfl⟩
    exact inter_subset_left
  exact (finite_image_iff hinj).mp (hfin.powerset.subset himg)

/-- Every vertex of a polytope is an exposed singleton face. -/
lemma isExposed_singleton_of_mem_verts {P : Set E} (hP : IsPolytope P) {v : E} (hv : v ∈ verts P) :
    IsExposed ℝ P {v} := by
  let Q : Set E := convexHull ℝ (verts P \ {v})
  have hQfin : (verts P \ {v}).Finite := (verts_finite hP).subset diff_subset
  have hQclosed : IsClosed Q := (hQfin.isCompact_convexHull ℝ).isClosed
  have hQconv : Convex ℝ Q := convex_convexHull ℝ _
  have hv_notQ : v ∉ Q := by
    have hmem := (isPolytope_convex hP).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hv
    intro hvQ
    apply hmem.2
    exact convexHull_mono (diff_subset_diff_left extremePoints_subset) hvQ
  obtain ⟨l, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point hQconv hQclosed hv_notQ
  intro _
  refine ⟨l, ?_⟩
  have hM : ∀ w ∈ verts P, l w ≤ l v := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
    · have hwQ : w ∈ Q := subset_convexHull ℝ _ ⟨hw, hwv⟩
      linarith [hlt_u w hwQ]
  have hmax : ∀ y ∈ P, l y ≤ l v := by
    intro y hy
    rw [← convexHull_verts_eq hP] at hy
    have hsub : verts P ⊆ {z : E | l z ≤ l v} := hM
    have hconv : Convex ℝ {z : E | l z ≤ l v} := convex_halfSpace_le l.isLinear _
    exact convexHull_min hsub hconv hy
  have heq : {x ∈ P | ∀ y ∈ P, l y ≤ l x} = {x ∈ P | l x = l v} := by
    ext x
    simp only [ContinuousLinearMap.toExposed, mem_setOf_eq]
    constructor
    · rintro ⟨hxP, hxmax⟩
      exact ⟨hxP, le_antisymm (hmax x hxP) (hxmax v (extremePoints_subset hv))⟩
    · rintro ⟨hxP, hlx⟩
      exact ⟨hxP, fun y hy => hlx ▸ hmax y hy⟩
  rw [show {v} = convexHull ℝ {v} from (convexHull_singleton v).symm, heq, exposed_eq_convexHull_verts hP l hM]
  have hsing : {w ∈ verts P | l w = l v} = {v} := by
    ext w
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hw, hlw⟩
      by_contra hne
      have hwQ : w ∈ Q := subset_convexHull ℝ _ ⟨hw, hne⟩
      linarith [hlt_u w hwQ]
    · rintro rfl
      exact ⟨hv, rfl⟩
  rw [hsing]

/-- Transitivity of exposed faces for polytopes: an exposed face of an exposed face is exposed. -/
lemma isExposed_trans_of_polytope {P F G : Set E} (hP : IsPolytope P)
    (hF : F ∈ nonemptyFacesE P) (hG : G ∈ nonemptyFacesE F) :
    G ∈ nonemptyFacesE P := by
  refine ⟨hG.1, fun _ => ?_⟩
  obtain ⟨l₁, hF_eq⟩ := hF.2 hF.1
  obtain ⟨l₂, hG_eq⟩ := hG.2 hG.1
  obtain ⟨x₀, hx₀G⟩ := hG.1
  have hx₀F : x₀ ∈ F := hG.2.subset hx₀G
  have hx₀P : x₀ ∈ P := hF.2.subset hx₀F
  let M₁ := l₁ x₀
  let M₂ := l₂ x₀
  have hl₁_max : ∀ y ∈ P, l₁ y ≤ M₁ := by
    intro y hy
    rw [hF_eq] at hx₀F
    exact hx₀F.2 y hy
  have hl₁_eq : ∀ y ∈ F, l₁ y = M₁ := by
    intro y hy
    rw [hF_eq] at hy
    exact le_antisymm (hl₁_max y hy.1) (hy.2 x₀ hx₀P)
  have hl₂_max : ∀ y ∈ F, l₂ y ≤ M₂ := by
    intro y hy
    rw [hG_eq] at hx₀G
    exact hx₀G.2 y hy
  have hl₂_eq : ∀ y ∈ G, l₂ y = M₂ := by
    intro y hy
    rw [hG_eq] at hy
    exact le_antisymm (hl₂_max y hy.1) (hy.2 x₀ hx₀F)
  -- Find ε > 0 so that l₁ + ε l₂ stays strictly below M₁ + ε M₂ on verts P \ F
  let S_out : Finset E := ((verts_finite hP).subset (diff_subset : verts P \ F ⊆ verts P)).toFinset
  have h_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ S_out, l₁ v + ε * l₂ v < M₁ + ε * M₂ := by
    by_cases hne : S_out.Nonempty
    · have hgap : ∀ v ∈ S_out, 0 < M₁ - l₁ v := by
        intro v hv
        have hv' : v ∈ verts P \ F := by simpa [S_out] using hv
        have hle := hl₁_max v (extremePoints_subset hv'.1)
        have hne_eq : l₁ v ≠ M₁ := by
          intro heq
          apply hv'.2
          rw [hF_eq]
          exact ⟨extremePoints_subset hv'.1, fun y hy => heq ▸ hl₁_max y hy⟩
        linarith [lt_of_le_of_ne hle hne_eq]
      let g_min : ℝ := S_out.inf' hne (fun v => M₁ - l₁ v)
      have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne).mpr hgap
      let b_max : ℝ := S_out.sup' hne (fun v => |l₂ v - M₂|)
      have hb_nn : 0 ≤ b_max := by
        obtain ⟨v, hv⟩ := hne
        exact (abs_nonneg _).trans (Finset.le_sup' (fun v => |l₂ v - M₂|) hv)
      refine ⟨g_min / (2 * (b_max + 1)), by positivity, fun v hv => ?_⟩
      have hgv : g_min ≤ M₁ - l₁ v := Finset.inf'_le (fun v => M₁ - l₁ v) hv
      have hbv : |l₂ v - M₂| ≤ b_max := Finset.le_sup' (fun v => |l₂ v - M₂|) hv
      have hbv' : l₂ v - M₂ ≤ b_max := (le_abs_self _).trans hbv
      have hprod : g_min / (2 * (b_max + 1)) * (l₂ v - M₂) < g_min := by
        have hpos_den : 0 < 2 * (b_max + 1) := by linarith
        have h1 : g_min / (2 * (b_max + 1)) * (l₂ v - M₂) ≤ g_min / (2 * (b_max + 1)) * b_max :=
          mul_le_mul_of_nonneg_left hbv' (by positivity)
        have h2 : g_min / (2 * (b_max + 1)) * b_max < g_min := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
    · exact ⟨1, zero_lt_one, fun v hv => absurd ⟨v, hv⟩ hne⟩
  obtain ⟨ε, hε, hε_out⟩ := h_eps
  let l : StrongDual ℝ E := l₁ + ε • l₂
  refine ⟨l, ?_⟩
  have hM : ∀ v ∈ verts P, l v ≤ M₁ + ε * M₂ := by
    intro v hv
    by_cases hvF : v ∈ F
    · change l₁ v + ε * l₂ v ≤ M₁ + ε * M₂
      rw [hl₁_eq v hvF]
      linarith [mul_le_mul_of_nonneg_left (hl₂_max v hvF) hε.le]
    · have hvS : v ∈ S_out := by simpa [S_out] using ⟨hv, hvF⟩
      exact (hε_out v hvS).le
  have hmax : ∀ y ∈ P, l y ≤ M₁ + ε * M₂ := by
    intro y hy
    rw [← convexHull_verts_eq hP] at hy
    exact convexHull_min hM (convex_halfSpace_le l.isLinear _) hy
  have hl_eq_x₀ : l x₀ = M₁ + ε * M₂ := by
    change l₁ x₀ + ε * l₂ x₀ = M₁ + ε * M₂
    rfl
  have hexp : {x ∈ P | ∀ y ∈ P, l y ≤ l x} = {x ∈ P | l x = M₁ + ε * M₂} := by
    ext x
    simp only [ContinuousLinearMap.toExposed, mem_setOf_eq]
    constructor
    · rintro ⟨hxP, hxmax⟩
      exact ⟨hxP, le_antisymm (hmax x hxP) (hl_eq_x₀ ▸ hxmax x₀ hx₀P)⟩
    · rintro ⟨hxP, hlx⟩
      exact ⟨hxP, fun y hy => hlx ▸ hmax y hy⟩
  rw [hexp, exposed_eq_convexHull_verts hP l hM]
  symm
  have hverts_eq : {v ∈ verts P | l v = M₁ + ε * M₂} = verts F ∩ G := by
    ext v
    simp only [mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨hvP, hlv⟩
      have hvF : v ∈ F := by
        by_contra hvnot
        have hvS : v ∈ S_out := by simpa [S_out] using ⟨hvP, hvnot⟩
        have hlv' : l₁ v + ε * l₂ v = M₁ + ε * M₂ := hlv
        linarith [hε_out v hvS]
      have hlv2 : l₂ v = M₂ := by
        change l₁ v + ε * l₂ v = M₁ + ε * M₂ at hlv
        rw [hl₁_eq v hvF] at hlv
        have : ε * (l₂ v - M₂) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · linarith
        · linarith
      have hvG : v ∈ G := by
        rw [hG_eq]
        exact ⟨hvF, fun y hy => hlv2 ▸ hl₂_max y hy⟩
      exact ⟨(verts_of_face hF).symm ▸ ⟨hvP, hvF⟩, hvG⟩
    · rintro ⟨hvF, hvG⟩
      have hvP : v ∈ verts P := ((verts_of_face hF) ▸ hvF).1
      have hvF' : v ∈ F := hG.2.subset hvG
      refine ⟨hvP, ?_⟩
      change l₁ v + ε * l₂ v = M₁ + ε * M₂
      rw [hl₁_eq v hvF', hl₂_eq v hvG]
  rw [hverts_eq]
  exact (face_eq_convexHull_verts (face_isPolytope hP hF) hG).symm

/-- Any face of `P` contained in a face `F` is a face of `F`. -/
lemma isExposed_of_subset {P F G : Set E} (hG : G ∈ nonemptyFacesE P) (hsub : G ⊆ F)
    (hFP : F ⊆ P) : G ∈ nonemptyFacesE F := by
  refine ⟨hG.1, fun _ => ?_⟩
  obtain ⟨l, hG_eq⟩ := hG.2 hG.1
  refine ⟨l, ?_⟩
  ext x
  simp only [ContinuousLinearMap.toExposed, mem_setOf_eq]
  constructor
  · intro hxG
    have hx' : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hG_eq ▸ hxG
    exact ⟨hsub hxG, fun y hy => hx'.2 y (hFP hy)⟩
  · rintro ⟨hxF, hxmax⟩
    obtain ⟨g, hgG⟩ := hG.1
    have hg' : g ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hG_eq ▸ hgG
    have hx_le : l x ≤ l g := hg'.2 x (hFP hxF)
    have hg_le : l g ≤ l x := hxmax g (hsub hgG)
    rw [hG_eq]
    exact ⟨hFP hxF, fun y hy => le_trans (hg'.2 y hy) (by linarith)⟩

/-- Intersection of two exposed faces, if nonempty, is an exposed face. -/
lemma inter_mem_nonemptyFacesE {P F₁ F₂ : Set E}
    (hF₁ : F₁ ∈ nonemptyFacesE P) (hF₂ : F₂ ∈ nonemptyFacesE P) (hne : (F₁ ∩ F₂).Nonempty) :
    F₁ ∩ F₂ ∈ nonemptyFacesE P :=
  ⟨hne, hF₁.2.inter hF₂.2⟩

/-- Dimension 0 iff singleton vertex. -/
lemma faceDim_eq_zero_iff {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) :
    faceDim F = 0 ↔ ∃ v ∈ verts P, F = {v} := by
  constructor
  · intro h0
    have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp h0
    obtain ⟨v, hvF⟩ := hF.1
    have hF_sing : F = {v} := by
      ext x
      simp only [mem_singleton_iff]
      constructor
      · intro hxF
        have hsub : x - v ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hxF hvF
        rw [hbot, Submodule.mem_bot] at hsub
        exact sub_eq_zero.mp hsub
      · rintro rfl; exact hvF
    have hv_vert : v ∈ verts P := by
      have hv_f : v ∈ verts F := by rw [verts, hF_sing, extremePoints_singleton]; exact mem_singleton v
      exact ((verts_of_face hF) ▸ hv_f).1
    exact ⟨v, hv_vert, hF_sing⟩
  · rintro ⟨v, _, rfl⟩
    simp [faceDim]

/-- Proper faces have strictly smaller dimension than their ambient face. -/
lemma faceDim_lt_of_ssubset {P F G : Set E} (hP : IsPolytope P)
    (hF : F ∈ nonemptyFacesE P) (hG : G ∈ nonemptyFacesE P) (hss : G ⊂ F) :
    faceDim G < faceDim F := by
  have hle : vectorSpan ℝ G ≤ vectorSpan ℝ F := vectorSpan_mono ℝ hss.1
  have hne : vectorSpan ℝ G ≠ vectorSpan ℝ F := by
    intro heq
    have hGF := isExposed_of_subset hG hss.1 hF.2.subset
    obtain ⟨l, hG_eq⟩ := hGF.2 hGF.1
    obtain ⟨x₀, hx₀G⟩ := hG.1
    obtain ⟨y, hyF, hyNotG⟩ := Set.exists_of_ssubset hss
    have hy_mem : y - x₀ ∈ vectorSpan ℝ G := by
      rw [heq]; exact vsub_mem_vectorSpan ℝ hyF (hss.1 hx₀G)
    -- Every element of vectorSpan G is in ker l because l is constant on G
    have hker : vectorSpan ℝ G ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change l (a - b) = 0
      rw [map_sub]
      rw [hG_eq] at ha hb
      have h1 := ha.2 b hb.1
      have h2 := hb.2 a ha.1
      linarith
    have hly : l (y - x₀) = 0 := hker hy_mem
    rw [map_sub, sub_eq_zero] at hly
    apply hyNotG
    rw [hG_eq] at hx₀G ⊢
    exact ⟨hyF, fun z hz => hly.symm ▸ hx₀G.2 z hz⟩
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)

/-- If `interior P` is nonempty, then `faceDim P = finrank ℝ E`, and `F = P ↔ faceDim F = finrank ℝ E`. -/
lemma faceDim_eq_finrank_of_interior_nonempty {P : Set E} (hint : (interior P).Nonempty) :
    faceDim P = Module.finrank ℝ E := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · rw [hv]; exact zero_mem _
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have hx1 : x₀ + t • v ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        dsimp [t]
        have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hnv.ne']
        linarith
      have hx0 : x₀ ∈ P := interior_subset hx₀
      have hmem : (x₀ + t • v) - x₀ ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx1 hx0
      rw [add_sub_cancel_left] at hmem
      have := (vectorSpan ℝ P).smul_mem t⁻¹ hmem
      rwa [inv_smul_smul₀ ht.ne'] at this
  rw [faceDim, htop]
  exact finrank_top ℝ E

lemma faceDim_eq_finrank_iff {P F : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hF : F ∈ nonemptyFacesE P) :
    faceDim F = Module.finrank ℝ E ↔ F = P := by
  constructor
  · intro hdim
    by_contra hne
    have hss : F ⊂ P := ssubset_iff_subset_ne.mpr ⟨hF.2.subset, hne⟩
    have hPface : P ∈ nonemptyFacesE P := ⟨hint.mono interior_subset, IsExposed.refl P⟩
    have hlt := faceDim_lt_of_ssubset hP hPface hF hss
    rw [faceDim_eq_finrank_of_interior_nonempty hint] at hlt
    omega
  · rintro rfl
    exact faceDim_eq_finrank_of_interior_nonempty hint

lemma faceDim_lt_finrank_of_ne {P F : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hF : F ∈ nonemptyFacesE P) (hne : F ≠ P) :
    faceDim F < Module.finrank ℝ E := by
  have hle : faceDim F ≤ Module.finrank ℝ E := Submodule.finrank_le _
  have hneq : faceDim F ≠ Module.finrank ℝ E := mt (faceDim_eq_finrank_iff hP hint hF).mp hne
  omega

/-- Total face count splits as `1 + ∑_{k < d} f_k(P)`. -/
lemma ncard_nonemptyFacesE_eq_one_add_sum {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) :
    (nonemptyFacesE P).ncard = 1 + ∑ k ∈ Finset.range (Module.finrank ℝ E), fNum P k := by
  classical
  let d := Module.finrank ℝ E
  have hfin := nonemptyFacesE_finite hP
  let S := hfin.toFinset
  have hPmem : P ∈ S := hfin.mem_toFinset.mpr ⟨hint.mono interior_subset, IsExposed.refl P⟩
  have hnc : (nonemptyFacesE P).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hnc]
  have hpart : S.card = ∑ k ∈ Finset.range (d + 1), (S.filter (fun F => faceDim F = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext F
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hF
        exact ⟨faceDim F, Nat.lt_succ_of_le (Submodule.finrank_le _), hF, rfl⟩
      · rintro ⟨_, _, hF, _⟩; exact hF
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro F hi hj
      exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [hpart, Finset.sum_range_succ, add_comm]
  have htop : (S.filter (fun F => faceDim F = d)).card = 1 := by
    have heq : S.filter (fun F => faceDim F = d) = {P} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hF, hdim⟩
        exact (faceDim_eq_finrank_iff hP hint (hfin.mem_toFinset.mp hF)).mp hdim
      · rintro rfl
        exact ⟨hPmem, faceDim_eq_finrank_of_interior_nonempty hint⟩
    rw [heq, Finset.card_singleton]
  rw [htop]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold fNum
  have hfin_k : ({F ∈ nonemptyFacesE P | faceDim F = k}).Finite := hfin.subset (fun _ h => h.1)
  rw [Set.ncard_eq_toFinset_card _ hfin_k]
  congr 1
  ext F
  simp [S]

/-- Linear equivalences preserve `nonemptyFacesE`, `faceDim`, `fNum`, and `ncard`. -/
lemma linearEquiv_mapsTo_faces {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (e : E ≃ₗ[ℝ] E') (P : Set E) :
    BijOn (fun F => e '' F) (nonemptyFacesE P) (nonemptyFacesE (e '' P)) := by
  let ec : E ≃L[ℝ] E' := e.toContinuousLinearEquiv
  have hmaps : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
      (f : A ≃L[ℝ] B) (Q : Set A),
      MapsTo (fun F => f '' F) (nonemptyFacesE Q) (nonemptyFacesE (f '' Q)) := by
    intro A B _ _ _ _ _ _ f Q F hF
    refine ⟨hF.1.image _, fun _ => ?_⟩
    obtain ⟨l, hF_eq⟩ := hF.2 hF.1
    refine ⟨l.comp f.symm.toContinuousLinearMap, ?_⟩
    ext y
    simp only [ContinuousLinearMap.toExposed, mem_image, mem_setOf_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      rw [hF_eq] at hxF
      refine ⟨⟨x, hxF.1, rfl⟩, ?_⟩
      rintro _ ⟨z, hzQ, rfl⟩
      simpa using hxF.2 z hzQ
    · rintro ⟨⟨x, hxQ, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hF_eq]
      refine ⟨hxQ, fun z hzQ => ?_⟩
      have := hmax (f z) ⟨z, hzQ, rfl⟩
      simpa using this
  refine ⟨?_, ?_, ?_⟩
  · simpa [ec] using hmaps ec P
  · intro F₁ _ F₂ _ h
    exact (Set.image_injective.mpr e.injective) h
  · intro G hG
    refine ⟨ec.symm '' G, ?_, ?_⟩
    · have := hmaps ec.symm (ec '' P) hG
      rwa [Set.image_image, show (fun x => ec.symm (ec x)) = id by ext x; simp, Set.image_id] at this
    · change ec '' (ec.symm '' G) = G
      rw [Set.image_image]
      simp

lemma linearEquiv_faceDim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (e : E ≃ₗ[ℝ] E') (F : Set E) :
    faceDim (e '' F) = faceDim F := by
  unfold faceDim
  have h : vectorSpan ℝ (e '' F) = (vectorSpan ℝ F).map e.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext z
    simp only [Set.mem_vsub, mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub e a b⟩
    · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_sub e a b).symm⟩
  rw [h]
  exact LinearEquiv.finrank_map_eq e (vectorSpan ℝ F)

lemma translate_mapsTo_faces (v : E) (P : Set E) :
    BijOn (fun F => (fun x => v + x) '' F) (nonemptyFacesE P)
      (nonemptyFacesE ((fun x => v + x) '' P)) := by
  have hmaps : ∀ (u : E) (Q : Set E),
      MapsTo (fun F => (fun x => u + x) '' F) (nonemptyFacesE Q)
        (nonemptyFacesE ((fun x => u + x) '' Q)) := by
    intro u Q F hF
    refine ⟨hF.1.image _, fun _ => ?_⟩
    obtain ⟨l, hF_eq⟩ := hF.2 hF.1
    refine ⟨l, ?_⟩
    ext y
    simp only [ContinuousLinearMap.toExposed, mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      rw [hF_eq] at hxF
      refine ⟨⟨x, hxF.1, rfl⟩, ?_⟩
      rintro _ ⟨z, hzQ, rfl⟩
      rw [map_add, map_add]
      linarith [hxF.2 z hzQ]
    · rintro ⟨⟨x, hxQ, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hF_eq]
      refine ⟨hxQ, fun z hzQ => ?_⟩
      have := hmax (u + z) ⟨z, hzQ, rfl⟩
      rw [map_add, map_add] at this
      linarith
  refine ⟨hmaps v P, ?_, ?_⟩
  · intro F₁ _ F₂ _ h
    exact (Set.image_injective.mpr (add_right_injective v)) h
  · intro G hG
    refine ⟨(fun x => -v + x) '' G, ?_, ?_⟩
    · have := hmaps (-v) ((fun x => v + x) '' P) hG
      have h1 : (fun x => -v + x) '' ((fun x => v + x) '' P) = P := by
        rw [Set.image_image]; simpa [neg_add_cancel_left] using (Set.image_id P)
      rwa [h1] at this
    · dsimp only; rw [Set.image_image]; simpa [add_neg_cancel_left] using (Set.image_id G)

lemma translate_faceDim (v : E) (F : Set E) :
    faceDim ((fun x => v + x) '' F) = faceDim F := by
  unfold faceDim
  have hvs : vectorSpan ℝ ((fun x => v + x) '' F) = vectorSpan ℝ F := by
    rw [vectorSpan_def, vectorSpan_def]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by change a - b = (v + a) - (v + b); abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩, by change (v + a) - (v + b) = a - b; abel⟩
  rw [hvs]

/-- Embedding a face `F` of a polytope `P` into its ambient submodule `W = vectorSpan ℝ F`
by translating by the barycenter of `verts F`. Produces a full-dimensional polytope `F_W ⊆ W`
whose nonempty exposed faces correspond bijectively and dimension-preservingly to subfaces of `F`. -/
lemma face_embed_subspace {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) :
    let W := vectorSpan ℝ F
    ∃ (x₀ : E) (FW : Set W),
      x₀ ∈ F ∧ IsPolytope FW ∧ (0 : W) ∈ interior FW ∧
      F = (fun w : W => x₀ + (w : E)) '' FW ∧
      BijOn (fun G : Set W => (fun w : W => x₀ + (w : E)) '' G)
        (nonemptyFacesE FW) {H ∈ nonemptyFacesE P | H ⊆ F} ∧
      (∀ G ∈ nonemptyFacesE FW, faceDim ((fun w : W => x₀ + (w : E)) '' G) = faceDim G) := by
  classical
  intro W
  have hFP : IsPolytope F := face_isPolytope hP hF
  have hfin := verts_finite hFP
  have hVne : hfin.toFinset.Nonempty := by
    have hne : (verts F).Nonempty := (isPolytope_isCompact hFP).extremePoints_nonempty hF.1
    simpa using hne
  let n : ℝ := (hfin.toFinset.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hVne.card_pos
  -- Barycenter of verts F
  let x₀ : E := (n⁻¹) • ∑ v ∈ hfin.toFinset, v
  have hx₀F : x₀ ∈ F := by
    rw [← convexHull_verts_eq hFP, mem_convexHull_iff_exists_finset_sum hfin]
    refine ⟨fun _ => n⁻¹, fun _ _ => by positivity, ?_, ?_⟩
    · simp [n, hn_pos.ne']
    · rw [← Finset.smul_sum]
  let FW : Set W := {w : W | x₀ + (w : E) ∈ F}
  have hF_img : F = (fun w : W => x₀ + (w : E)) '' FW := by
    ext y
    simp only [mem_image, FW, mem_setOf_eq]
    constructor
    · intro hyF
      have hmemW : y - x₀ ∈ W := vsub_mem_vectorSpan ℝ hyF hx₀F
      exact ⟨⟨y - x₀, hmemW⟩, by change x₀ + (y - x₀) ∈ F; rwa [add_sub_cancel], by change x₀ + (y - x₀) = y; abel⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  have hFW_poly : IsPolytope FW := by
    let SW : Finset W := hfin.toFinset.attach.image fun v =>
      ⟨v.1 - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp v.2)) hx₀F⟩
    refine ⟨SW, ?_⟩
    ext w
    simp only [FW, mem_setOf_eq]
    rw [← convexHull_verts_eq hFP, mem_convexHull_iff_exists_finset_sum hfin]
    constructor
    · rintro ⟨c, hc0, hc1, hsum⟩
      rw [Finset.convexHull_eq]
      let f : {v // v ∈ hfin.toFinset} → W := fun v =>
        ⟨v.1 - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp v.2)) hx₀F⟩
      have hfinj : Function.Injective f := by
        intro a b h
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        dsimp [f] at hval
        have hadd := congrArg (· + x₀) hval; simpa using hadd
      -- Push weights forward onto SW
      let cw : W → ℝ := fun u =>
        if h : ∃ v : {v // v ∈ hfin.toFinset}, f v = u then c h.choose.1 else 0
      refine ⟨cw, ?_, ?_, ?_⟩
      · intro u _
        dsimp [cw]
        split_ifs with h
        · exact hc0 _ h.choose.2
        · exact le_rfl
      · have hsum_eq : ∑ u ∈ SW, cw u = ∑ v ∈ hfin.toFinset.attach, c v.1 := by
          dsimp [SW]
          rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)]
          apply Finset.sum_congr rfl
          intro v _
          have hex : ∃ v' : {v // v ∈ hfin.toFinset}, f v' = f v := ⟨v, rfl⟩
          dsimp [cw]
          rw [dif_pos hex]
          have := hfinj hex.choose_spec
          rw [this]
        rw [hsum_eq, Finset.sum_attach hfin.toFinset c, hc1]
      · simp only [Finset.centerMass]
        have hsum1 : ∑ u ∈ SW, cw u = 1 := by
          dsimp [SW]
          rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)]
          have : ∑ v ∈ hfin.toFinset.attach, cw (f v) = ∑ v ∈ hfin.toFinset.attach, c v.1 := by
            apply Finset.sum_congr rfl
            intro v _
            have hex : ∃ v' : {v // v ∈ hfin.toFinset}, f v' = f v := ⟨v, rfl⟩
            dsimp [cw]
            rw [dif_pos hex, hfinj hex.choose_spec]
          rw [this, Finset.sum_attach hfin.toFinset c, hc1]
        rw [hsum1, inv_one, one_smul]
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        dsimp [SW]
        rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)]
        have : ∑ v ∈ hfin.toFinset.attach, cw (f v) • (f v : E) =
            ∑ v ∈ hfin.toFinset.attach, c v.1 • (v.1 - x₀) := by
          apply Finset.sum_congr rfl
          intro v _
          have hex : ∃ v' : {v // v ∈ hfin.toFinset}, f v' = f v := ⟨v, rfl⟩
          simp only [cw, dif_pos hex, hfinj hex.choose_spec, f]
        rw [this, Finset.sum_attach hfin.toFinset (fun v => c v • (v - x₀))]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul, hsum]
        abel
    · intro hw
      rw [Finset.convexHull_eq] at hw
      rcases hw with ⟨cw, hcw0, hcw1, hcsum⟩
      simp only [Finset.centerMass, hcw1, inv_one, one_smul] at hcsum
      -- Pull back weights to hfin.toFinset
      let f : E → W := fun v =>
        if h : v ∈ hfin.toFinset then
          ⟨v - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp h)) hx₀F⟩
        else 0
      refine ⟨fun v => cw (f v), fun v hv => hcw0 _ ?_, ?_, ?_⟩
      · dsimp [SW, f]
        rw [dif_pos hv]
        exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
      · have hbi : ∑ v ∈ hfin.toFinset, cw (f v) = ∑ u ∈ SW, cw u := by
          symm
          dsimp [SW]
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach hfin.toFinset (fun v => cw (f v))]
            apply Finset.sum_congr rfl
            intro v _
            simp only [f, dif_pos v.2]
          · intro a _ b _ hab
            apply Subtype.ext
            have := congrArg Subtype.val hab
            have hadd := congrArg (· + x₀) this; simpa using hadd
        rw [hbi, hcw1]
      · have hcoe : (∑ u ∈ SW, cw u • u : W).val = (w : E) := by
          simpa [id_eq] using congrArg Subtype.val hcsum
        rw [AddSubmonoidClass.coe_finset_sum] at hcoe
        have hbi : ∑ v ∈ hfin.toFinset, cw (f v) • (v - x₀) = ∑ u ∈ SW, (cw u • u : W).val := by
          symm
          dsimp [SW]
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach hfin.toFinset (fun v => cw (f v) • (v - x₀))]
            apply Finset.sum_congr rfl
            intro v _
            simp only [SetLike.val_smul, f, dif_pos v.2]
          · intro a _ b _ hab
            apply Subtype.ext
            have := congrArg Subtype.val hab
            have hadd := congrArg (· + x₀) this; simpa using hadd
        rw [← hbi] at hcoe
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hcoe
        have hsum1 : ∑ v ∈ hfin.toFinset, cw (f v) = 1 := by
          rw [← hcw1]
          dsimp [SW]
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach hfin.toFinset (fun v => cw (f v))]
            apply Finset.sum_congr rfl
            intro v _
            simp only [f, dif_pos v.2]
          · intro a _ b _ hab
            apply Subtype.ext
            have hadd := congrArg (· + x₀) (congrArg Subtype.val hab); simpa using hadd
        rw [hsum1, one_smul] at hcoe
        have : ∑ v ∈ hfin.toFinset, cw (f v) • v = x₀ + (w : E) := by
          rw [← hcoe]; abel
        exact this
  -- Prove 0 ∈ interior FW: since W is finite-dimensional and SW spans W with positive barycentric weights
  have h0_int : (0 : W) ∈ interior FW := by
    -- Pick a basis of W from SW = {v - x₀ | v ∈ verts F}
    have hspan : Submodule.span ℝ (Set.range (fun v : {v // v ∈ hfin.toFinset} =>
        (⟨v.1 - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp v.2)) hx₀F⟩ : W))) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : (w : E) ∈ vectorSpan ℝ F := w.2
      let S0 := Submodule.span ℝ ((fun v : E => v - x₀) '' verts F)
      have hF_sub : F ⊆ {y : E | y - x₀ ∈ S0} := by
        rw [← convexHull_verts_eq hFP]
        refine convexHull_min (fun v hv => Submodule.subset_span ⟨v, hv, rfl⟩) ?_
        intro a ha b hb s t _ _ hst
        change (s • a + t • b) - x₀ ∈ S0
        have : (s • a + t • b) - x₀ = s • (a - x₀) + t • (b - x₀) := by
          calc s • a + t • b - x₀ = s • a + t • b - (s + t) • x₀ := by rw [hst, one_smul]
            _ = s • (a - x₀) + t • (b - x₀) := by module
        rw [this]
        exact add_mem (S0.smul_mem s ha) (S0.smul_mem t hb)
      have hsub : vectorSpan ℝ F ≤ S0 := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ S0
        rw [show a - b = (a - x₀) - (b - x₀) by abel]
        exact sub_mem (hF_sub ha) (hF_sub hb)
      have hmem : (w : E) ∈ S0 := hsub hw
      -- Pull back from E to W
      have hmap : (Submodule.span ℝ (Set.range (fun v : {v // v ∈ hfin.toFinset} =>
          (⟨v.1 - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp v.2)) hx₀F⟩ : W)))).map
          W.subtype = Submodule.span ℝ ((fun v : E => v - x₀) '' verts F) := by
        rw [Submodule.map_span]
        congr 1
        ext z
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          exact ⟨v.1, hfin.mem_toFinset.mp v.2, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨⟨v - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset hv) hx₀F⟩,
            ⟨⟨v, hfin.mem_toFinset.mpr hv⟩, rfl⟩, rfl⟩
      change (w : E) ∈ Submodule.span ℝ ((fun v : E => v - x₀) '' verts F) at hmem
      rw [← hmap] at hmem
      rcases Submodule.mem_map.mp hmem with ⟨u, hu, huw⟩
      have : u = w := Subtype.ext huw
      rwa [← this]
    let pts : {v // v ∈ hfin.toFinset} → W := fun v =>
      ⟨v.1 - x₀, vsub_mem_vectorSpan ℝ (extremePoints_subset (hfin.mem_toFinset.mp v.2)) hx₀F⟩
    have hpts_mem : ∀ v, pts v ∈ FW := by
      intro v
      change x₀ + (v.1 - x₀) ∈ F
      rw [add_sub_cancel]
      exact extremePoints_subset (hfin.mem_toFinset.mp v.2)
    have h0_mem : (0 : W) ∈ FW := by
      change x₀ + (0 : E) ∈ F
      simpa using hx₀F
    have hpts_sum : ∑ v : {v // v ∈ hfin.toFinset}, pts v = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      change ∑ v ∈ hfin.toFinset.attach, (v.1 - x₀) = 0
      rw [Finset.sum_attach hfin.toFinset (fun v => v - x₀), Finset.sum_sub_distrib,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      change (∑ x ∈ hfin.toFinset, x) - n • (n⁻¹ • ∑ x ∈ hfin.toFinset, x) = 0
      rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
    -- Pick any finite basis e of W and express each basis vector in terms of pts
    let e := Module.finBasis ℝ W
    have hex_coeff : ∀ i : Fin (Module.finrank ℝ W),
        ∃ a : {v // v ∈ hfin.toFinset} → ℝ, ∑ v, a v • pts v = e i := by
      intro i
      have hmem : e i ∈ Submodule.span ℝ (Set.range pts) := hspan ▸ Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    choose a ha using hex_coeff
    -- For any w : W, w = ∑ v, (∑ i, e.repr w i * a i v) • pts v
    let δ : W → {v // v ∈ hfin.toFinset} → ℝ := fun w v => ∑ i, e.repr w i * a i v
    have hw_eq : ∀ w : W, ∑ v, δ w v • pts v = w := by
      intro w
      calc ∑ v, δ w v • pts v
          = ∑ v, ∑ i, (e.repr w i * a i v) • pts v := by
            simp_rw [δ, Finset.sum_smul]
        _ = ∑ i, ∑ v, e.repr w i • (a i v • pts v) := by
            rw [Finset.sum_comm]; simp_rw [mul_smul]
        _ = ∑ i, e.repr w i • (∑ v, a i v • pts v) := by
            simp_rw [← Finset.smul_sum]
        _ = ∑ i, e.repr w i • e i := by simp_rw [ha]
        _ = w := e.sum_repr w
    -- Each δ (·) v is continuous and vanishes at 0
    have hδ_cont : ∀ v, Continuous (fun w : W => δ w v) := by
      intro v
      apply continuous_finset_sum
      intro i _
      have hrepr : Continuous (fun w : W => e.repr w i) := by
        change Continuous ⇑((Finsupp.lapply (R := ℝ) i).comp e.repr.toLinearMap)
        exact LinearMap.continuous_of_finiteDimensional _
      exact hrepr.mul continuous_const
    have hδ_zero : ∀ v, δ 0 v = 0 := by
      intro v
      change ∑ i, e.repr 0 i * a i v = 0
      rw [map_zero]
      simp only [Finsupp.zero_apply, zero_mul, Finset.sum_const_zero]
    -- Open neighborhood U where |δ w v| < (2*n)⁻¹ for all v
    let U : Set W := ⋂ v : {v // v ∈ hfin.toFinset}, {w : W | |δ w v| < (2 * n)⁻¹}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun v =>
      isOpen_lt (hδ_cont v).abs continuous_const
    have h0_U : (0 : W) ∈ U := by
      refine mem_iInter.mpr fun v => ?_
      change |δ 0 v| < (2 * n)⁻¹
      rw [hδ_zero, abs_zero]
      exact inv_pos.mpr (by linarith)
    have hU_sub : U ⊆ FW := by
      intro w hw
      have hbound : ∀ v, |δ w v| < (2 * n)⁻¹ := fun v => (mem_iInter.mp hw) v
      let μ : {v // v ∈ hfin.toFinset} → ℝ := fun v => (2 * n)⁻¹ + δ w v
      have hμ0 : ∀ v, 0 ≤ μ v := fun v => by
        have := (abs_lt.mp (hbound v)).1; linarith
      have hμ_le1 : ∑ v, μ v ≤ 1 := by
        have h1 : ∑ _v : {v // v ∈ hfin.toFinset}, (2 * n)⁻¹ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          change n * (2 * n)⁻¹ = 1 / 2
          field_simp [hn_pos.ne']
        have h2 : ∑ v : {v // v ∈ hfin.toFinset}, δ w v ≤ ∑ v : {v // v ∈ hfin.toFinset}, (2 * n)⁻¹ :=
          Finset.sum_le_sum fun v _ => (le_abs_self _).trans (hbound v).le
        have hsum : ∑ v, μ v = (∑ v : {v // v ∈ hfin.toFinset}, (2 * n)⁻¹) +
            ∑ v : {v // v ∈ hfin.toFinset}, δ w v := Finset.sum_add_distrib
        linarith
      have hFW_conv : Convex ℝ FW := isPolytope_convex hFW_poly
      have hcomb : (1 - ∑ v, μ v) • (0 : W) + ∑ v, μ v • pts v ∈ FW := by
        -- Write as convex combination on Option {v // v ∈ hfin.toFinset}
        let f : Option {v // v ∈ hfin.toFinset} → W := fun o => o.elim 0 pts
        let c : Option {v // v ∈ hfin.toFinset} → ℝ := fun o => o.elim (1 - ∑ v, μ v) μ
        have hc0 : ∀ o ∈ (Finset.univ : Finset (Option _)), 0 ≤ c o := by
          rintro (_ | v) _
          · change 0 ≤ 1 - ∑ v, μ v; linarith
          · exact hμ0 v
        have hc1 : ∑ o ∈ (Finset.univ : Finset (Option _)), c o = 1 := by
          rw [Fintype.sum_option]; dsimp [c]; ring
        have hmem : ∀ o ∈ (Finset.univ : Finset (Option _)), f o ∈ FW := by
          rintro (_ | v) _
          · exact h0_mem
          · exact hpts_mem v
        have := hFW_conv.sum_mem hc0 hc1 hmem
        rwa [Fintype.sum_option] at this
      have hsum_w : (1 - ∑ v, μ v) • (0 : W) + ∑ v, μ v • pts v = w := by
        rw [smul_zero, zero_add]
        have : ∑ v, μ v • pts v = (2 * n)⁻¹ • (∑ v, pts v) + ∑ v, δ w v • pts v := by
          simp_rw [μ, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [this, hpts_sum, smul_zero, zero_add, hw_eq w]
      rwa [hsum_w] at hcomb
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0_U⟩
  -- Bijection on faces and dimension preservation
  refine ⟨x₀, FW, hx₀F, hFW_poly, h0_int, hF_img, ?_, ?_⟩
  · -- BijOn
    let ι : W → E := fun w => x₀ + (w : E)
    have hι_inj : Function.Injective ι := fun a b h => Subtype.ext (add_left_cancel h)
    -- Any ContinuousLinearMap on W extends to E via orthogonal projection W.orthogonalProjection
    refine ⟨?_, ?_, ?_⟩
    · intro G hG
      have hG_sub_F : ι '' G ⊆ F := by
        rw [hF_img]; exact Set.image_mono hG.2.subset
      refine ⟨?_, hG_sub_F⟩
      apply isExposed_trans_of_polytope hP hF
      refine ⟨hG.1.image ι, fun _ => ?_⟩
      obtain ⟨lW, hG_eq⟩ := hG.2 hG.1
      -- Extend lW to E via orthogonal projection onto W
      let lE : StrongDual ℝ E := lW.comp W.orthogonalProjection
      refine ⟨lE, ?_⟩
      ext y
      simp only [ContinuousLinearMap.toExposed, mem_image, mem_setOf_eq]
      constructor
      · rintro ⟨w, hwG, rfl⟩
        rw [hG_eq] at hwG
        refine ⟨hG_sub_F ⟨w, hG_eq.symm ▸ hwG, rfl⟩, fun z hzF => ?_⟩
        rw [hF_img] at hzF
        obtain ⟨u, huFW, rfl⟩ := hzF
        change lW (W.orthogonalProjection (x₀ + (u : E))) ≤ lW (W.orthogonalProjection (x₀ + (w : E)))
        rw [map_add, map_add, map_add, map_add,
          Submodule.orthogonalProjection_mem_subspace_eq_self u,
          Submodule.orthogonalProjection_mem_subspace_eq_self w]
        linarith [hwG.2 u huFW]
      · rintro ⟨hyF, hmax⟩
        rw [hF_img] at hyF
        obtain ⟨w, hwFW, rfl⟩ := hyF
        refine ⟨w, ?_, rfl⟩
        rw [hG_eq]
        refine ⟨hwFW, fun u huFW => ?_⟩
        have h1 := hmax (ι u) (hF_img ▸ ⟨u, huFW, rfl⟩)
        change lW (W.orthogonalProjection (x₀ + (u : E))) ≤ lW (W.orthogonalProjection (x₀ + (w : E))) at h1
        rw [map_add, map_add, map_add, map_add,
          Submodule.orthogonalProjection_mem_subspace_eq_self u,
          Submodule.orthogonalProjection_mem_subspace_eq_self w] at h1
        linarith
    · intro G₁ _ G₂ _ h
      exact (Set.image_injective.mpr hι_inj) h
    · intro H ⟨hHP, hHF⟩
      have hHF_exp := isExposed_of_subset hHP hHF hF.2.subset
      let G : Set W := ι ⁻¹' H
      have hιG : ι '' G = H := by
        ext y
        simp only [mem_image, G, mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hyH
          have hyF : y ∈ F := hHF hyH
          rw [hF_img] at hyF
          obtain ⟨w, _, rfl⟩ := hyF
          exact ⟨w, hyH, rfl⟩
      refine ⟨G, ?_, hιG⟩
      have hGne : G.Nonempty := by
        obtain ⟨y, hyH⟩ := hHP.1
        have hyF : y ∈ F := hHF hyH
        rw [hF_img] at hyF
        obtain ⟨w, _, rfl⟩ := hyF
        exact ⟨w, hyH⟩
      refine ⟨hGne, fun _ => ?_⟩
      obtain ⟨lE, hH_eq⟩ := hHF_exp.2 hHF_exp.1
      let lW : StrongDual ℝ W := lE.comp W.subtypeL
      refine ⟨lW, ?_⟩
      ext w
      simp only [ContinuousLinearMap.toExposed, G, mem_preimage, mem_setOf_eq]
      rw [hH_eq]
      simp only [ContinuousLinearMap.toExposed, mem_setOf_eq]
      constructor
      · rintro ⟨hwF, hmax⟩
        refine ⟨hwF, fun u huFW => ?_⟩
        have h1 := hmax (ι u) huFW
        change lE (x₀ + (u : E)) ≤ lE (x₀ + (w : E)) at h1
        rw [map_add, map_add] at h1
        change lE (u : E) ≤ lE (w : E)
        linarith
      · rintro ⟨hwFW, hmax⟩
        refine ⟨hwFW, fun y hyF => ?_⟩
        rw [hF_img] at hyF
        obtain ⟨u, huFW, rfl⟩ := hyF
        have h1 := hmax u huFW
        change lE (u : E) ≤ lE (w : E) at h1
        change lE (x₀ + (u : E)) ≤ lE (x₀ + (w : E))
        rw [map_add, map_add]
        linarith
  · -- faceDim preservation
    intro G _
    unfold faceDim
    have hmap : vectorSpan ℝ ((fun w : W => x₀ + (w : E)) '' G) =
        (vectorSpan ℝ G).map W.subtype := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_vsub, mem_image, vsub_eq_sub]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by change (a : E) - (b : E) = (x₀ + (a : E)) - (x₀ + (b : E)); abel⟩
      · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨x₀ + (a : E), ⟨a, ha, rfl⟩, x₀ + (b : E), ⟨b, hb, rfl⟩, by change (x₀ + (a : E)) - (x₀ + (b : E)) = (a : E) - (b : E); abel⟩
    rw [hmap]
    exact Submodule.finrank_map_subtype_eq W (vectorSpan ℝ G)

end Section1_PolytopeBasics

/-! ## Section 2: Polar Duality, H-Representation, Edges, Ridges, and Facets -/
section Section2_PolarDuality

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polar body of `P`: `{y | ∀ x ∈ P, inner ℝ (x) (y) ≤ 1}`. -/
def polar (P : Set E) : Set E :=
  {y : E | ∀ x ∈ P, inner ℝ (x) (y) ≤ 1}

lemma polar_convex (P : Set E) : Convex ℝ (polar P) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hxP
  simp only [polar, mem_setOf_eq] at hy₁ hy₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [hy₁ x hxP, hy₂ x hxP]

lemma polar_isClosed (P : Set E) : IsClosed (polar P) := by
  have heq : polar P = ⋂ x ∈ P, {y : E | inner ℝ (x) (y) ≤ 1} := by
    ext y; simp [polar]
  rw [heq]
  exact isClosed_biInter fun x _ => isClosed_le ((innerSL ℝ x).continuous) continuous_const

lemma polar_isCompact_of_zero_mem_interior {P : Set E} (h0 : (0 : E) ∈ interior P) :
    IsCompact (polar P) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsub : polar P ⊆ Metric.closedBall (0 : E) (2 / r) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : E := (r / (2 * ‖y‖)) • y
      have hxP : x ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hny.ne']
        linarith
      have hle := hy x hxP
      dsimp [x] at hle
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
      have h1 : (r / 2) * ‖y‖ ≤ 1 := by
        have : r / (2 * ‖y‖) * ‖y‖ ^ 2 = (r / 2) * ‖y‖ := by field_simp [hny.ne']
        linarith
      rw [le_div_iff₀ hr]
      linarith
  exact (isCompact_closedBall (0 : E) (2 / r)).of_isClosed_subset (polar_isClosed P) hsub

lemma zero_mem_interior_polar {P : Set E} (hP : IsPolytope P) :
    (0 : E) ∈ interior (polar P) := by
  obtain ⟨R, hR⟩ := (isPolytope_isCompact hP).isBounded.subset_closedBall (0 : E)
  let R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hball : Metric.ball (0 : E) (1 / R') ⊆ polar P := by
    intro y hy x hxP
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hxR : ‖x‖ ≤ R' := by
      have := hR hxP
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left R 1)
    calc inner ℝ (x) (y) ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R' * (1 / R') := mul_le_mul hxR hy.le (norm_nonneg y) hR'_pos.le
      _ = 1 := mul_one_div_cancel hR'_pos.ne'
  exact mem_interior.mpr ⟨Metric.ball 0 (1 / R'), hball, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩

lemma polar_polar_eq {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    polar (polar P) = P := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxnot
    obtain ⟨l, u, hlt, hu⟩ := geometric_hahn_banach_closed_point
      (isPolytope_convex hP) (isPolytope_isClosed hP) hxnot
    have h0P : (0 : E) ∈ P := interior_subset h0
    have hu_pos : 0 < u := by
      have := hlt 0 h0P
      rwa [map_zero] at this
    -- Use Riesz representation y such that inner ℝ (z) (y) = l z / u
    let y : E := (u⁻¹) • (InnerProductSpace.toDual ℝ E).symm l
    have hy_inner : ∀ z : E, inner ℝ (z) (y) = l z / u := by
      intro z
      dsimp [y]
      rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply,
        inv_mul_eq_div]
    have hy_polar : y ∈ polar P := by
      intro z hzP
      rw [hy_inner z, div_le_one hu_pos]
      exact (hlt z hzP).le
    have hle1 := hx y hy_polar
    rw [real_inner_comm, hy_inner x, div_le_one hu_pos] at hle1
    linarith
  · intro x hxP y hy
    rw [real_inner_comm]
    exact hy x hxP

/-- Key Minkowski–Weyl lemma: every extreme point `y` of `polar P` exposes a full-rank subset
of `verts P`, i.e. `span {v ∈ verts P | inner ℝ (v) (y) = 1} = ⊤`. -/
lemma span_eq_top_of_mem_verts_polar {P : Set E} (hP : IsPolytope P)
    {y : E} (hy : y ∈ verts (polar P)) :
    Submodule.span ℝ {v ∈ verts P | inner ℝ (v) (y) = 1} = ⊤ := by
  classical
  let S_eq : Set E := {v ∈ verts P | inner ℝ (v) (y) = 1}
  by_contra hne
  -- Pick nonzero z orthogonal to span S_eq
  have horth_ne : (Submodule.span ℝ S_eq)ᗮ ≠ ⊥ := by
    intro hbot
    apply hne
    have h1 := Submodule.orthogonal_orthogonal (Submodule.span ℝ S_eq)
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hz_orth : ∀ v ∈ S_eq, inner ℝ v z = 0 := by
    intro v hv
    exact hz_mem v (Submodule.subset_span hv)
  -- For v ∈ verts P \ S_eq, inner ℝ (v) (y) < 1 strictly; finiteness gives ε > 0 with y ± ε z ∈ polar P
  let S_out : Finset E := ((verts_finite hP).subset (diff_subset : verts P \ S_eq ⊆ verts P)).toFinset
  have h_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ S_out, inner ℝ (v) (y) + ε * |inner ℝ (v) (z)| ≤ 1 := by
    by_cases hne_out : S_out.Nonempty
    · have hgap : ∀ v ∈ S_out, 0 < 1 - inner ℝ (v) (y) := by
        intro v hv
        have hv' : v ∈ verts P \ S_eq := by simpa [S_out] using hv
        have hle : inner ℝ (v) (y) ≤ 1 := extremePoints_subset hy v (extremePoints_subset hv'.1)
        have hneq : inner ℝ (v) (y) ≠ 1 := fun h => hv'.2 ⟨hv'.1, h⟩
        linarith [lt_of_le_of_ne hle hneq]
      let g_min := S_out.inf' hne_out (fun v => 1 - inner ℝ (v) (y))
      have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne_out).mpr hgap
      let b_max := S_out.sup' hne_out (fun v => |inner ℝ (v) (z)|)
      have hb_nn : 0 ≤ b_max := by
        obtain ⟨v, hv⟩ := hne_out
        exact (abs_nonneg _).trans (Finset.le_sup' (fun v => |inner ℝ (v) (z)|) hv)
      refine ⟨g_min / (b_max + 1), by positivity, fun v hv => ?_⟩
      have hgv : g_min ≤ 1 - inner ℝ (v) (y) := Finset.inf'_le (fun v => 1 - inner ℝ (v) (y)) hv
      have hbv : |inner ℝ (v) (z)| ≤ b_max := Finset.le_sup' (fun v => |inner ℝ (v) (z)|) hv
      have h1 : g_min / (b_max + 1) * |inner ℝ (v) (z)| ≤ g_min := by
        have hden : 0 < b_max + 1 := by linarith
        calc g_min / (b_max + 1) * |inner ℝ (v) (z)|
            ≤ g_min / (b_max + 1) * b_max := mul_le_mul_of_nonneg_left hbv (by positivity)
          _ ≤ g_min / (b_max + 1) * (b_max + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = g_min := div_mul_cancel₀ _ hden.ne'
      linarith
    · exact ⟨1, zero_lt_one, fun v hv => absurd ⟨v, hv⟩ hne_out⟩
  obtain ⟨ε, hε, hε_out⟩ := h_eps
  have hmem_pm : ∀ s : ℝ, |s| ≤ ε → y + s • z ∈ polar P := by
    intro s hs x hxP
    rw [← convexHull_verts_eq hP] at hxP
    have hverts_le : ∀ v ∈ verts P, inner ℝ (v) (y + s • z) ≤ 1 := by
      intro v hv
      rw [inner_add_right, real_inner_smul_right]
      by_cases hvS : v ∈ S_eq
      · rw [hvS.2, hz_orth v hvS, mul_zero, add_zero]
      · have hvOut : v ∈ S_out := by simpa [S_out] using ⟨hv, hvS⟩
        have h1 : s * inner ℝ (v) (z) ≤ ε * |inner ℝ (v) (z)| := by
          calc s * inner ℝ (v) (z) ≤ |s * inner ℝ (v) (z)| := le_abs_self _
            _ = |s| * |inner ℝ (v) (z)| := abs_mul s _
            _ ≤ ε * |inner ℝ (v) (z)| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        linarith [hε_out v hvOut]
    have hconv : Convex ℝ {x : E | inner ℝ x (y + s • z) ≤ 1} := by
      intro a ha b hb u v hu hv huv
      change inner ℝ (u • a + v • b) (y + s • z) ≤ 1
      change inner ℝ a (y + s • z) ≤ 1 at ha
      change inner ℝ b (y + s • z) ≤ 1 at hb
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    exact convexHull_min hverts_le hconv hxP
  have hp : y + ε • z ∈ polar P := hmem_pm ε (by rw [abs_of_pos hε])
  have hm : y + (-ε) • z ∈ polar P := hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hmid : y ∈ openSegment ℝ (y + ε • z) (y + (-ε) • z) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hy.2 hp hm hmid
  have h0 : ε • z = 0 := by
    have : (y + ε • z) - y = 0 := sub_eq_zero.mpr heq
    simpa using this
  rcases smul_eq_zero.mp h0 with hε0 | hz0
  · linarith
  · exact hz_ne hz0

/-- The polar of a polytope with `0 ∈ interior P` is itself a polytope! -/
lemma polar_isPolytope {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    IsPolytope (polar P) := by
  have hfin_V := verts_finite hP
  -- Inject verts (polar P) into (verts P).powerset via y ↦ {v ∈ verts P | inner ℝ (v) (y) = 1}
  have hinj : InjOn (fun y : E => {v ∈ verts P | inner ℝ (v) (y) = 1}) (verts (polar P)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have hspan := span_eq_top_of_mem_verts_polar hP hy₁
    have horth : y₁ - y₂ ∈ (Submodule.span ℝ {v ∈ verts P | inner ℝ (v) (y₁) = 1})ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro v hv
        have hv₂ : inner ℝ (v) (y₂) = 1 := (by rw [← heq]; exact hv : v ∈ {v ∈ verts P | inner ℝ (v) (y₂) = 1}).2
        rw [inner_sub_right, hv.2, hv₂, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  have hfin_pol : (verts (polar P)).Finite := by
    have himg : (fun y : E => {v ∈ verts P | inner ℝ (v) (y) = 1}) '' verts (polar P) ⊆ (verts P).powerset := by
      rintro _ ⟨y, _, rfl⟩
      exact fun v hv => hv.1
    exact (finite_image_iff hinj).mp (hfin_V.powerset.subset himg)
  refine ⟨hfin_pol.toFinset, ?_⟩
  have hcl := closure_convexHull_extremePoints (polar_isCompact_of_zero_mem_interior h0) (polar_convex P)
  have hclosed : IsClosed (convexHull ℝ (verts (polar P))) := (hfin_pol.isCompact_convexHull ℝ).isClosed
  rw [hclosed.closure_eq] at hcl
  simpa using hcl.symm

/-- Dual face map `G ↦ G* = {y ∈ polar P | ∀ x ∈ G, inner ℝ (x) (y) = 1}` on proper faces of `P`. -/
def dualFace (P G : Set E) : Set E :=
  {y ∈ polar P | ∀ x ∈ G, inner ℝ (x) (y) = 1}

lemma zero_notMem_proper_face {P F : Set E} (h0 : (0 : E) ∈ interior P)
    (hF : F ∈ nonemptyFacesE P) (hne : F ≠ P) : (0 : E) ∉ F := by
  intro h0F
  obtain ⟨l, hF_eq⟩ := hF.2 hF.1
  have h0_max : ∀ y ∈ P, l y ≤ 0 := by
    rw [hF_eq] at h0F
    intro y hy
    simpa [map_zero] using h0F.2 y hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hl0 : l = 0 := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t : ℝ := r / (2 * ‖x‖)
      have ht : 0 < t := by positivity
      have hp : t • x ∈ P := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        have hmul : t * ‖x‖ = r / 2 := by dsimp [t]; field_simp [hnx.ne']
        linarith)
      have hm : (-t) • x ∈ P := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos ht]
        have hmul : t * ‖x‖ = r / 2 := by dsimp [t]; field_simp [hnx.ne']
        linarith)
      have h1 := h0_max _ hp
      have h2 := h0_max _ hm
      rw [map_smul, smul_eq_mul] at h1 h2
      have h3 : l x ≤ 0 := nonpos_of_mul_nonpos_right h1 ht
      have h4 : 0 ≤ l x := by nlinarith
      simp only [ContinuousLinearMap.zero_apply]
      linarith
  apply hne
  rw [hF_eq, hl0]
  ext x
  simp [ContinuousLinearMap.toExposed]

/-- For every proper face `G` of `P`, `dualFace P G` is a proper face of `polar P`. -/
lemma dualFace_mem_proper {P G : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hG : G ∈ nonemptyFacesE P) (hne : G ≠ P) :
    dualFace P G ∈ nonemptyFacesE (polar P) ∧ dualFace P G ≠ polar P := by
  classical
  have hGP := face_isPolytope hP hG
  have hfinG := verts_finite hGP
  have hVG_ne : hfinG.toFinset.Nonempty := by
    have : (verts G).Nonempty := (isPolytope_isCompact hGP).extremePoints_nonempty hG.1
    simpa using this
  -- Obtain a positive exposing functional l for G in P, yielding y₀ ∈ dualFace P G
  obtain ⟨l, hG_eq⟩ := hG.2 hG.1
  obtain ⟨x₀, hx₀G⟩ := hG.1
  have hM_pos : 0 < l x₀ := by
    have h0P : (0 : E) ∈ P := interior_subset h0
    have hle : 0 ≤ l x₀ := by
      rw [hG_eq] at hx₀G
      simpa [map_zero] using hx₀G.2 0 h0P
    have hne0 : l x₀ ≠ 0 := by
      intro h0eq
      apply zero_notMem_proper_face h0 hG hne
      rw [hG_eq] at hx₀G ⊢
      exact ⟨h0P, fun y hy => by rw [map_zero, ← h0eq]; exact hx₀G.2 y hy⟩
    exact lt_of_le_of_ne hle (Ne.symm hne0)
  let y₀ : E := (l x₀)⁻¹ • (InnerProductSpace.toDual ℝ E).symm l
  have hy₀_in : ∀ z : E, inner ℝ (z) (y₀) = l z / l x₀ := by
    intro z; dsimp [y₀]
    rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
  have hy₀_mem : y₀ ∈ dualFace P G := by
    refine ⟨fun z hzP => ?_, fun z hzG => ?_⟩
    · rw [hy₀_in z, div_le_one hM_pos]
      rw [hG_eq] at hx₀G
      exact hx₀G.2 z hzP
    · rw [hy₀_in z, div_eq_one_iff_eq hM_pos.ne']
      rw [hG_eq] at hx₀G hzG
      exact le_antisymm (hx₀G.2 z hzG.1) (hzG.2 x₀ hx₀G.1)
  -- Expose dualFace P G in polar P using the barycenter b of verts G!
  let n : ℝ := (hfinG.toFinset.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hVG_ne.card_pos
  let b : E := n⁻¹ • ∑ v ∈ hfinG.toFinset, v
  have hbG : b ∈ G := by
    rw [← convexHull_verts_eq hGP, mem_convexHull_iff_exists_finset_sum hfinG]
    refine ⟨fun _ => n⁻¹, fun _ _ => by positivity, ?_, ?_⟩
    · simp [n, hn_pos.ne']
    · rw [← Finset.smul_sum]
  have hbP : b ∈ P := hG.2.subset hbG
  have hdual_eq : dualFace P G = {y ∈ polar P | ∀ z ∈ polar P, (innerSL ℝ b) z ≤ (innerSL ℝ b) y} := by
    ext y
    simp only [dualFace, ContinuousLinearMap.toExposed, mem_setOf_eq, innerSL_apply_apply]
    constructor
    · rintro ⟨hyPol, hyG⟩
      refine ⟨hyPol, fun z hzPol => ?_⟩
      rw [hyG b hbG]
      exact hzPol b hbP
    · rintro ⟨hyPol, hmax⟩
      refine ⟨hyPol, fun x hxG => ?_⟩
      have hby : inner ℝ (b) (y) = 1 := by
        have h1 : inner ℝ (b) (y) ≤ 1 := hyPol b hbP
        have h2 : inner ℝ b y₀ ≤ inner ℝ b y := hmax y₀ hy₀_mem.1
        rw [hy₀_mem.2 b hbG] at h2
        linarith
      -- Every vertex v ∈ verts G satisfies inner ℝ (v) (y) = 1 (else average < 1)
      have hv1 : ∀ v ∈ hfinG.toFinset, inner ℝ (v) (y) = 1 := by
        intro v hv
        by_contra hne1
        have hle : inner ℝ (v) (y) ≤ 1 := hyPol v (hG.2.subset (extremePoints_subset (hfinG.mem_toFinset.mp hv)))
        have hlt : inner ℝ (v) (y) < 1 := lt_of_le_of_ne hle hne1
        have hsum_lt : ∑ u ∈ hfinG.toFinset, inner ℝ (u) (y) < ∑ _u ∈ hfinG.toFinset, (1 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro u hu; exact hyPol u (hG.2.subset (extremePoints_subset (hfinG.mem_toFinset.mp hu)))
          · exact ⟨v, hv, hlt⟩
        have hsum_b : ∑ u ∈ hfinG.toFinset, inner ℝ (u) (y) = n := by
          have : inner ℝ (b) (y) = n⁻¹ * ∑ u ∈ hfinG.toFinset, inner ℝ (u) (y) := by
            dsimp [b]; rw [real_inner_smul_left, sum_inner]
          rw [hby] at this
          have := congrArg (n * ·) this
          field_simp [hn_pos.ne'] at this
          linarith
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
        linarith
      rw [← convexHull_verts_eq hGP, mem_convexHull_iff_exists_finset_sum hfinG] at hxG
      obtain ⟨w, _, hw1, hsum⟩ := hxG
      rw [← hsum, sum_inner]
      have : ∑ v ∈ hfinG.toFinset, inner ℝ (w v • v) (y) = ∑ v ∈ hfinG.toFinset, w v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [real_inner_smul_left, hv1 v hv, mul_one]
      rw [this, hw1]
  have hmem : dualFace P G ∈ nonemptyFacesE (polar P) := by
    refine ⟨⟨y₀, hy₀_mem⟩, fun _ => ⟨innerSL ℝ b, hdual_eq⟩⟩
  have hneq : dualFace P G ≠ polar P := by
    intro heq
    have h0pol : (0 : E) ∈ polar P := interior_subset (zero_mem_interior_polar hP)
    rw [← heq] at h0pol
    have := h0pol.2 x₀ hx₀G
    simp at this
  exact ⟨hmem, hneq⟩

/-- Bipolarity of proper faces: `(G*)* = G`. -/
lemma dualFace_dualFace_eq {P G : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hG : G ∈ nonemptyFacesE P) (hne : G ≠ P) :
    dualFace (polar P) (dualFace P G) = G := by
  obtain ⟨l, hG_eq⟩ := hG.2 hG.1
  obtain ⟨x₀, hx₀G⟩ := hG.1
  have hM_pos : 0 < l x₀ := by
    have h0P : (0 : E) ∈ P := interior_subset h0
    have hle : 0 ≤ l x₀ := by
      rw [hG_eq] at hx₀G; simpa [map_zero] using hx₀G.2 0 h0P
    have hne0 : l x₀ ≠ 0 := by
      intro h0eq; apply zero_notMem_proper_face h0 hG hne
      rw [hG_eq] at hx₀G ⊢; exact ⟨h0P, fun y hy => by rw [map_zero, ← h0eq]; exact hx₀G.2 y hy⟩
    exact lt_of_le_of_ne hle (Ne.symm hne0)
  let y₀ : E := (l x₀)⁻¹ • (InnerProductSpace.toDual ℝ E).symm l
  have hy₀_in : ∀ z : E, inner ℝ (z) (y₀) = l z / l x₀ := by
    intro z; dsimp [y₀]
    rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
  have hy₀_mem : y₀ ∈ dualFace P G := by
    refine ⟨fun z hzP => ?_, fun z hzG => ?_⟩
    · rw [hy₀_in z, div_le_one hM_pos]; rw [hG_eq] at hx₀G; exact hx₀G.2 z hzP
    · rw [hy₀_in z, div_eq_one_iff_eq hM_pos.ne']; rw [hG_eq] at hx₀G hzG
      exact le_antisymm (hx₀G.2 z hzG.1) (hzG.2 x₀ hx₀G.1)
  ext x
  simp only [dualFace, polar_polar_eq hP h0, mem_setOf_eq]
  constructor
  · rintro ⟨hxP, hxall⟩
    have h1 : inner ℝ (y₀) (x) = 1 := hxall y₀ hy₀_mem
    rw [real_inner_comm, hy₀_in x, div_eq_one_iff_eq hM_pos.ne'] at h1
    rw [hG_eq] at hx₀G ⊢
    exact ⟨hxP, fun z hz => h1.symm ▸ hx₀G.2 z hz⟩
  · intro hxG
    refine ⟨hG.2.subset hxG, fun y hy => ?_⟩
    rw [real_inner_comm]
    exact hy.2 x hxG

/-- Order-reversing property of `dualFace`. -/
lemma dualFace_subset_iff {P G₁ G₂ : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hG₁ : G₁ ∈ nonemptyFacesE P) (hne₁ : G₁ ≠ P)
    (hG₂ : G₂ ∈ nonemptyFacesE P) (hne₂ : G₂ ≠ P) :
    dualFace P G₂ ⊆ dualFace P G₁ ↔ G₁ ⊆ G₂ := by
  constructor
  · intro hsub x hx1
    rw [← dualFace_dualFace_eq hP h0 hG₂ hne₂]
    refine ⟨(polar_polar_eq hP h0).symm ▸ hG₁.2.subset hx1, fun y hy2 => ?_⟩
    rw [real_inner_comm]
    exact (hsub hy2).2 x hx1
  · intro hsub y ⟨hyPol, hy2⟩
    exact ⟨hyPol, fun x hx1 => hy2 x (hsub hx1)⟩

/-- Exact dimension duality: `faceDim (dualFace P G) + faceDim G + 1 = Module.finrank ℝ E`. -/
lemma faceDim_dualFace {P G : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hG : G ∈ nonemptyFacesE P) (hne : G ≠ P) :
    faceDim (dualFace P G) + faceDim G + 1 = Module.finrank ℝ E := by
  classical
  -- Step 1: vectorSpan (dualFace P G) = (Submodule.span ℝ G)ᗮ
  have hvs_eq : vectorSpan ℝ (dualFace P G) = (Submodule.span ℝ G)ᗮ := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      change y₁ - y₂ ∈ (Submodule.span ℝ G)ᗮ
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro x hxG
        rw [inner_sub_right, hy₁.2 x hxG, hy₂.2 x hxG, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    · -- Use relative interior point y₀ ∈ dualFace P G coming from exposing functional l of G
      obtain ⟨l, hG_eq⟩ := hG.2 hG.1
      obtain ⟨x₀, hx₀G⟩ := hG.1
      have hM_pos : 0 < l x₀ := by
        have h0P : (0 : E) ∈ P := interior_subset h0
        have hle : 0 ≤ l x₀ := by rw [hG_eq] at hx₀G; simpa [map_zero] using hx₀G.2 0 h0P
        have hne0 : l x₀ ≠ 0 := by
          intro h0eq; apply zero_notMem_proper_face h0 hG hne
          rw [hG_eq] at hx₀G ⊢; exact ⟨h0P, fun y hy => by rw [map_zero, ← h0eq]; exact hx₀G.2 y hy⟩
        exact lt_of_le_of_ne hle (Ne.symm hne0)
      let y₀ : E := (l x₀)⁻¹ • (InnerProductSpace.toDual ℝ E).symm l
      have hy₀_in : ∀ z : E, inner ℝ (z) (y₀) = l z / l x₀ := by
        intro z; dsimp [y₀]
        rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
      have hy₀_mem : y₀ ∈ dualFace P G := by
        refine ⟨fun z hzP => ?_, fun z hzG => ?_⟩
        · rw [hy₀_in z, div_le_one hM_pos]; rw [hG_eq] at hx₀G; exact hx₀G.2 z hzP
        · rw [hy₀_in z, div_eq_one_iff_eq hM_pos.ne']; rw [hG_eq] at hx₀G hzG
          exact le_antisymm (hx₀G.2 z hzG.1) (hzG.2 x₀ hx₀G.1)
      intro z hz
      -- On verts P \ G, inner ℝ (v) (y₀) < 1 strictly; pick ε > 0 so y₀ + ε z ∈ polar P
      let S_out : Finset E := ((verts_finite hP).subset (diff_subset : verts P \ G ⊆ verts P)).toFinset
      have h_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ S_out, inner ℝ (v) (y₀) + ε * inner ℝ (v) (z) ≤ 1 := by
        by_cases hne_out : S_out.Nonempty
        · have hgap : ∀ v ∈ S_out, 0 < 1 - inner ℝ (v) (y₀) := by
            intro v hv
            have hv' : v ∈ verts P \ G := by simpa [S_out] using hv
            have hle : inner ℝ (v) (y₀) ≤ 1 := hy₀_mem.1 v (extremePoints_subset hv'.1)
            have hneq : inner ℝ (v) (y₀) ≠ 1 := by
              intro h1; apply hv'.2
              rw [hy₀_in v, div_eq_one_iff_eq hM_pos.ne'] at h1
              rw [hG_eq] at hx₀G ⊢
              exact ⟨extremePoints_subset hv'.1, fun w hw => h1.symm ▸ hx₀G.2 w hw⟩
            linarith [lt_of_le_of_ne hle hneq]
          let g_min := S_out.inf' hne_out (fun v => 1 - inner ℝ (v) (y₀))
          have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne_out).mpr hgap
          let b_max := S_out.sup' hne_out (fun v => |inner ℝ (v) (z)|)
          have hb_nn : 0 ≤ b_max := by
            obtain ⟨v, hv⟩ := hne_out
            exact (abs_nonneg _).trans (Finset.le_sup' (fun v => |inner ℝ (v) (z)|) hv)
          refine ⟨g_min / (b_max + 1), by positivity, fun v hv => ?_⟩
          have hgv : g_min ≤ 1 - inner ℝ (v) (y₀) := Finset.inf'_le (fun v => 1 - inner ℝ (v) (y₀)) hv
          have hbv : inner ℝ (v) (z) ≤ b_max := (le_abs_self _).trans (Finset.le_sup' (fun v => |inner ℝ (v) (z)|) hv)
          have hden : 0 < b_max + 1 := by linarith
          have h1 : g_min / (b_max + 1) * inner ℝ (v) (z) ≤ g_min := by
            calc g_min / (b_max + 1) * inner ℝ (v) (z)
                ≤ g_min / (b_max + 1) * b_max := mul_le_mul_of_nonneg_left hbv (by positivity)
              _ ≤ g_min / (b_max + 1) * (b_max + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = g_min := div_mul_cancel₀ _ hden.ne'
          linarith
        · exact ⟨1, zero_lt_one, fun v hv => absurd ⟨v, hv⟩ hne_out⟩
      obtain ⟨ε, hε, hε_out⟩ := h_eps
      have hz_orth_G : ∀ x ∈ G, inner ℝ x z = 0 := fun x hxG => hz x (Submodule.subset_span hxG)
      have hy1_mem : y₀ + ε • z ∈ dualFace P G := by
        refine ⟨fun x hxP => ?_, fun x hxG => ?_⟩
        · rw [← convexHull_verts_eq hP] at hxP
          have hverts_le : ∀ v ∈ verts P, inner ℝ v (y₀ + ε • z) ≤ 1 := by
            intro v hv
            have hadd : inner ℝ v (y₀ + ε • z) = inner ℝ v y₀ + ε * inner ℝ v z := by
              rw [inner_add_right v y₀ (ε • z), real_inner_smul_right v z ε]
            rw [hadd]
            by_cases hvG : v ∈ G
            · rw [hy₀_mem.2 v hvG, hz_orth_G v hvG, mul_zero, add_zero]
            · exact hε_out v (by simpa [S_out] using ⟨hv, hvG⟩)
          have hconv : Convex ℝ {x : E | inner ℝ x (y₀ + ε • z) ≤ 1} := by
            intro a ha b hb u v hu hv huv
            change inner ℝ (u • a + v • b) (y₀ + ε • z) ≤ 1
            change inner ℝ a (y₀ + ε • z) ≤ 1 at ha
            change inner ℝ b (y₀ + ε • z) ≤ 1 at hb
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            nlinarith
          exact convexHull_min hverts_le hconv hxP
        · have hadd : inner ℝ x (y₀ + ε • z) = inner ℝ x y₀ + ε * inner ℝ x z := by
            rw [inner_add_right x y₀ (ε • z), real_inner_smul_right x z ε]
          rw [hadd, hy₀_mem.2 x hxG, hz_orth_G x hxG, mul_zero, add_zero]
      have hdiff : (y₀ + ε • z) - y₀ ∈ vectorSpan ℝ (dualFace P G) :=
        vsub_mem_vectorSpan ℝ hy1_mem hy₀_mem
      rw [add_sub_cancel_left] at hdiff
      have := (vectorSpan ℝ (dualFace P G)).smul_mem ε⁻¹ hdiff
      rwa [inv_smul_smul₀ hε.ne'] at this
  -- Step 2: finrank (span G) = faceDim G + 1 because 0 ∉ affineSpan G
  obtain ⟨x₀, hx₀G⟩ := hG.1
  have hspan_eq : Submodule.span ℝ G = vectorSpan ℝ G ⊔ Submodule.span ℝ {x₀} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hxG
      have h1 : x - x₀ ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hxG hx₀G
      have h2 : x₀ ∈ Submodule.span ℝ {x₀} := Submodule.subset_span (mem_singleton x₀)
      have h3 : (x - x₀) + x₀ ∈ vectorSpan ℝ G ⊔ Submodule.span ℝ {x₀} :=
        Submodule.add_mem_sup h1 h2
      simpa using h3
    · refine sup_le ?_ (Submodule.span_mono (singleton_subset_iff.mpr hx₀G))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hx₀_notMem : x₀ ∉ vectorSpan ℝ G := by
    intro hmem
    -- If x₀ ∈ vectorSpan G, then for any y ∈ dualFace P G, inner ℝ (x₀) (y) = 0 since y is constant on G
    -- Wait: inner ℝ (x₀) (y) = 1, contradiction!
    obtain ⟨y, hy⟩ := (dualFace_mem_proper hP h0 hG hne).1.1
    have horth : ∀ w ∈ vectorSpan ℝ G, inner ℝ (w) (y) = 0 := by
      intro w hw
      rw [vectorSpan_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        change inner ℝ (a - b) y = 0
        rw [inner_sub_left, hy.2 a ha, hy.2 b hb, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    have h0eq := horth x₀ hmem
    have h1eq := hy.2 x₀ hx₀G
    linarith
  have hx₀_ne : x₀ ≠ 0 := fun h => zero_notMem_proper_face h0 hG hne (h ▸ hx₀G)
  have hdisj : Disjoint (vectorSpan ℝ G) (Submodule.span ℝ {x₀}) := by
    rw [Submodule.disjoint_span_singleton' hx₀_ne]
    exact hx₀_notMem
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ G) = faceDim G + 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ G) (Submodule.span ℝ {x₀})
    have hinf : vectorSpan ℝ G ⊓ Submodule.span ℝ {x₀} = ⊥ := disjoint_iff.mp hdisj
    have h1 : Module.finrank ℝ (Submodule.span ℝ {x₀}) = 1 := finrank_span_singleton hx₀_ne
    have h0' : Module.finrank ℝ ↥(vectorSpan ℝ G ⊓ Submodule.span ℝ {x₀}) = 0 := by
      rw [hinf]; exact finrank_bot ℝ E
    rw [hspan_eq]
    unfold faceDim
    omega
  have horth_dim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ G)
  unfold faceDim at hfin_span ⊢
  rw [hvs_eq]
  omega

/-- Polar duality reverses the `f`-vector: `f_k(P°) = f_{d-1-k}(P)`. -/
lemma fNum_polar {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    {k : ℕ} (hk : k < Module.finrank ℝ E) :
    fNum (polar P) k = fNum P (Module.finrank ℝ E - 1 - k) := by
  have hPol : IsPolytope (polar P) := polar_isPolytope hP h0
  have h0Pol : (0 : E) ∈ interior (polar P) := zero_mem_interior_polar hP
  have hbij : BijOn (dualFace P)
      {G ∈ nonemptyFacesE P | faceDim G = Module.finrank ℝ E - 1 - k}
      {H ∈ nonemptyFacesE (polar P) | faceDim H = k} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro G ⟨hG, hdim⟩
      have hne : G ≠ P := by
        intro heq; rw [heq, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hdim; omega
      have hd := dualFace_mem_proper hP h0 hG hne
      have hdim_d := faceDim_dualFace hP h0 hG hne
      exact ⟨hd.1, by omega⟩
    · rintro G₁ ⟨hG₁, hdim₁⟩ G₂ ⟨hG₂, hdim₂⟩ heq
      have hne₁ : G₁ ≠ P := by
        intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hdim₁; omega
      have hne₂ : G₂ ≠ P := by
        intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hdim₂; omega
      rw [← dualFace_dualFace_eq hP h0 hG₁ hne₁, ← dualFace_dualFace_eq hP h0 hG₂ hne₂, heq]
    · rintro H ⟨hH, hdim⟩
      have hne : H ≠ polar P := by
        intro heq; rw [heq, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩] at hdim; omega
      have hd := dualFace_mem_proper hPol h0Pol hH hne
      rw [polar_polar_eq hP h0] at hd
      have hdim_d := faceDim_dualFace hPol h0Pol hH hne
      refine ⟨dualFace (polar P) H, ⟨hd.1, by omega⟩, ?_⟩
      have := dualFace_dualFace_eq hPol h0Pol hH hne
      rwa [polar_polar_eq hP h0] at this
  exact hbij.ncard_eq.symm

/-- Polar polytope has the exact same total number of nonempty exposed faces. -/
lemma ncard_nonemptyFacesE_polar {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    (nonemptyFacesE (polar P)).ncard = (nonemptyFacesE P).ncard := by
  have hPol : IsPolytope (polar P) := polar_isPolytope hP h0
  have h0Pol : (0 : E) ∈ interior (polar P) := zero_mem_interior_polar hP
  rw [ncard_nonemptyFacesE_eq_one_add_sum hPol ⟨0, h0Pol⟩,
      ncard_nonemptyFacesE_eq_one_add_sum hP ⟨0, h0⟩]
  congr 1
  rw [← Finset.sum_range_reflect (f := fun k => fNum P k)]
  apply Finset.sum_congr rfl
  intro k hk
  exact fNum_polar hP h0 (Finset.mem_range.mp hk)

/-- Every 1-dimensional face (edge) of a polytope has exactly 2 vertices. -/
lemma card_verts_edge {P e : Set E} (hP : IsPolytope P) (he : e ∈ nonemptyFacesE P)
    (hdim : faceDim e = 1) : (verts e).ncard = 2 := by
  have heP := face_isPolytope hP he
  have hfin := verts_finite heP
  obtain ⟨v₀, hv₀⟩ := (isPolytope_isCompact heP).extremePoints_nonempty he.1
  -- Pick a unit vector u spanning vectorSpan ℝ e
  have hne_bot : vectorSpan ℝ e ≠ ⊥ := by
    intro hbot; rw [faceDim, hbot, finrank_bot] at hdim; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_u : vectorSpan ℝ e = Submodule.span ℝ {u} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu_mem
    · rw [finrank_span_singleton hu_ne, ← hdim]; rfl
  -- Coordinate function t(x) = inner ℝ (x - v₀) (u) / ‖u‖²
  let coord : E → ℝ := fun x => inner ℝ (x - v₀) (u) / ‖u‖ ^ 2
  have hcoord_eq : ∀ x ∈ e, x = v₀ + coord x • u := by
    intro x hx
    have hmem : x - v₀ ∈ Submodule.span ℝ {u} := hspan_u ▸ vsub_mem_vectorSpan ℝ hx (extremePoints_subset hv₀)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hcr : coord x = r := by
      dsimp [coord]; rw [← hr, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ r (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
    rw [hcr, hr]; abel
  -- Compactness of e gives min and max of coord on e, attained at extreme points v_min, v_max
  have hcomp := isPolytope_isCompact heP
  have hcont : ContinuousOn coord e :=
    (((continuous_id.sub continuous_const).inner continuous_const).div_const _).continuousOn
  obtain ⟨a, hae, hamin⟩ := hcomp.exists_isMinOn he.1 hcont
  obtain ⟨b, hbe, hbmax⟩ := hcomp.exists_isMaxOn he.1 hcont
  have hab_lt : coord a < coord b := by
    by_contra hge
    push_neg at hge
    have hconst : ∀ x ∈ e, x = v₀ + coord a • u := by
      intro x hx
      have h1 := hamin hx
      have h2 := hbmax hx
      have h3 : coord x = coord a := le_antisymm (h2.trans hge) h1
      rw [hcoord_eq x hx, h3]
    have h0 : faceDim e = 0 := by
      unfold faceDim
      rw [Submodule.finrank_eq_zero, eq_bot_iff]
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change x - y = 0
      rw [hconst x hx, hconst y hy, sub_self]
    omega
  -- Prove verts e = {a, b}
  have he_seg : e = segment ℝ a b := by
    apply Subset.antisymm
    · intro x hx
      have h1 := hamin hx
      have h2 := hbmax hx
      let t : ℝ := (coord x - coord a) / (coord b - coord a)
      have hden : 0 < coord b - coord a := sub_pos.mpr hab_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right h2 _)
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      rw [hcoord_eq a hae, hcoord_eq b hbe, hcoord_eq x hx]
      have hcomb : (1 - t) * coord a + t * coord b = coord x := by
        dsimp [t]; field_simp [hden.ne']; ring
      calc (1 - t) • (v₀ + coord a • u) + t • (v₀ + coord b • u)
          = ((1 - t) + t) • v₀ + ((1 - t) * coord a + t * coord b) • u := by module
        _ = v₀ + coord x • u := by rw [sub_add_cancel, one_smul, hcomb]
    · exact (isPolytope_convex heP).segment_subset hae hbe
  have hverts_ab : verts e = {a, b} := by
    ext x
    simp only [verts, he_seg, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx.1
      by_cases hs0 : s = 0
      · right; rw [hs0, zero_smul, zero_add, show t = 1 by linarith, one_smul]
      · by_cases ht0 : t = 0
        · left; rw [ht0, zero_smul, add_zero, show s = 1 by linarith, one_smul]
        · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
          have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          have hmem : s • a + t • b ∈ openSegment ℝ a b := ⟨s, t, hspos, htpos, hst, rfl⟩
          have hab := hx.2 (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hmem
          left; exact hab.symm
    · rintro (hx | hx)
      · rw [hx]
        refine ⟨left_mem_segment ℝ a b, fun x₁ hx₁ x₂ hx₂ hopen => ?_⟩
        obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hopen
        have h1 : coord a ≤ coord x₁ := hamin (he_seg.symm ▸ hx₁)
        have h2 : coord a ≤ coord x₂ := hamin (he_seg.symm ▸ hx₂)
        have hlin : coord (s • x₁ + t • x₂) = s * coord x₁ + t * coord x₂ := by
          dsimp [coord]
          have : s • x₁ + t • x₂ - v₀ = s • (x₁ - v₀) + t • (x₂ - v₀) := by
            calc s • x₁ + t • x₂ - v₀ = s • x₁ + t • x₂ - (s + t) • v₀ := by rw [hst, one_smul]
              _ = s • (x₁ - v₀) + t • (x₂ - v₀) := by module
          rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          ring
        rw [hcomb] at hlin
        have hca : coord a = s * coord a + t * coord a := by rw [← add_mul, hst, one_mul]
        have h1eq : coord x₁ = coord a := by nlinarith
        rw [hcoord_eq x₁ (he_seg.symm ▸ hx₁), h1eq, ← hcoord_eq a hae]
      · rw [hx]
        refine ⟨right_mem_segment ℝ a b, fun x₁ hx₁ x₂ hx₂ hopen => ?_⟩
        obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hopen
        have h1 : coord x₁ ≤ coord b := hbmax (he_seg.symm ▸ hx₁)
        have h2 : coord x₂ ≤ coord b := hbmax (he_seg.symm ▸ hx₂)
        have hlin : coord (s • x₁ + t • x₂) = s * coord x₁ + t * coord x₂ := by
          dsimp [coord]
          have : s • x₁ + t • x₂ - v₀ = s • (x₁ - v₀) + t • (x₂ - v₀) := by
            calc s • x₁ + t • x₂ - v₀ = s • x₁ + t • x₂ - (s + t) • v₀ := by rw [hst, one_smul]
              _ = s • (x₁ - v₀) + t • (x₂ - v₀) := by module
          rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          ring
        rw [hcomb] at hlin
        have hcb : coord b = s * coord b + t * coord b := by rw [← add_mul, hst, one_mul]
        have h1eq : coord x₁ = coord b := by nlinarith
        rw [hcoord_eq x₁ (he_seg.symm ▸ hx₁), h1eq, ← hcoord_eq b hbe]
  rw [hverts_ab, Set.ncard_pair (fun h => hab_lt.ne (congrArg coord h))]

/-- Diamond property for ridges: in a `d`-polytope (`d ≥ 2`), every `(d-2)`-face lies in
EXACTLY 2 facets (`(d-1)`-faces). Immediate from `card_verts_edge` via polar duality! -/
lemma card_facets_containing_ridge {P R : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : 2 ≤ Module.finrank ℝ E)
    (hR : R ∈ nonemptyFacesE P) (hdim : faceDim R = Module.finrank ℝ E - 2) :
    {F ∈ nonemptyFacesE P | faceDim F = Module.finrank ℝ E - 1 ∧ R ⊆ F}.ncard = 2 := by
  have hPol := polar_isPolytope hP h0
  have h0Pol := zero_mem_interior_polar hP
  have hR_ne : R ≠ P := by
    intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hdim; omega
  have hRstar := dualFace_mem_proper hP h0 hR hR_ne
  have hRstar_dim : faceDim (dualFace P R) = 1 := by
    have := faceDim_dualFace hP h0 hR hR_ne; omega
  have hcard2 := card_verts_edge hPol hRstar.1 hRstar_dim
  -- Bijection between {F facet | R ⊆ F} and verts (dualFace P R)
  have hbij : BijOn (fun y : E => dualFace (polar P) {y})
      (verts (dualFace P R))
      {F ∈ nonemptyFacesE P | faceDim F = Module.finrank ℝ E - 1 ∧ R ⊆ F} := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hy_pol : y ∈ verts (polar P) := ((verts_of_face hRstar.1) ▸ hy).1
      have hsing : ({y} : Set E) ∈ nonemptyFacesE (polar P) :=
        ⟨singleton_nonempty y, isExposed_singleton_of_mem_verts hPol hy_pol⟩
      have hsing_ne : ({y} : Set E) ≠ polar P := by
        intro heq
        have h0_sing : (0 : E) ∈ ({y} : Set E) := heq ▸ interior_subset h0Pol
        have hy0 : y = 0 := (mem_singleton_iff.mp h0_sing).symm
        exact zero_notMem_proper_face h0Pol hRstar.1 hRstar.2 (hy0 ▸ extremePoints_subset hy)
      have hdual := dualFace_mem_proper hPol h0Pol hsing hsing_ne
      rw [polar_polar_eq hP h0] at hdual
      have hdim_d := faceDim_dualFace hPol h0Pol hsing hsing_ne
      have hdim0 : faceDim ({y} : Set E) = 0 := by simp [faceDim]
      have hRsub : R ⊆ dualFace (polar P) {y} := by
        have hsub : ({y} : Set E) ⊆ dualFace P R := singleton_subset_iff.mpr (extremePoints_subset hy)
        have hiff := (dualFace_subset_iff hPol h0Pol hsing hsing_ne hRstar.1 hRstar.2).mpr hsub
        have heqR := dualFace_dualFace_eq hP h0 hR hR_ne
        rwa [heqR] at hiff
      dsimp only
      exact ⟨hdual.1, by omega, hRsub⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have hsing₁ : ({y₁} : Set E) ∈ nonemptyFacesE (polar P) :=
        ⟨singleton_nonempty y₁, isExposed_singleton_of_mem_verts hPol ((verts_of_face hRstar.1) ▸ hy₁).1⟩
      have hsing₂ : ({y₂} : Set E) ∈ nonemptyFacesE (polar P) :=
        ⟨singleton_nonempty y₂, isExposed_singleton_of_mem_verts hPol ((verts_of_face hRstar.1) ▸ hy₂).1⟩
      have hne₁ : ({y₁} : Set E) ≠ polar P := by
        intro h; exact zero_notMem_proper_face h0Pol hRstar.1 hRstar.2
          ((mem_singleton_iff.mp (h ▸ interior_subset h0Pol)).symm ▸ extremePoints_subset hy₁)
      have hne₂ : ({y₂} : Set E) ≠ polar P := by
        intro h; exact zero_notMem_proper_face h0Pol hRstar.1 hRstar.2
          ((mem_singleton_iff.mp (h ▸ interior_subset h0Pol)).symm ▸ extremePoints_subset hy₂)
      have h1 := dualFace_dualFace_eq hPol h0Pol hsing₁ hne₁
      have h2 := dualFace_dualFace_eq hPol h0Pol hsing₂ hne₂
      rw [polar_polar_eq hP h0] at h1 h2
      dsimp only at heq
      have hseq : ({y₁} : Set E) = {y₂} := by rw [← h1, ← h2, heq]
      exact singleton_eq_singleton_iff.mp hseq
    · rintro F ⟨hF, hFdim, hRF⟩
      have hF_ne : F ≠ P := by
        intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hFdim; omega
      have hFstar := dualFace_mem_proper hP h0 hF hF_ne
      have hFstar_dim : faceDim (dualFace P F) = 0 := by
        have := faceDim_dualFace hP h0 hF hF_ne; omega
      obtain ⟨y, hy_pol, hy_eq⟩ := (faceDim_eq_zero_iff hPol hFstar.1).mp hFstar_dim
      have hsub : dualFace P F ⊆ dualFace P R :=
        (dualFace_subset_iff hP h0 hR hR_ne hF hF_ne).mpr hRF
      have hy_Rstar : y ∈ verts (dualFace P R) := by
        rw [verts_of_face hRstar.1]
        exact ⟨hy_pol, hsub (hy_eq ▸ mem_singleton y)⟩
      refine ⟨y, hy_Rstar, ?_⟩
      dsimp only
      rw [← hy_eq]
      exact dualFace_dualFace_eq hP h0 hF hF_ne
  rw [← hbij.ncard_eq, hcard2]

end Section2_PolarDuality

/-! ## Section 3: Euler–Poincaré Formula for All Convex Polytopes -/
section Section3_EulerFormula

open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On any finite set `S ⊆ E`, there exists a continuous linear functional `c` injective on `S`. -/
lemma exists_injOn_functional (S : Finset E) :
    ∃ c : StrongDual ℝ E, InjOn c (S : Set E) := by
  classical
  let e := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  -- For each pair (u, v) with u ≠ v, build nonzero polynomial ∑ i, (e.repr (u - v) i) * X^i
  let polyOf : E × E → Polynomial ℝ := fun p =>
    ∑ i : Fin d, Polynomial.C (e.repr (p.1 - p.2) i) * Polynomial.X ^ (i : ℕ)
  have hpoly_ne : ∀ p ∈ pairs, polyOf p ≠ 0 := by
    intro p hp h0
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    have hrepr : e.repr (p.1 - p.2) ≠ 0 := fun h => hne (e.repr.injective (by simpa using h))
    obtain ⟨i, hi⟩ : ∃ i : Fin d, e.repr (p.1 - p.2) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hrepr
      ext i
      exact hall i
    have hcoeff : (polyOf p).coeff (i : ℕ) = e.repr (p.1 - p.2) i := by
      dsimp [polyOf]
      rw [Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hji
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Fin.val_ne_of_ne hji.symm), mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hi hcoeff.symm
  let bigPoly : Polynomial ℝ := ∏ p ∈ pairs, polyOf p
  have hbig_ne : bigPoly ≠ 0 := Finset.prod_ne_zero_iff.mpr hpoly_ne
  -- Pick a real number t avoiding all roots of bigPoly
  have hfin_roots : {t : ℝ | bigPoly.eval t = 0}.Finite := by
    have hsub : {t : ℝ | bigPoly.eval t = 0} ⊆ (bigPoly.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hbig_ne]
      exact ht
    exact bigPoly.roots.toFinset.finite_toSet.subset hsub
  obtain ⟨t, ht⟩ : ∃ t : ℝ, bigPoly.eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) = {t : ℝ | bigPoly.eval t = 0} := by
      ext t; simp [hall t]
    exact Set.infinite_univ (huniv ▸ hfin_roots)
  -- Define linear functional c(x) = ∑ i, t^i * e.repr x i
  let cLin : E →ₗ[ℝ] ℝ :=
    ∑ i : Fin d, (t ^ (i : ℕ)) • ((Finsupp.lapply (R := ℝ) i).comp e.repr.toLinearMap)
  let c : StrongDual ℝ E := cLin.toContinuousLinearMap
  refine ⟨c, fun u hu v hv huv => ?_⟩
  by_contra hne
  have hpmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩
  have heval0 : (polyOf (u, v)).eval t = 0 := by
    dsimp [polyOf]
    rw [Polynomial.eval_finset_sum]
    have hdiff : c (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hcalc : c (u - v) = ∑ i : Fin d, e.repr (u - v) i * t ^ (i : ℕ) := by
      change cLin (u - v) = _
      dsimp [cLin]
      rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    rw [hcalc] at hdiff
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hdiff
  have hbig0 : bigPoly.eval t = 0 := by
    dsimp [bigPoly]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpmem heval0
  exact ht hbig0

/-- Helper: intersection of a finite nonempty family of exposed faces, if nonempty, is exposed. -/
lemma sInter_finset_mem_nonemptyFacesE {P : Set E} (fs : Finset (Set E)) (hfs : fs.Nonempty)
    (hmem : ∀ F ∈ fs, F ∈ nonemptyFacesE P) (hne : (⋂ F ∈ fs, F).Nonempty) :
    (⋂ F ∈ fs, F) ∈ nonemptyFacesE P := by
  classical
  induction hfs using Finset.Nonempty.cons_induction with
  | singleton F =>
    simpa using hmem F (Finset.mem_singleton_self F)
  | cons F s hFs hs ih =>
    have heq : (⋂ G ∈ Finset.cons F s hFs, G) = F ∩ ⋂ G ∈ s, G := by
      ext x; simp
    rw [heq] at hne ⊢
    have hF : F ∈ nonemptyFacesE P := hmem F (Finset.mem_cons_self F s)
    have hs_ne : (⋂ G ∈ s, G).Nonempty := hne.mono inter_subset_right
    have hs_face : (⋂ G ∈ s, G) ∈ nonemptyFacesE P :=
      ih (fun G hG => hmem G (Finset.mem_cons_of_mem hG)) hs_ne
    exact inter_mem_nonemptyFacesE hF hs_face hne

/-- Relative interior property for the barycenter of vertices of a polytope `G`:
every point `w ∈ G` has `b - δ • (w - b) ∈ G` for some `δ > 0`, and any face `F` of `G`
containing `b` equals `G`. -/
lemma barycenter_notMem_proper_face {P G : Set E} (hP : IsPolytope P) (hG : G ∈ nonemptyFacesE P) :
    ∃ b ∈ G, (∀ F ∈ nonemptyFacesE P, F ⊆ G → b ∈ F → F = G) ∧
      (∀ w ∈ G, ∃ δ : ℝ, 0 < δ ∧ b + δ • (b - w) ∈ G) := by
  classical
  obtain ⟨x₀, GW, hx₀G, hGW_poly, h0_int, hG_img, hbij, _⟩ := face_embed_subspace hP hG
  refine ⟨x₀, hx₀G, ?_, ?_⟩
  · intro F hF hFG hx₀F
    obtain ⟨FW, hFW, hFW_eq⟩ := hbij.surjOn ⟨hF, hFG⟩
    have h0FW : (0 : vectorSpan ℝ G) ∈ FW := by
      have : x₀ + ((0 : vectorSpan ℝ G) : E) ∈ F := by simpa using hx₀F
      rw [← hFW_eq] at this
      rcases this with ⟨w, hw, heq⟩
      have hw0 : w = 0 := Subtype.ext (by
        have h := add_left_cancel heq
        simpa using h)
      rwa [← hw0]
    have hFW_eq_GW : FW = GW := by
      by_contra hne
      exact zero_notMem_proper_face h0_int hFW hne h0FW
    dsimp only at hFW_eq; rw [← hFW_eq, hFW_eq_GW, ← hG_img]
  · intro w hwG
    rw [hG_img] at hwG
    obtain ⟨u, huGW, rfl⟩ := hwG
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    by_cases hu0 : u = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [hu0]; simpa using hx₀G
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let δ : ℝ := r / (2 * ‖u‖)
      have hδ : 0 < δ := by positivity
      refine ⟨δ, hδ, ?_⟩
      have hmem : (-δ) • u ∈ GW := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
        have hmul : δ * ‖u‖ = r / 2 := by
          dsimp [δ]; rw [div_mul_eq_mul_div]
          have hne2 : (2 : ℝ) * ‖(u : E)‖ ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hnu.ne')
          rw [div_eq_div_iff hne2 two_ne_zero]; ring
        linarith
      have hpt : x₀ + δ • (x₀ - (x₀ + (u : E))) ∈ (fun w : vectorSpan ℝ G => x₀ + (w : E)) '' GW := by
        refine ⟨(-δ) • u, hmem, ?_⟩
        change x₀ + ((-δ) • (u : E)) = x₀ + δ • (x₀ - (x₀ + (u : E)))
        module
      exact hG_img.ge hpt

/-- Vertex figure slice of a `(d + 1)`-polytope `P` at a vertex `v ∈ verts P`:
constructs an exposing functional `l` of `{v}`, a threshold `ε > 0`, base point `p₀ ∈ Hv`,
and a `d`-polytope `PvW ⊆ W = ker l` with `(interior PvW).Nonempty`, such that
`F ↦ {w : W | p₀ + w ∈ F}` is a bijection from `{F ∈ nonemptyFacesE P | v ∈ F ∧ F ≠ {v}}`
onto `nonemptyFacesE PvW` with `faceDim G + 1 = faceDim F`, and every vertex of `PvW` lies on
a ray from `v` through some `u ∈ verts P \ {v}`. -/
lemma vertex_figure_data {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    {v : E} (hv : v ∈ verts P) (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ (l : StrongDual ℝ E) (ε : ℝ) (p₀ : E) (PvW : Set (LinearMap.ker l.toLinearMap)),
      0 < ε ∧
      l ≠ 0 ∧
      Module.finrank ℝ (LinearMap.ker l.toLinearMap) + 1 = Module.finrank ℝ E ∧
      (∀ u ∈ verts P, u ≠ v → l u + ε < l v) ∧
      l p₀ = l v - ε ∧
      IsPolytope PvW ∧
      (interior PvW).Nonempty ∧
      (∀ w : LinearMap.ker l.toLinearMap, w ∈ PvW ↔ p₀ + (w : E) ∈ P) ∧
      (∀ q ∈ verts PvW, ∃ u ∈ verts P, u ≠ v ∧
        p₀ + (q : E) = v + (ε / (l v - l u)) • (u - v)) ∧
      (∀ u ∈ verts P, u ≠ v →
        ∃ w ∈ PvW, p₀ + (w : E) = v + (ε / (l v - l u)) • (u - v)) ∧
      BijOn (fun F : Set E => {w : LinearMap.ker l.toLinearMap | p₀ + (w : E) ∈ F})
        {F ∈ nonemptyFacesE P | v ∈ F ∧ F ≠ {v}} (nonemptyFacesE PvW) ∧
      (∀ F ∈ nonemptyFacesE P, v ∈ F → F ≠ {v} →
        faceDim ({w : LinearMap.ker l.toLinearMap | p₀ + (w : E) ∈ F}) + 1 = faceDim F) := by
  classical
  have hsing : ({v} : Set E) ∈ nonemptyFacesE P :=
    ⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv⟩
  obtain ⟨l, hsing_eq⟩ := hsing.2 hsing.1
  have hl_max : ∀ y ∈ P, l y ≤ l v := by
    have hv' : v ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hsing_eq ▸ mem_singleton v
    exact hv'.2
  have hl_lt : ∀ y ∈ P, y ≠ v → l y < l v := by
    intro y hy hne
    have hle := hl_max y hy
    have hneq : l y ≠ l v := by
      intro heq
      have hy' : y ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := ⟨hy, fun z hz => heq.symm ▸ hl_max z hz⟩
      exact hne (mem_singleton_iff.mp (hsing_eq ▸ hy'))
    exact lt_of_le_of_ne hle hneq
  -- Since finrank ≥ 1 and interior P is nonempty, P ≠ {v} so l ≠ 0 and verts P \ {v} is nonempty
  obtain ⟨x₀, hx₀_int⟩ := hint
  have hx₀P : x₀ ∈ P := interior_subset hx₀_int
  have hP_ne_sing : P ≠ {v} := by
    intro h
    have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨x₀, hx₀_int⟩
    rw [h] at hdim
    have h0 : faceDim ({v} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
    omega
  have hx₀_ne : x₀ ≠ v := by
    intro rfl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    have hne_sub : ∃ u : E, u ≠ 0 := by
      by_contra h
      push Not at h
      have : Subsingleton E := ⟨fun a b => by rw [h a, h b]⟩
      have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨u, hu⟩ := hne_sub
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let t := r / (2 * ‖u‖)
    have ht : 0 < t := by positivity
    have hp : x₀ + t • u ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖u‖ = r / 2 := by dsimp [t]; field_simp [hnu.ne']
      linarith)
    have hm : x₀ + (-t) • u ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
      have : t * ‖u‖ = r / 2 := by dsimp [t]; field_simp [hnu.ne']
      linarith)
    have h1 := hl_lt _ hp (by intro h; exact smul_ne_zero ht.ne' hu (by simpa using h))
    have h2 := hl_lt _ hm (by intro h; exact smul_ne_zero (neg_ne_zero.mpr ht.ne') hu (by simpa using h))
    rw [map_add, map_smul, smul_eq_mul] at h1 h2
    linarith
  have hl_x₀_lt : l x₀ < l v := hl_lt x₀ hx₀P hx₀_ne
  have hl_ne0 : l ≠ 0 := by
    intro h0; rw [h0] at hl_x₀_lt; simp at hl_x₀_lt
  have hker_dim : Module.finrank ℝ (LinearMap.ker l.toLinearMap) + 1 = Module.finrank ℝ E := by
    have hr := LinearMap.finrank_range_add_finrank_ker l.toLinearMap
    have hrg : Module.finrank ℝ (LinearMap.range l.toLinearMap) = 1 := by
      have htop : LinearMap.range l.toLinearMap = ⊤ := by
        rw [eq_top_iff]
        intro r _
        have hne : l (x₀ - v) ≠ 0 := by rw [map_sub]; linarith
        refine ⟨(r / l (x₀ - v)) • (x₀ - v), ?_⟩
        change l ((r / l (x₀ - v)) • (x₀ - v)) = r
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hne]
      rw [htop, finrank_top, Module.finrank_self ℝ]
    omega
  -- Nonempty set S_other = verts P \ {v}
  let S_other : Finset E := ((verts_finite hP).subset (Set.sdiff_subset : verts P \ {v} ⊆ verts P)).toFinset
  have hS_ne : S_other.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : verts P ⊆ {v} := by
      intro u hu
      by_contra hne
      have : u ∈ S_other := by simpa [S_other] using ⟨hu, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty u this
    have hPsub : P ⊆ {v} := by
      rw [← convexHull_verts_eq hP]
      exact (convexHull_mono hsub).trans (by rw [convexHull_singleton])
    exact hx₀_ne (mem_singleton_iff.mp (hPsub hx₀P))
  let gap_v : ℝ := S_other.inf' hS_ne (fun u => l v - l u)
  have hgap_pos : 0 < gap_v := by
    rw [Finset.lt_inf'_iff hS_ne]
    intro u hu
    have hu' : u ∈ verts P ∧ u ≠ v := by simpa [S_other] using hu
    linarith [hl_lt u (extremePoints_subset hu'.1) hu'.2]
  let ε : ℝ := min (gap_v / 2) ((l v - l x₀) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_verts : ∀ u ∈ verts P, u ≠ v → l u + ε < l v := by
    intro u hu hne
    have huS : u ∈ S_other := by simpa [S_other] using ⟨hu, hne⟩
    have h1 : gap_v ≤ l v - l u := Finset.inf'_le (fun u => l v - l u) huS
    have h2 : ε ≤ gap_v / 2 := min_le_left _ _
    linarith
  have hε_lt_x₀ : ε < l v - l x₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Pick base point p₀ on ray from v to x₀ at level l v - ε
  let t₀ : ℝ := ε / (l v - l x₀)
  have ht₀_pos : 0 < t₀ := div_pos hε_pos (by linarith)
  have ht₀_lt1 : t₀ < 1 := (div_lt_one (by linarith)).mpr hε_lt_x₀
  let p₀ : E := v + t₀ • (x₀ - v)
  have hp₀_l : l p₀ = l v - ε := by
    dsimp [p₀, t₀]
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    have hne : l v - l x₀ ≠ 0 := by linarith
    have : ε / (l v - l x₀) * (l x₀ - l v) = -ε := by field_simp [hne]; ring
    linarith
  let W := LinearMap.ker l.toLinearMap
  let PvW : Set W := {w : W | p₀ + (w : E) ∈ P}
  -- Ray map for u ∈ S_other
  let rayPt : E → E := fun u => v + (ε / (l v - l u)) • (u - v)
  have hray_l : ∀ u ∈ S_other, l (rayPt u) = l v - ε := by
    intro u hu
    have hu' : u ∈ verts P ∧ u ≠ v := by simpa [S_other] using hu
    have hpos : 0 < l v - l u := by linarith [hε_lt_verts u hu'.1 hu'.2]
    dsimp [rayPt]
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    have : ε / (l v - l u) * (l u - l v) = -ε := by field_simp [hpos.ne']; ring
    linarith
  have hray_W : ∀ u ∈ S_other, rayPt u - p₀ ∈ W := by
    intro u hu
    change l (rayPt u - p₀) = 0
    rw [map_sub, hray_l u hu, hp₀_l, sub_self]
  let rayW : {u // u ∈ S_other} → W := fun u => ⟨rayPt u.1 - p₀, hray_W u.1 u.2⟩
  -- Prove PvW = convexHull ℝ (range rayW)
  have hPvW_eq : PvW = convexHull ℝ (Set.range rayW) := by
    apply Set.Subset.antisymm
    · intro w hw
      have hwP : p₀ + (w : E) ∈ P := hw
      have hwl : l (p₀ + (w : E)) = l v - ε := by
        have hlw : l (w : E) = 0 := w.2
        rw [map_add, hp₀_l, hlw, add_zero]
      have hfin := verts_finite hP
      rw [← convexHull_verts_eq hP, mem_convexHull_iff_exists_finset_sum hfin] at hwP
      obtain ⟨c, hc0, hc1, hsum⟩ := hwP
      -- Rewrite p₀ + w - v = ∑_{u ∈ S_other} c u • (u - v)
      have hsub_v : p₀ + (w : E) - v = ∑ u ∈ S_other, c u • (u - v) := by
        have h1 : p₀ + (w : E) - v = ∑ u ∈ hfin.toFinset, c u • (u - v) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul, hsum]
        rw [h1]
        symm
        apply Finset.sum_subset
        · intro u hu
          have hu' : u ∈ verts P ∧ u ≠ v := by
            simp only [S_other, Finite.mem_toFinset, mem_diff, mem_singleton_iff] at hu; exact hu
          exact hfin.mem_toFinset.mpr hu'.1
        · intro u hu hnot
          have huv : u = v := by
            by_contra hne; exact hnot (by simpa [S_other] using ⟨hfin.mem_toFinset.mp hu, hne⟩)
          rw [huv, sub_self, smul_zero]
      -- Define weights μ u = c u * (l v - l u) / ε ≥ 0, summing to 1!
      let μ : {u // u ∈ S_other} → ℝ := fun u => c u.1 * (l v - l u.1) / ε
      have hμ0 : ∀ u, 0 ≤ μ u := by
        intro u
        have hu' : u.1 ∈ verts P ∧ u.1 ≠ v := by
          have h := u.2; simp only [S_other, Finite.mem_toFinset, mem_diff, mem_singleton_iff] at h; exact h
        have hc : 0 ≤ c u.1 := hc0 u.1 (hfin.mem_toFinset.mpr hu'.1)
        have hg : 0 < l v - l u.1 := by linarith [hε_lt_verts u.1 hu'.1 hu'.2]
        exact div_nonneg (mul_nonneg hc hg.le) hε_pos.le
      have hμ1 : ∑ u : {u // u ∈ S_other}, μ u = 1 := by
        have hl_apply := congrArg l hsub_v
        rw [map_sub, hwl, map_sum] at hl_apply
        have hsum_l : ∑ u ∈ S_other, c u * (l v - l u) = ε := by
          have : ∑ u ∈ S_other, l (c u • (u - v)) = -∑ u ∈ S_other, c u * (l v - l u) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro u _
            rw [map_smul, map_sub, smul_eq_mul]; ring
          rw [this] at hl_apply
          linarith
        dsimp [μ]
        rw [← Finset.sum_div, Finset.sum_attach S_other (fun u => c u * (l v - l u)), hsum_l, div_self hε_pos.ne']
      have hμ_sum : ∑ u : {u // u ∈ S_other}, μ u • rayW u = w := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        have hterm : ∀ u : {u // u ∈ S_other}, (μ u • rayW u : W).val =
            c u.1 • (u.1 - v) + μ u • (v - p₀) := by
          intro u
          have hu' : u.1 ∈ verts P ∧ u.1 ≠ v := by
            have h := u.2; simp only [S_other, Finite.mem_toFinset, mem_diff, mem_singleton_iff] at h; exact h
          have hpos : 0 < l v - l u.1 := by linarith [hε_lt_verts u.1 hu'.1 hu'.2]
          change μ u • (v + (ε / (l v - l u.1)) • (u.1 - v) - p₀) = _
          have hmul : μ u * (ε / (l v - l u.1)) = c u.1 := by
            dsimp [μ]; field_simp [hε_pos.ne', hpos.ne']
          calc μ u • (v + (ε / (l v - l u.1)) • (u.1 - v) - p₀)
              = μ u • ((ε / (l v - l u.1)) • (u.1 - v) + (v - p₀)) := by congr 1; abel
            _ = (μ u * (ε / (l v - l u.1))) • (u.1 - v) + μ u • (v - p₀) := by rw [smul_add, smul_smul]
            _ = c u.1 • (u.1 - v) + μ u • (v - p₀) := by rw [hmul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hμ1, one_smul]
        have hconv2 : (∑ u : {u // u ∈ S_other}, c u.1 • (u.1 - v)) =
            ∑ u ∈ S_other, c u • (u - v) := Finset.sum_coe_sort S_other (fun u => c u • (u - v))
        rw [hconv2, ← hsub_v]
        abel
      rw [← hμ_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun u _ => hμ0 u) hμ1
        (fun u _ => subset_convexHull ℝ _ ⟨u, rfl⟩)
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨u, rfl⟩
        change p₀ + (rayPt u.1 - p₀) ∈ P
        rw [add_sub_cancel]
        have hu' : u.1 ∈ verts P ∧ u.1 ≠ v := by
          have h := u.2; simp only [S_other, Finite.mem_toFinset, mem_diff, mem_singleton_iff] at h; exact h
        have hpos : 0 < l v - l u.1 := by linarith [hε_lt_verts u.1 hu'.1 hu'.2]
        let t := ε / (l v - l u.1)
        have ht0 : 0 ≤ t := div_nonneg hε_pos.le hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hε_lt_verts u.1 hu'.1 hu'.2])
        have heq : rayPt u.1 = (1 - t) • v + t • u.1 := by dsimp [rayPt, t]; module
        rw [heq]
        exact (isPolytope_convex hP) (extremePoints_subset hv) (extremePoints_subset hu'.1)
          (by linarith) ht0 (by ring)
      · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
        change p₀ + (a • (w₁ : E) + b • (w₂ : E)) ∈ P
        have heq : p₀ + (a • (w₁ : E) + b • (w₂ : E)) = a • (p₀ + (w₁ : E)) + b • (p₀ + (w₂ : E)) := by
          calc p₀ + (a • (w₁ : E) + b • (w₂ : E))
              = (a + b) • p₀ + (a • (w₁ : E) + b • (w₂ : E)) := by rw [hab, one_smul]
            _ = a • (p₀ + (w₁ : E)) + b • (p₀ + (w₂ : E)) := by module
        rw [heq]
        exact (isPolytope_convex hP) hw₁ hw₂ ha hb hab
  have hPvW_poly : IsPolytope PvW := ⟨Finset.univ.image rayW, by simpa [hPvW_eq]⟩
  -- Interior of PvW contains 0! Because p₀ = (1 - t₀) • v + t₀ • x₀ and x₀ ∈ interior P
  have h0_int_PvW : (0 : W) ∈ interior PvW := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    refine mem_interior.mpr ⟨Metric.ball 0 (t₀ * r), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos ht₀_pos hr)⟩
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    change p₀ + (w : E) ∈ P
    have hx_mem : x₀ + t₀⁻¹ • (w : E) ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht₀_pos.le)]
      have hnw : ‖(w : E)‖ < t₀ * r := hw
      calc t₀⁻¹ * ‖(w : E)‖ < t₀⁻¹ * (t₀ * r) := mul_lt_mul_of_pos_left hnw (inv_pos.mpr ht₀_pos)
        _ = r := inv_mul_cancel_left₀ ht₀_pos.ne' r
    have heq : p₀ + (w : E) = (1 - t₀) • v + t₀ • (x₀ + t₀⁻¹ • (w : E)) := by
      dsimp [p₀]
      rw [smul_add, smul_inv_smul₀ ht₀_pos.ne']
      module
    rw [heq]
    exact (isPolytope_convex hP) (extremePoints_subset hv) hx_mem (by linarith) ht₀_pos.le (by ring)
  -- Vertex characterization of PvW
  have hverts_ray : ∀ q ∈ verts PvW, ∃ u ∈ verts P, u ≠ v ∧
      p₀ + (q : E) = v + (ε / (l v - l u)) • (u - v) := by
    intro q hq
    rw [hPvW_eq] at hq
    have hq_mem := extremePoints_convexHull_subset hq
    rcases hq_mem with ⟨u, rfl⟩
    have hu' : u.1 ∈ verts P ∧ u.1 ≠ v := by
      have h := u.2; simp only [S_other, Finite.mem_toFinset, mem_diff, mem_singleton_iff] at h; exact h
    exact ⟨u.1, hu'.1, hu'.2, by change p₀ + (rayPt u.1 - p₀) = _; rw [add_sub_cancel]⟩
  have hray_mem_PvW : ∀ u ∈ verts P, u ≠ v →
      ∃ w ∈ PvW, p₀ + (w : E) = v + (ε / (l v - l u)) • (u - v) := by
    intro u hu hne
    have huS : u ∈ S_other := by simpa [S_other] using ⟨hu, hne⟩
    refine ⟨rayW ⟨u, huS⟩, ?_, by change p₀ + (rayPt u - p₀) = _; rw [add_sub_cancel]⟩
    rw [hPvW_eq]
    exact subset_convexHull ℝ _ ⟨⟨u, huS⟩, rfl⟩
  -- Helper: scaling map from P \ {v} into Pv
  have hscale_in : ∀ {F : Set E}, F ∈ nonemptyFacesE P → v ∈ F →
      ∀ {x : E}, x ∈ F → x ≠ v →
        ∃ w : W, p₀ + (w : E) ∈ F ∧ x - v = ((l v - l x) / ε) • (p₀ + (w : E) - v) := by
    intro F hF hvF x hxF hxne
    have hpos : 0 < l v - l x := by linarith [hl_lt x (hF.2.subset hxF) hxne]
    -- First show l v - l x > ε is NOT guaranteed for general x ∈ F, wait: x could have 0 < l v - l x < ε!
    -- Wait: if x ∈ F and x ≠ v, write x as convex combination of verts F = verts P ∩ F!
    -- Every u ∈ verts F \ {v} has l v - l u > ε, so the ray from v through x hits Hv inside F!
    have hFP := face_isPolytope hP hF
    have hfinF := verts_finite hFP
    have hx_conv := hxF
    rw [← convexHull_verts_eq hFP, mem_convexHull_iff_exists_finset_sum hfinF] at hx_conv
    obtain ⟨c, hc0, hc1, hsum⟩ := hx_conv
    let SF := hfinF.toFinset.filter (· ≠ v)
    have hsub_v : x - v = ∑ u ∈ SF, c u • (u - v) := by
      have h1 : x - v = ∑ u ∈ hfinF.toFinset, c u • (u - v) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul, hsum]
      rw [h1]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u hu hnot
      have huv : u = v := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
      rw [huv, sub_self, smul_zero]
    let α : ℝ := (l v - l x) / ε
    have hα_pos : 0 < α := div_pos hpos hε_pos
    let y : E := v + α⁻¹ • (x - v)
    have hyl : l y = l v - ε := by
      dsimp [y, α]
      rw [map_add, map_smul, map_sub, smul_eq_mul]
      have : ((l v - l x) / ε)⁻¹ * (l x - l v) = -ε := by field_simp [hpos.ne', hε_pos.ne']; ring
      linarith
    have hyF : y ∈ F := by
      -- Write y as convex combination of rayPt u ∈ F for u ∈ SF
      let μ : E → ℝ := fun u => c u * (l v - l u) / (l v - l x)
      have hμ0 : ∀ u ∈ SF, 0 ≤ μ u := by
        intro u hu
        have hu1 := Finset.mem_filter.mp hu
        have huP : u ∈ verts P := ((verts_of_face hF) ▸ (hfinF.mem_toFinset.mp hu1.1)).1
        have hlu : 0 < l v - l u := by linarith [hε_lt_verts u huP hu1.2]
        exact div_nonneg (mul_nonneg (hc0 u hu1.1) hlu.le) hpos.le
      have hμ1 : ∑ u ∈ SF, μ u = 1 := by
        have hl_eq := congrArg l hsub_v
        rw [map_sub, map_sum] at hl_eq
        have hsum_l : ∑ u ∈ SF, c u * (l v - l u) = l v - l x := by
          have : ∑ u ∈ SF, l (c u • (u - v)) = -∑ u ∈ SF, c u * (l v - l u) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro u _; rw [map_smul, map_sub, smul_eq_mul]; ring
          rw [this] at hl_eq; linarith
        dsimp [μ]; rw [← Finset.sum_div, hsum_l, div_self hpos.ne']
      have hray_in_F : ∀ u ∈ SF, rayPt u ∈ F := by
        intro u hu
        have hu1 := Finset.mem_filter.mp hu
        have huF : u ∈ F := extremePoints_subset (hfinF.mem_toFinset.mp hu1.1)
        have huP : u ∈ verts P := ((verts_of_face hF) ▸ (hfinF.mem_toFinset.mp hu1.1)).1
        have hlu : 0 < l v - l u := by linarith [hε_lt_verts u huP hu1.2]
        let t := ε / (l v - l u)
        have ht0 : 0 ≤ t := div_nonneg hε_pos.le hlu.le
        have ht1 : t ≤ 1 := (div_le_one hlu).mpr (by linarith [hε_lt_verts u huP hu1.2])
        have : rayPt u = (1 - t) • v + t • u := by dsimp [rayPt, t]; module
        rw [this]
        exact (isPolytope_convex hFP) hvF huF (by linarith) ht0 (by ring)
      have hy_eq : ∑ u ∈ SF, μ u • rayPt u = y := by
        have hterm : ∀ u ∈ SF, μ u • rayPt u = μ u • v + (α⁻¹ * c u) • (u - v) := by
          intro u hu
          have hu1 := Finset.mem_filter.mp hu
          have huP : u ∈ verts P := ((verts_of_face hF) ▸ (hfinF.mem_toFinset.mp hu1.1)).1
          have hlu : 0 < l v - l u := by linarith [hε_lt_verts u huP hu1.2]
          dsimp [rayPt, μ, α]
          rw [smul_add, smul_smul]
          congr 2
          field_simp [hpos.ne', hε_pos.ne', hlu.ne']
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hμ1, one_smul]
        simp_rw [mul_smul, ← Finset.smul_sum, ← hsub_v]
        rfl
      rw [← hy_eq]
      exact (isPolytope_convex hFP).sum_mem hμ0 hμ1 hray_in_F
    have hyW : y - p₀ ∈ W := by change l (y - p₀) = 0; rw [map_sub, hyl, hp₀_l, sub_self]
    refine ⟨⟨y - p₀, hyW⟩, by change p₀ + (y - p₀) ∈ F; rwa [add_sub_cancel], ?_⟩
    change x - v = α • (p₀ + (y - p₀) - v)
    rw [add_sub_cancel]
    dsimp [y]
    rw [add_sub_cancel_left, smul_inv_smul₀ hα_pos.ne']
  -- Bijection on faces & dimension formula
  refine ⟨l, ε, p₀, PvW, hε_pos, hl_ne0, hker_dim, hε_lt_verts, hp₀_l, hPvW_poly,
    ⟨0, h0_int_PvW⟩, fun _ => Iff.rfl, hverts_ray, hray_mem_PvW, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · -- MapsTo
      rintro F ⟨hF, hvF, hFne⟩
      let G : Set W := {w : W | p₀ + (w : E) ∈ F}
      have hGne : G.Nonempty := by
        obtain ⟨x, hxF, hxne⟩ : ∃ x ∈ F, x ≠ v := by
          by_contra hall; push Not at hall
          apply hFne; ext x; simp only [mem_singleton_iff]
          exact ⟨hall x, fun h => h ▸ hvF⟩
        obtain ⟨w, hwF, _⟩ := hscale_in hF hvF hxF hxne
        exact ⟨w, hwF⟩
      refine ⟨hGne, fun _ => ?_⟩
      obtain ⟨lE, hF_eq⟩ := hF.2 hF.1
      refine ⟨lE.comp W.subtypeL, ?_⟩
      ext w
      simp only [G, mem_setOf_eq, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL',
        Submodule.coe_subtype]
      constructor
      · intro hwF
        refine ⟨hF.2.subset hwF, fun u huPv => ?_⟩
        have hwF' : p₀ + (w : E) ∈ {x ∈ P | ∀ y ∈ P, lE y ≤ lE x} := hF_eq ▸ hwF
        have h1 : lE (p₀ + (u : E)) ≤ lE (p₀ + (w : E)) := hwF'.2 (p₀ + (u : E)) huPv
        rw [show lE (p₀ + (u : E)) = lE p₀ + lE (u : E) from map_add lE p₀ _,
          show lE (p₀ + (w : E)) = lE p₀ + lE (w : E) from map_add lE p₀ _] at h1
        exact le_of_add_le_add_left h1
      · rintro ⟨hwPv, hmax⟩
        obtain ⟨w₀, hw₀F⟩ := hGne
        have hw₀P : p₀ + (w₀ : E) ∈ F := hw₀F
        have hle : lE (w₀ : E) ≤ lE (w : E) := by simpa using hmax w₀ (hF.2.subset hw₀P)
        rw [hF_eq] at hw₀P ⊢
        refine ⟨hwPv, fun y hyP => ?_⟩
        have h1 : lE y ≤ lE (p₀ + (w₀ : E)) := hw₀P.2 y hyP
        have h3 : lE (p₀ + (w₀ : E)) ≤ lE (p₀ + (w : E)) := by
          rw [show lE (p₀ + (w₀ : E)) = lE p₀ + lE (w₀ : E) from map_add lE p₀ _,
            show lE (p₀ + (w : E)) = lE p₀ + lE (w : E) from map_add lE p₀ _]
          linarith
        exact h1.trans h3
    · -- InjOn
      rintro F₁ ⟨hF₁, hv₁, hne₁⟩ F₂ ⟨hF₂, hv₂, hne₂⟩ heq
      dsimp only at heq
      apply Set.Subset.antisymm
      · intro x hx₁
        by_cases hxv : x = v
        · exact hxv ▸ hv₂
        · obtain ⟨w, hw₁, hx_eq⟩ := hscale_in hF₁ hv₁ hx₁ hxv
          have hw₂ : p₀ + (w : E) ∈ F₂ := by
            have : w ∈ {w : W | p₀ + (w : E) ∈ F₂} := heq ▸ hw₁
            exact this
          -- Also x is on the ray from v through p₀ + w! Wait: F₂ is exposed by some l₂
          obtain ⟨l₂, hF₂_eq⟩ := hF₂.2 hF₂.1
          rw [hF₂_eq] at hv₂ hw₂ ⊢
          refine ⟨hF₁.2.subset hx₁, fun y hyP => ?_⟩
          have hl_eq : l₂ (p₀ + (w : E)) = l₂ v := le_antisymm (hv₂.2 _ hw₂.1) (hw₂.2 _ hv₂.1)
          have hlx : l₂ x = l₂ v := by
            have := congrArg l₂ hx_eq
            rw [map_sub, map_smul, map_sub, hl_eq, sub_self, smul_zero, sub_eq_zero] at this
            exact this
          exact hlx.symm ▸ hv₂.2 y hyP
      · intro x hx₂
        by_cases hxv : x = v
        · exact hxv ▸ hv₁
        · obtain ⟨w, hw₂, hx_eq⟩ := hscale_in hF₂ hv₂ hx₂ hxv
          have hw₁ : p₀ + (w : E) ∈ F₁ := by
            have : w ∈ {w : W | p₀ + (w : E) ∈ F₁} := heq.symm ▸ hw₂
            exact this
          obtain ⟨l₁, hF₁_eq⟩ := hF₁.2 hF₁.1
          rw [hF₁_eq] at hv₁ hw₁ ⊢
          refine ⟨hF₂.2.subset hx₂, fun y hyP => ?_⟩
          have hl_eq : l₁ (p₀ + (w : E)) = l₁ v := le_antisymm (hv₁.2 _ hw₁.1) (hw₁.2 _ hv₁.1)
          have hlx : l₁ x = l₁ v := by
            have := congrArg l₁ hx_eq
            rw [map_sub, map_smul, map_sub, hl_eq, sub_self, smul_zero, sub_eq_zero] at this
            exact this
          exact hlx.symm ▸ hv₁.2 y hyP
    · -- SurjOn: given G ∈ nonemptyFacesE PvW, expose the cone face F of P using l̃(x) = lW(w(x)) - M * α(x)!
      intro G hG
      obtain ⟨lW, hG_eq⟩ := hG.2 hG.1
      obtain ⟨w₀, hw₀G⟩ := hG.1
      let M : ℝ := lW w₀
      have hlW_max : ∀ u ∈ PvW, lW u ≤ M := by
        rw [hG_eq] at hw₀G; exact hw₀G.2
      have hlW_eq : ∀ u ∈ G, lW u = M := by
        intro u hu; rw [hG_eq] at hw₀G hu; exact le_antisymm (hw₀G.2 u hu.1) (hu.2 w₀ hw₀G.1)
      -- Decompose any z : E as z = α(z) • (p₀ - v) + projW(z) with projW(z) ∈ W
      let α : E →ₗ[ℝ] ℝ := (-ε⁻¹) • l.toLinearMap
      have hα_p₀ : α (p₀ - v) = 1 := by
        change -ε⁻¹ * l (p₀ - v) = 1
        rw [map_sub, hp₀_l]; field_simp [hε_pos.ne']; ring
      have hproj_mem : ∀ z : E, z - α z • (p₀ - v) ∈ W := by
        intro z
        change l (z - α z • (p₀ - v)) = 0
        rw [map_sub, map_smul, map_sub, hp₀_l, smul_eq_mul]
        change l z - (-ε⁻¹ * l z) * (l v - ε - l v) = 0
        field_simp [hε_pos.ne']; ring
      let projW : E →ₗ[ℝ] W :=
        { toFun := fun z => ⟨z - α z • (p₀ - v), hproj_mem z⟩
          map_add' := fun a b => Subtype.ext (by change (a + b) - α (a + b) • (p₀ - v) = (a - α a • (p₀ - v)) + (b - α b • (p₀ - v)); rw [map_add, add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by simp only [RingHom.id_apply, SetLike.val_smul, map_smul, smul_eq_mul, smul_sub, mul_smul]) }
      let ltildeLin : E →ₗ[ℝ] ℝ := lW.toLinearMap.comp projW - M • α
      let ltilde : StrongDual ℝ E := ltildeLin.toContinuousLinearMap
      have hlt_eval : ∀ w : W, ltilde (p₀ + (w : E) - v) = lW w - M := by
        intro w
        change lW (projW (p₀ + (w : E) - v)) - M * α (p₀ + (w : E) - v) = lW w - M
        have hαw : α (p₀ + (w : E) - v) = 1 := by
          change -ε⁻¹ * l (p₀ + (w : E) - v) = 1
          have hlw : l (w : E) = 0 := w.2; rw [map_sub, map_add, hp₀_l, hlw]
          field_simp [hε_pos.ne']; ring
        have hpw : projW (p₀ + (w : E) - v) = w := by
          apply Subtype.ext
          change (p₀ + (w : E) - v) - α (p₀ + (w : E) - v) • (p₀ - v) = (w : E)
          rw [hαw, one_smul]; abel
        rw [hpw, hαw, mul_one]
      let F : Set E := ltilde.toExposed P
      have hlt_le_v : ∀ y ∈ P, ltilde y ≤ ltilde v := by
        intro y hyP
        by_cases hyv : y = v
        · rw [hyv]
        · have hPface : P ∈ nonemptyFacesE P := ⟨⟨x₀, hx₀P⟩, IsExposed.refl P⟩
          obtain ⟨w, hwP, hy_eq⟩ := hscale_in hPface (extremePoints_subset hv) hyP hyv
          have hpos : 0 < (l v - l y) / ε := div_pos (by linarith [hl_lt y hyP hyv]) hε_pos
          have hsub : ltilde y - ltilde v = ((l v - l y) / ε) * (lW w - M) := by
            rw [← map_sub, hy_eq, map_smul, smul_eq_mul, hlt_eval w]
          have hle0 : lW w - M ≤ 0 := sub_nonpos.mpr (hlW_max w hwP)
          nlinarith
      have hvF : v ∈ F := ⟨extremePoints_subset hv, hlt_le_v⟩
      have hw₀F : p₀ + (w₀ : E) ∈ F := by
        refine ⟨hG.2.subset hw₀G, fun y hyP => ?_⟩
        have hdiff : ltilde (p₀ + (w₀ : E)) - ltilde v = 0 := by
          rw [← map_sub, hlt_eval w₀, hlW_eq w₀ hw₀G, sub_self]
        linarith [hlt_le_v y hyP]
      have hF_ne_sing : F ≠ {v} := by
        intro heq
        have h1 : p₀ + (w₀ : E) = v := mem_singleton_iff.mp (heq ▸ hw₀F)
        have h2 := congrArg l h1
        have hlw₀ : l (w₀ : E) = 0 := w₀.2; rw [map_add, hp₀_l, hlw₀, add_zero] at h2
        linarith
      refine ⟨F, ⟨⟨⟨v, hvF⟩, ContinuousLinearMap.toExposed.isExposed⟩, hvF, hF_ne_sing⟩, ?_⟩
      ext w
      simp only [mem_setOf_eq]
      constructor
      · intro hwF
        have hwPv : w ∈ PvW := hwF.1
        have hge : ltilde v ≤ ltilde (p₀ + (w : E)) := hwF.2 v (extremePoints_subset hv)
        have hdiff : ltilde (p₀ + (w : E)) - ltilde v = lW w - M := by
          rw [← map_sub, hlt_eval w]
        have hM_le : M ≤ lW w := by linarith
        rw [hG_eq]
        exact ⟨hwPv, fun u hu => (hlW_max u hu).trans hM_le⟩
      · intro hwG
        refine ⟨hG.2.subset hwG, fun y hyP => ?_⟩
        have hdiff : ltilde (p₀ + (w : E)) - ltilde v = 0 := by
          rw [← map_sub, hlt_eval w, hlW_eq w hwG, sub_self]
        linarith [hlt_le_v y hyP]
  · -- Dimension formula: faceDim G + 1 = faceDim F
    intro F hF hvF hFne
    set G : Set W := {w : W | p₀ + (w : E) ∈ F}
    obtain ⟨x, hxF, hxne⟩ : ∃ x ∈ F, x ≠ v := by
      by_contra hall; push Not at hall
      apply hFne; ext y; simp only [mem_singleton_iff]
      exact ⟨hall y, fun h => h ▸ hvF⟩
    obtain ⟨w₀, hw₀F, _⟩ := hscale_in hF hvF hxF hxne
    let q₀ : E := p₀ + (w₀ : E) - v
    have hq₀_l : l q₀ = -ε := by
      have hlw₀ : l (w₀ : E) = 0 := w₀.2; dsimp [q₀]; rw [map_sub, map_add, hp₀_l, hlw₀]; ring
    have hq₀_ne : q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hq₀_l; linarith
    have hvs_eq : vectorSpan ℝ F = (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {q₀} := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, haF, b, hbF, rfl⟩
        change a - b ∈ _
        rw [show a - b = (a - v) - (b - v) by abel]
        have hmem_v : ∀ z ∈ F, z - v ∈ (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {q₀} := by
          intro z hzF
          by_cases hzv : z = v
          · rw [hzv, sub_self]; exact zero_mem _
          · obtain ⟨w, hwF, hz_eq⟩ := hscale_in hF hvF hzF hzv
            rw [hz_eq]
            apply Submodule.smul_mem
            have hdecomp : p₀ + (w : E) - v = W.subtype (w - w₀) + q₀ := by
              dsimp [q₀]; change p₀ + (w : E) - v = ((w : E) - (w₀ : E)) + (p₀ + (w₀ : E) - v); abel
            rw [hdecomp]
            have hwG : w ∈ G := hwF
            have hw₀G : w₀ ∈ G := hw₀F
            have hdiffG : w - w₀ ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hwG hw₀G
            exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hdiffG) (Submodule.subset_span (mem_singleton q₀))
        exact sub_mem (hmem_v a haF) (hmem_v b hbF)
      · refine sup_le ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, haG, b, hbG, rfl⟩
          change (a : E) - (b : E) ∈ vectorSpan ℝ F
          rw [show (a : E) - (b : E) = (p₀ + (a : E)) - (p₀ + (b : E)) by abel]
          exact vsub_mem_vectorSpan ℝ haG hbG
        · rw [Submodule.span_singleton_le_iff_mem]
          exact vsub_mem_vectorSpan ℝ hw₀F hvF
    have hq₀_not : q₀ ∉ (vectorSpan ℝ G).map W.subtype := by
      rintro ⟨u, _, huq⟩
      have := congrArg l huq
      have hlu : l (W.subtype u) = 0 := u.2; rw [hq₀_l, hlu] at this
      linarith
    have hdisj : Disjoint ((vectorSpan ℝ G).map W.subtype) (Submodule.span ℝ {q₀}) := by
      rw [Submodule.disjoint_span_singleton' hq₀_ne]
      exact hq₀_not
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq ((vectorSpan ℝ G).map W.subtype) (Submodule.span ℝ {q₀})
    have hinf : (vectorSpan ℝ G).map W.subtype ⊓ Submodule.span ℝ {q₀} = ⊥ := disjoint_iff.mp hdisj
    have h0' : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype ⊓ Submodule.span ℝ {q₀}) = 0 := by
      rw [hinf]; exact finrank_bot ℝ E
    have h1 : Module.finrank ℝ (Submodule.span ℝ {q₀}) = 1 := finrank_span_singleton hq₀_ne
    have hmap : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype) = faceDim G :=
      Submodule.finrank_map_subtype_eq W (vectorSpan ℝ G)
    change Module.finrank ℝ (vectorSpan ℝ G) + 1 = Module.finrank ℝ (vectorSpan ℝ F)
    unfold faceDim at hmap
    rw [hvs_eq]
    omega

/-- Halfspace truncation cancellation: if `Q ⊆ W` is a polytope with `(interior Q).Nonempty`,
`cW : StrongDual ℝ W` avoids `t₀` on all vertices of `Q`, and `∃ q ∈ Q, cW q < t₀`, then
`K = Q ∩ {cW ≤ t₀}` is a polytope with `(interior K).Nonempty` whose faces NOT contained in
`{cW < t₀}` cancel in pairs of opposite parity, so
`∑_{G ∈ faces Q, G ⊆ {cW < t₀}} (-1)^(dim G) = ∑_{G' ∈ faces K} (-1)^(dim G')`! -/
lemma halfspace_truncation_euler_sum {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : Set W} (hQ : IsPolytope Q) (hintQ : (interior Q).Nonempty)
    (cW : StrongDual ℝ W) (t₀ : ℝ)
    (havoid : ∀ q ∈ verts Q, cW q ≠ t₀)
    (hneg : ∃ q ∈ Q, cW q < t₀) :
    ∃ (K : Set W) (hK : IsPolytope K),
      (interior K).Nonempty ∧
      (∑ G ∈ (nonemptyFacesE_finite hQ).toFinset.filter (fun G => ∀ w ∈ G, cW w < t₀),
          (-1 : ℤ) ^ faceDim G) =
      (∑ G' ∈ (nonemptyFacesE_finite hK).toFinset, (-1 : ℤ) ^ faceDim G') := by
  classical
  let K : Set W := {w ∈ Q | cW w ≤ t₀}
  -- Step 1: K is a polytope (convex hull of negative vertices + crossing segment intersections)
  have hfinQ := verts_finite hQ
  let V_neg : Finset W := hfinQ.toFinset.filter (fun q => cW q < t₀)
  let V_pos : Finset W := hfinQ.toFinset.filter (fun q => t₀ < cW q)
  let cross : W × W → W := fun p =>
    let α := (t₀ - cW p.1) / (cW p.2 - cW p.1)
    (1 - α) • p.1 + α • p.2
  let S_K : Finset W := V_neg ∪ (V_neg ×ˢ V_pos).image cross
  have hK_eq : K = convexHull ℝ (S_K : Set W) := by
    apply Set.Subset.antisymm
    · intro w ⟨hwQ, hwc⟩
      rw [← convexHull_verts_eq hQ, mem_convexHull_iff_exists_finset_sum hfinQ] at hwQ
      obtain ⟨a, ha0, ha1, hsum⟩ := hwQ
      let S_n : ℝ := ∑ q ∈ V_neg, a q
      let S_p : ℝ := ∑ q ∈ V_pos, a q
      have hpart : hfinQ.toFinset = V_neg ∪ V_pos := by
        ext q
        simp only [V_neg, V_pos, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hq
          rcases lt_or_gt_of_ne (havoid q (hfinQ.mem_toFinset.mp hq)) with h | h
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr ⟨hq, h⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hdisj : Disjoint V_neg V_pos := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hSnSp : S_n + S_p = 1 := by
        dsimp [S_n, S_p]; rw [← Finset.sum_union hdisj, ← hpart, ha1]
      have hsum_split : w = (∑ q ∈ V_neg, a q • q) + ∑ r ∈ V_pos, a r • r := by
        rw [← hsum, hpart, Finset.sum_union hdisj]
      by_cases hSp0 : S_p = 0
      · -- All positive weights are 0, so w ∈ convexHull V_neg ⊆ convexHull S_K
        have ha_p0 : ∀ r ∈ V_pos, a r = 0 := fun r hr => by
          have hle := Finset.single_le_sum (fun x hx => ha0 x (Finset.mem_filter.mp hx).1) hr
          linarith [ha0 r (Finset.mem_filter.mp hr).1]
        have hw_eq : w = ∑ q ∈ V_neg, a q • q := by
          rw [hsum_split]
          have : ∑ r ∈ V_pos, a r • r = 0 :=
            Finset.sum_eq_zero fun r hr => by rw [ha_p0 r hr, zero_smul]
          rw [this, add_zero]
        rw [hw_eq]
        exact (convex_convexHull ℝ _).sum_mem
          (fun q hq => ha0 q (Finset.mem_filter.mp hq).1)
          (by linarith)
          (fun q hq => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hq)))
      · -- S_p > 0: pair each r ∈ V_pos with q ∈ V_neg via D_n = ∑_{V_neg} a_q (t₀ - c q) ≥ D_p = ∑_{V_pos} a_r (c r - t₀) > 0!
        have hSp_pos : 0 < S_p := lt_of_le_of_ne
          (Finset.sum_nonneg fun r hr => ha0 r (Finset.mem_filter.mp hr).1) (Ne.symm hSp0)
        let D_n : ℝ := ∑ q ∈ V_neg, a q * (t₀ - cW q)
        let D_p : ℝ := ∑ r ∈ V_pos, a r * (cW r - t₀)
        have hDp_pos : 0 < D_p := by
          obtain ⟨r₀, hr₀, har₀⟩ : ∃ r₀ ∈ V_pos, 0 < a r₀ := by
            by_contra hall; push Not at hall
            have : S_p ≤ 0 := Finset.sum_nonpos hall
            linarith
          have hpos_r₀ : 0 < a r₀ * (cW r₀ - t₀) :=
            mul_pos har₀ (sub_pos.mpr (Finset.mem_filter.mp hr₀).2)
          exact lt_of_lt_of_le hpos_r₀ (Finset.single_le_sum
            (fun r hr => mul_nonneg (ha0 r (Finset.mem_filter.mp hr).1)
              (sub_nonneg.mpr (Finset.mem_filter.mp hr).2.le)) hr₀)
        have hDn_ge : D_p ≤ D_n := by
          have hc_eq : cW w = (∑ q ∈ V_neg, a q * cW q) + ∑ r ∈ V_pos, a r * cW r := by
            rw [hsum_split, map_add, map_sum, map_sum]
            simp only [map_smul, smul_eq_mul]
          have hdiff : D_n - D_p = t₀ - cW w := by
            dsimp [D_n, D_p]
            have h1 : ∑ q ∈ V_neg, a q * (t₀ - cW q) = S_n * t₀ - ∑ q ∈ V_neg, a q * cW q := by
              dsimp [S_n]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have h2 : ∑ r ∈ V_pos, a r * (cW r - t₀) = (∑ r ∈ V_pos, a r * cW r) - S_p * t₀ := by
              dsimp [S_p]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [h1, h2, hc_eq]
            have : S_n * t₀ + S_p * t₀ = t₀ := by rw [← add_mul, hSnSp, one_mul]
            linarith
          linarith
        have hDn_pos : 0 < D_n := lt_of_lt_of_le hDp_pos hDn_ge
        -- Express w as a convex combination of V_neg (weight a q * (1 - D_p / D_n))
        -- and cross(q, r) (weight a q * a r * (cW r - cW q) / D_n)!
        let w_neg : W → ℝ := fun q => a q * (1 - D_p / D_n)
        let w_pair : W × W → ℝ := fun p => a p.1 * a p.2 * (cW p.2 - cW p.1) / D_n
        have hwn0 : ∀ q ∈ V_neg, 0 ≤ w_neg q := fun q hq =>
          mul_nonneg (ha0 q (Finset.mem_filter.mp hq).1)
            (sub_nonneg.mpr ((div_le_one hDn_pos).mpr hDn_ge))
        have hwp0 : ∀ p ∈ V_neg ×ˢ V_pos, 0 ≤ w_pair p := fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          have hlt1 := (Finset.mem_filter.mp h1).2
          have hlt2 := (Finset.mem_filter.mp h2).2
          exact div_nonneg (mul_nonneg (mul_nonneg (ha0 _ (Finset.mem_filter.mp h1).1)
            (ha0 _ (Finset.mem_filter.mp h2).1)) (by linarith)) hDn_pos.le
        have hsum_w : (∑ q ∈ V_neg, w_neg q) + ∑ p ∈ V_neg ×ˢ V_pos, w_pair p = 1 := by
          have h1 : ∑ q ∈ V_neg, w_neg q = S_n * (1 - D_p / D_n) := by
            dsimp [w_neg, S_n]; rw [← Finset.sum_mul]
          have h2 : ∑ p ∈ V_neg ×ˢ V_pos, w_pair p = (S_n * D_p + S_p * D_n) / D_n := by
            rw [Finset.sum_product]
            dsimp [w_pair]
            have hinner : ∀ q ∈ V_neg, ∑ r ∈ V_pos, a q * a r * (cW r - cW q) / D_n =
                (a q * D_p + a q * (t₀ - cW q) * S_p) / D_n := by
              intro q _
              rw [← Finset.sum_div]
              congr 1
              have : ∀ r ∈ V_pos, a q * a r * (cW r - cW q) =
                  a q * (a r * (cW r - t₀)) + a q * (t₀ - cW q) * a r := fun r _ => by ring
              rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.sum_mul]
            dsimp [S_n, D_n]; ring
          rw [h1, h2]
          have hcomb : S_n * (1 - D_p / D_n) + (S_n * D_p + S_p * D_n) / D_n = S_n + S_p := by
            field_simp [hDn_pos.ne']; ring
          linarith
        have hsum_vec : (∑ q ∈ V_neg, w_neg q • q) + ∑ p ∈ V_neg ×ˢ V_pos, w_pair p • cross p = w := by
          have hterm : ∀ p ∈ V_neg ×ˢ V_pos, w_pair p • cross p =
              (a p.1 * a p.2 * (cW p.2 - t₀) / D_n) • p.1 +
              (a p.1 * a p.2 * (t₀ - cW p.1) / D_n) • p.2 := by
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            have hdiff_pos : 0 < cW p.2 - cW p.1 := by
              linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            dsimp [w_pair, cross]
            rw [smul_add, smul_smul, smul_smul]
            congr 1
            · congr 1; field_simp [hDn_pos.ne', hdiff_pos.ne']; ring
            · congr 1; field_simp [hDn_pos.ne', hdiff_pos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hpart1 : ∑ p ∈ V_neg ×ˢ V_pos, (a p.1 * a p.2 * (cW p.2 - t₀) / D_n) • p.1 =
              ∑ q ∈ V_neg, (a q * D_p / D_n) • q := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro q _
            rw [← Finset.sum_smul]
            congr 1
            rw [← Finset.sum_div]
            congr 1
            have : ∀ r ∈ V_pos, a q * a r * (cW r - t₀) = a q * (a r * (cW r - t₀)) := fun _ _ => by ring
            rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
          have hpart2 : ∑ p ∈ V_neg ×ˢ V_pos, (a p.1 * a p.2 * (t₀ - cW p.1) / D_n) • p.2 =
              ∑ r ∈ V_pos, a r • r := by
            rw [Finset.sum_product_right]
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.sum_smul]
            congr 1
            rw [← Finset.sum_div]
            have : ∑ q ∈ V_neg, a q * a r * (t₀ - cW q) = a r * D_n := by
              dsimp [D_n]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _; ring
            rw [this, mul_div_cancel_right₀ _ hDn_pos.ne']
          rw [hpart1, hpart2, ← add_assoc, ← Finset.sum_add_distrib]
          have hcomb : ∑ q ∈ V_neg, (w_neg q • q + (a q * D_p / D_n) • q) = ∑ q ∈ V_neg, a q • q := by
            apply Finset.sum_congr rfl
            intro q _
            rw [← add_smul]
            congr 1
            dsimp [w_neg]; field_simp [hDn_pos.ne']; ring
          rw [hcomb, ← hsum_split]
        -- Combine into Sum (V_neg ⊕ (V_neg ×ˢ V_pos)) convex combination in convexHull S_K
        rw [← hsum_vec]
        let idx := ({q // q ∈ V_neg} ⊕ {p // p ∈ V_neg ×ˢ V_pos})
        let wt : idx → ℝ := Sum.elim (fun q => w_neg q.1) (fun p => w_pair p.1)
        let pt : idx → W := Sum.elim (fun q => q.1) (fun p => cross p.1)
        have hwt0 : ∀ i ∈ (Finset.univ : Finset idx), 0 ≤ wt i := by
          rintro (q | p) _
          · exact hwn0 q.1 q.2
          · exact hwp0 p.1 p.2
        have hwt1 : ∑ i ∈ (Finset.univ : Finset idx), wt i = 1 := by
          rw [Fintype.sum_sum_type]
          dsimp [wt]
          rw [Finset.sum_attach V_neg w_neg, Finset.sum_attach (V_neg ×ˢ V_pos) w_pair, hsum_w]
        have hpt_mem : ∀ i ∈ (Finset.univ : Finset idx), pt i ∈ convexHull ℝ (S_K : Set W) := by
          rintro (q | p) _
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ q.2))
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem cross p.2)))
        have hconv_mem := (convex_convexHull ℝ (S_K : Set W)).sum_mem hwt0 hwt1 hpt_mem
        rw [Fintype.sum_sum_type] at hconv_mem
        dsimp [wt, pt] at hconv_mem
        rwa [Finset.sum_attach V_neg (fun q => w_neg q • q),
             Finset.sum_attach (V_neg ×ˢ V_pos) (fun p => w_pair p • cross p)] at hconv_mem
    · refine convexHull_min ?_ ((isPolytope_convex hQ).inter (convex_halfSpace_le cW.isLinear t₀))
      intro w hw
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hneg' | himg
      · have h1 := Finset.mem_filter.mp hneg'
        exact ⟨extremePoints_subset (hfinQ.mem_toFinset.mp h1.1), h1.2.le⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp himg
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp h2).2
        have hdiff : 0 < cW p.2 - cW p.1 := by linarith
        let α := (t₀ - cW p.1) / (cW p.2 - cW p.1)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hdiff.le
        have hα1 : α ≤ 1 := (div_le_one hdiff).mpr (by linarith)
        refine ⟨(isPolytope_convex hQ) (extremePoints_subset (hfinQ.mem_toFinset.mp (Finset.mem_filter.mp h1).1))
          (extremePoints_subset (hfinQ.mem_toFinset.mp (Finset.mem_filter.mp h2).1))
          (by linarith) hα0 (by ring), ?_⟩
        dsimp [cross]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have : (1 - α) * cW p.1 + α * cW p.2 = t₀ := by dsimp [α]; field_simp [hdiff.ne']; ring
        linarith
  have hK : IsPolytope K := ⟨S_K, hK_eq⟩
  -- Step 2: (interior K).Nonempty
  have hintK : (interior K).Nonempty := by
    obtain ⟨q₀, hq₀Q, hq₀_lt⟩ := hneg
    obtain ⟨z₀, hz₀_int⟩ := hintQ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
    -- Pick s ∈ (0, 1) small enough that y₀ = (1 - s) • q₀ + s • z₀ has cW y₀ < t₀
    let gap : ℝ := t₀ - cW q₀
    have hgap : 0 < gap := sub_pos.mpr hq₀_lt
    let s : ℝ := min (1 / 2) (gap / (2 * (|cW z₀ - cW q₀| + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y₀ : W := (1 - s) • q₀ + s • z₀
    have hy₀_lt : cW y₀ < t₀ := by
      dsimp [y₀]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hs2 : s ≤ gap / (2 * (|cW z₀ - cW q₀| + 1)) := min_le_right _ _
      have hprod : s * (cW z₀ - cW q₀) < gap := by
        have hden : 0 < 2 * (|cW z₀ - cW q₀| + 1) := by positivity
        calc s * (cW z₀ - cW q₀) ≤ s * |cW z₀ - cW q₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le
          _ ≤ gap / (2 * (|cW z₀ - cW q₀| + 1)) * |cW z₀ - cW q₀| :=
              mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
          _ < gap := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [abs_nonneg (cW z₀ - cW q₀)]
      linarith
    -- y₀ ∈ interior Q (ball of radius s * r around y₀ lies in Q!)
    have hy₀_intQ : y₀ ∈ interior Q := by
      refine mem_interior.mpr ⟨Metric.ball y₀ (s * r), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos hs_pos hr)⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hz_mem : z₀ + s⁻¹ • (y - y₀) ∈ Q := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        calc s⁻¹ * ‖y - y₀‖ < s⁻¹ * (s * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hs_pos)
          _ = r := inv_mul_cancel_left₀ hs_pos.ne' r
      have heq : y = (1 - s) • q₀ + s • (z₀ + s⁻¹ • (y - y₀)) := by
        dsimp [y₀]; rw [smul_add, smul_inv_smul₀ hs_pos.ne']; module
      rw [heq]
      exact (isPolytope_convex hQ) hq₀Q hz_mem (by linarith) hs_pos.le (by ring)
    have hopen : IsOpen (interior Q ∩ {w : W | cW w < t₀}) :=
      isOpen_interior.inter (isOpen_lt cW.continuous continuous_const)
    have hsub : interior Q ∩ {w : W | cW w < t₀} ⊆ K :=
      fun w ⟨h1, h2⟩ => ⟨interior_subset h1, h2.le⟩
    exact ⟨y₀, mem_interior.mpr ⟨_, hsub, hopen, ⟨hy₀_intQ, hy₀_lt⟩⟩⟩
  -- Step 3: Classify faces of K into Class A (all < t₀), Class B (all = t₀), Class C (mixed)!
  have hfinF_Q := nonemptyFacesE_finite hQ
  have hfinF_K := nonemptyFacesE_finite hK
  -- Key lemma: if G' ∈ nonemptyFacesE K has a point x₁ ∈ G' with cW x₁ < t₀,
  -- then any exposing functional f of G' in K also exposes G := f.toExposed Q in Q,
  -- and G' = G ∩ {cW ≤ t₀}!
  have hlift : ∀ {G' : Set W}, G' ∈ nonemptyFacesE K → (∃ x₁ ∈ G', cW x₁ < t₀) →
      ∃ G ∈ nonemptyFacesE Q, G' = {w ∈ G | cW w ≤ t₀} := by
    intro G' hG' ⟨x₁, hx₁G', hx₁_lt⟩
    obtain ⟨f, hG'_eq⟩ := hG'.2 hG'.1
    have hf_max_Q : ∀ y ∈ Q, f y ≤ f x₁ := by
      intro y hyQ
      -- For small δ ∈ (0, 1], (1 - δ) • x₁ + δ • y ∈ K
      let gap := t₀ - cW x₁
      have hgap : 0 < gap := sub_pos.mpr hx₁_lt
      let δ : ℝ := min 1 (gap / (|cW y - cW x₁| + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hmemK : (1 - δ) • x₁ + δ • y ∈ K := by
        refine ⟨(isPolytope_convex hQ) (hG'.2.subset hx₁G').1 hyQ (by linarith) hδ_pos.le (by ring), ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hδ2 : δ ≤ gap / (|cW y - cW x₁| + 1) := min_le_right _ _
        have hprod : δ * (cW y - cW x₁) ≤ gap := by
          have hden : 0 < |cW y - cW x₁| + 1 := by positivity
          calc δ * (cW y - cW x₁) ≤ δ * |cW y - cW x₁| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
            _ ≤ gap / (|cW y - cW x₁| + 1) * |cW y - cW x₁| :=
                mul_le_mul_of_nonneg_right hδ2 (abs_nonneg _)
            _ ≤ gap / (|cW y - cW x₁| + 1) * (|cW y - cW x₁| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = gap := div_mul_cancel₀ _ hden.ne'
        linarith
      have hle : f ((1 - δ) • x₁ + δ • y) ≤ f x₁ := by
        rw [hG'_eq] at hx₁G'
        exact hx₁G'.2 _ hmemK
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
      nlinarith
    let G : Set W := f.toExposed Q
    have hx₁G : x₁ ∈ G := ⟨(hG'.2.subset hx₁G').1, hf_max_Q⟩
    refine ⟨G, ⟨⟨x₁, hx₁G⟩, ContinuousLinearMap.toExposed.isExposed⟩, ?_⟩
    ext w
    simp only [mem_setOf_eq]
    rw [hG'_eq]
    constructor
    · intro ⟨⟨hwQ, hwc⟩, hwmax⟩
      have hfw : f w = f x₁ := le_antisymm (hf_max_Q w hwQ) (hwmax x₁ (hG'.2.subset hx₁G'))
      exact ⟨⟨hwQ, fun y hy => hfw.symm ▸ hf_max_Q y hy⟩, hwc⟩
    · rintro ⟨⟨hwQ, hwmaxQ⟩, hwc⟩
      exact ⟨⟨hwQ, hwc⟩, fun y hyK => hwmaxQ y hyK.1⟩
  -- Class A: faces of K contained in {cW < t₀} coincide with faces of Q contained in {cW < t₀}!
  have hClassA : hfinF_Q.toFinset.filter (fun G => ∀ w ∈ G, cW w < t₀) =
      hfinF_K.toFinset.filter (fun G' => ∀ w ∈ G', cW w < t₀) := by
    ext G
    simp only [Finset.mem_filter, Finite.mem_toFinset]
    constructor
    · rintro ⟨hGQ, hlt⟩
      refine ⟨?_, hlt⟩
      refine ⟨hGQ.1, fun _ => ?_⟩
      obtain ⟨f, hG_eq⟩ := hGQ.2 hGQ.1
      refine ⟨f, ?_⟩
      ext w
      simp only [mem_setOf_eq]
      constructor
      · intro hwG
        rw [hG_eq] at hwG
        exact ⟨⟨hwG.1, (hlt w (hG_eq.symm ▸ hwG)).le⟩, fun y hyK => hwG.2 y hyK.1⟩
      · rintro ⟨⟨hwQ, hwc⟩, hmax⟩
        obtain ⟨x₁, hx₁G⟩ := hGQ.1
        have hx₁_le : f x₁ ≤ f w := hmax x₁ ⟨hGQ.2.subset hx₁G, (hlt x₁ hx₁G).le⟩
        rw [hG_eq] at hx₁G ⊢
        exact ⟨hwQ, fun y hyQ => (hx₁G.2 y hyQ).trans hx₁_le⟩
    · rintro ⟨hGK, hlt⟩
      obtain ⟨x₁, hx₁⟩ := hGK.1
      obtain ⟨G₁, hG₁Q, hG_eq⟩ := hlift hGK ⟨x₁, hx₁, hlt x₁ hx₁⟩
      have hG₁_eq : G = G₁ := by
        apply Set.Subset.antisymm
        · intro w hw; exact (hG_eq ▸ hw).1
        · intro y hyG₁
          by_contra hnot
          have hcy : t₀ < cW y := by
            by_contra hle; push Not at hle
            exact hnot (hG_eq.symm ▸ ⟨hyG₁, hle⟩)
          have hdiff : 0 < cW y - cW x₁ := by linarith [hlt x₁ hx₁]
          let α := (t₀ - cW x₁) / (cW y - cW x₁)
          have hα0 : 0 ≤ α := div_nonneg (by linarith [hlt x₁ hx₁]) hdiff.le
          have hα1 : α ≤ 1 := (div_le_one hdiff).mpr (by linarith)
          let m := (1 - α) • x₁ + α • y
          have hmG₁ : m ∈ G₁ := (isPolytope_convex (face_isPolytope hQ hG₁Q))
            (hG_eq ▸ hx₁).1 hyG₁ (by linarith) hα0 (by ring)
          have hcm : cW m = t₀ := by
            dsimp [m, α]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            field_simp [hdiff.ne']; ring
          have hmG : m ∈ G := hG_eq.symm ▸ ⟨hmG₁, hcm.le⟩
          linarith [hlt m hmG]
      exact ⟨hG₁_eq.symm ▸ hG₁Q, hlt⟩
  -- Define Class B (⊆ {cW = t₀}) and Class C (mixed: meets {cW < t₀} and {cW = t₀})
  let FA := hfinF_K.toFinset.filter (fun G' => ∀ w ∈ G', cW w < t₀)
  let FB := hfinF_K.toFinset.filter (fun G' => ∀ w ∈ G', cW w = t₀)
  let FC := hfinF_K.toFinset.filter (fun G' => (∃ w ∈ G', cW w < t₀) ∧ (∃ w ∈ G', cW w = t₀))
  have hpart_K : hfinF_K.toFinset = FA ∪ (FB ∪ FC) := by
    ext G'
    simp only [FA, FB, FC, Finset.mem_union, Finset.mem_filter, Finite.mem_toFinset]
    constructor
    · intro hG'
      by_cases hall_lt : ∀ w ∈ G', cW w < t₀
      · exact Or.inl ⟨hG', hall_lt⟩
      · right
        push Not at hall_lt
        obtain ⟨w₁, hw₁, hw₁_ge⟩ := hall_lt
        have hw₁_eq : cW w₁ = t₀ := le_antisymm (hG'.2.subset hw₁).2 hw₁_ge
        by_cases hall_eq : ∀ w ∈ G', cW w = t₀
        · exact Or.inl ⟨hG', hall_eq⟩
        · right
          push Not at hall_eq
          obtain ⟨w₂, hw₂, hw₂_ne⟩ := hall_eq
          have hw₂_lt : cW w₂ < t₀ := lt_of_le_of_ne (hG'.2.subset hw₂).2 hw₂_ne
          exact ⟨hG', ⟨w₂, hw₂, hw₂_lt⟩, ⟨w₁, hw₁, hw₁_eq⟩⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_AB : Disjoint FA (FB ∪ FC) := by
    rw [Finset.disjoint_left]
    rintro G' hA hBC
    have hA' := Finset.mem_filter.mp hA
    rcases Finset.mem_union.mp hBC with hB | hC
    · obtain ⟨w, hw⟩ := (hfinF_K.mem_toFinset.mp hA'.1).1
      linarith [hA'.2 w hw, (Finset.mem_filter.mp hB).2 w hw]
    · obtain ⟨w, hw, heq⟩ := (Finset.mem_filter.mp hC).2.2
      linarith [hA'.2 w hw]
  have hdisj_BC : Disjoint FB FC := by
    rw [Finset.disjoint_left]
    rintro G' hB hC
    obtain ⟨w, hw, hlt⟩ := (Finset.mem_filter.mp hC).2.1
    linarith [(Finset.mem_filter.mp hB).2 w hw]
  -- Bijection φ : FC → FB, φ(G') = {w ∈ G' | cW w = t₀}, with faceDim (φ G') + 1 = faceDim G'!
  let φ : Set W → Set W := fun G' => {w ∈ G' | cW w = t₀}
  have hφ_maps : ∀ G' ∈ FC, φ G' ∈ FB := by
    intro G' hG'
    have hG'mem := Finset.mem_filter.mp hG'
    have hG'face : G' ∈ nonemptyFacesE K := hfinF_K.mem_toFinset.mp hG'mem.1
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := hG'mem.2.2
    have hφ_face_G' : φ G' ∈ nonemptyFacesE G' := by
      refine ⟨⟨w₁, hw₁, hw₁_eq⟩, fun _ => ⟨cW, ?_⟩⟩
      ext w
      simp only [φ, mem_setOf_eq]
      constructor
      · rintro ⟨hwG', hcw⟩
        exact ⟨hwG', fun y hy => hcw.symm ▸ (hG'face.2.subset hy).2⟩
      · rintro ⟨hwG', hmax⟩
        exact ⟨hwG', le_antisymm (hG'face.2.subset hwG').2 (hw₁_eq ▸ hmax w₁ hw₁)⟩
    have hφ_face_K : φ G' ∈ nonemptyFacesE K :=
      isExposed_trans_of_polytope hK hG'face hφ_face_G'
    exact Finset.mem_filter.mpr ⟨hfinF_K.mem_toFinset.mpr hφ_face_K, fun _ hw => hw.2⟩
  have hφ_dim : ∀ G' ∈ FC, faceDim (φ G') + 1 = faceDim G' := by
    intro G' hG'
    have hG'mem := Finset.mem_filter.mp hG'
    obtain ⟨w₂, hw₂, hw₂_lt⟩ := hG'mem.2.1
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := hG'mem.2.2
    -- vectorSpan (φ G') = vectorSpan G' ∩ ker cW, and w₂ - w₁ ∈ vectorSpan G' \ ker cW!
    have hle : vectorSpan ℝ (φ G') ≤ vectorSpan ℝ G' ⊓ LinearMap.ker cW.toLinearMap := by
      rw [le_inf_iff]
      refine ⟨vectorSpan_mono ℝ (fun _ h => h.1), ?_⟩
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change cW (a - b) = 0
      rw [map_sub, ha.2, hb.2, sub_self]
    -- Reverse inclusion: any z ∈ vectorSpan G' ∩ ker cW lies in vectorSpan (φ G')!
    -- Use barycenter b of φ G' (or better: any w ∈ G' with cW w < t₀ vs w₁)
    -- Wait: G' = G ∩ {cW ≤ t₀} where G is a face of Q, and φ G' = G ∩ {cW = t₀} has a point
    -- in the relative interior of G! Even simpler: vectorSpan G' ⊓ ker cW has codim 1 in vectorSpan G',
    -- so we only need vectorSpan (φ G') = vectorSpan G' ⊓ ker cW!
    -- Check directly: take ANY v ∈ G' with cW v < t₀ (we know w₂ ∈ G').Wait: for ANY u ∈ G' with cW u = t₀, u - w₁ ∈ vectorSpan (φ G').
    -- What about two points u₁, u₂ ∈ G' with cW u₁ < t₀ and cW u₂ < t₀?
    -- Wait: G' = G ∩ {cW ≤ t₀} where G ∈ nonemptyFacesE Q has a vertex y_+ ∈ G with cW y_+ > t₀!!
    -- For ANY x ∈ G' with cW x < t₀, the segment [x, y_+] hits {cW = t₀} at p(x) ∈ φ G'!!
    -- And x - w₁ is a linear combination of (p(x) - w₁) and (y_+ - w₁), wait: that expresses ALL of vectorSpan G'
    -- as vectorSpan (φ G') ⊔ ℝ ∙ (y_+ - w₁)!!
    have hG'face : G' ∈ nonemptyFacesE K := hfinF_K.mem_toFinset.mp hG'mem.1
    obtain ⟨G, hGQ, hG'_eq⟩ := hlift hG'face ⟨w₂, hw₂, hw₂_lt⟩
    -- G has a vertex y_+ with cW y_+ > t₀ (because w₁ ∈ G has cW w₁ = t₀ and no vertex of Q has cW = t₀!)
    have hex_pos : ∃ y₁ ∈ G, t₀ < cW y₁ := by
      by_contra hall; push Not at hall
      have hGP := face_isPolytope hQ hGQ
      have hfinG := verts_finite hGP
      have hw₁G : w₁ ∈ G := (hG'_eq ▸ hw₁).1
      rw [← convexHull_verts_eq hGP, mem_convexHull_iff_exists_finset_sum hfinG] at hw₁G
      obtain ⟨c, hc0, hc1, hsum⟩ := hw₁G
      have hlt_all : ∀ u ∈ hfinG.toFinset, cW u < t₀ := by
        intro u hu
        have huG : u ∈ verts G := hfinG.mem_toFinset.mp hu
        have huQ : u ∈ verts Q := ((verts_of_face hGQ) ▸ huG).1
        exact lt_of_le_of_ne (hall u (extremePoints_subset huG)) (havoid u huQ)
      have hsum_lt : ∑ u ∈ hfinG.toFinset, c u * cW u < ∑ u ∈ hfinG.toFinset, c u * t₀ := by
        obtain ⟨u₀, hu₀, hcu₀⟩ : ∃ u₀ ∈ hfinG.toFinset, 0 < c u₀ := by
          by_contra h0; push Not at h0
          have : ∑ u ∈ hfinG.toFinset, c u ≤ 0 := Finset.sum_nonpos h0
          linarith
        apply Finset.sum_lt_sum
        · intro u hu; exact mul_le_mul_of_nonneg_left (hlt_all u hu).le (hc0 u hu)
        · exact ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hlt_all u₀ hu₀) hcu₀⟩
      have hc_w₁ : ∑ u ∈ hfinG.toFinset, c u * cW u = cW w₁ := by
        rw [← hsum, map_sum]; simp [map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, hc1, one_mul, hc_w₁, hw₁_eq] at hsum_lt
      exact lt_irrefl t₀ hsum_lt
    obtain ⟨y₁, hy₁G, hy₁_gt⟩ := hex_pos
    -- Prove vectorSpan G' ≤ vectorSpan (φ G') ⊔ ℝ ∙ (w₂ - w₁) AND vectorSpan G ≤ vectorSpan (φ G') ⊔ ℝ ∙ (y₁ - w₁)
    -- Specifically, for every x ∈ G', x - w₁ ∈ vectorSpan (φ G') ⊔ ℝ ∙ (y₁ - w₁)
    have hspan_sup : vectorSpan ℝ G' ≤ vectorSpan ℝ (φ G') ⊔ Submodule.span ℝ {y₁ - w₁} := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a - b ∈ _
      rw [show a - b = (a - w₁) - (b - w₁) by abel]
      have hmem1 : ∀ x ∈ G', x - w₁ ∈ vectorSpan ℝ (φ G') ⊔ Submodule.span ℝ {y₁ - w₁} := by
        intro x hx
        by_cases hcx : cW x = t₀
        · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ⟨hx, hcx⟩ ⟨hw₁, hw₁_eq⟩)
        · have hlt : cW x < t₀ := lt_of_le_of_ne (hG'face.2.subset hx).2 hcx
          have hdiff : 0 < cW y₁ - cW x := by linarith
          let α := (t₀ - cW x) / (cW y₁ - cW x)
          have hα0 : 0 < α := div_pos (by linarith) hdiff
          have hα1 : α < 1 := (div_lt_one hdiff).mpr (by linarith)
          let p := (1 - α) • x + α • y₁
          have hpG : p ∈ G := (isPolytope_convex (face_isPolytope hQ hGQ))
            (hG'_eq ▸ hx).1 hy₁G (by linarith) hα0.le (by ring)
          have hcp : cW p = t₀ := by
            dsimp [p, α]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            field_simp [hdiff.ne']; ring
          have hpφ : p ∈ φ G' := ⟨hG'_eq.symm ▸ ⟨hpG, hcp.le⟩, hcp⟩
          have h1mα : 1 - α ≠ 0 := by linarith
          have hx_decomp : x - w₁ = (1 - α)⁻¹ • (p - w₁) + (-(α / (1 - α))) • (y₁ - w₁) := by
            dsimp [p]
            have h1 : (1 - α)⁻¹ * (1 - α) = 1 := inv_mul_cancel₀ h1mα
            have h2 : (1 - α)⁻¹ * α - α / (1 - α) = 0 := by field_simp [h1mα]; ring
            have h3 : -(1 - α)⁻¹ + α / (1 - α) = -1 := by field_simp [h1mα]; ring
            symm
            calc (1 - α)⁻¹ • ((1 - α) • x + α • y₁ - w₁) + (-(α / (1 - α))) • (y₁ - w₁)
                = ((1 - α)⁻¹ * (1 - α)) • x + ((1 - α)⁻¹ * α - α / (1 - α)) • y₁ +
                  (-(1 - α)⁻¹ + α / (1 - α)) • w₁ := by module
              _ = x - w₁ := by rw [h1, h2, h3]; module
          rw [hx_decomp]
          exact Submodule.add_mem_sup
            ((vectorSpan ℝ (φ G')).smul_mem _ (vsub_mem_vectorSpan ℝ hpφ ⟨hw₁, hw₁_eq⟩))
            ((Submodule.span ℝ {y₁ - w₁}).smul_mem _ (Submodule.subset_span (mem_singleton _)))
      exact sub_mem (hmem1 a ha) (hmem1 b hb)
    -- Therefore finrank (vectorSpan G') ≤ finrank (vectorSpan (φ G')) + 1
    have hupper : faceDim G' ≤ faceDim (φ G') + 1 := by
      have h1 := Submodule.finrank_mono hspan_sup
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (φ G')) (Submodule.span ℝ {y₁ - w₁})
      have h3 : Module.finrank ℝ (Submodule.span ℝ {y₁ - w₁}) ≤ 1 := by
        by_cases h0 : y₁ - w₁ = 0
        · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]
      unfold faceDim
      omega
    -- And strict inequality φ G' ⊂ G' gives faceDim (φ G') < faceDim G'!
    have hφ_face_K : φ G' ∈ nonemptyFacesE K :=
      hfinF_K.mem_toFinset.mp (Finset.mem_filter.mp (hφ_maps G' hG')).1
    have hss : φ G' ⊂ G' := ssubset_iff_subset_ne.mpr ⟨fun _ h => h.1, fun heq => by
      have : w₂ ∈ φ G' := heq.symm ▸ hw₂
      linarith [this.2]⟩
    have hlower : faceDim (φ G') < faceDim G' := faceDim_lt_of_ssubset hK hG'face hφ_face_K hss
    omega
  -- Prove φ is injective on FC and surjective onto FB!
  have hφ_inj : InjOn φ (FC : Set (Set W)) := by
    intro G₁' hG₁' G₂' hG₂' heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hG₁')
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hG₂')
    have hF1 : G₁' ∈ nonemptyFacesE K := hfinF_K.mem_toFinset.mp h1.1
    have hF2 : G₂' ∈ nonemptyFacesE K := hfinF_K.mem_toFinset.mp h2.1
    obtain ⟨w₁, hw₁, hw₁_lt⟩ := h1.2.1
    obtain ⟨w₂, hw₂, hw₂_lt⟩ := h2.2.1
    obtain ⟨G₁, hG₁Q, hG₁_eq⟩ := hlift hF1 ⟨w₁, hw₁, hw₁_lt⟩
    obtain ⟨G₂, hG₂Q, hG₂_eq⟩ := hlift hF2 ⟨w₂, hw₂, hw₂_lt⟩
    -- Look at G₁ ∩ G₂: contains φ G₁' = φ G₂' (nonempty!), so G₁ ∩ G₂ ∈ nonemptyFacesE Q
    -- Since φ G₁' ⊆ {cW = t₀} and G₁ ∩ G₂ has no vertices on {cW = t₀}, G₁ ∩ G₂ must meet {cW < t₀}!
    -- Thus (G₁ ∩ G₂) ∩ {cW ≤ t₀} ∈ FC with φ = φ G₁', so faceDim (G₁ ∩ G₂ ∩ {cW ≤ t₀}) = faceDim (φ G₁') + 1 = faceDim G₁' = faceDim G₂'!
    obtain ⟨p, hp⟩ := h1.2.2
    have hp_φ2 : p ∈ φ G₂' := heq ▸ (⟨hp.1, hp.2⟩ : p ∈ φ G₁')
    have hp12 : p ∈ G₁ ∩ G₂ := ⟨(hG₁_eq ▸ hp.1).1, (hG₂_eq ▸ hp_φ2.1).1⟩
    have hG12 : G₁ ∩ G₂ ∈ nonemptyFacesE Q := inter_mem_nonemptyFacesE hG₁Q hG₂Q ⟨p, hp12⟩
    have hG12_neg : ∃ x ∈ G₁ ∩ G₂, cW x < t₀ := by
      by_contra hall; push Not at hall
      have hGP := face_isPolytope hQ hG12
      have hfinG := verts_finite hGP
      have hp_conv := hp12
      rw [← convexHull_verts_eq hGP, mem_convexHull_iff_exists_finset_sum hfinG] at hp_conv
      obtain ⟨c, hc0, hc1, hsum⟩ := hp_conv
      have hgt_all : ∀ u ∈ hfinG.toFinset, t₀ < cW u := by
        intro u hu
        have huG := hfinG.mem_toFinset.mp hu
        have huQ : u ∈ verts Q := ((verts_of_face hG12) ▸ huG).1
        exact lt_of_le_of_ne (hall u (extremePoints_subset huG)) (havoid u huQ).symm
      have hsum_gt : ∑ u ∈ hfinG.toFinset, c u * t₀ < ∑ u ∈ hfinG.toFinset, c u * cW u := by
        obtain ⟨u₀, hu₀, hcu₀⟩ : ∃ u₀ ∈ hfinG.toFinset, 0 < c u₀ := by
          by_contra h0; push Not at h0
          have : ∑ u ∈ hfinG.toFinset, c u ≤ 0 := Finset.sum_nonpos h0
          linarith
        apply Finset.sum_lt_sum
        · intro u hu; exact mul_le_mul_of_nonneg_left (hgt_all u hu).le (hc0 u hu)
        · exact ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hgt_all u₀ hu₀) hcu₀⟩
      have hcp : ∑ u ∈ hfinG.toFinset, c u * cW u = cW p := by
        rw [← hsum, map_sum]; simp [map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, hc1, one_mul, hcp, hp.2] at hsum_gt
      exact lt_irrefl t₀ hsum_gt
    obtain ⟨x₀, hx₀12, hx₀_lt⟩ := hG12_neg
    have hx₀_inter : x₀ ∈ G₁' ∩ G₂' := ⟨hG₁_eq.symm ▸ ⟨hx₀12.1, hx₀_lt.le⟩, hG₂_eq.symm ▸ ⟨hx₀12.2, hx₀_lt.le⟩⟩
    have hF12 : G₁' ∩ G₂' ∈ nonemptyFacesE K := inter_mem_nonemptyFacesE hF1 hF2 ⟨x₀, hx₀_inter⟩
    have hF12_C : G₁' ∩ G₂' ∈ FC := by
      refine Finset.mem_filter.mpr ⟨hfinF_K.mem_toFinset.mpr hF12, ⟨x₀, hx₀_inter, hx₀_lt⟩,
        ⟨p, ⟨hp.1, hp_φ2.1⟩, hp.2⟩⟩
    have hφ12 : φ (G₁' ∩ G₂') = φ G₁' := by
      ext w; simp only [φ, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨⟨h, _⟩, hc⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩
        have hw2 : w ∈ φ G₂' := heq ▸ (⟨h, hc⟩ : w ∈ φ G₁')
        exact ⟨⟨h, hw2.1⟩, hc⟩
    have hd1 := hφ_dim G₁' (Finset.mem_coe.mp hG₁')
    have hd2 := hφ_dim G₂' (Finset.mem_coe.mp hG₂')
    have hd12 := hφ_dim (G₁' ∩ G₂') hF12_C
    rw [hφ12] at hd12
    rw [heq] at hd1 hd12
    have heq1 : G₁' ∩ G₂' = G₁' := by
      by_contra hne
      have hlt := faceDim_lt_of_ssubset hK hF1 hF12 (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hne⟩)
      omega
    have heq2 : G₁' ∩ G₂' = G₂' := by
      by_contra hne
      have hlt := faceDim_lt_of_ssubset hK hF2 hF12 (ssubset_iff_subset_ne.mpr ⟨inter_subset_right, hne⟩)
      omega
    exact heq1.symm.trans heq2
  have hφ_surj : ∀ H' ∈ FB, ∃ G' ∈ FC, φ G' = H' := by
    intro H' hH'
    have hH'mem := Finset.mem_filter.mp hH'
    have hH'face : H' ∈ nonemptyFacesE K := hfinF_K.mem_toFinset.mp hH'mem.1
    -- Take the minimal face G of Q containing H'
    let above : Finset (Set W) := hfinF_Q.toFinset.filter (fun F => H' ⊆ F)
    have habove_ne : above.Nonempty :=
      ⟨Q, Finset.mem_filter.mpr ⟨hfinF_Q.mem_toFinset.mpr ⟨hintQ.mono interior_subset, IsExposed.refl Q⟩,
        fun _ hw => (hH'face.2.subset hw).1⟩⟩
    let G : Set W := ⋂ F ∈ above, F
    have hH'subG : H' ⊆ G := Set.subset_iInter₂ fun F hF => (Finset.mem_filter.mp hF).2
    have hGQ : G ∈ nonemptyFacesE Q :=
      sInter_finset_mem_nonemptyFacesE above habove_ne
        (fun F hF => hfinF_Q.mem_toFinset.mp (Finset.mem_filter.mp hF).1)
        (hH'face.1.mono hH'subG)
    -- G has a point with cW < t₀ (because H' ⊆ G ∩ {cW = t₀} is nonempty and verts Q avoids {cW = t₀})
    have hG_neg : ∃ x ∈ G, cW x < t₀ := by
      by_contra hall; push Not at hall
      have hGP := face_isPolytope hQ hGQ
      have hfinG := verts_finite hGP
      obtain ⟨p, hpH'⟩ := hH'face.1
      have hp_conv := hH'subG hpH'
      rw [← convexHull_verts_eq hGP, mem_convexHull_iff_exists_finset_sum hfinG] at hp_conv
      obtain ⟨c, hc0, hc1, hsum⟩ := hp_conv
      have hgt_all : ∀ u ∈ hfinG.toFinset, t₀ < cW u := by
        intro u hu
        have huG := hfinG.mem_toFinset.mp hu
        have huQ : u ∈ verts Q := ((verts_of_face hGQ) ▸ huG).1
        exact lt_of_le_of_ne (hall u (extremePoints_subset huG)) (havoid u huQ).symm
      have hsum_gt : ∑ u ∈ hfinG.toFinset, c u * t₀ < ∑ u ∈ hfinG.toFinset, c u * cW u := by
        obtain ⟨u₀, hu₀, hcu₀⟩ : ∃ u₀ ∈ hfinG.toFinset, 0 < c u₀ := by
          by_contra h0; push Not at h0
          have : ∑ u ∈ hfinG.toFinset, c u ≤ 0 := Finset.sum_nonpos h0
          linarith
        apply Finset.sum_lt_sum
        · intro u hu; exact mul_le_mul_of_nonneg_left (hgt_all u hu).le (hc0 u hu)
        · exact ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hgt_all u₀ hu₀) hcu₀⟩
      have hcp : ∑ u ∈ hfinG.toFinset, c u * cW u = cW p := by
        rw [← hsum, map_sum]; simp [map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, hc1, one_mul, hcp, hH'mem.2 p hpH'] at hsum_gt
      exact lt_irrefl t₀ hsum_gt
    let G' : Set W := {w ∈ G | cW w ≤ t₀}
    have hG'_face : G' ∈ nonemptyFacesE K := by
      obtain ⟨x, hxG, hx_lt⟩ := hG_neg
      refine ⟨⟨x, hxG, hx_lt.le⟩, fun _ => ?_⟩
      obtain ⟨lG, hG_eq⟩ := hGQ.2 hGQ.1
      refine ⟨lG, ?_⟩
      ext w
      simp only [G', mem_setOf_eq]
      constructor
      · rintro ⟨hwG, hwc⟩
        rw [hG_eq] at hwG
        exact ⟨⟨hwG.1, hwc⟩, fun y hyK => hwG.2 y hyK.1⟩
      · rintro ⟨⟨hwQ, hwc⟩, hmax⟩
        have hx_le : lG x ≤ lG w := hmax x ⟨hGQ.2.subset hxG, hx_lt.le⟩
        rw [hG_eq] at hxG ⊢
        exact ⟨⟨hwQ, fun y hyQ => (hxG.2 y hyQ).trans hx_le⟩, hwc⟩
    have hG'_C : G' ∈ FC := by
      obtain ⟨p, hpH'⟩ := hH'face.1
      obtain ⟨x, hxG, hx_lt⟩ := hG_neg
      exact Finset.mem_filter.mpr ⟨hfinF_K.mem_toFinset.mpr hG'_face,
        ⟨x, ⟨hxG, hx_lt.le⟩, hx_lt⟩,
        ⟨p, ⟨hH'subG hpH', (hH'mem.2 p hpH').le⟩, hH'mem.2 p hpH'⟩⟩
    -- Prove φ G' = H' using the relative interior point b of H'!
    have hφ_eq : φ G' = H' := by
      apply Set.Subset.antisymm
      · obtain ⟨b, hbH', hb_min, _⟩ := barycenter_notMem_proper_face hK hH'face
        -- Show b is in the relative interior of G (in fact, any face F of Q with F ⊆ G and b ∈ F equals G!)
        have hb_relint : ∀ w ∈ G, ∃ δ : ℝ, 0 < δ ∧ b + δ • (b - w) ∈ G := by
          obtain ⟨bG, hbGG, hbG_min, hbG_ext⟩ := barycenter_notMem_proper_face hQ hGQ
          -- Actually, ANY point b ∈ G not in any proper face of G is in the relative interior of G!
          -- Wait: by face_embed_subspace hQ hGQ, G ≅ GW ⊆ vectorSpan G with 0 ∈ interior GW;
          -- if b_W ∉ interior GW, then by Hahn-Banach separation of b_W from interior GW,
          -- there is a proper face of G containing b!
          obtain ⟨xG, GW, hxGG, hGW_poly, h0_GW, hG_img, hbijG, _⟩ := face_embed_subspace hQ hGQ
          have hbG : b ∈ G := hH'subG hbH'
          rw [hG_img] at hbG
          obtain ⟨bW, hbWGW, hbW_eq⟩ := hbG
          have hbW_int : bW ∈ interior GW := by
            by_contra hnot
            obtain ⟨lW, hlt_int⟩ := geometric_hahn_banach_open_point
              (isPolytope_convex hGW_poly).interior isOpen_interior hnot
            have hlW_le : ∀ u ∈ GW, lW u ≤ lW bW := by
              intro u hu
              -- closure (interior GW) = GW since GW is closed, convex, and 0 ∈ interior GW!
              have hcl : u ∈ closure (interior GW) := by
                rw [Metric.mem_closure_iff]
                intro r hr
                -- (1 - t) • u + t • 0 ∈ interior GW for small t > 0
                obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_GW)
                let t := min (1 / 2) (r / (2 * (‖u‖ + 1)))
                have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
                have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
                refine ⟨(1 - t) • u, ?_, ?_⟩
                · refine mem_interior.mpr ⟨Metric.ball ((1 - t) • u) (t * ρ), ?_,
                    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht0 hρ)⟩
                  intro y hy
                  rw [Metric.mem_ball, dist_eq_norm] at hy
                  have hz : t⁻¹ • (y - (1 - t) • u) ∈ GW := by
                    apply hball
                    rw [Metric.mem_ball, dist_zero_right, norm_smul,
                      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
                    calc t⁻¹ * ‖y - (1 - t) • u‖ < t⁻¹ * (t * ρ) :=
                          mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
                      _ = ρ := inv_mul_cancel_left₀ ht0.ne' ρ
                  have hy_eq : y = (1 - t) • u + t • (t⁻¹ • (y - (1 - t) • u)) := by
                    rw [smul_inv_smul₀ ht0.ne']; abel
                  rw [hy_eq]
                  exact (isPolytope_convex hGW_poly) hu hz (by linarith) ht0.le (by ring)
                · rw [dist_eq_norm]
                  have hsub : u - (1 - t) • u = t • u := by module
                  rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
                  have ht2 : t ≤ r / (2 * (‖u‖ + 1)) := min_le_right _ _
                  have hden : 0 < 2 * (‖u‖ + 1) := by positivity
                  calc t * ‖u‖ ≤ r / (2 * (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)
                    _ < r := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg u]
              have hcl_le : u ∈ {z | lW z ≤ lW bW} :=
                (isClosed_le lW.continuous continuous_const).closure_subset_iff.mpr
                  (fun z hz => (hlt_int z hz).le) hcl
              exact hcl_le
            let FW : Set (vectorSpan ℝ G) := lW.toExposed GW
            have hbW_FW : bW ∈ FW := ⟨hbWGW, hlW_le⟩
            have hFW_ne : FW ≠ GW := by
              intro heq
              have h0_FW : (0 : vectorSpan ℝ G) ∈ FW := heq.symm ▸ interior_subset h0_GW
              linarith [hlt_int 0 h0_GW, h0_FW.2 bW hbWGW]
            have hFW_face : FW ∈ nonemptyFacesE GW := ⟨⟨bW, hbW_FW⟩, ContinuousLinearMap.toExposed.isExposed⟩
            have hF_Q := hbijG.mapsTo hFW_face
            let F := (fun w : vectorSpan ℝ G => xG + (w : W)) '' FW
            have hbF : b ∈ F := ⟨bW, hbW_FW, hbW_eq⟩
            -- Since b ∈ F and b is barycenter of H', H' ⊆ F (as F ∩ K is a face of K containing b!)
            have hFK_face : F ∩ H' ∈ nonemptyFacesE K := by
              have hFK : F ∩ {w | cW w ≤ t₀} ∈ nonemptyFacesE K := by
                obtain ⟨lF, hF_eq⟩ := hF_Q.1.2 hF_Q.1.1
                refine ⟨⟨b, hbF, (hH'mem.2 b hbH').le⟩, fun _ => ⟨lF, ?_⟩⟩
                ext w; simp only [mem_inter_iff, mem_setOf_eq]
                constructor
                · rintro ⟨hwF, hwc⟩
                  have hwF' : w ∈ {x ∈ Q | ∀ y ∈ Q, lF y ≤ lF x} := hF_eq ▸ hwF
                  exact ⟨⟨hwF'.1, hwc⟩, fun y hyK => hwF'.2 y hyK.1⟩
                · rintro ⟨⟨hwQ, hwc⟩, hmax⟩
                  have hb_le : lF b ≤ lF w := hmax b ⟨hF_Q.1.2.subset hbF, (hH'mem.2 b hbH').le⟩
                  have hbF' : b ∈ {x ∈ Q | ∀ y ∈ Q, lF y ≤ lF x} := hF_eq ▸ hbF
                  have hwF' : w ∈ F := by dsimp only [F]; rw [hF_eq]; exact ⟨hwQ, fun y hyQ => (hbF'.2 y hyQ).trans hb_le⟩
                  exact ⟨hwF', hwc⟩
              have heq_inter : F ∩ H' = (F ∩ {w | cW w ≤ t₀}) ∩ H' := by
                ext w; simp only [mem_inter_iff, mem_setOf_eq]
                exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (hH'mem.2 w h2).le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
              rw [heq_inter]
              exact inter_mem_nonemptyFacesE hFK hH'face ⟨b, ⟨hbF, (hH'mem.2 b hbH').le⟩, hbH'⟩
            have hH'_sub_F : H' ⊆ F := by
              have heq := hb_min (F ∩ H') hFK_face inter_subset_right ⟨hbF, hbH'⟩
              rw [← heq]; exact inter_subset_left
            -- By minimality of G = ⋂_{F' ∈ above} F', G ⊆ F!
            have hG_sub_F : G ⊆ F :=
              Set.iInter₂_subset F (Finset.mem_filter.mpr ⟨hfinF_Q.mem_toFinset.mpr hF_Q.1, hH'_sub_F⟩)
            have hFG_eq : F = G := Set.Subset.antisymm hF_Q.2 hG_sub_F
            -- Hence FW = GW, contradicting hFW_ne!
            apply hFW_ne
            have hGW_face : GW ∈ nonemptyFacesE GW := ⟨⟨0, interior_subset h0_GW⟩, IsExposed.refl GW⟩
            exact hbijG.injOn hFW_face hGW_face (hFG_eq.trans hG_img)
          -- Now bW ∈ interior GW easily gives b + δ • (b - w) ∈ G!
          intro w hwG
          rw [hG_img] at hwG
          obtain ⟨u, huGW, rfl⟩ := hwG
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hbW_int)
          by_cases hbu : bW = u
          · refine ⟨1, zero_lt_one, ?_⟩
            rw [← hbW_eq, hbu]
            have huG : xG + (u : W) ∈ G := hG_img.ge ⟨u, huGW, rfl⟩
            simpa using huG
          · have hnd : 0 < ‖bW - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbu)
            let δ := r / (2 * ‖bW - u‖)
            have hδ : 0 < δ := by positivity
            refine ⟨δ, hδ, ?_⟩
            have hmem : bW + δ • (bW - u) ∈ GW := by
              apply hball
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hδ.le]
              have : δ * ‖bW - u‖ = r / 2 := by
                dsimp [δ]; rw [div_mul_eq_mul_div]
                have hne2 : (2 : ℝ) * ‖(bW : W) - (u : W)‖ ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hnd.ne')
                rw [div_eq_div_iff hne2 two_ne_zero]; ring
              linarith
            have hpt : b + δ • (b - (xG + (u : W))) ∈ (fun w : vectorSpan ℝ G => xG + (w : W)) '' GW := by
              refine ⟨bW + δ • (bW - u), hmem, ?_⟩
              rw [← hbW_eq]
              change xG + ((bW : W) + δ • ((bW : W) - (u : W))) =
                xG + (bW : W) + δ • ((xG + (bW : W)) - (xG + (u : W)))
              module
            exact hG_img.ge hpt
        -- Now take any w ∈ φ G' and prove w ∈ H'!
        intro w ⟨⟨hwG, _⟩, hcw⟩
        obtain ⟨δ, hδ, hmemG⟩ := hb_relint w hwG
        have hmemK : b + δ • (b - w) ∈ K := by
          refine ⟨hGQ.2.subset hmemG, ?_⟩
          rw [map_add, map_smul, map_sub, smul_eq_mul, hH'mem.2 b hbH', hcw, sub_self, mul_zero, add_zero]
        obtain ⟨f, hH'_eq⟩ := hH'face.2 hH'face.1
        rw [hH'_eq] at hbH' ⊢
        have h1 : f w ≤ f b := hbH'.2 w ⟨hGQ.2.subset hwG, hcw.le⟩
        have h2 : f (b + δ • (b - w)) ≤ f b := hbH'.2 _ hmemK
        rw [map_add, map_smul, map_sub, smul_eq_mul] at h2
        have hfw : f w = f b := by nlinarith
        exact ⟨⟨hGQ.2.subset hwG, hcw.le⟩, fun y hyK => hfw.symm ▸ hbH'.2 y hyK⟩
      · intro w hwH'
        exact ⟨⟨hH'subG hwH', (hH'mem.2 w hwH').le⟩, hH'mem.2 w hwH'⟩
    exact ⟨G', hG'_C, hφ_eq⟩
  -- Step 4: FB and FC cancel in the alternating sum!
  have hcancel : (∑ G' ∈ FB, (-1 : ℤ) ^ faceDim G') + (∑ G' ∈ FC, (-1 : ℤ) ^ faceDim G') = 0 := by
    have hFB_eq : ∑ G' ∈ FB, (-1 : ℤ) ^ faceDim G' = ∑ G' ∈ FC, (-1 : ℤ) ^ faceDim (φ G') := by
      symm
      apply Finset.sum_bij (fun G' _ => φ G')
      · exact hφ_maps
      · intro a ha b hb h; exact hφ_inj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
      · intro b hb; obtain ⟨a, ha, rfl⟩ := hφ_surj b hb; exact ⟨a, ha, rfl⟩
      · intro _ _; rfl
    rw [hFB_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro G' hG'
    rw [← hφ_dim G' hG', pow_succ]
    ring
  refine ⟨K, hK, hintK, ?_⟩
  rw [hClassA]
  change ∑ G' ∈ FA, (-1 : ℤ) ^ faceDim G' = _
  rw [hpart_K, Finset.sum_union hdisj_AB, Finset.sum_union hdisj_BC, hcancel, add_zero]

end Section3_EulerFormula

section Section3_EulerMain

open scoped Classical

/-- **Euler–Poincaré Formula** for every convex `d`-polytope in any `d`-dimensional real inner
product space: `∑_{F ∈ nonemptyFacesE P} (-1)^(dim F) = 1`. -/
theorem euler_polytope (d : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {P : Set E} (hP : IsPolytope P), (interior P).Nonempty →
        ∑ F ∈ (nonemptyFacesE_finite hP).toFinset, (-1 : ℤ) ^ faceDim F = 1 := by
  induction d with
  | zero =>
    intro E _ _ _ hd P hP hint
    classical
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    obtain ⟨x₀, hx₀⟩ := hint
    have hPun : P = Set.univ := Set.eq_univ_of_forall fun x =>
      (Subsingleton.elim x x₀).symm ▸ interior_subset hx₀
    have hfaces : (nonemptyFacesE_finite hP).toFinset = {P} := by
      ext F
      simp only [Finite.mem_toFinset, Finset.mem_singleton]
      constructor
      · intro hF
        obtain ⟨y, hy⟩ := hF.1
        ext z
        exact ⟨fun hz => hF.2.subset hz, fun _ => (Subsingleton.elim z y).symm ▸ hy⟩
      · rintro rfl; exact ⟨⟨x₀, interior_subset hx₀⟩, IsExposed.refl _⟩
    rw [hfaces, Finset.sum_singleton, faceDim_eq_finrank_of_interior_nonempty ⟨x₀, hx₀⟩, hd, pow_zero]
  | succ d ih =>
    intro E _ _ _ hd P hP hint
    classical
    have hfinV := verts_finite hP
    have hfinF := nonemptyFacesE_finite hP
    have hVne : hfinV.toFinset.Nonempty := by
      have : (verts P).Nonempty := (isPolytope_isCompact hP).extremePoints_nonempty (hint.mono interior_subset)
      simpa using this
    obtain ⟨c, hc_inj⟩ := exists_injOn_functional hfinV.toFinset
    -- For every face F ∈ nonemptyFacesE P, define m(F) = unique vertex of F maximizing c
    have hex_max : ∀ F : Set E, F ∈ hfinF.toFinset →
        ∃ v ∈ hfinV.toFinset, v ∈ F ∧ ∀ u ∈ verts P ∩ F, c u ≤ c v := by
      intro F hF
      have hF' := hfinF.mem_toFinset.mp hF
      have hFP := face_isPolytope hP hF'
      have hfinVF := verts_finite hFP
      have hneVF : hfinVF.toFinset.Nonempty := by
        have : (verts F).Nonempty := (isPolytope_isCompact hFP).extremePoints_nonempty hF'.1
        simpa using this
      obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image hfinVF.toFinset c hneVF
      have hv_inter : v ∈ verts P ∩ F := (verts_of_face hF') ▸ hfinVF.mem_toFinset.mp hv_mem
      refine ⟨v, hfinV.mem_toFinset.mpr hv_inter.1, hv_inter.2, fun u hu => ?_⟩
      exact hv_max u (hfinVF.mem_toFinset.mpr ((verts_of_face hF').symm ▸ hu))
    let maxV : Set E → E := fun F =>
      if h : F ∈ hfinF.toFinset then (hex_max F h).choose else 0
    have hmaxV_spec : ∀ F (h : F ∈ hfinF.toFinset),
        maxV F ∈ hfinV.toFinset ∧ maxV F ∈ F ∧ ∀ u ∈ verts P ∩ F, c u ≤ c (maxV F) := by
      intro F h; dsimp [maxV]; rw [dif_pos h]; exact (hex_max F h).choose_spec
    -- Group sum by v = maxV F
    have hgroup : ∑ F ∈ hfinF.toFinset, (-1 : ℤ) ^ faceDim F =
        ∑ v ∈ hfinV.toFinset, ∑ F ∈ hfinF.toFinset.filter (fun F => maxV F = v), (-1 : ℤ) ^ faceDim F := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := maxV) (t := hfinV.toFinset)]
      intro F hF; exact (hmaxV_spec F hF).1
    rw [hgroup]
    -- Global minimizer v_min of c on verts P
    obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := Finset.exists_min_image hfinV.toFinset c hVne
    -- Split off v_min: fiber at v_min is ONLY {{v_min}}, giving +1; every other v ≠ v_min gives 0!
    rw [Finset.sum_eq_single v_min]
    · -- Fiber at v_min is {{v_min}}
      have hfib_min : hfinF.toFinset.filter (fun F => maxV F = v_min) = {{v_min}} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hF, hm⟩
          have hF' := hfinF.mem_toFinset.mp hF
          have hspec := hmaxV_spec F hF
          rw [hm] at hspec
          have hverts_eq : verts P ∩ F = {v_min} := by
            ext u
            simp only [mem_inter_iff, mem_singleton_iff]
            constructor
            · rintro ⟨huP, huF⟩
              have h1 : c u ≤ c v_min := hspec.2.2 u ⟨huP, huF⟩
              have h2 : c v_min ≤ c u := hv_min_le u (hfinV.mem_toFinset.mpr huP)
              exact hc_inj (Finset.mem_coe.mpr (hfinV.mem_toFinset.mpr huP))
                (Finset.mem_coe.mpr hv_min_mem) (le_antisymm h1 h2)
            · rintro rfl; exact ⟨hfinV.mem_toFinset.mp hv_min_mem, hspec.2.1⟩
          rw [face_eq_convexHull_verts hP hF', hverts_eq, convexHull_singleton]
        · rintro rfl
          have hsing : ({v_min} : Set E) ∈ hfinF.toFinset :=
            hfinF.mem_toFinset.mpr ⟨singleton_nonempty v_min,
              isExposed_singleton_of_mem_verts hP (hfinV.mem_toFinset.mp hv_min_mem)⟩
          refine ⟨hsing, ?_⟩
          exact mem_singleton_iff.mp (hmaxV_spec {v_min} hsing).2.1
      rw [hfib_min, Finset.sum_singleton]
      rw [faceDim, vectorSpan_singleton, finrank_bot, pow_zero]
    · -- For every v ∈ hfinV.toFinset with v ≠ v_min, fiber sum is 0!
      intro v hv_mem hv_ne
      have hv_vert : v ∈ verts P := hfinV.mem_toFinset.mp hv_mem
      have hv_sing_mem : ({v} : Set E) ∈ hfinF.toFinset.filter (fun F => maxV F = v) := by
        have hs : ({v} : Set E) ∈ hfinF.toFinset :=
          hfinF.mem_toFinset.mpr ⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv_vert⟩
        exact Finset.mem_filter.mpr ⟨hs, mem_singleton_iff.mp (hmaxV_spec {v} hs).2.1⟩
      -- Split {v} from the remaining faces in the fiber
      rw [← Finset.add_sum_erase _ _ hv_sing_mem]
      have hdim0 : (-1 : ℤ) ^ faceDim ({v} : Set E) = 1 := by
        rw [faceDim, vectorSpan_singleton, finrank_bot, pow_zero]
      rw [hdim0]
      -- Construct vertex figure at v
      obtain ⟨l, ε, p₀, PvW, hε_pos, _, hker_dim, hε_lt, hp₀_l, hPvW_poly, hintPvW,
        hPvW_iff, hverts_ray, hray_mem, hbij_vf, hdim_vf⟩ :=
        vertex_figure_data hP hint hv_vert (by omega)
      let W := LinearMap.ker l.toLinearMap
      let cW : StrongDual ℝ W := c.comp W.subtypeL
      let t₀ : ℝ := c v - c p₀
      have hcW_lt : ∀ w : W, cW w < t₀ ↔ c (p₀ + (w : E)) < c v := by
        intro w; change c (w : E) < c v - c p₀ ↔ _; rw [map_add]; constructor <;> intro h <;> linarith
      have havoid : ∀ q ∈ verts PvW, cW q ≠ t₀ := by
        intro q hq heq
        obtain ⟨u, huP, hune, hq_eq⟩ := hverts_ray q hq
        have hcu_eq : c (p₀ + (q : E)) = c v := by
          have : c (q : E) = c v - c p₀ := heq
          rw [map_add]; linarith
        rw [hq_eq, map_add, map_smul, map_sub, smul_eq_mul] at hcu_eq
        have hpos : 0 < ε / (l v - l u) := div_pos hε_pos (by linarith [hε_lt u huP hune])
        have hcuv : c u = c v := by nlinarith
        exact hune (hc_inj (Finset.mem_coe.mpr (hfinV.mem_toFinset.mpr huP))
          (Finset.mem_coe.mpr hv_mem) hcuv)
      have hneg_PvW : ∃ q ∈ PvW, cW q < t₀ := by
        have hv_min_P : v_min ∈ verts P := hfinV.mem_toFinset.mp hv_min_mem
        obtain ⟨q, hqPv, hq_eq⟩ := hray_mem v_min hv_min_P hv_ne.symm
        refine ⟨q, hqPv, (hcW_lt q).mpr ?_⟩
        rw [hq_eq, map_add, map_smul, map_sub, smul_eq_mul]
        have hpos : 0 < ε / (l v - l v_min) := div_pos hε_pos (by linarith [hε_lt v_min hv_min_P hv_ne.symm])
        have hlt_min : c v_min < c v := lt_of_le_of_ne (hv_min_le v hv_mem)
          (fun heq => hv_ne.symm (hc_inj (Finset.mem_coe.mpr hv_min_mem) (Finset.mem_coe.mpr hv_mem) heq))
        nlinarith
      -- Apply halfspace_truncation_euler_sum + IH on K!
      obtain ⟨K, hK, hintK, htrunc⟩ := halfspace_truncation_euler_sum hPvW_poly hintPvW cW t₀ havoid hneg_PvW
      have hIH : ∑ G' ∈ (nonemptyFacesE_finite hK).toFinset, (-1 : ℤ) ^ faceDim G' = 1 :=
        ih (by omega) hK hintK
      -- Biject the erased fiber with the negative faces of PvW!
      have hfinPv := nonemptyFacesE_finite hPvW_poly
      have hsum_neg :
          (∑ F ∈ (hfinF.toFinset.filter (fun F => maxV F = v)).erase {v}, (-1 : ℤ) ^ faceDim F) =
          -∑ G ∈ hfinPv.toFinset.filter (fun G => ∀ w ∈ G, cW w < t₀), (-1 : ℤ) ^ faceDim G := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_bij (fun F _ => {w : W | p₀ + (w : E) ∈ F})
        · -- MapsTo
          intro F hF
          have hF1 := Finset.mem_erase.mp hF
          have hF2 := Finset.mem_filter.mp hF1.2
          have hF_face := hfinF.mem_toFinset.mp hF2.1
          have hspec := hmaxV_spec F hF2.1
          rw [hF2.2] at hspec
          have hG_face := hbij_vf.mapsTo ⟨hF_face, hspec.2.1, hF1.1⟩
          refine Finset.mem_filter.mpr ⟨hfinPv.mem_toFinset.mpr hG_face, fun w hw => ?_⟩
          rw [hcW_lt]
          -- p₀ + w ∈ F is a convex combination of verts F, all of which have c ≤ c v,
          -- and since l(p₀ + w) = l v - ε < l v, weight on verts F \ {v} is positive!
          have hFP := face_isPolytope hP hF_face
          have hfinVF := verts_finite hFP
          have hw_conv : p₀ + (w : E) ∈ F := hw
          rw [← convexHull_verts_eq hFP, mem_convexHull_iff_exists_finset_sum hfinVF] at hw_conv
          obtain ⟨a, ha0, ha1, hsum⟩ := hw_conv
          have hle_all : ∀ u ∈ hfinVF.toFinset, c u ≤ c v := fun u hu =>
            hspec.2.2 u ((verts_of_face hF_face) ▸ hfinVF.mem_toFinset.mp hu)
          have hex_lt : ∃ u₀ ∈ hfinVF.toFinset, 0 < a u₀ ∧ c u₀ < c v := by
            by_contra hall; push Not at hall
            -- Every u with a u > 0 has c u = c v, hence u = v!
            have ha_zero : ∀ u ∈ hfinVF.toFinset, u ≠ v → a u = 0 := by
              intro u hu hne
              by_contra hnz
              have hpos : 0 < a u := lt_of_le_of_ne (ha0 u hu) (Ne.symm hnz)
              have hcu : c v ≤ c u := hall u hu hpos
              have huP : u ∈ verts P := ((verts_of_face hF_face) ▸ hfinVF.mem_toFinset.mp hu).1
              exact hne (hc_inj (Finset.mem_coe.mpr (hfinV.mem_toFinset.mpr huP))
                (Finset.mem_coe.mpr hv_mem) (le_antisymm (hle_all u hu) hcu))
            have hpw_eq_v : p₀ + (w : E) = v := by
              rw [← hsum]
              have hv_in : v ∈ hfinVF.toFinset :=
                hfinVF.mem_toFinset.mpr ((verts_of_face hF_face).symm ▸ ⟨hv_vert, hspec.2.1⟩)
              rw [Finset.sum_eq_single v (fun u hu hne => by rw [ha_zero u hu hne, zero_smul])
                (fun h => absurd hv_in h)]
              have hav1 : a v = 1 := by
                rw [← ha1, Finset.sum_eq_single v (fun u hu hne => ha_zero u hu hne)
                  (fun h => absurd hv_in h)]
              rw [hav1, one_smul]
            have := congrArg l hpw_eq_v
            have hlw : l (w : E) = 0 := w.2; rw [map_add, hp₀_l, hlw, add_zero] at this
            linarith
          obtain ⟨u₀, hu₀, hau₀, hcu₀⟩ := hex_lt
          have hsum_lt : ∑ u ∈ hfinVF.toFinset, a u * c u < ∑ u ∈ hfinVF.toFinset, a u * c v := by
            apply Finset.sum_lt_sum
            · intro u hu; exact mul_le_mul_of_nonneg_left (hle_all u hu) (ha0 u hu)
            · exact ⟨u₀, hu₀, mul_lt_mul_of_pos_left hcu₀ hau₀⟩
          have hc_eq : ∑ u ∈ hfinVF.toFinset, a u * c u = c (p₀ + (w : E)) := by
            rw [← hsum, map_sum]; simp [map_smul, smul_eq_mul]
          rw [← Finset.sum_mul, ha1, one_mul, hc_eq] at hsum_lt
          exact hsum_lt
        · -- InjOn
          intro F₁ hF₁ F₂ hF₂ h
          have h1 := Finset.mem_erase.mp hF₁; have h1' := Finset.mem_filter.mp h1.2
          have h2 := Finset.mem_erase.mp hF₂; have h2' := Finset.mem_filter.mp h2.2
          have hs1 := hmaxV_spec F₁ h1'.1; rw [h1'.2] at hs1
          have hs2 := hmaxV_spec F₂ h2'.1; rw [h2'.2] at hs2
          exact hbij_vf.injOn ⟨hfinF.mem_toFinset.mp h1'.1, hs1.2.1, h1.1⟩
            ⟨hfinF.mem_toFinset.mp h2'.1, hs2.2.1, h2.1⟩ h
        · -- SurjOn
          intro G hG
          have hG1 := Finset.mem_filter.mp hG
          obtain ⟨F, ⟨hF_face, hvF, hFne⟩, hFG_eq⟩ := hbij_vf.surjOn (hfinPv.mem_toFinset.mp hG1.1)
          have hF_in : F ∈ hfinF.toFinset := hfinF.mem_toFinset.mpr hF_face
          have hmax_v : maxV F = v := by
            have hspec := hmaxV_spec F hF_in
            by_contra hne
            -- maxV F ∈ verts P ∩ F \ {v} gives a point on ray in G with c ≥ c v!
            have hmP : maxV F ∈ verts P := hfinV.mem_toFinset.mp hspec.1
            have hmc_ge : c v ≤ c (maxV F) := hspec.2.2 v ⟨hv_vert, hvF⟩
            have hpos : 0 < l v - l (maxV F) := by linarith [hε_lt (maxV F) hmP hne]
            let t := ε / (l v - l (maxV F))
            have ht0 : 0 < t := div_pos hε_pos hpos
            have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith [hε_lt (maxV F) hmP hne])
            let y := (1 - t) • v + t • maxV F
            have hyF : y ∈ F := (isPolytope_convex (face_isPolytope hP hF_face)) hvF hspec.2.1
              (by linarith) ht0.le (by ring)
            have hyl : l y = l v - ε := by
              dsimp [y, t]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
              have : (1 - ε / (l v - l (maxV F))) * l v + ε / (l v - l (maxV F)) * l (maxV F) = l v - ε := by
                field_simp [hpos.ne']; ring
              exact this
            have hyW : y - p₀ ∈ W := by change l (y - p₀) = 0; rw [map_sub, hyl, hp₀_l, sub_self]
            have hwG : (⟨y - p₀, hyW⟩ : W) ∈ G := by
              rw [← hFG_eq]; change p₀ + (y - p₀) ∈ F; rwa [add_sub_cancel]
            have hlt_y : c y < c v := by
              have h1 := (hcW_lt ⟨y - p₀, hyW⟩).mp (hG1.2 ⟨y - p₀, hyW⟩ hwG)
              simpa [add_sub_cancel] using h1
            have hcy : c y = (1 - t) * c v + t * c (maxV F) := by
              dsimp [y]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            nlinarith
          exact ⟨F, Finset.mem_erase.mpr ⟨hFne, Finset.mem_filter.mpr ⟨hF_in, hmax_v⟩⟩, hFG_eq⟩
        · -- Term equality: (-1)^(faceDim F) = -(-1)^(faceDim G)
          intro F hF
          have h1 := Finset.mem_erase.mp hF; have h1' := Finset.mem_filter.mp h1.2
          have hs1 := hmaxV_spec F h1'.1; rw [h1'.2] at hs1
          have hd_eq := hdim_vf F (hfinF.mem_toFinset.mp h1'.1) hs1.2.1 h1.1
          rw [← hd_eq, pow_succ]
          ring
      rw [hsum_neg, htrunc, hIH]
      ring
    · intro hnot; exact absurd hv_min_mem hnot

section Section3_EulerCorollaries

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euler's formula in explicit `f`-vector form: `∑_{k < d} (-1)^k f_k(P) = 1 - (-1)^d`. -/
lemma euler_fNum {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty) :
    (∑ k ∈ Finset.range (Module.finrank ℝ E), (-1 : ℤ) ^ k * (fNum P k : ℤ)) =
      1 - (-1 : ℤ) ^ Module.finrank ℝ E := by
  classical
  let d := Module.finrank ℝ E
  have hfin := nonemptyFacesE_finite hP
  have heul := euler_polytope d rfl hP hint
  have hsplit : ∑ F ∈ hfin.toFinset, (-1 : ℤ) ^ faceDim F =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * ((hfin.toFinset.filter (fun F => faceDim F = k)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := faceDim) (t := Finset.range (d + 1))]
    · apply Finset.sum_congr rfl
      intro k _
      have : ∑ F ∈ hfin.toFinset.filter (fun F => faceDim F = k), (-1 : ℤ) ^ faceDim F =
          ∑ _F ∈ hfin.toFinset.filter (fun F => faceDim F = k), (-1 : ℤ) ^ k :=
        Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro F _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _))
  rw [hsplit, Finset.sum_range_succ] at heul
  have htop : (hfin.toFinset.filter (fun F => faceDim F = d)).card = 1 := by
    have heq : hfin.toFinset.filter (fun F => faceDim F = d) = {P} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hF, hdim⟩; exact (faceDim_eq_finrank_iff hP hint (hfin.mem_toFinset.mp hF)).mp hdim
      · rintro rfl; exact ⟨hfin.mem_toFinset.mpr ⟨hint.mono interior_subset, IsExposed.refl _⟩,
          faceDim_eq_finrank_of_interior_nonempty hint⟩
    rw [heq, Finset.card_singleton]
  rw [htop, Nat.cast_one, mul_one] at heul
  have hconv : ∀ k ∈ Finset.range d,
      ((hfin.toFinset.filter (fun F => faceDim F = k)).card : ℤ) = (fNum P k : ℤ) := by
    intro k _
    congr 1
    unfold fNum
    have hfk : ({F ∈ nonemptyFacesE P | faceDim F = k}).Finite := hfin.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hfk]
    congr 1
    ext F; simp
  have hsum_eq : ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * ((hfin.toFinset.filter (fun F => faceDim F = k)).card : ℤ) =
      ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (fNum P k : ℤ) :=
    Finset.sum_congr rfl fun k hk => by rw [hconv k hk]
  linarith

lemma euler_d2 {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hd : Module.finrank ℝ E = 2) : fNum P 0 = fNum P 1 := by
  have h := euler_fNum hP hint
  rw [hd, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  omega

lemma euler_d3 {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hd : Module.finrank ℝ E = 3) : fNum P 0 + fNum P 2 = fNum P 1 + 2 := by
  have h := euler_fNum hP hint
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  omega

lemma euler_d4 {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hd : Module.finrank ℝ E = 4) : fNum P 0 + fNum P 2 = fNum P 1 + fNum P 3 := by
  have h := euler_fNum hP hint
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  omega

end Section3_EulerCorollaries

end Section3_EulerMain

/-! ## Section 4: Central Symmetry, Incidence Bounds, Crosspolytope, Bipyramid, and `d = 2, 3` -/
section Section4_SymmetryAndLowDim

open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An origin-symmetric convex set with nonempty interior contains `0` in its interior. -/
lemma zero_mem_interior_of_symm {P : Set E} (hconv : Convex ℝ P) (hint : (interior P).Nonempty)
    (hsym : ∀ x ∈ P, -x ∈ P) : (0 : E) ∈ interior P := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  refine mem_interior.mpr ⟨Metric.ball 0 r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have h1 : x₀ + y ∈ P := hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy)
  have h2 : x₀ - y ∈ P := hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy)
  have h3 : -(x₀ - y) ∈ P := hsym _ h2
  have hmid : (1 / 2 : ℝ) • (x₀ + y) + (1 / 2 : ℝ) • (-(x₀ - y)) = y := by module
  rw [← hmid]
  exact hconv h1 h3 (by norm_num) (by norm_num) (by norm_num)

lemma polar_symm {P : Set E} (hsym : ∀ x ∈ P, -x ∈ P) :
    ∀ y ∈ polar P, -y ∈ polar P := by
  intro y hy x hxP
  rw [inner_neg_right, ← inner_neg_left]
  exact hy (-x) (hsym x hxP)

lemma neg_mem_verts_of_symm {P : Set E} (hsym : ∀ x ∈ P, -x ∈ P) {v : E} (hv : v ∈ verts P) :
    -v ∈ verts P := by
  refine ⟨hsym v hv.1, fun x hx y hy hopen => ?_⟩
  have hopen' : v ∈ openSegment ℝ (-x) (-y) := by
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hopen
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have := congrArg Neg.neg heq
    simpa [smul_neg, neg_add, add_comm] using this
  have h1 := hv.2 (hsym x hx) (hsym y hy) hopen'
  have := congrArg Neg.neg h1
  simpa using this

lemma neg_image_mem_nonemptyFacesE {P F : Set E} (hsym : ∀ x ∈ P, -x ∈ P)
    (hF : F ∈ nonemptyFacesE P) : (fun x => -x) '' F ∈ nonemptyFacesE P := by
  refine ⟨hF.1.image _, fun _ => ?_⟩
  obtain ⟨l, hF_eq⟩ := hF.2 hF.1
  refine ⟨-l, ?_⟩
  ext x
  simp only [mem_image, mem_setOf_eq, ContinuousLinearMap.neg_apply]
  constructor
  · rintro ⟨a, haF, rfl⟩
    rw [hF_eq] at haF
    refine ⟨hsym a haF.1, fun y hyP => ?_⟩
    have := haF.2 (-y) (hsym y hyP)
    rw [map_neg] at this ⊢
    linarith
  · rintro ⟨hxP, hmax⟩
    refine ⟨-x, ?_, neg_neg x⟩
    rw [hF_eq]
    refine ⟨hsym x hxP, fun y hyP => ?_⟩
    have := hmax (-y) (hsym y hyP)
    rw [map_neg] at this ⊢
    linarith

lemma neg_image_faceDim (F : Set E) : faceDim ((fun x => -x) '' F) = faceDim F := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.neg ℝ
  simpa [e] using linearEquiv_faceDim e F

/-- No proper face of an origin-symmetric polytope contains both `x` and `-x`, so `F ∩ (-F) = ∅`. -/
lemma disjoint_neg_face {P F : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hF : F ∈ nonemptyFacesE P) (hne : F ≠ P) :
    Disjoint F ((fun x => -x) '' F) := by
  rw [Set.disjoint_left]
  rintro x hxF ⟨y, hyF, hyx⟩
  have hneg : -x ∈ F := by rwa [← hyx, neg_neg]
  have h0F : (0 : E) ∈ F := by
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
    rw [← hmid]
    exact (hF.2.convex (isPolytope_convex hP)) hxF hneg (by norm_num) (by norm_num) (by norm_num)
  exact zero_notMem_proper_face h0 hF hne h0F

lemma neg_face_ne_self {P F : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hF : F ∈ nonemptyFacesE P) (hne : F ≠ P) :
    (fun x => -x) '' F ≠ F := by
  intro heq
  obtain ⟨x, hx⟩ := hF.1
  exact Set.disjoint_left.mp (disjoint_neg_face hP h0 hF hne) hx (heq.symm ▸ hx)

/-- Every proper `f_k(P)` (`k < d`) of an origin-symmetric `d`-polytope is even. -/
lemma even_fNum {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) {k : ℕ} (hk : k < Module.finrank ℝ E) :
    Even (fNum P k) := by
  have hfin := (nonemptyFacesE_finite hP).subset
    (fun F (h : F ∈ nonemptyFacesE P ∧ faceDim F = k) => h.1)
  let S := hfin.toFinset
  have hcard : fNum P k = S.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hcard]
  let inv : Set E → Set E := fun F => (fun x => -x) '' F
  have hmaps : ∀ F ∈ S, inv F ∈ S := by
    intro F hF
    have h1 := hfin.mem_toFinset.mp hF
    exact hfin.mem_toFinset.mpr ⟨neg_image_mem_nonemptyFacesE hsym h1.1, by rw [neg_image_faceDim]; exact h1.2⟩
  have hinv_inv : ∀ F, inv (inv F) = F := by
    intro F; dsimp [inv]; rw [Set.image_image]; simp
  have hno_fix : ∀ F ∈ S, inv F ≠ F := by
    intro F hF
    have h1 := hfin.mem_toFinset.mp hF
    have hne : F ≠ P := by
      intro heq
      have hdim : faceDim F = k := h1.2
      rw [heq, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hdim; omega
    exact neg_face_ne_self hP h0 h1.1 hne
  -- Strong induction on cardinality of a finset closed under a fixed-point-free involution
  have heven_inv : ∀ (n : ℕ) (A : Finset (Set E)), A.card = n →
      (∀ F ∈ A, inv F ∈ A) → (∀ F ∈ A, inv F ≠ F) → Even A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hAn hAmap hAfix
      by_cases hne : A.Nonempty
      · obtain ⟨F, hF⟩ := hne
        let B := (A.erase F).erase (inv F)
        have hF2 : inv F ∈ A.erase F := Finset.mem_erase.mpr ⟨hAfix F hF, hAmap F hF⟩
        have hBcard : B.card + 2 = A.card := by
          have h1 := Finset.card_erase_add_one hF2
          have h2 := Finset.card_erase_add_one hF
          dsimp [B]; omega
        have hBmap : ∀ G ∈ B, inv G ∈ B := by
          intro G hG
          have h1 := Finset.mem_erase.mp hG
          have h2 := Finset.mem_erase.mp h1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hAmap G h2.2⟩⟩
          · intro h; exact h2.1 (by have := congrArg inv h; rwa [hinv_inv, hinv_inv] at this)
          · intro h; exact h1.1 (by have := congrArg inv h; rwa [hinv_inv] at this)
        have hBfix : ∀ G ∈ B, inv G ≠ G := fun G hG =>
          hAfix G (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hG))
        obtain ⟨m, hm⟩ := ih B.card (by omega) B rfl hBmap hBfix
        exact ⟨m + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨0, rfl⟩
  exact heven_inv S.card S rfl hmaps hno_fix

/-- `f_0(P) = (verts P).ncard`. -/
lemma fNum_zero_eq_verts_ncard {P : Set E} (hP : IsPolytope P) :
    fNum P 0 = (verts P).ncard := by
  have hbij : BijOn (fun v : E => ({v} : Set E)) (verts P)
      {F ∈ nonemptyFacesE P | faceDim F = 0} := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      exact ⟨⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv⟩,
        by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E⟩
    · intro v₁ _ v₂ _ h; exact singleton_eq_singleton_iff.mp h
    · rintro F ⟨hF, hdim⟩
      obtain ⟨v, hv, rfl⟩ := (faceDim_eq_zero_iff hP hF).mp hdim
      exact ⟨v, hv, rfl⟩
  exact hbij.ncard_eq.symm

/-- Every `d`-polytope (`d ≥ 1`) has at least `d + 1` vertices (and by polarity at least `d + 1` facets). -/
lemma dim_add_one_le_verts_ncard {P : Set E} (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ E) :
    Module.finrank ℝ E + 1 ≤ (verts P).ncard := by
  have hfin := verts_finite hP
  have hne : (verts P).Nonempty := (isPolytope_isCompact hP).extremePoints_nonempty (hint.mono interior_subset)
  obtain ⟨v₀, hv₀⟩ := hne
  have hspan : Submodule.span ℝ ((fun v : E => v - v₀) '' (verts P \ {v₀})) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hvs : vectorSpan ℝ P = ⊤ := by
      have hdim := faceDim_eq_finrank_of_interior_nonempty hint
      exact Submodule.eq_top_of_finrank_eq hdim
    let S0 := Submodule.span ℝ ((fun v : E => v - v₀) '' (verts P \ {v₀}))
    have hPsub : P ⊆ {y : E | y - v₀ ∈ S0} := by
      rw [← convexHull_verts_eq hP]
      refine convexHull_min ?_ ?_
      · intro v hv
        by_cases hvv : v = v₀
        · rw [hvv]; change v₀ - v₀ ∈ S0; rw [sub_self]; exact zero_mem _
        · exact Submodule.subset_span ⟨v, ⟨hv, hvv⟩, rfl⟩
      · intro a ha b hb s t _ _ hst
        change (s • a + t • b) - v₀ ∈ S0
        have : s • a + t • b - v₀ = s • (a - v₀) + t • (b - v₀) := by
          calc s • a + t • b - v₀ = s • a + t • b - (s + t) • v₀ := by rw [hst, one_smul]
            _ = s • (a - v₀) + t • (b - v₀) := by module
        rw [this]
        exact add_mem (S0.smul_mem s ha) (S0.smul_mem t hb)
    have hvs_le : vectorSpan ℝ P ≤ S0 := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a - b ∈ S0
      rw [show a - b = (a - v₀) - (b - v₀) by abel]
      exact sub_mem (hPsub ha) (hPsub hb)
    exact hvs_le (hvs.symm ▸ Submodule.mem_top)
  let T : Finset E := (hfin.subset (Set.sdiff_subset : verts P \ {v₀} ⊆ verts P)).toFinset
  have hfin_le : Module.finrank ℝ E ≤ T.card := by
    have h1 : Module.finrank ℝ E = Module.finrank ℝ (Submodule.span ℝ ((fun v : E => v - v₀) '' (T : Set E))) := by
      have hTcoe : (T : Set E) = verts P \ {v₀} := by simp [T]
      rw [hTcoe, hspan, finrank_top]
    have h2 : Module.finrank ℝ (Submodule.span ℝ ((fun v : E => v - v₀) '' (T : Set E))) ≤
        (T.image (fun v => v - v₀)).card := by
      rw [← Finset.coe_image]
      exact (finrank_span_le_card _).trans (by simp)
    have h3 : (T.image (fun v => v - v₀)).card ≤ T.card := Finset.card_image_le
    omega
  have hcard_eq : (verts P).ncard = T.card + 1 := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hT_eq : T = hfin.toFinset.erase v₀ := by
      ext v; simp [T, and_comm]
    rw [hT_eq]
    exact (Finset.card_erase_add_one (hfin.mem_toFinset.mpr hv₀)).symm
  omega

/-- Every origin-symmetric `d`-polytope has at least `2d` vertices (and `2d` facets). -/
lemma two_mul_dim_le_verts_ncard {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) :
    2 * Module.finrank ℝ E ≤ (verts P).ncard := by
  have hfin := verts_finite hP
  -- verts P spans E because 0 ∈ interior P
  have hspan_top : Submodule.span ℝ (verts P) = ⊤ := by
    have hvs : vectorSpan ℝ P = ⊤ :=
      Submodule.eq_top_of_finrank_eq (faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩)
    rw [eq_top_iff]
    intro w _
    have hPsub : P ⊆ (Submodule.span ℝ (verts P) : Set E) := by
      intro x hx; rw [← convexHull_verts_eq hP] at hx
      exact convexHull_min Submodule.subset_span (Submodule.span ℝ (verts P)).convex hx
    have hle : vectorSpan ℝ P ≤ Submodule.span ℝ (verts P) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_mem (hPsub ha) (hPsub hb)
    exact hle (hvs.symm ▸ Submodule.mem_top)
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℝ (verts P)
  rw [hspan_top] at hB_span
  let bas := Module.Basis.mk hB_indep (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span])
  have hB_fin : B.Finite := hfin.subset hB_sub
  have hB_card : B.ncard = Module.finrank ℝ E := by
    haveI : Fintype B := hB_fin.fintype
    rw [Set.ncard_eq_toFinset_card _ hB_fin, ← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.setCongr hB_fin.coe_toFinset)).trans (Module.finrank_eq_card_basis bas).symm
  -- B and -B are disjoint subsets of verts P!
  have hneg_sub : (fun x => -x) '' B ⊆ verts P := by
    rintro _ ⟨b, hb, rfl⟩; exact neg_mem_verts_of_symm hsym (hB_sub hb)
  have hdisj : Disjoint B ((fun x => -x) '' B) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨b, hb, hba⟩
    -- a = -b means a + b = 0, contradicting linear independence of B!
    have hsum : (1 : ℝ) • bas ⟨a, ha⟩ + (1 : ℝ) • bas ⟨b, hb⟩ = 0 := by
      simp only [bas, Module.Basis.mk_apply, one_smul]
      change a + b = 0
      dsimp only at hba
      rw [← hba]; abel
    by_cases hab : (⟨a, ha⟩ : B) = ⟨b, hb⟩
    · rw [hab] at hsum
      have hb0 : bas ⟨b, hb⟩ = 0 := by
        rw [← add_smul] at hsum; norm_num at hsum; exact hsum
      exact bas.ne_zero ⟨b, hb⟩ hb0
    · have hrepr := congrArg bas.repr hsum
      rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
      have h0 := congrArg (fun f : B →₀ ℝ => f ⟨a, ha⟩) hrepr
      simp [Finsupp.single_apply, hab] at h0
  have hneg_card : ((fun x => -x) '' B).ncard = B.ncard :=
    Set.ncard_image_of_injective B neg_injective
  have hunion_sub : B ∪ (fun x => -x) '' B ⊆ verts P := union_subset hB_sub hneg_sub
  have hle := Set.ncard_le_ncard hunion_sub hfin
  rw [Set.ncard_union_eq hdisj hB_fin (hB_fin.image _), hneg_card, hB_card] at hle
  omega

/-- **Crosspolytope Characterization**: if an origin-symmetric `d`-polytope `P` has `f_0(P) = 2d`,
then it is linearly isomorphic to the `d`-crosspolytope `conv {±e_i}`, hence has at least `3^d`
nonempty faces and (for `d ≥ 1`) exactly `2^d` facets! -/
lemma crosspolytope_bounds {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hf0 : fNum P 0 = 2 * Module.finrank ℝ E) :
    3 ^ Module.finrank ℝ E ≤ (nonemptyFacesE P).ncard ∧
    (1 ≤ Module.finrank ℝ E → fNum P (Module.finrank ℝ E - 1) = 2 ^ Module.finrank ℝ E) := by
  let d := Module.finrank ℝ E
  have hfin := verts_finite hP
  -- Extract basis B ⊆ verts P of size d, and show verts P = B ∪ (-B)
  have hspan_top : Submodule.span ℝ (verts P) = ⊤ := by
    have hvs : vectorSpan ℝ P = ⊤ :=
      Submodule.eq_top_of_finrank_eq (faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩)
    rw [eq_top_iff]
    intro w _
    have hPsub : P ⊆ (Submodule.span ℝ (verts P) : Set E) := by
      intro x hx; rw [← convexHull_verts_eq hP] at hx
      exact convexHull_min Submodule.subset_span (Submodule.span ℝ (verts P)).convex hx
    have hle : vectorSpan ℝ P ≤ Submodule.span ℝ (verts P) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_mem (hPsub ha) (hPsub hb)
    exact hle (hvs.symm ▸ Submodule.mem_top)
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℝ (verts P)
  rw [hspan_top] at hB_span
  let bas0 := Module.Basis.mk hB_indep (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span])
  have hB_fin : B.Finite := hfin.subset hB_sub
  haveI : Fintype B := hB_fin.fintype
  have hcardB : Fintype.card B = d := (Module.finrank_eq_card_basis bas0).symm
  let eqv : Fin d ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  let bas : Module.Basis (Fin d) ℝ E := bas0.reindex eqv.symm
  have hbas_vert : ∀ i : Fin d, bas i ∈ verts P := fun i => by
    simp only [bas, Module.Basis.reindex_apply, Equiv.symm_symm, bas0, Module.Basis.mk_apply]
    exact hB_sub (eqv i).2
  have hneg_bas_vert : ∀ i : Fin d, -bas i ∈ verts P := fun i => neg_mem_verts_of_symm hsym (hbas_vert i)
  -- Show verts P = range bas ∪ range (-bas) by cardinality!
  let U : Set E := Set.range bas ∪ Set.range (fun i => -bas i)
  have hU_sub : U ⊆ verts P := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hbas_vert i
    · exact hneg_bas_vert i
  have hdisj : Disjoint (Set.range bas) (Set.range (fun i => -bas i)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    dsimp only at hj
    have hsum : (1 : ℝ) • bas i + (1 : ℝ) • bas j = 0 := by
      simp only [one_smul]; rw [← hj]; abel
    by_cases hij : i = j
    · subst hij
      exact bas.ne_zero i (by rw [← add_smul] at hsum; norm_num at hsum; exact hsum)
    · have h0 := congrArg (fun f : Fin d →₀ ℝ => f i) (congrArg bas.repr hsum)
      simp [hij] at h0
  have hU_card : U.ncard = 2 * d := by
    rw [Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _)]
    have h1 : (Set.range bas).ncard = d := by
      rw [Set.ncard_range_of_injective bas.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : (Set.range (fun i => -bas i)).ncard = d := by
      have hinj : Function.Injective (fun i => -bas i) := neg_injective.comp bas.injective
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hV_eq_U : verts P = U :=
    (Set.eq_of_subset_of_ncard_le hU_sub (by rw [hU_card, ← fNum_zero_eq_verts_ncard hP, hf0]) hfin).symm
  -- Coordinate functional for each sign vector σ : Fin d → Fin 3 (0 ↦ 0, 1 ↦ 1, 2 ↦ -1)
  let sgn : Fin 3 → ℝ := fun k => match k with | 0 => 0 | 1 => 1 | 2 => -1
  let lOf : (Fin d → Fin 3) → StrongDual ℝ E := fun σ =>
    (∑ i : Fin d, sgn (σ i) • ((Finsupp.lapply (R := ℝ) i).comp bas.repr.toLinearMap)).toContinuousLinearMap
  have hlOf_apply : ∀ σ x, lOf σ x = ∑ j : Fin d, sgn (σ j) * bas.repr x j := by
    intro σ x
    simp only [lOf, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul]
  have hlOf_bas : ∀ σ i, lOf σ (bas i) = sgn (σ i) := by
    intro σ i
    rw [hlOf_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_apply, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlOf_neg_bas : ∀ σ i, lOf σ (-bas i) = -sgn (σ i) := by
    intro σ i; rw [map_neg, hlOf_bas]
  -- Part 1: Injection (Fin d → Fin 3) ↪ nonemptyFacesE P via σ ↦ (lOf σ).toExposed P
  have hpart1 : 3 ^ d ≤ (nonemptyFacesE P).ncard := by
    let g : (Fin d → Fin 3) → Set E := fun σ => (lOf σ).toExposed P
    have hmaps : MapsTo g Set.univ (nonemptyFacesE P) := by
      intro σ _
      refine ⟨?_, ContinuousLinearMap.toExposed.isExposed⟩
      by_cases h0σ : ∀ i, σ i = 0
      · refine ⟨0, interior_subset h0, fun y _ => ?_⟩
        have hl0 : lOf σ = 0 := by
          ext x; rw [hlOf_apply, ContinuousLinearMap.zero_apply]
          apply Finset.sum_eq_zero; intro i _; simp [h0σ i, sgn]
        simp [hl0]
      · push Not at h0σ
        obtain ⟨i₀, hi₀⟩ := h0σ
        have hmax1 : ∀ v ∈ verts P, lOf σ v ≤ 1 := by
          intro v hv
          rw [hV_eq_U] at hv
          rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [hlOf_bas]; generalize σ i = k; fin_cases k <;> norm_num [sgn]
          · rw [hlOf_neg_bas]; generalize σ i = k; fin_cases k <;> norm_num [sgn]
        have hmaxP : ∀ y ∈ P, lOf σ y ≤ 1 := by
          intro y hy; rw [← convexHull_verts_eq hP] at hy
          exact convexHull_min hmax1 (convex_halfSpace_le (lOf σ).isLinear 1) hy
        generalize hsi : σ i₀ = k
        fin_cases k
        · exact absurd hsi hi₀
        · refine ⟨bas i₀, extremePoints_subset (hbas_vert i₀), fun y hy => ?_⟩
          rw [hlOf_bas, hsi]; exact hmaxP y hy
        · refine ⟨-bas i₀, extremePoints_subset (hneg_bas_vert i₀), fun y hy => ?_⟩
          rw [hlOf_neg_bas, hsi]; norm_num [sgn]; exact hmaxP y hy
    have hinj : InjOn g Set.univ := by
      intro σ₁ _ σ₂ _ h12
      dsimp only [g] at h12
      -- Recover σ i from membership of bas i and -bas i in g σ!
      have hchar : ∀ σ i,
          (σ i = 1 ↔ bas i ∈ g σ ∧ -bas i ∉ g σ) ∧
          (σ i = 2 ↔ -bas i ∈ g σ ∧ bas i ∉ g σ) := by
        intro σ i
        have hmax_le1 : ∀ y ∈ P, lOf σ y ≤ 1 := by
          intro y hy; rw [← convexHull_verts_eq hP] at hy
          refine convexHull_min ?_ (convex_halfSpace_le (lOf σ).isLinear 1) hy
          intro v hv; rw [hV_eq_U] at hv
          rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · change lOf σ (bas j) ≤ 1; rw [hlOf_bas]; generalize σ j = k; fin_cases k <;> norm_num [sgn]
          · change lOf σ (-bas j) ≤ 1; rw [hlOf_neg_bas]; generalize σ j = k; fin_cases k <;> norm_num [sgn]
        by_cases h0σ : ∀ j, σ j = 0
        · have hmem_all : ∀ x ∈ P, x ∈ g σ := by
            intro x hx; refine ⟨hx, fun y _ => ?_⟩
            have hl0 : lOf σ = 0 := by
              ext z; rw [hlOf_apply, ContinuousLinearMap.zero_apply]
              apply Finset.sum_eq_zero; intro j _; simp [h0σ j, sgn]
            simp [hl0]
          have h1 := hmem_all (bas i) (extremePoints_subset (hbas_vert i))
          have h2 := hmem_all (-bas i) (extremePoints_subset (hneg_bas_vert i))
          simp [h0σ i, h1, h2]
        · push Not at h0σ
          obtain ⟨j₀, hj₀⟩ := h0σ
          have hex1 : ∃ x ∈ P, lOf σ x = 1 := by
            by_cases h1 : σ j₀ = 1
            · exact ⟨bas j₀, extremePoints_subset (hbas_vert j₀), by rw [hlOf_bas, h1]⟩
            · have h2 : σ j₀ = 2 := by
                rcases h : σ j₀ with ⟨n, hn⟩
                have hne0 : n ≠ 0 := fun h0 => hj₀ (by ext; simp [h, h0])
                have hne1 : n ≠ 1 := fun h1' => h1 (by ext; simp [h, h1'])
                ext; simp [h]; omega
              exact ⟨-bas j₀, extremePoints_subset (hneg_bas_vert j₀), by rw [hlOf_neg_bas, h2]; norm_num [sgn]⟩
          obtain ⟨x₁, hx₁P, hx₁⟩ := hex1
          have hmem_iff : ∀ x ∈ P, x ∈ g σ ↔ lOf σ x = 1 := fun x hx => by
            constructor
            · intro h; exact le_antisymm (hmax_le1 x hx) (hx₁ ▸ h.2 x₁ hx₁P)
            · intro h; exact ⟨hx, fun y hy => h.symm ▸ hmax_le1 y hy⟩
          have hb1 : bas i ∈ g σ ↔ sgn (σ i) = 1 := by
            rw [hmem_iff _ (extremePoints_subset (hbas_vert i)), hlOf_bas]
          have hb2 : -bas i ∈ g σ ↔ -sgn (σ i) = 1 := by
            rw [hmem_iff _ (extremePoints_subset (hneg_bas_vert i)), hlOf_neg_bas]
          rw [hb1, hb2]
          generalize σ i = k; fin_cases k <;> simp [sgn] <;> norm_num
      funext i
      have c1 := hchar σ₁ i
      have c2 := hchar σ₂ i
      change g σ₁ = g σ₂ at h12
      rw [h12] at c1
      have heq1 : σ₁ i = 1 ↔ σ₂ i = 1 := c1.1.trans c2.1.symm
      have heq2 : σ₁ i = 2 ↔ σ₂ i = 2 := c1.2.trans c2.2.symm
      generalize h1 : σ₁ i = k1 at heq1 heq2
      generalize h2 : σ₂ i = k2 at heq1 heq2
      fin_cases k1 <;> fin_cases k2 <;> simp_all
    have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj (nonemptyFacesE_finite hP)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  -- Part 2: For d ≥ 1, fNum P (d - 1) = 2 ^ d (facets correspond bijectively to Fin d → Bool!)
  refine ⟨hpart1, fun hd1 => ?_⟩
  let toSign : (Fin d → Bool) → (Fin d → Fin 3) := fun τ i => if τ i then 1 else 2
  let facetOf : (Fin d → Bool) → Set E := fun τ => (lOf (toSign τ)).toExposed P
  have hbij_f : BijOn facetOf Set.univ {F ∈ nonemptyFacesE P | faceDim F = d - 1} := by
    have hverts_facet : ∀ τ : Fin d → Bool,
        verts P ∩ facetOf τ = Set.range (fun i => if τ i then bas i else -bas i) := by
      intro τ
      have hmax1 : ∀ y ∈ P, lOf (toSign τ) y ≤ 1 := by
        intro y hy; rw [← convexHull_verts_eq hP] at hy
        refine convexHull_min ?_ (convex_halfSpace_le (lOf (toSign τ)).isLinear 1) hy
        intro v hv; rw [hV_eq_U] at hv
        rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · change lOf (toSign τ) (bas j) ≤ 1; rw [hlOf_bas]; dsimp [toSign]; split_ifs <;> norm_num [sgn]
        · change lOf (toSign τ) (-bas j) ≤ 1; rw [hlOf_neg_bas]; dsimp [toSign]; split_ifs <;> norm_num [sgn]
      let i0 : Fin d := ⟨0, hd1⟩
      have hex1 : ∃ x ∈ P, lOf (toSign τ) x = 1 := by
        cases hti : τ i0
        · exact ⟨-bas i0, extremePoints_subset (hneg_bas_vert i0), by rw [hlOf_neg_bas]; simp [toSign, hti, sgn]⟩
        · exact ⟨bas i0, extremePoints_subset (hbas_vert i0), by rw [hlOf_bas]; simp [toSign, hti, sgn]⟩
      obtain ⟨x₁, hx₁P, hx₁⟩ := hex1
      ext v
      simp only [mem_inter_iff, mem_range]
      constructor
      · rintro ⟨hvP, hvF⟩
        have hlv : lOf (toSign τ) v = 1 := le_antisymm (hmax1 v hvP.1) (hx₁ ▸ hvF.2 x₁ hx₁P)
        rw [hV_eq_U] at hvP
        rcases hvP with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [hlOf_bas] at hlv
          cases hti : τ i
          · simp [toSign, hti, sgn] at hlv; linarith
          · exact ⟨i, by simp [hti]⟩
        · rw [hlOf_neg_bas] at hlv
          cases hti : τ i
          · exact ⟨i, by simp [hti]⟩
          · simp [toSign, hti, sgn] at hlv; linarith
      · rintro ⟨i, rfl⟩
        cases hti : τ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hneg_bas_vert i, extremePoints_subset (hneg_bas_vert i), fun y hy => ?_⟩
          rw [hlOf_neg_bas]; simp [toSign, hti, sgn]; exact hmax1 y hy
        · simp only [↓reduceIte]
          refine ⟨hbas_vert i, extremePoints_subset (hbas_vert i), fun y hy => ?_⟩
          rw [hlOf_bas]; simp [toSign, hti, sgn]; exact hmax1 y hy
    refine ⟨?_, ?_, ?_⟩
    · intro τ _
      let i0 : Fin d := ⟨0, hd1⟩
      have hneF : (facetOf τ).Nonempty := by
        have hv : (if τ i0 then bas i0 else -bas i0) ∈ verts P ∩ facetOf τ := by
          rw [hverts_facet τ]; exact ⟨i0, rfl⟩
        exact ⟨_, hv.2⟩
      have hFface : facetOf τ ∈ nonemptyFacesE P := ⟨hneF, ContinuousLinearMap.toExposed.isExposed⟩
      have hFne : facetOf τ ≠ P := by
        intro heq
        have hneg : (if τ i0 then -bas i0 else bas i0) ∈ verts P ∩ facetOf τ := by
          rw [heq]
          have hv : (if τ i0 then -bas i0 else bas i0) ∈ verts P := by
            cases τ i0 <;> simp [hbas_vert, hneg_bas_vert]
          exact ⟨hv, extremePoints_subset hv⟩
        rw [hverts_facet τ] at hneg
        rcases hneg with ⟨j, hj⟩
        cases hti : τ i0 <;> cases htj : τ j <;> simp [hti, htj] at hj
        · exact Set.disjoint_left.mp hdisj ⟨i0, rfl⟩ ⟨j, hj⟩
        · have hij : j = i0 := bas.injective hj
          rw [hij, hti] at htj; cases htj
        · have hij : j = i0 := bas.injective hj
          rw [hij, hti] at htj; cases htj
        · exact Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨i0, hj.symm⟩
      have hle : faceDim (facetOf τ) ≤ d - 1 := by
        have := faceDim_lt_finrank_of_ne hP ⟨0, h0⟩ hFface hFne; omega
      -- And span (facetOf τ) = ⊤ because {±bas i} (one per i) is linearly independent!
      have hspanF : Submodule.span ℝ (facetOf τ) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        rw [← bas.sum_repr w]
        apply Submodule.sum_mem
        intro i _
        have hi_mem : (if τ i then bas i else -bas i) ∈ facetOf τ := by
          have : (if τ i then bas i else -bas i) ∈ verts P ∩ facetOf τ := by
            rw [hverts_facet τ]; exact ⟨i, rfl⟩
          exact this.2
        cases hti : τ i
        · simp only [hti, Bool.false_eq_true, ↓reduceIte] at hi_mem
          have : bas i = -(-bas i) := (neg_neg _).symm
          rw [this]
          exact (Submodule.span ℝ (facetOf τ)).smul_mem _ (neg_mem (Submodule.subset_span hi_mem))
        · simp only [hti, ↓reduceIte] at hi_mem
          exact (Submodule.span ℝ (facetOf τ)).smul_mem _ (Submodule.subset_span hi_mem)
      -- By faceDim_dualFace, faceDim (facetOf τ) + 1 = finrank (span (facetOf τ)) = d!
      have hge : d - 1 ≤ faceDim (facetOf τ) := by
        obtain ⟨x₀, hx₀⟩ := hneF
        have hsub : Submodule.span ℝ (facetOf τ) ≤ vectorSpan ℝ (facetOf τ) ⊔ Submodule.span ℝ {x₀} := by
          rw [Submodule.span_le]
          intro x hx
          rw [show x = (x - x₀) + x₀ by abel]
          exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hx hx₀) (Submodule.subset_span (mem_singleton x₀))
        have h1 := Submodule.finrank_mono hsub
        rw [hspanF, finrank_top] at h1
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (facetOf τ)) (Submodule.span ℝ {x₀})
        have h3 : Module.finrank ℝ (Submodule.span ℝ {x₀}) ≤ 1 := by
          by_cases h : x₀ = 0
          · have hbot : Submodule.span ℝ ({0} : Set E) = ⊥ :=
              le_antisymm (Submodule.span_le.mpr (by simp)) bot_le
            rw [h, hbot, finrank_bot]; omega
          · rw [finrank_span_singleton h]
        unfold faceDim; omega
      exact ⟨hFface, by omega⟩
    · intro τ₁ _ τ₂ _ h12
      funext i
      have h1 : (if τ₁ i then bas i else -bas i) ∈ verts P ∩ facetOf τ₂ := by
        rw [← h12, hverts_facet τ₁]; exact ⟨i, rfl⟩
      rw [hverts_facet τ₂] at h1
      rcases h1 with ⟨j, hj⟩
      cases h1i : τ₁ i <;> cases h2j : τ₂ j <;> simp [h1i, h2j] at hj
      · have hij : j = i := bas.injective hj
        rw [← hij, h2j]
      · exfalso; exact Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨i, hj.symm⟩
      · exfalso; exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hj⟩
      · have hij : j = i := bas.injective hj
        rw [← hij, h2j]
    · rintro F ⟨hF, hFdim⟩
      have hFne : F ≠ P := by
        intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hFdim; omega
      -- Every facet F has span F = ⊤, so for each i, at least one of bas i or -bas i is in F (and not both)!
      have hF_choice : ∀ i : Fin d, bas i ∈ F ∨ -bas i ∈ F := by
        intro i
        by_contra hneither
        push Not at hneither
        -- Then verts P ∩ F ⊆ {±bas j | j ≠ i}, which lies in a (d-1)-dim subspace, so dim F ≤ d - 2!
        have hsub : verts P ∩ F ⊆ (Submodule.span ℝ {bas j | j ≠ i} : Set E) := by
          intro v ⟨hvP, hvF⟩
          rw [hV_eq_U] at hvP
          rcases hvP with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hji : j ≠ i := fun h => hneither.1 (h ▸ hvF)
            exact Submodule.subset_span ⟨j, hji, rfl⟩
          · have hji : j ≠ i := fun h => hneither.2 (h ▸ hvF)
            exact neg_mem (Submodule.subset_span ⟨j, hji, rfl⟩)
        have hF_in_span : F ⊆ (Submodule.span ℝ {bas j | j ≠ i} : Set E) := by
          rw [face_eq_convexHull_verts hP hF]
          exact convexHull_min hsub (Submodule.span ℝ _).convex
        -- Also 0 ∉ affineSpan F so faceDim F + 1 ≤ finrank (span {bas j | j ≠ i}) ≤ d - 1!
        have hspan_le : Submodule.span ℝ F ≤ Submodule.span ℝ {bas j | j ≠ i} :=
          Submodule.span_le.mpr hF_in_span
        have hdim_dual := faceDim_dualFace hP h0 hF hFne
        have hspan_dim : Module.finrank ℝ (Submodule.span ℝ F) = d := by
          -- Wait: dualFace P F has dim 0, so (span F)ᗮ has dim 0? No:
          -- By Submodule.finrank_add_finrank_orthogonal and hvs_eq (dim F* = 0), finrank (span F) = d!
          obtain ⟨y, hy⟩ := (dualFace_mem_proper hP h0 hF hFne).1.1
          obtain ⟨x₀, hx₀F⟩ := hF.1
          have hx₀_not : x₀ ∉ vectorSpan ℝ F := by
            intro hmem
            have horth : ∀ w ∈ vectorSpan ℝ F, inner ℝ w y = 0 := by
              intro w hw; rw [vectorSpan_def] at hw
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨a, ha, b, hb, rfl⟩; change inner ℝ (a - b) y = 0
                rw [inner_sub_left, hy.2 a ha, hy.2 b hb, sub_self]
              · simp
              · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
              · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
            linarith [horth x₀ hmem, hy.2 x₀ hx₀F]
          have hx₀_ne : x₀ ≠ 0 := fun h => zero_notMem_proper_face h0 hF hFne (h ▸ hx₀F)
          have hdisj_x : Disjoint (vectorSpan ℝ F) (Submodule.span ℝ {x₀}) := by
            rw [Submodule.disjoint_span_singleton' hx₀_ne]; exact hx₀_not
          have hsup_le : vectorSpan ℝ F ⊔ Submodule.span ℝ {x₀} ≤ Submodule.span ℝ F := by
            refine sup_le ?_ (Submodule.span_mono (singleton_subset_iff.mpr hx₀F))
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨a, ha, b, hb, rfl⟩; exact sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (Submodule.span ℝ {x₀})
          have hinf : vectorSpan ℝ F ⊓ Submodule.span ℝ {x₀} = ⊥ := disjoint_iff.mp hdisj_x
          have h0' : Module.finrank ℝ ↥(vectorSpan ℝ F ⊓ Submodule.span ℝ {x₀}) = 0 := by
            rw [hinf]; exact finrank_bot ℝ E
          have h1 : Module.finrank ℝ (Submodule.span ℝ {x₀}) = 1 := finrank_span_singleton hx₀_ne
          have hle1 := Submodule.finrank_mono hsup_le
          have hle2 := Submodule.finrank_le (Submodule.span ℝ F)
          unfold faceDim at hFdim; omega
        have hlt_d : Module.finrank ℝ (Submodule.span ℝ {bas j | j ≠ i}) < d := by
          have hsub_ne : {bas j | j ≠ i} ⊆ ((Finset.univ.erase i).image bas : Set E) := by
            rintro _ ⟨j, hji, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem bas (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
          have h1 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hsub_ne)
          have h2 : Module.finrank ℝ (Submodule.span ℝ (((Finset.univ.erase i).image bas : Finset E) : Set E)) ≤
              ((Finset.univ.erase i).image bas).card := by
            let S : Finset E := (Finset.univ.erase i).image bas
            exact (finrank_span_le_card (R := ℝ) (S : Set E)).trans
              (le_of_eq (congrArg Finset.card (by ext x; simp [S])))
          have h3 : ((Finset.univ.erase i).image bas).card ≤ (Finset.univ.erase i).card := Finset.card_image_le
          have h4 : (Finset.univ.erase i).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        have := Submodule.finrank_mono hspan_le
        omega
      let τ : Fin d → Bool := fun i => decide (bas i ∈ F)
      refine ⟨τ, mem_univ τ, ?_⟩
      -- Show verts P ∩ facetOf τ = verts P ∩ F!
      have hveq : verts P ∩ facetOf τ = verts P ∩ F := by
        rw [hverts_facet τ]
        ext v
        simp only [mem_range, mem_inter_iff]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hbi : bas i ∈ F
          · simp [τ, hbi, hbas_vert i]
          · simp only [τ, hbi, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hneg_bas_vert i, (hF_choice i).resolve_left hbi⟩
        · rintro ⟨hvP, hvF⟩
          rw [hV_eq_U] at hvP
          rcases hvP with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact ⟨i, by simp [τ, hvF]⟩
          · have hnot : bas i ∉ F := fun h =>
              Set.disjoint_left.mp (disjoint_neg_face hP h0 hF hFne) hvF ⟨bas i, h, rfl⟩
            exact ⟨i, by simp [τ, hnot]⟩
      have hF_tau : facetOf τ ∈ nonemptyFacesE P := by
        let i0 : Fin d := ⟨0, hd1⟩
        have hv : (if τ i0 then bas i0 else -bas i0) ∈ verts P ∩ facetOf τ := by
          rw [hverts_facet τ]; exact ⟨i0, rfl⟩
        exact ⟨⟨_, hv.2⟩, ContinuousLinearMap.toExposed.isExposed⟩
      rw [face_eq_convexHull_verts hP hF_tau, face_eq_convexHull_verts hP hF, hveq]
  unfold fNum
  rw [← hbij_f.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

/-- **Bipyramid Face Count Theorem**: if `W ⊆ E` is a codimension-1 subspace, `a ∉ W`,
`Q ⊆ W` is a full-dimensional origin-symmetric polytope in `W`, and
`P = convexHull ℝ ((Subtype.val '' Q) ∪ {a, -a})`, then:
- `3 * (nonemptyFacesE Q).ncard ≤ (nonemptyFacesE P).ncard`, and
- `2 * fNum Q (d - 2) ≤ fNum P (d - 1)` (for `d ≥ 2`). -/
private lemma bipyramid_faces_setup {W : Submodule ℝ E} {a : E} (ha : a ∉ W)
    (hcodim : Module.finrank ℝ W + 1 = Module.finrank ℝ E)
    {Q : Set W} (hQ : IsPolytope Q) (h0Q : (0 : W) ∈ interior Q)
    {P : Set E} (hP : IsPolytope P)
    (hP_eq : P = convexHull ℝ ((W.subtype '' Q) ∪ {a, -a})) :
    a ∈ P ∧ -a ∈ P ∧
    ({a} : Set E) ∈ nonemptyFacesE P ∧ ({-a} : Set E) ∈ nonemptyFacesE P ∧
    {w : W | (w : E) ∈ P} = Q ∧
    (∀ G ∈ nonemptyFacesE Q, G ≠ Q →
      (W.subtype '' G ∈ nonemptyFacesE P) ∧
      (convexHull ℝ ((W.subtype '' G) ∪ {a}) ∈ nonemptyFacesE P) ∧
      (convexHull ℝ ((W.subtype '' G) ∪ {-a}) ∈ nonemptyFacesE P) ∧
      (∀ F ∈ ({W.subtype '' G, convexHull ℝ ((W.subtype '' G) ∪ {a}),
          convexHull ℝ ((W.subtype '' G) ∪ {-a})} : Set (Set E)),
        {w : W | (w : E) ∈ F} = G) ∧
      (a ∉ W.subtype '' G ∧ -a ∉ W.subtype '' G) ∧
      (a ∈ convexHull ℝ ((W.subtype '' G) ∪ {a}) ∧ -a ∉ convexHull ℝ ((W.subtype '' G) ∪ {a})) ∧
      (-a ∈ convexHull ℝ ((W.subtype '' G) ∪ {-a}) ∧ a ∉ convexHull ℝ ((W.subtype '' G) ∪ {-a}))) := by
  -- Every x ∈ E decomposes uniquely as x = w(x) + t(x) • a with w(x) ∈ W, t(x) ∈ ℝ
  have hsup : W ⊔ Submodule.span ℝ {a} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem W)
    have hdisj : Disjoint W (Submodule.span ℝ {a}) := by
      rw [Submodule.disjoint_span_singleton' ha0]; exact ha
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {a})
    have hinf : W ⊓ Submodule.span ℝ {a} = ⊥ := disjoint_iff.mp hdisj
    have h0' : Module.finrank ℝ ↥(W ⊓ Submodule.span ℝ {a}) = 0 := by rw [hinf]; exact finrank_bot ℝ E
    have h1 : Module.finrank ℝ (Submodule.span ℝ {a}) = 1 := finrank_span_singleton ha0
    omega
  -- Construct linear projections projW : E →ₗ[ℝ] W and coordA : StrongDual ℝ E with
  -- x = (projW x : E) + coordA x • a, coordA|_{W} = 0, coordA a = 1!
  have hdecomp : ∀ x : E, ∃! p : W × ℝ, (p.1 : E) + p.2 • a = x := by
    intro x
    have hx : x ∈ W ⊔ Submodule.span ℝ {a} := hsup.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, y, hy, hxy⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨(⟨w, hw⟩, t), hxy, ?_⟩
    rintro ⟨⟨w', hw'⟩, t'⟩ h'
    have hdiff : (t' - t) • a = w - w' := by
      have : (w' + t' • a) - (w + t • a) = 0 := by rw [h', hxy, sub_self]
      have : (t' - t) • a + (w' - w) = 0 := by rw [sub_smul]; abel_nf at this ⊢; exact this
      calc (t' - t) • a = -((w' - w)) := eq_neg_of_add_eq_zero_left this
        _ = w - w' := by abel
    have ht_eq : t' = t := by
      by_contra hne
      have haW : a ∈ W := by
        have hmem : (t' - t) • a ∈ W := hdiff ▸ sub_mem hw hw'
        have := W.smul_mem (t' - t)⁻¹ hmem
        rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at this
      exact ha haW
    subst ht_eq
    have hw_eq : w' = w := by rw [sub_self, zero_smul] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
    exact Prod.ext (Subtype.ext hw_eq) rfl
  let projW : E →ₗ[ℝ] W :=
    { toFun := fun x => (hdecomp x).choose.1
      map_add' := fun x y => by
        have h1 := (hdecomp x).choose_spec.1
        have h2 := (hdecomp y).choose_spec.1
        have hxy : (((hdecomp x).choose.1 + (hdecomp y).choose.1 : W) : E) +
            ((hdecomp x).choose.2 + (hdecomp y).choose.2) • a = x + y := by
          rw [Submodule.coe_add, add_smul]
          conv_rhs => rw [← h1, ← h2]
          abel
        exact congrArg Prod.fst ((hdecomp (x + y)).choose_spec.2
          ((hdecomp x).choose.1 + (hdecomp y).choose.1, (hdecomp x).choose.2 + (hdecomp y).choose.2) hxy).symm
      map_smul' := fun r x => by
        have h1 := (hdecomp x).choose_spec.1
        have hrx : ((r • (hdecomp x).choose.1 : W) : E) + (r * (hdecomp x).choose.2) • a = r • x := by
          simp only [SetLike.val_smul, mul_smul, ← smul_add, h1]
        exact congrArg Prod.fst ((hdecomp (r • x)).choose_spec.2
          (r • (hdecomp x).choose.1, r * (hdecomp x).choose.2) hrx).symm }
  let coordALin : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => (hdecomp x).choose.2
      map_add' := fun x y => by
        have h1 := (hdecomp x).choose_spec.1
        have h2 := (hdecomp y).choose_spec.1
        have hxy : (((hdecomp x).choose.1 + (hdecomp y).choose.1 : W) : E) +
            ((hdecomp x).choose.2 + (hdecomp y).choose.2) • a = x + y := by
          rw [Submodule.coe_add, add_smul]
          conv_rhs => rw [← h1, ← h2]
          abel
        exact congrArg Prod.snd ((hdecomp (x + y)).choose_spec.2
          ((hdecomp x).choose.1 + (hdecomp y).choose.1, (hdecomp x).choose.2 + (hdecomp y).choose.2) hxy).symm
      map_smul' := fun r x => by
        have h1 := (hdecomp x).choose_spec.1
        have hrx : ((r • (hdecomp x).choose.1 : W) : E) + (r * (hdecomp x).choose.2) • a = r • x := by
          simp only [SetLike.val_smul, mul_smul, ← smul_add, h1]
        exact congrArg Prod.snd ((hdecomp (r • x)).choose_spec.2
          (r • (hdecomp x).choose.1, r * (hdecomp x).choose.2) hrx).symm }
  let coordA : StrongDual ℝ E := coordALin.toContinuousLinearMap
  have hproj_W : ∀ w : W, projW (w : E) = w ∧ coordA (w : E) = 0 := fun w => by
    have h : ((w : W) : E) + (0 : ℝ) • a = (w : E) := by simp
    have hu := ((hdecomp (w : E)).choose_spec.2 (w, 0) h).symm
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  have hproj_a : projW a = 0 ∧ coordA a = 1 := by
    have h : ((0 : W) : E) + (1 : ℝ) • a = a := by simp
    have hu := ((hdecomp a).choose_spec.2 (0, 1) h).symm
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  have hproj_na : projW (-a) = 0 ∧ coordA (-a) = -1 := by
    rw [map_neg, map_neg, hproj_a.1, hproj_a.2, neg_zero]; exact ⟨rfl, rfl⟩
  -- Key characterization of P: for x = w + t • a ∈ P, |t| ≤ 1 and if |t| < 1 then (1 - |t|)⁻¹ • w ∈ Q,
  -- and if t = ±1 then w = 0!
  have hmemP_char : ∀ x ∈ P, |coordA x| ≤ 1 ∧ (∀ lW : StrongDual ℝ W, ∀ M : ℝ,
      (∀ w ∈ Q, lW w ≤ M) → 0 < M →
      (lW (projW x) ≤ M ∧ (lW (projW x) = M → coordA x = 0 ∧ projW x ∈ Q)) ∧
      (lW (projW x) + M * coordA x ≤ M) ∧
      (lW (projW x) - M * coordA x ≤ M)) := by
    -- Prove by convexHull_min on (W.subtype '' Q) ∪ {a, -a}!
    have hle1 : ∀ x ∈ P, |coordA x| ≤ 1 := by
      suffices P ⊆ {y : E | |coordA y| ≤ 1} from fun x hx => this hx
      rw [hP_eq]
      refine convexHull_min ?_ ?_
      · rintro y (⟨w, _, rfl⟩ | hy | hy)
        · change |coordA (w : E)| ≤ 1; rw [(hproj_W w).2, abs_zero]; norm_num
        · rw [hy]; change |coordA a| ≤ 1; rw [hproj_a.2, abs_one]
        · rw [mem_singleton_iff.mp hy]; change |coordA (-a)| ≤ 1; rw [hproj_na.2, abs_neg, abs_one]
      · intro u hu v hv s t hs ht hst
        change |coordA (s • u + t • v)| ≤ 1
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc |s * coordA u + t * coordA v|
            ≤ |s * coordA u| + |t * coordA v| := abs_add_le _ _
          _ = s * |coordA u| + t * |coordA v| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
          _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
          _ = 1 := by linarith
    intro x hxP
    refine ⟨hle1 x hxP, fun lW M hlW hM => ?_⟩
    -- Note that lW (projW y) + M * |coordA y| ≤ M on generators, hence on all of P!
    have hbound : ∀ y ∈ P, lW (projW y) + M * |coordA y| ≤ M := by
      suffices P ⊆ {y : E | lW (projW y) + M * |coordA y| ≤ M} from fun y hy => this hy
      rw [hP_eq]
      refine convexHull_min ?_ ?_
      · rintro z (⟨w, hwQ, rfl⟩ | hz | hz)
        · change lW (projW (w : E)) + M * |coordA (w : E)| ≤ M
          rw [(hproj_W w).1, (hproj_W w).2, abs_zero, mul_zero, add_zero]
          exact hlW w hwQ
        · rw [hz]; change lW (projW a) + M * |coordA a| ≤ M
          rw [hproj_a.1, hproj_a.2, map_zero, abs_one]; linarith
        · rw [mem_singleton_iff.mp hz]; change lW (projW (-a)) + M * |coordA (-a)| ≤ M
          rw [hproj_na.1, hproj_na.2, map_zero, abs_neg, abs_one]; linarith
      · intro u hu v hv s t hs ht hst
        change lW (projW (s • u + t • v)) + M * |coordA (s • u + t • v)| ≤ M
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have habs : |s * coordA u + t * coordA v| ≤ s * |coordA u| + t * |coordA v| := by
          calc |s * coordA u + t * coordA v|
              ≤ |s * coordA u| + |t * coordA v| := abs_add_le _ _
            _ = s * |coordA u| + t * |coordA v| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        have h1 : M * |s * coordA u + t * coordA v| ≤ s * (M * |coordA u|) + t * (M * |coordA v|) := by
          have := mul_le_mul_of_nonneg_left habs hM.le; linarith
        have hu' : lW (projW u) + M * |coordA u| ≤ M := hu
        have hv' : lW (projW v) + M * |coordA v| ≤ M := hv
        nlinarith
    have hb := hbound x hxP
    have hle_abs : coordA x ≤ |coordA x| := le_abs_self _
    have hneg_abs : -coordA x ≤ |coordA x| := neg_le_abs _
    refine ⟨⟨by nlinarith [abs_nonneg (coordA x)], fun heq => ?_⟩,
      by nlinarith, by nlinarith⟩
    have hc0 : coordA x = 0 := by
      have : M * |coordA x| ≤ 0 := by linarith
      have : |coordA x| ≤ 0 := nonpos_of_mul_nonpos_right this hM
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    refine ⟨hc0, ?_⟩
    -- Since coordA x = 0 and x ∈ P, show projW x ∈ Q!
    -- Indeed P ∩ W = W.subtype '' Q (proved by: every y ∈ P has (1 - |coordA y|)⁻¹ • ... — wait:
    -- even simpler: by bipolar / Hahn-Banach on Q, if projW x ∉ Q then some functional separates it from Q!)
    by_contra hnotQ
    obtain ⟨fW, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point
      (isPolytope_convex hQ) (isPolytope_isClosed hQ) hnotQ
    have hu_pos : 0 < u := by
      have := hlt_u 0 (interior_subset h0Q); rwa [map_zero] at this
    -- By the same convexHull_min argument on fW (projW y) + u * |coordA y| ≤ u:
    have hf_bound : ∀ y ∈ P, fW (projW y) + u * |coordA y| ≤ u := by
      suffices P ⊆ {y : E | fW (projW y) + u * |coordA y| ≤ u} from fun y hy => this hy
      rw [hP_eq]
      refine convexHull_min ?_ ?_
      · rintro z (⟨w, hwQ, rfl⟩ | hz | hz)
        · change fW (projW (w : E)) + u * |coordA (w : E)| ≤ u
          rw [(hproj_W w).1, (hproj_W w).2, abs_zero, mul_zero, add_zero]
          exact (hlt_u w hwQ).le
        · rw [hz]; change fW (projW a) + u * |coordA a| ≤ u
          rw [hproj_a.1, hproj_a.2, map_zero, abs_one]; linarith
        · rw [mem_singleton_iff.mp hz]; change fW (projW (-a)) + u * |coordA (-a)| ≤ u
          rw [hproj_na.1, hproj_na.2, map_zero, abs_neg, abs_one]; linarith
      · intro p hp q hq s t hs ht hst
        change fW (projW (s • p + t • q)) + u * |coordA (s • p + t • q)| ≤ u
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have habs : |s * coordA p + t * coordA q| ≤ s * |coordA p| + t * |coordA q| := by
          calc |s * coordA p + t * coordA q| ≤ |s * coordA p| + |t * coordA q| := abs_add_le _ _
            _ = s * |coordA p| + t * |coordA q| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        have hp' : fW (projW p) + u * |coordA p| ≤ u := hp
        have hq' : fW (projW q) + u * |coordA q| ≤ u := hq
        nlinarith
    have := hf_bound x hxP
    rw [hc0, abs_zero, mul_zero, add_zero] at this
    linarith
  have hproj_zero_of_abs_one : ∀ x ∈ P, |coordA x| = 1 → projW x = 0 := by
    intro x hxP habs
    by_contra hne0
    let fW : StrongDual ℝ W := innerSL ℝ (projW x)
    have hpos : 0 < fW (projW x) := real_inner_self_pos.mpr (by simpa using hne0)
    obtain ⟨qmax, _, hqmax⟩ := (isPolytope_isCompact hQ).exists_isMaxOn ⟨0, interior_subset h0Q⟩
      fW.continuous.continuousOn
    have hM'_pos : 0 < fW qmax := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0Q)
      let c : ℝ := r / (2 * ‖projW x‖)
      have hnx : 0 < ‖projW x‖ := norm_pos_iff.mpr hne0
      have hc_pos : 0 < c := by dsimp [c]; positivity
      let q1 : W := c • projW x
      have hq1Q : q1 ∈ Q := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hnx' : ‖(projW x : E)‖ ≠ 0 := by simpa using hnx.ne'
        have hmul : c * ‖(projW x : E)‖ = r / 2 := by
          dsimp [c]; rw [div_mul_eq_mul_div, mul_div_mul_right r 2 hnx']
        have hnorm : ‖projW x‖ = ‖(projW x : E)‖ := rfl
        rw [hnorm, hmul]; linarith)
      have h1 : 0 < fW q1 := by
        have : fW q1 = c * fW (projW x) := by dsimp [q1]; rw [map_smul, smul_eq_mul]
        rw [this]; exact mul_pos hc_pos hpos
      exact lt_of_lt_of_le h1 (hqmax hq1Q)
    have hbot := (hmemP_char x hxP).2 fW (fW qmax) (fun w hw => hqmax hw) hM'_pos
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
    · have := hbot.2.1; rw [h1, mul_one] at this; linarith
    · have := hbot.2.2; rw [hm1] at this; linarith
  -- Construct the injection `φ : nonemptyFacesE Q × Fin 3 → nonemptyFacesE P`!
  -- For proper G ⊂ Q: (G, 0) ↦ W.subtype '' G, (G, 1) ↦ conv(W.subtype '' G ∪ {a}), (G, 2) ↦ conv(W.subtype '' G ∪ {-a})
  -- For G = Q: (Q, 0) ↦ P, (Q, 1) ↦ {a}, (Q, 2) ↦ {-a}
  have haP : a ∈ P := hP_eq.symm ▸ subset_convexHull ℝ _ (Or.inr (mem_insert a {-a}))
  have hnaP : -a ∈ P := hP_eq.symm ▸ subset_convexHull ℝ _ (Or.inr (mem_insert_of_mem a (mem_singleton (-a))))
  have hQ_sub_P : W.subtype '' Q ⊆ P := by
    rw [hP_eq]; exact subset_trans subset_union_left (subset_convexHull ℝ _)
  -- For any proper face G of Q, build the 3 exposed faces of P explicitly!
  have h3faces : ∀ G ∈ nonemptyFacesE Q, G ≠ Q →
      (W.subtype '' G ∈ nonemptyFacesE P) ∧
      (convexHull ℝ ((W.subtype '' G) ∪ {a}) ∈ nonemptyFacesE P) ∧
      (convexHull ℝ ((W.subtype '' G) ∪ {-a}) ∈ nonemptyFacesE P) ∧
      (∀ F ∈ ({W.subtype '' G, convexHull ℝ ((W.subtype '' G) ∪ {a}),
          convexHull ℝ ((W.subtype '' G) ∪ {-a})} : Set (Set E)),
        {w : W | (w : E) ∈ F} = G) ∧
      (a ∉ W.subtype '' G ∧ -a ∉ W.subtype '' G) ∧
      (a ∈ convexHull ℝ ((W.subtype '' G) ∪ {a}) ∧ -a ∉ convexHull ℝ ((W.subtype '' G) ∪ {a})) ∧
      (-a ∈ convexHull ℝ ((W.subtype '' G) ∪ {-a}) ∧ a ∉ convexHull ℝ ((W.subtype '' G) ∪ {-a})) := by
    intro G hG hGne
    obtain ⟨lW, hG_eq⟩ := hG.2 hG.1
    obtain ⟨w₀, hw₀G⟩ := hG.1
    let M := lW w₀
    have hM_pos : 0 < M := by
      have h0Q_mem : (0 : W) ∈ Q := interior_subset h0Q
      have hle : 0 ≤ M := by rw [hG_eq] at hw₀G; simpa [map_zero] using hw₀G.2 0 h0Q_mem
      have hne0 : M ≠ 0 := by
        intro h0eq; apply zero_notMem_proper_face h0Q hG hGne
        rw [hG_eq] at hw₀G ⊢; exact ⟨h0Q_mem, fun y hy => by rw [map_zero, ← h0eq]; exact hw₀G.2 y hy⟩
      exact lt_of_le_of_ne hle (Ne.symm hne0)
    have hlW_max : ∀ w ∈ Q, lW w ≤ M := by rw [hG_eq] at hw₀G; exact hw₀G.2
    have hlW_eq_G : ∀ w ∈ Q, lW w = M ↔ w ∈ G := fun w hw => by
      rw [hG_eq]; constructor
      · intro h; exact ⟨hw, fun u hu => h.symm ▸ hlW_max u hu⟩
      · intro h; exact le_antisymm (hlW_max w hw) (h.2 w₀ (hG.2.subset hw₀G))
    let lZero : StrongDual ℝ E := (lW.toLinearMap.comp projW).toContinuousLinearMap
    let lPos : StrongDual ℝ E := lZero + M • coordA
    let lNeg : StrongDual ℝ E := lZero - M • coordA
    -- 1. lZero.toExposed P = W.subtype '' G
    have hlZero_eq : lZero.toExposed P = W.subtype '' G := by
      ext x
      simp only [ContinuousLinearMap.toExposed, mem_setOf_eq, mem_image]
      constructor
      · rintro ⟨hxP, hmax⟩
        have hc := (hmemP_char x hxP).2 lW M hlW_max hM_pos
        have h1 : M ≤ lW (projW x) := by
          have := hmax (w₀ : E) (hQ_sub_P ⟨w₀, hG.2.subset hw₀G, rfl⟩)
          change lW (projW (w₀ : E)) ≤ lW (projW x) at this
          rwa [(hproj_W w₀).1] at this
        have hEq : lW (projW x) = M := le_antisymm hc.1.1 h1
        obtain ⟨hc0, hpwQ⟩ := hc.1.2 hEq
        have hpwG : projW x ∈ G := (hlW_eq_G _ hpwQ).mp hEq
        have hx_eq : (projW x : E) = x := by
          have h := (hdecomp x).choose_spec.1
          change (projW x : E) + coordA x • a = x at h
          rw [hc0, zero_smul, add_zero] at h; exact h
        exact ⟨projW x, hpwG, hx_eq⟩
      · rintro ⟨w, hwG, rfl⟩
        refine ⟨hQ_sub_P ⟨w, hG.2.subset hwG, rfl⟩, fun y hyP => ?_⟩
        change lW (projW y) ≤ lW (projW (w : E))
        rw [(hproj_W w).1, (hlW_eq_G w (hG.2.subset hwG)).mpr hwG]
        exact ((hmemP_char y hyP).2 lW M hlW_max hM_pos).1.1
    -- 2. lPos.toExposed P = convexHull ℝ ((W.subtype '' G) ∪ {a})
    have hlPos_eq : lPos.toExposed P = convexHull ℝ ((W.subtype '' G) ∪ {a}) := by
      have hmax_P : ∀ y ∈ P, lPos y ≤ M := fun y hy => ((hmemP_char y hy).2 lW M hlW_max hM_pos).2.1
      have hlPos_a : lPos a = M := by
        change lW (projW a) + M * coordA a = M; rw [hproj_a.1, hproj_a.2, map_zero]; ring
      have hlPos_eq_iff : ∀ y ∈ P, y ∈ lPos.toExposed P ↔ lPos y = M := fun y hy => by
        constructor
        · intro h; exact le_antisymm (hmax_P y hy) (hlPos_a ▸ h.2 a haP)
        · intro h; exact ⟨hy, fun z hz => h.symm ▸ hmax_P z hz⟩
      apply Set.Subset.antisymm
      · intro x hx
        have hxP : x ∈ P := hx.1
        have hlx : lPos x = M := (hlPos_eq_iff x hxP).mp hx
        have hca : |coordA x| ≤ 1 := (hmemP_char x hxP).1
        have hca_le : coordA x ≤ 1 := (abs_le.mp hca).2
        by_cases ht1 : coordA x = 1
        · have hpw : projW x = 0 := hproj_zero_of_abs_one x hxP (by rw [ht1, abs_one])
          have hx_eq : x = a := by
            have h := (hdecomp x).choose_spec.1
            change (projW x : E) + coordA x • a = x at h
            rw [hpw, ht1, Submodule.coe_zero, zero_add, one_smul] at h
            exact h.symm
          rw [hx_eq]; exact subset_convexHull ℝ _ (Or.inr (mem_singleton a))
        · have ht_lt1 : coordA x < 1 := lt_of_le_of_ne hca_le ht1
          have ht_nn : 0 ≤ coordA x := by
            have h1 := ((hmemP_char x hxP).2 lW M hlW_max hM_pos).1.1
            change lW (projW x) + M * coordA x = M at hlx
            nlinarith
          let t := coordA x
          have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
          let w : W := (1 - t)⁻¹ • projW x
          have hlWw : lW w = M := by
            dsimp [w]; rw [map_smul, smul_eq_mul]
            change lW (projW x) + M * t = M at hlx
            have : lW (projW x) = M * (1 - t) := by linarith
            rw [this]; field_simp [h1mt.ne']
          have hwQ : w ∈ Q := by
            by_contra hnot
            obtain ⟨fW, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point
              (isPolytope_convex hQ) (isPolytope_isClosed hQ) hnot
            have hu_pos : 0 < u := by have := hlt_u 0 (interior_subset h0Q); rwa [map_zero] at this
            have hb := ((hmemP_char x hxP).2 fW u (fun z hz => (hlt_u z hz).le) hu_pos).2.1
            have hfw : fW (projW x) = (1 - t) * fW w := by
              dsimp [w]; rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ h1mt.ne']
            change fW (projW x) + u * t ≤ u at hb
            nlinarith
          have hwG : w ∈ G := (hlW_eq_G w hwQ).mp hlWw
          have hx_comb : x = (1 - t) • (w : E) + t • a := by
            have h := (hdecomp x).choose_spec.1
            change (projW x : E) + t • a = x at h
            rw [← h]; congr 1
            have hw_eq : (w : E) = (1 - t)⁻¹ • (projW x : E) := rfl
            rw [hw_eq, smul_inv_smul₀ h1mt.ne']
          rw [hx_comb]
          have hw_mem : (w : E) ∈ W.subtype '' G ∪ {a} := Or.inl ⟨w, hwG, rfl⟩
          exact (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ hw_mem)
            (subset_convexHull ℝ _ (Or.inr (mem_singleton a)))
            h1mt.le ht_nn (by ring)
      · refine convexHull_min ?_ (ContinuousLinearMap.toExposed.isExposed.convex (isPolytope_convex hP))
        rintro y (⟨w, hwG, rfl⟩ | hy)
        · rw [hlPos_eq_iff _ (hQ_sub_P ⟨w, hG.2.subset hwG, rfl⟩)]
          change lW (projW (w : E)) + M * coordA (w : E) = M
          rw [(hproj_W w).1, (hproj_W w).2, mul_zero, add_zero, (hlW_eq_G w (hG.2.subset hwG)).mpr hwG]
        · rw [mem_singleton_iff.mp hy]; exact (hlPos_eq_iff a haP).mpr hlPos_a
    -- 3. lNeg.toExposed P = convexHull ℝ ((W.subtype '' G) ∪ {-a}) (exact symmetric proof!)
    have hlNeg_eq : lNeg.toExposed P = convexHull ℝ ((W.subtype '' G) ∪ {-a}) := by
      have hmax_P : ∀ y ∈ P, lNeg y ≤ M := fun y hy => ((hmemP_char y hy).2 lW M hlW_max hM_pos).2.2
      have hlNeg_na : lNeg (-a) = M := by
        change lW (projW (-a)) - M * coordA (-a) = M; rw [hproj_na.1, hproj_na.2, map_zero]; ring
      have hlNeg_eq_iff : ∀ y ∈ P, y ∈ lNeg.toExposed P ↔ lNeg y = M := fun y hy => by
        constructor
        · intro h; exact le_antisymm (hmax_P y hy) (hlNeg_na ▸ h.2 (-a) hnaP)
        · intro h; exact ⟨hy, fun z hz => h.symm ▸ hmax_P z hz⟩
      apply Set.Subset.antisymm
      · intro x hx
        have hxP : x ∈ P := hx.1
        have hlx : lNeg x = M := (hlNeg_eq_iff x hxP).mp hx
        have hca : |coordA x| ≤ 1 := (hmemP_char x hxP).1
        have hca_ge : -1 ≤ coordA x := (abs_le.mp hca).1
        by_cases htm1 : coordA x = -1
        · have hpw : projW x = 0 := hproj_zero_of_abs_one x hxP (by rw [htm1, abs_neg, abs_one])
          have hx_eq : x = -a := by
            have h := (hdecomp x).choose_spec.1
            change (projW x : E) + coordA x • a = x at h
            rw [hpw, htm1, Submodule.coe_zero, zero_add, neg_one_smul] at h
            exact h.symm
          rw [hx_eq]; exact subset_convexHull ℝ _ (Or.inr (mem_singleton (-a)))
        · have ht_gt : -1 < coordA x := lt_of_le_of_ne hca_ge (Ne.symm htm1)
          have ht_np : coordA x ≤ 0 := by
            have h1 := ((hmemP_char x hxP).2 lW M hlW_max hM_pos).1.1
            change lW (projW x) - M * coordA x = M at hlx
            nlinarith
          let s := -coordA x
          have hs_nn : 0 ≤ s := by dsimp [s]; linarith
          have h1ms : 0 < 1 - s := by dsimp [s]; linarith
          let w : W := (1 - s)⁻¹ • projW x
          have hlWw : lW w = M := by
            dsimp [w]; rw [map_smul, smul_eq_mul]
            change lW (projW x) - M * coordA x = M at hlx
            have : lW (projW x) = M * (1 - s) := by dsimp [s]; linarith
            rw [this]; field_simp [h1ms.ne']
          have hwQ : w ∈ Q := by
            by_contra hnot
            obtain ⟨fW, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point
              (isPolytope_convex hQ) (isPolytope_isClosed hQ) hnot
            have hu_pos : 0 < u := by have := hlt_u 0 (interior_subset h0Q); rwa [map_zero] at this
            have hb := ((hmemP_char x hxP).2 fW u (fun z hz => (hlt_u z hz).le) hu_pos).2.2
            have hfw : fW (projW x) = (1 - s) * fW w := by
              dsimp [w]; rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ h1ms.ne']
            have : fW (projW x) + u * s ≤ u := by dsimp [s]; linarith
            nlinarith
          have hwG : w ∈ G := (hlW_eq_G w hwQ).mp hlWw
          have hx_comb : x = (1 - s) • (w : E) + s • (-a) := by
            have h := (hdecomp x).choose_spec.1
            change (projW x : E) + coordA x • a = x at h
            rw [← h, smul_neg]
            have hw_eq : (w : E) = (1 - s)⁻¹ • (projW x : E) := rfl
            rw [hw_eq, smul_inv_smul₀ h1ms.ne']
            dsimp [s]; rw [neg_smul, neg_neg]
          rw [hx_comb]
          have hw_mem : (w : E) ∈ W.subtype '' G ∪ {-a} := Or.inl ⟨w, hwG, rfl⟩
          exact (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ hw_mem)
            (subset_convexHull ℝ _ (Or.inr (mem_singleton (-a))))
            h1ms.le hs_nn (by ring)
      · refine convexHull_min ?_ (ContinuousLinearMap.toExposed.isExposed.convex (isPolytope_convex hP))
        rintro y (⟨w, hwG, rfl⟩ | hy)
        · rw [hlNeg_eq_iff _ (hQ_sub_P ⟨w, hG.2.subset hwG, rfl⟩)]
          change lW (projW (w : E)) - M * coordA (w : E) = M
          rw [(hproj_W w).1, (hproj_W w).2, mul_zero, sub_zero, (hlW_eq_G w (hG.2.subset hwG)).mpr hwG]
        · rw [mem_singleton_iff.mp hy]; exact (hlNeg_eq_iff (-a) hnaP).mpr hlNeg_na
    -- Package all 7 conclusions cleanly!
    have hF0 : W.subtype '' G ∈ nonemptyFacesE P :=
      ⟨hG.1.image _, hlZero_eq ▸ ContinuousLinearMap.toExposed.isExposed⟩
    have hFPos : convexHull ℝ ((W.subtype '' G) ∪ {a}) ∈ nonemptyFacesE P :=
      ⟨⟨a, subset_convexHull ℝ _ (Or.inr (mem_singleton a))⟩, hlPos_eq ▸ ContinuousLinearMap.toExposed.isExposed⟩
    have hFNeg : convexHull ℝ ((W.subtype '' G) ∪ {-a}) ∈ nonemptyFacesE P :=
      ⟨⟨-a, subset_convexHull ℝ _ (Or.inr (mem_singleton (-a)))⟩, hlNeg_eq ▸ ContinuousLinearMap.toExposed.isExposed⟩
    refine ⟨hF0, hFPos, hFNeg, ?_, ?_, ?_, ?_⟩
    · rintro F (rfl | rfl | rfl)
      · ext w; simp
      · ext w; simp only [mem_setOf_eq]
        rw [← hlPos_eq]
        constructor
        · intro hw
          have h1 : lPos (w : E) = M := by
            have hle : lPos (w : E) ≤ M := ((hmemP_char (w : E) hw.1).2 lW M hlW_max hM_pos).2.1
            have hge := hw.2 a haP
            have hla : lPos a = M := by change lW (projW a) + M * coordA a = M; rw [hproj_a.1, hproj_a.2, map_zero]; ring
            linarith
          change lW (projW (w : E)) + M * coordA (w : E) = M at h1
          rw [(hproj_W w).1, (hproj_W w).2, mul_zero, add_zero] at h1
          have hwQ : w ∈ Q := (((hmemP_char (w : E) hw.1).2 lW M hlW_max hM_pos).1.2 (by rw [(hproj_W w).1]; exact h1)).2 |> fun h => by rwa [(hproj_W w).1] at h
          exact (hlW_eq_G w hwQ).mp h1
        · intro hwG; rw [hlPos_eq]; exact subset_convexHull ℝ _ (Or.inl ⟨w, hwG, rfl⟩)
      · ext w; simp only [mem_setOf_eq]
        rw [← hlNeg_eq]
        constructor
        · intro hw
          have h1 : lNeg (w : E) = M := by
            have hle : lNeg (w : E) ≤ M := ((hmemP_char (w : E) hw.1).2 lW M hlW_max hM_pos).2.2
            have hge := hw.2 (-a) hnaP
            have hlna : lNeg (-a) = M := by change lW (projW (-a)) - M * coordA (-a) = M; rw [hproj_na.1, hproj_na.2, map_zero]; ring
            linarith
          change lW (projW (w : E)) - M * coordA (w : E) = M at h1
          rw [(hproj_W w).1, (hproj_W w).2, mul_zero, sub_zero] at h1
          have hwQ : w ∈ Q := (((hmemP_char (w : E) hw.1).2 lW M hlW_max hM_pos).1.2 (by rw [(hproj_W w).1]; exact h1)).2 |> fun h => by rwa [(hproj_W w).1] at h
          exact (hlW_eq_G w hwQ).mp h1
        · intro hwG; rw [hlNeg_eq]; exact subset_convexHull ℝ _ (Or.inl ⟨w, hwG, rfl⟩)
    · exact ⟨fun ⟨w, _, hw⟩ => ha (hw ▸ w.2),
        fun ⟨w, _, hw⟩ => ha (by have := neg_mem w.2; change (w : E) = -a at hw; rwa [hw, neg_neg] at this)⟩
    · refine ⟨subset_convexHull ℝ _ (Or.inr (mem_singleton a)), fun hna => ?_⟩
      rw [← hlPos_eq] at hna
      have h1 := hna.2 a haP
      change lW (projW a) + M * coordA a ≤ lW (projW (-a)) + M * coordA (-a) at h1
      rw [hproj_a.1, hproj_a.2, hproj_na.1, hproj_na.2, map_zero] at h1
      linarith
    · refine ⟨subset_convexHull ℝ _ (Or.inr (mem_singleton (-a))), fun ha_in => ?_⟩
      rw [← hlNeg_eq] at ha_in
      have h1 := ha_in.2 (-a) hnaP
      change lW (projW (-a)) - M * coordA (-a) ≤ lW (projW a) - M * coordA a at h1
      rw [hproj_a.1, hproj_a.2, hproj_na.1, hproj_na.2, map_zero] at h1
      linarith
  -- Also {a} and {-a} are exposed faces of P (exposed by coordA and -coordA)!
  have ha_exp : ({a} : Set E) ∈ nonemptyFacesE P := by
    refine ⟨singleton_nonempty a, fun _ => ⟨coordA, ?_⟩⟩
    ext x; simp only [mem_singleton_iff, mem_setOf_eq]
    constructor
    · rintro rfl; exact ⟨haP, fun y hy => by rw [hproj_a.2]; exact (abs_le.mp (hmemP_char y hy).1).2⟩
    · rintro ⟨hxP, hmax⟩
      have ht1 : coordA x = 1 := le_antisymm (abs_le.mp (hmemP_char x hxP).1).2 (hproj_a.2 ▸ hmax a haP)
      have hpw : projW x = 0 := hproj_zero_of_abs_one x hxP (by rw [ht1, abs_one])
      have h := (hdecomp x).choose_spec.1
      change (projW x : E) + coordA x • a = x at h
      rw [hpw, ht1, Submodule.coe_zero, zero_add, one_smul] at h; exact h.symm
  have hna_exp : ({-a} : Set E) ∈ nonemptyFacesE P := by
    refine ⟨singleton_nonempty (-a), fun _ => ⟨-coordA, ?_⟩⟩
    ext x; simp only [mem_singleton_iff, mem_setOf_eq, ContinuousLinearMap.neg_apply]
    constructor
    · rintro rfl; exact ⟨hnaP, fun y hy => by rw [hproj_na.2]; linarith [(abs_le.mp (hmemP_char y hy).1).1]⟩
    · rintro ⟨hxP, hmax⟩
      have htm1 : coordA x = -1 := le_antisymm (by have := hmax (-a) hnaP; rw [hproj_na.2] at this; linarith)
        (abs_le.mp (hmemP_char x hxP).1).1
      have hpw : projW x = 0 := hproj_zero_of_abs_one x hxP (by rw [htm1, abs_neg, abs_one])
      have h := (hdecomp x).choose_spec.1
      change (projW x : E) + coordA x • a = x at h
      rw [hpw, htm1, Submodule.coe_zero, zero_add, neg_one_smul] at h; exact h.symm
  have hslice_P : {w : W | (w : E) ∈ P} = Q := by
    ext w; simp only [mem_setOf_eq]
    constructor
    · intro hwP
      by_contra hnot
      obtain ⟨fW, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point
        (isPolytope_convex hQ) (isPolytope_isClosed hQ) hnot
      have hu_pos : 0 < u := by have := hlt_u 0 (interior_subset h0Q); rwa [map_zero] at this
      have h1 := ((hmemP_char (w : E) hwP).2 fW u (fun z hz => (hlt_u z hz).le) hu_pos).1.1
      rw [(hproj_W w).1] at h1; linarith
    · intro hwQ; exact hQ_sub_P ⟨w, hwQ, rfl⟩
  exact ⟨haP, hnaP, ha_exp, hna_exp, hslice_P, h3faces⟩

/-- **Bipyramid Face Count Theorem**: if `W ⊆ E` is a codimension-1 subspace, `a ∉ W`,
`Q ⊆ W` is a full-dimensional origin-symmetric polytope in `W`, and
`P = convexHull ℝ ((Subtype.val '' Q) ∪ {a, -a})`, then:
- `3 * (nonemptyFacesE Q).ncard ≤ (nonemptyFacesE P).ncard`, and
- `2 * fNum Q (d - 2) ≤ fNum P (d - 1)` (for `d ≥ 2`). -/
lemma bipyramid_bounds {W : Submodule ℝ E} {a : E} (ha : a ∉ W)
    (hcodim : Module.finrank ℝ W + 1 = Module.finrank ℝ E)
    {Q : Set W} (hQ : IsPolytope Q) (h0Q : (0 : W) ∈ interior Q)
    (_hsymQ : ∀ w ∈ Q, -w ∈ Q)
    {P : Set E} (hP : IsPolytope P)
    (hP_eq : P = convexHull ℝ ((W.subtype '' Q) ∪ {a, -a})) :
    3 * (nonemptyFacesE Q).ncard ≤ (nonemptyFacesE P).ncard ∧
    (2 ≤ Module.finrank ℝ E → 2 * fNum Q (Module.finrank ℝ E - 2) ≤ fNum P (Module.finrank ℝ E - 1)) := by
  obtain ⟨haP, hnaP, ha_exp, hna_exp, hslice_P, h3faces⟩ :=
    bipyramid_faces_setup ha hcodim hQ h0Q hP hP_eq
  -- Part 1: 3 * (nonemptyFacesE Q).ncard ≤ (nonemptyFacesE P).ncard
  have hpart1 : 3 * (nonemptyFacesE Q).ncard ≤ (nonemptyFacesE P).ncard := by
    let φ : Set W × Fin 3 → Set E := fun p =>
      if p.1 = Q then
        match p.2 with | 0 => P | 1 => {a} | 2 => {-a}
      else
        match p.2 with
        | 0 => W.subtype '' p.1
        | 1 => convexHull ℝ ((W.subtype '' p.1) ∪ {a})
        | 2 => convexHull ℝ ((W.subtype '' p.1) ∪ {-a})
    have hmaps : MapsTo φ (nonemptyFacesE Q ×ˢ Set.univ) (nonemptyFacesE P) := by
      rintro ⟨G, k⟩ ⟨hG, _⟩
      dsimp only [φ]
      split_ifs with hGQ
      · fin_cases k
        · exact ⟨⟨a, haP⟩, IsExposed.refl P⟩
        · exact ha_exp
        · exact hna_exp
      · have h3 := h3faces G hG hGQ
        fin_cases k
        · exact h3.1
        · exact h3.2.1
        · exact h3.2.2.1
    have hinj : InjOn φ (nonemptyFacesE Q ×ˢ Set.univ) := by
      rintro ⟨G₁, k₁⟩ ⟨hG₁, _⟩ ⟨G₂, k₂⟩ ⟨hG₂, _⟩ heq
      have hslice_a : {w : W | (w : E) ∈ ({a} : Set E)} = ∅ := by
        ext w; simp only [mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; exact ha (h ▸ w.2)
      have hslice_na : {w : W | (w : E) ∈ ({-a} : Set E)} = ∅ := by
        ext w; simp only [mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; exact ha (by have := neg_mem w.2; rwa [h, neg_neg] at this)
      have hna_ne_a : -a ≠ a := fun h => ha (by
        have h2 : (2 : ℝ) • a = 0 := by
          have : a + a = 0 := by calc a + a = a + (-a) := by rw [h]
            _ = 0 := add_neg_cancel a
          simpa [two_smul] using this
        have ha0 : a = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [ha0]; exact zero_mem W)
      -- Characterize φ (G, k) directly via slice, a ∈ ·, -a ∈ ·
      have hchar_φ : ∀ G ∈ nonemptyFacesE Q, ∀ k : Fin 3,
          (a ∈ φ (G, k) ↔ (G = Q ∧ (k = 0 ∨ k = 1)) ∨ (G ≠ Q ∧ k = 1)) ∧
          (-a ∈ φ (G, k) ↔ (G = Q ∧ (k = 0 ∨ k = 2)) ∨ (G ≠ Q ∧ k = 2)) ∧
          ({w : W | (w : E) ∈ φ (G, k)} = if G = Q ∧ k ≠ 0 then ∅ else G) := by
        intro G hG k
        by_cases hGQ : G = Q
        · fin_cases k
          · refine ⟨by simp [φ, hGQ, haP], by simp [φ, hGQ, hnaP], by simp [φ, hGQ, hslice_P]⟩
          · refine ⟨by simp [φ, hGQ], by simp [φ, hGQ, hna_ne_a],
              by simp only [φ, hGQ, true_and, ↓reduceIte, if_pos (show (1 : Fin 3) ≠ 0 by decide)]; exact hslice_a⟩
          · refine ⟨by simp [φ, hGQ, hna_ne_a.symm], by simp [φ, hGQ],
              by simp only [φ, hGQ, true_and, ↓reduceIte, if_pos (show (2 : Fin 3) ≠ 0 by decide)]; exact hslice_na⟩
        · have h3 := h3faces G hG hGQ
          fin_cases k
          · refine ⟨by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun h => absurd h h3.2.2.2.2.1.1, fun ⟨_, h⟩ => absurd h (by decide)⟩,
              by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun h => absurd h h3.2.2.2.2.1.2, fun ⟨_, h⟩ => absurd h (by decide)⟩,
              by simp only [φ, hGQ, false_and, ↓reduceIte]; exact h3.2.2.2.1 _ (mem_insert _ _)⟩
          · refine ⟨by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun _ => ⟨hGQ, rfl⟩, fun _ => h3.2.2.2.2.2.1.1⟩,
              by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun h => absurd h h3.2.2.2.2.2.1.2, fun ⟨_, h⟩ => absurd h (by decide)⟩,
              by simp only [φ, hGQ, false_and, ↓reduceIte]; exact h3.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert _ _))⟩
          · refine ⟨by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun h => absurd h h3.2.2.2.2.2.2.2, fun ⟨_, h⟩ => absurd h (by decide)⟩,
              by simp only [φ, hGQ, false_and, false_or, ↓reduceIte]; exact ⟨fun _ => ⟨hGQ, rfl⟩, fun _ => h3.2.2.2.2.2.2.1⟩,
              by simp only [φ, hGQ, false_and, ↓reduceIte]; exact h3.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))⟩
      have hc1 := hchar_φ G₁ hG₁ k₁
      have hc2 := hchar_φ G₂ hG₂ k₂
      have heqa : a ∈ φ (G₁, k₁) ↔ a ∈ φ (G₂, k₂) := by rw [heq]
      have heqna : -a ∈ φ (G₁, k₁) ↔ -a ∈ φ (G₂, k₂) := by rw [heq]
      have heqs : {w : W | (w : E) ∈ φ (G₁, k₁)} = {w : W | (w : E) ∈ φ (G₂, k₂)} := by rw [heq]
      rw [hc1.1, hc2.1] at heqa
      rw [hc1.2.1, hc2.2.1] at heqna
      rw [hc1.2.2, hc2.2.2] at heqs
      have hGeq : G₁ = G₂ := by
        by_cases h1 : G₁ = Q ∧ k₁ ≠ 0 <;> by_cases h2 : G₂ = Q ∧ k₂ ≠ 0
        · rw [h1.1, h2.1]
        · rw [if_pos h1, if_neg h2] at heqs; exact absurd heqs.symm hG₂.1.ne_empty
        · rw [if_neg h1, if_pos h2] at heqs; exact absurd heqs hG₁.1.ne_empty
        · rw [if_neg h1, if_neg h2] at heqs; exact heqs
      have hkeq : k₁ = k₂ := by
        fin_cases k₁ <;> fin_cases k₂ <;>
          first | rfl | (exfalso; by_cases hQ2 : G₂ = Q <;> simp [hGeq, hQ2, Fin.ext_iff] at heqa heqna)
      exact Prod.ext hGeq hkeq
    have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj (nonemptyFacesE_finite hP)
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm] at hle
    exact hle
  -- Part 2: 2 * fNum Q (d - 2) ≤ fNum P (d - 1)
  refine ⟨hpart1, fun hd2 => ?_⟩
  let d := Module.finrank ℝ E
  let ψ : Set W × Bool → Set E := fun p =>
    if p.2 then convexHull ℝ ((W.subtype '' p.1) ∪ {a})
    else convexHull ℝ ((W.subtype '' p.1) ∪ {-a})
  have hdim_pyr : ∀ (G : Set W) (b : Bool), G ∈ nonemptyFacesE Q → faceDim G = d - 2 →
      faceDim (ψ (G, b)) = d - 1 := by
    intro G b hG hGdim
    obtain ⟨w₀, hw₀G⟩ := hG.1
    let apex : E := if b then a else -a
    have hapex_notW : apex ∉ W := by
      cases b
      · exact fun h => ha (by dsimp [apex] at h; have := neg_mem h; rwa [neg_neg] at this)
      · exact ha
    have hvs_eq : vectorSpan ℝ (ψ (G, b)) = (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {apex - (w₀ : E)} := by
      have hψ_eq : ψ (G, b) = convexHull ℝ ((W.subtype '' G) ∪ {apex}) := by cases b <;> rfl
      rw [hψ_eq]
      apply le_antisymm
      · let S0 := (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {apex - (w₀ : E)}
        have hsub : convexHull ℝ ((W.subtype '' G) ∪ {apex}) ⊆ {y : E | y - (w₀ : E) ∈ S0} := by
          refine convexHull_min ?_ ?_
          · rintro _ (⟨w, hwG, rfl⟩ | rfl)
            · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hwG hw₀G))
            · exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
          · intro u hu v hv s t _ _ hst
            change s • u + t • v - (w₀ : E) ∈ S0
            have : s • u + t • v - (w₀ : E) = s • (u - (w₀ : E)) + t • (v - (w₀ : E)) := by
              calc s • u + t • v - (w₀ : E) = s • u + t • v - (s + t) • (w₀ : E) := by rw [hst, one_smul]
                _ = s • (u - (w₀ : E)) + t • (v - (w₀ : E)) := by module
            rw [this]; exact add_mem (S0.smul_mem s hu) (S0.smul_mem t hv)
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change x - y ∈ S0
        rw [show x - y = (x - (w₀ : E)) - (y - (w₀ : E)) by abel]
        exact sub_mem (hsub hx) (hsub hy)
      · refine sup_le ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨u, huG, v, hvG, rfl⟩
          exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Or.inl ⟨u, huG, rfl⟩))
            (subset_convexHull ℝ _ (Or.inl ⟨v, hvG, rfl⟩))
        · rw [Submodule.span_singleton_le_iff_mem]
          exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Or.inr (mem_singleton apex)))
            (subset_convexHull ℝ _ (Or.inl ⟨w₀, hw₀G, rfl⟩))
    have hnot_in : apex - (w₀ : E) ∉ (vectorSpan ℝ G).map W.subtype := by
      rintro ⟨u, _, hu⟩
      apply hapex_notW
      have hu' : (u : E) = apex - (w₀ : E) := hu
      have : apex = (u : E) + (w₀ : E) := by rw [hu']; abel
      rw [this]; exact add_mem u.2 w₀.2
    have hne0 : apex - (w₀ : E) ≠ 0 := fun h => hapex_notW (by rw [sub_eq_zero.mp h]; exact w₀.2)
    have hdisj : Disjoint ((vectorSpan ℝ G).map W.subtype) (Submodule.span ℝ {apex - (w₀ : E)}) := by
      rw [Submodule.disjoint_span_singleton' hne0]; exact hnot_in
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq ((vectorSpan ℝ G).map W.subtype)
      (Submodule.span ℝ {apex - (w₀ : E)})
    have hinf : (vectorSpan ℝ G).map W.subtype ⊓ Submodule.span ℝ {apex - (w₀ : E)} = ⊥ := disjoint_iff.mp hdisj
    have h0' : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype ⊓ Submodule.span ℝ {apex - (w₀ : E)}) = 0 := by
      rw [hinf]; exact finrank_bot ℝ E
    have h1 : Module.finrank ℝ (Submodule.span ℝ {apex - (w₀ : E)}) = 1 := finrank_span_singleton hne0
    have hmap : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype) = faceDim G :=
      Submodule.finrank_map_subtype_eq W (vectorSpan ℝ G)
    unfold faceDim at hGdim hmap ⊢
    rw [hvs_eq]; omega
  have hmaps2 : MapsTo ψ ({G ∈ nonemptyFacesE Q | faceDim G = d - 2} ×ˢ Set.univ)
      {F ∈ nonemptyFacesE P | faceDim F = d - 1} := by
    rintro ⟨G, b⟩ ⟨⟨hG, hGdim⟩, _⟩
    have hGne : G ≠ Q := by
      intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩] at hGdim; omega
    have h3 := h3faces G hG hGne
    refine ⟨?_, hdim_pyr G b hG hGdim⟩
    cases b
    · exact h3.2.2.1
    · exact h3.2.1
  have hinj2 : InjOn ψ ({G ∈ nonemptyFacesE Q | faceDim G = d - 2} ×ˢ Set.univ) := by
    rintro ⟨G₁, b₁⟩ ⟨⟨hG₁, hG₁dim⟩, _⟩ ⟨G₂, b₂⟩ ⟨⟨hG₂, hG₂dim⟩, _⟩ heq
    have h1ne : G₁ ≠ Q := by intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩] at hG₁dim; omega
    have h2ne : G₂ ≠ Q := by intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩] at hG₂dim; omega
    have h31 := h3faces G₁ hG₁ h1ne
    have h32 := h3faces G₂ hG₂ h2ne
    have hW1 : {w : W | (w : E) ∈ ψ (G₁, b₁)} = G₁ := by
      cases b₁
      · exact h31.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
      · exact h31.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert _ _))
    have hW2 : {w : W | (w : E) ∈ ψ (G₂, b₂)} = G₂ := by
      cases b₂
      · exact h32.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
      · exact h32.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert _ _))
    have hGeq : G₁ = G₂ := by rw [← hW1, heq, hW2]
    subst hGeq
    congr 1
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; simp only [ψ, Bool.false_eq_true, ↓reduceIte] at heq; exact h31.2.2.2.2.2.1.2 (heq ▸ h31.2.2.2.2.2.2.1)
    · exfalso; simp only [ψ, Bool.false_eq_true, ↓reduceIte] at heq; exact h31.2.2.2.2.2.2.2 (heq ▸ h31.2.2.2.2.2.1.1)
    · rfl
  have hfinF : ({F ∈ nonemptyFacesE P | faceDim F = d - 1}).Finite :=
    (nonemptyFacesE_finite hP).subset (fun _ h => h.1)
  have hle := Set.ncard_le_ncard_of_injOn ψ hmaps2 hinj2 hfinF
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] at hle
  exact hle

/-! ### Incidence Counting Lemmas for 3- and 4-Polytopes -/

/-- Number of `k`-faces of `P` contained in a face `F` of `P`. -/
noncomputable def fNumIn (P F : Set E) (k : ℕ) : ℕ :=
  {G ∈ nonemptyFacesE P | faceDim G = k ∧ G ⊆ F}.ncard

/-- `fNumIn P F k` equals `fNum FW k` for the subspace embedding `FW` of `F`. -/
lemma fNumIn_eq_fNum_embed {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) (k : ℕ) :
    ∃ (FW : Set (vectorSpan ℝ F)), IsPolytope FW ∧ (0 : vectorSpan ℝ F) ∈ interior FW ∧
      ∀ j, fNumIn P F j = fNum FW j := by
  obtain ⟨x₀, FW, _, hFW, h0FW, _, hbij, hdim⟩ := face_embed_subspace hP hF
  refine ⟨FW, hFW, h0FW, fun j => ?_⟩
  have hbij_j : BijOn (fun G : Set (vectorSpan ℝ F) => (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G)
      {G ∈ nonemptyFacesE FW | faceDim G = j}
      {H ∈ nonemptyFacesE P | faceDim H = j ∧ H ⊆ F} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro G ⟨hG, hGj⟩
      have h1 := hbij.mapsTo hG
      have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdim G hG
      exact ⟨h1.1, by rw [h2, hGj], h1.2⟩
    · rintro G₁ ⟨hG₁, _⟩ G₂ ⟨hG₂, _⟩ h
      exact hbij.injOn hG₁ hG₂ h
    · rintro H ⟨hH, hHj, hHF⟩
      obtain ⟨G, hG, hGH⟩ := hbij.surjOn ⟨hH, hHF⟩
      have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdim G hG
      have hGH' : (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G = H := hGH
      exact ⟨G, ⟨hG, by rw [← h2, hGH', hHj]⟩, hGH⟩
  exact hbij_j.ncard_eq.symm

/-- Vertex degree of `v ∈ verts P`: number of edges (`1`-faces) of `P` containing `v`. -/
noncomputable def vertDeg (P : Set E) (v : E) : ℕ :=
  {e ∈ nonemptyFacesE P | faceDim e = 1 ∧ v ∈ e}.ncard

/-- Handshaking lemma for 1-skeleton of any polytope: `2 * f_1(P) = ∑_{v ∈ verts P} vertDeg P v`. -/
lemma two_mul_f1_eq_sum_vertDeg {P : Set E} (hP : IsPolytope P) :
    2 * fNum P 1 = ∑ v ∈ (verts_finite hP).toFinset, vertDeg P v := by
  have hfinV := verts_finite hP
  have hfinF := nonemptyFacesE_finite hP
  let E1 := hfinF.toFinset.filter (fun e => faceDim e = 1)
  have hf1 : fNum P 1 = E1.card := by
    unfold fNum
    have hf : ({e ∈ nonemptyFacesE P | faceDim e = 1}).Finite := hfinF.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hf]
    congr 1; ext e; simp [E1]
  rw [hf1]
  -- Double count {(v, e) ∈ V × E1 | v ∈ e}
  have hLHS : ∑ e ∈ E1, (hfinV.toFinset.filter (fun v => v ∈ e)).card = 2 * E1.card := by
    have hterm : ∀ e ∈ E1, (hfinV.toFinset.filter (fun v => v ∈ e)).card = 2 := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have he_face := hfinF.mem_toFinset.mp he'.1
      have h2 := card_verts_edge hP he_face he'.2
      have hfin_ve := verts_finite (face_isPolytope hP he_face)
      rw [Set.ncard_eq_toFinset_card _ hfin_ve] at h2
      rw [← h2]; congr 1; ext v
      simp [verts_of_face he_face]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : ∑ v ∈ hfinV.toFinset, (E1.filter (fun e => v ∈ e)).card =
      ∑ v ∈ hfinV.toFinset, vertDeg P v := by
    apply Finset.sum_congr rfl
    intro v _
    unfold vertDeg
    have hf : ({e ∈ nonemptyFacesE P | faceDim e = 1 ∧ v ∈ e}).Finite := hfinF.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hf]
    congr 1; ext e; simp only [E1, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq, and_assoc]
  rw [← hLHS, ← hRHS]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Ridge-facet double counting (`d ≥ 2`): `2 * f_{d-2}(P) = ∑_{F facet} fNumIn P F (d - 2)`. -/
lemma two_mul_ridge_eq_sum_facets {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : 2 ≤ Module.finrank ℝ E) :
    2 * fNum P (Module.finrank ℝ E - 2) =
      ∑ F ∈ (nonemptyFacesE_finite hP).toFinset.filter (fun F => faceDim F = Module.finrank ℝ E - 1),
        fNumIn P F (Module.finrank ℝ E - 2) := by
  let d := Module.finrank ℝ E
  have hfinF := nonemptyFacesE_finite hP
  let Ridges := hfinF.toFinset.filter (fun R => faceDim R = d - 2)
  let Facets := hfinF.toFinset.filter (fun F => faceDim F = d - 1)
  have hR_card : fNum P (d - 2) = Ridges.card := by
    unfold fNum
    have hf : ({R ∈ nonemptyFacesE P | faceDim R = d - 2}).Finite := hfinF.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hf]; congr 1; ext R; simp only [Ridges, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
  rw [hR_card]
  have hLHS : ∑ R ∈ Ridges, (Facets.filter (fun F => R ⊆ F)).card = 2 * Ridges.card := by
    have hterm : ∀ R ∈ Ridges, (Facets.filter (fun F => R ⊆ F)).card = 2 := by
      intro R hR
      have hR' := Finset.mem_filter.mp hR
      have h2 := card_facets_containing_ridge hP h0 hd (hfinF.mem_toFinset.mp hR'.1) hR'.2
      have hf : ({F ∈ nonemptyFacesE P | faceDim F = d - 1 ∧ R ⊆ F}).Finite := hfinF.subset (fun _ h => h.1)
      rw [Set.ncard_eq_toFinset_card _ hf] at h2
      rw [← h2]; congr 1; ext F; simp only [Facets, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq, and_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : ∑ F ∈ Facets, (Ridges.filter (fun R => R ⊆ F)).card =
      ∑ F ∈ Facets, fNumIn P F (d - 2) := by
    apply Finset.sum_congr rfl
    intro F _
    unfold fNumIn
    have hf : ({R ∈ nonemptyFacesE P | faceDim R = d - 2 ∧ R ⊆ F}).Finite := hfinF.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hf]; congr 1; ext R; simp only [Ridges, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq, and_assoc]
  rw [← hLHS, ← hRHS]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Dual vertex-figure identity: for `v ∈ verts P` (`d ≥ 2`), `vertDeg P v = fNumIn (polar P) (dualFace P {v}) (d - 2)`
and `{F facet of P | v ∈ F}.ncard = fNumIn (polar P) (dualFace P {v}) 0`! -/
lemma vert_star_dual {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ∈ verts P) :
    vertDeg P v = fNumIn (polar P) (dualFace P {v}) (Module.finrank ℝ E - 2) ∧
    {F ∈ nonemptyFacesE P | faceDim F = Module.finrank ℝ E - 1 ∧ v ∈ F}.ncard =
      fNumIn (polar P) (dualFace P {v}) 0 := by
  let d := Module.finrank ℝ E
  have hPol := polar_isPolytope hP h0
  have h0Pol := zero_mem_interior_polar hP
  have hsing : ({v} : Set E) ∈ nonemptyFacesE P :=
    ⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv⟩
  have hsing_ne : ({v} : Set E) ≠ P := by
    intro h
    have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩
    rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
  have hdual_v := dualFace_mem_proper hP h0 hsing hsing_ne
  -- General bijection for any k < d: {F ∈ faces P | dim F = k ∧ v ∈ F} ↔ {G ∈ faces P° | dim G = d - 1 - k ∧ G ⊆ {v}*}
  have hbij_k : ∀ (k : ℕ), k < d →
      {F ∈ nonemptyFacesE P | faceDim F = k ∧ v ∈ F}.ncard =
        fNumIn (polar P) (dualFace P {v}) (d - 1 - k) := by
    intro k hk
    have hbij : BijOn (dualFace P)
        {F ∈ nonemptyFacesE P | faceDim F = k ∧ v ∈ F}
        {G ∈ nonemptyFacesE (polar P) | faceDim G = d - 1 - k ∧ G ⊆ dualFace P {v}} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro F ⟨hF, hFdim, hvF⟩
        have hFne : F ≠ P := by
          intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at hFdim; omega
        have hdF := dualFace_mem_proper hP h0 hF hFne
        have hdimF := faceDim_dualFace hP h0 hF hFne
        have hsub := (dualFace_subset_iff hP h0 hsing hsing_ne hF hFne).mpr (singleton_subset_iff.mpr hvF)
        exact ⟨hdF.1, by omega, hsub⟩
      · rintro F₁ ⟨hF₁, h1, _⟩ F₂ ⟨hF₂, h2, _⟩ heq
        have h1ne : F₁ ≠ P := by intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at h1; omega
        have h2ne : F₂ ≠ P := by intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩] at h2; omega
        rw [← dualFace_dualFace_eq hP h0 hF₁ h1ne, ← dualFace_dualFace_eq hP h0 hF₂ h2ne, heq]
      · rintro G ⟨hG, hGdim, hGsub⟩
        have hGne : G ≠ polar P := by
          intro h; rw [h, faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩] at hGdim; omega
        have hdG := dualFace_mem_proper hPol h0Pol hG hGne
        rw [polar_polar_eq hP h0] at hdG
        have hdimG := faceDim_dualFace hPol h0Pol hG hGne
        have hsub := (dualFace_subset_iff hPol h0Pol hG hGne hdual_v.1 hdual_v.2).mpr hGsub
        rw [dualFace_dualFace_eq hP h0 hsing hsing_ne] at hsub
        refine ⟨dualFace (polar P) G, ⟨hdG.1, by omega, singleton_subset_iff.mp hsub⟩, ?_⟩
        have := dualFace_dualFace_eq hPol h0Pol hG hGne
        rwa [polar_polar_eq hP h0] at this
    exact hbij.ncard_eq
  refine ⟨?_, ?_⟩
  · have h1 := hbij_k 1 (by omega)
    simpa [vertDeg, show d - 1 - 1 = d - 2 by omega] using h1
  · have h2 := hbij_k (d - 1) (by omega)
    simpa [show d - 1 - (d - 1) = 0 by omega] using h2

/-- Every vertex of a `d`-polytope (`d ≥ 2`) has degree at least `d`. -/
lemma dim_le_vertDeg {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ∈ verts P) :
    Module.finrank ℝ E ≤ vertDeg P v := by
  let d := Module.finrank ℝ E
  have hPol := polar_isPolytope hP h0
  have h0Pol := zero_mem_interior_polar hP
  have hsing : ({v} : Set E) ∈ nonemptyFacesE P :=
    ⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv⟩
  have hsing_ne : ({v} : Set E) ≠ P := by
    intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩
    rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
  have hdual_v := dualFace_mem_proper hP h0 hsing hsing_ne
  have hdim_dv : faceDim (dualFace P {v}) = d - 1 := by
    have := faceDim_dualFace hP h0 hsing hsing_ne
    have h0' : faceDim ({v} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
    omega
  rw [(vert_star_dual hP h0 hd hv).1]
  obtain ⟨FW, hFW, h0FW, hcounts⟩ := fNumIn_eq_fNum_embed hPol hdual_v.1 (d - 2)
  rw [hcounts (d - 2)]
  have hdimW : Module.finrank ℝ (vectorSpan ℝ (dualFace P {v})) = d - 1 := hdim_dv
  -- By polarity on FW: fNum FW (d - 2) = fNum (polar FW) 0 ≥ (d - 1) + 1 = d!
  have hpol_f := fNum_polar hFW h0FW (k := 0) (by omega)
  have hsub_eq : Module.finrank ℝ (vectorSpan ℝ (dualFace P {v})) - 1 - 0 = d - 2 := by omega
  rw [hsub_eq] at hpol_f
  rw [← hpol_f, fNum_zero_eq_verts_ncard (polar_isPolytope hFW h0FW)]
  have hle := dim_add_one_le_verts_ncard (polar_isPolytope hFW h0FW)
    ⟨0, zero_mem_interior_polar hFW⟩ (by omega)
  omega

/-- Fundamental 3-polytope inequalities: for ANY 3-polytope `Q`, `3 f_0 ≤ 2 f_1`, `3 f_2 ≤ 2 f_1`,
`4 ≤ f_0`, `4 ≤ f_2`, and `f_0 ≥ 5 → 5 ≤ f_2`, and `f_2 = 4 → f_0 = 4`. -/
lemma poly3_inequalities {Q : Set E} (hQ : IsPolytope Q) (h0 : (0 : E) ∈ interior Q)
    (hd : Module.finrank ℝ E = 3) :
    3 * fNum Q 0 ≤ 2 * fNum Q 1 ∧
    3 * fNum Q 2 ≤ 2 * fNum Q 1 ∧
    4 ≤ fNum Q 0 ∧
    4 ≤ fNum Q 2 ∧
    (5 ≤ fNum Q 0 → 5 ≤ fNum Q 2) ∧
    (fNum Q 2 = 4 → fNum Q 0 = 4) := by
  have heul := euler_d3 hQ ⟨0, h0⟩ hd
  have h3f0 : 3 * fNum Q 0 ≤ 2 * fNum Q 1 := by
    rw [two_mul_f1_eq_sum_vertDeg hQ]
    have hsum : ∑ _v ∈ (verts_finite hQ).toFinset, (3 : ℕ) ≤
        ∑ v ∈ (verts_finite hQ).toFinset, vertDeg Q v := by
      apply Finset.sum_le_sum
      intro v hv
      have := dim_le_vertDeg hQ h0 (by omega) ((verts_finite hQ).mem_toFinset.mp hv)
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ (verts_finite hQ),
      ← fNum_zero_eq_verts_ncard hQ] at hsum
    exact hsum
  have hPol := polar_isPolytope hQ h0
  have h0Pol := zero_mem_interior_polar hQ
  have h3f2 : 3 * fNum Q 2 ≤ 2 * fNum Q 1 := by
    have hp0 := fNum_polar hQ h0 (k := 0) (by omega)
    have hp1 := fNum_polar hQ h0 (k := 1) (by omega)
    rw [hd] at hp0 hp1
    -- Apply 3 f_0 ≤ 2 f_1 to polar Q
    have hsum : 3 * fNum (polar Q) 0 ≤ 2 * fNum (polar Q) 1 := by
      rw [two_mul_f1_eq_sum_vertDeg hPol]
      have h1 : ∑ _v ∈ (verts_finite hPol).toFinset, (3 : ℕ) ≤
          ∑ v ∈ (verts_finite hPol).toFinset, vertDeg (polar Q) v := by
        apply Finset.sum_le_sum
        intro v hv
        have := dim_le_vertDeg hPol h0Pol (by omega) ((verts_finite hPol).mem_toFinset.mp hv)
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ (verts_finite hPol),
        ← fNum_zero_eq_verts_ncard hPol] at h1
      exact h1
    rw [hp0, hp1] at hsum
    exact hsum
  have hf0_ge4 : 4 ≤ fNum Q 0 := by
    rw [fNum_zero_eq_verts_ncard hQ]
    have := dim_add_one_le_verts_ncard hQ ⟨0, h0⟩ (by omega); omega
  have hf2_ge4 : 4 ≤ fNum Q 2 := by
    have hp0 := fNum_polar hQ h0 (k := 0) (by omega)
    rw [hd] at hp0
    rw [← hp0, fNum_zero_eq_verts_ncard hPol]
    have := dim_add_one_le_verts_ncard hPol ⟨0, h0Pol⟩ (by omega); omega
  exact ⟨h3f0, h3f2, hf0_ge4, hf2_ge4, fun h5 => by omega, fun h4 => by omega⟩

/-- **Kalai's Theorem in `d = 2`**: every cs 2-polytope has at least `9 = 3^2` nonempty faces. -/
theorem kalai_d2 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 2) :
    9 ≤ (nonemptyFacesE P).ncard := by
  rw [ncard_nonemptyFacesE_eq_one_add_sum hP ⟨0, h0⟩, hd, Finset.sum_range_succ, Finset.sum_range_one]
  have heul := euler_d2 hP ⟨0, h0⟩ hd
  have hf0 : 4 ≤ fNum P 0 := by
    rw [fNum_zero_eq_verts_ncard hP]
    have := two_mul_dim_le_verts_ncard hP h0 hsym; omega
  omega

/-- **Kalai's Theorem in `d = 3`**: every cs 3-polytope has at least `27 = 3^3` nonempty faces. -/
theorem kalai_d3 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 3) :
    27 ≤ (nonemptyFacesE P).ncard := by
  have heul := euler_d3 hP ⟨0, h0⟩ hd
  have htot := ncard_nonemptyFacesE_eq_one_add_sum hP ⟨0, h0⟩
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
  have hf0_ge6 : 6 ≤ fNum P 0 := by
    rw [fNum_zero_eq_verts_ncard hP]
    have := two_mul_dim_le_verts_ncard hP h0 hsym; omega
  have hf2_ge6 : 6 ≤ fNum P 2 := by
    have hp := fNum_polar hP h0 (k := 0) (by omega)
    rw [hd] at hp
    rw [← hp, fNum_zero_eq_verts_ncard (polar_isPolytope hP h0)]
    have := two_mul_dim_le_verts_ncard (polar_isPolytope hP h0) (zero_mem_interior_polar hP) (polar_symm hsym)
    omega
  have hev0 : Even (fNum P 0) := even_fNum hP h0 hsym (by omega)
  have hev2 : Even (fNum P 2) := even_fNum hP h0 hsym (by omega)
  by_cases h6_0 : fNum P 0 = 6
  · have hcr := (crosspolytope_bounds hP h0 hsym (by omega)).1
    rw [hd] at hcr; norm_num at hcr; exact hcr
  · by_cases h6_2 : fNum P 2 = 6
    · rw [← ncard_nonemptyFacesE_polar hP h0]
      have hp0 := fNum_polar hP h0 (k := 0) (by omega)
      rw [hd] at hp0; norm_num at hp0
      have hcr := (crosspolytope_bounds (polar_isPolytope hP h0) (zero_mem_interior_polar hP)
        (polar_symm hsym) (by omega)).1
      rw [hd] at hcr; norm_num at hcr; exact hcr
    · -- Both f_0 ≥ 8 and f_2 ≥ 8!
      rcases hev0 with ⟨a, ha⟩
      rcases hev2 with ⟨b, hb⟩
      omega

end Section4_SymmetryAndLowDim

/-! ## Section 5: Elementary Rigidity-Free Proof of Kalai's `3^d` Theorem in `d = 4` & Main Theorem -/

section Section5_Dim4AndMain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a convex set `P` contains `±b i` for a basis `b : Fin d → E`, then `0 ∈ interior P`. -/
lemma zero_mem_interior_of_basis_symm {d : ℕ} (hd : 0 < d) {P : Set E} (hPconv : Convex ℝ P)
    (b : Module.Basis (Fin d) ℝ E) (hb : ∀ i : Fin d, b i ∈ P ∧ -b i ∈ P) :
    (0 : E) ∈ interior P := by
  have h0P : (0 : E) ∈ P := by
    let i0 : Fin d := ⟨0, hd⟩
    have hmid : (1 / 2 : ℝ) • b i0 + (1 / 2 : ℝ) • (-b i0) = 0 := by module
    rw [← hmid]
    exact hPconv (hb i0).1 (hb i0).2 (by norm_num) (by norm_num) (by norm_num)
  let N : E → ℝ := fun x => ∑ i : Fin d, |b.repr x i|
  have hN_cont : Continuous N := by
    apply continuous_finset_sum
    intro i _
    have hcoord : Continuous (fun x : E => b.repr x i) :=
      ((Finsupp.lapply (R := ℝ) i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
    exact continuous_abs.comp hcoord
  have hN0 : N 0 = 0 := by simp [N]
  have hsub : {x : E | N x < 1} ⊆ P := by
    intro x hx
    have hle1 : ∑ i : Fin d, |b.repr x i| ≤ 1 := le_of_lt hx
    -- Write x = (1 - N x) • 0 + ∑ i, |c_i| • (sign c_i • b i)
    let w0 : ℝ := 1 - N x
    let w : Fin d → ℝ := fun i => |b.repr x i|
    let pts : Fin d → E := fun i => if 0 ≤ b.repr x i then b i else -b i
    have hpts : ∀ i, pts i ∈ P := fun i => by dsimp [pts]; split_ifs; exact (hb i).1; exact (hb i).2
    have hx_eq : x = w0 • (0 : E) + ∑ i : Fin d, w i • pts i := by
      rw [smul_zero, zero_add]
      conv_lhs => rw [← b.sum_repr x]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w, pts]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]
      · push Not at hnn; rw [abs_of_neg hnn, smul_neg, neg_smul, neg_neg]
    -- Combine into convex combination over Option (Fin d)
    rw [hx_eq]
    by_cases hN0x : N x = 0
    · have hzero : ∀ i, w i = 0 := fun i => by
        have hsum0 : ∑ j : Fin d, |b.repr x j| = 0 := hN0x
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      simp [hzero, h0P]
    · have hNpos : 0 < N x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg _) (Ne.symm hN0x)
      let y : E := ∑ i : Fin d, (w i / N x) • pts i
      have hyP : y ∈ P := by
        apply hPconv.sum_mem (fun i _ => div_nonneg (abs_nonneg _) hNpos.le)
        · rw [← Finset.sum_div]; exact div_self hNpos.ne'
        · intro i _; exact hpts i
      have hcomb : w0 • (0 : E) + ∑ i : Fin d, w i • pts i = w0 • (0 : E) + N x • y := by
        congr 1; dsimp [y]; rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [smul_smul, mul_div_cancel₀ _ hNpos.ne']
      rw [hcomb]
      exact hPconv h0P hyP (by dsimp [w0]; linarith) hNpos.le (by dsimp [w0]; ring)
  exact mem_interior.mpr ⟨{x : E | N x < 1}, hsub, isOpen_lt hN_cont continuous_const, by simp [hN0]⟩

/-- For any proper face `F` of a polytope `P` with `0 ∈ interior P`, `finrank (span F) = faceDim F + 1`. -/
lemma finrank_span_eq_faceDim_add_one {P F : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hF : F ∈ nonemptyFacesE P) (hFne : F ≠ P) :
    Module.finrank ℝ (Submodule.span ℝ F) = faceDim F + 1 := by
  obtain ⟨y, hy⟩ := (dualFace_mem_proper hP h0 hF hFne).1.1
  obtain ⟨x₀, hx₀F⟩ := hF.1
  have hx₀_not : x₀ ∉ vectorSpan ℝ F := by
    intro hmem
    have horth : ∀ w ∈ vectorSpan ℝ F, inner ℝ w y = 0 := by
      intro w hw; rw [vectorSpan_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩; change inner ℝ (a - b) y = 0
        rw [inner_sub_left, hy.2 a ha, hy.2 b hb, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    linarith [horth x₀ hmem, hy.2 x₀ hx₀F]
  have hx₀_ne : x₀ ≠ 0 := fun h => zero_notMem_proper_face h0 hF hFne (h ▸ hx₀F)
  have hdisj : Disjoint (vectorSpan ℝ F) (Submodule.span ℝ {x₀}) := by
    rw [Submodule.disjoint_span_singleton' hx₀_ne]; exact hx₀_not
  have hspan_eq : Submodule.span ℝ F = vectorSpan ℝ F ⊔ Submodule.span ℝ {x₀} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [show x = (x - x₀) + x₀ by abel]
      exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hx hx₀F) (Submodule.subset_span (mem_singleton x₀))
    · refine sup_le ?_ (Submodule.span_mono (singleton_subset_iff.mpr hx₀F))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩; exact sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (Submodule.span ℝ {x₀})
  have hinf : vectorSpan ℝ F ⊓ Submodule.span ℝ {x₀} = ⊥ := disjoint_iff.mp hdisj
  have h0' : Module.finrank ℝ ↥(vectorSpan ℝ F ⊓ Submodule.span ℝ {x₀}) = 0 := by
    rw [hinf]; exact finrank_bot ℝ E
  have h1 : Module.finrank ℝ (Submodule.span ℝ {x₀}) = 1 := finrank_span_singleton hx₀_ne
  rw [hspan_eq]; unfold faceDim; omega

/-- `fNumIn P F 0 = (verts F).ncard` for every face `F` of a polytope `P`. -/
lemma fNumIn_zero_eq_verts_ncard {P F : Set E} (hP : IsPolytope P) (hF : F ∈ nonemptyFacesE P) :
    fNumIn P F 0 = (verts F).ncard := by
  have hbij : BijOn (fun v : E => ({v} : Set E)) (verts F)
      {G ∈ nonemptyFacesE P | faceDim G = 0 ∧ G ⊆ F} := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hv' : v ∈ verts P ∧ v ∈ F := by rwa [verts_of_face hF] at hv
      exact ⟨⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv'.1⟩,
        by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E, singleton_subset_iff.mpr hv'.2⟩
    · intro v₁ _ v₂ _ h; exact singleton_eq_singleton_iff.mp h
    · rintro G ⟨hG, hGdim, hGF⟩
      obtain ⟨v, hvP, rfl⟩ := (faceDim_eq_zero_iff hP hG).mp hGdim
      have hvF : v ∈ F := singleton_subset_iff.mp hGF
      exact ⟨v, by rw [verts_of_face hF]; exact ⟨hvP, hvF⟩, rfl⟩
  exact hbij.ncard_eq.symm

/-- **Degree-4 Vertex Peeling Setup**: given a cs 4-polytope `P` with `f_0(P) ≥ 10` and a vertex `v`
of degree `4`, produces its 4 neighbors `w : Fin 4 → E`, a functional `φ` with `φ(w i) = α > 0`,
`φ(v) = α + 1`, `φ(u) < α` for all other vertices `u`, positive cone representations
`u - v = ∑ λ_i • (w i - v)` (`λ_i ≥ 0`, `∑ λ_i > 1`), and the peeled cs 4-polytope
`P' = conv(verts P \ {v, -v})`. -/
private lemma peel_deg4_setup {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) (hf0 : 10 ≤ fNum P 0)
    {v : E} (hv : v ∈ verts P) (hdeg : vertDeg P v = 4) :
    ∃ (w : Fin 4 → E) (bas : Module.Basis (Fin 4) ℝ E) (φ : StrongDual ℝ E) (α : ℝ) (P' : Set E),
      (∀ i, bas i = w i - v) ∧
      (∀ i, w i ∈ verts P ∧ w i ≠ v ∧ w i ≠ -v) ∧
      0 < α ∧
      φ v = α + 1 ∧
      (∀ i, φ (w i) = α) ∧
      (∀ u ∈ verts P, u ≠ v →
        (∀ i, 0 ≤ bas.repr (u - v) i) ∧
        φ u = φ v - ∑ i : Fin 4, bas.repr (u - v) i ∧
        ((∀ i, u ≠ w i) → 1 < ∑ i : Fin 4, bas.repr (u - v) i ∧ φ u < α)) ∧
      P' = convexHull ℝ (verts P \ {v, -v}) ∧
      IsPolytope P' ∧
      (0 : E) ∈ interior P' ∧
      (∀ x ∈ P', -x ∈ P') ∧
      verts P' = verts P \ {v, -v} ∧
      fNum P' 0 + 2 = fNum P 0 := by
  classical
  obtain ⟨l, ε, p₀, PvW, hε, hl0, hker_dim, hl_lt, hlp₀, hPvW, hPvW_int, hPvW_iff,
    hq_ray, hu_ray, hbij, hdim_vf⟩ := vertex_figure_data hP ⟨0, h0⟩ hv (by omega)
  -- verts PvW has cardinality 4 (bijects with edges of P containing v)
  have hcard_vf : (verts PvW).ncard = 4 := by
    rw [← fNum_zero_eq_verts_ncard hPvW]
    have hbij0 : BijOn (fun F : Set E => {w : LinearMap.ker l.toLinearMap | p₀ + (w : E) ∈ F})
        {F ∈ nonemptyFacesE P | faceDim F = 1 ∧ v ∈ F}
        {G ∈ nonemptyFacesE PvW | faceDim G = 0} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro F ⟨hF, hFdim, hvF⟩
        have hFne : F ≠ {v} := by
          intro h; rw [h, faceDim, vectorSpan_singleton, finrank_bot] at hFdim; omega
        have hdim1 : faceDim {w : LinearMap.ker l.toLinearMap | p₀ + (w : E) ∈ F} + 1 = faceDim F :=
          hdim_vf F hF hvF hFne
        exact ⟨hbij.mapsTo ⟨hF, hvF, hFne⟩, by dsimp only; omega⟩
      · rintro F₁ ⟨hF₁, h1, hv₁⟩ F₂ ⟨hF₂, h2, hv₂⟩ heq
        have h1ne : F₁ ≠ {v} := by intro h; rw [h, faceDim, vectorSpan_singleton, finrank_bot] at h1; omega
        have h2ne : F₂ ≠ {v} := by intro h; rw [h, faceDim, vectorSpan_singleton, finrank_bot] at h2; omega
        exact hbij.injOn ⟨hF₁, hv₁, h1ne⟩ ⟨hF₂, hv₂, h2ne⟩ heq
      · rintro G ⟨hG, hGdim⟩
        obtain ⟨F, ⟨hF, hvF, hFne⟩, hFG⟩ := hbij.surjOn hG
        have h1 := hdim_vf F hF hvF hFne
        have hFG' : {w : LinearMap.ker l.toLinearMap | p₀ + (w : E) ∈ F} = G := hFG
        rw [hFG', hGdim] at h1
        exact ⟨F, ⟨hF, by omega, hvF⟩, hFG⟩
    unfold fNum
    rw [← hbij0.ncard_eq]
    simpa [vertDeg, and_comm] using hdeg
  have hfin_vf := verts_finite hPvW
  haveI : Fintype (verts PvW) := hfin_vf.fintype
  have hcard_ft : Fintype.card (verts PvW) = 4 := by
    have h1 : (verts PvW).ncard = Fintype.card (verts PvW) := by
      rw [Set.ncard_eq_toFinset_card _ hfin_vf, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.setCongr hfin_vf.coe_toFinset)
    omega
  let qEquiv : Fin 4 ≃ verts PvW := (Fintype.equivFinOfCardEq hcard_ft).symm
  let q : Fin 4 → LinearMap.ker l.toLinearMap := fun i => (qEquiv i).1
  have hq_mem : ∀ i, q i ∈ verts PvW := fun i => (qEquiv i).2
  have hq_range : Set.range q = verts PvW := by
    ext x; simp only [mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hq_mem i, fun hx => ⟨qEquiv.symm ⟨x, hx⟩, by simp [q]⟩⟩
  -- For each i : Fin 4, choose w i ∈ verts P \ {v} on the ray from v through p₀ + q i
  have hw_ex : ∀ i : Fin 4, ∃ u ∈ verts P, u ≠ v ∧ p₀ + (q i : E) = v + (ε / (l v - l u)) • (u - v) :=
    fun i => hq_ray (q i) (hq_mem i)
  let w : Fin 4 → E := fun i => (hw_ex i).choose
  have hw_spec : ∀ i, w i ∈ verts P ∧ w i ≠ v ∧ p₀ + (q i : E) = v + (ε / (l v - l (w i))) • (w i - v) :=
    fun i => (hw_ex i).choose_spec
  let e : Fin 4 → E := fun i => w i - v
  -- Show span (range e) = ⊤, so e is a Basis (Fin 4) ℝ E!
  have hspan_e : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    let S := Submodule.span ℝ (Set.range e)
    -- Step 1: every p₀ + (q i : E) - v ∈ S
    have hpq_mem : ∀ i, p₀ + (q i : E) - v ∈ S := by
      intro i
      have h1 : p₀ + (q i : E) - v = (ε / (l v - l (w i))) • e i := by
        rw [(hw_spec i).2.2]; dsimp [e]; abel
      rw [h1]; exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    -- Step 2: ker l ⊆ S (because vectorSpan PvW = ⊤ in ker l, generated by q i - q 0)
    have hker_le : LinearMap.ker l.toLinearMap ≤ S := by
      have hvs_top : vectorSpan ℝ PvW = ⊤ :=
        Submodule.eq_top_of_finrank_eq (faceDim_eq_finrank_of_interior_nonempty hPvW_int)
      have hsub_K : ∀ z ∈ PvW, (z : E) - (q 0 : E) ∈ S := by
        have hSconv : Convex ℝ {z : LinearMap.ker l.toLinearMap | (z : E) - (q 0 : E) ∈ S} := by
          intro a ha b hb s t _ _ hst
          change (s • (a : E) + t • (b : E)) - (q 0 : E) ∈ S
          have : s • (a : E) + t • (b : E) - (q 0 : E) = s • ((a : E) - (q 0 : E)) + t • ((b : E) - (q 0 : E)) := by
            calc s • (a : E) + t • (b : E) - (q 0 : E)
                = s • (a : E) + t • (b : E) - (s + t) • (q 0 : E) := by rw [hst, one_smul]
              _ = s • ((a : E) - (q 0 : E)) + t • ((b : E) - (q 0 : E)) := by module
          rw [this]; exact add_mem (S.smul_mem s ha) (S.smul_mem t hb)
        intro z hz
        rw [← convexHull_verts_eq hPvW, ← hq_range] at hz
        refine convexHull_min ?_ hSconv hz
        rintro _ ⟨i, rfl⟩
        change (q i : E) - (q 0 : E) ∈ S
        rw [show (q i : E) - (q 0 : E) = (p₀ + (q i : E) - v) - (p₀ + (q 0 : E) - v) by abel]
        exact sub_mem (hpq_mem i) (hpq_mem 0)
      intro x hx
      have hx_vs : (⟨x, hx⟩ : LinearMap.ker l.toLinearMap) ∈ vectorSpan ℝ PvW := hvs_top.symm ▸ Submodule.mem_top
      rw [vectorSpan_def] at hx_vs
      change ((⟨x, hx⟩ : LinearMap.ker l.toLinearMap) : E) ∈ S
      refine Submodule.span_induction (p := fun (y : LinearMap.ker l.toLinearMap) _ => (y : E) ∈ S) ?_ ?_ ?_ ?_ hx_vs
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        change (a : E) - (b : E) ∈ S
        rw [show (a : E) - (b : E) = ((a : E) - (q 0 : E)) - ((b : E) - (q 0 : E)) by abel]
        exact sub_mem (hsub_K a ha) (hsub_K b hb)
      · exact zero_mem S
      · intro a b _ _ ha hb; exact add_mem ha hb
      · intro r a _ ha; exact S.smul_mem r ha
    -- Step 3: p₀ + q 0 - v ∈ S \ ker l, and codim (ker l) = 1, so S = ⊤!
    have hnot_ker : p₀ + (q 0 : E) - v ∉ LinearMap.ker l.toLinearMap := by
      intro hmem
      have h0l : l (p₀ + (q 0 : E) - v) = 0 := hmem
      have hq0l : l (q 0 : E) = 0 := (q 0).2
      rw [map_sub, map_add, hlp₀, hq0l] at h0l
      linarith
    have hlt : LinearMap.ker l.toLinearMap < S :=
      lt_of_le_of_ne hker_le (fun heq => hnot_ker ((SetLike.ext_iff.mp heq (p₀ + (q 0 : E) - v)).mpr (hpq_mem 0)))
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le := Submodule.finrank_le S
    have hdim_eq : Module.finrank ℝ S = Module.finrank ℝ E := by omega
    exact le_of_eq (Submodule.eq_top_of_finrank_eq hdim_eq).symm
  let bas : Module.Basis (Fin 4) ℝ E :=
    basisOfTopLeSpanOfCardEqFinrank e hspan_e (by rw [Fintype.card_fin, hd])
  have hbas_eq : ∀ i, bas i = w i - v := fun i => by
    simp only [bas, coe_basisOfTopLeSpanOfCardEqFinrank]; rfl
  -- Define φ with φ(e i) = -1, α = φ v - 1
  let φ : StrongDual ℝ E :=
    (∑ i : Fin 4, (-1 : ℝ) • ((Finsupp.lapply (R := ℝ) i).comp bas.repr.toLinearMap)).toContinuousLinearMap
  have hφ_apply : ∀ x, φ x = -∑ i : Fin 4, bas.repr x i := by
    intro x
    simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      smul_eq_mul, neg_one_mul, Finset.sum_neg_distrib]
  let α : ℝ := φ v - 1
  have hφ_w : ∀ i, φ (w i) = α := by
    intro i
    have h1 : φ (w i - v) = -1 := by
      rw [← hbas_eq i, hφ_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [map_sub] at h1; dsimp [α]; linarith
  -- Positive cone representation & strict inequality for every u ∈ verts P \ {v}
  have hu_cone : ∀ u ∈ verts P, u ≠ v →
      (∀ i, 0 ≤ bas.repr (u - v) i) ∧
      φ u = φ v - ∑ i : Fin 4, bas.repr (u - v) i ∧
      ((∀ i, u ≠ w i) → 1 < ∑ i : Fin 4, bas.repr (u - v) i ∧ φ u < α) := by
    intro u hu huv
    obtain ⟨zu, hzuPv, hzu_eq⟩ := hu_ray u hu huv
    have hzu_comb : ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ ∑ i, c i • q i = zu := by
      have hmem : zu ∈ convexHull ℝ (Set.range q) := by rwa [← convexHull_verts_eq hPvW, ← hq_range] at hzuPv
      rw [convexHull_eq] at hmem
      obtain ⟨ι, t, c0, z0, hc0, hsum0, hz0, hcm⟩ := hmem
      have hex_idx : ∀ j ∈ t, ∃ i : Fin 4, q i = z0 j := fun j hj => hz0 j hj
      let idx : ι → Fin 4 := fun j => if hj : j ∈ t then (hex_idx j hj).choose else 0
      let c : Fin 4 → ℝ := fun i => ∑ j ∈ t.filter (fun j => idx j = i), c0 j
      refine ⟨c, fun i => Finset.sum_nonneg fun j hj => hc0 j (Finset.mem_filter.mp hj).1, ?_, ?_⟩
      · dsimp [c]
        rw [Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact hsum0
      · rw [← hcm, Finset.centerMass_eq_of_sum_1 t z0 hsum0]
        have h1 : ∑ i : Fin 4, c i • q i = ∑ i : Fin 4, ∑ j ∈ t.filter (fun j => idx j = i), c0 j • z0 j := by
          apply Finset.sum_congr rfl; intro i _
          dsimp [c]; rw [Finset.sum_smul]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_filter.mp hj
          have hqi : q i = z0 j := by rw [← hj'.2]; dsimp [idx]; rw [dif_pos hj'.1]; exact (hex_idx j hj'.1).choose_spec
          rw [hqi]
        rw [h1, Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    obtain ⟨c, hc0, hc1, hcsum⟩ := hzu_comb
    have htu_pos : 0 < ε / (l v - l u) := div_pos hε (by linarith [hl_lt u hu huv])
    let lam : Fin 4 → ℝ := fun i => c i * (ε / (l v - l (w i))) / (ε / (l v - l u))
    have hlam_nn : ∀ i, 0 ≤ lam i := fun i => by
      dsimp [lam]
      have hti : 0 < ε / (l v - l (w i)) := div_pos hε (by linarith [hl_lt (w i) (hw_spec i).1 (hw_spec i).2.1])
      exact div_nonneg (mul_nonneg (hc0 i) hti.le) htu_pos.le
    have huv_eq : u - v = ∑ i : Fin 4, lam i • bas i := by
      have h1 : (ε / (l v - l u)) • (u - v) = p₀ + (zu : E) - v := by rw [hzu_eq]; abel
      have h2 : p₀ + (zu : E) - v = ∑ i : Fin 4, c i • (p₀ + (q i : E) - v) := by
        have hzu_coe : (zu : E) = ∑ i : Fin 4, c i • (q i : E) := by
          rw [← hcsum, AddSubmonoidClass.coe_finset_sum]
          apply Finset.sum_congr rfl; intro i _; rfl
        rw [hzu_coe]
        calc p₀ + (∑ i : Fin 4, c i • (q i : E)) - v
            = (1 : ℝ) • (p₀ - v) + ∑ i : Fin 4, c i • (q i : E) := by rw [one_smul]; abel
          _ = (∑ i : Fin 4, c i) • (p₀ - v) + ∑ i : Fin 4, c i • (q i : E) := by rw [hc1]
          _ = ∑ i : Fin 4, (c i • (p₀ - v) + c i • (q i : E)) := by rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          _ = ∑ i : Fin 4, c i • (p₀ + (q i : E) - v) := by
            apply Finset.sum_congr rfl; intro i _; rw [← smul_add]; congr 1; abel
      have h3 : (ε / (l v - l u)) • (u - v) = ∑ i : Fin 4, (c i * (ε / (l v - l (w i)))) • bas i := by
        rw [h1, h2]
        apply Finset.sum_congr rfl; intro i _
        rw [(hw_spec i).2.2, show v + (ε / (l v - l (w i))) • (w i - v) - v = (ε / (l v - l (w i))) • bas i by
          rw [hbas_eq i]; abel, smul_smul]
      calc u - v = (ε / (l v - l u))⁻¹ • ((ε / (l v - l u)) • (u - v)) := (inv_smul_smul₀ htu_pos.ne' _).symm
        _ = (ε / (l v - l u))⁻¹ • ∑ i : Fin 4, (c i * (ε / (l v - l (w i)))) • bas i := by rw [h3]
        _ = ∑ i : Fin 4, lam i • bas i := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [smul_smul]; dsimp [lam]; rw [div_eq_inv_mul (c i * (ε / (l v - l (w i))))]
    have hrepr_eq : ∀ i, bas.repr (u - v) i = lam i := fun i => by
      rw [huv_eq, map_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hφ_u : φ u = φ v - ∑ i : Fin 4, bas.repr (u - v) i := by
      have := hφ_apply (u - v); rw [map_sub] at this; linarith
    refine ⟨fun i => (hrepr_eq i).symm ▸ hlam_nn i, hφ_u, fun hne_w => ?_⟩
    -- Prove 1 < ∑ lam i (else u is a convex combination of {v, w i}, contradicting u ∈ verts P!)
    have hgt1 : 1 < ∑ i : Fin 4, bas.repr (u - v) i := by
      by_contra hle1
      push Not at hle1
      let S := ∑ i : Fin 4, lam i
      have hS_eq : S = ∑ i : Fin 4, bas.repr (u - v) i := by
        dsimp [S]; apply Finset.sum_congr rfl; intro i _; exact (hrepr_eq i).symm
      have hS_le1 : S ≤ 1 := hS_eq ▸ hle1
      have hS_pos : 0 < S := by
        by_contra hnp; push Not at hnp
        have hS0 : S = 0 := le_antisymm hnp (Finset.sum_nonneg fun i _ => hlam_nn i)
        have hall0 : ∀ i, lam i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hlam_nn j)).mp hS0 i (Finset.mem_univ i)
        have : u - v = 0 := by rw [huv_eq]; simp [hall0]
        exact huv (sub_eq_zero.mp this)
      have hu_comb : u = (1 - S) • v + ∑ i : Fin 4, lam i • w i := by
        have h1 : u = v + ∑ i : Fin 4, lam i • (w i - v) := by
          have := huv_eq; simp_rw [hbas_eq] at this; rw [← this]; abel
        rw [h1]
        have h2 : ∑ i : Fin 4, lam i • (w i - v) = (∑ i : Fin 4, lam i • w i) - S • v := by
          dsimp [S]; rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; rw [smul_sub]
        rw [h2, sub_smul, one_smul]; abel
      by_cases hS1 : S = 1
      · have hu_sum : u = ∑ i : Fin 4, lam i • w i := by rw [hu_comb, hS1, sub_self, zero_smul, zero_add]
        have hex_pos : ∃ i₀ : Fin 4, 0 < lam i₀ := by
          by_contra h; push Not at h
          have : S ≤ 0 := Finset.sum_nonpos fun i _ => h i
          linarith
        obtain ⟨i₀, hi₀⟩ := hex_pos
        by_cases h1 : lam i₀ = 1
        · have hother0 : ∀ j, j ≠ i₀ → lam j = 0 := fun j hj => by
            have hrem : ∑ k ∈ Finset.univ.erase i₀, lam k = 0 := by
              have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)
              dsimp [S] at hS1; linarith
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hlam_nn k)).mp hrem j
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          have : u = w i₀ := by
            rw [hu_sum, Finset.sum_eq_single i₀]
            · rw [h1, one_smul]
            · intro j _ hji; rw [hother0 j hji, zero_smul]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          exact hne_w i₀ this
        · have hlt1 : lam i₀ < 1 := by
            have : lam i₀ ≤ S := Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i₀)
            exact lt_of_le_of_ne (by linarith) h1
          let rem := 1 - lam i₀
          have hrem_pos : 0 < rem := sub_pos.mpr hlt1
          let y : E := ∑ j ∈ Finset.univ.erase i₀, (lam j / rem) • w j
          have hyP : y ∈ P := by
            apply (isPolytope_convex hP).sum_mem (fun j _ => div_nonneg (hlam_nn j) hrem_pos.le)
            · rw [← Finset.sum_div]
              have hsum_er : ∑ j ∈ Finset.univ.erase i₀, lam j = rem := by
                have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)
                dsimp [S, rem] at hS1 ⊢; linarith
              rw [hsum_er, div_self hrem_pos.ne']
            · intro j _; exact extremePoints_subset (hw_spec j).1
          have hopen : u ∈ openSegment ℝ (w i₀) y := by
            refine ⟨lam i₀, rem, hi₀, hrem_pos, by dsimp [rem]; ring, ?_⟩
            rw [hu_sum, ← Finset.add_sum_erase Finset.univ (fun j => lam j • w j) (Finset.mem_univ i₀)]
            congr 1; dsimp [y]; rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [smul_smul, mul_div_cancel₀ _ hrem_pos.ne']
          exact hne_w i₀ (hu.2 (extremePoints_subset (hw_spec i₀).1) hyP hopen).symm
      · have hSlt1 : S < 1 := lt_of_le_of_ne hS_le1 hS1
        let y : E := ∑ i : Fin 4, (lam i / S) • w i
        have hyP : y ∈ P := by
          apply (isPolytope_convex hP).sum_mem (fun i _ => div_nonneg (hlam_nn i) hS_pos.le)
          · rw [← Finset.sum_div]; exact div_self hS_pos.ne'
          · intro i _; exact extremePoints_subset (hw_spec i).1
        have hopen : u ∈ openSegment ℝ v y := by
          refine ⟨1 - S, S, sub_pos.mpr hSlt1, hS_pos, by ring, ?_⟩
          rw [hu_comb]; congr 1; dsimp [y]; rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
        exact huv (hu.2 (extremePoints_subset hv) hyP hopen).symm
    exact ⟨hgt1, by dsimp [α]; linarith⟩
  -- Prove 0 < α!
  have hα_pos : 0 < α := by
    by_contra hle0
    push Not at hle0
    -- |verts P| ≥ 10 > 6 = |{v, -v, w 0, w 1, w 2, w 3}|
    let forbid : Finset E := {v, -v, w 0, w 1, w 2, w 3}
    have hforb_le : forbid.card ≤ 6 := by
      have h1 := Finset.card_insert_le v ({-v, w 0, w 1, w 2, w 3} : Finset E)
      have h2 := Finset.card_insert_le (-v) ({w 0, w 1, w 2, w 3} : Finset E)
      have h3 := Finset.card_insert_le (w 0) ({w 1, w 2, w 3} : Finset E)
      have h4 := Finset.card_insert_le (w 1) ({w 2, w 3} : Finset E)
      have h5 := Finset.card_insert_le (w 2) ({w 3} : Finset E)
      have h6 : ({w 3} : Finset E).card = 1 := Finset.card_singleton _
      dsimp [forbid]; omega
    have hfinV := verts_finite hP
    have hcardV : 10 ≤ hfinV.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfinV, ← fNum_zero_eq_verts_ncard hP]; exact hf0
    have hex_u : ∃ u ∈ hfinV.toFinset, u ∉ forbid := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (Finset.subset_iff.mpr hall)
      omega
    obtain ⟨u, hu_mem, hu_not⟩ := hex_u
    have huV : u ∈ verts P := hfinV.mem_toFinset.mp hu_mem
    have huv : u ≠ v := fun h => hu_not (h ▸ Finset.mem_insert_self v _)
    have hunv : u ≠ -v := fun h => hu_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self (-v) _))
    have huw : ∀ i, u ≠ w i := fun i h => hu_not (h ▸ by
      fin_cases i
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
    have hφu_lt : φ u < α := ((hu_cone u huV huv).2.2 huw).2
    have hnuV : -u ∈ verts P := neg_mem_verts_of_symm hsym huV
    have hnuv : -u ≠ v := fun h => hunv (by rw [← h, neg_neg])
    have hφnu_gt : α < φ (-u) := by rw [map_neg]; linarith
    by_cases hnuw : ∃ i, -u = w i
    · obtain ⟨i, hi⟩ := hnuw
      rw [hi, hφ_w i] at hφnu_gt; linarith
    · push Not at hnuw
      linarith [((hu_cone (-u) hnuV hnuv).2.2 hnuw).2]
  -- Now w i ≠ -v (since φ(-v) = -(α+1) < 0 < α = φ(w i))
  have hw_ne_nv : ∀ i, w i ≠ -v := fun i h => by
    have h1 := hφ_w i; rw [h, map_neg] at h1; dsimp [α] at h1; linarith
  -- Construct P' = convexHull ℝ (verts P \ {v, -v})
  let V' : Set E := verts P \ {v, -v}
  let P' : Set E := convexHull ℝ V'
  have hfinV' : V'.Finite := (verts_finite hP).subset Set.sdiff_subset
  have hP'_poly : IsPolytope P' := ⟨hfinV'.toFinset, by simp [P', V']⟩
  have hV'_sym : ∀ x ∈ V', -x ∈ V' := by
    rintro x ⟨hxV, hxnot⟩
    refine ⟨neg_mem_verts_of_symm hsym hxV, ?_⟩
    rintro (h | h)
    · exact hxnot (Or.inr (mem_singleton_iff.mpr (by rw [← h, neg_neg])))
    · exact hxnot (Or.inl (neg_inj.mp (mem_singleton_iff.mp h)))
  have hP'_sym : ∀ x ∈ P', -x ∈ P' := by
    suffices P' ⊆ {x : E | -x ∈ P'} from fun x hx => this hx
    refine convexHull_min (fun x hx => subset_convexHull ℝ V' (hV'_sym x hx)) ?_
    intro a ha b hb s t hs ht hst
    change -(s • a + t • b) ∈ P'
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact (convex_convexHull ℝ V') ha hb hs ht hst
  -- w 0, w 1, w 2, w 3 form a basis of E!
  have hw_indep : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hφ_sum : φ (∑ i : Fin 4, c i • w i) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at hφ_sum
    have hsum_c : ∑ i : Fin 4, c i = 0 := by
      have : α * ∑ i : Fin 4, c i = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin 4, α * c i = ∑ i : Fin 4, c i * φ (w i) := by
              apply Finset.sum_congr rfl; intro i _; rw [hφ_w i]; ring
          _ = ∑ i : Fin 4, φ (c i • w i) := by
              apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul]
          _ = 0 := hφ_sum
      exact (mul_eq_zero.mp this).resolve_left hα_pos.ne'
    have hsum_e : ∑ i : Fin 4, c i • bas i = 0 := by
      calc ∑ i : Fin 4, c i • bas i = ∑ i : Fin 4, c i • (w i - v) := by
            apply Finset.sum_congr rfl; intro i _; rw [hbas_eq i]
        _ = (∑ i : Fin 4, c i • w i) - (∑ i : Fin 4, c i) • v := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; rw [smul_sub]
        _ = 0 := by rw [hsum, hsum_c, zero_smul, sub_zero]
    exact Fintype.linearIndependent_iff.mp bas.linearIndependent c hsum_e
  let basW : Module.Basis (Fin 4) ℝ E := basisOfLinearIndependentOfCardEqFinrank hw_indep (by rw [Fintype.card_fin, hd])
  have h0P' : (0 : E) ∈ interior P' := by
    refine zero_mem_interior_of_basis_symm (by omega) (convex_convexHull ℝ V') basW (fun i => ?_)
    have hwiV' : w i ∈ V' := ⟨(hw_spec i).1, by rintro (h | h); exact (hw_spec i).2.1 h; exact hw_ne_nv i h⟩
    have h1 : basW i = w i := by simp only [basW, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [h1]
    exact ⟨subset_convexHull ℝ V' hwiV', subset_convexHull ℝ V' (hV'_sym _ hwiV')⟩
  have hverts_P' : verts P' = V' := by
    apply Set.Subset.antisymm extremePoints_convexHull_subset
    intro u huV'
    have hP'_sub_P : P' ⊆ P := by
      rw [← convexHull_verts_eq hP]; exact convexHull_mono Set.sdiff_subset
    exact ⟨subset_convexHull ℝ V' huV', fun x hx y hy hopen => huV'.1.2 (hP'_sub_P hx) (hP'_sub_P hy) hopen⟩
  have hf0_P' : fNum P' 0 + 2 = fNum P 0 := by
    rw [fNum_zero_eq_verts_ncard hP'_poly, fNum_zero_eq_verts_ncard hP, hverts_P']
    have hv_ne_nv : v ≠ -v := fun h => by
      have h1 : φ v = φ (-v) := congrArg φ h
      rw [map_neg] at h1; dsimp [α] at hα_pos; linarith
    have hpair_sub : ({v, -v} : Set E) ⊆ verts P := by
      rintro x (rfl | rfl); exact hv; exact neg_mem_verts_of_symm hsym hv
    have hunion : V' ∪ {v, -v} = verts P := Set.diff_union_of_subset hpair_sub
    have hdisj : Disjoint V' {v, -v} := Set.disjoint_sdiff_left
    have h2 : ({v, -v} : Set E).ncard = 2 := Set.ncard_pair hv_ne_nv
    rw [← hunion, Set.ncard_union_eq hdisj hfinV' (Set.toFinite _), h2]
  exact ⟨w, bas, φ, α, P', hbas_eq, fun i => ⟨(hw_spec i).1, (hw_spec i).2.1, hw_ne_nv i⟩,
    hα_pos, by dsimp [α]; ring, hφ_w, hu_cone, rfl, hP'_poly, h0P', hP'_sym, hverts_P', hf0_P'⟩

/-- **Degree-4 Vertex Peeling Lemma**: peeling a degree-4 vertex `v` (and `-v`) from a cs 4-polytope `P`
with `f_0(P) ≥ 10` yields a cs 4-polytope `P'` with `f_0(P') = f_0(P) - 2` and an integer `k ≤ 4`
such that `f_3(P) + 2k = f_3(P') + 6` and at least `2k` facets of `P` have `f_2(F) ≥ 5`. -/
lemma peel_deg4_vertex {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) (hf0 : 10 ≤ fNum P 0)
    {v : E} (hv : v ∈ verts P) (hdeg : vertDeg P v = 4) :
    ∃ (P' : Set E) (k : ℕ),
      IsPolytope P' ∧ (0 : E) ∈ interior P' ∧ (∀ x ∈ P', -x ∈ P') ∧
      fNum P' 0 + 2 = fNum P 0 ∧
      k ≤ 4 ∧
      fNum P 3 + 2 * k = fNum P' 3 + 6 ∧
      2 * k ≤ {F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2}.ncard ∧
      ∃ T ∈ nonemptyFacesE P', faceDim T = 3 ∧ fNumIn P' T 0 = 4 := by
  obtain ⟨w, bas, φ, α, P', hbas_eq, hw_spec, hα_pos, hφv, hφw, hu_cone,
    hP'_eq, hP'_poly, h0P', hP'_sym, hverts_P', hf0_P'⟩ :=
    peel_deg4_setup hP h0 hsym hd hf0 hv hdeg
  have hPol := polar_isPolytope hP h0
  have h0Pol := zero_mem_interior_polar hP
  have hPol' := polar_isPolytope hP'_poly h0P'
  have h0Pol' := zero_mem_interior_polar hP'_poly
  have hP'_sub_P : P' ⊆ P := by
    intro x hx; rw [hP'_eq] at hx; rw [← convexHull_verts_eq hP]; exact convexHull_mono Set.sdiff_subset hx
  have hPol_sub_Pol' : polar P ⊆ polar P' := fun y hy x hx => hy x (hP'_sub_P hx)
  -- Define aT = α⁻¹ • toDual.symm φ (the normal of facet T = conv{w i} of P')
  let aT : E := α⁻¹ • (InnerProductSpace.toDual ℝ E).symm φ
  have hinner_aT : ∀ x, inner ℝ x aT = α⁻¹ * φ x := fun x => by
    dsimp [aT]; rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have haT_mem : aT ∈ polar P' := by
    intro x hxP'
    rw [hP'_eq] at hxP'
    rw [real_inner_comm]
    suffices convexHull ℝ (verts P \ {v, -v}) ⊆ {z : E | (innerSL ℝ aT) z ≤ 1} from this hxP'
    refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ aT).isLinear 1)
    rintro u ⟨huV, hunot⟩
    change inner ℝ aT u ≤ 1
    rw [real_inner_comm, hinner_aT]
    have huv : u ≠ v := fun h => hunot (Or.inl h)
    have hφle : φ u ≤ α := by
      by_cases hw_ex : ∃ i, u = w i
      · obtain ⟨i, rfl⟩ := hw_ex; rw [hφw i]
      · push Not at hw_ex; exact ((hu_cone u huV huv).2.2 hw_ex).2.le
    calc α⁻¹ * φ u ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hφle (inv_nonneg.mpr hα_pos.le)
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  have haT_not_P : aT ∉ polar P := fun h => by
    have h1 := h v (extremePoints_subset hv)
    rw [hinner_aT, hφv] at h1
    have : 1 < α⁻¹ * (α + 1) := by
      rw [mul_add, inv_mul_cancel₀ hα_pos.ne', mul_one]; linarith [inv_pos.mpr hα_pos]
    linarith
  have hnaT_not_P : -aT ∉ polar P := fun h => haT_not_P (by simpa using polar_symm hsym (-aT) h)
  -- Show w 0..3 spans E (so any y with inner (w i) y = 1 for all i equals aT!)
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]; intro c hsum
      have hsc : ∑ i, c i = 0 := by
        have h1 := congrArg φ hsum
        rw [map_sum, map_zero] at h1
        have : α * ∑ i, c i = 0 := by
          rw [Finset.mul_sum]
          calc ∑ i, α * c i = ∑ i, φ (c i • w i) := by
                apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul, hφw i]; ring
            _ = 0 := h1
        exact (mul_eq_zero.mp this).resolve_left hα_pos.ne'
      have hse : ∑ i, c i • bas i = 0 := by
        calc ∑ i, c i • bas i = ∑ i, c i • (w i - v) := by
              apply Finset.sum_congr rfl; intro i _; rw [hbas_eq i]
          _ = (∑ i, c i • w i) - (∑ i, c i) • v := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; rw [smul_sub]
          _ = 0 := by rw [hsum, hsc, zero_smul, sub_zero]
      exact Fintype.linearIndependent_iff.mp bas.linearIndependent c hse
    have hsp := (basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hd])).span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
    exact hsp.symm ▸ Submodule.mem_top
  have huniq_aT : ∀ y : E, (∀ i : Fin 4, inner ℝ (w i) y = 1) → y = aT := by
    intro y hy
    have horth : ∀ x : E, inner ℝ x (y - aT) = 0 := by
      intro x
      have hx : x ∈ Submodule.span ℝ (Set.range w) := hw_span.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; rw [inner_sub_right, hy i, hinner_aT, hφw i, inv_mul_cancel₀ hα_pos.ne', sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (y - aT)))
  have haT_vert : aT ∈ verts (polar P') := by
    refine ⟨haT_mem, fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩
    obtain ⟨s, t, hs, ht, hst, heq⟩ := hopen
    have hy1_eq : ∀ i, inner ℝ (w i) y₁ = 1 := fun i => by
      have hwiP' : w i ∈ P' := by
        rw [hP'_eq]; exact subset_convexHull ℝ (verts P \ {v, -v})
          ⟨(hw_spec i).1, by rintro (h | h); exact (hw_spec i).2.1 h; exact (hw_spec i).2.2 (mem_singleton_iff.mp h)⟩
      have hle1 := hy₁ (w i) hwiP'
      have hle2 := hy₂ (w i) hwiP'
      have hcomb : s * inner ℝ (w i) y₁ + t * inner ℝ (w i) y₂ = 1 := by
        have := congrArg (inner ℝ (w i)) heq
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hinner_aT, hφw i,
          inv_mul_cancel₀ hα_pos.ne'] at this
        exact this
      nlinarith
    exact (huniq_aT y₁ hy1_eq).trans rfl
  have hnaT_vert : -aT ∈ verts (polar P') := neg_mem_verts_of_symm (polar_symm hP'_sym) haT_vert
  have haT_ne_naT : aT ≠ -aT := fun h => by
    have h1 := congrArg (inner ℝ (w 0)) h
    rw [inner_neg_right, hinner_aT, hφw 0, inv_mul_cancel₀ hα_pos.ne'] at h1; linarith
  -- **3-Line Non-Visibility Lemma**: every a ∈ verts (polar P') \ {aT, -aT} lies in polar P (hence verts (polar P))!
  have hnonvis_v : ∀ a ∈ verts (polar P'), a ≠ aT → inner ℝ v a ≤ 1 := by
    intro a ha ha_ne
    by_contra hgt1; push Not at hgt1
    have hsing : ({a} : Set E) ∈ nonemptyFacesE (polar P') :=
      ⟨singleton_nonempty a, isExposed_singleton_of_mem_verts hPol' ha⟩
    have hsing_ne : ({a} : Set E) ≠ polar P' := by
      intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol'⟩
      rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
    let F' := dualFace (polar P') {a}
    have hF' := dualFace_mem_proper hPol' h0Pol' hsing hsing_ne
    rw [polar_polar_eq hP'_poly h0P'] at hF'
    have hF'_dim : faceDim F' = 3 := by
      have := faceDim_dualFace hPol' h0Pol' hsing hsing_ne
      have h0' : faceDim ({a} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
      dsimp [F']; omega
    have hex_u : ∃ u ∈ verts F', ∀ i : Fin 4, u ≠ w i := by
      by_contra hall; push Not at hall
      have hsub : verts F' ⊆ Set.range w := fun u hu => let ⟨i, hi⟩ := hall u hu; ⟨i, hi.symm⟩
      have hcard_ge4 : 4 ≤ (verts F').ncard := by
        rw [← fNumIn_zero_eq_verts_ncard hP'_poly hF'.1]
        obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP'_poly hF'.1 0
        rw [hcnt 0, fNum_zero_eq_verts_ncard hFW]
        have hdimW : Module.finrank ℝ (vectorSpan ℝ (dualFace (polar P') {a})) = 3 := hF'_dim
        have := dim_add_one_le_verts_ncard hFW ⟨0, h0FW⟩ (by omega)
        omega
      have hcard_w : (Set.range w).ncard ≤ 4 := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      have heq_w : verts F' = Set.range w := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_range w)
      have hall1 : ∀ i, inner ℝ (w i) a = 1 := fun i => by
        have hwiF' : w i ∈ F' := extremePoints_subset (show w i ∈ verts F' by rw [heq_w]; exact ⟨i, rfl⟩)
        rw [real_inner_comm]; exact hwiF'.2 a (mem_singleton a)
      exact ha_ne (huniq_aT a hall1)
    obtain ⟨u, huF', hu_notw⟩ := hex_u
    have huV' : u ∈ verts P' := by rw [verts_of_face hF'.1] at huF'; exact huF'.1
    have huV : u ∈ verts P := by rw [hverts_P'] at huV'; exact huV'.1
    have huv : u ≠ v := by rw [hverts_P'] at huV'; exact fun h => huV'.2 (Or.inl h)
    have hcone := hu_cone u huV huv
    have hSgt1 : 1 < ∑ i : Fin 4, bas.repr (u - v) i := (hcone.2.2 hu_notw).1
    have hua1 : inner ℝ u a = 1 := by rw [real_inner_comm]; exact (extremePoints_subset huF').2 a (mem_singleton a)
    have hu_exp : u - v = ∑ i : Fin 4, bas.repr (u - v) i • (w i - v) := by
      conv_lhs => rw [← bas.sum_repr (u - v)]
      apply Finset.sum_congr rfl; intro i _; rw [hbas_eq i]
    have hcalc : inner ℝ u a - inner ℝ v a =
        ∑ i : Fin 4, bas.repr (u - v) i * (inner ℝ (w i) a - inner ℝ v a) := by
      calc inner ℝ u a - inner ℝ v a = inner ℝ (u - v) a := (inner_sub_left u v a).symm
        _ = inner ℝ a (u - v) := real_inner_comm _ _
        _ = (innerSL ℝ a) (∑ i : Fin 4, bas.repr (u - v) i • (w i - v)) := by
            conv_lhs => rw [hu_exp]
            rfl
        _ = ∑ i : Fin 4, bas.repr (u - v) i * (inner ℝ (w i) a - inner ℝ v a) := by
          rw [map_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [map_smul, smul_eq_mul, innerSL_apply_apply, inner_sub_right,
            real_inner_comm a (w i), real_inner_comm a v]
    have hsum_le : ∑ i : Fin 4, bas.repr (u - v) i * (inner ℝ (w i) a - inner ℝ v a) ≤
        (∑ i : Fin 4, bas.repr (u - v) i) * (1 - inner ℝ v a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro i _
      have hwiP' : w i ∈ P' := by
        rw [hP'_eq]; exact subset_convexHull ℝ (verts P \ {v, -v})
          ⟨(hw_spec i).1, by rintro (h | h); exact (hw_spec i).2.1 h; exact (hw_spec i).2.2 (mem_singleton_iff.mp h)⟩
      have hle1 : inner ℝ (w i) a ≤ 1 := ha.1 (w i) hwiP'
      exact mul_le_mul_of_nonneg_left (by linarith) (hcone.1 i)
    nlinarith
  have hA_sub_VPol : verts (polar P') \ {aT, -aT} ⊆ verts (polar P) := by
    rintro a ⟨ha, hanot⟩
    have ha_ne1 : a ≠ aT := fun h => hanot (Or.inl h)
    have ha_ne2 : a ≠ -aT := fun h => hanot (Or.inr (mem_singleton_iff.mpr h))
    have hna_ne1 : -a ≠ aT := fun h => ha_ne2 (by rw [← h, neg_neg])
    have hv_le : inner ℝ v a ≤ 1 := hnonvis_v a ha ha_ne1
    have hnv_le : inner ℝ (-v) a ≤ 1 := by
      rw [inner_neg_left, ← inner_neg_right]
      exact hnonvis_v (-a) (neg_mem_verts_of_symm (polar_symm hP'_sym) ha) hna_ne1
    have ha_pol : a ∈ polar P := by
      intro x hx; rw [real_inner_comm]
      suffices P ⊆ {z : E | (innerSL ℝ a) z ≤ 1} from this hx
      rw [← convexHull_verts_eq hP]
      refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ a).isLinear 1)
      intro u hu
      change inner ℝ a u ≤ 1; rw [real_inner_comm]
      by_cases huv : u = v
      · exact huv ▸ hv_le
      · by_cases hunv : u = -v
        · exact hunv ▸ hnv_le
        · have huP' : u ∈ P' := by
            rw [hP'_eq]
            exact subset_convexHull ℝ (verts P \ {v, -v})
              ⟨hu, by rintro (h | h); exact huv h; exact hunv (mem_singleton_iff.mp h)⟩
          exact ha.1 u huP'
    exact ⟨ha_pol, fun y₁ hy₁ y₂ hy₂ hopen => ha.2 (hPol_sub_Pol' hy₁) (hPol_sub_Pol' hy₂) hopen⟩
  -- Conversely, every a ∈ verts (polar P) with inner v a < 1 and inner (-v) a < 1 lies in verts (polar P') \ {aT, -aT}!
  let A : Set E := verts (polar P') \ {aT, -aT}
  let A_v : Set E := {a ∈ A | inner ℝ v a = 1}
  let A_nv : Set E := {a ∈ A | inner ℝ (-v) a = 1}
  let A_0 : Set E := {a ∈ A | inner ℝ v a < 1 ∧ inner ℝ (-v) a < 1}
  let B_v : Set E := {a ∈ verts (polar P) | inner ℝ v a = 1}
  let B_nv : Set E := {a ∈ verts (polar P) | inner ℝ (-v) a = 1}
  let B_0 : Set E := {a ∈ verts (polar P) | inner ℝ v a < 1 ∧ inner ℝ (-v) a < 1}
  have hB0_eq_A0 : B_0 = A_0 := by
    apply Set.Subset.antisymm
    · rintro a ⟨ha, hlt1, hlt2⟩
      have ha_pol' : a ∈ polar P' := hPol_sub_Pol' ha.1
      have ha_ne1 : a ≠ aT := fun h => haT_not_P (h ▸ ha.1)
      have ha_ne2 : a ≠ -aT := fun h => hnaT_not_P (h ▸ ha.1)
      -- Show a ∈ verts (polar P') using F = dualFace (polar P) {a} ⊆ P' with span F = ⊤!
      have hsing : ({a} : Set E) ∈ nonemptyFacesE (polar P) :=
        ⟨singleton_nonempty a, isExposed_singleton_of_mem_verts hPol ha⟩
      have hsing_ne : ({a} : Set E) ≠ polar P := by
        intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩
        rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
      let F := dualFace (polar P) {a}
      have hF := dualFace_mem_proper hPol h0Pol hsing hsing_ne
      rw [polar_polar_eq hP h0] at hF
      have hF_dim : faceDim F = 3 := by
        have := faceDim_dualFace hPol h0Pol hsing hsing_ne
        have h0' : faceDim ({a} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
        dsimp [F]; omega
      have hF_sub_P' : F ⊆ P' := by
        dsimp [F]
        rw [face_eq_convexHull_verts hP hF.1, hP'_eq]
        refine convexHull_mono (fun u ⟨huP, huF⟩ => ⟨huP, ?_⟩)
        rintro (rfl | h)
        · have := huF.2 a (mem_singleton a); rw [real_inner_comm] at this; linarith
        · rw [mem_singleton_iff.mp h] at huF; have := huF.2 a (mem_singleton a); rw [real_inner_comm] at this; linarith
      have hspanF : Submodule.span ℝ F = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_faceDim_add_one hP h0 hF.1 hF.2, hF_dim, hd])
      have ha_vert' : a ∈ verts (polar P') := by
        refine ⟨ha_pol', fun y₁ hy₁ y₂ hy₂ hopen => ?_⟩
        obtain ⟨s, t, hs, ht, hst, heq⟩ := hopen
        have horth : ∀ x : E, inner ℝ x (y₁ - a) = 0 := by
          intro x
          have hx : x ∈ Submodule.span ℝ F := hspanF.symm ▸ Submodule.mem_top
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro u huF
            have hle1 := hy₁ u (hF_sub_P' huF)
            have hle2 := hy₂ u (hF_sub_P' huF)
            have hua1 : inner ℝ u a = 1 := by rw [real_inner_comm]; exact huF.2 a (mem_singleton a)
            have hcomb : s * inner ℝ u y₁ + t * inner ℝ u y₂ = 1 := by
              have := congrArg (inner ℝ u) heq
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hua1] at this; exact this
            rw [inner_sub_right, hua1]; nlinarith
          · simp
          · intro u₁ u₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
          · intro r u _ hu; rw [real_inner_smul_left, hu, mul_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (y₁ - a)))
      exact ⟨⟨ha_vert', by rintro (h | h); exact ha_ne1 h; exact ha_ne2 (mem_singleton_iff.mp h)⟩, hlt1, hlt2⟩
    · rintro a ⟨haA, hlt1, hlt2⟩
      exact ⟨hA_sub_VPol haA, hlt1, hlt2⟩
  -- Count B_v.ncard = 4 (from vertDeg P v = 4 + vert_star_dual + poly3_inequalities!)
  have hBv_card : B_v.ncard = 4 := by
    have hstar := vert_star_dual hP h0 (by omega) hv
    have hsing : ({v} : Set E) ∈ nonemptyFacesE P :=
      ⟨singleton_nonempty v, isExposed_singleton_of_mem_verts hP hv⟩
    have hsing_ne : ({v} : Set E) ≠ P := by
      intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩
      rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
    have hdv := dualFace_mem_proper hP h0 hsing hsing_ne
    have hdv_dim : faceDim (dualFace P {v}) = 3 := by
      have := faceDim_dualFace hP h0 hsing hsing_ne
      have h0' : faceDim ({v} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
      omega
    obtain ⟨QW, hQW, h0QW, hcnt⟩ := fNumIn_eq_fNum_embed hPol hdv.1 0
    have hdimQW : Module.finrank ℝ (vectorSpan ℝ (dualFace P {v})) = 3 := hdv_dim
    have hQ2 : fNum QW 2 = 4 := by
      have h1 := hstar.1; rw [hd] at h1; norm_num at h1; rw [hcnt 2] at h1; omega
    have hQ0 : fNum QW 0 = 4 := (poly3_inequalities hQW h0QW hdimQW).2.2.2.2.2 hQ2
    have hBv_eq : B_v = verts (dualFace P {v}) := by
      rw [verts_of_face hdv.1]
      ext a; simp only [B_v, mem_setOf_eq, mem_inter_iff, dualFace, mem_singleton_iff]
      exact ⟨fun ⟨ha, h1⟩ => ⟨ha, ⟨ha.1, fun x hx => hx ▸ h1⟩⟩,
        fun ⟨ha, ⟨_, h1⟩⟩ => ⟨ha, h1 v rfl⟩⟩
    rw [hBv_eq, ← fNumIn_zero_eq_verts_ncard hPol hdv.1, hcnt 0, hQ0]
  -- Bijection a ↦ -a between A_v ↔ A_nv and B_v ↔ B_nv
  have hneg_bij : ∀ (S₁ S₂ : Set E),
      (∀ a ∈ S₁, -a ∈ S₂) → (∀ a ∈ S₂, -a ∈ S₁) → S₁.ncard = S₂.ncard := fun S₁ S₂ h12 h21 =>
    Set.BijOn.ncard_eq (f := fun a : E => -a) ⟨h12, fun _ _ _ _ h => neg_inj.mp h, fun b hb => ⟨-b, h21 b hb, neg_neg b⟩⟩
  have hAv_eq_Anv : A_v.ncard = A_nv.ncard := hneg_bij A_v A_nv
    (fun a ⟨⟨ha, hnot⟩, h1⟩ => ⟨⟨neg_mem_verts_of_symm (polar_symm hP'_sym) ha,
      by rintro (h | h); exact hnot (Or.inr (mem_singleton_iff.mpr (by rw [← h, neg_neg]))); exact hnot (Or.inl (neg_inj.mp (mem_singleton_iff.mp h)))⟩,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact h1⟩)
    (fun a ⟨⟨ha, hnot⟩, h1⟩ => ⟨⟨neg_mem_verts_of_symm (polar_symm hP'_sym) ha,
      by rintro (h | h); exact hnot (Or.inr (mem_singleton_iff.mpr (by rw [← h, neg_neg]))); exact hnot (Or.inl (neg_inj.mp (mem_singleton_iff.mp h)))⟩,
      by rw [inner_neg_right, ← inner_neg_left]; exact h1⟩)
  have hBv_eq_Bnv : B_v.ncard = B_nv.ncard := hneg_bij B_v B_nv
    (fun a ⟨ha, h1⟩ => ⟨neg_mem_verts_of_symm (polar_symm hsym) ha,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact h1⟩)
    (fun a ⟨ha, h1⟩ => ⟨neg_mem_verts_of_symm (polar_symm hsym) ha,
      by rw [inner_neg_right, ← inner_neg_left]; exact h1⟩)
  -- Partition A = A_v ∪ A_nv ∪ A_0 and verts (polar P) = B_v ∪ B_nv ∪ B_0!
  have hfinPol := verts_finite hPol
  have hfinPol' := verts_finite hPol'
  have hA_card : A.ncard + 2 = fNum P' 3 := by
    have hp0' := fNum_polar hP'_poly h0P' (k := 0) (by omega)
    rw [hd] at hp0'; norm_num at hp0'
    rw [← hp0', fNum_zero_eq_verts_ncard hPol']
    have hsub : ({aT, -aT} : Set E) ⊆ verts (polar P') := by rintro x (rfl | rfl); exact haT_vert; exact hnaT_vert
    have hunion : A ∪ {aT, -aT} = verts (polar P') := Set.diff_union_of_subset hsub
    rw [← hunion, Set.ncard_union_eq Set.disjoint_sdiff_left (hfinPol'.subset Set.sdiff_subset) (Set.toFinite _),
      Set.ncard_pair haT_ne_naT]
  have hA_part : A.ncard = A_v.ncard + A_nv.ncard + A_0.ncard := by
    have hunion : A = A_v ∪ A_nv ∪ A_0 := by
      ext a; simp only [A_v, A_nv, A_0, mem_union, mem_setOf_eq]
      constructor
      · intro haA
        have haP : a ∈ polar P := (hA_sub_VPol haA).1
        have h1 : inner ℝ v a ≤ 1 := haP v (extremePoints_subset hv)
        have h2 : inner ℝ (-v) a ≤ 1 := haP (-v) (extremePoints_subset (neg_mem_verts_of_symm hsym hv))
        by_cases e1 : inner ℝ v a = 1
        · exact Or.inl (Or.inl ⟨haA, e1⟩)
        · by_cases e2 : inner ℝ (-v) a = 1
          · exact Or.inl (Or.inr ⟨haA, e2⟩)
          · exact Or.inr ⟨haA, lt_of_le_of_ne h1 e1, lt_of_le_of_ne h2 e2⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint A_v A_nv := Set.disjoint_left.mpr fun a ⟨_, h1⟩ ⟨_, h2⟩ => by
      rw [inner_neg_left] at h2; linarith
    have hd2 : Disjoint (A_v ∪ A_nv) A_0 := Set.disjoint_left.mpr fun a h1 ⟨_, hlt1, hlt2⟩ => by
      rcases h1 with ⟨_, e1⟩ | ⟨_, e2⟩ <;> linarith
    have hfinA := hfinPol'.subset (Set.sdiff_subset : A ⊆ verts (polar P'))
    rw [hunion, Set.ncard_union_eq hd2 ((hfinA.subset fun _ h => h.1).union (hfinA.subset fun _ h => h.1))
      (hfinA.subset fun _ h => h.1),
      Set.ncard_union_eq hd1 (hfinA.subset fun _ h => h.1) (hfinA.subset fun _ h => h.1)]
  have hB_part : fNum P 3 = B_v.ncard + B_nv.ncard + B_0.ncard := by
    have hp0 := fNum_polar hP h0 (k := 0) (by omega)
    rw [hd] at hp0; norm_num at hp0
    rw [← hp0, fNum_zero_eq_verts_ncard hPol]
    have hunion : verts (polar P) = B_v ∪ B_nv ∪ B_0 := by
      ext a; simp only [B_v, B_nv, B_0, mem_union, mem_setOf_eq]
      constructor
      · intro ha
        have h1 : inner ℝ v a ≤ 1 := ha.1 v (extremePoints_subset hv)
        have h2 : inner ℝ (-v) a ≤ 1 := ha.1 (-v) (extremePoints_subset (neg_mem_verts_of_symm hsym hv))
        by_cases e1 : inner ℝ v a = 1
        · exact Or.inl (Or.inl ⟨ha, e1⟩)
        · by_cases e2 : inner ℝ (-v) a = 1
          · exact Or.inl (Or.inr ⟨ha, e2⟩)
          · exact Or.inr ⟨ha, lt_of_le_of_ne h1 e1, lt_of_le_of_ne h2 e2⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint B_v B_nv := Set.disjoint_left.mpr fun a ⟨_, h1⟩ ⟨_, h2⟩ => by
      rw [inner_neg_left] at h2; linarith
    have hd2 : Disjoint (B_v ∪ B_nv) B_0 := Set.disjoint_left.mpr fun a h1 ⟨_, hlt1, hlt2⟩ => by
      rcases h1 with ⟨_, e1⟩ | ⟨_, e2⟩ <;> linarith
    rw [hunion, Set.ncard_union_eq hd2 ((hfinPol.subset fun _ h => h.1).union (hfinPol.subset fun _ h => h.1))
      (hfinPol.subset fun _ h => h.1),
      Set.ncard_union_eq hd1 (hfinPol.subset fun _ h => h.1) (hfinPol.subset fun _ h => h.1)]
  let k := A_v.ncard
  have hk_le4 : k ≤ 4 := by
    rw [← hBv_card]
    exact Set.ncard_le_ncard (fun a ⟨haA, h1⟩ => ⟨hA_sub_VPol haA, h1⟩) (hfinPol.subset fun _ h => h.1)
  have hf3_eq : fNum P 3 + 2 * k = fNum P' 3 + 6 := by
    rw [hB0_eq_A0] at hB_part
    dsimp [k]; omega
  -- Every a ∈ A_v ∪ A_nv yields a distinct facet F = dualFace (polar P) {a} of P with fNumIn P F 2 ≥ 5!
  have h2k_facets : 2 * k ≤ {F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2}.ncard := by
    let g : E → Set E := fun a => dualFace (polar P) {a}
    have hmaps : MapsTo g (A_v ∪ A_nv) {F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2} := by
      intro a haU
      have haA : a ∈ A := by rcases haU with h | h <;> exact h.1
      have haPol : a ∈ verts (polar P) := hA_sub_VPol haA
      have hsingP : ({a} : Set E) ∈ nonemptyFacesE (polar P) :=
        ⟨singleton_nonempty a, isExposed_singleton_of_mem_verts hPol haPol⟩
      have hsingP_ne : ({a} : Set E) ≠ polar P := by
        intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩
        rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
      have hF := dualFace_mem_proper hPol h0Pol hsingP hsingP_ne
      rw [polar_polar_eq hP h0] at hF
      have hF_dim : faceDim (g a) = 3 := by
        have := faceDim_dualFace hPol h0Pol hsingP hsingP_ne
        have h0' : faceDim ({a} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
        dsimp [g]; omega
      -- F' = dualFace (polar P') {a} has ≥ 4 vertices in verts P' = verts P \ {v, -v}, all in g a!
      have hsingP' : ({a} : Set E) ∈ nonemptyFacesE (polar P') :=
        ⟨singleton_nonempty a, isExposed_singleton_of_mem_verts hPol' haA.1⟩
      have hsingP'_ne : ({a} : Set E) ≠ polar P' := by
        intro h; have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol'⟩
        rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
      let F' := dualFace (polar P') {a}
      have hF' := dualFace_mem_proper hPol' h0Pol' hsingP' hsingP'_ne
      rw [polar_polar_eq hP'_poly h0P'] at hF'
      have hF'_dim : faceDim F' = 3 := by
        have := faceDim_dualFace hPol' h0Pol' hsingP' hsingP'_ne
        have h0' : faceDim ({a} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
        dsimp [F']; omega
      have hcard_F' : 4 ≤ (verts F').ncard := by
        rw [← fNumIn_zero_eq_verts_ncard hP'_poly hF'.1]
        obtain ⟨FW', hFW', h0FW', hcnt'⟩ := fNumIn_eq_fNum_embed hP'_poly hF'.1 0
        rw [hcnt' 0, fNum_zero_eq_verts_ncard hFW']
        have hdimW : Module.finrank ℝ (vectorSpan ℝ (dualFace (polar P') {a})) = 3 := hF'_dim
        have := dim_add_one_le_verts_ncard hFW' ⟨0, h0FW'⟩ (by omega)
        omega
      have hvF'_sub : verts F' ⊆ verts (g a) := by
        intro u hu
        rw [verts_of_face hF'.1, hverts_P'] at hu
        rw [verts_of_face hF.1]
        refine ⟨hu.1.1, ?_⟩
        change u ∈ polar (polar P) ∧ ∀ y ∈ ({a} : Set E), inner ℝ y u = 1
        rw [polar_polar_eq hP h0]
        exact ⟨extremePoints_subset hu.1.1, fun y hy => (mem_singleton_iff.mp hy) ▸ hu.2.2 a (mem_singleton a)⟩
      -- Plus either v or -v is in verts (g a) \ verts F'!
      have hcard_ga : 5 ≤ (verts (g a)).ncard := by
        have hfin_ga := verts_finite (face_isPolytope hP hF.1)
        rcases haU with ⟨_, h1⟩ | ⟨_, h1⟩
        · have hv_mem : v ∈ verts (g a) := by
            rw [verts_of_face hF.1]
            refine ⟨hv, ?_⟩
            change v ∈ polar (polar P) ∧ ∀ y ∈ ({a} : Set E), inner ℝ y v = 1
            rw [polar_polar_eq hP h0]
            exact ⟨extremePoints_subset hv, fun y hy => by rw [mem_singleton_iff.mp hy, real_inner_comm]; exact h1⟩
          have hv_not : v ∉ verts F' := fun h => by
            rw [verts_of_face hF'.1, hverts_P'] at h; exact h.1.2 (Or.inl rfl)
          have hsub : insert v (verts F') ⊆ verts (g a) := insert_subset hv_mem hvF'_sub
          have hle := Set.ncard_le_ncard hsub hfin_ga
          rw [Set.ncard_insert_of_notMem hv_not (verts_finite (face_isPolytope hP'_poly hF'.1))] at hle
          omega
        · have hnv_mem : -v ∈ verts (g a) := by
            rw [verts_of_face hF.1]
            refine ⟨neg_mem_verts_of_symm hsym hv, ?_⟩
            change -v ∈ polar (polar P) ∧ ∀ y ∈ ({a} : Set E), inner ℝ y (-v) = 1
            rw [polar_polar_eq hP h0]
            exact ⟨extremePoints_subset (neg_mem_verts_of_symm hsym hv),
              fun y hy => by rw [mem_singleton_iff.mp hy, real_inner_comm]; exact h1⟩
          have hnv_not : -v ∉ verts F' := fun h => by
            rw [verts_of_face hF'.1, hverts_P'] at h; exact h.1.2 (Or.inr (mem_singleton_iff.mpr rfl))
          have hsub : insert (-v) (verts F') ⊆ verts (g a) := insert_subset hnv_mem hvF'_sub
          have hle := Set.ncard_le_ncard hsub hfin_ga
          rw [Set.ncard_insert_of_notMem hnv_not (verts_finite (face_isPolytope hP'_poly hF'.1))] at hle
          omega
      obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP hF.1 0
      have hdimW : Module.finrank ℝ (vectorSpan ℝ (g a)) = 3 := hF_dim
      have h5_0 : 5 ≤ fNum FW 0 := by rw [← hcnt 0, fNumIn_zero_eq_verts_ncard hP hF.1]; exact hcard_ga
      have h5_2 : 5 ≤ fNum FW 2 := (poly3_inequalities hFW h0FW hdimW).2.2.2.2.1 h5_0
      exact ⟨hF.1, hF_dim, by rw [hcnt 2]; exact h5_2⟩
    have hinj : InjOn g (A_v ∪ A_nv) := by
      intro a₁ h1 a₂ h2 heq
      have h1P : a₁ ∈ verts (polar P) := hA_sub_VPol (by rcases h1 with h | h <;> exact h.1)
      have h2P : a₂ ∈ verts (polar P) := hA_sub_VPol (by rcases h2 with h | h <;> exact h.1)
      have hs1 : ({a₁} : Set E) ∈ nonemptyFacesE (polar P) := ⟨singleton_nonempty _, isExposed_singleton_of_mem_verts hPol h1P⟩
      have hs2 : ({a₂} : Set E) ∈ nonemptyFacesE (polar P) := ⟨singleton_nonempty _, isExposed_singleton_of_mem_verts hPol h2P⟩
      have hn1 : ({a₁} : Set E) ≠ polar P := fun h => by
        have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩
        rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
      have hn2 : ({a₂} : Set E) ≠ polar P := fun h => by
        have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩
        rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
      have := congrArg (dualFace (polar (polar P))) heq
      dsimp only [g] at this
      rw [dualFace_dualFace_eq hPol h0Pol hs1 hn1, dualFace_dualFace_eq hPol h0Pol hs2 hn2] at this
      exact singleton_eq_singleton_iff.mp this
    have hfin_tgt : ({F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2}).Finite :=
      (nonemptyFacesE_finite hP).subset fun _ h => h.1
    have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj hfin_tgt
    have hd1 : Disjoint A_v A_nv := Set.disjoint_left.mpr fun a ⟨_, h1⟩ ⟨_, h2⟩ => by
      rw [inner_neg_left] at h2; linarith
    have hfinA := hfinPol'.subset (Set.sdiff_subset : A ⊆ verts (polar P'))
    rw [Set.ncard_union_eq hd1 (hfinA.subset fun _ h => h.1) (hfinA.subset fun _ h => h.1),
      ← hAv_eq_Anv] at hle
    dsimp [k]; omega
  -- Also T = dualFace (polar P') {aT} is a 4-vertex tetrahedral facet of P'!
  have hT_tetra : ∃ T ∈ nonemptyFacesE P', faceDim T = 3 ∧ fNumIn P' T 0 = 4 := by
    have hsT : ({aT} : Set E) ∈ nonemptyFacesE (polar P') :=
      ⟨singleton_nonempty aT, isExposed_singleton_of_mem_verts hPol' haT_vert⟩
    have hsT_ne : ({aT} : Set E) ≠ polar P' := fun h => by
      have hdim := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol'⟩
      rw [← h, faceDim, vectorSpan_singleton, finrank_bot] at hdim; omega
    let T := dualFace (polar P') {aT}
    have hT := dualFace_mem_proper hPol' h0Pol' hsT hsT_ne
    rw [polar_polar_eq hP'_poly h0P'] at hT
    have hT_dim : faceDim T = 3 := by
      have := faceDim_dualFace hPol' h0Pol' hsT hsT_ne
      have h0' : faceDim ({aT} : Set E) = 0 := by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E
      dsimp [T]; omega
    have hvT_sub : verts T ⊆ Set.range w := by
      intro u hu
      rw [verts_of_face hT.1, hverts_P'] at hu
      have huv : u ≠ v := fun h => hu.1.2 (Or.inl h)
      have h1 : inner ℝ u aT = 1 := by rw [real_inner_comm]; exact hu.2.2 aT (mem_singleton aT)
      rw [hinner_aT] at h1
      have hφu : φ u = α := by
        have := congrArg (fun r => α * r) h1
        rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_one] at this; exact this
      by_contra hnotw
      have hne_all : ∀ i, u ≠ w i := fun i h => hnotw ⟨i, h.symm⟩
      linarith [((hu_cone u hu.1.1 huv).2.2 hne_all).2]
    have hcard_ge4 : 4 ≤ (verts T).ncard := by
      rw [← fNumIn_zero_eq_verts_ncard hP'_poly hT.1]
      obtain ⟨TW, hTW, h0TW, hcntT⟩ := fNumIn_eq_fNum_embed hP'_poly hT.1 0
      rw [hcntT 0, fNum_zero_eq_verts_ncard hTW]
      have hdimW : Module.finrank ℝ (vectorSpan ℝ (dualFace (polar P') {aT})) = 3 := hT_dim
      have := dim_add_one_le_verts_ncard hTW ⟨0, h0TW⟩ (by omega)
      omega
    have hcard_le4 : (verts T).ncard ≤ 4 := by
      have hle := Set.ncard_le_ncard hvT_sub (Set.finite_range w)
      have hr : (Set.range w).ncard ≤ 4 := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      omega
    have hcard_eq : (verts T).ncard = 4 := by omega
    exact ⟨T, hT.1, hT_dim, by rw [fNumIn_zero_eq_verts_ncard hP'_poly hT.1]; exact hcard_eq⟩
  exact ⟨P', k, hP'_poly, h0P', hP'_sym, hf0_P', hk_le4, hf3_eq, h2k_facets, hT_tetra⟩

/-- In a cs 3-polytope `Q` with `f_2(Q) = 6` (a 3-cube), every 2-face `G` has at least `4` vertices. -/
private lemma cs3_f2_6_facets_ge4 {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : Set W} (hQ : IsPolytope Q) (h0Q : (0 : W) ∈ interior Q)
    (hsymQ : ∀ x ∈ Q, -x ∈ Q) (hdimW : Module.finrank ℝ W = 3) (hf2 : fNum Q 2 = 6) :
    ∀ G ∈ nonemptyFacesE Q, faceDim G = 2 → 4 ≤ (verts G).ncard := by
  -- Dual Q° is a cs 3-polytope with f_0(Q°) = 6 (octahedron), so verts Q° = {±b_0, ±b_1, ±b_2}!
  have hPol := polar_isPolytope hQ h0Q
  have h0Pol := zero_mem_interior_polar hQ
  have hsymPol := polar_symm hsymQ
  have hf0_pol : fNum (polar Q) 0 = 6 := by
    have hp := fNum_polar hQ h0Q (k := 0) (by omega); rw [hdimW] at hp; norm_num at hp; omega
  have hspan_top : Submodule.span ℝ (verts (polar Q)) = ⊤ := by
    have hvs : vectorSpan ℝ (polar Q) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Pol⟩)
    rw [eq_top_iff]; intro w _
    have hsub : polar Q ⊆ (Submodule.span ℝ (verts (polar Q)) : Set W) := by
      intro x hx; rw [← convexHull_verts_eq hPol] at hx
      exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
    have hle : vectorSpan ℝ (polar Q) ≤ Submodule.span ℝ (verts (polar Q)) := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; exact sub_mem (hsub ha) (hsub hb)
    exact hle (hvs.symm ▸ Submodule.mem_top)
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℝ (verts (polar Q))
  rw [hspan_top] at hB_span
  let bas0 := Module.Basis.mk hB_indep (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span])
  have hB_fin : B.Finite := (verts_finite hPol).subset hB_sub
  haveI : Fintype B := hB_fin.fintype
  have hcardB : Fintype.card B = 3 := by rw [← hdimW]; exact (Module.finrank_eq_card_basis bas0).symm
  let eqv : Fin 3 ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  let bas : Module.Basis (Fin 3) ℝ W := bas0.reindex eqv.symm
  have hbv : ∀ i : Fin 3, bas i ∈ verts (polar Q) := fun i => by
    simp only [bas, Module.Basis.reindex_apply, Equiv.symm_symm, bas0, Module.Basis.mk_apply]; exact hB_sub (eqv i).2
  have hnbv : ∀ i : Fin 3, -bas i ∈ verts (polar Q) := fun i => neg_mem_verts_of_symm hsymPol (hbv i)
  have hdisj : Disjoint (Set.range bas) (Set.range (fun i => -bas i)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; dsimp only at hj
    have hsum : (1 : ℝ) • bas i + (1 : ℝ) • bas j = 0 := by simp only [one_smul]; rw [← hj]; abel
    by_cases hij : i = j
    · subst hij; exact bas.ne_zero i (by rw [← add_smul] at hsum; norm_num at hsum; exact hsum)
    · have h0 := congrArg (fun f : Fin 3 →₀ ℝ => f i) (congrArg bas.repr hsum); simp [hij] at h0
  have hV_eq : verts (polar Q) = Set.range bas ∪ Set.range (fun i => -bas i) := by
    have hsub : Set.range bas ∪ Set.range (fun i => -bas i) ⊆ verts (polar Q) := by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exact hbv i; exact hnbv i
    have hcard : (Set.range bas ∪ Set.range (fun i => -bas i)).ncard = 6 := by
      have hinj_neg : Function.Injective (fun i => -bas i) := neg_injective.comp bas.injective
      rw [Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
        Set.ncard_range_of_injective bas.injective,
        Set.ncard_range_of_injective hinj_neg,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, ← fNum_zero_eq_verts_ncard hPol, hf0_pol]) (verts_finite hPol)).symm
  -- For any τ : Fin 3 → Bool, build the facet facetOf τ of polar Q!
  let sgnB : Bool → ℝ := fun b => if b then 1 else -1
  let lOf : (Fin 3 → Bool) → StrongDual ℝ W := fun τ =>
    (∑ i : Fin 3, sgnB (τ i) • ((Finsupp.lapply (R := ℝ) i).comp bas.repr.toLinearMap)).toContinuousLinearMap
  have hl_bas : ∀ τ i, lOf τ (bas i) = sgnB (τ i) := fun τ i => by
    simp only [lOf, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  let facetOf : (Fin 3 → Bool) → Set W := fun τ => (lOf τ).toExposed (polar Q)
  have hmax1 : ∀ τ, ∀ y ∈ polar Q, lOf τ y ≤ 1 := fun τ y hy => by
    rw [← convexHull_verts_eq hPol] at hy
    refine convexHull_min ?_ (convex_halfSpace_le (lOf τ).isLinear 1) hy
    intro v hv; rw [hV_eq] at hv
    rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · change lOf τ (bas j) ≤ 1; rw [hl_bas]; cases τ j <;> norm_num [sgnB]
    · change lOf τ (-bas j) ≤ 1; rw [map_neg, hl_bas]; cases τ j <;> norm_num [sgnB]
  have hmem_f : ∀ τ i, (if τ i then bas i else -bas i) ∈ facetOf τ := fun τ i => by
    cases hti : τ i
    · refine ⟨extremePoints_subset (hnbv i), fun y hy => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_neg, hl_bas, hti]; norm_num [sgnB]; exact hmax1 τ y hy
    · refine ⟨extremePoints_subset (hbv i), fun y hy => ?_⟩
      simp only [↓reduceIte]
      rw [hl_bas, hti]; exact hmax1 τ y hy
  have hnot_f : ∀ τ i, (if τ i then -bas i else bas i) ∉ facetOf τ := fun τ i h => by
    have hge := h.2 _ (hmem_f τ i).1
    cases hti : τ i <;> simp only [hti, Bool.false_eq_true, ↓reduceIte] at hge
    · rw [map_neg, hl_bas, hti] at hge; norm_num [sgnB] at hge
    · rw [map_neg, hl_bas, hti] at hge; norm_num [sgnB] at hge
  have hfacet_dim2 : ∀ τ, facetOf τ ∈ nonemptyFacesE (polar Q) ∧ faceDim (facetOf τ) = 2 := fun τ => by
    have hF : facetOf τ ∈ nonemptyFacesE (polar Q) := ⟨⟨_, hmem_f τ 0⟩, ContinuousLinearMap.toExposed.isExposed⟩
    have hFne : facetOf τ ≠ polar Q := fun heq => hnot_f τ 0 (heq.symm ▸ by
      cases τ 0
      · exact extremePoints_subset (hbv 0)
      · exact extremePoints_subset (hnbv 0))
    have hspanF : Submodule.span ℝ (facetOf τ) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [← bas.sum_repr x]
      apply Submodule.sum_mem; intro i _
      have hi := hmem_f τ i
      cases hti : τ i <;> simp only [hti, Bool.false_eq_true, ↓reduceIte] at hi
      · rw [show bas i = -(-bas i) from (neg_neg _).symm]
        exact (Submodule.span ℝ _).smul_mem _ (neg_mem (Submodule.subset_span hi))
      · exact (Submodule.span ℝ _).smul_mem _ (Submodule.subset_span hi)
    have hdim := finrank_span_eq_faceDim_add_one hPol h0Pol hF hFne
    rw [hspanF, finrank_top, hdimW] at hdim
    exact ⟨hF, by omega⟩
  have hfacet_inj : Function.Injective facetOf := fun τ₁ τ₂ heq => by
    funext i
    have h1 := hmem_f τ₁ i; rw [heq] at h1
    cases h1i : τ₁ i <;> cases h2i : τ₂ i
    · rfl
    · simp only [h1i, Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simpa [h2i] using hnot_f τ₂ i)
    · simp only [h1i, ↓reduceIte] at h1
      exact absurd h1 (by simpa [h2i] using hnot_f τ₂ i)
    · rfl
  -- Now take any 2-face G of Q: dualFace Q G = {u} for some u ∈ verts (polar Q), so u lies in 4 facets!
  intro G hG hGdim
  have hGne : G ≠ Q := fun h => by
    have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩; rw [← h, hGdim] at this; omega
  have hdG := dualFace_mem_proper hQ h0Q hG hGne
  have hdG_dim : faceDim (dualFace Q G) = 0 := by
    have := faceDim_dualFace hQ h0Q hG hGne; omega
  obtain ⟨u, huV, hu_eq⟩ := (faceDim_eq_zero_iff hPol hdG.1).mp hdG_dim
  have hG_eq : G = dualFace (polar Q) {u} := by
    rw [← hu_eq, dualFace_dualFace_eq hQ h0Q hG hGne]
  have hstar := (vert_star_dual hPol h0Pol (by omega) huV).2
  rw [polar_polar_eq hQ h0Q, ← hG_eq, fNumIn_zero_eq_verts_ncard hQ hG] at hstar
  rw [hdimW] at hstar; norm_num at hstar
  rw [← hstar]
  have hu_mem : u ∈ Set.range bas ∪ Set.range (fun i => -bas i) := hV_eq ▸ huV
  -- Pick the coordinate i0 and sign s0 such that u = (if s0 then bas i0 else -bas i0)
  have hex_is : ∃ (i0 : Fin 3) (s0 : Bool), u = if s0 then bas i0 else -bas i0 := by
    rcases hu_mem with ⟨i0, rfl⟩ | ⟨i0, rfl⟩
    · exact ⟨i0, true, rfl⟩
    · exact ⟨i0, false, rfl⟩
  obtain ⟨i0, s0, rfl⟩ := hex_is
  let Tset : Set (Fin 3 → Bool) := {τ | τ i0 = s0}
  have hmaps : MapsTo facetOf Tset {F ∈ nonemptyFacesE (polar Q) | faceDim F = 2 ∧
      (if s0 then bas i0 else -bas i0) ∈ F} := fun τ hτ => by
    refine ⟨(hfacet_dim2 τ).1, (hfacet_dim2 τ).2, ?_⟩
    have := hmem_f τ i0; rwa [show τ i0 = s0 from hτ] at this
  have hfin_tgt : ({F ∈ nonemptyFacesE (polar Q) | faceDim F = 2 ∧
      (if s0 then bas i0 else -bas i0) ∈ F}).Finite :=
    (nonemptyFacesE_finite hPol).subset fun _ h => h.1
  have hle := Set.ncard_le_ncard_of_injOn facetOf hmaps hfacet_inj.injOn hfin_tgt
  have hT_card : Tset.ncard = 4 := by
    let eT : ({j : Fin 3 // j ≠ i0} → Bool) → (Fin 3 → Bool) :=
      fun f j => if h : j = i0 then s0 else f ⟨j, h⟩
    have hbijT : BijOn eT Set.univ Tset := by
      refine ⟨fun f _ => by change eT f i0 = s0; simp [eT],
        fun f₁ _ f₂ _ h => by funext ⟨j, hj⟩; have := congrFun h j; simpa [eT, hj] using this,
        fun τ hτ => ⟨fun ⟨j, _⟩ => τ j, mem_univ _, by funext j; dsimp [eT]; split_ifs with h; rw [h]; exact hτ.symm; rfl⟩⟩
    rw [← hbijT.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
    have hcard_sub : Fintype.card {j : Fin 3 // j ≠ i0} = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_sub]; norm_num
  have hset_eq : {F ∈ nonemptyFacesE (polar Q) | faceDim F = 2 ∧ (if s0 then bas i0 else -bas i0) ∈ F} =
      {x ∈ nonemptyFacesE (polar Q) | faceDim x = 2} ∩
      {x ∈ nonemptyFacesE (polar Q) | (if s0 then bas i0 else -bas i0) ∈ x} := by
    ext F; simp only [mem_setOf_eq, mem_inter_iff]; tauto
  rw [hset_eq, hT_card] at hle; exact hle

/-- If a 4-dimensional bipyramid `P = bipy(P_base)` over a cs 3-polytope `P_base` has `f_3(P) = 12`,
then EVERY facet of `P` has at least `5` vertices (so `P` has NO tetrahedral facet!). -/
private lemma bipyramid_d4_f3_12_no_tetra {W : Submodule ℝ E} {a : E} (ha : a ∉ W)
    (hcodim : Module.finrank ℝ W + 1 = Module.finrank ℝ E) (hd : Module.finrank ℝ E = 4)
    {Q : Set W} (hQ : IsPolytope Q) (h0Q : (0 : W) ∈ interior Q) (hsymQ : ∀ w ∈ Q, -w ∈ Q)
    {P : Set E} (hP : IsPolytope P)
    (hP_eq : P = convexHull ℝ ((W.subtype '' Q) ∪ {a, -a}))
    (hf3 : fNum P 3 = 12) :
    ∀ T ∈ nonemptyFacesE P, faceDim T = 3 → 5 ≤ fNumIn P T 0 := by
  have hW_dim : Module.finrank ℝ W = 3 := by omega
  have hbipy := bipyramid_bounds ha hcodim hQ h0Q hsymQ hP hP_eq
  have hf2_ge6 : 6 ≤ fNum Q 2 := by
    have hp := fNum_polar hQ h0Q (k := 0) (by omega); rw [hW_dim] at hp; norm_num at hp
    rw [← hp, fNum_zero_eq_verts_ncard (polar_isPolytope hQ h0Q)]
    have := two_mul_dim_le_verts_ncard (polar_isPolytope hQ h0Q) (zero_mem_interior_polar hQ) (polar_symm hsymQ)
    omega
  have hf2_eq6 : fNum Q 2 = 6 := by have h2 := hbipy.2 (by omega); rw [hd] at h2; norm_num at h2; omega
  obtain ⟨_, _, ha_exp, hna_exp, _, h3faces⟩ := bipyramid_faces_setup ha hcodim hQ h0Q hP hP_eq
  let ψ : Set W × Bool → Set E := fun p =>
    if p.2 then convexHull ℝ ((W.subtype '' p.1) ∪ {a}) else convexHull ℝ ((W.subtype '' p.1) ∪ {-a})
  let Dom : Set (Set W × Bool) := {G ∈ nonemptyFacesE Q | faceDim G = 2} ×ˢ Set.univ
  have hmaps : MapsTo ψ Dom {T ∈ nonemptyFacesE P | faceDim T = 3} := by
    rintro ⟨G, b⟩ ⟨⟨hG, hGdim⟩, _⟩
    have hGne : G ≠ Q := fun h => by
      have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩; rw [← h, hGdim] at this; omega
    have h3 := h3faces G hG hGne
    have hF : ψ (G, b) ∈ nonemptyFacesE P := by cases b; exact h3.2.2.1; exact h3.2.1
    -- Compute faceDim (ψ (G, b)) = 3 (same argument as bipyramid_bounds)
    obtain ⟨w₀, hw₀G⟩ := hG.1
    let apex : E := if b then a else -a
    have hapex_notW : apex ∉ W := by
      cases b; · exact fun h => ha (by dsimp [apex] at h; have := neg_mem h; rwa [neg_neg] at this)
      · exact ha
    have hvs_eq : vectorSpan ℝ (ψ (G, b)) = (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {apex - (w₀ : E)} := by
      have hψ_eq : ψ (G, b) = convexHull ℝ ((W.subtype '' G) ∪ {apex}) := by cases b <;> rfl
      rw [hψ_eq]; apply le_antisymm
      · let S0 := (vectorSpan ℝ G).map W.subtype ⊔ Submodule.span ℝ {apex - (w₀ : E)}
        have hsub : convexHull ℝ ((W.subtype '' G) ∪ {apex}) ⊆ {y : E | y - (w₀ : E) ∈ S0} := by
          refine convexHull_min ?_ ?_
          · rintro _ (⟨w, hwG, rfl⟩ | rfl)
            · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hwG hw₀G))
            · exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
          · intro u hu v hv s t _ _ hst
            change s • u + t • v - (w₀ : E) ∈ S0
            have : s • u + t • v - (w₀ : E) = s • (u - (w₀ : E)) + t • (v - (w₀ : E)) := by
              calc s • u + t • v - (w₀ : E) = s • u + t • v - (s + t) • (w₀ : E) := by rw [hst, one_smul]
                _ = s • (u - (w₀ : E)) + t • (v - (w₀ : E)) := by module
            rw [this]; exact add_mem (S0.smul_mem s hu) (S0.smul_mem t hv)
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩; change x - y ∈ S0
        rw [show x - y = (x - (w₀ : E)) - (y - (w₀ : E)) by abel]; exact sub_mem (hsub hx) (hsub hy)
      · refine sup_le ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨u, huG, v, hvG, rfl⟩
          exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Or.inl ⟨u, huG, rfl⟩))
            (subset_convexHull ℝ _ (Or.inl ⟨v, hvG, rfl⟩))
        · rw [Submodule.span_singleton_le_iff_mem]
          exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Or.inr (mem_singleton apex)))
            (subset_convexHull ℝ _ (Or.inl ⟨w₀, hw₀G, rfl⟩))
    have hnot_in : apex - (w₀ : E) ∉ (vectorSpan ℝ G).map W.subtype := by
      rintro ⟨u, _, hu⟩; apply hapex_notW
      have hu' : (u : E) = apex - (w₀ : E) := hu
      have : apex = (u : E) + (w₀ : E) := by rw [hu']; abel
      rw [this]; exact add_mem u.2 w₀.2
    have hne0 : apex - (w₀ : E) ≠ 0 := fun h => hapex_notW (by rw [sub_eq_zero.mp h]; exact w₀.2)
    have hdisj := (Submodule.disjoint_span_singleton' hne0).mpr hnot_in
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq ((vectorSpan ℝ G).map W.subtype) (Submodule.span ℝ {apex - (w₀ : E)})
    have h0' : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype ⊓ Submodule.span ℝ {apex - (w₀ : E)}) = 0 := by
      rw [disjoint_iff.mp hdisj]; exact finrank_bot ℝ E
    have h1 : Module.finrank ℝ (Submodule.span ℝ {apex - (w₀ : E)}) = 1 := finrank_span_singleton hne0
    have hmap : Module.finrank ℝ ↥((vectorSpan ℝ G).map W.subtype) = 2 := by
      rw [Submodule.finrank_map_subtype_eq W (vectorSpan ℝ G)]; exact hGdim
    refine ⟨hF, ?_⟩
    unfold faceDim; rw [hvs_eq]; omega
  have hinj : InjOn ψ Dom := by
    rintro ⟨G₁, b₁⟩ ⟨⟨hG₁, h1⟩, _⟩ ⟨G₂, b₂⟩ ⟨⟨hG₂, h2⟩, _⟩ heq
    have h1ne : G₁ ≠ Q := fun h => by have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩; rw [← h, h1] at this; omega
    have h2ne : G₂ ≠ Q := fun h => by have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩; rw [← h, h2] at this; omega
    have h31 := h3faces G₁ hG₁ h1ne
    have h32 := h3faces G₂ hG₂ h2ne
    have hW1 : {w : W | (w : E) ∈ ψ (G₁, b₁)} = G₁ := by
      cases b₁; · exact h31.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
      · exact h31.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert _ _))
    have hW2 : {w : W | (w : E) ∈ ψ (G₂, b₂)} = G₂ := by
      cases b₂; · exact h32.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
      · exact h32.2.2.2.1 _ (mem_insert_of_mem _ (mem_insert _ _))
    have hGeq : G₁ = G₂ := by rw [← hW1, heq, hW2]
    subst hGeq; congr 1
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; simp only [ψ, Bool.false_eq_true, ↓reduceIte] at heq; exact h31.2.2.2.2.2.1.2 (heq ▸ h31.2.2.2.2.2.2.1)
    · exfalso; simp only [ψ, Bool.false_eq_true, ↓reduceIte] at heq; exact h31.2.2.2.2.2.2.2 (heq ▸ h31.2.2.2.2.2.1.1)
    · rfl
  -- Since (ψ '' Dom).ncard = 12 = fNum P 3, ψ '' Dom = {T ∈ nonemptyFacesE P | faceDim T = 3}!
  have hfin_F3 : ({T ∈ nonemptyFacesE P | faceDim T = 3}).Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
  have himg_eq : ψ '' Dom = {T ∈ nonemptyFacesE P | faceDim T = 3} := by
    apply Set.eq_of_subset_of_ncard_le hmaps.image_subset _ hfin_F3
    rw [Set.ncard_image_of_injOn hinj]
    have hDom_card : Dom.ncard = 12 := by
      dsimp [Dom]; rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
      change fNum Q 2 * 2 = 12; omega
    rw [hDom_card]; exact hf3.le
  -- Every facet T of P is ψ (G, b) for some 2-face G of Q, hence has ≥ 4 + 1 = 5 vertices!
  intro T hT hTdim
  have hTin : T ∈ ψ '' Dom := himg_eq.symm ▸ ⟨hT, hTdim⟩
  rcases hTin with ⟨⟨G, b⟩, ⟨⟨hG, hGdim⟩, _⟩, rfl⟩
  have hGne : G ≠ Q := fun h => by have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0Q⟩; rw [← h, hGdim] at this; omega
  have h3 := h3faces G hG hGne
  let apex : E := if b then a else -a
  have hapex_notW : apex ∉ W := by
    cases b; · exact fun h => ha (by dsimp [apex] at h; have := neg_mem h; rwa [neg_neg] at this)
    · exact ha
  have hapex_vert : apex ∈ verts P := by
    cases b
    · obtain ⟨v, hv, hveq⟩ := (faceDim_eq_zero_iff hP hna_exp).mp (by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E)
      have : -a = v := singleton_eq_singleton_iff.mp hveq
      dsimp [apex]; exact this ▸ hv
    · obtain ⟨v, hv, hveq⟩ := (faceDim_eq_zero_iff hP ha_exp).mp (by rw [faceDim, vectorSpan_singleton]; exact finrank_bot ℝ E)
      have : a = v := singleton_eq_singleton_iff.mp hveq
      dsimp [apex]; exact this ▸ hv
  have hapex_in : apex ∈ ψ (G, b) := by
    cases b
    · exact subset_convexHull ℝ _ (Or.inr (mem_singleton (-a)))
    · exact subset_convexHull ℝ _ (Or.inr (mem_singleton a))
  have hWG_sub_verts : W.subtype '' verts G ⊆ verts (ψ (G, b)) := by
    rintro _ ⟨w, hwG, rfl⟩
    have hw_ext : (w : E) ∈ verts (W.subtype '' G) := by
      refine ⟨⟨w, hwG.1, rfl⟩, fun x hx y hy hopen => ?_⟩
      rcases hx with ⟨u, huG, rfl⟩; rcases hy with ⟨v, hvG, rfl⟩
      obtain ⟨s, t, hs, ht, hst, heq⟩ := hopen
      have hopenW : w ∈ openSegment ℝ u v := ⟨s, t, hs, ht, hst, Subtype.ext heq⟩
      exact congrArg Subtype.val (hwG.2 huG hvG hopenW)
    rw [verts_of_face h3.1] at hw_ext
    rw [verts_of_face hT]
    exact ⟨hw_ext.1, by cases b <;> exact subset_convexHull ℝ _ (Or.inl ⟨w, hwG.1, rfl⟩)⟩
  have hapex_in_verts : apex ∈ verts (ψ (G, b)) := by
    rw [verts_of_face hT]; exact ⟨hapex_vert, hapex_in⟩
  have hapex_not_in : apex ∉ W.subtype '' verts G := fun ⟨w, _, hw⟩ => hapex_notW (hw ▸ w.2)
  have hsub : insert apex (W.subtype '' verts G) ⊆ verts (ψ (G, b)) := insert_subset hapex_in_verts hWG_sub_verts
  have hfinG := verts_finite (face_isPolytope hQ hG)
  have hle := Set.ncard_le_ncard hsub (verts_finite (face_isPolytope hP hT))
  have hinjW : Function.Injective (W.subtype : W → E) := Subtype.val_injective
  rw [Set.ncard_insert_of_notMem hapex_not_in (hfinG.image _),
    Set.ncard_image_of_injective _ hinjW] at hle
  have hG4 := cs3_f2_6_facets_ge4 hQ h0Q hsymQ hW_dim hf2_eq6 G hG hGdim
  rw [fNumIn_zero_eq_verts_ncard hP hT]; omega

/-- **Twisted Prism Case 1 (`f_2(F) = 5`)**: a cs 4-polytope with `f_0 = 10` having a 5-vertex facet
`F` with `f_2(F) = 5` is a bipyramid over a cs 3-polytope, hence has `s(P) ≥ 81`, `f_3(P) ≥ 12`,
and if `f_3(P) = 12` then every facet of `P` has at least `5` vertices. -/
private lemma twisted_prism_f0_10_case5 {P F : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) (hf0 : fNum P 0 = 10)
    (hF : F ∈ nonemptyFacesE P) (hFdim : faceDim F = 3)
    (hF0 : fNumIn P F 0 = 5) (hF2 : fNumIn P F 2 = 5) :
    81 ≤ (nonemptyFacesE P).ncard ∧ 12 ≤ fNum P 3 ∧
      (fNum P 3 = 12 → ∀ T ∈ nonemptyFacesE P, faceDim T = 3 → 5 ≤ fNumIn P T 0) := by
  have hFne : F ≠ P := fun h => by
    have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩; rw [← h, hFdim] at this; omega
  -- Embed F as 3-polytope FW: f_0 = 5, f_2 = 5, so f_1 = 8, so some 2-face Q ⊆ F has ≥ 4 edges (hence 4 vertices)!
  obtain ⟨x₀, FW, _, hFW, h0FW, _, hbijF, hdimF⟩ := face_embed_subspace hP hF
  have hdimFW : Module.finrank ℝ (vectorSpan ℝ F) = 3 := hFdim
  have hcnt : ∀ j, fNumIn P F j = fNum FW j := fun j => by
    have hbij_j : BijOn (fun G : Set (vectorSpan ℝ F) => (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G)
        {G ∈ nonemptyFacesE FW | faceDim G = j} {H ∈ nonemptyFacesE P | faceDim H = j ∧ H ⊆ F} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro G ⟨hG, hGj⟩
        have h1 := hbijF.mapsTo hG
        have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdimF G hG
        exact ⟨h1.1, by rw [h2, hGj], h1.2⟩
      · rintro G₁ ⟨hG₁, _⟩ G₂ ⟨hG₂, _⟩ h; exact hbijF.injOn hG₁ hG₂ h
      · rintro H ⟨hH, hHj, hHF⟩
        obtain ⟨G, hG, hGH⟩ := hbijF.surjOn ⟨hH, hHF⟩
        have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdimF G hG
        have hGH' : (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G = H := hGH
        exact ⟨G, ⟨hG, by rw [← h2, hGH', hHj]⟩, hGH⟩
    exact hbij_j.ncard_eq.symm
  have hFW0 : fNum FW 0 = 5 := by rw [← hcnt 0, hF0]
  have hFW2 : fNum FW 2 = 5 := by rw [← hcnt 2, hF2]
  have hFW1 : fNum FW 1 = 8 := by have := euler_d3 hFW ⟨0, h0FW⟩ hdimFW; omega
  -- By two_mul_ridge_eq_sum_facets on FW: ∑_{QW 2-face} fNumIn FW QW 1 = 16, with 5 summands, so ∃ QW with ≥ 4!
  have hsum16 := two_mul_ridge_eq_sum_facets hFW h0FW (by omega)
  rw [hdimFW] at hsum16; norm_num at hsum16; rw [hFW1] at hsum16
  let FacFW := (nonemptyFacesE_finite hFW).toFinset.filter (fun G => faceDim G = 2)
  have hFacFW_card : FacFW.card = 5 := by
    have hf : ({G ∈ nonemptyFacesE FW | faceDim G = 2}).Finite := (nonemptyFacesE_finite hFW).subset fun _ h => h.1
    rw [← hFW2]; unfold fNum; rw [Set.ncard_eq_toFinset_card _ hf]
    congr 1; ext G; simp only [FacFW, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
  have hex_QW : ∃ QW ∈ FacFW, 4 ≤ fNumIn FW QW 1 := by
    by_contra hall; push Not at hall
    have hle : ∑ G ∈ FacFW, fNumIn FW G 1 ≤ ∑ _G ∈ FacFW, 3 :=
      Finset.sum_le_sum fun G hG => by have := hall G hG; omega
    rw [Finset.sum_const, smul_eq_mul, hFacFW_card] at hle
    change 2 * 8 = ∑ G ∈ FacFW, fNumIn FW G 1 at hsum16
    omega
  obtain ⟨QW, hQW_mem, hQW_e⟩ := hex_QW
  have hQW' := Finset.mem_filter.mp hQW_mem
  have hQW_face : QW ∈ nonemptyFacesE FW := (nonemptyFacesE_finite hFW).mem_toFinset.mp hQW'.1
  have hQW_dim : faceDim QW = 2 := hQW'.2
  -- Q = image of QW in P is a 2-face of P with Q ⊆ F and (verts Q).ncard ≥ 4!
  let Q : Set E := (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' QW
  have hQ_in : Q ∈ nonemptyFacesE P ∧ Q ⊆ F := hbijF.mapsTo hQW_face
  have hQ_dim : faceDim Q = 2 := by
    have h2 : faceDim Q = faceDim QW := hdimF QW hQW_face; rw [h2, hQW_dim]
  have hQ_neP : Q ≠ P := fun h => by
    have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩; rw [← h, hQ_dim] at this; omega
  have hQ_v4 : 4 ≤ (verts Q).ncard := by
    obtain ⟨Q2, hQ2, h0Q2, hcntQ⟩ := fNumIn_eq_fNum_embed hFW hQW_face 0
    have hdimQ2 : Module.finrank ℝ (vectorSpan ℝ QW) = 2 := hQW_dim
    have hQ2_0 : 4 ≤ fNum Q2 0 := by
      have := euler_d2 hQ2 ⟨0, h0Q2⟩ hdimQ2
      rw [← hcntQ 1] at this; omega
    have hQW0 : 4 ≤ fNumIn FW QW 0 := by rw [hcntQ 0]; exact hQ2_0
    -- Map 0-faces of FW in QW to 0-faces of P in Q!
    have hbij0 : BijOn (fun G : Set (vectorSpan ℝ F) => (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G)
        {G ∈ nonemptyFacesE FW | faceDim G = 0 ∧ G ⊆ QW}
        {H ∈ nonemptyFacesE P | faceDim H = 0 ∧ H ⊆ Q} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro G ⟨hG, hG0, hGQW⟩
        have h1 := hbijF.mapsTo hG
        have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdimF G hG
        exact ⟨h1.1, by rw [h2, hG0], Set.image_mono hGQW⟩
      · rintro G₁ ⟨hG₁, _⟩ G₂ ⟨hG₂, _⟩ h; exact hbijF.injOn hG₁ hG₂ h
      · rintro H ⟨hH, hH0, hHQ⟩
        obtain ⟨G, hG, hGH⟩ := hbijF.surjOn ⟨hH, hHQ.trans hQ_in.2⟩
        have h2 : faceDim ((fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G) = faceDim G := hdimF G hG
        have hGH' : (fun w : vectorSpan ℝ F => x₀ + (w : E)) '' G = H := hGH
        have hGQW : G ⊆ QW := fun w hw => by
          have hmem : x₀ + (w : E) ∈ Q := hHQ (hGH' ▸ ⟨w, hw, rfl⟩)
          rcases hmem with ⟨u, huQW, hu_eq⟩
          have : u = w := Subtype.ext (add_left_cancel hu_eq)
          exact this ▸ huQW
        exact ⟨G, ⟨hG, by rw [← h2, hGH', hH0], hGQW⟩, hGH⟩
    rw [← fNumIn_zero_eq_verts_ncard hP hQ_in.1]
    change 4 ≤ ({H ∈ nonemptyFacesE P | faceDim H = 0 ∧ H ⊆ Q}).ncard
    rw [← hbij0.ncard_eq]; exact hQW0
  -- verts Q ⊂ verts F (size 5), so ∃ a ∈ verts F \ verts Q and verts F = insert a (verts Q)!
  have hvQ_sub_vF : verts Q ⊆ verts F := by
    rw [verts_of_face hQ_in.1, verts_of_face hF]; exact fun x ⟨hxP, hxQ⟩ => ⟨hxP, hQ_in.2 hxQ⟩
  have hQ_ne_F : Q ≠ F := fun h => by rw [h, hFdim] at hQ_dim; omega
  have hex_a : ∃ a ∈ verts F, a ∉ verts Q := by
    by_contra hall; push Not at hall
    have heq : verts Q = verts F := Set.Subset.antisymm hvQ_sub_vF hall
    have hQF : Q = F := by
      rw [face_eq_convexHull_verts hP hQ_in.1, face_eq_convexHull_verts hP hF,
        ← verts_of_face hQ_in.1, ← verts_of_face hF, heq]
    exact hQ_ne_F hQF
  obtain ⟨a, haF, ha_notQ⟩ := hex_a
  have hfinF := verts_finite (face_isPolytope hP hF)
  have hfinQ := verts_finite (face_isPolytope hP hQ_in.1)
  have hvF_card : (verts F).ncard = 5 := by rw [← fNumIn_zero_eq_verts_ncard hP hF, hF0]
  have hvF_eq : verts F = insert a (verts Q) := by
    have hsub : insert a (verts Q) ⊆ verts F := insert_subset haF hvQ_sub_vF
    have hle : (verts F).ncard ≤ (insert a (verts Q)).ncard := by
      rw [Set.ncard_insert_of_notMem ha_notQ hfinQ]; omega
    exact (Set.eq_of_subset_of_ncard_le hsub hle hfinF).symm
  -- Let W := Submodule.span ℝ Q (finrank 3) and show a ∉ W!
  let W : Submodule ℝ E := Submodule.span ℝ Q
  have hW_dim : Module.finrank ℝ W = 3 := by
    rw [finrank_span_eq_faceDim_add_one hP h0 hQ_in.1 hQ_neP, hQ_dim]
  have ha_notW : a ∉ W := by
    intro haW
    have hvF_sub_W : verts F ⊆ (W : Set E) := by
      rw [hvF_eq]; exact insert_subset haW (fun x hx => Submodule.subset_span (extremePoints_subset hx))
    have hF_sub_W : F ⊆ (W : Set E) := by
      rw [← convexHull_verts_eq (face_isPolytope hP hF)]
      exact convexHull_min hvF_sub_W W.convex
    have hle := Submodule.finrank_mono (Submodule.span_le.mpr hF_sub_W)
    rw [finrank_span_eq_faceDim_add_one hP h0 hF hFne, hFdim, hW_dim] at hle; omega
  -- Also verts P = verts F ∪ (-verts F) (disjoint union of two 5-element sets = 10!)
  have hvP_eq : verts P = verts F ∪ (fun x => -x) '' verts F := by
    have h1 : verts F ⊆ verts P := by rw [verts_of_face hF]; exact Set.inter_subset_left
    have h2 : (fun x => -x) '' verts F ⊆ verts P := by
      rintro _ ⟨x, hx, rfl⟩; exact neg_mem_verts_of_symm hsym (h1 hx)
    have hdisj : Disjoint (verts F) ((fun x => -x) '' verts F) :=
      (disjoint_neg_face hP h0 hF hFne).mono extremePoints_subset (Set.image_mono extremePoints_subset)
    have hcard : (verts F ∪ (fun x => -x) '' verts F).ncard = 10 := by
      rw [Set.ncard_union_eq hdisj hfinF (hfinF.image _),
        Set.ncard_image_of_injective _ neg_injective, hvF_card]
    exact (Set.eq_of_subset_of_ncard_le (union_subset h1 h2)
      (by rw [hcard, ← fNum_zero_eq_verts_ncard hP, hf0]) (verts_finite hP)).symm
  -- Build P_base = convexHull ℝ (W.subtype ⁻¹' (verts Q ∪ -(verts Q))) in W!
  let UQ : Set E := verts Q ∪ (fun x => -x) '' verts Q
  have hUQ_sub_W : UQ ⊆ (W : Set E) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Submodule.subset_span (extremePoints_subset hx)
    · exact neg_mem (Submodule.subset_span (extremePoints_subset hy))
  let UQW : Set W := W.subtype ⁻¹' UQ
  let P_base : Set W := convexHull ℝ UQW
  have hfin_UQW : UQW.Finite := by
    have hUQ_fin : UQ.Finite := hfinQ.union (hfinQ.image _)
    exact hUQ_fin.preimage (Subtype.val_injective.injOn)
  have hPbase_poly : IsPolytope P_base := ⟨hfin_UQW.toFinset, by simp [P_base]⟩
  have hUQW_sym : ∀ w ∈ UQW, -w ∈ UQW := by
    intro w hw; change -(w : E) ∈ UQ
    rcases hw with h | ⟨y, hy, hyw⟩
    · exact Or.inr ⟨(w : E), h, rfl⟩
    · have hyw' : -y = (w : E) := hyw
      exact Or.inl (by rw [← hyw', neg_neg]; exact hy)
  have hPbase_sym : ∀ w ∈ P_base, -w ∈ P_base := by
    suffices P_base ⊆ {w : W | -w ∈ P_base} from fun w hw => this hw
    refine convexHull_min (fun w hw => subset_convexHull ℝ UQW (hUQW_sym w hw)) ?_
    intro u hu v hv s t hs ht hst
    change -(s • u + t • v) ∈ P_base
    rw [neg_add, ← smul_neg, ← smul_neg]; exact (convex_convexHull ℝ UQW) hu hv hs ht hst
  -- 0 ∈ interior P_base (because W.subtype ⁻¹' verts Q spans W, so extract a basis of W!)
  have h0_Pbase : (0 : W) ∈ interior P_base := by
    have hspan_UQW : Submodule.span ℝ (W.subtype ⁻¹' verts Q) = ⊤ := by
      rw [eq_top_iff]; intro w _
      have hw_span : (w : E) ∈ Submodule.span ℝ (verts Q) := by
        have hQsub : Q ⊆ (Submodule.span ℝ (verts Q) : Set E) := by
          intro x hx; rw [← convexHull_verts_eq (face_isPolytope hP hQ_in.1)] at hx
          exact convexHull_min Submodule.subset_span (Submodule.span ℝ (verts Q)).convex hx
        exact Submodule.span_le.mpr hQsub w.2
      have hmap : (Submodule.span ℝ (W.subtype ⁻¹' verts Q)).map W.subtype = Submodule.span ℝ (verts Q) := by
        rw [Submodule.map_span]
        congr 1; rw [Set.image_preimage_eq_iff]
        rintro x hx; exact ⟨⟨x, hUQ_sub_W (Or.inl hx)⟩, rfl⟩
      rw [← hmap] at hw_span
      rcases hw_span with ⟨u, hu, huw⟩
      exact (Subtype.ext huw) ▸ hu
    obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℝ (W.subtype ⁻¹' verts Q)
    rw [hspan_UQW] at hB_span
    let bas0 := Module.Basis.mk hB_indep (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span])
    have hB_fin : B.Finite := hfin_UQW.subset (hB_sub.trans fun w hw => Or.inl hw)
    haveI : Fintype B := hB_fin.fintype
    have hcardB : Fintype.card B = 3 := by rw [← hW_dim]; exact (Module.finrank_eq_card_basis bas0).symm
    let eqv : Fin 3 ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
    let bas3 : Module.Basis (Fin 3) ℝ W := bas0.reindex eqv.symm
    refine zero_mem_interior_of_basis_symm (by omega) (convex_convexHull ℝ UQW) bas3 (fun i => ?_)
    have hi_mem : bas3 i ∈ UQW := by
      have : bas3 i ∈ W.subtype ⁻¹' verts Q := by
        simp only [bas3, Module.Basis.reindex_apply, Equiv.symm_symm, bas0, Module.Basis.mk_apply]
        exact hB_sub (eqv i).2
      exact Or.inl this
    exact ⟨subset_convexHull ℝ UQW hi_mem, subset_convexHull ℝ UQW (hUQW_sym _ hi_mem)⟩
  -- Check P = convexHull ℝ ((W.subtype '' P_base) ∪ {a, -a})!
  have hP_bipy : P = convexHull ℝ ((W.subtype '' P_base) ∪ {a, -a}) := by
    have himg_eq : W.subtype '' P_base = convexHull ℝ UQ := by
      change W.subtype '' convexHull ℝ UQW = convexHull ℝ UQ
      rw [LinearMap.image_convexHull W.subtype]
      congr 1; exact Set.image_preimage_eq_iff.mpr fun x hx => ⟨⟨x, hUQ_sub_W hx⟩, rfl⟩
    have hvP_split : verts P = UQ ∪ {a, -a} := by
      rw [hvP_eq, hvF_eq, Set.image_insert_eq]
      ext x; simp only [UQ, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [himg_eq]
    apply Set.Subset.antisymm
    · rw [← convexHull_verts_eq hP, hvP_split]
      exact convexHull_mono (union_subset (subset_trans (subset_convexHull ℝ UQ) subset_union_left) subset_union_right)
    · rw [← convexHull_verts_eq hP, hvP_split]
      refine convexHull_min (union_subset (convexHull_mono subset_union_left)
        (subset_trans subset_union_right (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
  have hbipy := bipyramid_bounds ha_notW (by omega) hPbase_poly h0_Pbase hPbase_sym hP hP_bipy
  have hk3 := kalai_d3 hPbase_poly h0_Pbase hPbase_sym hW_dim
  have hf2_base : 6 ≤ fNum P_base 2 := by
    have hp := fNum_polar hPbase_poly h0_Pbase (k := 0) (by omega)
    rw [hW_dim] at hp; norm_num at hp
    rw [← hp, fNum_zero_eq_verts_ncard (polar_isPolytope hPbase_poly h0_Pbase)]
    have := two_mul_dim_le_verts_ncard (polar_isPolytope hPbase_poly h0_Pbase)
      (zero_mem_interior_polar hPbase_poly) (polar_symm hPbase_sym)
    omega
  have hf3_ge12 : 12 ≤ fNum P 3 := by
    have h2 := hbipy.2 (by omega); rw [hd] at h2; norm_num at h2; omega
  exact ⟨by omega, hf3_ge12, fun hf3_12 =>
    bipyramid_d4_f3_12_no_tetra ha_notW (by omega) hd hPbase_poly h0_Pbase hPbase_sym hP hP_bipy hf3_12⟩

/-- **Twisted Prism Case 2 (`f_2(F) = 6`)**: a cs 4-polytope with `f_0 = 10` having a 5-vertex facet
`F` with `f_2(F) = 6` has at least `14` distinct facets and `f_2(P) ≥ 30`, hence `s(P) ≥ 81`. -/
private lemma twisted_prism_f0_10_case6 {P F : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) (hf0 : fNum P 0 = 10)
    (hF : F ∈ nonemptyFacesE P) (hFdim : faceDim F = 3) (hF2 : fNumIn P F 2 = 6) :
    81 ≤ (nonemptyFacesE P).ncard ∧ 14 ≤ fNum P 3 := by
  classical
  have hFne : F ≠ P := fun h => by
    have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩; rw [← h, hFdim] at this; omega
  let negImg : Set E → Set E := fun G => (fun x => -x) '' G
  have hneg_inv : ∀ G, negImg (negImg G) = G := fun G => by dsimp [negImg]; rw [Set.image_image]; simp
  have hneg_inj : Function.Injective negImg := fun G₁ G₂ h => by
    have := congrArg negImg h; rwa [hneg_inv, hneg_inv] at this
  let RidgesF : Set (Set E) := {R ∈ nonemptyFacesE P | faceDim R = 2 ∧ R ⊆ F}
  -- For each R ∈ RidgesF, pick the unique facet nbr R ≠ F containing R (by card_facets_containing_ridge)!
  have hex_nbr : ∀ R ∈ RidgesF, ∃ G ∈ nonemptyFacesE P, faceDim G = 3 ∧ R ⊆ G ∧ G ≠ F := by
    intro R ⟨hR, hRdim, hRF⟩
    have h2 := card_facets_containing_ridge hP h0 (by omega) hR (by omega)
    rw [hd] at h2; norm_num at h2
    have hset_eq : {G ∈ nonemptyFacesE P | faceDim G = 3 ∧ R ⊆ G} =
        {x ∈ nonemptyFacesE P | faceDim x = 3} ∩ {x ∈ nonemptyFacesE P | R ⊆ x} := by
      ext G; simp only [mem_setOf_eq, mem_inter_iff]; tauto
    by_contra hnone; push Not at hnone
    have hsub : {G ∈ nonemptyFacesE P | faceDim G = 3 ∧ R ⊆ G} ⊆ {F} :=
      fun G ⟨hG, hGd, hRG⟩ => mem_singleton_iff.mpr (hnone G hG hGd hRG)
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton F)
    rw [hset_eq, h2, Set.ncard_singleton] at hle; omega
  let nbr : Set E → Set E := fun R => if h : R ∈ RidgesF then (hex_nbr R h).choose else ∅
  have hnbr_spec : ∀ R ∈ RidgesF, nbr R ∈ nonemptyFacesE P ∧ faceDim (nbr R) = 3 ∧ R ⊆ nbr R ∧ nbr R ≠ F :=
    fun R hR => by dsimp [nbr]; rw [dif_pos hR]; exact (hex_nbr R hR).choose_spec
  -- nbr is injective on RidgesF!
  have hnbr_inj : InjOn nbr RidgesF := by
    intro R₁ hR₁ R₂ hR₂ heq
    have hs1 := hnbr_spec R₁ hR₁
    have hs2 := hnbr_spec R₂ hR₂
    have hR₁_sub : R₁ ⊆ F ∩ nbr R₁ := subset_inter hR₁.2.2 hs1.2.2.1
    have hR₂_sub : R₂ ⊆ F ∩ nbr R₁ := subset_inter hR₂.2.2 (heq ▸ hs2.2.2.1)
    have hinter_face : F ∩ nbr R₁ ∈ nonemptyFacesE P :=
      inter_mem_nonemptyFacesE hF hs1.1 (hR₁.1.1.mono hR₁_sub)
    have hinter_neF : F ∩ nbr R₁ ≠ F := fun h => by
      have hFsub : F ⊆ nbr R₁ := Set.inter_eq_left.mp h
      have hlt_or : F = nbr R₁ := by
        by_contra hne
        have := faceDim_lt_of_ssubset hP hs1.1 hF (ssubset_iff_subset_ne.mpr ⟨hFsub, hne⟩)
        omega
      exact hs1.2.2.2 hlt_or.symm
    have hdim_int : faceDim (F ∩ nbr R₁) ≤ 2 := by
      have := faceDim_lt_of_ssubset hP hF hinter_face (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hinter_neF⟩)
      omega
    have hR1d : faceDim R₁ = 2 := hR₁.2.1
    have hR2d : faceDim R₂ = 2 := hR₂.2.1
    have h1 : R₁ = F ∩ nbr R₁ := by
      by_contra hne
      have := faceDim_lt_of_ssubset hP hinter_face hR₁.1 (ssubset_iff_subset_ne.mpr ⟨hR₁_sub, hne⟩)
      omega
    have h2 : R₂ = F ∩ nbr R₁ := by
      by_contra hne
      have := faceDim_lt_of_ssubset hP hinter_face hR₂.1 (ssubset_iff_subset_ne.mpr ⟨hR₂_sub, hne⟩)
      omega
    exact h1.trans h2.symm
  -- No nbr R equals F, -F, or -(nbr R')!
  let N1 : Set (Set E) := nbr '' RidgesF
  let N2 : Set (Set E) := negImg '' N1
  let Pair : Set (Set E) := {F, negImg F}
  have hdisj_PN1 : Disjoint Pair N1 := by
    rw [Set.disjoint_left]
    rintro G (rfl | h) ⟨R, hR, hRG⟩
    · exact (hnbr_spec R hR).2.2.2 hRG
    · rw [mem_singleton_iff.mp h] at hRG
      obtain ⟨x, hxR⟩ := hR.1.1
      have hxF : x ∈ F := hR.2.2 hxR
      have hxnF : x ∈ negImg F := hRG ▸ (hnbr_spec R hR).2.2.1 hxR
      exact Set.disjoint_left.mp (disjoint_neg_face hP h0 hF hFne) hxF hxnF
  have hdisj_PN2 : Disjoint Pair N2 := by
    rw [Set.disjoint_left]
    rintro G hGP ⟨H, hHN1, rfl⟩
    rcases hGP with h | h
    · exact Set.disjoint_left.mp hdisj_PN1 (Or.inr (mem_singleton_iff.mpr rfl))
        (by rw [← h, hneg_inv]; exact hHN1)
    · have hH : negImg H = negImg F := mem_singleton_iff.mp h
      have hHF : H = F := hneg_inj hH
      exact Set.disjoint_left.mp hdisj_PN1 (Or.inl rfl) (hHF ▸ hHN1)
  have hdisj_N1N2 : Disjoint N1 N2 := by
    rw [Set.disjoint_left]
    rintro G ⟨R₁, hR₁, rfl⟩ ⟨H, ⟨R₂, hR₂, rfl⟩, hGH⟩
    -- G = nbr R₁ = negImg (nbr R₂) contains R₁ ⊆ F AND negImg R₂ ⊆ negImg F!
    have hs1 := hnbr_spec R₁ hR₁
    have hs2 := hnbr_spec R₂ hR₂
    have hGneP : nbr R₁ ≠ P := fun h => by
      have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩; rw [← h, hs1.2.1] at this; omega
    have hsub1 : verts R₁ ⊆ verts (nbr R₁) := by
      rw [verts_of_face hR₁.1, verts_of_face hs1.1]; exact fun x ⟨hxP, hxR⟩ => ⟨hxP, hs1.2.2.1 hxR⟩
    have hnegR₂_face : negImg R₂ ∈ nonemptyFacesE P := neg_image_mem_nonemptyFacesE hsym hR₂.1
    have hsub2 : verts (negImg R₂) ⊆ verts (nbr R₁) := by
      rw [verts_of_face hnegR₂_face, verts_of_face hs1.1]
      intro x ⟨hxP, hxR⟩
      exact ⟨hxP, hGH ▸ Set.image_mono hs2.2.2.1 hxR⟩
    have hdisj_v : Disjoint (verts R₁) (verts (negImg R₂)) :=
      (disjoint_neg_face hP h0 hF hFne).mono
        (extremePoints_subset.trans hR₁.2.2)
        (extremePoints_subset.trans (Set.image_mono hR₂.2.2))
    have hc1 : 3 ≤ (verts R₁).ncard := by
      rw [← fNumIn_zero_eq_verts_ncard hP hR₁.1]
      obtain ⟨RW, hRW, h0RW, hcnt⟩ := fNumIn_eq_fNum_embed hP hR₁.1 0
      rw [hcnt 0, fNum_zero_eq_verts_ncard hRW]
      have hdimW : Module.finrank ℝ (vectorSpan ℝ R₁) = 2 := hR₁.2.1
      have := dim_add_one_le_verts_ncard hRW ⟨0, h0RW⟩ (by omega); omega
    have hc2 : 3 ≤ (verts (negImg R₂)).ncard := by
      rw [← fNumIn_zero_eq_verts_ncard hP hnegR₂_face]
      obtain ⟨RW, hRW, h0RW, hcnt⟩ := fNumIn_eq_fNum_embed hP hnegR₂_face 0
      rw [hcnt 0, fNum_zero_eq_verts_ncard hRW]
      have hdimW : Module.finrank ℝ (vectorSpan ℝ (negImg R₂)) = 2 := by
        change faceDim (negImg R₂) = 2; rw [neg_image_faceDim, hR₂.2.1]
      have := dim_add_one_le_verts_ncard hRW ⟨0, h0RW⟩ (by omega); omega
    have hG_ge6 : 6 ≤ (verts (nbr R₁)).ncard := by
      have hfinG := verts_finite (face_isPolytope hP hs1.1)
      have hle := Set.ncard_le_ncard (union_subset hsub1 hsub2) hfinG
      rw [Set.ncard_union_eq hdisj_v (verts_finite (face_isPolytope hP hR₁.1))
        (verts_finite (face_isPolytope hP hnegR₂_face))] at hle
      omega
    -- Contradiction: verts (nbr R₁) and -(verts (nbr R₁)) are disjoint subsets of verts P (size 10)!
    have h1 : verts (nbr R₁) ⊆ verts P := by rw [verts_of_face hs1.1]; exact Set.inter_subset_left
    have h2 : (fun x => -x) '' verts (nbr R₁) ⊆ verts P := by
      rintro _ ⟨x, hx, rfl⟩; exact neg_mem_verts_of_symm hsym (h1 hx)
    have hdv := (disjoint_neg_face hP h0 hs1.1 hGneP).mono (extremePoints_subset (𝕜 := ℝ)) (Set.image_mono (extremePoints_subset (𝕜 := ℝ)))
    have hfinG := verts_finite (face_isPolytope hP hs1.1)
    have hleP := Set.ncard_le_ncard (union_subset h1 h2) (verts_finite hP)
    rw [Set.ncard_union_eq hdv hfinG (hfinG.image _),
      Set.ncard_image_of_injective _ neg_injective, ← fNum_zero_eq_verts_ncard hP, hf0] at hleP
    change (verts (nbr R₁)).ncard + (verts (nbr R₁)).ncard ≤ 10 at hleP
    omega
  -- Count facets ≥ 2 + 6 + 6 = 14!
  have hFac_sub : Pair ∪ N1 ∪ N2 ⊆ {G ∈ nonemptyFacesE P | faceDim G = 3} := by
    rintro G ((h | ⟨R, hR, rfl⟩) | ⟨H, ⟨R, hR, rfl⟩, rfl⟩)
    · rcases h with rfl | h
      · exact ⟨hF, hFdim⟩
      · rw [mem_singleton_iff.mp h]
        exact ⟨neg_image_mem_nonemptyFacesE hsym hF, by rw [neg_image_faceDim, hFdim]⟩
    · exact ⟨(hnbr_spec R hR).1, (hnbr_spec R hR).2.1⟩
    · exact ⟨neg_image_mem_nonemptyFacesE hsym (hnbr_spec R hR).1,
        by rw [neg_image_faceDim, (hnbr_spec R hR).2.1]⟩
  have hfinF3 : ({G ∈ nonemptyFacesE P | faceDim G = 3}).Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
  have hfinR : RidgesF.Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
  have hN1_card : N1.ncard = 6 := by
    rw [Set.ncard_image_of_injOn hnbr_inj]; exact hF2
  have hN2_card : N2.ncard = 6 := by
    rw [Set.ncard_image_of_injective _ hneg_inj, hN1_card]
  have hPair_card : Pair.ncard = 2 :=
    Set.ncard_pair (Ne.symm (neg_face_ne_self hP h0 hF hFne))
  have hf3_ge14 : 14 ≤ fNum P 3 := by
    have hle := Set.ncard_le_ncard hFac_sub hfinF3
    rw [Set.ncard_union_eq (Disjoint.union_left hdisj_PN2 hdisj_N1N2)
      ((Set.toFinite Pair).union (hfinR.image _)) ((hfinR.image _).image _),
      Set.ncard_union_eq hdisj_PN1 (Set.toFinite Pair) (hfinR.image _),
      hPair_card, hN1_card, hN2_card] at hle
    exact hle
  -- Now 2 * f_2(P) = ∑_{G facet} fNumIn P G 2 ≥ 6 + 6 + 4 * (f_3(P) - 2) ≥ 60, so f_2 ≥ 30, s(P) ≥ 81!
  have hsum := two_mul_ridge_eq_sum_facets hP h0 (by omega)
  rw [hd] at hsum; norm_num at hsum
  let Fac3 := (nonemptyFacesE_finite hP).toFinset.filter (fun G => faceDim G = 3)
  have hFac3_card : Fac3.card = fNum P 3 := by
    unfold fNum; rw [Set.ncard_eq_toFinset_card _ hfinF3]
    congr 1; ext G; simp only [Fac3, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
  have hF_mem : F ∈ Fac3 := Finset.mem_filter.mpr ⟨(nonemptyFacesE_finite hP).mem_toFinset.mpr hF, hFdim⟩
  have hnF_mem : negImg F ∈ Fac3 := Finset.mem_filter.mpr
    ⟨(nonemptyFacesE_finite hP).mem_toFinset.mpr (neg_image_mem_nonemptyFacesE hsym hF),
      by rw [neg_image_faceDim, hFdim]⟩
  have hnF_f2 : fNumIn P (negImg F) 2 = 6 := by
    have hbij : BijOn negImg {R ∈ nonemptyFacesE P | faceDim R = 2 ∧ R ⊆ F}
        {R ∈ nonemptyFacesE P | faceDim R = 2 ∧ R ⊆ negImg F} := by
      refine ⟨fun R ⟨hR, hRd, hRF⟩ => ⟨neg_image_mem_nonemptyFacesE hsym hR,
          by rw [neg_image_faceDim, hRd], Set.image_mono hRF⟩,
        fun _ _ _ _ h => hneg_inj h,
        fun R ⟨hR, hRd, hRF⟩ => ⟨negImg R, ⟨neg_image_mem_nonemptyFacesE hsym hR,
          by rw [neg_image_faceDim, hRd], by rw [← hneg_inv F]; exact Set.image_mono hRF⟩, hneg_inv R⟩⟩
    unfold fNumIn; rw [← hbij.ncard_eq]; exact hF2
  have hge4_all : ∀ G ∈ Fac3, 4 ≤ fNumIn P G 2 := fun G hG => by
    have hG' := Finset.mem_filter.mp hG
    have hGf := (nonemptyFacesE_finite hP).mem_toFinset.mp hG'.1
    obtain ⟨GW, hGW, h0GW, hcnt⟩ := fNumIn_eq_fNum_embed hP hGf 2
    rw [hcnt 2]; exact (poly3_inequalities hGW h0GW hG'.2).2.2.2.1
  have hsum_ge : 4 * Fac3.card + 4 ≤ ∑ G ∈ Fac3, fNumIn P G 2 := by
    have hpair_sub : ({F, negImg F} : Finset (Set E)) ⊆ Fac3 := by
      intro G hG; simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl; exact hF_mem; exact hnF_mem
    have hsplit := (Finset.sum_sdiff hpair_sub (f := fun G => fNumIn P G 2)).symm
    have hsum_pair : ∑ G ∈ ({F, negImg F} : Finset (Set E)), fNumIn P G 2 = 12 := by
      rw [Finset.sum_pair (Ne.symm (neg_face_ne_self hP h0 hF hFne)), hF2, hnF_f2]
    have hsum_rest : 4 * (Fac3 \ {F, negImg F}).card ≤ ∑ G ∈ Fac3 \ {F, negImg F}, fNumIn P G 2 := by
      calc 4 * (Fac3 \ {F, negImg F}).card = ∑ _G ∈ Fac3 \ {F, negImg F}, 4 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ G ∈ Fac3 \ {F, negImg F}, fNumIn P G 2 :=
            Finset.sum_le_sum fun G hG => hge4_all G (Finset.mem_sdiff.mp hG).1
    have hcard_rest : (Fac3 \ {F, negImg F}).card + 2 = Fac3.card := by
      have := Finset.card_sdiff_add_card_eq_card hpair_sub
      rw [Finset.card_pair (Ne.symm (neg_face_ne_self hP h0 hF hFne))] at this; exact this
    omega
  have hf2_ge30 : 30 ≤ fNum P 2 := by
    change 2 * fNum P 2 = ∑ G ∈ Fac3, fNumIn P G 2 at hsum; omega
  have heul := euler_d4 hP ⟨0, h0⟩ hd
  have htot := ncard_nonemptyFacesE_eq_one_add_sum hP ⟨0, h0⟩
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
  exact ⟨by omega, by omega⟩

/-- **Twisted Prism Dichotomy**: if a cs 4-polytope `P` has `f_0(P) = 10` and a facet `F` with
at least `5` vertices, then `81 ≤ (nonemptyFacesE P).ncard` and `12 ≤ fNum P 3`. -/
lemma twisted_prism_f0_10 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) (hf0 : fNum P 0 = 10)
    {F : Set E} (hF : F ∈ nonemptyFacesE P) (hFdim : faceDim F = 3) (hF5 : 5 ≤ fNumIn P F 0) :
    81 ≤ (nonemptyFacesE P).ncard ∧ 12 ≤ fNum P 3 ∧
      (fNum P 3 = 12 → ∀ T ∈ nonemptyFacesE P, faceDim T = 3 → 5 ≤ fNumIn P T 0) := by
  have hFne : F ≠ P := fun h => by
    have := faceDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩; rw [← h, hFdim] at this; omega
  -- fNumIn P F 0 ≤ 5 (since verts F and -verts F are disjoint subsets of verts P of size 10!)
  have hF0_eq5 : fNumIn P F 0 = 5 := by
    have h1 : verts F ⊆ verts P := by rw [verts_of_face hF]; exact Set.inter_subset_left
    have h2 : (fun x => -x) '' verts F ⊆ verts P := by
      rintro _ ⟨x, hx, rfl⟩; exact neg_mem_verts_of_symm hsym (h1 hx)
    have hdisj := (disjoint_neg_face hP h0 hF hFne).mono (extremePoints_subset (𝕜 := ℝ)) (Set.image_mono (extremePoints_subset (𝕜 := ℝ)))
    have hfinF := verts_finite (face_isPolytope hP hF)
    have hle := Set.ncard_le_ncard (union_subset h1 h2) (verts_finite hP)
    rw [Set.ncard_union_eq hdisj hfinF (hfinF.image _), Set.ncard_image_of_injective _ neg_injective,
      ← fNumIn_zero_eq_verts_ncard hP hF, ← fNum_zero_eq_verts_ncard hP, hf0] at hle
    omega
  -- By euler_d3 + poly3_inequalities on F: fNumIn P F 2 ∈ {5, 6}!
  obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP hF 0
  have hdimW : Module.finrank ℝ (vectorSpan ℝ F) = 3 := hFdim
  have heul := euler_d3 hFW ⟨0, h0FW⟩ hdimW
  have hineq := poly3_inequalities hFW h0FW hdimW
  have hFW0 : fNum FW 0 = 5 := by rw [← hcnt 0, hF0_eq5]
  have hFW2_range : fNumIn P F 2 = 5 ∨ fNumIn P F 2 = 6 := by
    rw [hcnt 2]; omega
  rcases hFW2_range with h5 | h6
  · exact twisted_prism_f0_10_case5 hP h0 hsym hd hf0 hF hFdim hF0_eq5 h5
  · have h6res := twisted_prism_f0_10_case6 hP h0 hsym hd hf0 hF hFdim h6
    exact ⟨h6res.1, by omega, fun h12 => by omega⟩

/-- Helper: in a 4-polytope, if every facet has `f_2(F) = 4`, then `f_2(P) = 2 * f_3(P)`. -/
private lemma f2_eq_two_f3_of_all_tetra {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : Module.finrank ℝ E = 4)
    (hall4 : ∀ F ∈ nonemptyFacesE P, faceDim F = 3 → fNumIn P F 2 = 4) :
    fNum P 2 = 2 * fNum P 3 := by
  have hsum := two_mul_ridge_eq_sum_facets hP h0 (by omega)
  rw [hd] at hsum; norm_num at hsum
  let Fac3 := (nonemptyFacesE_finite hP).toFinset.filter (fun F => faceDim F = 3)
  have hFac3_card : Fac3.card = fNum P 3 := by
    have hf : ({F ∈ nonemptyFacesE P | faceDim F = 3}).Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
    unfold fNum; rw [Set.ncard_eq_toFinset_card _ hf]
    congr 1; ext F; simp only [Fac3, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
  have heq4 : ∑ F ∈ Fac3, fNumIn P F 2 = 4 * Fac3.card := by
    rw [Finset.sum_congr rfl (fun F hF => by
      have hF' := Finset.mem_filter.mp hF
      exact hall4 F ((nonemptyFacesE_finite hP).mem_toFinset.mp hF'.1) hF'.2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * fNum P 2 = ∑ F ∈ Fac3, fNumIn P F 2 at hsum
  omega

/-- Helper: in a 4-polytope, if `2 * f_1(P) < 5 * f_0(P)`, there exists a vertex of degree `4`. -/
private lemma exists_deg4_vertex {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : Module.finrank ℝ E = 4) (hsmall : 2 * fNum P 1 < 5 * fNum P 0) :
    ∃ v ∈ verts P, vertDeg P v = 4 := by
  have hhand := two_mul_f1_eq_sum_vertDeg hP
  have hfinV := verts_finite hP
  have hcardV : hfinV.toFinset.card = fNum P 0 := by
    rw [fNum_zero_eq_verts_ncard hP, Set.ncard_eq_toFinset_card _ hfinV]
  by_contra hnone; push Not at hnone
  have hge5 : ∑ _v ∈ hfinV.toFinset, 5 ≤ ∑ v ∈ hfinV.toFinset, vertDeg P v := by
    apply Finset.sum_le_sum; intro v hv
    have hvP := hfinV.mem_toFinset.mp hv
    have hge4 := dim_le_vertDeg hP h0 (by omega) hvP
    have hne4 := hnone v hvP
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm, hcardV, ← hhand] at hge5
  omega

/-- **No cs 4-polytope has `(f_0, f_3) = (10, 10)`!** -/
lemma no_cs4_10_10 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4)
    (hf0 : fNum P 0 = 10) (hf3 : fNum P 3 = 10) : False := by
  by_cases hex5 : ∃ F ∈ nonemptyFacesE P, faceDim F = 3 ∧ 5 ≤ fNumIn P F 0
  · obtain ⟨F, hF, hFd, hF5⟩ := hex5
    have h12 := (twisted_prism_f0_10 hP h0 hsym hd hf0 hF hFd hF5).2.1
    omega
  · push Not at hex5
    have hall4 : ∀ F ∈ nonemptyFacesE P, faceDim F = 3 → fNumIn P F 2 = 4 := fun F hF hFd => by
      obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP hF 0
      have hdimW : Module.finrank ℝ (vectorSpan ℝ F) = 3 := hFd
      have hineq := poly3_inequalities hFW h0FW hdimW
      have h0le4 : fNum FW 0 ≤ 4 := by have := hex5 F hF hFd; rw [hcnt 0] at this; omega
      have h0eq4 : fNum FW 0 = 4 := by omega
      have hPolW := polar_isPolytope hFW h0FW
      have h0PolW := zero_mem_interior_polar hFW
      have hp0 := fNum_polar hFW h0FW (k := 0) (by omega)
      have hp2 := fNum_polar hFW h0FW (k := 2) (by omega)
      rw [hdimW] at hp0 hp2; norm_num at hp0 hp2
      have h2eq4 : fNum FW 2 = 4 := by
        rw [← hp0]
        exact (poly3_inequalities hPolW h0PolW hdimW).2.2.2.2.2 (by rw [hp2, h0eq4])
      rw [hcnt 2]; exact h2eq4
    have hf2 : fNum P 2 = 20 := by rw [f2_eq_two_f3_of_all_tetra hP h0 hd hall4, hf3]
    have hf1 : fNum P 1 = 20 := by have := euler_d4 hP ⟨0, h0⟩ hd; omega
    obtain ⟨v, hv, hdeg⟩ := exists_deg4_vertex hP h0 hd (by omega)
    obtain ⟨P', k, hP', h0P', hsymP', hf0', hk4, hf3', _, _⟩ :=
      peel_deg4_vertex hP h0 hsym hd (by omega) hv hdeg
    have hf3_P' : fNum P' 3 = 16 := by
      have hcr := (crosspolytope_bounds hP' h0P' hsymP' (by omega)).2 (by omega)
      rw [hd] at hcr; norm_num at hcr; exact hcr
    omega

/-- **Case `f_0(P) = 10, f_3(P) ≤ 14`**: every such cs 4-polytope has `s(P) ≥ 81`,
and if `f_3(P) = 12` then every facet of `P` has at least `5` vertices! -/
lemma cs4_f0_10 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4)
    (hf0 : fNum P 0 = 10) (hf3 : fNum P 3 ≤ 14) :
    81 ≤ (nonemptyFacesE P).ncard ∧
      (fNum P 3 = 12 → ∀ T ∈ nonemptyFacesE P, faceDim T = 3 → 5 ≤ fNumIn P T 0) := by
  by_cases hex5 : ∃ F ∈ nonemptyFacesE P, faceDim F = 3 ∧ 5 ≤ fNumIn P F 0
  · obtain ⟨F, hF, hFd, hF5⟩ := hex5
    have htp := twisted_prism_f0_10 hP h0 hsym hd hf0 hF hFd hF5
    exact ⟨htp.1, htp.2.2⟩
  · exfalso
    push Not at hex5
    have hall4 : ∀ F ∈ nonemptyFacesE P, faceDim F = 3 → fNumIn P F 2 = 4 := fun F hF hFd => by
      obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP hF 0
      have hdimW : Module.finrank ℝ (vectorSpan ℝ F) = 3 := hFd
      have hineq := poly3_inequalities hFW h0FW hdimW
      have h0le4 : fNum FW 0 ≤ 4 := by have := hex5 F hF hFd; rw [hcnt 0] at this; omega
      have h0eq4 : fNum FW 0 = 4 := by omega
      have hPolW := polar_isPolytope hFW h0FW
      have h0PolW := zero_mem_interior_polar hFW
      have hp0 := fNum_polar hFW h0FW (k := 0) (by omega)
      have hp2 := fNum_polar hFW h0FW (k := 2) (by omega)
      rw [hdimW] at hp0 hp2; norm_num at hp0 hp2
      rw [hcnt 2, ← hp0]
      exact (poly3_inequalities hPolW h0PolW hdimW).2.2.2.2.2 (by rw [hp2, h0eq4])
    have hf2 : fNum P 2 = 2 * fNum P 3 := f2_eq_two_f3_of_all_tetra hP h0 hd hall4
    have hf1 : fNum P 1 = 10 + fNum P 3 := by have := euler_d4 hP ⟨0, h0⟩ hd; omega
    obtain ⟨v, hv, hdeg⟩ := exists_deg4_vertex hP h0 hd (by omega)
    obtain ⟨P', k, hP', h0P', hsymP', hf0', _, hf3', h2k, _⟩ :=
      peel_deg4_vertex hP h0 hsym hd (by omega) hv hdeg
    have hk0 : k = 0 := by
      have hempty : {F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2} = ∅ := by
        ext F; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hF, hFd, h5⟩; linarith [hall4 F hF hFd]
      rw [hempty, Set.ncard_empty] at h2k; omega
    have hf3_P' : fNum P' 3 = 16 := by
      have hcr := (crosspolytope_bounds hP' h0P' hsymP' (by omega)).2 (by omega)
      rw [hd] at hcr; norm_num at hcr; exact hcr
    omega

/-- **Case `(f_0, f_3) = (12, 12)`**: every such cs 4-polytope has `s(P) ≥ 81`! -/
lemma cs4_12_12 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4)
    (hf0 : fNum P 0 = 12) (hf3 : fNum P 3 = 12) :
    81 ≤ (nonemptyFacesE P).ncard := by
  have heul := euler_d4 hP ⟨0, h0⟩ hd
  have htot := ncard_nonemptyFacesE_eq_one_add_sum hP ⟨0, h0⟩
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
  by_contra hlt81; push Not at hlt81
  -- Since f_0 = f_3 = 12 and 1 + 2*(12 + f_2) < 81, we have f_1 = f_2 ≤ 27, so 2*f_1 ≤ 54 < 60!
  obtain ⟨v, hv, hdeg⟩ := exists_deg4_vertex hP h0 hd (by omega)
  obtain ⟨P', k, hP', h0P', hsymP', hf0', hk4, hf3', h2k, ⟨T, hT, hTdim, hT4⟩⟩ :=
    peel_deg4_vertex hP h0 hsym hd (by omega) hv hdeg
  -- f_0(P') = 10, f_3(P') = 6 + 2k, and k ∈ {0, 1, 2, 3, 4}:
  have hf3_P'_ge8 : 8 ≤ fNum P' 3 := by
    have hp := fNum_polar hP' h0P' (k := 0) (by omega); rw [hd] at hp; norm_num at hp
    rw [← hp, fNum_zero_eq_verts_ncard (polar_isPolytope hP' h0P')]
    have := two_mul_dim_le_verts_ncard (polar_isPolytope hP' h0P') (zero_mem_interior_polar hP') (polar_symm hsymP')
    omega
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- k = 1: f_3(P') = 8 ⇒ (P')° is a 4-crosspolytope ⇒ f_0(P') = 16 ≠ 10!
    have hPol' := polar_isPolytope hP' h0P'
    have h0Pol' := zero_mem_interior_polar hP'
    have hp0 := fNum_polar hP' h0P' (k := 0) (by omega)
    have hp3 := fNum_polar hP' h0P' (k := 3) (by omega)
    rw [hd] at hp0 hp3; norm_num at hp0 hp3
    have hcr := (crosspolytope_bounds hPol' h0Pol' (polar_symm hsymP') (by omega)).2 (by omega)
    rw [hd] at hcr; norm_num at hcr; omega
  · -- k = 2: (f_0(P'), f_3(P')) = (10, 10), contradicts no_cs4_10_10!
    exact no_cs4_10_10 hP' h0P' hsymP' hd (by omega) (by omega)
  · -- k = 3: (f_0(P'), f_3(P')) = (10, 12), so cs4_f0_10 says EVERY facet of P' has ≥ 5 vertices, contradicting T!
    have hno4 := (cs4_f0_10 hP' h0P' hsymP' hd (by omega) (by omega)).2 (by omega) T hT hTdim
    omega
  · -- k = 4: at least 8 facets of P have f_2(F) ≥ 5, so 2 * f_2(P) ≥ 5*8 + 4*4 = 56 ⇒ f_2(P) ≥ 28!
    have hsum := two_mul_ridge_eq_sum_facets hP h0 (by omega)
    rw [hd] at hsum; norm_num at hsum
    let Fac3 := (nonemptyFacesE_finite hP).toFinset.filter (fun F => faceDim F = 3)
    let Big := Fac3.filter (fun F => 5 ≤ fNumIn P F 2)
    have hFac3_card : Fac3.card = 12 := by
      have hf : ({F ∈ nonemptyFacesE P | faceDim F = 3}).Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
      rw [← hf3]; unfold fNum; rw [Set.ncard_eq_toFinset_card _ hf]
      congr 1; ext F; simp only [Fac3, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
    have hBig_card : 8 ≤ Big.card := by
      have hf : ({F ∈ nonemptyFacesE P | faceDim F = 3 ∧ 5 ≤ fNumIn P F 2}).Finite :=
        (nonemptyFacesE_finite hP).subset fun _ h => h.1
      rw [Set.ncard_eq_toFinset_card _ hf] at h2k
      have heq : hf.toFinset = Big := by
        ext F; simp only [Big, Fac3, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq, and_assoc]
      rw [heq] at h2k; omega
    have hge4 : ∀ F ∈ Fac3, 4 ≤ fNumIn P F 2 := fun F hF => by
      have hF' := Finset.mem_filter.mp hF
      obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP ((nonemptyFacesE_finite hP).mem_toFinset.mp hF'.1) 2
      rw [hcnt 2]; exact (poly3_inequalities hFW h0FW hF'.2).2.2.2.1
    have hsplit : ∑ F ∈ Fac3, fNumIn P F 2 = ∑ F ∈ Fac3 \ Big, fNumIn P F 2 + ∑ F ∈ Big, fNumIn P F 2 :=
      (Finset.sum_sdiff (Finset.filter_subset (fun F => 5 ≤ fNumIn P F 2) Fac3) (f := fun F => fNumIn P F 2)).symm
    have hsum_big : 5 * Big.card ≤ ∑ F ∈ Big, fNumIn P F 2 := by
      calc 5 * Big.card = ∑ _F ∈ Big, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ F ∈ Big, fNumIn P F 2 := Finset.sum_le_sum fun F hF => (Finset.mem_filter.mp hF).2
    have hsum_rest : 4 * (Fac3 \ Big).card ≤ ∑ F ∈ Fac3 \ Big, fNumIn P F 2 := by
      calc 4 * (Fac3 \ Big).card = ∑ _F ∈ Fac3 \ Big, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ F ∈ Fac3 \ Big, fNumIn P F 2 := Finset.sum_le_sum fun F hF => hge4 F (Finset.mem_sdiff.mp hF).1
    have hcard_split : (Fac3 \ Big).card + Big.card = Fac3.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun F => 5 ≤ fNumIn P F 2) Fac3)
    change 2 * fNum P 2 = ∑ F ∈ Fac3, fNumIn P F 2 at hsum
    omega

/-- Helper: in any 4-polytope `P`, `2 * f_3(P) ≤ f_2(P)` (each facet has `≥ 4` 2-faces). -/
private lemma two_mul_f3_le_f2 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hd : Module.finrank ℝ E = 4) :
    2 * fNum P 3 ≤ fNum P 2 := by
  have hsum := two_mul_ridge_eq_sum_facets hP h0 (by omega)
  rw [hd] at hsum; norm_num at hsum
  let Fac3 := (nonemptyFacesE_finite hP).toFinset.filter (fun F => faceDim F = 3)
  have hFac3_card : Fac3.card = fNum P 3 := by
    have hf : ({F ∈ nonemptyFacesE P | faceDim F = 3}).Finite := (nonemptyFacesE_finite hP).subset fun _ h => h.1
    unfold fNum; rw [Set.ncard_eq_toFinset_card _ hf]
    congr 1; ext F; simp only [Fac3, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
  have hge4 : 4 * Fac3.card ≤ ∑ F ∈ Fac3, fNumIn P F 2 := by
    calc 4 * Fac3.card = ∑ _F ∈ Fac3, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ F ∈ Fac3, fNumIn P F 2 := Finset.sum_le_sum fun F hF => by
          have hF' := Finset.mem_filter.mp hF
          obtain ⟨FW, hFW, h0FW, hcnt⟩ := fNumIn_eq_fNum_embed hP ((nonemptyFacesE_finite hP).mem_toFinset.mp hF'.1) 2
          rw [hcnt 2]; exact (poly3_inequalities hFW h0FW hF'.2).2.2.2.1
  change 2 * fNum P 2 = ∑ F ∈ Fac3, fNumIn P F 2 at hsum
  omega

/-- **Kalai's Theorem in `d = 4`** (Sanyal–Werner–Ziegler 2009, elementary rigidity-free proof):
every origin-symmetric 4-polytope has at least `81 = 3^4` nonempty faces! -/
theorem kalai_d4 {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) (hd : Module.finrank ℝ E = 4) :
    81 ≤ (nonemptyFacesE P).ncard := by
  -- Helper proving the result under the WLOG assumption f_0(P) ≤ f_3(P)
  have hWLOG : ∀ {Q : Set E}, IsPolytope Q → (0 : E) ∈ interior Q → (∀ x ∈ Q, -x ∈ Q) →
      fNum Q 0 ≤ fNum Q 3 → 81 ≤ (nonemptyFacesE Q).ncard := by
    intro Q hQ h0Q hsymQ hle03
    have hf0_ge8 : 8 ≤ fNum Q 0 := by
      rw [fNum_zero_eq_verts_ncard hQ]
      have := two_mul_dim_le_verts_ncard hQ h0Q hsymQ; omega
    have hev0 := even_fNum hQ h0Q hsymQ (by omega : 0 < Module.finrank ℝ E)
    have hev3 := even_fNum hQ h0Q hsymQ (by omega : 3 < Module.finrank ℝ E)
    rcases hev0 with ⟨a, ha⟩
    rcases hev3 with ⟨b, hb⟩
    by_cases h8 : fNum Q 0 = 8
    · have hcr := (crosspolytope_bounds hQ h0Q hsymQ (by omega)).1
      rw [hd] at hcr; norm_num at hcr; exact hcr
    · by_cases h10 : fNum Q 0 = 10
      · by_cases hf3_14 : fNum Q 3 ≤ 14
        · exact (cs4_f0_10 hQ h0Q hsymQ hd h10 hf3_14).1
        · -- f_0 = 10, f_3 ≥ 16 ⇒ f_2 ≥ 2 * f_3 ≥ 32 ⇒ s(Q) = 1 + 2*(f_0 + f_2) ≥ 85 ≥ 81!
          have hf2 := two_mul_f3_le_f2 hQ h0Q hd
          have heul := euler_d4 hQ ⟨0, h0Q⟩ hd
          have htot := ncard_nonemptyFacesE_eq_one_add_sum hQ ⟨0, h0Q⟩
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
          omega
      · -- f_0 ≥ 12 and f_3 ≥ f_0 ≥ 12!
        by_cases h12 : fNum Q 0 = 12 ∧ fNum Q 3 = 12
        · exact cs4_12_12 hQ h0Q hsymQ hd h12.1 h12.2
        · -- f_0 ≥ 12 and f_3 ≥ 14 (since both even and f_0 ≤ f_3) ⇒ f_0 + 2 * f_3 ≥ 40 ⇒ s(Q) ≥ 81!
          have hf2 := two_mul_f3_le_f2 hQ h0Q hd
          have heul := euler_d4 hQ ⟨0, h0Q⟩ hd
          have htot := ncard_nonemptyFacesE_eq_one_add_sum hQ ⟨0, h0Q⟩
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
          omega
  by_cases hle : fNum P 0 ≤ fNum P 3
  · exact hWLOG hP h0 hsym hle
  · rw [← ncard_nonemptyFacesE_polar hP h0]
    have hp0 := fNum_polar hP h0 (k := 0) (by omega)
    have hp3 := fNum_polar hP h0 (k := 3) (by omega)
    rw [hd] at hp0 hp3; norm_num at hp0 hp3
    exact hWLOG (polar_isPolytope hP h0) (zero_mem_interior_polar hP) (polar_symm hsym) (by omega)

end Section5_Dim4AndMain

end OMA.Kalai3d

/-- **Main Solution**: Kalai's `3^d` Conjecture holds for all origin-symmetric `d`-polytopes
in dimensions `2 ≤ d ≤ 4` (`wpc-kalai-3d-conjecture.R1.H1`). -/
theorem OMA.solution : OMA.R_wpc_kalai_3d_conjecture_R1.H1 := by
  intro d hd2 hd4 S hint hsym _hfin
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hP : OMA.Kalai3d.IsPolytope P := ⟨S, rfl⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
    OMA.Kalai3d.zero_mem_interior_of_symm (OMA.Kalai3d.isPolytope_convex hP) hint hsym
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact OMA.Kalai3d.kalai_d2 hP h0 hsym hdim
  · exact OMA.Kalai3d.kalai_d3 hP h0 hsym hdim
  · exact OMA.Kalai3d.kalai_d4 hP h0 hsym hdim




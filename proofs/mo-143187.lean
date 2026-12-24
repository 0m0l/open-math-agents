import OMAStatements.S_mo_143187
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Disproof of MathOverflow Question 143187

We construct a closed, connected, topological polyhedral 3-manifold `rdGluing` glued from `24`
copies of the compact convex rhombic dodecahedron `D` in `R^3` (indexed by the 24-element group
`Bool x Bool x Bool x ZMod 3`) along smooth linear involutions of their `12` rhombic codimension-1
faces, such that no two faces of one polyhedron are glued together and any two polyhedra share at
most one face, yet `rdGluing` admits no Euclidean polyhedral realization.

* **Face pairings and smooth twist maps.** Each of the `12` rhombic facets `F_f` of `D` alternates
  between two degree-4 vertices (`Q`-type, `(+-2, 0, 0)` and permutations) and two degree-3
  vertices (`T`-type, `(+-1, +-1, +-1)`). The invertible linear involution `glueMap f` fixes the
  outward normal `nrm f` and swaps the two orthogonal half-diagonals `d1 f` and `d2 f`, mapping
  `F_f` smoothly onto itself while swapping each `Q`-vertex with an adjacent `T`-vertex.
* **Manifold property.** Every interior point has a standard open neighborhood inside a single
  cell; every facet-interior point has a two-cell collar chart; every edge-interior point lies in a
  4-cell cycle of distinct cells with trivial monodromy and has a four-quadrant chart; and every
  vertex belongs to a 14-element vertex class projecting bijectively onto the 14 vertices of `D`,
  whose 14 corner cones assemble via explicit invertible half-integer linear maps `cornerL k` onto
  the 14 central pyramids of a solid cuboctahedron (giving an open neighborhood of the origin in
  `R^3`). The equivalence relation is a finite union of closed sets, so the compact quotient is
  Hausdorff and second-countable.
* **Obstruction to Euclidean realization.** In any Euclidean realization `E`, each of the 24 cells
  is a compact convex 3-polyhedron with 12 strictly convex planar quadrilateral facets, whose
  interior face angles sum to `2 * pi` per facet. Because each isometric gluing swaps the two
  `Q`-corners of `F_f` with the two `T`-corners of its partner facet, the sum of all `24 * 12 * 2`
  interior face angles at `Q`-corners equals half the total angle sum of all `288` facets, namely
  `288 * pi`. On the other hand, slicing each of the `24 * 6 = 144` strictly exposed degree-4
  `Q`-vertices by a strict supporting plane and applying the strict triangle inequality for angles
  shows that the four face angles meeting at each `Q`-vertex sum to strictly less than `2 * pi`,
  giving a total strictly less than `144 * (2 * pi) = 288 * pi`, a contradiction.
-/

namespace OMA.P_mo_143187

noncomputable section

open OMA.S_mo_143187 Set
open scoped RealInnerProductSpace

/-! ### Coordinate helpers on `Euclid3` -/

noncomputable def vec3 (a b c : ℝ) : Euclid3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

lemma vec3_ofLp_zero (a b c : ℝ) : (vec3 a b c).ofLp 0 = a := rfl
lemma vec3_ofLp_one (a b c : ℝ) : (vec3 a b c).ofLp 1 = b := rfl
lemma vec3_ofLp_two (a b c : ℝ) : (vec3 a b c).ofLp 2 = c := rfl

lemma euclid3_ext {x y : Euclid3}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) (h2 : x.ofLp 2 = y.ofLp 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma ofLp_add (x y : Euclid3) (i : Fin 3) : (x + y).ofLp i = x.ofLp i + y.ofLp i := rfl
lemma ofLp_sub (x y : Euclid3) (i : Fin 3) : (x - y).ofLp i = x.ofLp i - y.ofLp i := rfl
lemma ofLp_smul (r : ℝ) (x : Euclid3) (i : Fin 3) : (r • x).ofLp i = r * x.ofLp i := rfl
lemma ofLp_zero (i : Fin 3) : (0 : Euclid3).ofLp i = 0 := rfl

lemma inner_expand (x y : Euclid3) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Fin.isValue]; ring

lemma inner_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪vec3 a₀ a₁ a₂, vec3 b₀ b₁ b₂⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [inner_expand]; rfl

noncomputable def coordCLM (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

lemma coordCLM_apply (i : Fin 3) (x : Euclid3) : coordCLM i x = x.ofLp i := rfl

noncomputable def vec3CLM (f₀ f₁ f₂ : Euclid3 →L[ℝ] ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => f₀
      | ⟨1, _⟩ => f₁
      | ⟨2, _⟩ => f₂)

lemma vec3CLM_apply (f₀ f₁ f₂ : Euclid3 →L[ℝ] ℝ) (x : Euclid3) :
    vec3CLM f₀ f₁ f₂ x = vec3 (f₀ x) (f₁ x) (f₂ x) := by
  apply euclid3_ext <;> rfl

noncomputable def mat3CLM (r₀ r₁ r₂ : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  vec3CLM (innerSL ℝ r₀) (innerSL ℝ r₁) (innerSL ℝ r₂)

lemma mat3CLM_apply (r₀ r₁ r₂ x : Euclid3) :
    mat3CLM r₀ r₁ r₂ x = vec3 ⟪x, r₀⟫ ⟪x, r₁⟫ ⟪x, r₂⟫ := by
  rw [mat3CLM, vec3CLM_apply]
  simp only [innerSL_apply_apply, real_inner_comm]

/-! ### Section 1: The rhombic dodecahedron `D` and its 12 smooth twist involutions -/

/-- The 14 vertices of the rhombic dodecahedron `D`: `0..5` have degree 4 and `6..13` degree 3. -/
noncomputable def vtx : Fin 14 → Euclid3
  | 0 => vec3 2 0 0
  | 1 => vec3 (-2) 0 0
  | 2 => vec3 0 2 0
  | 3 => vec3 0 (-2) 0
  | 4 => vec3 0 0 2
  | 5 => vec3 0 0 (-2)
  | 6 => vec3 1 1 1
  | 7 => vec3 1 1 (-1)
  | 8 => vec3 1 (-1) 1
  | 9 => vec3 1 (-1) (-1)
  | 10 => vec3 (-1) 1 1
  | 11 => vec3 (-1) 1 (-1)
  | 12 => vec3 (-1) (-1) 1
  | 13 => vec3 (-1) (-1) (-1)

/-- The 12 outward facet normals of `D` (also the 12 vertices of the dual cuboctahedron). -/
noncomputable def nrm : Fin 12 → Euclid3
  | 0 => vec3 0 (-1) (-1)
  | 1 => vec3 0 (-1) 1
  | 2 => vec3 0 1 (-1)
  | 3 => vec3 0 1 1
  | 4 => vec3 (-1) 0 (-1)
  | 5 => vec3 (-1) 0 1
  | 6 => vec3 1 0 (-1)
  | 7 => vec3 1 0 1
  | 8 => vec3 (-1) (-1) 0
  | 9 => vec3 (-1) 1 0
  | 10 => vec3 1 (-1) 0
  | 11 => vec3 1 1 0

/-- Right-handed cyclic list of the 4 vertices `(q0, t+, q2, t-)` of each facet `f`. -/
def fVert : Fin 12 → Fin 4 → Fin 14
  | 0, 0 => 5 | 0, 1 => 9 | 0, 2 => 3 | 0, 3 => 13
  | 1, 0 => 4 | 1, 1 => 12 | 1, 2 => 3 | 1, 3 => 8
  | 2, 0 => 5 | 2, 1 => 11 | 2, 2 => 2 | 2, 3 => 7
  | 3, 0 => 4 | 3, 1 => 6 | 3, 2 => 2 | 3, 3 => 10
  | 4, 0 => 1 | 4, 1 => 11 | 4, 2 => 5 | 4, 3 => 13
  | 5, 0 => 1 | 5, 1 => 12 | 5, 2 => 4 | 5, 3 => 10
  | 6, 0 => 0 | 6, 1 => 9 | 6, 2 => 5 | 6, 3 => 7
  | 7, 0 => 0 | 7, 1 => 6 | 7, 2 => 4 | 7, 3 => 8
  | 8, 0 => 3 | 8, 1 => 12 | 8, 2 => 1 | 8, 3 => 13
  | 9, 0 => 2 | 9, 1 => 11 | 9, 2 => 1 | 9, 3 => 10
  | 10, 0 => 3 | 10, 1 => 9 | 10, 2 => 0 | 10, 3 => 8
  | 11, 0 => 2 | 11, 1 => 6 | 11, 2 => 0 | 11, 3 => 7

noncomputable def vtxZ : Fin 14 → Fin 3 → ℤ
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => -2 | 1, 1 => 0 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => -2 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 2
  | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => -2
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1
  | 7, 0 => 1 | 7, 1 => 1 | 7, 2 => -1
  | 8, 0 => 1 | 8, 1 => -1 | 8, 2 => 1
  | 9, 0 => 1 | 9, 1 => -1 | 9, 2 => -1
  | 10, 0 => -1 | 10, 1 => 1 | 10, 2 => 1
  | 11, 0 => -1 | 11, 1 => 1 | 11, 2 => -1
  | 12, 0 => -1 | 12, 1 => -1 | 12, 2 => 1
  | 13, 0 => -1 | 13, 1 => -1 | 13, 2 => -1

noncomputable def nrmZ : Fin 12 → Fin 3 → ℤ
  | 0, 0 => 0 | 0, 1 => -1 | 0, 2 => -1
  | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1
  | 4, 0 => -1 | 4, 1 => 0 | 4, 2 => -1
  | 5, 0 => -1 | 5, 1 => 0 | 5, 2 => 1
  | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => -1
  | 7, 0 => 1 | 7, 1 => 0 | 7, 2 => 1
  | 8, 0 => -1 | 8, 1 => -1 | 8, 2 => 0
  | 9, 0 => -1 | 9, 1 => 1 | 9, 2 => 0
  | 10, 0 => 1 | 10, 1 => -1 | 10, 2 => 0
  | 11, 0 => 1 | 11, 1 => 1 | 11, 2 => 0

def dotZ (a b : Fin 3 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma vtx_eq_vtxZ (k : Fin 14) (j : Fin 3) : (vtx k).ofLp j = (vtxZ k j : ℝ) := by
  fin_cases k <;> (fin_cases j <;> simp [vtx, vtxZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two])

lemma nrm_eq_nrmZ (f : Fin 12) (j : Fin 3) : (nrm f).ofLp j = (nrmZ f j : ℝ) := by
  fin_cases f <;> (fin_cases j <;> simp [nrm, nrmZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two])

lemma inner_vtx_nrm (k : Fin 14) (f : Fin 12) :
    ⟪vtx k, nrm f⟫ = (dotZ (vtxZ k) (nrmZ f) : ℝ) := by
  simp only [inner_expand, vtx_eq_vtxZ, nrm_eq_nrmZ, dotZ]; push_cast; rfl

lemma inner_nrm_nrm (a b : Fin 12) :
    ⟪nrm a, nrm b⟫ = (dotZ (nrmZ a) (nrmZ b) : ℝ) := by
  simp only [inner_expand, nrm_eq_nrmZ, dotZ]; push_cast; rfl

lemma vtx_nrm_eq_two_iff (k : Fin 14) (f : Fin 12) :
    ⟪vtx k, nrm f⟫ = 2 ↔
      k = fVert f 0 ∨ k = fVert f 1 ∨ k = fVert f 2 ∨ k = fVert f 3 := by
  rw [inner_vtx_nrm, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.cast_inj]
  fin_cases f <;> fin_cases k <;> simp [dotZ, vtxZ, nrmZ, fVert]

lemma vtx_nrm_le_zero_or_eq_two (k : Fin 14) (f : Fin 12) :
    ⟪vtx k, nrm f⟫ ≤ 0 ∨ ⟪vtx k, nrm f⟫ = 2 := by
  rw [inner_vtx_nrm, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
    show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.cast_inj]
  fin_cases f <;> fin_cases k <;> simp [dotZ, vtxZ, nrmZ]

lemma vtx_sep {k₁ k₂ : Fin 14} (hne : k₁ ≠ k₂) :
    (3 : ℝ) ≤ ((vtx k₁ - vtx k₂).ofLp 0) ^ 2 +
      ((vtx k₁ - vtx k₂).ofLp 1) ^ 2 + ((vtx k₁ - vtx k₂).ofLp 2) ^ 2 := by
  have hb : (k₁ == k₂ || Nat.ble 3
      ((vtxZ k₁ 0 - vtxZ k₂ 0).natAbs ^ 2 + (vtxZ k₁ 1 - vtxZ k₂ 1).natAbs ^ 2 +
       (vtxZ k₁ 2 - vtxZ k₂ 2).natAbs ^ 2)) = true := by
    fin_cases k₁ <;> fin_cases k₂ <;> rfl
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with rfl | h3
  · exact False.elim (hne rfl)
  · have hle : (3 : ℤ) ≤ (vtxZ k₁ 0 - vtxZ k₂ 0) ^ 2 +
        (vtxZ k₁ 1 - vtxZ k₂ 1) ^ 2 + (vtxZ k₁ 2 - vtxZ k₂ 2) ^ 2 := by
      have hn : (3 : ℤ) ≤ (((vtxZ k₁ 0 - vtxZ k₂ 0).natAbs ^ 2 +
          (vtxZ k₁ 1 - vtxZ k₂ 1).natAbs ^ 2 +
          (vtxZ k₁ 2 - vtxZ k₂ 2).natAbs ^ 2 : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h3)
      push_cast at hn; rwa [sq_abs, sq_abs, sq_abs] at hn
    simp only [ofLp_sub, vtx_eq_vtxZ]
    exact_mod_cast hle

lemma vtx_inj : Function.Injective vtx := fun a b h => by
  by_contra hne
  have hs := vtx_sep hne; simp [h] at hs; linarith

/-- The compact convex rhombic dodecahedron `D` and its 12 rhombic facets `rdFacet f`. -/
def rdCell : Set Euclid3 :=
  {x | ∀ f : Fin 12, ⟪x, nrm f⟫ ≤ 2}

def rdFacet (f : Fin 12) : Set Euclid3 :=
  {x ∈ rdCell | ⟪x, nrm f⟫ = 2}

lemma abs_add_abs_le_of_pm {a b c : ℝ}
    (h1 : -a - b ≤ c) (h2 : -a + b ≤ c) (h3 : a - b ≤ c) (h4 : a + b ≤ c) :
    |a| + |b| ≤ c := by
  rcases abs_cases a with ⟨ea, _⟩ | ⟨ea, _⟩ <;> rcases abs_cases b with ⟨eb, _⟩ | ⟨eb, _⟩ <;>
    linarith

lemma mem_rdCell_iff_abs (x : Euclid3) :
    x ∈ rdCell ↔
      |x.ofLp 1| + |x.ofLp 2| ≤ 2 ∧
      |x.ofLp 0| + |x.ofLp 2| ≤ 2 ∧
      |x.ofLp 0| + |x.ofLp 1| ≤ 2 := by
  constructor
  · intro hx
    have hf : ∀ f : Fin 12,
        x.ofLp 0 * (nrm f).ofLp 0 + x.ofLp 1 * (nrm f).ofLp 1 + x.ofLp 2 * (nrm f).ofLp 2 ≤ 2 :=
      fun f => by simpa [inner_expand] using hx f
    refine ⟨abs_add_abs_le_of_pm (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 0)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 1)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 2)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 3),
      abs_add_abs_le_of_pm (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 4)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 5)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 6)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 7),
      abs_add_abs_le_of_pm (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 8)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 9)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 10)
        (by simpa [nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] using hf 11)⟩
  · rintro ⟨ha, hb, hc⟩ f
    have h0 := le_abs_self (x.ofLp 0); have h0' := neg_le_abs (x.ofLp 0)
    have h1 := le_abs_self (x.ofLp 1); have h1' := neg_le_abs (x.ofLp 1)
    have h2 := le_abs_self (x.ofLp 2); have h2' := neg_le_abs (x.ofLp 2)
    fin_cases f <;>
      simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
      linarith

lemma convex_rdCell : Convex ℝ rdCell := by
  intro x hx y hy a b ha hb hab f
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  nlinarith [hx f, hy f]

lemma isClosed_rdCell : IsClosed rdCell := by
  rw [show rdCell = ⋂ f : Fin 12, {x : Euclid3 | ⟪x, nrm f⟫ ≤ 2} by ext x; simp [rdCell]]
  exact isClosed_iInter fun f =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma vtx_mem_rdCell (k : Fin 14) : vtx k ∈ rdCell := by
  rw [mem_rdCell_iff_abs]
  fin_cases k <;> norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

noncomputable def vtxFinset : Finset Euclid3 :=
  Finset.univ.image vtx

lemma vtx_mem_hull (k : Fin 14) : vtx k ∈ convexHull ℝ (vtxFinset : Set Euclid3) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vtx (Finset.mem_univ k)))

lemma signed_axis_mem_hull (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (match i with
      | ⟨0, _⟩ => vec3 (2 * s) 0 0
      | ⟨1, _⟩ => vec3 0 (2 * s) 0
      | ⟨2, _⟩ => vec3 0 0 (2 * s)) ∈ convexHull ℝ (vtxFinset : Set Euclid3) := by
  have h : ∀ k : Fin 14, vtx k ∈ convexHull ℝ (vtxFinset : Set Euclid3) := vtx_mem_hull
  fin_cases i <;> rcases hs with rfl | rfl
  · simpa [vtx] using h 0
  · simpa [vtx] using h 1
  · simpa [vtx] using h 2
  · simpa [vtx] using h 3
  · simpa [vtx] using h 4
  · simpa [vtx] using h 5

lemma signed_diag_mem_hull (s₀ s₁ s₂ : ℝ)
    (h₀ : s₀ = 1 ∨ s₀ = -1) (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    vec3 s₀ s₁ s₂ ∈ convexHull ℝ (vtxFinset : Set Euclid3) := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact vtx_mem_hull 6
  · exact vtx_mem_hull 7
  · exact vtx_mem_hull 8
  · exact vtx_mem_hull 9
  · exact vtx_mem_hull 10
  · exact vtx_mem_hull 11
  · exact vtx_mem_hull 12
  · exact vtx_mem_hull 13

lemma zero_mem_hull : (0 : Euclid3) ∈ convexHull ℝ (vtxFinset : Set Euclid3) := by
  have hconv := convex_convexHull ℝ (vtxFinset : Set Euclid3)
  have h := hconv (vtx_mem_hull 0) (vtx_mem_hull 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  apply euclid3_ext <;> norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma hull_comb4 {S : Set Euclid3} (hS : Convex ℝ S) {p₀ p₁ p₂ p₃ : Euclid3}
    (h₀ : p₀ ∈ S) (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S)
    {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ + w₃ • p₃ ∈ S := by
  have hmem : ∀ i : Fin 4, (![p₀, p₁, p₂, p₃] i) ∈ S := by
    intro i; fin_cases i <;> assumption
  have hw : ∀ i : Fin 4, 0 ≤ (![w₀, w₁, w₂, w₃] i) := by
    intro i; fin_cases i <;> assumption
  have hs : ∑ i : Fin 4, (![w₀, w₁, w₂, w₃] i) = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  have hc := hS.sum_mem (t := Finset.univ) (fun i _ => hw i) hs (fun i _ => hmem i)
  simpa [Fin.sum_univ_four, add_assoc] using hc

lemma abs_sign_decomp (r : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ r = s * |r| := by
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg hr, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg hr]; ring⟩

open Classical in
lemma rdCell_eq_convexHull : rdCell = convexHull ℝ (vtxFinset : Set Euclid3) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_rdCell_iff_abs] at hx
    rcases hx with ⟨h12, h02, h01⟩
    set a := |x.ofLp 0|
    set b := |x.ofLp 1|
    set c := |x.ofLp 2|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hc : 0 ≤ c := abs_nonneg _
    rcases abs_sign_decomp (x.ofLp 0) with ⟨s₀, hs₀, hx₀⟩
    rcases abs_sign_decomp (x.ofLp 1) with ⟨s₁, hs₁, hx₁⟩
    rcases abs_sign_decomp (x.ofLp 2) with ⟨s₂, hs₂, hx₂⟩
    have hS := convex_convexHull ℝ (vtxFinset : Set Euclid3)
    have hd := signed_diag_mem_hull s₀ s₁ s₂ hs₀ hs₁ hs₂
    have he₀ : vec3 (2 * s₀) 0 0 ∈ convexHull ℝ (vtxFinset : Set Euclid3) :=
      signed_axis_mem_hull 0 s₀ hs₀
    have he₁ : vec3 0 (2 * s₁) 0 ∈ convexHull ℝ (vtxFinset : Set Euclid3) :=
      signed_axis_mem_hull 1 s₁ hs₁
    have he₂ : vec3 0 0 (2 * s₂) ∈ convexHull ℝ (vtxFinset : Set Euclid3) :=
      signed_axis_mem_hull 2 s₂ hs₂
    rcases le_total c a with hca | hac
    · rcases le_total c b with hcb | hbc
      · have hm := hull_comb4 hS zero_mem_hull hd he₀ he₁
          (w₀ := 1 - (a + b) / 2) (w₁ := c) (w₂ := (a - c) / 2) (w₃ := (b - c) / 2)
          (by linarith) hc (by linarith) (by linarith) (by ring)
        convert hm using 1
        apply euclid3_ext <;>
          simp only [ofLp_add, ofLp_smul,
            ofLp_zero, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
          linarith
      · have hm := hull_comb4 hS zero_mem_hull hd he₀ he₂
          (w₀ := 1 - (a + c) / 2) (w₁ := b) (w₂ := (a - b) / 2) (w₃ := (c - b) / 2)
          (by linarith) hb (by linarith) (by linarith) (by ring)
        convert hm using 1
        apply euclid3_ext <;>
          simp only [ofLp_add, ofLp_smul,
            ofLp_zero, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
          linarith
    · rcases le_total a b with hab | hba
      · have hm := hull_comb4 hS zero_mem_hull hd he₁ he₂
          (w₀ := 1 - (b + c) / 2) (w₁ := a) (w₂ := (b - a) / 2) (w₃ := (c - a) / 2)
          (by linarith) ha (by linarith) (by linarith) (by ring)
        convert hm using 1
        apply euclid3_ext <;>
          simp only [ofLp_add, ofLp_smul,
            ofLp_zero, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
          linarith
      · have hm := hull_comb4 hS zero_mem_hull hd he₀ he₂
          (w₀ := 1 - (a + c) / 2) (w₁ := b) (w₂ := (a - b) / 2) (w₃ := (c - b) / 2)
          (by linarith) hb (by linarith) (by linarith) (by ring)
        convert hm using 1
        apply euclid3_ext <;>
          simp only [ofLp_add, ofLp_smul,
            ofLp_zero, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
          linarith
  · refine convexHull_min ?_ convex_rdCell
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    exact vtx_mem_rdCell k

lemma isCompact_rdCell : IsCompact rdCell := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.mpr ⟨3, ?_⟩)
  · have heq : rdCell = ⋂ f : Fin 12, {x : Euclid3 | ⟪x, nrm f⟫ ≤ 2} := by
      ext x; simp [rdCell]
    rw [heq]
    exact isClosed_iInter fun f => isClosed_le (continuous_id.inner continuous_const) continuous_const
  · intro x hx
    rw [mem_rdCell_iff_abs] at hx
    have h1 : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [inner_expand] at h1
    nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1), sq_abs (x.ofLp 2),
      abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), abs_nonneg (x.ofLp 2), norm_nonneg x]

lemma isPoly_rdCell : IsEuclideanPolyhedron3 rdCell := by
  refine ⟨⟨vtxFinset, rdCell_eq_convexHull⟩, ⟨0, mem_interior.mpr ?_⟩⟩
  refine ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 < 1 := by
    have h1 : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [inner_expand] at h1
    nlinarith [norm_nonneg x]
  have h0 : |x.ofLp 0| < 1 := by
    nlinarith [sq_abs (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2), abs_nonneg (x.ofLp 0)]
  have h1 : |x.ofLp 1| < 1 := by
    nlinarith [sq_abs (x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 2), abs_nonneg (x.ofLp 1)]
  have h2 : |x.ofLp 2| < 1 := by
    nlinarith [sq_abs (x.ofLp 2), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), abs_nonneg (x.ofLp 2)]
  rw [mem_rdCell_iff_abs]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Orthogonal half-diagonals `d1 f` (norm^2 = 2) and `d2 f` (norm^2 = 1) of facet `f`. -/
noncomputable def d1 (f : Fin 12) : Euclid3 :=
  (1 / 2 : ℝ) • (vtx (fVert f 0) - vtx (fVert f 2))

noncomputable def d2 (f : Fin 12) : Euclid3 :=
  (1 / 2 : ℝ) • (vtx (fVert f 1) - vtx (fVert f 3))

lemma facet_basis_props (f : Fin 12) :
    vtx (fVert f 0) = nrm f + d1 f ∧
    vtx (fVert f 2) = nrm f - d1 f ∧
    vtx (fVert f 1) = nrm f + d2 f ∧
    vtx (fVert f 3) = nrm f - d2 f ∧
    ⟪nrm f, nrm f⟫ = 2 ∧
    ⟪d1 f, d1 f⟫ = 2 ∧
    ⟪d2 f, d2 f⟫ = 1 ∧
    ⟪nrm f, d1 f⟫ = 0 ∧
    ⟪nrm f, d2 f⟫ = 0 ∧
    ⟪d1 f, d2 f⟫ = 0 := by
  fin_cases f <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (apply euclid3_ext <;> dsimp only <;>
        norm_num [d1, d2, fVert, vtx, nrm, ofLp_add, ofLp_sub, ofLp_smul,
          vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two])
    | (dsimp only; rw [inner_expand]; norm_num [d1, d2, fVert, vtx, nrm, ofLp_sub, ofLp_smul,
          vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two])

lemma euclid3_decomp_facet (f : Fin 12) (x : Euclid3) :
    x = ((1 / 2 : ℝ) * ⟪x, nrm f⟫) • nrm f +
        ((1 / 2 : ℝ) * ⟪x, d1 f⟫) • d1 f +
        ⟪x, d2 f⟫ • d2 f := by
  fin_cases f <;> dsimp only <;>
    apply euclid3_ext <;>
    simp only [inner_expand, d1, d2, fVert, vtx, nrm, ofLp_add, ofLp_sub, ofLp_smul, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
    ring

lemma mem_rdFacet_iff (f : Fin 12) (x : Euclid3) :
    x ∈ rdFacet f ↔ ∃ s t : ℝ, |s| + |t| ≤ 1 ∧ x = nrm f + s • d1 f + t • d2 f := by
  rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
  constructor
  · rintro ⟨hxD, hxf⟩
    refine ⟨(1 / 2 : ℝ) * ⟪x, d1 f⟫, ⟪x, d2 f⟫, ?_, ?_⟩
    · have hdec : x = nrm f + ((1 / 2 : ℝ) * ⟪x, d1 f⟫) • d1 f + ⟪x, d2 f⟫ • d2 f := by
        have h := euclid3_decomp_facet f x; rw [hxf] at h; simpa [one_smul] using h
      set s := (1 / 2 : ℝ) * ⟪x, d1 f⟫
      set t := ⟪x, d2 f⟫
      have hpm : ∀ a b : Fin 12,
          ⟪nrm f, nrm a⟫ = 1 ∧ ⟪d1 f, nrm a⟫ = 1 ∧ ⟪d2 f, nrm a⟫ = 1 →
          ⟪nrm f, nrm b⟫ = 1 ∧ ⟪d1 f, nrm b⟫ = -1 ∧ ⟪d2 f, nrm b⟫ = 1 →
          ∀ c e : Fin 12,
          ⟪nrm f, nrm c⟫ = 1 ∧ ⟪d1 f, nrm c⟫ = -1 ∧ ⟪d2 f, nrm c⟫ = -1 →
          ⟪nrm f, nrm e⟫ = 1 ∧ ⟪d1 f, nrm e⟫ = 1 ∧ ⟪d2 f, nrm e⟫ = -1 →
          |s| + |t| ≤ 1 := by
        rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ c e ⟨c1, c2, c3⟩ ⟨e1, e2, e3⟩
        have ha := hxD a; have hb := hxD b; have hc := hxD c; have he := hxD e
        rw [hdec] at ha hb hc he
        simp only [inner_add_left, inner_smul_left, conj_trivial,
          a1, a2, a3, b1, b2, b3, c1, c2, c3, e1, e2, e3] at ha hb hc he
        exact abs_add_abs_le_of_pm (by linarith) (by linarith) (by linarith) (by linarith)
      have h4 : ∃ a b c e : Fin 12,
          (⟪nrm f, nrm a⟫ = 1 ∧ ⟪d1 f, nrm a⟫ = 1 ∧ ⟪d2 f, nrm a⟫ = 1) ∧
          (⟪nrm f, nrm b⟫ = 1 ∧ ⟪d1 f, nrm b⟫ = -1 ∧ ⟪d2 f, nrm b⟫ = 1) ∧
          (⟪nrm f, nrm c⟫ = 1 ∧ ⟪d1 f, nrm c⟫ = -1 ∧ ⟪d2 f, nrm c⟫ = -1) ∧
          (⟪nrm f, nrm e⟫ = 1 ∧ ⟪d1 f, nrm e⟫ = 1 ∧ ⟪d2 f, nrm e⟫ = -1) := by
        clear * -
        fin_cases f
        · exact ⟨6, 10, 8, 4, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨5, 8, 10, 7, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨4, 9, 11, 6, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨7, 11, 9, 5, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨9, 2, 0, 8, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨8, 1, 3, 9, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨10, 0, 2, 11, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨11, 3, 1, 10, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨1, 5, 4, 0, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨2, 4, 5, 3, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨0, 6, 7, 1, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
        · exact ⟨3, 7, 6, 2, by norm_num [inner_expand, d1, d2, fVert, vtx, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]⟩
      rcases h4 with ⟨a, b, c, e, ha, hb, hc, he⟩
      exact hpm a b ha hb c e hc he
    · have hdec := euclid3_decomp_facet f x
      rw [hxf] at hdec
      simpa [one_smul] using hdec
  · rintro ⟨s, t, hst, rfl⟩
    have hxf : ⟪nrm f + s • d1 f + t • d2 f, nrm f⟫ = 2 := by
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hnn, real_inner_comm (nrm f) (d1 f), hnd1, real_inner_comm (nrm f) (d2 f), hnd2]; ring
    refine ⟨?_, hxf⟩
    have hs1 : |s| ≤ 1 := by linarith [abs_nonneg t]
    have ht1 : |t| ≤ 1 := by linarith [abs_nonneg s]
    have hm := hull_comb4 convex_rdCell
      (vtx_mem_rdCell (fVert f 0)) (vtx_mem_rdCell (fVert f 2))
      (vtx_mem_rdCell (fVert f 1)) (vtx_mem_rdCell (fVert f 3))
      (w₀ := (|s| + s) / 2) (w₁ := (|s| - s) / 2)
      (w₂ := (1 - |s| + t) / 2) (w₃ := (1 - |s| - t) / 2)
      (by linarith [neg_le_abs s]) (by linarith [le_abs_self s])
      (by linarith [neg_le_abs t]) (by linarith [le_abs_self t]) (by ring)
    rw [hq0, hq2, htp, htm] at hm
    convert hm using 1
    module

lemma fVert_mem_rdFacet (f : Fin 12) (i : Fin 4) : vtx (fVert f i) ∈ rdFacet f := by
  rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, _⟩
  rw [mem_rdFacet_iff]
  fin_cases i
  · exact ⟨1, 0, by norm_num, by simpa using hq0⟩
  · exact ⟨0, 1, by norm_num, by simpa using htp⟩
  · exact ⟨-1, 0, by norm_num, by simpa [sub_eq_add_neg] using hq2⟩
  · exact ⟨0, -1, by norm_num, by simpa [sub_eq_add_neg] using htm⟩

lemma nrm_mem_rdFacet (f : Fin 12) : nrm f ∈ rdFacet f := by
  rw [mem_rdFacet_iff]
  exact ⟨0, 0, by norm_num, by simp⟩

lemma rdFacet_inj : Function.Injective rdFacet := by
  intro f₁ f₂ h
  by_contra hne
  have hm : nrm f₁ ∈ rdFacet f₂ := h ▸ nrm_mem_rdFacet f₁
  have heq : dotZ (nrmZ f₁) (nrmZ f₂) = 2 := by
    have := hm.2; rw [inner_nrm_nrm, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.cast_inj] at this
    exact this
  revert hne heq
  fin_cases f₁ <;> fin_cases f₂ <;> simp [dotZ, nrmZ]

lemma finrank_euclid3 : Module.finrank ℝ Euclid3 = 3 := by
  simp [Euclid3]

lemma finrank_rdFacet (f : Fin 12) :
    Module.finrank ℝ (affineSpan ℝ (rdFacet f)).direction = 2 := by
  rcases facet_basis_props f with ⟨hq0, _, htp, _, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
  set W := (affineSpan ℝ (rdFacet f)).direction
  have h0 : nrm f ∈ rdFacet f := nrm_mem_rdFacet f
  have hd1W : d1 f ∈ W := by
    have hv : vtx (fVert f 0) ∈ rdFacet f := fVert_mem_rdFacet f 0
    have hsub := vsub_mem_vectorSpan ℝ hv h0
    change d1 f ∈ (affineSpan ℝ (rdFacet f)).direction; rw [direction_affineSpan]
    simpa [hq0] using hsub
  have hd2W : d2 f ∈ W := by
    have hv : vtx (fVert f 1) ∈ rdFacet f := fVert_mem_rdFacet f 1
    have hsub := vsub_mem_vectorSpan ℝ hv h0
    change d2 f ∈ (affineSpan ℝ (rdFacet f)).direction; rw [direction_affineSpan]
    simpa [htp] using hsub
  have hli : LinearIndependent ℝ ![d1 f, d2 f] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h1 : ⟪g 0 • d1 f + g 1 • d2 f, d1 f⟫ = 0 := by rw [hg, inner_zero_left]
    have h2 : ⟪g 0 • d1 f + g 1 • d2 f, d2 f⟫ = 0 := by rw [hg, inner_zero_left]
    have hd21 : ⟪d2 f, d1 f⟫ = 0 := by rw [real_inner_comm, hd12]
    simp only [inner_add_left, inner_smul_left, conj_trivial, hd11, hd21] at h1
    simp only [inner_add_left, inner_smul_left, conj_trivial, hd12, hd22] at h2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hge : 2 ≤ Module.finrank ℝ W := by
    let g : Fin 2 → W := fun i => ⟨![d1 f, d2 f] i, by fin_cases i <;> assumption⟩
    have hgli : LinearIndependent ℝ g :=
      LinearIndependent.of_comp W.subtype (by convert hli; ext i; rfl)
    simpa using hgli.fintype_card_le_finrank
  have hsub : W ≤ (Submodule.span ℝ {nrm f})ᗮ := by
    change (affineSpan ℝ (rdFacet f)).direction ≤ _; rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (show ⟪x - y, nrm f⟫ = 0 by rw [inner_sub_left, hx.2, hy.2, sub_self])
  have hlt : Module.finrank ℝ W < 3 := by
    have hle := Submodule.finrank_le W
    rw [finrank_euclid3] at hle
    by_contra hnot
    have heq : Module.finrank ℝ W = 3 := by omega
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [heq, finrank_euclid3])
    have hn : nrm f ∈ (Submodule.span ℝ {nrm f})ᗮ := hsub (htop ▸ Submodule.mem_top)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hnn] at hn
    norm_num at hn
  omega

lemma isFacet_rdFacet (f : Fin 12) : IsFacet rdCell (rdFacet f) := by
  rcases facet_basis_props f with ⟨_, _, _, _, hnn, _⟩
  refine ⟨fun _ hx => hx.1, ⟨innerSL ℝ (nrm f), 2, ?_, ?_, ?_⟩, finrank_rdFacet f⟩
  · intro h0
    have := congrArg (fun φ : Euclid3 →L[ℝ] ℝ => φ (nrm f)) h0
    rw [innerSL_apply_apply, hnn] at this; norm_num at this
  · intro x hx
    simpa [innerSL_apply_apply, real_inner_comm] using hx f
  · ext x
    simp [rdFacet, innerSL_apply_apply, real_inner_comm]

lemma exposed_subset_hull_argmax (φ : Euclid3 →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ rdCell, φ x ≤ c) :
    {x ∈ rdCell | φ x = c} ⊆
      convexHull ℝ ((vtxFinset.filter fun v => φ v = c : Finset Euclid3) : Set Euclid3) := by
  intro x ⟨hxD, hxc⟩
  rw [rdCell_eq_convexHull, Finset.convexHull_eq] at hxD
  rcases hxD with ⟨w, hw0, hw1, hwx⟩
  have hφ : ∑ v ∈ vtxFinset, w v * φ v = c := by
    have := congrArg φ hwx
    simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul] at this
    exact this.trans hxc
  have hdiff : ∑ v ∈ vtxFinset, w v * (c - φ v) = 0 := by
    have : ∑ v ∈ vtxFinset, w v * (c - φ v) =
        c * (∑ v ∈ vtxFinset, w v) - ∑ v ∈ vtxFinset, w v * φ v := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [this, hw1, hφ]; ring
  have hterm : ∀ v ∈ vtxFinset, 0 ≤ w v * (c - φ v) := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    exact mul_nonneg (hw0 _ hv) (sub_nonneg.mpr (hle _ (vtx_mem_rdCell k)))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hdiff
  rw [Finset.convexHull_eq]
  set T := vtxFinset.filter fun v => φ v = c
  have hvan : ∀ v ∈ vtxFinset, v ∉ T → w v = 0 := by
    intro v hv hnot
    have hvne : φ v ≠ c := fun he => hnot (Finset.mem_filter.mpr ⟨hv, he⟩)
    rcases mul_eq_zero.mp (hzero v hv) with hwv | hcv
    · exact hwv
    · exact False.elim (hvne (by linarith))
  refine ⟨w, fun v hv => hw0 v (Finset.mem_of_mem_filter v hv), ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset (s₁ := T) (s₂ := vtxFinset) (Finset.filter_subset _ _) fun v hv hn => hvan v hv hn
  · rw [← hwx]
    simp only [Finset.centerMass]
    have hws : ∑ v ∈ T, w v = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (s₁ := T) (s₂ := vtxFinset) (Finset.filter_subset _ _) fun v hv hn => hvan v hv hn
    rw [hws, hw1, inv_one, one_smul, one_smul]
    exact Finset.sum_subset (s₁ := T) (s₂ := vtxFinset) (Finset.filter_subset _ _) fun v hv hn => by simp [hvan v hv hn]

open Classical in
lemma card_le_two_not_finrank_two (T : Finset Euclid3) (hcard : T.card ≤ 2)
    (S : Set Euclid3) (hS : S ⊆ convexHull ℝ (T : Set Euclid3)) :
    Module.finrank ℝ (affineSpan ℝ S).direction ≠ 2 := by
  have hdir : (affineSpan ℝ S).direction ≤ (affineSpan ℝ (T : Set Euclid3)).direction :=
    AffineSubspace.direction_le
      ((affineSpan_mono ℝ hS).trans_eq (affineSpan_convexHull (T : Set Euclid3)))
  have hle : Module.finrank ℝ (affineSpan ℝ S).direction ≤
      Module.finrank ℝ (affineSpan ℝ (T : Set Euclid3)).direction :=
    Submodule.finrank_mono hdir
  have hvt : Module.finrank ℝ (vectorSpan ℝ (T : Set Euclid3)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, vectorSpan_empty, Submodule.finrank_eq_zero.mpr rfl]
      exact Nat.zero_le 1
    · rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      have hsub' : vectorSpan ℝ (T : Set Euclid3) ≤
          Submodule.span ℝ ((T.erase p).image (fun q => q -ᵥ p) : Set Euclid3) := by
        rw [vectorSpan_eq_span_vsub_set_right_ne ℝ hp]
        apply Submodule.span_mono
        rintro _ ⟨q, hq, rfl⟩
        rw [Finset.coe_image]
        exact ⟨q, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hq.2, hq.1⟩), rfl⟩
      have hce : ((T.erase p).image (fun q => q -ᵥ p)).card ≤ 1 := by
        have h1 := Finset.card_image_le (s := T.erase p) (f := fun q => q -ᵥ p)
        have h2 := Finset.card_erase_of_mem hp
        omega
      exact (Submodule.finrank_mono hsub').trans
        ((finrank_span_le_card _).trans (by simpa only [Finset.toFinset_coe] using hce))
  have hle' : Module.finrank ℝ (affineSpan ℝ (T : Set Euclid3)).direction ≤ 1 := by
    rwa [direction_affineSpan]
  omega

lemma eq_nrm_of_two_eq_zero (u : Euclid3) (r : ℝ)
    (h : (u.ofLp 0 = 0 ∧ |u.ofLp 1| = r ∧ |u.ofLp 2| = r) ∨
         (u.ofLp 1 = 0 ∧ |u.ofLp 0| = r ∧ |u.ofLp 2| = r) ∨
         (u.ofLp 2 = 0 ∧ |u.ofLp 0| = r ∧ |u.ofLp 1| = r)) :
    ∃ f : Fin 12, u = r • nrm f := by
  have hpm : ∀ t : ℝ, |t| = r → t = -r ∨ t = r := fun t ht => by
    rcases eq_or_eq_neg_of_abs_eq ht with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  rcases h with ⟨hz, h1, h2⟩ | ⟨hz, h0, h2⟩ | ⟨hz, h0, h1⟩
  · rcases hpm _ h1 with h1 | h1 <;> rcases hpm _ h2 with h2 | h2
    · exact ⟨0, euclid3_ext (by simp [nrm, vec3_ofLp_zero, hz])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨1, euclid3_ext (by simp [nrm, vec3_ofLp_zero, hz])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨2, euclid3_ext (by simp [nrm, vec3_ofLp_zero, hz])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨3, euclid3_ext (by simp [nrm, vec3_ofLp_zero, hz])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, h2])⟩
  · rcases hpm _ h0 with h0 | h0 <;> rcases hpm _ h2 with h2 | h2
    · exact ⟨4, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, hz]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨5, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, hz]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨6, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, hz]) (by simp [nrm, vec3_ofLp_two, h2])⟩
    · exact ⟨7, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, hz]) (by simp [nrm, vec3_ofLp_two, h2])⟩
  · rcases hpm _ h0 with h0 | h0 <;> rcases hpm _ h1 with h1 | h1
    · exact ⟨8, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, hz])⟩
    · exact ⟨9, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, hz])⟩
    · exact ⟨10, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, hz])⟩
    · exact ⟨11, euclid3_ext (by simp [nrm, vec3_ofLp_zero, h0])
        (by simp [nrm, vec3_ofLp_one, h1]) (by simp [nrm, vec3_ofLp_two, hz])⟩

lemma card_argmax_le_two_of_not_nrm (u : Euclid3) (c : ℝ)
    (hu : u ≠ 0) (hle : ∀ k : Fin 14, ⟪vtx k, u⟫ ≤ c)
    (hnot : ¬ ∃ (r : ℝ) (f : Fin 12), 0 < r ∧ u = r • nrm f) :
    (vtxFinset.filter fun v => ⟪v, u⟫ = c).card ≤ 2 := by
  set a := |u.ofLp 0|; set b := |u.ofLp 1|; set d := |u.ofLp 2|
  have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _; have hd : 0 ≤ d := abs_nonneg _
  have hpos : 0 < a + b + d := by
    by_contra h0
    apply hu; apply euclid3_ext <;> simp only [WithLp.ofLp_zero, Pi.zero_apply]
    · exact abs_eq_zero.mp (by linarith)
    · exact abs_eq_zero.mp (by linarith)
    · exact abs_eq_zero.mp (by linarith)
  have hc2a : 2 * a ≤ c := by
    rcases le_or_gt 0 (u.ofLp 0) with h | h
    · have := hle 0; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show a = u.ofLp 0 from abs_of_nonneg h]; linarith
    · have := hle 1; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show a = -u.ofLp 0 from abs_of_neg h]; linarith
  have hc2b : 2 * b ≤ c := by
    rcases le_or_gt 0 (u.ofLp 1) with h | h
    · have := hle 2; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show b = u.ofLp 1 from abs_of_nonneg h]; linarith
    · have := hle 3; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show b = -u.ofLp 1 from abs_of_neg h]; linarith
  have hc2d : 2 * d ≤ c := by
    rcases le_or_gt 0 (u.ofLp 2) with h | h
    · have := hle 4; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show d = u.ofLp 2 from abs_of_nonneg h]; linarith
    · have := hle 5; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
      rw [show d = -u.ofLp 2 from abs_of_neg h]; linarith
  have hcabd : a + b + d ≤ c := by
    rcases abs_sign_decomp (u.ofLp 0) with ⟨s₀, hs₀, hu₀⟩
    rcases abs_sign_decomp (u.ofLp 1) with ⟨s₁, hs₁, hu₁⟩
    rcases abs_sign_decomp (u.ofLp 2) with ⟨s₂, hs₂, hu₂⟩
    have hsq : ∀ s : ℝ, s = 1 ∨ s = -1 → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
    have hmem : ∃ k : Fin 14, vtx k = vec3 s₀ s₁ s₂ := by
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨11, rfl⟩
      · exact ⟨12, rfl⟩
      · exact ⟨13, rfl⟩
    rcases hmem with ⟨k, hk⟩
    have := hle k
    rw [hk, inner_expand] at this
    simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this
    have e0 : s₀ * u.ofLp 0 = a := by
      calc s₀ * u.ofLp 0 = (s₀ * s₀) * a := by rw [hu₀]; ring
        _ = a := by rw [hsq s₀ hs₀, one_mul]
    have e1 : s₁ * u.ofLp 1 = b := by
      calc s₁ * u.ofLp 1 = (s₁ * s₁) * b := by rw [hu₁]; ring
        _ = b := by rw [hsq s₁ hs₁, one_mul]
    have e2 : s₂ * u.ofLp 2 = d := by
      calc s₂ * u.ofLp 2 = (s₂ * s₂) * d := by rw [hu₂]; ring
        _ = d := by rw [hsq s₂ hs₂, one_mul]
    linarith
  have hnot2 : ¬ ((a = 0 ∧ b = d ∧ 0 < b) ∨ (b = 0 ∧ a = d ∧ 0 < a) ∨ (d = 0 ∧ a = b ∧ 0 < a)) := by
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rcases eq_nrm_of_two_eq_zero u b (Or.inl ⟨abs_eq_zero.mp h1, rfl, h2.symm⟩) with ⟨f, hf⟩
      exact hnot ⟨b, f, h3, hf⟩
    · rcases eq_nrm_of_two_eq_zero u a (Or.inr (Or.inl ⟨abs_eq_zero.mp h1, rfl, h2.symm⟩)) with ⟨f, hf⟩
      exact hnot ⟨a, f, h3, hf⟩
    · rcases eq_nrm_of_two_eq_zero u a (Or.inr (Or.inr ⟨abs_eq_zero.mp h1, rfl, h2.symm⟩)) with ⟨f, hf⟩
      exact hnot ⟨a, f, h3, hf⟩
  have hpair : ∃ v₁ v₂ : Euclid3, ∀ k : Fin 14, ⟪vtx k, u⟫ = c → vtx k = v₁ ∨ vtx k = v₂ := by
    let q0 : Euclid3 := if 0 ≤ u.ofLp 0 then vtx 0 else vtx 1
    let q1 : Euclid3 := if 0 ≤ u.ofLp 1 then vtx 2 else vtx 3
    let q2 : Euclid3 := if 0 ≤ u.ofLp 2 then vtx 4 else vtx 5
    let t0 : Euclid3 := vec3 (if 0 ≤ u.ofLp 0 then 1 else -1)
      (if 0 ≤ u.ofLp 1 then 1 else -1) (if 0 ≤ u.ofLp 2 then 1 else -1)
    have hq_only : ∀ k : Fin 14, ⟪vtx k, u⟫ = c →
        (k.1 < 6 → (vtx k = q0 ∧ 2 * a = c) ∨ (vtx k = q1 ∧ 2 * b = c) ∨ (vtx k = q2 ∧ 2 * d = c)) ∧
        (6 ≤ k.1 → a + b + d = c ∧ (0 < a → (vtx k).ofLp 0 = t0.ofLp 0) ∧
          (0 < b → (vtx k).ofLp 1 = t0.ofLp 1) ∧ (0 < d → (vtx k).ofLp 2 = t0.ofLp 2)) := by
      intro k hkc
      have h0le := le_abs_self (u.ofLp 0); have h0ge := neg_le_abs (u.ofLp 0)
      have h1le := le_abs_self (u.ofLp 1); have h1ge := neg_le_abs (u.ofLp 1)
      have h2le := le_abs_self (u.ofLp 2); have h2ge := neg_le_abs (u.ofLp 2)
      fin_cases k <;> dsimp only at hkc ⊢ <;>
        simp only [inner_expand, vtx,
          vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at hkc ⊢
      · refine ⟨fun _ => Or.inl ⟨?_, ?_⟩, fun h => by omega⟩
        · dsimp only [q0]; split_ifs with h
          · rfl
          · exfalso; rw [show a = -u.ofLp 0 from abs_of_neg (lt_of_not_ge h)] at hc2a; linarith
        · linarith
      · refine ⟨fun _ => Or.inl ⟨?_, ?_⟩, fun h => by omega⟩
        · dsimp only [q0]; split_ifs with h
          · exfalso; rw [show a = u.ofLp 0 from abs_of_nonneg h] at hc2a; linarith
          · rfl
        · rw [show a = -u.ofLp 0 from abs_of_neg (by linarith)]; linarith
      · refine ⟨fun _ => Or.inr (Or.inl ⟨?_, ?_⟩), fun h => by omega⟩
        · dsimp only [q1]; split_ifs with h
          · rfl
          · exfalso; linarith [abs_of_neg (lt_of_not_ge h)]
        · linarith
      · refine ⟨fun _ => Or.inr (Or.inl ⟨?_, ?_⟩), fun h => by omega⟩
        · dsimp only [q1]; split_ifs with h
          · exfalso; linarith [abs_of_nonneg h]
          · rfl
        · linarith
      · refine ⟨fun _ => Or.inr (Or.inr ⟨?_, ?_⟩), fun h => by omega⟩
        · dsimp only [q2]; split_ifs with h
          · rfl
          · exfalso; linarith [abs_of_neg (lt_of_not_ge h)]
        · linarith
      · refine ⟨fun _ => Or.inr (Or.inr ⟨?_, ?_⟩), fun h => by omega⟩
        · dsimp only [q2]; split_ifs with h
          · exfalso; linarith [abs_of_nonneg h]
          · rfl
        · linarith
      all_goals
        refine ⟨fun h => by omega, fun _ => ⟨by linarith, ?_, ?_, ?_⟩⟩ <;>
        (intro hp; dsimp only [t0]; simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; split_ifs with hs <;> first | rfl |
          (exfalso; simp only [a, b, d] at hp h0le h0ge h1le h1ge h2le h2ge hcabd;
            first | linarith [abs_of_nonneg hs] | linarith [abs_of_neg (lt_of_not_ge hs)]))
    have ht_eq : ∀ k : Fin 14, 6 ≤ k.1 → ⟪vtx k, u⟫ = c → 0 < a → 0 < b → 0 < d → vtx k = t0 := by
      intro k hk hkc ha' hb' hd'
      rcases (hq_only k hkc).2 hk with ⟨_, e0, e1, e2⟩
      exact euclid3_ext (e0 ha') (e1 hb') (e2 hd')
    by_cases hgt : a + b + d < c
    · by_cases ha2 : 2 * a = c
      · exact ⟨q0, q0, fun k hkc => by
          rcases lt_or_ge k.1 6 with hk | hk
          · rcases (hq_only k hkc).1 hk with ⟨e, _⟩ | ⟨_, hb2⟩ | ⟨_, hd2⟩
            · exact Or.inl e
            · exfalso; linarith
            · exfalso; linarith
          · exfalso; linarith [((hq_only k hkc).2 hk).1]⟩
      · by_cases hb2 : 2 * b = c
        · exact ⟨q1, q1, fun k hkc => by
            rcases lt_or_ge k.1 6 with hk | hk
            · rcases (hq_only k hkc).1 hk with ⟨_, h'⟩ | ⟨e, _⟩ | ⟨_, hd2⟩
              · exact False.elim (ha2 h')
              · exact Or.inl e
              · exfalso; linarith
            · exfalso; linarith [((hq_only k hkc).2 hk).1]⟩
        · exact ⟨q2, q2, fun k hkc => by
            rcases lt_or_ge k.1 6 with hk | hk
            · rcases (hq_only k hkc).1 hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨e, _⟩
              · exact False.elim (ha2 h')
              · exact False.elim (hb2 h')
              · exact Or.inl e
            · exfalso; linarith [((hq_only k hkc).2 hk).1]⟩
    · have habd : a + b + d = c := by linarith
      by_cases hall : 0 < a ∧ 0 < b ∧ 0 < d
      · rcases hall with ⟨ha', hb', hd'⟩
        by_cases ha2 : 2 * a = c
        · exact ⟨q0, t0, fun k hkc => by
            rcases lt_or_ge k.1 6 with hk | hk
            · rcases (hq_only k hkc).1 hk with ⟨e, _⟩ | ⟨_, hb2⟩ | ⟨_, hd2⟩
              · exact Or.inl e
              · exfalso; linarith
              · exfalso; linarith
            · exact Or.inr (ht_eq k hk hkc ha' hb' hd')⟩
        · by_cases hb2 : 2 * b = c
          · exact ⟨q1, t0, fun k hkc => by
              rcases lt_or_ge k.1 6 with hk | hk
              · rcases (hq_only k hkc).1 hk with ⟨_, h'⟩ | ⟨e, _⟩ | ⟨_, hd2⟩
                · exact False.elim (ha2 h')
                · exact Or.inl e
                · exfalso; linarith
              · exact Or.inr (ht_eq k hk hkc ha' hb' hd')⟩
          · exact ⟨q2, t0, fun k hkc => by
              rcases lt_or_ge k.1 6 with hk | hk
              · rcases (hq_only k hkc).1 hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨e, _⟩
                · exact False.elim (ha2 h')
                · exact False.elim (hb2 h')
                · exact Or.inl e
              · exact Or.inr (ht_eq k hk hkc ha' hb' hd')⟩
      · exfalso
        rcases eq_or_lt_of_le ha with ha0 | ha'
        · have hbd : b = d := by linarith
          exact hnot2 (Or.inl ⟨ha0.symm, hbd, by linarith⟩)
        · rcases eq_or_lt_of_le hb with hb0 | hb'
          · have had : a = d := by linarith
            exact hnot2 (Or.inr (Or.inl ⟨hb0.symm, had, ha'⟩))
          · rcases eq_or_lt_of_le hd with hd0 | hd'
            · have hab : a = b := by linarith
              exact hnot2 (Or.inr (Or.inr ⟨hd0.symm, hab, ha'⟩))
            · exact hall ⟨ha', hb', hd'⟩
  rcases hpair with ⟨v₁, v₂, hsub⟩
  have hfsub : vtxFinset.filter (fun v => ⟪v, u⟫ = c) ⊆ {v₁, v₂} := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvi, hvc⟩
    rcases Finset.mem_image.mp hvi with ⟨k, _, rfl⟩
    simpa using hsub k hvc
  exact (Finset.card_le_card hfsub).trans Finset.card_le_two

lemma rdFacet_iff (S : Set Euclid3) : (∃ f : Fin 12, rdFacet f = S) ↔ IsFacet rdCell S := by
  refine ⟨fun ⟨f, hf⟩ => hf ▸ isFacet_rdFacet f, ?_⟩
  rintro ⟨_, ⟨φ, c, hφ0, hle, rfl⟩, hrank⟩
  let u : Euclid3 := (InnerProductSpace.toDual ℝ Euclid3).symm φ
  have hφu : ∀ x : Euclid3, φ x = ⟪x, u⟫ := fun x => by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := φ)).symm
  have hu0 : u ≠ 0 := by
    intro h0; apply hφ0; ext x; simp [hφu, h0]
  by_cases hn : ∃ (r : ℝ) (f : Fin 12), 0 < r ∧ u = r • nrm f
  · rcases hn with ⟨r, f, hr, hu_eq⟩
    simp only [hu_eq] at hφu
    have hcge : 2 * r ≤ c := by
      have := hle (nrm f) (nrm_mem_rdFacet f).1
      rw [hφu, inner_smul_right, (facet_basis_props f).2.2.2.2.1] at this
      linarith
    rcases eq_or_lt_of_le hcge with rfl | hlt
    · refine ⟨f, ?_⟩
      ext x
      simp only [rdFacet, mem_ofPred, hφu, inner_smul_right]
      exact ⟨fun ⟨hx, he⟩ => ⟨hx, by nlinarith⟩, fun ⟨hx, he⟩ => ⟨hx, by nlinarith⟩⟩
    · exfalso
      have hempty : {x ∈ rdCell | φ x = c} = ∅ := by
        ext x; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and, hφu, inner_smul_right]
        intro hx; have := hx f; nlinarith
      rw [hempty, direction_affineSpan, vectorSpan_empty, Submodule.finrank_eq_zero.mpr rfl] at hrank; omega
  · exfalso
    have hcard := card_argmax_le_two_of_not_nrm u c hu0
      (fun k => by simpa [hφu] using hle (vtx k) (vtx_mem_rdCell k)) hn
    have hfilt : (vtxFinset.filter fun v => φ v = c) = (vtxFinset.filter fun v => ⟪v, u⟫ = c) := by
      ext v; simp [hφu]
    rw [← hfilt] at hcard
    exact card_le_two_not_finrank_two _ hcard _ (exposed_subset_hull_argmax φ c hle) hrank

/-- The smooth linear involution on `Euclid3` twisting `rdFacet f` by swapping `d1 f` and `d2 f`. -/
noncomputable def glueCLM (f : Fin 12) : Euclid3 →L[ℝ] Euclid3 :=
  ((1 / 2 : ℝ) • innerSL ℝ (nrm f)).smulRight (nrm f) +
  ((1 / 2 : ℝ) • innerSL ℝ (d1 f)).smulRight (d2 f) +
  (innerSL ℝ (d2 f)).smulRight (d1 f)

lemma glueCLM_apply (f : Fin 12) (x : Euclid3) :
    glueCLM f x =
      ((1 / 2 : ℝ) * ⟪x, nrm f⟫) • nrm f +
      ((1 / 2 : ℝ) * ⟪x, d1 f⟫) • d2 f +
      ⟪x, d2 f⟫ • d1 f := by
  simp [glueCLM, innerSL_apply_apply, real_inner_comm]

lemma glueCLM_linear_combo (f : Fin 12) (a s t : ℝ) :
    glueCLM f (a • nrm f + s • d1 f + t • d2 f) = a • nrm f + t • d1 f + s • d2 f := by
  rcases facet_basis_props f with ⟨_, _, _, _, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
  rw [glueCLM_apply]
  have hd1n : ⟪d1 f, nrm f⟫ = 0 := by rw [real_inner_comm, hnd1]
  have hd2n : ⟪d2 f, nrm f⟫ = 0 := by rw [real_inner_comm, hnd2]
  have hd21 : ⟪d2 f, d1 f⟫ = 0 := by rw [real_inner_comm, hd12]
  simp only [inner_add_left, inner_smul_left, conj_trivial, hnn, hd11, hd22, hnd1, hnd2, hd12,
    hd1n, hd2n, hd21]
  module

lemma glueCLM_invol (f : Fin 12) (x : Euclid3) : glueCLM f (glueCLM f x) = x := by
  have h1 := glueCLM_linear_combo f ((1 / 2 : ℝ) * ⟪x, nrm f⟫)
    ((1 / 2 : ℝ) * ⟪x, d1 f⟫) ⟪x, d2 f⟫
  have hdec := euclid3_decomp_facet f x
  conv_lhs => rw [hdec]
  rw [h1, glueCLM_linear_combo]
  exact hdec.symm

lemma glueCLM_mapsTo (f : Fin 12) : MapsTo (glueCLM f) (rdFacet f) (rdFacet f) := by
  intro x hx
  rw [mem_rdFacet_iff] at hx ⊢
  rcases hx with ⟨s, t, hst, rfl⟩
  refine ⟨t, s, by rwa [add_comm], ?_⟩
  simpa using glueCLM_linear_combo f 1 s t

lemma glueCLM_diffeo (f : Fin 12) :
    IsSmoothDiffeoBetween (rdFacet f) (rdFacet f) (glueCLM f) (glueCLM f) :=
  ⟨univ, univ, isOpen_univ, subset_univ _, isOpen_univ, subset_univ _,
    (glueCLM f).contDiff.contDiffOn, (glueCLM f).contDiff.contDiffOn,
    glueCLM_mapsTo f, glueCLM_mapsTo f,
    fun x _ => glueCLM_invol f x, fun y _ => glueCLM_invol f y⟩

def sigmaSwap : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

lemma sigmaSwap_invol (i : Fin 4) : sigmaSwap (sigmaSwap i) = i := by fin_cases i <;> rfl

lemma glueCLM_fVert (f : Fin 12) (i : Fin 4) :
    glueCLM f (vtx (fVert f i)) = vtx (fVert f (sigmaSwap i)) := by
  rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, _⟩
  fin_cases i
  · simpa [hq0, htp, sigmaSwap] using glueCLM_linear_combo f 1 1 0
  · simpa [hq0, htp, sigmaSwap] using glueCLM_linear_combo f 1 0 1
  · simpa [hq2, htm, sigmaSwap, sub_eq_add_neg] using glueCLM_linear_combo f 1 (-1) 0
  · simpa [hq2, htm, sigmaSwap, sub_eq_add_neg] using glueCLM_linear_combo f 1 0 (-1)

/-! ### Section 2: The 24-cell gluing `rdGluing` and proof that it is a topological 3-manifold -/

abbrev CellIdx : Type :=
  Bool × Bool × Bool × ZMod 3

def u2 : Fin 12 → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | 3 => (true, true)
  | 4 => (true, true)
  | 5 => (false, false)
  | 6 => (true, false)
  | 7 => (false, true)
  | 8 => (false, true)
  | 9 => (true, false)
  | 10 => (true, true)
  | 11 => (false, false)

def v3 (f : Fin 12) : ZMod 3 :=
  ((f.1 / 4 : ℕ) : ZMod 3)

def act (g : CellIdx) (f : Fin 12) : CellIdx :=
  (!g.1, xor g.2.1 (u2 f).1, xor g.2.2.1 (u2 f).2, v3 f - g.2.2.2)

lemma act_invol (g : CellIdx) (f : Fin 12) : act (act g f) f = g := by
  rcases g with ⟨e, x₀, x₁, y⟩
  simp only [act, Bool.not_not, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, sub_sub_cancel]

lemma act_ne_self (g : CellIdx) (f : Fin 12) : act g f ≠ g := by
  intro h
  have := congrArg Prod.fst h
  cases g.1 <;> simp [act] at this

lemma u2_v3_inj : Function.Injective (fun f : Fin 12 => (u2 f, v3 f)) := by
  intro a b h
  rcases Prod.mk.inj h with ⟨hu, hv⟩
  have hb : ((u2 a == u2 b) && (v3 a == v3 b)) = (a == b) := by
    fin_cases a <;> fin_cases b <;> rfl
  have ht : ((u2 a == u2 b) && (v3 a == v3 b)) = true := by simp [hu, hv]
  exact beq_iff_eq.mp (hb ▸ ht)

lemma act_inj (g : CellIdx) : Function.Injective (act g) := by
  intro a b h
  apply u2_v3_inj
  rcases g with ⟨e, x₀, x₁, y⟩
  simp only [act, Prod.mk.injEq] at h
  rcases h with ⟨_, h0, h1, hy⟩
  have hu0 : (u2 a).1 = (u2 b).1 := by cases x₀ <;> simpa using h0
  have hu1 : (u2 a).2 = (u2 b).2 := by cases x₁ <;> simpa using h1
  have hv : v3 a = v3 b := by linear_combination hy
  exact Prod.ext (Prod.ext hu0 hu1) hv

noncomputable def rdGluing : PolyhedralGluing3 where
  ι := CellIdx
  instFintype := inferInstance
  nonempty := ⟨(false, false, false, 0)⟩
  cell := fun _ => rdCell
  isPoly := fun _ => isPoly_rdCell
  FacetIdx := fun _ => Fin 12
  facetFintype := fun _ => inferInstance
  facet := fun _ => rdFacet
  facet_inj := fun _ => rdFacet_inj
  facet_iff := fun _ => rdFacet_iff
  partner := fun p => ⟨act p.1 p.2, p.2⟩
  partner_invol := fun ⟨g, f⟩ => Sigma.ext (act_invol g f) (by simp)
  partner_no_self := fun ⟨g, f⟩ => act_ne_self g f
  partner_at_most_one := fun g a b h => act_inj g h
  glue := fun p => glueCLM p.2
  glue_mapsTo := fun p => glueCLM_mapsTo p.2
  glue_invol := fun p x _ => glueCLM_invol p.2 x

/-- Facet path taking vertex `0` to vertex `k`, inducing a canonical vertex-orbit label. -/
def vtxPath : Fin 14 → List (Fin 12)
  | 0 => []
  | 1 => [6, 0, 2, 4]
  | 2 => [7, 11]
  | 3 => [6, 10]
  | 4 => [7, 3]
  | 5 => [6, 0]
  | 6 => [7]
  | 7 => [11]
  | 8 => [10]
  | 9 => [6]
  | 10 => [7, 3, 5]
  | 11 => [6, 0, 2]
  | 12 => [6, 10, 8]
  | 13 => [6, 0, 4]

def vtxCell (v₀ : CellIdx) (k : Fin 14) : CellIdx :=
  (vtxPath k).foldl act v₀

def vtxOrb (g : CellIdx) (k : Fin 14) : CellIdx :=
  (vtxPath k).reverse.foldl act g

lemma foldl_act_reverse (L : List (Fin 12)) (g : CellIdx) :
    L.reverse.foldl act (L.foldl act g) = g := by
  induction L generalizing g with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (act g f), act_invol]

lemma vtxOrb_vtxCell (v₀ : CellIdx) (k : Fin 14) : vtxOrb (vtxCell v₀ k) k = v₀ :=
  foldl_act_reverse (vtxPath k) v₀

lemma vtxCell_vtxOrb (g : CellIdx) (k : Fin 14) : vtxCell (vtxOrb g k) k = g := by
  unfold vtxCell vtxOrb
  have h := foldl_act_reverse (vtxPath k).reverse g
  simpa [List.reverse_reverse] using h

lemma act4_cycle (g : CellIdx) (a b c : Fin 12)
    (hu : u2 b = u2 c) (hv : v3 b + v3 c = 2 * v3 a) :
    act (act (act (act g a) b) a) c = g := by
  rcases g with ⟨e, x₀, x₁, y⟩
  have hu1 : (u2 b).1 = (u2 c).1 := congrArg Prod.fst hu
  have hu2 : (u2 b).2 = (u2 c).2 := congrArg Prod.snd hu
  simp only [act, Bool.not_not, hu1, hu2, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · cases x₀ <;> cases (u2 a).1 <;> cases (u2 c).1 <;> rfl
  · cases x₁ <;> cases (u2 a).2 <;> cases (u2 c).2 <;> rfl
  · calc v3 c - (v3 a - (v3 b - (v3 a - y)))
        = y + (v3 b + v3 c - 2 * v3 a) := by ring
      _ = y := by rw [hv, sub_self, add_zero]

lemma vtxOrb_step (g : CellIdx) (f : Fin 12) (i : Fin 4) :
    vtxOrb (act g f) (fVert f (sigmaSwap i)) = vtxOrb g (fVert f i) := by
  rcases g with ⟨e, x₀, x₁, y⟩
  have h1 : (vtxOrb (act (e, x₀, x₁, y) f) (fVert f (sigmaSwap i))).1 =
      (vtxOrb (e, x₀, x₁, y) (fVert f i)).1 := by
    fin_cases f <;> fin_cases i <;> cases e <;> rfl
  have h2 : (vtxOrb (act (e, x₀, x₁, y) f) (fVert f (sigmaSwap i))).2.1 =
      (vtxOrb (e, x₀, x₁, y) (fVert f i)).2.1 := by
    fin_cases f <;> fin_cases i <;> cases x₀ <;> rfl
  have h3 : (vtxOrb (act (e, x₀, x₁, y) f) (fVert f (sigmaSwap i))).2.2.1 =
      (vtxOrb (e, x₀, x₁, y) (fVert f i)).2.2.1 := by
    fin_cases f <;> fin_cases i <;> cases x₁ <;> rfl
  have h4 : (vtxOrb (act (e, x₀, x₁, y) f) (fVert f (sigmaSwap i))).2.2.2 =
      (vtxOrb (e, x₀, x₁, y) (fVert f i)).2.2.2 := by
    have hz : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hbeq : ∀ a b : ZMod 3, (a == b) = true → a = b := fun _ _ => beq_iff_eq.mp
    apply hbeq
    rcases hz y with rfl | rfl | rfl <;> fin_cases f <;> fin_cases i <;> rfl
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

noncomputable def mkPt (g : CellIdx) (x : Euclid3) (hx : x ∈ rdCell) : rdGluing.CellPoint :=
  ⟨g, ⟨x, hx⟩⟩

lemma eqvGen_step (g : CellIdx) (f : Fin 12) (x : Euclid3) (hx : x ∈ rdFacet f) :
    Relation.EqvGen rdGluing.glueStep
      (mkPt g x hx.1) (mkPt (act g f) (glueCLM f x) (glueCLM_mapsTo f hx).1) :=
  Relation.EqvGen.rel _ _ ⟨f, hx, rfl, rfl⟩

lemma eqvGen_vtxCell (v₀ : CellIdx) (k : Fin 14) :
    Relation.EqvGen rdGluing.glueStep
      (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ k) (vtx k) (vtx_mem_rdCell k)) := by
  have st : ∀ (g : CellIdx) (f : Fin 12) (i : Fin 4),
      Relation.EqvGen rdGluing.glueStep
        (mkPt g (vtx (fVert f i)) (vtx_mem_rdCell _))
        (mkPt (act g f) (vtx (fVert f (sigmaSwap i))) (vtx_mem_rdCell _)) := by
    intro g f i
    have h := eqvGen_step g f (vtx (fVert f i)) (fVert_mem_rdFacet f i)
    have heq : (⟨act g f, ⟨glueCLM f (vtx (fVert f i)),
        glueCLM_mapsTo f (fVert_mem_rdFacet f i) |>.1⟩⟩ : rdGluing.CellPoint) =
        mkPt (act g f) (vtx (fVert f (sigmaSwap i))) (vtx_mem_rdCell _) :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext (glueCLM_fVert f i)))
    exact heq ▸ h
  have h6 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 9) (vtx 9) (vtx_mem_rdCell 9)) := st v₀ 6 0
  have h7 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 6) (vtx 6) (vtx_mem_rdCell 6)) := st v₀ 7 0
  have h5 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 5) (vtx 5) (vtx_mem_rdCell 5)) := Relation.EqvGen.trans _ _ _ h6 (st _ 0 1)
  have h3 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 3) (vtx 3) (vtx_mem_rdCell 3)) := Relation.EqvGen.trans _ _ _ h6 (st _ 10 1)
  have h4 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 4) (vtx 4) (vtx_mem_rdCell 4)) := Relation.EqvGen.trans _ _ _ h7 (st _ 3 1)
  have h11 : Relation.EqvGen rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
      (mkPt (vtxCell v₀ 11) (vtx 11) (vtx_mem_rdCell 11)) := Relation.EqvGen.trans _ _ _ h5 (st _ 2 0)
  fin_cases k
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.trans _ _ _ h11 (st _ 4 1)
  · exact Relation.EqvGen.trans _ _ _ h7 (st _ 11 1)
  · exact h3
  · exact h4
  · exact h5
  · exact h7
  · exact st v₀ 11 2
  · exact st v₀ 10 2
  · exact h6
  · exact Relation.EqvGen.trans _ _ _ h4 (st _ 5 2)
  · exact h11
  · exact Relation.EqvGen.trans _ _ _ h3 (st _ 8 0)
  · exact Relation.EqvGen.trans _ _ _ h5 (st _ 4 2)

lemma eqvGen_vtx_of_orb {g₁ g₂ : CellIdx} {k₁ k₂ : Fin 14}
    (h : vtxOrb g₁ k₁ = vtxOrb g₂ k₂) :
    Relation.EqvGen rdGluing.glueStep
      (mkPt g₁ (vtx k₁) (vtx_mem_rdCell k₁))
      (mkPt g₂ (vtx k₂) (vtx_mem_rdCell k₂)) := by
  set v₀ := vtxOrb g₁ k₁
  have hg₁ : g₁ = vtxCell v₀ k₁ := (vtxCell_vtxOrb g₁ k₁).symm
  have hg₂ : g₂ = vtxCell v₀ k₂ := by rw [show v₀ = vtxOrb g₂ k₂ from h, vtxCell_vtxOrb]
  rw [hg₁, hg₂]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (eqvGen_vtxCell v₀ k₁)) (eqvGen_vtxCell v₀ k₂)

/-- The 4-stratum structure of `D`: adjacent facets intersect along an edge segment; non-adjacent
facets are disjoint or meet in a single degree-4 vertex. -/
def oppFacet : Fin 12 → Fin 4 → Fin 12
  | 0, 0 => 6 | 0, 1 => 10 | 0, 2 => 8 | 0, 3 => 4
  | 1, 0 => 5 | 1, 1 => 8 | 1, 2 => 10 | 1, 3 => 7
  | 2, 0 => 4 | 2, 1 => 9 | 2, 2 => 11 | 2, 3 => 6
  | 3, 0 => 7 | 3, 1 => 11 | 3, 2 => 9 | 3, 3 => 5
  | 4, 0 => 9 | 4, 1 => 2 | 4, 2 => 0 | 4, 3 => 8
  | 5, 0 => 8 | 5, 1 => 1 | 5, 2 => 3 | 5, 3 => 9
  | 6, 0 => 10 | 6, 1 => 0 | 6, 2 => 2 | 6, 3 => 11
  | 7, 0 => 11 | 7, 1 => 3 | 7, 2 => 1 | 7, 3 => 10
  | 8, 0 => 1 | 8, 1 => 5 | 8, 2 => 4 | 8, 3 => 0
  | 9, 0 => 2 | 9, 1 => 4 | 9, 2 => 5 | 9, 3 => 3
  | 10, 0 => 0 | 10, 1 => 6 | 10, 2 => 7 | 10, 3 => 1
  | 11, 0 => 3 | 11, 1 => 7 | 11, 2 => 6 | 11, 3 => 2

lemma oppFacet_ne (f : Fin 12) (i : Fin 4) : oppFacet f i ≠ f := fun h => by
  have hb : (oppFacet f i == f) = false := by fin_cases f <;> fin_cases i <;> rfl
  exact Bool.false_ne_true (hb ▸ beq_iff_eq.mpr h)

lemma oppFacet_nrm_add (f : Fin 12) :
    nrm (oppFacet f 0) + nrm (oppFacet f 2) = nrm f ∧
    nrm (oppFacet f 1) + nrm (oppFacet f 3) = nrm f := by
  fin_cases f <;> constructor <;> apply euclid3_ext <;>
    norm_num [oppFacet, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma rdFacet_inter_side (f : Fin 12) (x : Euclid3) (hx : x ∈ rdFacet f)
    (f' : Fin 12) (hxf' : x ∈ rdFacet f') (hne : f' ≠ f) :
    (∃ k : Fin 14, x = vtx k) ∨
      ∃ (i : Fin 4) (τ : ℝ), f' = oppFacet f i ∧ 0 < τ ∧ τ < 1 ∧
        x = (1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1)) := by
  rcases (mem_rdFacet_iff f x).mp hx with ⟨s, t, hst, rfl⟩
  have hdot : ⟪nrm f + s • d1 f + t • d2 f, nrm f'⟫ = 2 := hxf'.2
  rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, _⟩
  have hcase : (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = -1 ∧ t = 0) ∨ (s = 0 ∧ t = -1) ∨
      (f' = oppFacet f 0 ∧ 0 < s ∧ 0 < t ∧ s + t = 1) ∨
      (f' = oppFacet f 1 ∧ s < 0 ∧ 0 < t ∧ -s + t = 1) ∨
      (f' = oppFacet f 2 ∧ s < 0 ∧ t < 0 ∧ -s - t = 1) ∨
      (f' = oppFacet f 3 ∧ 0 < s ∧ t < 0 ∧ s - t = 1) := by
    have hs0 := le_abs_self s; have hs1 := neg_le_abs s
    have ht0 := le_abs_self t; have ht1 := neg_le_abs t
    have hval : (f' = oppFacet f 0 ∧ s + t = 1) ∨ (f' = oppFacet f 1 ∧ -s + t = 1) ∨
        (f' = oppFacet f 2 ∧ -s - t = 1) ∨ (f' = oppFacet f 3 ∧ s - t = 1) ∨
        (s = 1 ∧ t = 0) ∨ (s = -1 ∧ t = 0) := by
      have hdots : (f' = oppFacet f 0 ∧ ⟪nrm f, nrm f'⟫ = 1 ∧ ⟪d1 f, nrm f'⟫ = 1 ∧ ⟪d2 f, nrm f'⟫ = 1) ∨
          (f' = oppFacet f 1 ∧ ⟪nrm f, nrm f'⟫ = 1 ∧ ⟪d1 f, nrm f'⟫ = -1 ∧ ⟪d2 f, nrm f'⟫ = 1) ∨
          (f' = oppFacet f 2 ∧ ⟪nrm f, nrm f'⟫ = 1 ∧ ⟪d1 f, nrm f'⟫ = -1 ∧ ⟪d2 f, nrm f'⟫ = -1) ∨
          (f' = oppFacet f 3 ∧ ⟪nrm f, nrm f'⟫ = 1 ∧ ⟪d1 f, nrm f'⟫ = 1 ∧ ⟪d2 f, nrm f'⟫ = -1) ∨
          (⟪nrm f, nrm f'⟫ = 0 ∧ ⟪d1 f, nrm f'⟫ = 2 ∧ ⟪d2 f, nrm f'⟫ = 0) ∨
          (⟪nrm f, nrm f'⟫ = 0 ∧ ⟪d1 f, nrm f'⟫ = -2 ∧ ⟪d2 f, nrm f'⟫ = 0) ∨
          (⟪nrm f, nrm f'⟫ = -1 ∧ |⟪d1 f, nrm f'⟫| ≤ 1 ∧ |⟪d2 f, nrm f'⟫| ≤ 1) ∨
          (⟪nrm f, nrm f'⟫ = -2 ∧ ⟪d1 f, nrm f'⟫ = 0 ∧ ⟪d2 f, nrm f'⟫ = 0) := by
        clear * - hne
        have hd1 : 2 * ⟪d1 f, nrm f'⟫ =
            ((dotZ (vtxZ (fVert f 0)) (nrmZ f') - dotZ (vtxZ (fVert f 2)) (nrmZ f') : ℤ) : ℝ) := by
          simp only [d1, inner_smul_left, inner_sub_left, conj_trivial, inner_vtx_nrm]
          push_cast; ring
        have hd2 : 2 * ⟪d2 f, nrm f'⟫ =
            ((dotZ (vtxZ (fVert f 1)) (nrmZ f') - dotZ (vtxZ (fVert f 3)) (nrmZ f') : ℤ) : ℝ) := by
          simp only [d2, inner_smul_left, inner_sub_left, conj_trivial, inner_vtx_nrm]
          push_cast; ring
        set a : ℤ := dotZ (nrmZ f) (nrmZ f')
        set b : ℤ := dotZ (vtxZ (fVert f 0)) (nrmZ f') - dotZ (vtxZ (fVert f 2)) (nrmZ f')
        set c : ℤ := dotZ (vtxZ (fVert f 1)) (nrmZ f') - dotZ (vtxZ (fVert f 3)) (nrmZ f')
        have hZb : (f' == f ||
            ((f' == oppFacet f 0 && (a == 1 && (b == 2 && c == 2))) ||
            ((f' == oppFacet f 1 && (a == 1 && (b == -2 && c == 2))) ||
            ((f' == oppFacet f 2 && (a == 1 && (b == -2 && c == -2))) ||
            ((f' == oppFacet f 3 && (a == 1 && (b == 2 && c == -2))) ||
            ((a == 0 && (b == 4 && c == 0)) || ((a == 0 && (b == -4 && c == 0)) ||
            ((a == -1 && ((b == -2 || b == 0 || b == 2) && (c == -2 || c == 0 || c == 2))) ||
            (a == -2 && (b == 0 && c == 0)))))))))) = true := by
          fin_cases f <;> fin_cases f' <;> rfl
        have hZ : (f' = oppFacet f 0 ∧ a = 1 ∧ b = 2 ∧ c = 2) ∨
            (f' = oppFacet f 1 ∧ a = 1 ∧ b = -2 ∧ c = 2) ∨
            (f' = oppFacet f 2 ∧ a = 1 ∧ b = -2 ∧ c = -2) ∨
            (f' = oppFacet f 3 ∧ a = 1 ∧ b = 2 ∧ c = -2) ∨
            (a = 0 ∧ b = 4 ∧ c = 0) ∨ (a = 0 ∧ b = -4 ∧ c = 0) ∨
            (a = -1 ∧ -2 ≤ b ∧ b ≤ 2 ∧ -2 ≤ c ∧ c ≤ 2) ∨
            (a = -2 ∧ b = 0 ∧ c = 0) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hZb
          rcases hZb with rfl | h | h | h | h | h | h | ⟨ha, hb, hc⟩ | h
          · exact False.elim (hne rfl)
          · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
          · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, ?_, ?_, ?_, ?_⟩)))))) <;>
              (rcases hb with (hb | hb) | hb <;> rcases hc with (hc | hc) | hc <;> omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        rw [inner_nrm_nrm]
        rcases hZ with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩ |
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨e, by exact_mod_cast h1, by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩
        · exact Or.inr (Or.inl ⟨e, by exact_mod_cast h1, by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e, by exact_mod_cast h1, by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, by exact_mod_cast h1, by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1,
            by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1,
            by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩)))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h1,
            abs_le.mpr ?_, abs_le.mpr ?_⟩))))))
          · have l1 : (-2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
            have l2 : (b : ℝ) ≤ 2 := by exact_mod_cast h3
            exact ⟨by linarith, by linarith⟩
          · have l1 : (-2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h4
            have l2 : (c : ℝ) ≤ 2 := by exact_mod_cast h5
            exact ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast h1,
            by rw [h2] at hd1; norm_num at hd1; linarith,
            by rw [h3] at hd2; norm_num at hd2; linarith⟩))))))
      simp only [inner_add_left, inner_smul_left, conj_trivial] at hdot
      rcases hdots with ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩ |
        ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rw [a, b, c] at hdot; exact Or.inl ⟨e, by linarith⟩
      · rw [a, b, c] at hdot; exact Or.inr (Or.inl ⟨e, by linarith⟩)
      · rw [a, b, c] at hdot; exact Or.inr (Or.inr (Or.inl ⟨e, by linarith⟩))
      · rw [a, b, c] at hdot; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, by linarith⟩)))
      · rw [a, b, c] at hdot; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
      · rw [a, b, c] at hdot; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))))
      · exfalso
        have h1 : s * ⟪d1 f, nrm f'⟫ ≤ |s| := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg s) b)
        have h2 : t * ⟪d2 f, nrm f'⟫ ≤ |t| := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) c)
        linarith
      · exfalso; rw [a, b, c] at hdot; linarith
    rcases hval with ⟨hf', he⟩ | ⟨hf', he⟩ | ⟨hf', he⟩ | ⟨hf', he⟩ | h1 | h2
    · have hs : 0 ≤ s := by linarith
      have ht : 0 ≤ t := by linarith
      rcases eq_or_lt_of_le hs with rfl | hs'
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · rcases eq_or_lt_of_le ht with rfl | ht'
        · exact Or.inl ⟨by linarith, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf', hs', ht', he⟩))))
    · have hs : s ≤ 0 := by linarith
      have ht : 0 ≤ t := by linarith
      rcases eq_or_lt_of_le hs with rfl | hs'
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · rcases eq_or_lt_of_le ht with rfl | ht'
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf', hs', ht', he⟩)))))
    · have hs : s ≤ 0 := by linarith
      have ht : t ≤ 0 := by linarith
      rcases eq_or_lt_of_le hs with rfl | hs'
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩)))
      · rcases eq_or_lt_of_le ht with rfl | ht'
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf', hs', ht', he⟩))))))
    · have hs : 0 ≤ s := by linarith
      have ht : t ≤ 0 := by linarith
      rcases eq_or_lt_of_le hs with rfl | hs'
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩)))
      · rcases eq_or_lt_of_le ht with rfl | ht'
        · exact Or.inl ⟨by linarith, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf', hs', ht', he⟩))))))
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨hf', hs, ht, he⟩ | ⟨hf', hs, ht, he⟩ | ⟨hf', hs, ht, he⟩ | ⟨hf', hs, ht, he⟩
  · exact Or.inl ⟨fVert f 0, by simpa using hq0.symm⟩
  · exact Or.inl ⟨fVert f 1, by simpa using htp.symm⟩
  · exact Or.inl ⟨fVert f 2, by simpa [sub_eq_add_neg] using hq2.symm⟩
  · exact Or.inl ⟨fVert f 3, by simpa [sub_eq_add_neg] using htm.symm⟩
  · refine Or.inr ⟨0, t, hf', ht, by linarith, ?_⟩
    rw [show (0 : Fin 4) + 1 = 1 from rfl, hq0, htp, show s = 1 - t by linarith]; module
  · refine Or.inr ⟨1, -s, hf', by linarith, by linarith, ?_⟩
    rw [show (1 : Fin 4) + 1 = 2 from rfl, htp, hq2, show t = 1 + s by linarith]; module
  · refine Or.inr ⟨2, -t, hf', by linarith, by linarith, ?_⟩
    rw [show (2 : Fin 4) + 1 = 3 from rfl, hq2, htm, show s = -1 - t by linarith]; module
  · refine Or.inr ⟨3, s, hf', hs, by linarith, ?_⟩
    rw [show (3 : Fin 4) + 1 = 0 from rfl, htm, hq0, show t = s - 1 by linarith]; module

lemma edge_interior_facets (f : Fin 12) (i : Fin 4) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    (f' : Fin 12) :
    (1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1)) ∈ rdFacet f' ↔
      f' = f ∨ f' = oppFacet f i := by
  set u := vtx (fVert f i)
  set w := vtx (fVert f (i + 1))
  have hmem : (1 - τ) • u + τ • w ∈ rdCell :=
    convex_rdCell (vtx_mem_rdCell _) (vtx_mem_rdCell _) (by linarith) (by linarith) (by ring)
  simp only [rdFacet, mem_ofPred, hmem, true_and, inner_add_left, inner_smul_left, conj_trivial]
  have hu : ⟪u, nrm f'⟫ ≤ 2 := vtx_mem_rdCell _ f'
  have hw : ⟪w, nrm f'⟫ ≤ 2 := vtx_mem_rdCell _ f'
  have hiff : (1 - τ) * ⟪u, nrm f'⟫ + τ * ⟪w, nrm f'⟫ = 2 ↔
      ⟪u, nrm f'⟫ = 2 ∧ ⟪w, nrm f'⟫ = 2 :=
    ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun ⟨h2, h3⟩ => by rw [h2, h3]; ring⟩
  rw [hiff]
  clear hmem hu hw hiff h0 h1
  change (⟪vtx (fVert f i), nrm f'⟫ = 2 ∧ ⟪vtx (fVert f (i + 1)), nrm f'⟫ = 2) ↔
    f' = f ∨ f' = oppFacet f i
  rw [inner_vtx_nrm, inner_vtx_nrm, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
    Int.cast_inj, Int.cast_inj]
  have hb : (dotZ (vtxZ (fVert f i)) (nrmZ f') == 2 &&
      dotZ (vtxZ (fVert f (i + 1))) (nrmZ f') == 2) =
      (f' == f || f' == oppFacet f i) := by
    fin_cases f <;> fin_cases i <;> fin_cases f' <;> rfl
  have hiff : (dotZ (vtxZ (fVert f i)) (nrmZ f') == 2 &&
      dotZ (vtxZ (fVert f (i + 1))) (nrmZ f') == 2) = true ↔
      (f' == f || f' == oppFacet f i) = true := by rw [hb]
  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hiff

lemma fVert_mem_oppFacet (f : Fin 12) (i : Fin 4) :
    vtx (fVert f i) ∈ rdFacet (oppFacet f i) ∧
    vtx (fVert f (i + 1)) ∈ rdFacet (oppFacet f i) := by
  have h : dotZ (vtxZ (fVert f i)) (nrmZ (oppFacet f i)) = 2 ∧
      dotZ (vtxZ (fVert f (i + 1))) (nrmZ (oppFacet f i)) = 2 :=
    ⟨by fin_cases f <;> fin_cases i <;> rfl, by fin_cases f <;> fin_cases i <;> rfl⟩
  exact ⟨⟨vtx_mem_rdCell _, by rw [inner_vtx_nrm, h.1]; norm_num⟩,
    ⟨vtx_mem_rdCell _, by rw [inner_vtx_nrm, h.2]; norm_num⟩⟩

lemma glueCLM_vtx_iff (f : Fin 12) (x : Euclid3) (k : Fin 14) :
    x ∈ rdFacet f ∧ glueCLM f x = vtx k ↔ ∃ i : Fin 4, x = vtx (fVert f i) ∧ k = fVert f (sigmaSwap i) := by
  constructor
  · rintro ⟨hx, hgx⟩
    have hx' : x = glueCLM f (vtx k) := by rw [← hgx, glueCLM_invol]
    have hvk : vtx k ∈ rdFacet f := hgx ▸ glueCLM_mapsTo f hx
    have hi : ∃ j : Fin 4, k = fVert f j := by
      rcases (vtx_nrm_eq_two_iff k f).mp hvk.2 with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    rcases hi with ⟨j, rfl⟩
    refine ⟨sigmaSwap j, ?_, ?_⟩
    · rw [hx', glueCLM_fVert]
    · fin_cases j <;> rfl
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨fVert_mem_rdFacet f i, glueCLM_fVert f i⟩

/-- Side swap under `glueCLM f`: side `0` is fixed, side `2` is fixed, and `1 <-> 3` swap. -/
def sideTwist : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1

/-- Direct 4-step edge cycle identity on both cells and points. -/
def edgeF2 (f : Fin 12) (i : Fin 4) : Fin 12 :=
  let f₁ := oppFacet f (sideTwist i)
  oppFacet f₁ (sideTwist (sigmaSwap (sideTwist i)))

lemma edge_cycle_props (f : Fin 12) (i : Fin 4) :
    let f₁ := oppFacet f (sideTwist i)
    let f₂ := edgeF2 f i
    let f₃ := oppFacet f i
    (∀ g : CellIdx, act (act (act (act g f) f₁) f₂) f₃ = g) ∧
    (∀ τ : ℝ,
      let x := (1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1))
      glueCLM f₁ (glueCLM f x) = glueCLM f₂ (glueCLM f₃ x) ∧
      (0 < τ → τ < 1 →
        glueCLM f x ∈ rdFacet f₁ ∧
        glueCLM f₃ x ∈ rdFacet f₂ ∧
        (∀ f' : Fin 12, glueCLM f x ∈ rdFacet f' ↔ f' = f ∨ f' = f₁) ∧
        (∀ f' : Fin 12, glueCLM f₃ x ∈ rdFacet f' ↔ f' = f₃ ∨ f' = f₂))) := by
  set f₁ := oppFacet f (sideTwist i)
  set j₁ := sigmaSwap (sideTwist i)
  set f₂ := edgeF2 f i
  set j₂ := sigmaSwap (sideTwist j₁)
  set f₃ := oppFacet f i
  set j₃ := sigmaSwap i
  have hact : ∀ g : CellIdx, act (act (act (act g f) f₁) f₂) f₃ = g := fun ⟨e, x₀, x₁, y⟩ => by
    have hu0 : (xor (u2 f).1 (xor (u2 f₁).1 (xor (u2 f₂).1 (u2 f₃).1))) = false := by
      dsimp only [f₁, f₂, f₃, edgeF2]; fin_cases f <;> fin_cases i <;> rfl
    have hu1 : (xor (u2 f).2 (xor (u2 f₁).2 (xor (u2 f₂).2 (u2 f₃).2))) = false := by
      dsimp only [f₁, f₂, f₃, edgeF2]; fin_cases f <;> fin_cases i <;> rfl
    have hmod : f₃.1 / 4 + f₁.1 / 4 ≡ f₂.1 / 4 + f.1 / 4 [MOD 3] := by
      dsimp only [f₁, f₂, f₃, edgeF2]; fin_cases f <;> fin_cases i <;> rfl
    have hv : v3 f₃ + v3 f₁ = v3 f₂ + v3 f := by
      simpa only [v3, Nat.cast_add] using (ZMod.natCast_eq_natCast_iff _ _ 3).mpr hmod
    simp only [act, Bool.not_not, Bool.xor_assoc, hu0, hu1, Bool.xor_false]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    linear_combination hv
  have hj₁ : fVert f₁ j₁ = fVert f (sigmaSwap i) ∧
      fVert f₁ (j₁ + 1) = fVert f (sigmaSwap (i + 1)) ∧ oppFacet f₁ j₁ = f :=
    ⟨by dsimp only [f₁, j₁]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₁, j₁]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₁, j₁]; fin_cases f <;> fin_cases i <;> rfl⟩
  have hj₃ : fVert f₃ j₃ = fVert f (i + 1) ∧ fVert f₃ (j₃ + 1) = fVert f i ∧
      oppFacet f₃ (sideTwist j₃) = f₂ :=
    ⟨by dsimp only [f₃, j₃]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₃, j₃]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₃, j₃, f₂, j₁, f₁, edgeF2]; fin_cases f <;> fin_cases i <;> rfl⟩
  have hj₂ : fVert f₂ j₂ = fVert f₁ (sigmaSwap j₁) ∧
      fVert f₂ (j₂ + 1) = fVert f₁ (sigmaSwap (j₁ + 1)) ∧
      fVert f₂ (sigmaSwap j₂) = fVert f₃ (sigmaSwap (j₃ + 1)) ∧
      fVert f₂ (sigmaSwap (j₂ + 1)) = fVert f₃ (sigmaSwap j₃) :=
    ⟨by dsimp only [f₂, j₂, f₁, j₁, edgeF2]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₂, j₂, f₁, j₁, edgeF2]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₂, j₂, f₁, j₁, f₃, j₃, edgeF2]; fin_cases f <;> fin_cases i <;> rfl,
     by dsimp only [f₂, j₂, f₁, j₁, f₃, j₃, edgeF2]; fin_cases f <;> fin_cases i <;> rfl⟩
  have hg0 : glueCLM f₁ (glueCLM f (vtx (fVert f i))) =
      glueCLM f₂ (glueCLM f₃ (vtx (fVert f i))) := by
    rw [glueCLM_fVert, ← hj₁.1, glueCLM_fVert, ← hj₃.2.1, glueCLM_fVert,
      ← hj₂.2.2.1, glueCLM_fVert, sigmaSwap_invol j₂, hj₂.1]
  have hg1 : glueCLM f₁ (glueCLM f (vtx (fVert f (i + 1)))) =
      glueCLM f₂ (glueCLM f₃ (vtx (fVert f (i + 1)))) := by
    rw [glueCLM_fVert, ← hj₁.2.1, glueCLM_fVert, ← hj₃.1, glueCLM_fVert,
      ← hj₂.2.2.2, glueCLM_fVert, sigmaSwap_invol (j₂ + 1), hj₂.2.1]
  refine ⟨hact, fun τ => ?_⟩
  have hgx : glueCLM f ((1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1))) =
      (1 - τ) • vtx (fVert f₁ j₁) + τ • vtx (fVert f₁ (j₁ + 1)) := by
    simp only [map_add, map_smul, glueCLM_fVert, hj₁.1, hj₁.2.1]
  have hg3x : glueCLM f₃ ((1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1))) =
      (1 - (1 - τ)) • vtx (fVert f₃ (sigmaSwap j₃)) +
        (1 - τ) • vtx (fVert f₃ (sigmaSwap (j₃ + 1))) := by
    rw [← hj₃.2.1, ← hj₃.1]
    simp only [map_add, map_smul, glueCLM_fVert]; module
  have hst_j₃ : fVert f₃ (sigmaSwap j₃) = fVert f₃ (sideTwist j₃) ∧
      fVert f₃ (sigmaSwap (j₃ + 1)) = fVert f₃ (sideTwist j₃ + 1) ∨
      fVert f₃ (sigmaSwap (j₃ + 1)) = fVert f₃ (sideTwist j₃) ∧
      fVert f₃ (sigmaSwap j₃) = fVert f₃ (sideTwist j₃ + 1) := by
    dsimp only [j₃]; fin_cases i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨by simp only [map_add, map_smul, hg0, hg1], fun h0 h1 => ?_⟩
  have hmem1 : ∀ f', glueCLM f ((1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1))) ∈
      rdFacet f' ↔ f' = f ∨ f' = f₁ := fun f' => by
    rw [hgx, edge_interior_facets f₁ j₁ h0 h1, hj₁.2.2, or_comm]
  have hmem3 : ∀ f', glueCLM f₃ ((1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1))) ∈
      rdFacet f' ↔ f' = f₃ ∨ f' = f₂ := fun f' => by
    rw [hg3x]
    rcases hst_j₃ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, edge_interior_facets f₃ (sideTwist j₃) (by linarith) (by linarith), hj₃.2.2]
    · rw [e1, e2, show (1 - (1 - τ)) • vtx (fVert f₃ (sideTwist j₃ + 1)) +
          (1 - τ) • vtx (fVert f₃ (sideTwist j₃)) =
          (1 - τ) • vtx (fVert f₃ (sideTwist j₃)) + τ • vtx (fVert f₃ (sideTwist j₃ + 1)) by module,
        edge_interior_facets f₃ (sideTwist j₃) h0 h1, hj₃.2.2]
  exact ⟨(hmem1 f₁).mpr (Or.inr rfl), (hmem3 f₂).mpr (Or.inr rfl), hmem1, hmem3⟩

lemma edge_four_cells_distinct (g : CellIdx) (f : Fin 12) (i : Fin 4) :
    let f₁ := oppFacet f (sideTwist i)
    let f₃ := oppFacet f i
    g ≠ act g f ∧ g ≠ act (act g f) f₁ ∧ g ≠ act g f₃ ∧
    act g f ≠ act (act g f) f₁ ∧ act g f ≠ act g f₃ ∧
    act (act g f) f₁ ≠ act g f₃ := by
  set f₁ := oppFacet f (sideTwist i)
  set f₂ := edgeF2 f i
  set f₃ := oppFacet f i
  have hne_f3 : f ≠ f₃ := (oppFacet_ne f i).symm
  have hne_f1 : f₁ ≠ f := oppFacet_ne f (sideTwist i)
  refine ⟨(act_ne_self g f).symm, ?_, (act_ne_self g f₃).symm,
    (act_ne_self (act g f) f₁).symm, fun h => hne_f3 (act_inj g h), ?_⟩
  · intro he
    have := congrArg (fun z => act z f₁) he
    rw [act_invol] at this
    exact hne_f1 (act_inj g this)
  · intro he
    have hcyc := congrArg (fun z => act z f₃) ((edge_cycle_props f i).1 g)
    rw [act_invol] at hcyc
    rw [← hcyc] at he
    exact (act_ne_self (act (act g f) f₁) f₂).symm he

/-- Explicit finite closed description of `EqvGen rdGluing.glueStep`. -/
def rdRel (p q : rdGluing.CellPoint) : Prop :=
  (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨
  (∃ f : Fin 12, p.2.1 ∈ rdFacet f ∧ q.1 = act p.1 f ∧ q.2.1 = glueCLM f p.2.1) ∨
  (∃ f₁ f₂ : Fin 12, p.2.1 ∈ rdFacet f₁ ∧ glueCLM f₁ p.2.1 ∈ rdFacet f₂ ∧
    q.1 = act (act p.1 f₁) f₂ ∧ q.2.1 = glueCLM f₂ (glueCLM f₁ p.2.1)) ∨
  (∃ k₁ k₂ : Fin 14, p.2.1 = vtx k₁ ∧ q.2.1 = vtx k₂ ∧ vtxOrb p.1 k₁ = vtxOrb q.1 k₂)

lemma rdRel_refl (p : rdGluing.CellPoint) : rdRel p p :=
  Or.inl ⟨rfl, rfl⟩

lemma rdRel_symm {p q : rdGluing.CellPoint} (h : rdRel p q) : rdRel q p := by
  rcases h with ⟨h1, h2⟩ | ⟨f, hx, hg, hy⟩ | ⟨f₁, f₂, hx1, hx2, hg, hy⟩ | ⟨k₁, k₂, hx, hy, ho⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inl ⟨f, hy ▸ glueCLM_mapsTo f hx, by rw [hg]; exact (act_invol p.1 f).symm,
      by rw [hy]; exact (glueCLM_invol f p.2.1).symm⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨f₂, f₁, hy ▸ glueCLM_mapsTo f₂ hx2,
      by rw [hy, glueCLM_invol]; exact glueCLM_mapsTo f₁ hx1,
      by rw [hg, act_invol (act p.1 f₁) f₂, act_invol p.1 f₁],
      by rw [hy, glueCLM_invol, glueCLM_invol]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k₂, k₁, hy, hx, ho.symm⟩))

lemma rdRel_step_right {p q r : rdGluing.CellPoint} (hpq : rdRel p q)
    (hqr : rdGluing.glueStep q r) : rdRel p r := by
  rcases hqr with ⟨f0, hqf0, hrg, hry⟩
  let f : Fin 12 := f0; have hqf : q.2.1 ∈ rdFacet f := hqf0
  change r.1 = act q.1 f at hrg; change r.2.1 = glueCLM f q.2.1 at hry; clear_value f; clear f0 hqf0
  have hstep : r.1 = act q.1 f ∧ r.2.1 = glueCLM f q.2.1 := ⟨hrg, hry⟩
  clear hrg hry
  rcases hstep with ⟨hrg, hry⟩
  rcases hpq with ⟨h1, h2⟩ | ⟨f₁, hpf₁, hqg, hqy⟩ | ⟨f₁, f₂, hpf₁, hpf₂, hqg, hqy⟩ |
    ⟨k₁, k₂, hpx, hqx, ho⟩
  · exact Or.inr (Or.inl ⟨f, h2 ▸ hqf, h1 ▸ hrg, h2 ▸ hry⟩)
  · by_cases hff : f = f₁
    · exact Or.inl ⟨by rw [hrg, hff, hqg]; exact (act_invol p.1 f₁).symm,
        by rw [hry, hff, hqy, glueCLM_invol]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨f₁, f, hpf₁, hqy ▸ hqf, hqg ▸ hrg, hqy ▸ hry⟩))
  · by_cases hff₂ : f = f₂
    · subst hff₂
      exact Or.inr (Or.inl ⟨f₁, hpf₁, by rw [hrg, hqg]; exact act_invol (act p.1 f₁) f, by rw [hry, hqy, glueCLM_invol]⟩)
    · have hq2 : q.2.1 ∈ rdFacet f₂ := hqy ▸ glueCLM_mapsTo f₂ hpf₂
      rcases rdFacet_inter_side f₂ q.2.1 hq2 f hqf hff₂ with ⟨k, hqk⟩ | ⟨i, τ, hff, h0, h1, hqe⟩
      · rcases (glueCLM_vtx_iff f₂ _ k).mp ⟨hpf₂, hqy.symm.trans hqk⟩ with ⟨i₂, hgm, rfl⟩
        rcases (glueCLM_vtx_iff f₁ _ _).mp ⟨hpf₁, hgm⟩ with ⟨i₁, hpx, hk₁⟩
        have hfk : ∃ j : Fin 4, fVert f₂ (sigmaSwap i₂) = fVert f j := by
          rcases (vtx_nrm_eq_two_iff _ f).mp (hqk ▸ hqf).2 with h | h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        rcases hfk with ⟨j, hj⟩
        refine Or.inr (Or.inr (Or.inr ⟨fVert f₁ i₁, fVert f (sigmaSwap j), hpx, ?_, ?_⟩))
        · rw [hry, hqk, hj, glueCLM_fVert]
        · have hs1 := vtxOrb_step p.1 f₁ i₁
          rw [hrg, vtxOrb_step q.1 f j, ← hj, hqg, vtxOrb_step (act p.1 f₁) f₂ i₂, hk₁, hs1]
      · -- q is on interior of edge (f₂, i), with f = oppFacet f₂ i!
        rcases edge_cycle_props f₂ i with ⟨hcyc, hpt⟩
        rcases hpt τ with ⟨hpt_eq, hpt_in⟩
        rcases hpt_in h0 h1 with ⟨_, hgf3, hiff1, _⟩
        have hgm : glueCLM f₂ q.2.1 = glueCLM f₁ p.2.1 := by rw [hqy, glueCLM_invol]
        have hf₁_or : f₁ = f₂ ∨ f₁ = oppFacet f₂ (sideTwist i) := by
          apply (hiff1 f₁).mp
          rw [← hqe, hgm]
          exact glueCLM_mapsTo f₁ hpf₁
        rcases hf₁_or with rfl | hf₁eq
        · -- f₁ = f₂: p = q, so r is 1 step from p!
          exact Or.inr (Or.inl ⟨f, by rwa [hqy, glueCLM_invol] at hqf,
            by rw [hrg, hqg, act_invol p.1 f₁], by rw [hry, hqy, glueCLM_invol]⟩)
        · set f₂' := edgeF2 f₂ i
          have hp_eq : p.2.1 = glueCLM f₂' (glueCLM f q.2.1) := by
            have := congrArg (glueCLM f₁) hgm
            rw [glueCLM_invol, hf₁eq, hqe, hpt_eq, ← hff, ← hqe] at this
            exact this.symm
          have hr_eq : r.2.1 = glueCLM f₂' p.2.1 := by
            rw [hp_eq, glueCLM_invol, hry]
          have hp_in : p.2.1 ∈ rdFacet f₂' := by
            rw [hp_eq]; apply glueCLM_mapsTo f₂'
            rw [hff, hqe]; exact hgf3
          have hrg_eq : r.1 = act p.1 f₂' := by
            have hqp : p.1 = act (act q.1 f₂) (oppFacet f₂ (sideTwist i)) := by
              rw [hqg, hf₁eq, act_invol (act p.1 (oppFacet f₂ (sideTwist i))) f₂,
                act_invol p.1 (oppFacet f₂ (sideTwist i))]
            have hp2 : act (act p.1 f₂') f = q.1 := by
              simpa only [← hqp, ← hff, f₂'] using hcyc q.1
            rw [hrg, ← hp2, act_invol (act p.1 f₂') f]
          exact Or.inr (Or.inl ⟨f₂', hp_in, hrg_eq, hr_eq⟩)
  · have hfk : ∃ j : Fin 4, k₂ = fVert f j := by
      rcases (vtx_nrm_eq_two_iff k₂ f).mp (hqx ▸ hqf).2 with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    rcases hfk with ⟨j, rfl⟩
    refine Or.inr (Or.inr (Or.inr ⟨k₁, fVert f (sigmaSwap j), hpx, ?_, ?_⟩))
    · rw [hry, hqx, glueCLM_fVert]
    · rw [hrg, vtxOrb_step q.1 f j, ho]

lemma rdRel_eq_eqvGen (p q : rdGluing.CellPoint) :
    Relation.EqvGen rdGluing.glueStep p q ↔ rdRel p q := by
  constructor
  · intro h
    have htrans : ∀ a b c, rdRel a b → Relation.EqvGen rdGluing.glueStep b c → rdRel a c := by
      intro a b c hab hbc
      induction hbc generalizing a with
      | rel x y hxy => exact rdRel_step_right hab hxy
      | refl _ => exact hab
      | symm x y _ ih =>
        have hxy : rdRel x y := ih x (rdRel_refl x)
        have htr : ∀ u v w, rdRel u v → rdRel v w → rdRel u w := by
          intro u v w huv hvw
          rcases hvw with ⟨e1, e2⟩ | ⟨f, hx, hg, hy⟩ | ⟨f₁, f₂, hx1, hx2, hg, hy⟩ |
            ⟨j₁, j₂, hvj, hwj, horb⟩
          · exact (Sigma.ext e1 (heq_of_eq (Subtype.ext e2))) ▸ huv
          · exact rdRel_step_right huv ⟨f, hx, hg, hy⟩
          · have hmid : rdRel u ⟨act v.1 f₁, ⟨glueCLM f₁ v.2.1, (glueCLM_mapsTo f₁ hx1).1⟩⟩ :=
              rdRel_step_right huv ⟨f₁, hx1, rfl, rfl⟩
            exact rdRel_step_right hmid ⟨f₂, hx2, hg, hy⟩
          · rcases huv with ⟨e1, e2⟩ | ⟨f, huf, hvg, hvy⟩ | ⟨f₁, f₂, huf1, huf2, hvg, hvy⟩ |
              ⟨m₁, m₂, hum, hvm, hmo⟩
            · exact Or.inr (Or.inr (Or.inr ⟨j₁, j₂, e2.trans hvj, hwj,
                (congrArg (fun z => vtxOrb z j₁) e1).trans horb⟩))
            · rcases (glueCLM_vtx_iff f u.2.1 j₁).mp ⟨huf, hvy.symm.trans hvj⟩ with ⟨s, hus, hjs⟩
              refine Or.inr (Or.inr (Or.inr ⟨fVert f s, j₂, hus, hwj, ?_⟩))
              rw [← horb, hvg, hjs, vtxOrb_step u.1 f s]
            · rcases (glueCLM_vtx_iff f₂ (glueCLM f₁ u.2.1) j₁).mp ⟨huf2, hvy.symm.trans hvj⟩
                with ⟨s₂, hus₂, hjs₂⟩
              rcases (glueCLM_vtx_iff f₁ u.2.1 (fVert f₂ s₂)).mp ⟨huf1, hus₂⟩ with ⟨s₁, hus₁, hjs₁⟩
              refine Or.inr (Or.inr (Or.inr ⟨fVert f₁ s₁, j₂, hus₁, hwj, ?_⟩))
              rw [← horb, hvg, hjs₂, vtxOrb_step (act u.1 f₁) f₂ s₂, hjs₁, vtxOrb_step u.1 f₁ s₁]
            · have hm : m₂ = j₁ := vtx_inj (hvm.symm.trans hvj)
              exact Or.inr (Or.inr (Or.inr ⟨m₁, j₂, hum, hwj, hmo.trans (hm ▸ horb)⟩))
        exact htr a y x hab (rdRel_symm hxy)
      | trans _ _ _ _ _ ih1 ih2 => exact ih2 a (ih1 a hab)
    exact htrans p p q (rdRel_refl p) h
  · rintro (⟨h1, h2⟩ | ⟨f, hx, hg, hy⟩ | ⟨f₁, f₂, hx1, hx2, hg, hy⟩ | ⟨k₁, k₂, hx, hy, ho⟩)
    · rcases p with ⟨gp, xp, hxp⟩; rcases q with ⟨gq, xq, hxq⟩
      cases h1; cases Subtype.ext h2; exact Relation.EqvGen.refl _
    · rcases p with ⟨gp, xp, hxp⟩; rcases q with ⟨gq, xq, hxq⟩
      dsimp at hx hg hy; subst hg; subst hy
      exact eqvGen_step gp f xp hx
    · rcases p with ⟨gp, xp, hxp⟩; rcases q with ⟨gq, xq, hxq⟩
      dsimp at hx1 hx2 hg hy; subst hg; subst hy
      exact Relation.EqvGen.trans _ _ _ (eqvGen_step gp f₁ xp hx1) (eqvGen_step _ f₂ _ hx2)
    · rcases p with ⟨gp, xp, hxp⟩; rcases q with ⟨gq, xq, hxq⟩
      dsimp at hx hy ho; subst hx; subst hy
      exact eqvGen_vtx_of_orb ho

lemma isClosed_rdFacet (f : Fin 12) : IsClosed (rdFacet f) :=
  isClosed_rdCell.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

lemma isClosed_rdRel : IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint | rdRel pq.1 pq.2} := by
  have hopen_fst : ∀ g₀ : CellIdx, IsOpen {p : rdGluing.CellPoint | p.1 = g₀} := fun g₀ => by
    rw [isOpen_sigma_iff]; intro g
    by_cases h : g = g₀
    · convert isOpen_univ; ext _; exact iff_of_true h trivial
    · convert isOpen_empty; ext _; exact iff_of_false h False.elim
  have heqG2 : ∀ ψ₁ ψ₂ : CellIdx → CellIdx,
      IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint | ψ₁ pq.1.1 = ψ₂ pq.2.1} := by
    intro ψ₁ ψ₂; rw [← isOpen_compl_iff]
    have hco : {pq : rdGluing.CellPoint × rdGluing.CellPoint | ψ₁ pq.1.1 = ψ₂ pq.2.1}ᶜ =
        ⋃ (g₁ : CellIdx) (g₂ : CellIdx) (_ : ψ₁ g₁ ≠ ψ₂ g₂),
          ({p : rdGluing.CellPoint | p.1 = g₁} ×ˢ {q : rdGluing.CellPoint | q.1 = g₂}) := by
      ext ⟨p, q⟩
      simp only [mem_compl_iff, mem_ofPred, mem_iUnion, mem_prod]
      exact ⟨fun h => ⟨p.1, q.1, h, rfl, rfl⟩, by rintro ⟨g₁, g₂, h, rfl, rfl⟩; exact h⟩
    rw [hco]
    exact isOpen_iUnion fun g₁ => isOpen_iUnion fun g₂ => isOpen_iUnion fun _ =>
      (hopen_fst g₁).prod (hopen_fst g₂)
  have hx1 : Continuous (fun pq : rdGluing.CellPoint × rdGluing.CellPoint => pq.1.2.1) := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hpre : (fun pq : rdGluing.CellPoint × rdGluing.CellPoint => pq.1.2.1) ⁻¹' S =
        ((fun p : rdGluing.CellPoint => p.2.1) ⁻¹' S) ×ˢ univ := by ext ⟨p, q⟩; simp
    rw [hpre]
    refine IsClosed.prod ?_ isClosed_univ
    rw [isClosed_sigma_iff]
    exact fun _ => hS.preimage continuous_subtype_val
  have hx2 : Continuous (fun pq : rdGluing.CellPoint × rdGluing.CellPoint => pq.2.2.1) :=
    hx1.comp continuous_swap
  have heqG : ∀ φ : CellIdx → CellIdx,
      IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint | pq.2.1 = φ pq.1.1} :=
    fun φ => by
      have : {pq : rdGluing.CellPoint × rdGluing.CellPoint | pq.2.1 = φ pq.1.1} =
          {pq | φ pq.1.1 = pq.2.1} := by ext pq; exact eq_comm
      rw [this]; exact heqG2 φ id
  refine IsClosed.union ?_ (IsClosed.union ?_ (IsClosed.union ?_ ?_))
  · exact (heqG2 id id).inter (isClosed_eq hx1 hx2)
  · have he : {pq : rdGluing.CellPoint × rdGluing.CellPoint |
        ∃ f : Fin 12, pq.1.2.1 ∈ rdFacet f ∧ pq.2.1 = act pq.1.1 f ∧
          pq.2.2.1 = glueCLM f pq.1.2.1} =
        ⋃ f : Fin 12, ((fun pq : rdGluing.CellPoint × rdGluing.CellPoint => pq.1.2.1) ⁻¹' rdFacet f) ∩
          ({pq | pq.2.1 = act pq.1.1 f} ∩ {pq | pq.2.2.1 = glueCLM f pq.1.2.1}) := by
      ext pq; simp only [mem_ofPred, mem_iUnion, mem_inter_iff, mem_preimage]
    change IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint |
      ∃ f : Fin 12, pq.1.2.1 ∈ rdFacet f ∧ pq.2.1 = act pq.1.1 f ∧ pq.2.2.1 = glueCLM f pq.1.2.1}
    rw [he]
    exact isClosed_iUnion_of_finite fun f =>
      ((isClosed_rdFacet f).preimage hx1).inter
        ((heqG (fun g => act g f)).inter (isClosed_eq hx2 ((glueCLM f).continuous.comp hx1)))
  · have he : {pq : rdGluing.CellPoint × rdGluing.CellPoint |
        ∃ f₁ f₂ : Fin 12, pq.1.2.1 ∈ rdFacet f₁ ∧ glueCLM f₁ pq.1.2.1 ∈ rdFacet f₂ ∧
          pq.2.1 = act (act pq.1.1 f₁) f₂ ∧ pq.2.2.1 = glueCLM f₂ (glueCLM f₁ pq.1.2.1)} =
        ⋃ f₁ : Fin 12, ⋃ f₂ : Fin 12,
          ((fun pq : rdGluing.CellPoint × rdGluing.CellPoint => pq.1.2.1) ⁻¹' rdFacet f₁) ∩
          (((fun pq : rdGluing.CellPoint × rdGluing.CellPoint => glueCLM f₁ pq.1.2.1) ⁻¹' rdFacet f₂) ∩
          ({pq | pq.2.1 = act (act pq.1.1 f₁) f₂} ∩
            {pq | pq.2.2.1 = glueCLM f₂ (glueCLM f₁ pq.1.2.1)})) := by
      ext pq; simp only [mem_ofPred, mem_iUnion, mem_inter_iff, mem_preimage]
    change IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint |
      ∃ f₁ f₂ : Fin 12, pq.1.2.1 ∈ rdFacet f₁ ∧ glueCLM f₁ pq.1.2.1 ∈ rdFacet f₂ ∧
        pq.2.1 = act (act pq.1.1 f₁) f₂ ∧ pq.2.2.1 = glueCLM f₂ (glueCLM f₁ pq.1.2.1)}
    rw [he]
    exact isClosed_iUnion_of_finite fun f₁ => isClosed_iUnion_of_finite fun f₂ =>
      ((isClosed_rdFacet f₁).preimage hx1).inter
        (((isClosed_rdFacet f₂).preimage ((glueCLM f₁).continuous.comp hx1)).inter
          ((heqG (fun g => act (act g f₁) f₂)).inter
            (isClosed_eq hx2 ((glueCLM f₂).continuous.comp ((glueCLM f₁).continuous.comp hx1)))))
  · have he : {pq : rdGluing.CellPoint × rdGluing.CellPoint |
        ∃ k₁ k₂ : Fin 14, pq.1.2.1 = vtx k₁ ∧ pq.2.2.1 = vtx k₂ ∧
          vtxOrb pq.1.1 k₁ = vtxOrb pq.2.1 k₂} =
        ⋃ k₁ : Fin 14, ⋃ k₂ : Fin 14,
          {pq : rdGluing.CellPoint × rdGluing.CellPoint | pq.1.2.1 = vtx k₁} ∩
          ({pq | pq.2.2.1 = vtx k₂} ∩ {pq | vtxOrb pq.1.1 k₁ = vtxOrb pq.2.1 k₂}) := by
      ext pq; simp only [mem_ofPred, mem_iUnion, mem_inter_iff]
    change IsClosed {pq : rdGluing.CellPoint × rdGluing.CellPoint |
      ∃ k₁ k₂ : Fin 14, pq.1.2.1 = vtx k₁ ∧ pq.2.2.1 = vtx k₂ ∧ vtxOrb pq.1.1 k₁ = vtxOrb pq.2.1 k₂}
    rw [he]
    exact isClosed_iUnion_of_finite fun k₁ => isClosed_iUnion_of_finite fun k₂ =>
      (isClosed_eq hx1 continuous_const).inter
        ((isClosed_eq hx2 continuous_const).inter
          (heqG2 (fun g => vtxOrb g k₁) (fun g => vtxOrb g k₂)))

lemma compactSpace_cellPoint : CompactSpace rdGluing.CellPoint := by
  have : ∀ g : rdGluing.ι, CompactSpace (rdGluing.cell g) :=
    fun _ => isCompact_iff_compactSpace.mp isCompact_rdCell
  have : Finite rdGluing.ι := inferInstanceAs (Finite CellIdx)
  infer_instance

lemma t2Space_cellPoint : T2Space rdGluing.CellPoint := by
  refine ⟨fun ⟨g₁, x₁⟩ ⟨g₂, x₂⟩ hne => ?_⟩
  by_cases hg : g₁ = g₂
  · subst hg
    have hx : x₁ ≠ x₂ := fun h => hne (by rw [h])
    rcases t2_separation hx with ⟨U, V, hU, hV, hxU, hxV, hdisj⟩
    refine ⟨Sigma.mk g₁ '' U, Sigma.mk g₁ '' V, ?_, ?_, ⟨x₁, hxU, rfl⟩, ⟨x₂, hxV, rfl⟩, ?_⟩
    · rw [isOpen_sigma_iff]; intro g
      by_cases h : g = g₁
      · subst h; rwa [Set.preimage_image_eq _ sigma_mk_injective]
      · convert isOpen_empty; ext y; simp [Ne.symm h]
    · rw [isOpen_sigma_iff]; intro g
      by_cases h : g = g₁
      · subst h; rwa [Set.preimage_image_eq _ sigma_mk_injective]
      · convert isOpen_empty; ext y; simp [Ne.symm h]
    · rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      cases (sigma_mk_injective he); exact disjoint_left.mp hdisj ha hb
  · refine ⟨{p | p.1 = g₁}, {p | p.1 = g₂}, ?_, ?_, rfl, rfl, ?_⟩
    · rw [isOpen_sigma_iff]; intro g; by_cases h : g = g₁ <;> simp [h]
    · rw [isOpen_sigma_iff]; intro g; by_cases h : g = g₂ <;> simp [h]
    · rw [disjoint_left]; intro p h1 h2; exact hg (h1.symm.trans h2)

lemma quot_eq_iff_rdRel (p q : rdGluing.CellPoint) :
    Quot.mk rdGluing.glueStep p = Quot.mk rdGluing.glueStep q ↔ rdRel p q := by
  rw [Quot.eq, rdRel_eq_eqvGen]

lemma t2Space_rdGlued : T2Space rdGluing.gluedSpace := by
  have := compactSpace_cellPoint
  have := t2Space_cellPoint
  let π : rdGluing.CellPoint → rdGluing.gluedSpace := Quot.mk rdGluing.glueStep
  have hsat : ∀ K : Set rdGluing.CellPoint, IsClosed K →
      IsClosed {q : rdGluing.CellPoint | ∃ p ∈ K, rdRel p q} := by
    intro K hK
    have hR : IsCompact ({pq : rdGluing.CellPoint × rdGluing.CellPoint | rdRel pq.1 pq.2} ∩
        (K ×ˢ univ)) := (isClosed_rdRel.inter (hK.prod isClosed_univ)).isCompact
    have himg : Prod.snd '' ({pq : rdGluing.CellPoint × rdGluing.CellPoint | rdRel pq.1 pq.2} ∩
        (K ×ˢ univ)) = {q | ∃ p ∈ K, rdRel p q} := by
      ext q; simp [and_comm]
    rw [← himg]
    exact (hR.image continuous_snd).isClosed
  have hopen_sat : ∀ U : Set rdGluing.CellPoint, IsOpen U →
      IsOpen {q : rdGluing.CellPoint | ∀ p, rdRel p q → p ∈ U} ∧
      IsOpen (π '' {q | ∀ p, rdRel p q → p ∈ U}) := by
    intro U hU
    have hcl := hsat Uᶜ hU.isClosed_compl
    have heq : {q : rdGluing.CellPoint | ∀ p, rdRel p q → p ∈ U} =
        {q : rdGluing.CellPoint | ∃ p ∈ Uᶜ, rdRel p q}ᶜ := by
      ext q; simp only [mem_ofPred, mem_compl_iff]; exact ⟨fun h ⟨p, hp, hr⟩ => hp (h p hr), fun h p hr => by_contra fun hp => h ⟨p, hp, hr⟩⟩
    refine ⟨heq ▸ hcl.isOpen_compl, ?_⟩
    rw [isOpen_coinduced]
    convert heq ▸ hcl.isOpen_compl using 1
    ext q; simp only [mem_preimage, mem_image, mem_ofPred, π, quot_eq_iff_rdRel]
    refine ⟨fun ⟨q', hq', hqq'⟩ p hpq => hq' p ?_, fun h => ⟨q, h, rdRel_refl q⟩⟩
    rw [← rdRel_eq_eqvGen] at hpq hqq' ⊢
    exact Relation.EqvGen.trans _ _ _ hpq (Relation.EqvGen.symm _ _ hqq')
  refine ⟨fun a b hab => ?_⟩
  rcases Quot.exists_rep a with ⟨p, rfl⟩
  rcases Quot.exists_rep b with ⟨q, rfl⟩
  have hcl_p : IsClosed {x | rdRel p x} := by simpa using hsat {p} isClosed_singleton
  have hcl_q : IsClosed {x | rdRel q x} := by simpa using hsat {q} isClosed_singleton
  have hdisj : Disjoint {x | rdRel p x} {x | rdRel q x} := by
    rw [disjoint_left]; intro x hpx hqx; apply hab
    exact ((quot_eq_iff_rdRel p x).mpr hpx).trans ((quot_eq_iff_rdRel q x).mpr hqx).symm
  rcases normal_separation hcl_p hcl_q hdisj with ⟨U, V, hU, hV, hpU, hqV, hUV⟩
  refine ⟨π '' {x | ∀ y, rdRel y x → y ∈ U}, π '' {x | ∀ y, rdRel y x → y ∈ V},
    (hopen_sat U hU).2, (hopen_sat V hV).2,
    ⟨p, fun y hyp => hpU (rdRel_symm hyp), rfl⟩,
    ⟨q, fun y hyq => hqV (rdRel_symm hyq), rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, he⟩
  have hr : rdRel x₁ x₂ := (quot_eq_iff_rdRel x₁ x₂).mp he.symm
  exact disjoint_left.mp hUV (hx₁ x₁ (rdRel_refl x₁)) (hx₂ x₁ hr)

open Classical in
/-- Shared local-chart constructor from a compact embedding `Ψ : B -> rdGluing.gluedSpace`. -/
lemma chart_of_compact_inj {B W : Set Euclid3} {p : rdGluing.gluedSpace} {y₀ : Euclid3}
    (hB : IsCompact B) (hW : IsOpen W) (hWB : W ⊆ B) (hy₀ : y₀ ∈ W)
    (Ψ : Euclid3 → rdGluing.gluedSpace) (hcont : ContinuousOn Ψ B) (hinj : InjOn Ψ B)
    (hp : Ψ y₀ = p) (hopen : IsOpen (Quot.mk rdGluing.glueStep ⁻¹' (Ψ '' W))) :
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  let e : B ≃ Ψ '' B := Equiv.Set.imageOfInjOn Ψ B hinj
  have hec : Continuous e :=
    (hcont.comp_continuous continuous_subtype_val fun z : B => z.2).subtype_mk
      fun z : B => ⟨z.1, z.2, rfl⟩
  let h : B ≃ₜ Ψ '' B :=
    { toEquiv := e
      continuous_toFun := hec
      continuous_invFun := continuous_iff_isClosed.mpr fun s hs => by
        have heq : e.invFun ⁻¹' s = e '' s := by
          ext w; exact ⟨fun hw => ⟨e.symm w, hw, e.apply_symm_apply w⟩,
            by rintro ⟨z, hz, rfl⟩; change e.symm (e z) ∈ s; rwa [e.symm_apply_apply]⟩
        have hsB : IsCompact (Subtype.val '' s : Set Euclid3) :=
          hB.of_isClosed_subset (hB.isClosed.isClosedEmbedding_subtypeVal.isClosedMap s hs)
            (by rintro _ ⟨z, _, rfl⟩; exact z.2)
        have himg : (Subtype.val : Ψ '' B → rdGluing.gluedSpace) '' (e '' s) =
            Ψ '' (Subtype.val '' s) := by
          ext u; constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨e z, ⟨z, hz, rfl⟩, rfl⟩
        have hcl : IsClosed ((Subtype.val : Ψ '' B → rdGluing.gluedSpace) '' (e '' s)) := by
          rw [himg]
          exact @IsCompact.isClosed _ _ t2Space_rdGlued _
            (hsB.image_of_continuousOn (hcont.mono (by rintro _ ⟨z, _, rfl⟩; exact z.2)))
        rw [heq]
        convert hcl.preimage (continuous_subtype_val : Continuous (Subtype.val : Ψ '' B → _))
        ext w; exact ⟨fun hw => ⟨w, hw, rfl⟩, by rintro ⟨w', hw', he'⟩; rwa [← Subtype.ext he']⟩ }
  have hh : ∀ z : B, (h z).1 = Ψ z.1 := fun _ => rfl
  let W' : Set B := Subtype.val ⁻¹' W
  have hW' : IsOpen W' := hW.preimage continuous_subtype_val
  have heW : (Subtype.val : Ψ '' B → rdGluing.gluedSpace) '' (h '' W') = Ψ '' W := by
    ext z; constructor
    · rintro ⟨_, ⟨⟨y, hyB⟩, hyW, rfl⟩, rfl⟩
      exact ⟨y, hyW, (hh ⟨y, hyB⟩).symm⟩
    · rintro ⟨y, hyW, rfl⟩
      exact ⟨h ⟨y, hWB hyW⟩, ⟨⟨y, hWB hyW⟩, hyW, rfl⟩, hh ⟨y, hWB hyW⟩⟩
  let e₁ : W' ≃ₜ (h '' W' : Set (Ψ '' B)) := h.image W'
  let e₂ : W' ≃ₜ W :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun w => ⟨⟨w.1, hWB w.2⟩, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hmem3 : ∀ u : (Ψ '' W : Set rdGluing.gluedSpace),
      (⟨u.1, image_mono hWB u.2⟩ : Ψ '' B) ∈ h '' W' := fun u => by
    rcases u.2 with ⟨y, hyW, hyu⟩
    exact ⟨⟨y, hWB hyW⟩, hyW, Subtype.ext ((hh ⟨y, hWB hyW⟩).trans hyu)⟩
  let e₃ : (h '' W' : Set (Ψ '' B)) ≃ₜ (Ψ '' W : Set rdGluing.gluedSpace) :=
    { toFun := fun z => ⟨z.1.1, heW ▸ ⟨z.1, z.2, rfl⟩⟩
      invFun := fun u => ⟨⟨u.1, image_mono hWB u.2⟩, hmem3 u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z => heW ▸ ⟨z.1, z.2, rfl⟩
      continuous_invFun := (continuous_subtype_val.subtype_mk
        fun u => image_mono hWB u.2).subtype_mk hmem3 }
  exact ⟨Ψ '' W, W, hopen, ⟨y₀, hy₀, hp⟩, hW, ⟨e₃.symm.trans (e₁.symm.trans e₂)⟩⟩

open Classical in
lemma continuous_mkPt (g : CellIdx) (φ : Euclid3 → Euclid3) {S : Set Euclid3}
    (hcont : ContinuousOn φ S) (hmem : ∀ y ∈ S, φ y ∈ rdCell) :
    ContinuousOn (fun y => Quot.mk rdGluing.glueStep
      ⟨g, if hy : y ∈ S then ⟨φ y, hmem y hy⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩⟩) S := by
  have h1 : Continuous (fun z : S => (⟨φ z.1, hmem z.1 z.2⟩ : rdGluing.cell g)) :=
    (hcont.comp_continuous continuous_subtype_val fun z : S => z.2).subtype_mk
      fun z : S => hmem z.1 z.2
  have h2 : Continuous (fun z : S => Quot.mk rdGluing.glueStep
      ⟨g, if hy : z.1 ∈ S then ⟨φ z.1, hmem z.1 hy⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩⟩) := by
    have h2' : Continuous (fun z : S => Quot.mk rdGluing.glueStep
        (⟨g, ⟨φ z.1, hmem z.1 z.2⟩⟩ : rdGluing.CellPoint)) :=
      continuous_quot_mk.comp ((continuous_sigmaMk (σ := fun i => rdGluing.cell i)).comp h1)
    exact h2'.congr fun z =>
      congrArg (fun w : rdGluing.cell g => Quot.mk rdGluing.glueStep ⟨g, w⟩)
        (dif_pos (t := fun hy : z.1 ∈ S => (⟨φ z.1, hmem z.1 hy⟩ : rdGluing.cell g))
          (e := fun _ => (⟨vtx 0, vtx_mem_rdCell 0⟩ : rdGluing.cell g)) z.2).symm
  rw [continuousOn_iff_isClosed]; intro K hK
  rcases isClosed_induced_iff.mp (hK.preimage h2) with ⟨C, hC, hCe⟩
  refine ⟨C, hC, ?_⟩
  ext y; exact ⟨fun ⟨hyK, hyS⟩ => ⟨(Set.ext_iff.mp hCe ⟨y, hyS⟩).mpr hyK, hyS⟩,
    fun ⟨hyC, hyS⟩ => ⟨(Set.ext_iff.mp hCe ⟨y, hyS⟩).mp hyC, hyS⟩⟩

lemma continuousOn_union_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) :
    ContinuousOn f (A ∪ B) := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  rcases continuousOn_iff_isClosed.mp hfA K hK with ⟨C₁, hC₁, he₁⟩
  rcases continuousOn_iff_isClosed.mp hfB K hK with ⟨C₂, hC₂, he₂⟩
  refine ⟨(A ∩ C₁) ∪ (B ∩ C₂), (hA.inter hC₁).union (hB.inter hC₂), ?_⟩
  ext x; simp only [mem_inter_iff, mem_preimage, mem_union]
  constructor
  · rintro ⟨hxK, hxA | hxB⟩
    · have h := (Set.ext_iff.mp he₁ x).mp ⟨hxK, hxA⟩; exact ⟨Or.inl ⟨h.2, h.1⟩, Or.inl hxA⟩
    · have h := (Set.ext_iff.mp he₂ x).mp ⟨hxK, hxB⟩; exact ⟨Or.inr ⟨h.2, h.1⟩, Or.inr hxB⟩
  · rintro ⟨⟨hxA, hxC⟩ | ⟨hxB, hxC⟩, _⟩
    · exact ⟨((Set.ext_iff.mp he₁ x).mpr ⟨hxC, hxA⟩).1, Or.inl hxA⟩
    · exact ⟨((Set.ext_iff.mp he₂ x).mpr ⟨hxC, hxB⟩).1, Or.inr hxB⟩

open Classical in
/-- Chart 1: interior point of a cell. -/
lemma chart_cell_interior (g₀ : CellIdx) (x₀ : Euclid3) (hx₀ : ∀ f : Fin 12, ⟪x₀, nrm f⟫ < 2) :
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧ Quot.mk rdGluing.glueStep (mkPt g₀ x₀ fun f => (hx₀ f).le) ∈ U ∧
      IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  let W : Set Euclid3 := {y | ∀ f : Fin 12, ⟪y, nrm f⟫ < 2}
  have hW : IsOpen W := by
    rw [show W = ⋂ f : Fin 12, {y : Euclid3 | ⟪y, nrm f⟫ < 2} by ext y; simp [W]]
    exact isOpen_iInter_of_finite fun f =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hWB : W ⊆ rdCell := fun y hy f => (hy f).le
  have hnotF : ∀ y ∈ W, ∀ f : Fin 12, y ∉ rdFacet f := fun y hy f hf => (hy f).ne hf.2
  have hnotV : ∀ y ∈ W, ∀ k : Fin 14, y ≠ vtx k := by
    intro y hy k rfl
    have : ∃ f : Fin 12, vtx k ∈ rdFacet f := by
      fin_cases k
      · exact ⟨6, fVert_mem_rdFacet 6 0⟩
      · exact ⟨4, fVert_mem_rdFacet 4 0⟩
      · exact ⟨2, fVert_mem_rdFacet 2 2⟩
      · exact ⟨0, fVert_mem_rdFacet 0 2⟩
      · exact ⟨1, fVert_mem_rdFacet 1 0⟩
      · exact ⟨0, fVert_mem_rdFacet 0 0⟩
      · exact ⟨3, fVert_mem_rdFacet 3 1⟩
      · exact ⟨2, fVert_mem_rdFacet 2 3⟩
      · exact ⟨1, fVert_mem_rdFacet 1 3⟩
      · exact ⟨0, fVert_mem_rdFacet 0 1⟩
      · exact ⟨3, fVert_mem_rdFacet 3 3⟩
      · exact ⟨2, fVert_mem_rdFacet 2 1⟩
      · exact ⟨1, fVert_mem_rdFacet 1 1⟩
      · exact ⟨0, fVert_mem_rdFacet 0 3⟩
    rcases this with ⟨f, hf⟩; exact hnotF _ hy f hf
  have hrel_W : ∀ (p : rdGluing.CellPoint) (y : Euclid3) (hy : y ∈ W),
      rdRel (mkPt g₀ y (hWB hy)) p → p.1 = g₀ ∧ p.2.1 = y := by
    rintro p y hy (⟨h1, h2⟩ | ⟨f, hf, _⟩ | ⟨f, _, hf, _⟩ | ⟨k, _, hk, _⟩)
    · exact ⟨h1.symm, h2.symm⟩
    · exact False.elim (hnotF y hy f hf)
    · exact False.elim (hnotF y hy f hf)
    · exact False.elim (hnotV y hy k hk)
  -- Pick closed ball inside W around x₀
  rcases Metric.isOpen_iff.mp hW x₀ hx₀ with ⟨ε, hε, hball⟩
  let B := Metric.closedBall x₀ (ε / 2)
  let W₀ := Metric.ball x₀ (ε / 2)
  have hBW : B ⊆ W := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  let Ψ : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₀, if hy : y ∈ B then ⟨y, hWB (hBW hy)⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩⟩
  have hΨ : ∀ {y : Euclid3} (hy : y ∈ B),
      Ψ y = Quot.mk rdGluing.glueStep (mkPt g₀ y (hWB (hBW hy))) := fun hy => by
    dsimp only [Ψ, mkPt]; rw [dif_pos hy]
  have hx₀B : x₀ ∈ B := Metric.mem_closedBall_self (half_pos hε).le
  refine chart_of_compact_inj (isCompact_closedBall x₀ (ε / 2)) Metric.isOpen_ball
    Metric.ball_subset_closedBall (Metric.mem_ball_self (half_pos hε)) Ψ
    (continuous_mkPt g₀ id continuousOn_id fun y hy => hWB (hBW hy)) ?_ (hΨ hx₀B) ?_
  · intro y₁ hy₁ y₂ hy₂ he
    have he' : Quot.mk rdGluing.glueStep (mkPt g₀ y₁ (hWB (hBW hy₁))) =
        Quot.mk rdGluing.glueStep (mkPt g₀ y₂ (hWB (hBW hy₂))) :=
      (hΨ hy₁).symm.trans (he.trans (hΨ hy₂))
    rw [quot_eq_iff_rdRel] at he'
    exact (hrel_W _ y₁ (hBW hy₁) he').2.symm
  · rw [isOpen_sigma_iff]; intro g
    by_cases hg : g = g₀
    · subst hg
      have heq : {x : rdGluing.cell g | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W₀} =
          Subtype.val ⁻¹' W₀ := by
        ext x; constructor
        · rintro ⟨y, hy, he⟩
          have hyB : y ∈ B := Metric.ball_subset_closedBall hy
          rw [hΨ hyB, quot_eq_iff_rdRel] at he
          rcases hrel_W ⟨g, x⟩ y (hBW hyB) he with ⟨_, hxy⟩
          have hx' : x.1 ∈ W₀ := hxy ▸ hy; exact hx'
        · intro hx
          have hxB : x.1 ∈ B := Metric.ball_subset_closedBall hx
          exact ⟨x.1, hx, hΨ hxB⟩
      change IsOpen {x : rdGluing.cell g | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W₀}
      rw [heq]; exact Metric.isOpen_ball.preimage continuous_subtype_val
    · convert isOpen_empty; ext x; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, he⟩
      have hyB : y ∈ B := Metric.ball_subset_closedBall hy
      rw [hΨ hyB, quot_eq_iff_rdRel] at he
      exact hg (hrel_W ⟨g, x⟩ y (hBW hyB) he).1

lemma facet_collar_mem (f : Fin 12) {r δ s t u : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : δ = (1 - r) / 4)
    (hst : |s| + |t| ≤ r) (hu0 : 0 ≤ u) (huδ : u ≤ δ) :
    let x := (1 - u) • (nrm f + s • d1 f + t • d2 f)
    x ∈ rdCell ∧ (∀ f' : Fin 12, x ∈ rdFacet f' ↔ f' = f ∧ u = 0) := by
  have h1u0 : 0 < 1 - u := by linarith
  have h1u1 : 1 - u ≤ 1 := by linarith
  have hbase : nrm f + s • d1 f + t • d2 f ∈ rdFacet f :=
    (mem_rdFacet_iff f _).mpr ⟨s, t, by linarith, rfl⟩
  have hxD : (1 - u) • (nrm f + s • d1 f + t • d2 f) ∈ rdCell := by
    have h0D : (0 : Euclid3) ∈ rdCell := by rw [rdCell_eq_convexHull]; exact zero_mem_hull
    have := convex_rdCell h0D hbase.1 hu0 h1u0.le (by ring)
    simpa using this
  refine ⟨hxD, fun f' => ?_⟩
  constructor
  · intro hxf'
    by_cases hff : f' = f
    · subst hff
      have h2 := hxf'.2
      rw [inner_smul_left, conj_trivial, hbase.2] at h2
      exact ⟨rfl, by linarith⟩
    · exfalso
      have hdot : ⟪nrm f + s • d1 f + t • d2 f, nrm f'⟫ < 2 := by
        by_contra hge
        have heq : ⟪nrm f + s • d1 f + t • d2 f, nrm f'⟫ = 2 :=
          le_antisymm (hbase.1 f') (le_of_not_gt hge)
        rcases rdFacet_inter_side f _ hbase f' ⟨hbase.1, heq⟩ hff with ⟨k, hk⟩ | ⟨i, τ, _, h0, h1, hk⟩
        · -- vertices have |s| + |t| = 1 > r
          rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
          have hj := (vtx_nrm_eq_two_iff k f).mp (hk ▸ hbase.2)
          have h1s : ⟪nrm f + s • d1 f + t • d2 f, d1 f⟫ = 2 * s := by
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hnd1, hd11, real_inner_comm (d1 f) (d2 f), hd12]; ring
          have h1t : ⟪nrm f + s • d1 f + t • d2 f, d2 f⟫ = t := by
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hnd2, hd12, hd22]; ring
          rcases hj with rfl | rfl | rfl | rfl
          · rw [hk, hq0] at h1s; simp only [inner_add_left, hnd1, hd11] at h1s
            linarith [le_abs_self s, abs_nonneg t]
          · rw [hk, htp] at h1t; simp only [inner_add_left, hnd2, hd22] at h1t
            linarith [le_abs_self t, abs_nonneg s]
          · rw [hk, hq2] at h1s; simp only [inner_sub_left, hnd1, hd11] at h1s
            linarith [neg_le_abs s, abs_nonneg t]
          · rw [hk, htm] at h1t; simp only [inner_sub_left, hnd2, hd22] at h1t
            linarith [neg_le_abs t, abs_nonneg s]
        · -- edge points also have |s| + |t| = 1 > r
          rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
          have h1s : ⟪nrm f + s • d1 f + t • d2 f, d1 f⟫ = 2 * s := by
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hnd1, hd11, real_inner_comm (d1 f) (d2 f), hd12]; ring
          have h1t : ⟪nrm f + s • d1 f + t • d2 f, d2 f⟫ = t := by
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hnd2, hd12, hd22]; ring
          have hv01 : ⟪vtx (fVert f 0), d1 f⟫ = 2 := by
            rw [hq0, inner_add_left, hnd1, hd11]; ring
          have hv02 : ⟪vtx (fVert f 0), d2 f⟫ = 0 := by
            rw [hq0, inner_add_left, hnd2, hd12]; ring
          have hv11 : ⟪vtx (fVert f 1), d1 f⟫ = 0 := by
            rw [htp, inner_add_left, hnd1, real_inner_comm (d1 f) (d2 f), hd12]; ring
          have hv12 : ⟪vtx (fVert f 1), d2 f⟫ = 1 := by
            rw [htp, inner_add_left, hnd2, hd22]; ring
          have hv21 : ⟪vtx (fVert f 2), d1 f⟫ = -2 := by
            rw [hq2, inner_sub_left, hnd1, hd11]; ring
          have hv22 : ⟪vtx (fVert f 2), d2 f⟫ = 0 := by
            rw [hq2, inner_sub_left, hnd2, hd12]; ring
          have hv31 : ⟪vtx (fVert f 3), d1 f⟫ = 0 := by
            rw [htm, inner_sub_left, hnd1, real_inner_comm (d1 f) (d2 f), hd12]; ring
          have hv32 : ⟪vtx (fVert f 3), d2 f⟫ = -1 := by
            rw [htm, inner_sub_left, hnd2, hd22]; ring
          have h1s' : 2 * s = (1 - τ) * ⟪vtx (fVert f i), d1 f⟫ +
              τ * ⟪vtx (fVert f (i + 1)), d1 f⟫ := by
            rw [← h1s, hk, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
          have h1t' : t = (1 - τ) * ⟪vtx (fVert f i), d2 f⟫ +
              τ * ⟪vtx (fVert f (i + 1)), d2 f⟫ := by
            rw [← h1t, hk, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
          fin_cases i
          · change 2 * s = (1 - τ) * ⟪vtx (fVert f 0), d1 f⟫ + τ * ⟪vtx (fVert f 1), d1 f⟫ at h1s'
            change t = (1 - τ) * ⟪vtx (fVert f 0), d2 f⟫ + τ * ⟪vtx (fVert f 1), d2 f⟫ at h1t'
            rw [hv01, hv11] at h1s'; rw [hv02, hv12] at h1t'
            linarith [le_abs_self s, le_abs_self t]
          · change 2 * s = (1 - τ) * ⟪vtx (fVert f 1), d1 f⟫ + τ * ⟪vtx (fVert f 2), d1 f⟫ at h1s'
            change t = (1 - τ) * ⟪vtx (fVert f 1), d2 f⟫ + τ * ⟪vtx (fVert f 2), d2 f⟫ at h1t'
            rw [hv11, hv21] at h1s'; rw [hv12, hv22] at h1t'
            linarith [neg_le_abs s, le_abs_self t]
          · change 2 * s = (1 - τ) * ⟪vtx (fVert f 2), d1 f⟫ + τ * ⟪vtx (fVert f 3), d1 f⟫ at h1s'
            change t = (1 - τ) * ⟪vtx (fVert f 2), d2 f⟫ + τ * ⟪vtx (fVert f 3), d2 f⟫ at h1t'
            rw [hv21, hv31] at h1s'; rw [hv22, hv32] at h1t'
            linarith [neg_le_abs s, neg_le_abs t]
          · change 2 * s = (1 - τ) * ⟪vtx (fVert f 3), d1 f⟫ + τ * ⟪vtx (fVert f 0), d1 f⟫ at h1s'
            change t = (1 - τ) * ⟪vtx (fVert f 3), d2 f⟫ + τ * ⟪vtx (fVert f 0), d2 f⟫ at h1t'
            rw [hv31, hv01] at h1s'; rw [hv32, hv02] at h1t'
            linarith [le_abs_self s, neg_le_abs t]
      have h2 := hxf'.2
      rw [inner_smul_left, conj_trivial] at h2
      nlinarith
  · rintro ⟨rfl, rfl⟩
    simpa using hbase

open Classical in
lemma chart_facet_interior (g₀ : CellIdx) (f : Fin 12) (x₀ : Euclid3)
    (hx₀ : x₀ ∈ rdFacet f) (honly : ∀ f' : Fin 12, x₀ ∈ rdFacet f' → f' = f) :
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧ Quot.mk rdGluing.glueStep (mkPt g₀ x₀ hx₀.1) ∈ U ∧
      IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  rcases (mem_rdFacet_iff f x₀).mp hx₀ with ⟨s₀, t₀, hst₀, rfl⟩
  have hlt1 : |s₀| + |t₀| < 1 := by
    refine lt_of_le_of_ne hst₀ fun heq => ?_
    have : ∃ f' ≠ f, nrm f + s₀ • d1 f + t₀ • d2 f ∈ rdFacet f' := by
      rcases facet_basis_props f with ⟨hq0, hq2, htp, htm, _⟩
      have hside : ∀ (i : Fin 4) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
          (1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1)) ∈ rdFacet (oppFacet f i) := by
        intro i τ h0 h1
        rcases fVert_mem_oppFacet f i with ⟨hu, hw⟩
        refine ⟨convex_rdCell hu.1 hw.1 (by linarith) h0 (by ring), ?_⟩
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hu.2, hw.2]; ring
      rcases le_or_gt 0 s₀ with hs | hs <;> rcases le_or_gt 0 t₀ with ht | ht
      · rw [abs_of_nonneg hs, abs_of_nonneg ht] at heq
        refine ⟨oppFacet f 0, oppFacet_ne f 0, ?_⟩
        convert hside 0 t₀ ht (by linarith) using 1
        rw [show (0 : Fin 4) + 1 = 1 from rfl, hq0, htp, show s₀ = 1 - t₀ by linarith]; module
      · rw [abs_of_nonneg hs, abs_of_neg ht] at heq
        refine ⟨oppFacet f 3, oppFacet_ne f 3, ?_⟩
        convert hside 3 s₀ hs (by linarith) using 1
        rw [show (3 : Fin 4) + 1 = 0 from rfl, htm, hq0, show t₀ = s₀ - 1 by linarith]; module
      · rw [abs_of_neg hs, abs_of_nonneg ht] at heq
        refine ⟨oppFacet f 1, oppFacet_ne f 1, ?_⟩
        convert hside 1 (-s₀) (by linarith) (by linarith) using 1
        rw [show (1 : Fin 4) + 1 = 2 from rfl, htp, hq2, show t₀ = 1 + s₀ by linarith]; module
      · rw [abs_of_neg hs, abs_of_neg ht] at heq
        refine ⟨oppFacet f 2, oppFacet_ne f 2, ?_⟩
        convert hside 2 (-t₀) (by linarith) (by linarith) using 1
        rw [show (2 : Fin 4) + 1 = 3 from rfl, hq2, htm, show s₀ = -1 - t₀ by linarith]; module
    rcases this with ⟨f', hne, hf'⟩; exact hne (honly f' hf')
  let r : ℝ := (1 + |s₀| + |t₀|) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  let δ : ℝ := (1 - r) / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  let B : Set Euclid3 := {y | |y.ofLp 0| + |y.ofLp 1| ≤ r ∧ |y.ofLp 2| ≤ δ}
  let W : Set Euclid3 := {y | |y.ofLp 0| + |y.ofLp 1| < r ∧ |y.ofLp 2| < δ}
  have c0 : Continuous (fun y : Euclid3 => y.ofLp 0) := (coordCLM 0).continuous
  have c1 : Continuous (fun y : Euclid3 => y.ofLp 1) := (coordCLM 1).continuous
  have c2 : Continuous (fun y : Euclid3 => y.ofLp 2) := (coordCLM 2).continuous
  have hBcl : IsClosed B :=
    (isClosed_le (c0.abs.add c1.abs) continuous_const).inter (isClosed_le c2.abs continuous_const)
  have hB : IsCompact B := by
    refine Metric.isCompact_of_isClosed_isBounded hBcl (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ?_)
    refine ⟨3, fun y ⟨h1, h2⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have ha : |y.ofLp 0| ≤ 1 := by linarith [abs_nonneg (y.ofLp 1)]
    have hb : |y.ofLp 1| ≤ 1 := by linarith [abs_nonneg (y.ofLp 0)]
    have hc : |y.ofLp 2| ≤ 1 := by dsimp [δ] at h2; linarith
    have a2' : (y.ofLp 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 0)]
    have b2' : (y.ofLp 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 1)]
    have c2' : (y.ofLp 2) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 2)]
    calc √(∑ i : Fin 3, ‖y.ofLp i‖ ^ 2) ≤ √(3 ^ 2) := Real.sqrt_le_sqrt (by
          simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]; linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hW : IsOpen W :=
    (isOpen_lt (c0.abs.add c1.abs) continuous_const).inter (isOpen_lt c2.abs continuous_const)
  let φL : Euclid3 → Euclid3 := fun y =>
    (1 + y.ofLp 2) • (nrm f + y.ofLp 0 • d1 f + y.ofLp 1 • d2 f)
  let φR : Euclid3 → Euclid3 := fun y =>
    (1 - y.ofLp 2) • (nrm f + y.ofLp 1 • d1 f + y.ofLp 0 • d2 f)
  let BL : Set Euclid3 := {y ∈ B | y.ofLp 2 ≤ 0}
  let BR : Set Euclid3 := {y ∈ B | 0 ≤ y.ofLp 2}
  have hmemL : ∀ y ∈ BL, φL y ∈ rdCell := fun y ⟨⟨h1, h2⟩, h3⟩ => by
    have := (facet_collar_mem f hr0 hr1 rfl h1 (u := -y.ofLp 2) (by linarith)
      (by have h2l := (abs_le.mp h2).1; dsimp [δ] at h2l ⊢; linarith)).1
    simpa [φL, sub_neg_eq_add] using this
  have hmemR : ∀ y ∈ BR, φR y ∈ rdCell := fun y ⟨⟨h1, h2⟩, h3⟩ =>
    (facet_collar_mem f hr0 hr1 rfl (by rwa [add_comm]) h3 (abs_le.mp h2).2).1
  let ΨL : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₀, (if hy : y ∈ BL then ⟨φL y, hmemL y hy⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  let ΨR : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨act g₀ f, (if hy : y ∈ BR then ⟨φR y, hmemR y hy⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  let Ψ : Euclid3 → rdGluing.gluedSpace := fun y => if y.ofLp 2 ≤ 0 then ΨL y else ΨR y
  have hagree : ∀ y ∈ B, y.ofLp 2 = 0 → ΨL y = ΨR y := by
    intro y hy hz
    have hL : y ∈ BL := ⟨hy, hz.le⟩; have hR : y ∈ BR := ⟨hy, hz.ge⟩
    simp only [ΨL, ΨR, hL, hR, ↓reduceDIte, quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f, ?_, rfl, ?_⟩)
    · simp only [φL, hz, add_zero, one_smul]
      exact (mem_rdFacet_iff f _).mpr ⟨_, _, hy.1.trans hr1.le, rfl⟩
    · simp only [φL, φR, hz, add_zero, sub_zero, one_smul]
      simpa using (glueCLM_linear_combo f 1 (y.ofLp 0) (y.ofLp 1)).symm
  have hcont : ContinuousOn Ψ B := by
    have hB_eq : B = BL ∪ BR := by
      ext y; simp only [BL, BR, mem_union, mem_ofPred]
      exact ⟨fun h => (le_total (y.ofLp 2) 0).imp (fun a => ⟨h, a⟩) (fun a => ⟨h, a⟩),
        fun h => h.elim And.left And.left⟩
    rw [hB_eq]
    have hcφL : Continuous φL := by
      dsimp only [φL]
      exact (continuous_const.add c2).smul
        ((continuous_const.add (c0.smul continuous_const)).add (c1.smul continuous_const))
    have hcφR : Continuous φR := by
      dsimp only [φR]
      exact (continuous_const.sub c2).smul
        ((continuous_const.add (c1.smul continuous_const)).add (c0.smul continuous_const))
    refine continuousOn_union_closed (hBcl.inter (isClosed_le c2 continuous_const))
      (hBcl.inter (isClosed_le continuous_const c2))
      ((continuous_mkPt g₀ φL hcφL.continuousOn hmemL).congr fun y hy => by
        dsimp only [Ψ, ΨL, mkPt]; rw [if_pos hy.2, dif_pos hy, dif_pos hy])
      ((continuous_mkPt (act g₀ f) φR hcφR.continuousOn hmemR).congr fun y hy => ?_)
    by_cases hz : y.ofLp 2 ≤ 0
    · dsimp only [Ψ]; rw [if_pos hz, hagree y hy.1 (le_antisymm hz hy.2)]
      dsimp only [ΨR, mkPt]; rw [dif_pos hy, dif_pos hy]
    · dsimp only [Ψ, ΨR, mkPt]; rw [if_neg hz, dif_pos hy, dif_pos hy]
  have hrel_L : ∀ (y : Euclid3) (hy : y ∈ BL) (p : rdGluing.CellPoint),
      rdRel ⟨g₀, ⟨φL y, hmemL y hy⟩⟩ p →
        (p.1 = g₀ ∧ p.2.1 = φL y) ∨
        (y.ofLp 2 = 0 ∧ p.1 = act g₀ f ∧ p.2.1 = φR y) := by
    intro y ⟨⟨h1, h2⟩, h3⟩ p hr
    have hfac : ∀ f' : Fin 12, φL y ∈ rdFacet f' ↔ f' = f ∧ y.ofLp 2 = 0 := by
      have := (facet_collar_mem f hr0 hr1 rfl h1 (u := -y.ofLp 2) (by linarith)
        (by have h2l := (abs_le.mp h2).1; dsimp [δ] at h2l ⊢; linarith)).2
      intro f'; simpa [φL, sub_neg_eq_add, neg_eq_zero] using this f'
    have hnotV : ∀ k : Fin 14, φL y ≠ vtx k := by
      intro k hk
      have htwo : ∃ f₁ f₂ : Fin 12, f₁ ≠ f₂ ∧ vtx k ∈ rdFacet f₁ ∧ vtx k ∈ rdFacet f₂ := by
        fin_cases k
        · exact ⟨6, 7, by simp, fVert_mem_rdFacet 6 0, fVert_mem_rdFacet 7 0⟩
        · exact ⟨4, 5, by simp, fVert_mem_rdFacet 4 0, fVert_mem_rdFacet 5 0⟩
        · exact ⟨2, 3, by simp, fVert_mem_rdFacet 2 2, fVert_mem_rdFacet 3 2⟩
        · exact ⟨0, 1, by simp, fVert_mem_rdFacet 0 2, fVert_mem_rdFacet 1 2⟩
        · exact ⟨1, 3, by simp, fVert_mem_rdFacet 1 0, fVert_mem_rdFacet 3 0⟩
        · exact ⟨0, 2, by simp, fVert_mem_rdFacet 0 0, fVert_mem_rdFacet 2 0⟩
        · exact ⟨3, 7, by simp, fVert_mem_rdFacet 3 1, fVert_mem_rdFacet 7 1⟩
        · exact ⟨2, 6, by simp, fVert_mem_rdFacet 2 3, fVert_mem_rdFacet 6 3⟩
        · exact ⟨1, 7, by simp, fVert_mem_rdFacet 1 3, fVert_mem_rdFacet 7 3⟩
        · exact ⟨0, 6, by simp, fVert_mem_rdFacet 0 1, fVert_mem_rdFacet 6 1⟩
        · exact ⟨3, 5, by simp, fVert_mem_rdFacet 3 3, fVert_mem_rdFacet 5 3⟩
        · exact ⟨2, 4, by simp, fVert_mem_rdFacet 2 1, fVert_mem_rdFacet 4 1⟩
        · exact ⟨1, 5, by simp, fVert_mem_rdFacet 1 1, fVert_mem_rdFacet 5 1⟩
        · exact ⟨0, 4, by simp, fVert_mem_rdFacet 0 3, fVert_mem_rdFacet 4 3⟩
      rcases htwo with ⟨f₁, f₂, hne, hf₁, hf₂⟩
      exact hne (((hfac f₁).mp (hk ▸ hf₁)).1.trans ((hfac f₂).mp (hk ▸ hf₂)).1.symm)
    have hgf_eq : y.ofLp 2 = 0 → glueCLM f (φL y) = φR y := fun hz => by
      simpa [φL, φR, hz] using glueCLM_linear_combo f 1 (y.ofLp 0) (y.ofLp 1)
    rcases hr with ⟨e1, e2⟩ | ⟨f₁, hf₁, eg, ex⟩ | ⟨f₁, f₂, hf₁, hf₂, eg, ex⟩ | ⟨k, _, hk, _⟩
    · exact Or.inl ⟨e1.symm, e2.symm⟩
    · rcases (hfac f₁).mp hf₁ with ⟨ef₁, hz⟩
      exact Or.inr ⟨hz, ef₁ ▸ eg, (ef₁ ▸ ex).trans (hgf_eq hz)⟩
    · rcases (hfac f₁).mp hf₁ with ⟨ef₁, hz⟩
      rw [ef₁] at hf₂ eg ex
      have hfacR := (facet_collar_mem f hr0 hr1 rfl (by rwa [add_comm]) (u := 0) le_rfl hδ0.le).2 f₂
      simp only [sub_zero, one_smul] at hfacR
      have hf₂' : nrm f + y.ofLp 1 • d1 f + y.ofLp 0 • d2 f ∈ rdFacet f₂ := by
        have hpr : φR y = nrm f + y.ofLp 1 • d1 f + y.ofLp 0 • d2 f := by
          dsimp only [φR]; rw [hz, sub_zero, one_smul]
        rw [← hpr, ← hgf_eq hz]; exact hf₂
      have ef₂ : f₂ = f := (hfacR.mp hf₂').1
      rw [ef₂] at eg ex
      exact Or.inl ⟨eg.trans (act_invol g₀ f), ex.trans (glueCLM_invol f (φL y))⟩
    · exact False.elim (hnotV k hk)
  have hrel_R : ∀ (y : Euclid3) (hy : y ∈ BR) (p : rdGluing.CellPoint),
      rdRel ⟨act g₀ f, ⟨φR y, hmemR y hy⟩⟩ p →
        (p.1 = act g₀ f ∧ p.2.1 = φR y) ∨
        (y.ofLp 2 = 0 ∧ p.1 = g₀ ∧ p.2.1 = φL y) := by
    intro y ⟨⟨h1, h2⟩, h3⟩ p hr
    have hfac : ∀ f' : Fin 12, φR y ∈ rdFacet f' ↔ f' = f ∧ y.ofLp 2 = 0 :=
      (facet_collar_mem f hr0 hr1 rfl (by rwa [add_comm]) h3 (abs_le.mp h2).2).2
    have hnotV : ∀ k : Fin 14, φR y ≠ vtx k := by
      intro k hk
      have htwo : ∃ f₁ f₂ : Fin 12, f₁ ≠ f₂ ∧ vtx k ∈ rdFacet f₁ ∧ vtx k ∈ rdFacet f₂ := by
        fin_cases k
        · exact ⟨6, 7, by simp, fVert_mem_rdFacet 6 0, fVert_mem_rdFacet 7 0⟩
        · exact ⟨4, 5, by simp, fVert_mem_rdFacet 4 0, fVert_mem_rdFacet 5 0⟩
        · exact ⟨2, 3, by simp, fVert_mem_rdFacet 2 2, fVert_mem_rdFacet 3 2⟩
        · exact ⟨0, 1, by simp, fVert_mem_rdFacet 0 2, fVert_mem_rdFacet 1 2⟩
        · exact ⟨1, 3, by simp, fVert_mem_rdFacet 1 0, fVert_mem_rdFacet 3 0⟩
        · exact ⟨0, 2, by simp, fVert_mem_rdFacet 0 0, fVert_mem_rdFacet 2 0⟩
        · exact ⟨3, 7, by simp, fVert_mem_rdFacet 3 1, fVert_mem_rdFacet 7 1⟩
        · exact ⟨2, 6, by simp, fVert_mem_rdFacet 2 3, fVert_mem_rdFacet 6 3⟩
        · exact ⟨1, 7, by simp, fVert_mem_rdFacet 1 3, fVert_mem_rdFacet 7 3⟩
        · exact ⟨0, 6, by simp, fVert_mem_rdFacet 0 1, fVert_mem_rdFacet 6 1⟩
        · exact ⟨3, 5, by simp, fVert_mem_rdFacet 3 3, fVert_mem_rdFacet 5 3⟩
        · exact ⟨2, 4, by simp, fVert_mem_rdFacet 2 1, fVert_mem_rdFacet 4 1⟩
        · exact ⟨1, 5, by simp, fVert_mem_rdFacet 1 1, fVert_mem_rdFacet 5 1⟩
        · exact ⟨0, 4, by simp, fVert_mem_rdFacet 0 3, fVert_mem_rdFacet 4 3⟩
      rcases htwo with ⟨f₁, f₂, hne, hf₁, hf₂⟩
      exact hne (((hfac f₁).mp (hk ▸ hf₁)).1.trans ((hfac f₂).mp (hk ▸ hf₂)).1.symm)
    have hgf_eq : y.ofLp 2 = 0 → glueCLM f (φR y) = φL y := fun hz => by
      simpa [φL, φR, hz] using glueCLM_linear_combo f 1 (y.ofLp 1) (y.ofLp 0)
    rcases hr with ⟨e1, e2⟩ | ⟨f₁, hf₁, eg, ex⟩ | ⟨f₁, f₂, hf₁, hf₂, eg, ex⟩ | ⟨k, _, hk, _⟩
    · exact Or.inl ⟨e1.symm, e2.symm⟩
    · rcases (hfac f₁).mp hf₁ with ⟨ef₁, hz⟩
      rw [ef₁] at eg ex
      exact Or.inr ⟨hz, eg.trans (act_invol g₀ f), ex.trans (hgf_eq hz)⟩
    · rcases (hfac f₁).mp hf₁ with ⟨ef₁, hz⟩
      rw [ef₁] at hf₂ eg ex
      have hfacL := (facet_collar_mem f hr0 hr1 rfl h1 (u := 0) le_rfl hδ0.le).2 f₂
      simp only [sub_zero, one_smul] at hfacL
      have hf₂'' : nrm f + y.ofLp 0 • d1 f + y.ofLp 1 • d2 f ∈ rdFacet f₂ := by
        have hpl : φL y = nrm f + y.ofLp 0 • d1 f + y.ofLp 1 • d2 f := by
          dsimp only [φL]; rw [hz, add_zero, one_smul]
        rw [← hpl, ← hgf_eq hz]; exact hf₂
      have ef₂ : f₂ = f := (hfacL.mp hf₂'').1
      rw [ef₂] at eg ex
      exact Or.inl ⟨eg.trans (act_invol (act g₀ f) f), ex.trans (glueCLM_invol f (φR y))⟩
    · exact False.elim (hnotV k hk)
  have hinvL : ∀ x : Euclid3, 0 < ⟪x, nrm f⟫ →
      φL (vec3 (⟪x, d1 f⟫ / ⟪x, nrm f⟫) (2 * ⟪x, d2 f⟫ / ⟪x, nrm f⟫)
        ((1 / 2 : ℝ) * ⟪x, nrm f⟫ - 1)) = x ∧
      (∀ y : Euclid3, -1 < y.ofLp 2 → φL y = x →
        y = vec3 (⟪x, d1 f⟫ / ⟪x, nrm f⟫) (2 * ⟪x, d2 f⟫ / ⟪x, nrm f⟫)
          ((1 / 2 : ℝ) * ⟪x, nrm f⟫ - 1)) := by
    rcases facet_basis_props f with ⟨_, _, _, _, hnn, hd11, hd22, hnd1, hnd2, hd12⟩
    intro x hpos
    have hne : ⟪x, nrm f⟫ ≠ 0 := hpos.ne'
    refine ⟨?_, fun y hy he => ?_⟩
    · dsimp [φL, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]
      have hdec := euclid3_decomp_facet f x
      have c0' : (1 + (1 / 2 * ⟪x, nrm f⟫ - 1)) = 1 / 2 * ⟪x, nrm f⟫ := by ring
      have c1' : 1 / 2 * ⟪x, nrm f⟫ * (⟪x, d1 f⟫ / ⟪x, nrm f⟫) = 1 / 2 * ⟪x, d1 f⟫ := by field_simp
      have c2' : 1 / 2 * ⟪x, nrm f⟫ * (2 * ⟪x, d2 f⟫ / ⟪x, nrm f⟫) = ⟪x, d2 f⟫ := by field_simp
      rw [c0', smul_add, smul_add, smul_smul, smul_smul, c1', c2']; exact hdec.symm
    · have h1y : 0 < 1 + y.ofLp 2 := by linarith
      have hn : ⟪x, nrm f⟫ = 2 * (1 + y.ofLp 2) := by
        rw [← he]; simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnn, real_inner_comm (nrm f) (d1 f), hnd1, real_inner_comm (nrm f) (d2 f), hnd2]; ring
      have ha : ⟪x, d1 f⟫ = 2 * (1 + y.ofLp 2) * y.ofLp 0 := by
        rw [← he]; simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnd1, hd11, real_inner_comm (d1 f) (d2 f), hd12]; ring
      have hb : ⟪x, d2 f⟫ = (1 + y.ofLp 2) * y.ofLp 1 := by
        rw [← he]; simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnd2, hd12, hd22]; ring
      apply euclid3_ext <;> simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, hn, ha, hb]
      · field_simp
      · field_simp
      · ring
  have hφR_eq : ∀ y : Euclid3, φR y = φL (vec3 (y.ofLp 1) (y.ofLp 0) (-y.ofLp 2)) := by
    intro y; simp [φR, φL, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, sub_eq_add_neg]
  have hWB : W ⊆ B := fun y ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
  have hy₀W : vec3 s₀ t₀ 0 ∈ W := by
    refine ⟨?_, ?_⟩ <;> simp [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, r, hδ0]
    linarith
  refine chart_of_compact_inj hB hW hWB hy₀W Ψ hcont ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ he
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    have hinjL : ∀ a b : Euclid3, a ∈ BL → b ∈ BL → φL a = φL b → a = b := fun a b ha hb hab => by
      have hpos : 0 < ⟪φL b, nrm f⟫ := by
        rcases facet_basis_props f with ⟨_, _, _, _, hnn, _, _, hnd1, hnd2, _⟩
        have hn : ⟪φL b, nrm f⟫ = 2 * (1 + b.ofLp 2) := by
          simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnn,
            real_inner_comm (nrm f) (d1 f), hnd1, real_inner_comm (nrm f) (d2 f), hnd2]; ring
        rw [hn]; linarith [(abs_le.mp hb.1.2).1]
      exact ((hinvL _ hpos).2 a (by linarith [(abs_le.mp ha.1.2).1]) hab).trans
        ((hinvL _ hpos).2 b (by linarith [(abs_le.mp hb.1.2).1]) rfl).symm
    have hinjR : ∀ a b : Euclid3, a ∈ BR → b ∈ BR → φR a = φR b → a = b := fun a b ha hb hab => by
      rw [hφR_eq a, hφR_eq b] at hab
      have hswap : ∀ z ∈ BR, vec3 (z.ofLp 1) (z.ofLp 0) (-z.ofLp 2) ∈ BL :=
        fun z ⟨⟨u1, u2⟩, u3⟩ => ⟨⟨by simpa [vec3_ofLp_zero, vec3_ofLp_one, add_comm] using u1,
          by simpa [vec3_ofLp_two] using u2⟩, by simp [vec3_ofLp_two]; linarith⟩
      have heq := hinjL _ _ (hswap a ha) (hswap b hb) hab
      exact euclid3_ext (by simpa [vec3_ofLp_one] using congrArg (fun z : Euclid3 => z.ofLp 1) heq)
        (by simpa [vec3_ofLp_zero] using congrArg (fun z : Euclid3 => z.ofLp 0) heq)
        (by simpa [vec3_ofLp_two] using congrArg (fun z : Euclid3 => z.ofLp 2) heq)
    by_cases hz₁ : y₁.ofLp 2 ≤ 0 <;> by_cases hz₂ : y₂.ofLp 2 ≤ 0
    · have hL₁ : y₁ ∈ BL := ⟨hy₁, hz₁⟩; have hL₂ : y₂ ∈ BL := ⟨hy₂, hz₂⟩
      simp only [Ψ, hz₁, hz₂, ↓reduceIte, ΨL, hL₁, hL₂, ↓reduceDIte, quot_eq_iff_rdRel] at he
      rcases hrel_L y₁ hL₁ _ he with ⟨_, hφ⟩ | ⟨_, hg, _⟩
      · exact hinjL y₁ y₂ hL₁ hL₂ hφ.symm
      · exact False.elim (act_ne_self g₀ f hg.symm)
    · have hL₁ : y₁ ∈ BL := ⟨hy₁, hz₁⟩; have hR₂ : y₂ ∈ BR := ⟨hy₂, (lt_of_not_ge hz₂).le⟩
      simp only [Ψ, hz₁, hz₂, ↓reduceIte, ΨL, ΨR, hL₁, hR₂, ↓reduceDIte, quot_eq_iff_rdRel] at he
      rcases hrel_L y₁ hL₁ _ he with ⟨hg, _⟩ | ⟨hz, _, hφ⟩
      · exact False.elim (act_ne_self g₀ f hg)
      · exact hinjR y₁ y₂ ⟨hy₁, hz.ge⟩ hR₂ hφ.symm
    · have hR₁ : y₁ ∈ BR := ⟨hy₁, (lt_of_not_ge hz₁).le⟩; have hL₂ : y₂ ∈ BL := ⟨hy₂, hz₂⟩
      simp only [Ψ, hz₁, hz₂, ↓reduceIte, ΨL, ΨR, hR₁, hL₂, ↓reduceDIte, quot_eq_iff_rdRel] at he
      rcases hrel_R y₁ hR₁ _ he with ⟨hg, _⟩ | ⟨hz, _, hφ⟩
      · exact False.elim (act_ne_self g₀ f hg.symm)
      · exact hinjL y₁ y₂ ⟨hy₁, hz.le⟩ hL₂ hφ.symm
    · have hR₁ : y₁ ∈ BR := ⟨hy₁, (lt_of_not_ge hz₁).le⟩
      have hR₂ : y₂ ∈ BR := ⟨hy₂, (lt_of_not_ge hz₂).le⟩
      simp only [Ψ, hz₁, hz₂, ↓reduceIte, ΨR, hR₁, hR₂, ↓reduceDIte, quot_eq_iff_rdRel] at he
      rcases hrel_R y₁ hR₁ _ he with ⟨_, hφ⟩ | ⟨hz, _⟩
      · exact hinjR y₁ y₂ hR₁ hR₂ hφ.symm
      · exact False.elim (hz₁ hz.le)
  · have hL : vec3 s₀ t₀ 0 ∈ BL := ⟨hWB hy₀W, le_rfl⟩
    simp [Ψ, ΨL, hL, φL, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, mkPt]
  · rw [isOpen_sigma_iff]; intro g
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    let invL : Euclid3 → Euclid3 := fun x =>
      vec3 (⟪x, d1 f⟫ / ⟪x, nrm f⟫) (2 * ⟪x, d2 f⟫ / ⟪x, nrm f⟫)
        ((1 / 2 : ℝ) * ⟪x, nrm f⟫ - 1)
    let UL : Set Euclid3 := {x | 2 * (1 - δ) < ⟪x, nrm f⟫ ∧ invL x ∈ W}
    have hUL : IsOpen UL := by
      have hpos_open : IsOpen {x : Euclid3 | 2 * (1 - δ) < ⟪x, nrm f⟫} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      have hci : ContinuousOn invL {x | 2 * (1 - δ) < ⟪x, nrm f⟫} := by
        intro x (hx : 2 * (1 - δ) < ⟪x, nrm f⟫)
        have hne : ⟪x, nrm f⟫ ≠ 0 := by linarith
        have hcn : Continuous (fun z : Euclid3 => ⟪z, nrm f⟫) := continuous_id.inner continuous_const
        have hca : Continuous (fun z : Euclid3 => ⟪z, d1 f⟫) := continuous_id.inner continuous_const
        have hcb : Continuous (fun z : Euclid3 => ⟪z, d2 f⟫) := continuous_id.inner continuous_const
        have hvec : Continuous (fun p : ℝ × ℝ × ℝ => vec3 p.1 p.2.1 p.2.2) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
            (continuous_pi (f := fun (p : ℝ × ℝ × ℝ) (j : Fin 3) => ![p.1, p.2.1, p.2.2] j) fun j => by
              fin_cases j
              · exact continuous_fst
              · exact continuous_fst.comp continuous_snd
              · exact continuous_snd.comp continuous_snd)
        exact (hvec.continuousAt.comp
          ((hca.continuousAt.div hcn.continuousAt hne).prodMk
            (((continuous_const.mul hcb).continuousAt.div hcn.continuousAt hne).prodMk
              ((continuous_const.mul hcn).sub continuous_const).continuousAt))).continuousWithinAt
      exact hci.isOpen_inter_preimage hpos_open hW
    by_cases hg0 : g = g₀
    · subst hg0
      have heq : {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W} =
          Subtype.val ⁻¹' UL := by
        ext ⟨x, hxD⟩; constructor
        · rintro ⟨y, hyW, he⟩
          have hφeq : ∃ z ∈ W, z.ofLp 2 ≤ 0 ∧ φL z = x := by
            by_cases hz : y.ofLp 2 ≤ 0
            · have hL : y ∈ BL := ⟨hWB hyW, hz⟩
              simp only [Ψ, hz, ↓reduceIte, ΨL, hL, ↓reduceDIte, quot_eq_iff_rdRel] at he
              rcases hrel_L y hL _ he with ⟨_, hφ⟩ | ⟨_, hne, _⟩
              · exact ⟨y, hyW, hz, hφ.symm⟩
              · exact False.elim (act_ne_self g f hne.symm)
            · have hR : y ∈ BR := ⟨hWB hyW, (lt_of_not_ge hz).le⟩
              simp only [Ψ, hz, ↓reduceIte, ΨR, hR, ↓reduceDIte, quot_eq_iff_rdRel] at he
              rcases hrel_R y hR _ he with ⟨hne, _⟩ | ⟨hz0, _, _⟩
              · exact False.elim (act_ne_self g f hne.symm)
              · exact False.elim (hz hz0.le)
          rcases hφeq with ⟨z, hzW, _, rfl⟩
          have hnn : ⟪φL z, nrm f⟫ = 2 * (1 + z.ofLp 2) := by
            rcases facet_basis_props f with ⟨_, _, _, _, hnn, _, _, hnd1, hnd2, _⟩
            simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnn, real_inner_comm (nrm f) (d1 f), hnd1, real_inner_comm (nrm f) (d2 f), hnd2]; ring
          have hgt : 2 * (1 - δ) < ⟪φL z, nrm f⟫ := by
            rw [hnn]; linarith [(abs_lt.mp hzW.2).1]
          refine ⟨hgt, ?_⟩
          have hzeq := (hinvL (φL z) (by linarith)).2 z (by linarith [(abs_lt.mp hzW.2).1]) rfl
          dsimp only [invL]; rwa [← hzeq]
        · rintro ⟨hgt, hiW⟩
          have hzle : (invL x).ofLp 2 ≤ 0 := by
            simp only [invL, vec3_ofLp_two]; linarith [hxD f]
          have hL : invL x ∈ BL := ⟨hWB hiW, hzle⟩
          refine ⟨invL x, hiW, ?_⟩
          simp only [Ψ, hzle, ↓reduceIte, ΨL, hL, ↓reduceDIte]
          congr 2; exact Subtype.ext ((hinvL x (by linarith)).1)
      change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W}
      rw [heq]; exact hUL.preimage continuous_subtype_val
    · by_cases hg1 : g = act g₀ f
      · subst hg1
        have heq : {x : rdCell | Quot.mk rdGluing.glueStep ⟨act g₀ f, x⟩ ∈ Ψ '' W} =
            Subtype.val ⁻¹' UL := by
          ext ⟨x, hxD⟩; constructor
          · rintro ⟨y, hyW, he⟩
            have hφeq : ∃ z ∈ W, 0 ≤ z.ofLp 2 ∧ φR z = x := by
              by_cases hz : y.ofLp 2 ≤ 0
              · have hL : y ∈ BL := ⟨hWB hyW, hz⟩
                simp only [Ψ, hz, ↓reduceIte, ΨL, hL, ↓reduceDIte, quot_eq_iff_rdRel] at he
                rcases hrel_L y hL _ he with ⟨hne, _⟩ | ⟨hz0, _, hφ⟩
                · exact False.elim (act_ne_self g₀ f hne)
                · exact ⟨y, hyW, hz0.ge, hφ.symm⟩
              · have hR : y ∈ BR := ⟨hWB hyW, (lt_of_not_ge hz).le⟩
                simp only [Ψ, hz, ↓reduceIte, ΨR, hR, ↓reduceDIte, quot_eq_iff_rdRel] at he
                rcases hrel_R y hR _ he with ⟨_, hφ⟩ | ⟨hz0, _⟩
                · exact ⟨y, hyW, (lt_of_not_ge hz).le, hφ.symm⟩
                · exact False.elim (hz hz0.le)
            rcases hφeq with ⟨z, hzW, _, rfl⟩
            let z' := vec3 (z.ofLp 1) (z.ofLp 0) (-z.ofLp 2)
            have hz'W : z' ∈ W := ⟨by simpa [z', vec3_ofLp_zero, vec3_ofLp_one, add_comm] using hzW.1,
              by simpa [z', vec3_ofLp_two] using hzW.2⟩
            change φR z ∈ UL
            rw [show φR z = φL z' from hφR_eq z]
            have hnn : ⟪φL z', nrm f⟫ = 2 * (1 + z'.ofLp 2) := by
              rcases facet_basis_props f with ⟨_, _, _, _, hnn, _, _, hnd1, hnd2, _⟩
              simp only [φL, inner_smul_left, inner_add_left, conj_trivial, hnn, real_inner_comm (nrm f) (d1 f), hnd1, real_inner_comm (nrm f) (d2 f), hnd2]; ring
            have hgt : 2 * (1 - δ) < ⟪φL z', nrm f⟫ := by
              rw [hnn]; linarith [(abs_lt.mp hz'W.2).1]
            refine ⟨hgt, ?_⟩
            have hzeq := (hinvL (φL z') (by linarith)).2 z' (by linarith [(abs_lt.mp hz'W.2).1]) rfl
            dsimp only [invL]; rwa [← hzeq]
          · rintro ⟨hgt, hiW⟩
            let z := vec3 ((invL x).ofLp 1) ((invL x).ofLp 0) (-(invL x).ofLp 2)
            have hzW : z ∈ W := ⟨by simpa [z, vec3_ofLp_zero, vec3_ofLp_one, add_comm] using hiW.1,
              by simpa [z, vec3_ofLp_two] using hiW.2⟩
            have hzge : 0 ≤ z.ofLp 2 := by
              simp only [z, invL, vec3_ofLp_two]; linarith [hxD f]
            have hR : z ∈ BR := ⟨hWB hzW, hzge⟩
            have hφz : φR z = x := by
              rw [hφR_eq z]
              have : vec3 (z.ofLp 1) (z.ofLp 0) (-z.ofLp 2) = invL x :=
                euclid3_ext rfl rfl (by simp [z, vec3_ofLp_two])
              rw [this]; exact (hinvL x (by linarith)).1
            refine ⟨z, hzW, ?_⟩
            by_cases hz0 : z.ofLp 2 ≤ 0
            · have hz_eq : z.ofLp 2 = 0 := le_antisymm hz0 hzge
              simp only [Ψ, hz0, ↓reduceIte, hagree z (hWB hzW) hz_eq, ΨR, hR, ↓reduceDIte]
              congr 2; exact Subtype.ext hφz
            · simp only [Ψ, hz0, ↓reduceIte, ΨR, hR, ↓reduceDIte]
              congr 2; exact Subtype.ext hφz
        change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨act g₀ f, x⟩ ∈ Ψ '' W}
        rw [heq]; exact hUL.preimage continuous_subtype_val
      · convert isOpen_empty; ext x; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨y, hyW, he⟩
        by_cases hz : y.ofLp 2 ≤ 0
        · have hL : y ∈ BL := ⟨hWB hyW, hz⟩
          simp only [Ψ, hz, ↓reduceIte, ΨL, hL, ↓reduceDIte, quot_eq_iff_rdRel] at he
          rcases hrel_L y hL _ he with ⟨e, _⟩ | ⟨_, e, _⟩
          · exact hg0 e
          · exact hg1 e
        · have hR : y ∈ BR := ⟨hWB hyW, (lt_of_not_ge hz).le⟩
          simp only [Ψ, hz, ↓reduceIte, ΨR, hR, ↓reduceDIte, quot_eq_iff_rdRel] at he
          rcases hrel_R y hR _ he with ⟨e, _⟩ | ⟨_, e, _⟩
          · exact hg1 e
          · exact hg0 e

/-- Chart 3: relative interior point of an edge `(f, i)`. -/
noncomputable def edgeInVec (f : Fin 12) (u w : Fin 14) : Euclid3 :=
  nrm f - (1 / 2 : ℝ) • (vtx u + vtx w)

lemma edge_wedge_props (f : Fin 12) (i : Fin 4) :
    let u := fVert f i
    let w := fVert f (i + 1)
    let fp := oppFacet f i
    let a := edgeInVec fp u w
    let b := edgeInVec f u w
    ⟪a, nrm fp⟫ = 0 ∧ ⟪a, nrm f⟫ = -1 ∧
    ⟪b, nrm f⟫ = 0 ∧ ⟪b, nrm fp⟫ = -1 ∧
    glueCLM f b = edgeInVec f (fVert f (sigmaSwap i)) (fVert f (sigmaSwap (i + 1))) ∧
    (∀ (τ s t : ℝ), 0 < τ → τ < 1 → 0 ≤ s → 0 ≤ t → s + t ≤ min τ (1 - τ) / 3 →
      let x := (1 - τ) • vtx u + τ • vtx w + s • a + t • b
      x ∈ rdCell ∧
      (x ∈ rdFacet fp ↔ t = 0) ∧
      (x ∈ rdFacet f ↔ s = 0) ∧
      (∀ f' : Fin 12, x ∈ rdFacet f' → f' = fp ∨ f' = f)) ∧
    (∀ (x : Euclid3),
      ∃ τ : ℝ, ∀ (τ' s' t' : ℝ),
        (1 - τ') • vtx u + τ' • vtx w + s' • a + t' • b = x →
          s' = 2 - ⟪x, nrm f⟫ ∧ t' = 2 - ⟪x, nrm fp⟫ ∧ τ' = τ) := by
  set u := fVert f i; set w := fVert f (i + 1); set fp := oppFacet f i
  set a := edgeInVec fp u w; set b := edgeInVec f u w
  have hdots : ⟪a, nrm fp⟫ = 0 ∧ ⟪a, nrm f⟫ = -1 ∧
      ⟪b, nrm f⟫ = 0 ∧ ⟪b, nrm fp⟫ = -1 ∧
      ⟪vtx u, nrm f⟫ = 2 ∧ ⟪vtx w, nrm f⟫ = 2 ∧
      ⟪vtx u, nrm fp⟫ = 2 ∧ ⟪vtx w, nrm fp⟫ = 2 := by
    have huf : ⟪vtx u, nrm f⟫ = 2 := (fVert_mem_rdFacet f i).2
    have hwf : ⟪vtx w, nrm f⟫ = 2 := (fVert_mem_rdFacet f (i + 1)).2
    have hup : ⟪vtx u, nrm fp⟫ = 2 := (fVert_mem_oppFacet f i).1.2
    have hwp : ⟪vtx w, nrm fp⟫ = 2 := (fVert_mem_oppFacet f i).2.2
    have hff : ⟪nrm f, nrm f⟫ = 2 := (nrm_mem_rdFacet f).2
    have hpp : ⟪nrm fp, nrm fp⟫ = 2 := (nrm_mem_rdFacet fp).2
    have hfpZ : dotZ (nrmZ f) (nrmZ fp) = 1 := by dsimp only [fp]; fin_cases f <;> fin_cases i <;> rfl
    have hfp : ⟪nrm f, nrm fp⟫ = 1 := by rw [inner_nrm_nrm, hfpZ]; norm_num
    have hpf : ⟪nrm fp, nrm f⟫ = 1 := by rw [real_inner_comm, hfp]
    refine ⟨?_, ?_, ?_, ?_, huf, hwf, hup, hwp⟩ <;>
      (simp only [a, b, edgeInVec, inner_sub_left, inner_smul_left, inner_add_left,
         conj_trivial, huf, hwf, hup, hwp, hff, hpp, hfp, hpf]; norm_num)
  rcases hdots with ⟨hap, haf, hbf, hbp, huf, hwf, hup, hwp⟩
  have hgb : glueCLM f b = edgeInVec f (fVert f (sigmaSwap i)) (fVert f (sigmaSwap (i + 1))) := by
    have hgn : glueCLM f (nrm f) = nrm f := by simpa using glueCLM_linear_combo f 1 0 0
    simp only [b, u, w, edgeInVec, map_sub, map_smul, map_add, hgn, glueCLM_fVert]
  have hother : ∀ f' : Fin 12, f' ≠ fp → f' ≠ f →
      (⟪vtx u, nrm f'⟫ ≤ 0 ∧ ⟪vtx w, nrm f'⟫ ≤ 2) ∨
      (⟪vtx u, nrm f'⟫ ≤ 2 ∧ ⟪vtx w, nrm f'⟫ ≤ 0) := by
    intro f' h1 h2
    have hnot : ¬ (⟪vtx u, nrm f'⟫ = 2 ∧ ⟪vtx w, nrm f'⟫ = 2) := fun ⟨ea, eb⟩ => by
      have hm : (1 - (1 / 2 : ℝ)) • vtx u + (1 / 2 : ℝ) • vtx w ∈ rdFacet f' :=
        ⟨convex_rdCell (vtx_mem_rdCell u) (vtx_mem_rdCell w) (by norm_num) (by norm_num) (by ring),
          by simp [inner_add_left, inner_smul_left, ea, eb]; ring⟩
      rcases (edge_interior_facets f i (by norm_num) (by norm_num) f').mp hm with rfl | rfl
      · exact h2 rfl
      · exact h1 rfl
    have hdisc : ∀ k : Fin 14, ⟪vtx k, nrm f'⟫ ≤ 0 ∨ ⟪vtx k, nrm f'⟫ = 2 :=
      fun k => vtx_nrm_le_zero_or_eq_two k f'
    rcases hdisc u with hu0 | hu2
    · exact Or.inl ⟨hu0, vtx_mem_rdCell w f'⟩
    · rcases hdisc w with hw0 | hw2
      · exact Or.inr ⟨vtx_mem_rdCell u f', hw0⟩
      · exact False.elim (hnot ⟨hu2, hw2⟩)
  have hab_bound : ∀ f' : Fin 12, ⟪a, nrm f'⟫ ≤ 4 ∧ ⟪b, nrm f'⟫ ≤ 4 := by
    intro f'
    have hna : ⟪nrm fp, nrm f'⟫ ≤ 2 := (nrm_mem_rdFacet fp).1 f'
    have hnb : ⟪nrm f, nrm f'⟫ ≤ 2 := (nrm_mem_rdFacet f).1 f'
    have hneg : ∀ k : Fin 14, -2 ≤ ⟪vtx k, nrm f'⟫ := fun k => by
      have : ∃ j : Fin 12, nrm j = -nrm f' := by
        fin_cases f'
        · exact ⟨3, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨2, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨1, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨0, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨7, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨6, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨5, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨4, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨11, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨10, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨9, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
        · exact ⟨8, euclid3_ext (by norm_num [nrm, vec3_ofLp_zero]) (by norm_num [nrm, vec3_ofLp_one]) (by norm_num [nrm, vec3_ofLp_two])⟩
      rcases this with ⟨j, hj⟩
      have := vtx_mem_rdCell k j; rw [hj, inner_neg_right] at this; linarith
    constructor <;>
      simp only [a, b, edgeInVec, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial] <;>
      linarith [hneg u, hneg w]
  refine ⟨hap, haf, hbf, hbp, hgb, ?_, ?_⟩
  · intro τ s t hτ0 hτ1 hs0 ht0 hst
    have hmin1 : s + t ≤ τ / 3 := hst.trans (by linarith [min_le_left τ (1 - τ)])
    have hmin2 : s + t ≤ (1 - τ) / 3 := hst.trans (by linarith [min_le_right τ (1 - τ)])
    set x := (1 - τ) • vtx u + τ • vtx w + s • a + t • b
    have hxf : ⟪x, nrm f⟫ = 2 - s := by
      simp only [x, inner_add_left, inner_smul_left, conj_trivial, huf, hwf, haf, hbf]; ring
    have hxfp : ⟪x, nrm fp⟫ = 2 - t := by
      simp only [x, inner_add_left, inner_smul_left, conj_trivial, hup, hwp, hap, hbp]; ring
    have hlt_other : ∀ f' : Fin 12, f' ≠ fp → f' ≠ f → ⟪x, nrm f'⟫ < 2 := by
      intro f' h1 h2
      rcases hab_bound f' with ⟨ha3, hb3⟩
      simp only [x, inner_add_left, inner_smul_left, conj_trivial]
      rcases hother f' h1 h2 with ⟨hu0, hw2⟩ | ⟨hu2, hw0⟩ <;> nlinarith
    have hxD : x ∈ rdCell := fun f' => by
      by_cases h1 : f' = fp
      · subst h1; linarith
      · by_cases h2 : f' = f
        · subst h2; linarith
        · exact (hlt_other f' h1 h2).le
    refine ⟨hxD, ⟨fun h => by linarith [h.2], fun h => ⟨hxD, by linarith⟩⟩,
      ⟨fun h => by linarith [h.2], fun h => ⟨hxD, by linarith⟩⟩,
      fun f' hf' => ?_⟩
    by_contra hnot; push Not at hnot
    exact (hlt_other f' hnot.1 hnot.2).ne hf'.2
  · intro x
    set ew := vtx w - vtx u
    have hew : ⟪ew, ew⟫ = 3 := by
      have hZ : dotZ (vtxZ w) (vtxZ w) - dotZ (vtxZ w) (vtxZ u) -
          dotZ (vtxZ u) (vtxZ w) + dotZ (vtxZ u) (vtxZ u) = 3 := by
        dsimp only [u, w]; fin_cases f <;> fin_cases i <;> rfl
      have hvw : ∀ p q : Fin 14, ⟪vtx p, vtx q⟫ = (dotZ (vtxZ p) (vtxZ q) : ℝ) := fun p q => by
        simp [inner_expand, vtx_eq_vtxZ, dotZ]
      have : ⟪ew, ew⟫ = (dotZ (vtxZ w) (vtxZ w) - dotZ (vtxZ w) (vtxZ u) -
          dotZ (vtxZ u) (vtxZ w) + dotZ (vtxZ u) (vtxZ u) : ℝ) := by
        simp only [ew, inner_sub_left, inner_sub_right, hvw]; ring
      rw [this]; exact_mod_cast hZ
    refine ⟨(1 / 3 : ℝ) * ⟪x - vtx u - (2 - ⟪x, nrm f⟫) • a - (2 - ⟪x, nrm fp⟫) • b, ew⟫,
      fun τ' s' t' he => ?_⟩
    have hs' : s' = 2 - ⟪x, nrm f⟫ := by
      have := congrArg (fun z => ⟪z, nrm f⟫) he
      simp only [inner_add_left, inner_smul_left, conj_trivial] at this
      rw [huf, hwf, haf, hbf] at this; linarith
    have ht' : t' = 2 - ⟪x, nrm fp⟫ := by
      have := congrArg (fun z => ⟪z, nrm fp⟫) he
      simp only [inner_add_left, inner_smul_left, conj_trivial] at this
      rw [hup, hwp, hap, hbp] at this; linarith
    refine ⟨hs', ht', ?_⟩
    have hsub : x - vtx u - s' • a - t' • b = τ' • ew := by rw [← he]; module
    rw [← hs', ← ht', hsub, inner_smul_left, conj_trivial, hew]; ring

lemma edge_wedge_inv_continuous (f : Fin 12) (i : Fin 4) :
    let u := fVert f i
    let w := fVert f (i + 1)
    let fp := oppFacet f i
    let a := edgeInVec fp u w
    let b := edgeInVec f u w
    ∃ inv : Euclid3 → Euclid3, Continuous inv ∧
      (∀ x : Euclid3,
        (inv x).ofLp 0 = 2 - ⟪x, nrm f⟫ ∧
        (inv x).ofLp 1 = 2 - ⟪x, nrm fp⟫ ∧
        (1 - (inv x).ofLp 2) • vtx u + (inv x).ofLp 2 • vtx w +
          (inv x).ofLp 0 • a + (inv x).ofLp 1 • b = x) ∧
      (∀ τ s t : ℝ,
        inv ((1 - τ) • vtx u + τ • vtx w + s • a + t • b) = vec3 s t τ) := by
  set u := fVert f i; set w := fVert f (i + 1); set fp := oppFacet f i
  set a := edgeInVec fp u w; set b := edgeInVec f u w
  set ew := vtx w - vtx u
  let inv : Euclid3 → Euclid3 := fun x =>
    let s := 2 - ⟪x, nrm f⟫
    let t := 2 - ⟪x, nrm fp⟫
    let τ := (1 / 3 : ℝ) * ⟪x - vtx u - s • a - t • b, ew⟫
    vec3 s t τ
  have hcont : Continuous inv := by
    have cs : Continuous (fun x : Euclid3 => 2 - ⟪x, nrm f⟫) :=
      continuous_const.sub (continuous_id.inner continuous_const)
    have ct : Continuous (fun x : Euclid3 => 2 - ⟪x, nrm fp⟫) :=
      continuous_const.sub (continuous_id.inner continuous_const)
    have cτ : Continuous (fun x : Euclid3 =>
        (1 / 3 : ℝ) * ⟪x - vtx u - (2 - ⟪x, nrm f⟫) • a - (2 - ⟪x, nrm fp⟫) • b, ew⟫) :=
      continuous_const.mul
        ((((continuous_id.sub continuous_const).sub (cs.smul continuous_const)).sub
          (ct.smul continuous_const)).inner continuous_const)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
      fin_cases j
      · exact cs
      · exact ct
      · exact cτ)
  have hleft : ∀ τ s t : ℝ,
      inv ((1 - τ) • vtx u + τ • vtx w + s • a + t • b) = vec3 s t τ := by
    intro τ s t
    rcases (edge_wedge_props f i).2.2.2.2.2.2 ((1 - τ) • vtx u + τ • vtx w + s • a + t • b)
      with ⟨τ₀, hτ₀⟩
    rcases hτ₀ τ s t rfl with ⟨hs, ht, rfl⟩
    apply euclid3_ext
    · exact hs.symm
    · exact ht.symm
    · dsimp [inv, vec3_ofLp_two]
      set x := (1 - τ) • vtx u + τ • vtx w + s • a + t • b
      have hsub : x - vtx u - s • a - t • b = τ • ew := by dsimp [x, ew]; module
      have hew : ⟪ew, ew⟫ = 3 := by
        have hZ : dotZ (vtxZ w) (vtxZ w) - dotZ (vtxZ w) (vtxZ u) -
            dotZ (vtxZ u) (vtxZ w) + dotZ (vtxZ u) (vtxZ u) = 3 := by
          dsimp only [u, w]; fin_cases f <;> fin_cases i <;> rfl
        have hvw : ∀ p q : Fin 14, ⟪vtx p, vtx q⟫ = (dotZ (vtxZ p) (vtxZ q) : ℝ) := fun p q => by
          simp [inner_expand, vtx_eq_vtxZ, dotZ]
        have : ⟪ew, ew⟫ = (dotZ (vtxZ w) (vtxZ w) - dotZ (vtxZ w) (vtxZ u) -
            dotZ (vtxZ u) (vtxZ w) + dotZ (vtxZ u) (vtxZ u) : ℝ) := by
          simp only [ew, inner_sub_left, inner_sub_right, hvw]; ring
        rw [this]; exact_mod_cast hZ
      rw [← hs, ← ht, hsub, inner_smul_left, conj_trivial, hew]; ring
  have hright : ∀ x : Euclid3,
      (1 - (inv x).ofLp 2) • vtx u + (inv x).ofLp 2 • vtx w +
        (inv x).ofLp 0 • a + (inv x).ofLp 1 • b = x := by
    let L : Euclid3 →ₗ[ℝ] Euclid3 :=
      { toFun := fun z => z.ofLp 0 • a + z.ofLp 1 • b + z.ofLp 2 • ew
        map_add' := fun z₁ z₂ => by
          simp only [ofLp_add, add_smul]; abel
        map_smul' := fun r z => by
          simp only [ofLp_smul, mul_smul,
            RingHom.id_apply, smul_add] }
    have hLinj : Function.Injective L := fun z₁ z₂ he => by
      have h1 := hleft (z₁.ofLp 2) (z₁.ofLp 0) (z₁.ofLp 1)
      have h2 := hleft (z₂.ofLp 2) (z₂.ofLp 0) (z₂.ofLp 1)
      have harg : (1 - z₁.ofLp 2) • vtx u + z₁.ofLp 2 • vtx w + z₁.ofLp 0 • a + z₁.ofLp 1 • b =
          (1 - z₂.ofLp 2) • vtx u + z₂.ofLp 2 • vtx w + z₂.ofLp 0 • a + z₂.ofLp 1 • b := by
        have h1' : (1 - z₁.ofLp 2) • vtx u + z₁.ofLp 2 • vtx w + z₁.ofLp 0 • a + z₁.ofLp 1 • b =
            vtx u + L z₁ := by dsimp [L, ew]; module
        have h2' : (1 - z₂.ofLp 2) • vtx u + z₂.ofLp 2 • vtx w + z₂.ofLp 0 • a + z₂.ofLp 1 • b =
            vtx u + L z₂ := by dsimp [L, ew]; module
        rw [h1', h2', he]
      rw [harg, h2] at h1
      exact euclid3_ext (by simpa [vec3_ofLp_zero] using congrArg (fun p => p.ofLp 0) h1.symm)
        (by simpa [vec3_ofLp_one] using congrArg (fun p => p.ofLp 1) h1.symm)
        (by simpa [vec3_ofLp_two] using congrArg (fun p => p.ofLp 2) h1.symm)
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
    intro x
    rcases hLsurj (x - vtx u) with ⟨z, hz⟩
    have hx : (1 - z.ofLp 2) • vtx u + z.ofLp 2 • vtx w + z.ofLp 0 • a + z.ofLp 1 • b = x := by
      have : (1 - z.ofLp 2) • vtx u + z.ofLp 2 • vtx w + z.ofLp 0 • a + z.ofLp 1 • b =
          vtx u + L z := by dsimp [L, ew]; module
      rw [this, hz]; abel
    have hinv := hleft (z.ofLp 2) (z.ofLp 0) (z.ofLp 1)
    rw [hx] at hinv
    have h0 : (inv x).ofLp 0 = z.ofLp 0 := by
      simpa [vec3_ofLp_zero] using congrArg (fun p => p.ofLp 0) hinv
    have h1 : (inv x).ofLp 1 = z.ofLp 1 := by
      simpa [vec3_ofLp_one] using congrArg (fun p => p.ofLp 1) hinv
    have h2 : (inv x).ofLp 2 = z.ofLp 2 := by
      simpa [vec3_ofLp_two] using congrArg (fun p => p.ofLp 2) hinv
    rw [h0, h1, h2, hx]
  exact ⟨inv, hcont, fun x => ⟨rfl, rfl, hright x⟩, hleft⟩

lemma edge_next_side (f : Fin 12) (i : Fin 4) :
    let f₁ := oppFacet f (sideTwist i)
    let j := sigmaSwap (sideTwist i)
    oppFacet f₁ j = f ∧
    fVert f₁ j = fVert f (sigmaSwap i) ∧
    fVert f₁ (j + 1) = fVert f (sigmaSwap (i + 1)) :=
  ⟨by fin_cases f <;> fin_cases i <;> rfl,
   by fin_cases f <;> fin_cases i <;> rfl,
   by fin_cases f <;> fin_cases i <;> rfl⟩

lemma vtx_three_facets (k : Fin 14) :
    ∃ a b c : Fin 12, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      vtx k ∈ rdFacet a ∧ vtx k ∈ rdFacet b ∧ vtx k ∈ rdFacet c := by
  fin_cases k
  · exact ⟨6, 7, 10, by simp, by simp, by simp, fVert_mem_rdFacet 6 0, fVert_mem_rdFacet 7 0, fVert_mem_rdFacet 10 2⟩
  · exact ⟨4, 5, 8, by simp, by simp, by simp, fVert_mem_rdFacet 4 0, fVert_mem_rdFacet 5 0, fVert_mem_rdFacet 8 2⟩
  · exact ⟨2, 3, 9, by simp, by simp, by simp, fVert_mem_rdFacet 2 2, fVert_mem_rdFacet 3 2, fVert_mem_rdFacet 9 0⟩
  · exact ⟨0, 1, 8, by simp, by simp, by simp, fVert_mem_rdFacet 0 2, fVert_mem_rdFacet 1 2, fVert_mem_rdFacet 8 0⟩
  · exact ⟨1, 3, 5, by simp, by simp, by simp, fVert_mem_rdFacet 1 0, fVert_mem_rdFacet 3 0, fVert_mem_rdFacet 5 2⟩
  · exact ⟨0, 2, 4, by simp, by simp, by simp, fVert_mem_rdFacet 0 0, fVert_mem_rdFacet 2 0, fVert_mem_rdFacet 4 2⟩
  · exact ⟨3, 7, 11, by simp, by simp, by simp, fVert_mem_rdFacet 3 1, fVert_mem_rdFacet 7 1, fVert_mem_rdFacet 11 1⟩
  · exact ⟨2, 6, 11, by simp, by simp, by simp, fVert_mem_rdFacet 2 3, fVert_mem_rdFacet 6 3, fVert_mem_rdFacet 11 3⟩
  · exact ⟨1, 7, 10, by simp, by simp, by simp, fVert_mem_rdFacet 1 3, fVert_mem_rdFacet 7 3, fVert_mem_rdFacet 10 3⟩
  · exact ⟨0, 6, 10, by simp, by simp, by simp, fVert_mem_rdFacet 0 1, fVert_mem_rdFacet 6 1, fVert_mem_rdFacet 10 1⟩
  · exact ⟨3, 5, 9, by simp, by simp, by simp, fVert_mem_rdFacet 3 3, fVert_mem_rdFacet 5 3, fVert_mem_rdFacet 9 3⟩
  · exact ⟨2, 4, 9, by simp, by simp, by simp, fVert_mem_rdFacet 2 1, fVert_mem_rdFacet 4 1, fVert_mem_rdFacet 9 1⟩
  · exact ⟨1, 5, 8, by simp, by simp, by simp, fVert_mem_rdFacet 1 1, fVert_mem_rdFacet 5 1, fVert_mem_rdFacet 8 1⟩
  · exact ⟨0, 4, 8, by simp, by simp, by simp, fVert_mem_rdFacet 0 3, fVert_mem_rdFacet 4 3, fVert_mem_rdFacet 8 3⟩

def edgeTau (fl : Bool) (τ : ℝ) : ℝ := if fl then 1 - τ else τ

lemma edgeTau_invol (fl : Bool) (τ : ℝ) : edgeTau fl (edgeTau fl τ) = τ := by
  cases fl <;> dsimp only [edgeTau]
  · change τ = τ; rfl
  · change 1 - (1 - τ) = τ; ring

def edgePt (f : Fin 12) (i : Fin 4) (fl : Bool) (τ s t : ℝ) : Euclid3 :=
  (1 - edgeTau fl τ) • vtx (fVert f i) + edgeTau fl τ • vtx (fVert f (i + 1)) +
    s • edgeInVec (oppFacet f i) (fVert f i) (fVert f (i + 1)) +
    t • edgeInVec f (fVert f i) (fVert f (i + 1))

lemma edge_quad_isOpen (g : CellIdx) (f : Fin 12) (i : Fin 4) (fl : Bool)
    (W : Set Euclid3) (hW : IsOpen W) (Ψ : Euclid3 → rdGluing.gluedSpace)
    (rot : ℝ → ℝ → ℝ × ℝ) (hcr : Continuous (fun q : ℝ × ℝ => rot q.1 q.2))
    (unrot : ℝ → ℝ → ℝ × ℝ)
    (hrot_inv : ∀ a b : ℝ, rot (unrot a b).1 (unrot a b).2 = (a, b))
    (hunrot_inv : ∀ s t : ℝ, unrot (rot s t).1 (rot s t).2 = (s, t))
    (honly : ∀ (x : rdCell) (y : Euclid3), y ∈ W →
      Ψ y = Quot.mk rdGluing.glueStep ⟨g, x⟩ →
      x.1 = edgePt f i fl (y.ofLp 2) (unrot (y.ofLp 0) (y.ofLp 1)).1 (unrot (y.ofLp 0) (y.ofLp 1)).2)
    (hback : ∀ (x : rdCell) (y : Euclid3), y ∈ W →
      0 ≤ (unrot (y.ofLp 0) (y.ofLp 1)).1 → 0 ≤ (unrot (y.ofLp 0) (y.ofLp 1)).2 →
      edgePt f i fl (y.ofLp 2) (unrot (y.ofLp 0) (y.ofLp 1)).1 (unrot (y.ofLp 0) (y.ofLp 1)).2 = x.1 →
      Ψ y = Quot.mk rdGluing.glueStep ⟨g, x⟩) :
    IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W} := by
  rcases edge_wedge_inv_continuous f i with ⟨inv, hci, hr, hl⟩
  let r : Euclid3 → Euclid3 := fun x =>
    let z := inv x
    let p := rot (z.ofLp 0) (z.ofLp 1)
    vec3 p.1 p.2 (edgeTau fl (z.ofLp 2))
  have hcont_r : Continuous r := by
    have h0 : Continuous (fun x => (inv x).ofLp 0) := (coordCLM 0).continuous.comp hci
    have h1 : Continuous (fun x => (inv x).ofLp 1) := (coordCLM 1).continuous.comp hci
    have h2 : Continuous (fun x => edgeTau fl ((inv x).ofLp 2)) := by
      cases fl
      · exact (coordCLM 2).continuous.comp hci
      · exact continuous_const.sub ((coordCLM 2).continuous.comp hci)
    have hp : Continuous (fun x => rot ((inv x).ofLp 0) ((inv x).ofLp 1)) := hcr.comp (h0.prodMk h1)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst.comp hp
      · exact continuous_snd.comp hp
      · exact h2)
  have heq : {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W} =
      Subtype.val ⁻¹' (r ⁻¹' W) := by
    ext x; constructor
    · rintro ⟨y, hyW, he⟩
      have hx := honly x y hyW he
      have hry : r x.1 = y := by
        dsimp only [r]
        have hinv : inv x.1 = vec3 (unrot (y.ofLp 0) (y.ofLp 1)).1
            (unrot (y.ofLp 0) (y.ofLp 1)).2 (edgeTau fl (y.ofLp 2)) := by
          rw [hx]; exact hl _ _ _
        rw [hinv, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, hrot_inv, edgeTau_invol]
        exact euclid3_ext (vec3_ofLp_zero _ _ _) (vec3_ofLp_one _ _ _) (vec3_ofLp_two _ _ _)
      change r x.1 ∈ W; rwa [hry]
    · intro hxW
      have hyW : r x.1 ∈ W := hxW
      have hu : unrot ((r x.1).ofLp 0) ((r x.1).ofLp 1) = ((inv x.1).ofLp 0, (inv x.1).ofLp 1) := by
        dsimp only [r]; rw [vec3_ofLp_zero, vec3_ofLp_one]; exact hunrot_inv _ _
      have hs0 : 0 ≤ (unrot ((r x.1).ofLp 0) ((r x.1).ofLp 1)).1 := by
        rw [hu, (hr x.1).1]; linarith [x.2 f]
      have ht0 : 0 ≤ (unrot ((r x.1).ofLp 0) ((r x.1).ofLp 1)).2 := by
        rw [hu, (hr x.1).2.1]; linarith [x.2 (oppFacet f i)]
      refine ⟨r x.1, hyW, hback x (r x.1) hyW hs0 ht0 ?_⟩
      dsimp only [edgePt]; rw [hu]
      have h2 : edgeTau fl ((r x.1).ofLp 2) = (inv x.1).ofLp 2 := by
        dsimp only [r]; rw [vec3_ofLp_two, edgeTau_invol]
      rw [h2]; exact (hr x.1).2.2
  rw [heq]
  exact (hW.preimage hcont_r).preimage continuous_subtype_val

open Classical in
lemma chart_edge_interior (g₀ : CellIdx) (f₀ : Fin 12) (i₀ : Fin 4) {τ₀ : ℝ}
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1) :
    let x₀ := (1 - τ₀) • vtx (fVert f₀ i₀) + τ₀ • vtx (fVert f₀ (i₀ + 1))
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧
      Quot.mk rdGluing.glueStep (mkPt g₀ x₀
        (convex_rdCell (vtx_mem_rdCell _) (vtx_mem_rdCell _)
          (by linarith) (by linarith) (by ring))) ∈ U ∧
      IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  -- Extract the 4-step edge cycle (f_r, i_r, flip_r) for r = 0, 1, 2, 3
  let f₁ := oppFacet f₀ (sideTwist i₀)
  let i₁ := sigmaSwap (sideTwist i₀); let fl₁ : Bool := false
  rcases edge_next_side f₀ i₀ with ⟨hopp₁, hv₁a, hv₁b⟩
  have hv₁ : if fl₁ then fVert f₁ (i₁ + 1) = fVert f₀ (sigmaSwap i₀) ∧ fVert f₁ i₁ = fVert f₀ (sigmaSwap (i₀ + 1))
      else fVert f₁ i₁ = fVert f₀ (sigmaSwap i₀) ∧ fVert f₁ (i₁ + 1) = fVert f₀ (sigmaSwap (i₀ + 1)) := ⟨hv₁a, hv₁b⟩
  let f₂ := oppFacet f₁ (sideTwist i₁)
  let i₂ := sigmaSwap (sideTwist i₁); let fl₂ : Bool := false
  rcases edge_next_side f₁ i₁ with ⟨hopp₂, hv₂a, hv₂b⟩
  have hv₂ : if fl₂ then fVert f₂ (i₂ + 1) = fVert f₁ (sigmaSwap i₁) ∧ fVert f₂ i₂ = fVert f₁ (sigmaSwap (i₁ + 1))
      else fVert f₂ i₂ = fVert f₁ (sigmaSwap i₁) ∧ fVert f₂ (i₂ + 1) = fVert f₁ (sigmaSwap (i₁ + 1)) := ⟨hv₂a, hv₂b⟩
  let f₃ := oppFacet f₂ (sideTwist i₂)
  let i₃ := sigmaSwap (sideTwist i₂); let fl₃ : Bool := false
  rcases edge_next_side f₂ i₂ with ⟨hopp₃, hv₃a, hv₃b⟩
  have hv₃ : if fl₃ then fVert f₃ (i₃ + 1) = fVert f₂ (sigmaSwap i₂) ∧ fVert f₃ i₃ = fVert f₂ (sigmaSwap (i₂ + 1))
      else fVert f₃ i₃ = fVert f₂ (sigmaSwap i₂) ∧ fVert f₃ (i₃ + 1) = fVert f₂ (sigmaSwap (i₂ + 1)) := ⟨hv₃a, hv₃b⟩
  have hf₃ : f₃ = oppFacet f₀ i₀ := by
    dsimp only [f₃, i₂, f₂, i₁, f₁]; fin_cases f₀ <;> fin_cases i₀ <;> rfl
  let g₁ := act g₀ f₀
  let g₂ := act g₁ f₁
  let g₃ := act g₀ (oppFacet f₀ i₀)
  have hg₃_step : act g₂ f₂ = g₃ := by
    have h := congrArg (fun z => act z (oppFacet f₀ i₀)) ((edge_cycle_props f₀ i₀).1 g₀)
    simpa only [g₁, g₂, g₃, f₁, i₁, f₂, edgeF2, act_invol] using h
  have hdist := edge_four_cells_distinct g₀ f₀ i₀
  have hne01 : g₀ ≠ g₁ := hdist.1
  have hne02 : g₀ ≠ g₂ := hdist.2.1
  have hne03 : g₀ ≠ g₃ := hdist.2.2.1
  have hne12 : g₁ ≠ g₂ := hdist.2.2.2.1
  have hne13 : g₁ ≠ g₃ := hdist.2.2.2.2.1
  have hne23 : g₂ ≠ g₃ := hdist.2.2.2.2.2
  -- Orient all 4 edge segments consistently with τ in (0, 1)
  let τf : Bool → ℝ → ℝ := fun fl τ => if fl then 1 - τ else τ
  let fl_1 : Bool := fl₁
  let fl_2 : Bool := xor fl₁ fl₂
  let fl_3 : Bool := xor fl_2 fl₃
  let pt : Fin 12 → Fin 4 → Bool → ℝ → ℝ → ℝ → Euclid3 := fun f i fl τ s t =>
    let τ' := τf fl τ
    (1 - τ') • vtx (fVert f i) + τ' • vtx (fVert f (i + 1)) +
      s • edgeInVec (oppFacet f i) (fVert f i) (fVert f (i + 1)) +
      t • edgeInVec f (fVert f i) (fVert f (i + 1))
  have hpt_glue : ∀ (f f' : Fin 12) (i i' : Fin 4) (fl df : Bool),
      f' = oppFacet f (sideTwist i) → oppFacet f' i' = f →
      (if df then fVert f' (i' + 1) = fVert f (sigmaSwap i) ∧ fVert f' i' = fVert f (sigmaSwap (i + 1))
       else fVert f' i' = fVert f (sigmaSwap i) ∧ fVert f' (i' + 1) = fVert f (sigmaSwap (i + 1))) →
      ∀ τ t : ℝ, glueCLM f (pt f i fl τ 0 t) = pt f' i' (xor fl df) τ t 0 := by
    intro f f' i i' fl df _ hop hv τ t
    have hgb := (edge_wedge_props f i).2.2.2.2.1
    simp only [pt, zero_smul, add_zero, map_add, map_smul, glueCLM_fVert, hgb, hop]
    cases df <;> simp only [↓reduceIte, Bool.xor_false, Bool.xor_true] at hv ⊢
    · rcases hv with ⟨e1, e2⟩; rw [e1, e2]
    · rcases hv with ⟨e1, e2⟩
      rw [e1, e2]
      have hτ : τf (!fl) τ = 1 - τf fl τ := by cases fl <;> simp [τf]
      rw [hτ, show 1 - (1 - τf fl τ) = τf fl τ by ring]
      simp only [edgeInVec]
      rw [add_comm (vtx (fVert f (sigmaSwap (i + 1)))) (vtx (fVert f (sigmaSwap i)))]
      module
  have hg01 : ∀ τ t, glueCLM f₀ (pt f₀ i₀ false τ 0 t) = pt f₁ i₁ fl_1 τ t 0 :=
    hpt_glue f₀ f₁ i₀ i₁ false fl₁ rfl hopp₁ hv₁
  have hg12 : ∀ τ t, glueCLM f₁ (pt f₁ i₁ fl_1 τ 0 t) = pt f₂ i₂ fl_2 τ t 0 :=
    hpt_glue f₁ f₂ i₁ i₂ fl_1 fl₂ rfl hopp₂ hv₂
  have hg23 : ∀ τ t, glueCLM f₂ (pt f₂ i₂ fl_2 τ 0 t) = pt f₃ i₃ fl_3 τ t 0 :=
    hpt_glue f₂ f₃ i₂ i₃ fl_2 fl₃ rfl hopp₃ hv₃
  have hg30 : ∀ τ t, glueCLM f₃ (pt f₃ i₃ fl_3 τ 0 t) = pt f₀ i₀ false τ t 0 := by
    have hf₄ : f₀ = oppFacet f₃ (sideTwist i₃) := by
      dsimp only [f₃, i₃, f₂, i₂, f₁, i₁]; fin_cases f₀ <;> fin_cases i₀ <;> rfl
    have hi₄ : sigmaSwap (sideTwist i₃) = i₀ := by
      dsimp only [i₃, i₂, i₁]; fin_cases i₀ <;> rfl
    rcases edge_next_side f₃ i₃ with ⟨hopp₄, hv₄a, hv₄b⟩
    rw [← hf₄, hi₄] at hopp₄ hv₄a hv₄b
    have hv₄ : if (false : Bool) then
        fVert f₀ (i₀ + 1) = fVert f₃ (sigmaSwap i₃) ∧ fVert f₀ i₀ = fVert f₃ (sigmaSwap (i₃ + 1))
      else fVert f₀ i₀ = fVert f₃ (sigmaSwap i₃) ∧
        fVert f₀ (i₀ + 1) = fVert f₃ (sigmaSwap (i₃ + 1)) := ⟨hv₄a, hv₄b⟩
    exact hpt_glue f₃ f₀ i₃ i₀ fl_3 false hf₄ hopp₄ hv₄
  -- Choose ε and δ
  let ε : ℝ := min τ₀ (1 - τ₀) / 2
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  let δ : ℝ := ε / 4
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  let B : Set Euclid3 := {y | |y.ofLp 0| + |y.ofLp 1| ≤ δ ∧ |y.ofLp 2 - τ₀| ≤ ε}
  let W : Set Euclid3 := {y | |y.ofLp 0| + |y.ofLp 1| < δ ∧ |y.ofLp 2 - τ₀| < ε}
  have c0 : Continuous (fun y : Euclid3 => y.ofLp 0) := (coordCLM 0).continuous
  have c1 : Continuous (fun y : Euclid3 => y.ofLp 1) := (coordCLM 1).continuous
  have c2 : Continuous (fun y : Euclid3 => y.ofLp 2) := (coordCLM 2).continuous
  have hBcl : IsClosed B :=
    (isClosed_le (c0.abs.add c1.abs) continuous_const).inter
      (isClosed_le (c2.sub continuous_const).abs continuous_const)
  have hB : IsCompact B := by
    refine Metric.isCompact_of_isClosed_isBounded hBcl
      (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3, fun y ⟨h1, h2⟩ => ?_⟩)
    have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith [min_le_left τ₀ (1 - τ₀), min_le_right τ₀ (1 - τ₀)]
    have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
    have h1' : |y.ofLp 0| + |y.ofLp 1| ≤ δ := h1
    have ha : |y.ofLp 0| ≤ 1 := by linarith [abs_nonneg (y.ofLp 1)]
    have hb : |y.ofLp 1| ≤ 1 := by linarith [abs_nonneg (y.ofLp 0)]
    have hc : |y.ofLp 2| ≤ 1 := by
      rcases abs_le.mp h2 with ⟨l, r⟩; dsimp [ε] at l r; rw [abs_le]
      exact ⟨by linarith [min_le_left τ₀ (1 - τ₀)], by linarith [min_le_right τ₀ (1 - τ₀)]⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have a2' : (y.ofLp 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 0)]
    have b2' : (y.ofLp 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 1)]
    have c2' : (y.ofLp 2) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 2)]
    calc √(∑ j : Fin 3, ‖y.ofLp j‖ ^ 2) ≤ √(3 ^ 2) := Real.sqrt_le_sqrt (by
          simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]; linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hW : IsOpen W :=
    (isOpen_lt (c0.abs.add c1.abs) continuous_const).inter
      (isOpen_lt (c2.sub continuous_const).abs continuous_const)
  have hWB : W ⊆ B := fun y ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
  have hτ_bd : ∀ (fl : Bool) (τ s t : ℝ), |τ - τ₀| ≤ ε → 0 ≤ s → 0 ≤ t → s + t ≤ δ →
      0 < τf fl τ ∧ τf fl τ < 1 ∧ s + t ≤ min (τf fl τ) (1 - τf fl τ) / 3 := by
    intro fl τ s t hτ hs ht hst
    have hl : ε ≤ τ := by have h' := (abs_le.mp hτ).1; dsimp [ε] at h' ⊢; linarith [min_le_left τ₀ (1 - τ₀)]
    have hr : τ ≤ 1 - ε := by have h' := (abs_le.mp hτ).2; dsimp [ε] at h' ⊢; linarith [min_le_right τ₀ (1 - τ₀)]
    cases fl
    · change 0 < τ ∧ τ < 1 ∧ s + t ≤ min τ (1 - τ) / 3
      exact ⟨by linarith, by linarith, by dsimp [δ] at hst; linarith [le_min hl (show ε ≤ 1 - τ by linarith)]⟩
    · change 0 < 1 - τ ∧ 1 - τ < 1 ∧ s + t ≤ min (1 - τ) (1 - (1 - τ)) / 3
      rw [show 1 - (1 - τ) = τ by ring]
      exact ⟨by linarith, by linarith, by dsimp [δ] at hst; linarith [le_min (show ε ≤ 1 - τ by linarith) hl]⟩
  have hpt_mem : ∀ (f : Fin 12) (i : Fin 4) (fl : Bool) {τ s t : ℝ},
      |τ - τ₀| ≤ ε → 0 ≤ s → 0 ≤ t → s + t ≤ δ →
      pt f i fl τ s t ∈ rdCell ∧
      (pt f i fl τ s t ∈ rdFacet (oppFacet f i) ↔ t = 0) ∧
      (pt f i fl τ s t ∈ rdFacet f ↔ s = 0) ∧
      (∀ f' : Fin 12, pt f i fl τ s t ∈ rdFacet f' → f' = oppFacet f i ∨ f' = f) := by
    intro f i fl τ s t hτ hs ht hst
    rcases hτ_bd fl τ s t hτ hs ht hst with ⟨h1, h2, h3⟩
    exact (edge_wedge_props f i).2.2.2.2.2.1 (τf fl τ) s t h1 h2 hs ht h3
  -- 4 closed quadrants Q0 (+,+), Q1 (-,+), Q2 (-,-), Q3 (+,-)
  let Q0 := {y ∈ B | 0 ≤ y.ofLp 0 ∧ 0 ≤ y.ofLp 1}
  let Q1 := {y ∈ B | y.ofLp 0 ≤ 0 ∧ 0 ≤ y.ofLp 1}
  let Q2 := {y ∈ B | y.ofLp 0 ≤ 0 ∧ y.ofLp 1 ≤ 0}
  let Q3 := {y ∈ B | 0 ≤ y.ofLp 0 ∧ y.ofLp 1 ≤ 0}
  let φ0 : Euclid3 → Euclid3 := fun y => pt f₀ i₀ false (y.ofLp 2) (y.ofLp 0) (y.ofLp 1)
  let φ1 : Euclid3 → Euclid3 := fun y => pt f₁ i₁ fl_1 (y.ofLp 2) (y.ofLp 1) (-y.ofLp 0)
  let φ2 : Euclid3 → Euclid3 := fun y => pt f₂ i₂ fl_2 (y.ofLp 2) (-y.ofLp 0) (-y.ofLp 1)
  let φ3 : Euclid3 → Euclid3 := fun y => pt f₃ i₃ fl_3 (y.ofLp 2) (-y.ofLp 1) (y.ofLp 0)
  have hm0 : ∀ y ∈ Q0, φ0 y ∈ rdCell := fun y ⟨⟨h1, h2⟩, u0, u1⟩ =>
    (hpt_mem f₀ i₀ false h2 u0 u1 (by rwa [abs_of_nonneg u0, abs_of_nonneg u1] at h1)).1
  have hm1 : ∀ y ∈ Q1, φ1 y ∈ rdCell := fun y ⟨⟨h1, h2⟩, u0, u1⟩ =>
    (hpt_mem f₁ i₁ fl_1 h2 u1 (neg_nonneg.mpr u0)
      (by rw [abs_of_nonpos u0, abs_of_nonneg u1] at h1; linarith)).1
  have hm2 : ∀ y ∈ Q2, φ2 y ∈ rdCell := fun y ⟨⟨h1, h2⟩, u0, u1⟩ =>
    (hpt_mem f₂ i₂ fl_2 h2 (neg_nonneg.mpr u0) (neg_nonneg.mpr u1)
      (by rw [abs_of_nonpos u0, abs_of_nonpos u1] at h1; linarith)).1
  have hm3 : ∀ y ∈ Q3, φ3 y ∈ rdCell := fun y ⟨⟨h1, h2⟩, u0, u1⟩ =>
    (hpt_mem f₃ i₃ fl_3 h2 (neg_nonneg.mpr u1) u0
      (by rw [abs_of_nonneg u0, abs_of_nonpos u1] at h1; linarith)).1
  let Ψ0 : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₀, (if h : y ∈ Q0 then ⟨φ0 y, hm0 y h⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  let Ψ1 : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₁, (if h : y ∈ Q1 then ⟨φ1 y, hm1 y h⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  let Ψ2 : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₂, (if h : y ∈ Q2 then ⟨φ2 y, hm2 y h⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  let Ψ3 : Euclid3 → rdGluing.gluedSpace := fun y =>
    Quot.mk rdGluing.glueStep ⟨g₃, (if h : y ∈ Q3 then ⟨φ3 y, hm3 y h⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩)⟩
  have ha01 : ∀ y ∈ Q0 ∩ Q1, Ψ0 y = Ψ1 y := fun y ⟨h0, h1⟩ => by
    have hx : y.ofLp 0 = 0 := le_antisymm h1.2.1 h0.2.1
    simp only [Ψ0, Ψ1, h0, h1, ↓reduceDIte, quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f₀, ?_, rfl, ?_⟩)
    · exact (hpt_mem f₀ i₀ false h0.1.2 h0.2.1 h0.2.2
        (by have t := h0.1.1; rwa [abs_of_nonneg h0.2.1, abs_of_nonneg h0.2.2] at t)).2.2.1.mpr hx
    · simp [φ0, φ1, hx, hg01]
  have ha12 : ∀ y ∈ Q1 ∩ Q2, Ψ1 y = Ψ2 y := fun y ⟨h1, h2⟩ => by
    have hy : y.ofLp 1 = 0 := le_antisymm h2.2.2 h1.2.2
    simp only [Ψ1, Ψ2, h1, h2, ↓reduceDIte, quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f₁, ?_, rfl, ?_⟩)
    · exact (hpt_mem f₁ i₁ fl_1 h1.1.2 h1.2.2 (neg_nonneg.mpr h1.2.1)
        (by have t := h1.1.1; rw [abs_of_nonpos h1.2.1, abs_of_nonneg h1.2.2] at t; linarith)).2.2.1.mpr hy
    · simp [φ1, φ2, hy, hg12]
  have ha23 : ∀ y ∈ Q2 ∩ Q3, Ψ2 y = Ψ3 y := fun y ⟨h2, h3⟩ => by
    have hx : y.ofLp 0 = 0 := le_antisymm h2.2.1 h3.2.1
    simp only [Ψ2, Ψ3, h2, h3, ↓reduceDIte, quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f₂, ?_, hg₃_step.symm, ?_⟩)
    · exact (hpt_mem f₂ i₂ fl_2 h2.1.2 (neg_nonneg.mpr h2.2.1) (neg_nonneg.mpr h2.2.2)
        (by have t := h2.1.1; rw [abs_of_nonpos h2.2.1, abs_of_nonpos h2.2.2] at t; linarith)).2.2.1.mpr (by simp [hx])
    · simp [φ2, φ3, hx, hg23]
  have ha30 : ∀ y ∈ Q3 ∩ Q0, Ψ3 y = Ψ0 y := fun y ⟨h3, h0⟩ => by
    have hy : y.ofLp 1 = 0 := le_antisymm h3.2.2 h0.2.2
    have hg30' : g₀ = act g₃ f₃ := by dsimp only [g₃]; rw [hf₃]; exact (act_invol g₀ (oppFacet f₀ i₀)).symm
    simp only [Ψ3, Ψ0, h3, h0, ↓reduceDIte, quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f₃, ?_, hg30', ?_⟩)
    · exact (hpt_mem f₃ i₃ fl_3 h3.1.2 (neg_nonneg.mpr h3.2.2) h3.2.1
        (by have t := h3.1.1; rw [abs_of_nonneg h3.2.1, abs_of_nonpos h3.2.2] at t; linarith)).2.2.1.mpr (by simp [hy])
    · simp [φ3, φ0, hy, hg30]
  let Ψ : Euclid3 → rdGluing.gluedSpace := fun y =>
    if 0 ≤ y.ofLp 0 then (if 0 ≤ y.ofLp 1 then Ψ0 y else Ψ3 y)
    else (if 0 ≤ y.ofLp 1 then Ψ1 y else Ψ2 y)
  have hΨ0 : ∀ y ∈ Q0, Ψ y = Ψ0 y := fun y hy => by simp [Ψ, hy.2.1, hy.2.2]
  have hΨ3 : ∀ y ∈ Q3, Ψ y = Ψ3 y := fun y hy => by
    by_cases h1 : 0 ≤ y.ofLp 1
    · simp [Ψ, hy.2.1, h1, (ha30 y ⟨hy, hy.1, hy.2.1, h1⟩).symm]
    · simp [Ψ, hy.2.1, h1]
  have hΨ1 : ∀ y ∈ Q1, Ψ y = Ψ1 y := fun y hy => by
    by_cases h0 : 0 ≤ y.ofLp 0
    · simp [Ψ, h0, hy.2.2, ha01 y ⟨⟨hy.1, h0, hy.2.2⟩, hy⟩]
    · simp [Ψ, h0, hy.2.2]
  have hΨ2 : ∀ y ∈ Q2, Ψ y = Ψ2 y := fun y hy => by
    by_cases h0 : 0 ≤ y.ofLp 0 <;> by_cases h1 : 0 ≤ y.ofLp 1
    · have e1 := ha01 y ⟨⟨hy.1, h0, h1⟩, ⟨hy.1, hy.2.1, h1⟩⟩
      have e2 := ha12 y ⟨⟨hy.1, hy.2.1, h1⟩, hy⟩
      simp [Ψ, h0, h1, e1, e2]
    · simp [Ψ, h0, h1, (ha23 y ⟨hy, hy.1, h0, hy.2.2⟩).symm]
    · simp [Ψ, h0, h1, ha12 y ⟨⟨hy.1, hy.2.1, h1⟩, hy⟩]
    · simp [Ψ, h0, h1]
  have hcpt : ∀ (f : Fin 12) (i : Fin 4) (fl : Bool) (a b : Euclid3 → ℝ),
      Continuous a → Continuous b →
      Continuous (fun y : Euclid3 => pt f i fl (y.ofLp 2) (a y) (b y)) := by
    intro f i fl a b ha hb
    have hτc : Continuous (fun y : Euclid3 => τf fl (y.ofLp 2)) := by
      cases fl <;> dsimp only [τf]
      · exact c2
      · exact continuous_const.sub c2
    exact (((((continuous_const.sub hτc).smul continuous_const).add
      (hτc.smul continuous_const)).add (ha.smul continuous_const)).add (hb.smul continuous_const))
  have hcont : ContinuousOn Ψ B := by
    have hQ0 : IsClosed Q0 := hBcl.inter ((isClosed_le continuous_const c0).inter (isClosed_le continuous_const c1))
    have hQ1 : IsClosed Q1 := hBcl.inter ((isClosed_le c0 continuous_const).inter (isClosed_le continuous_const c1))
    have hQ2 : IsClosed Q2 := hBcl.inter ((isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const))
    have hQ3 : IsClosed Q3 := hBcl.inter ((isClosed_le continuous_const c0).inter (isClosed_le c1 continuous_const))
    have hB_eq : B = (Q0 ∪ Q1) ∪ (Q2 ∪ Q3) := by
      ext y; simp only [Q0, Q1, Q2, Q3, mem_union, mem_ofPred]
      refine ⟨fun h => ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h⟩
      rcases le_total 0 (y.ofLp 0) with a | a <;> rcases le_total 0 (y.ofLp 1) with b | b
      · exact Or.inl (Or.inl ⟨h, a, b⟩)
      · exact Or.inr (Or.inr ⟨h, a, b⟩)
      · exact Or.inl (Or.inr ⟨h, a, b⟩)
      · exact Or.inr (Or.inl ⟨h, a, b⟩)
    rw [hB_eq]
    exact continuousOn_union_closed (hQ0.union hQ1) (hQ2.union hQ3)
      (continuousOn_union_closed hQ0 hQ1
        ((continuous_mkPt g₀ φ0 (hcpt f₀ i₀ false _ _ c0 c1).continuousOn hm0).congr
          fun y hy => (hΨ0 y hy).trans (by dsimp only [Ψ0, mkPt]; rw [dif_pos hy, dif_pos hy]))
        ((continuous_mkPt g₁ φ1 (hcpt f₁ i₁ fl_1 _ _ c1 c0.neg).continuousOn hm1).congr
          fun y hy => (hΨ1 y hy).trans (by dsimp only [Ψ1, mkPt]; rw [dif_pos hy, dif_pos hy])))
      (continuousOn_union_closed hQ2 hQ3
        ((continuous_mkPt g₂ φ2 (hcpt f₂ i₂ fl_2 _ _ c0.neg c1.neg).continuousOn hm2).congr
          fun y hy => (hΨ2 y hy).trans (by dsimp only [Ψ2, mkPt]; rw [dif_pos hy, dif_pos hy]))
        ((continuous_mkPt g₃ φ3 (hcpt f₃ i₃ fl_3 _ _ c1.neg c0).continuousOn hm3).congr
          fun y hy => (hΨ3 y hy).trans (by dsimp only [Ψ3, mkPt]; rw [dif_pos hy, dif_pos hy])))
  -- Exact rdRel class of any point in Q0 (and symmetrically Q1, Q2, Q3)
  have hnotV_pt : ∀ (f : Fin 12) (i : Fin 4) (fl : Bool) {τ s t : ℝ},
      |τ - τ₀| ≤ ε → 0 ≤ s → 0 ≤ t → s + t ≤ δ → ∀ k : Fin 14, pt f i fl τ s t ≠ vtx k := by
    intro f i fl τ s t hτ hs ht hst k hk
    have hfac := (hpt_mem f i fl hτ hs ht hst).2.2.2
    -- Every vertex k lies in >= 3 distinct facets, whereas pt lies in at most {oppFacet f i, f}!
    have h3 := vtx_three_facets k
    rcases h3 with ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    rcases hfac a (hk ▸ ha) with ea | ea <;> rcases hfac b (hk ▸ hb) with eb | eb <;>
      rcases hfac c (hk ▸ hc) with ec | ec
    · exact hab (ea.trans eb.symm)
    · exact hab (ea.trans eb.symm)
    · exact hac (ea.trans ec.symm)
    · exact hbc (eb.trans ec.symm)
    · exact hbc (eb.trans ec.symm)
    · exact hac (ea.trans ec.symm)
    · exact hab (ea.trans eb.symm)
    · exact hab (ea.trans eb.symm)
  -- Single-step closure of the fiber over y ∈ B!
  have hfiber : ∀ y ∈ B, ∀ p : rdGluing.CellPoint,
      Quot.mk rdGluing.glueStep p = Ψ y →
        (y ∈ Q0 ∧ p.1 = g₀ ∧ p.2.1 = φ0 y) ∨
        (y ∈ Q1 ∧ p.1 = g₁ ∧ p.2.1 = φ1 y) ∨
        (y ∈ Q2 ∧ p.1 = g₂ ∧ p.2.1 = φ2 y) ∨
        (y ∈ Q3 ∧ p.1 = g₃ ∧ p.2.1 = φ3 y) := by
    intro y hy p he
    let S : rdGluing.CellPoint → Prop := fun q =>
      (y ∈ Q0 ∧ q.1 = g₀ ∧ q.2.1 = φ0 y) ∨
      (y ∈ Q1 ∧ q.1 = g₁ ∧ q.2.1 = φ1 y) ∨
      (y ∈ Q2 ∧ q.1 = g₂ ∧ q.2.1 = φ2 y) ∨
      (y ∈ Q3 ∧ q.1 = g₃ ∧ q.2.1 = φ3 y)
    have hstepS : ∀ a b : rdGluing.CellPoint, S a → rdGluing.glueStep a b → S b := by
      rintro a b ha ⟨f', haf', hbg, hbx⟩
      change b.1 = act a.1 f' at hbg; change b.2.1 = glueCLM f' a.2.1 at hbx
      rcases ha with ⟨hq, hag, hax⟩ | ⟨hq, hag, hax⟩ | ⟨hq, hag, hax⟩ | ⟨hq, hag, hax⟩
      · have hm := hpt_mem f₀ i₀ false hq.1.2 hq.2.1 hq.2.2
          (by have t := hq.1.1; rwa [abs_of_nonneg hq.2.1, abs_of_nonneg hq.2.2] at t)
        rw [hax] at haf' hbx
        rcases hm.2.2.2 f' haf' with rfl | rfl
        · have ht := hm.2.1.mp haf'
          refine Or.inr (Or.inr (Or.inr ⟨⟨hy, hq.2.1, ht.le⟩, by rw [hbg, hag], ?_⟩))
          rw [hbx, ← hf₃]; have := congrArg (glueCLM f₃) (hg30 (y.ofLp 2) (y.ofLp 0))
          rw [glueCLM_invol] at this; simpa [φ0, φ3, ht] using this.symm
        · have hs := hm.2.2.1.mp haf'
          refine Or.inr (Or.inl ⟨⟨hy, hs.le, hq.2.2⟩, by rw [hbg, hag], ?_⟩)
          simpa [φ0, φ1, hs, hg01] using hbx
      · have hm := hpt_mem f₁ i₁ fl_1 hq.1.2 hq.2.2 (neg_nonneg.mpr hq.2.1)
          (by have t := hq.1.1; rw [abs_of_nonpos hq.2.1, abs_of_nonneg hq.2.2] at t; linarith)
        rw [hax] at haf' hbx
        rcases hm.2.2.2 f' haf' with rfl | rfl
        · have ht : y.ofLp 0 = 0 := neg_eq_zero.mp (hm.2.1.mp haf')
          refine Or.inl ⟨⟨hy, ht.ge, hq.2.2⟩, by rw [hbg, hag, hopp₁]; exact act_invol g₀ f₀, ?_⟩
          rw [hbx, hopp₁]; have := congrArg (glueCLM f₀) (hg01 (y.ofLp 2) (y.ofLp 1))
          rw [glueCLM_invol] at this; simpa [φ0, φ1, ht] using this.symm
        · have hs := hm.2.2.1.mp haf'
          refine Or.inr (Or.inr (Or.inl ⟨⟨hy, hq.2.1, hs.le⟩, by rw [hbg, hag], ?_⟩))
          simpa [φ1, φ2, hs, hg12] using hbx
      · have hm := hpt_mem f₂ i₂ fl_2 hq.1.2 (neg_nonneg.mpr hq.2.1) (neg_nonneg.mpr hq.2.2)
          (by have t := hq.1.1; rw [abs_of_nonpos hq.2.1, abs_of_nonpos hq.2.2] at t; linarith)
        rw [hax] at haf' hbx
        rcases hm.2.2.2 f' haf' with rfl | rfl
        · have ht : y.ofLp 1 = 0 := neg_eq_zero.mp (hm.2.1.mp haf')
          refine Or.inr (Or.inl ⟨⟨hy, hq.2.1, ht.ge⟩, by rw [hbg, hag, hopp₂]; exact act_invol g₁ f₁, ?_⟩)
          rw [hbx, hopp₂]; have := congrArg (glueCLM f₁) (hg12 (y.ofLp 2) (-y.ofLp 0))
          rw [glueCLM_invol] at this; simpa [φ1, φ2, ht] using this.symm
        · have hs : y.ofLp 0 = 0 := neg_eq_zero.mp (hm.2.2.1.mp haf')
          refine Or.inr (Or.inr (Or.inr ⟨⟨hy, hs.ge, hq.2.2⟩, by rw [hbg, hag, hg₃_step], ?_⟩))
          simpa [φ2, φ3, hs, hg23] using hbx
      · have hm := hpt_mem f₃ i₃ fl_3 hq.1.2 (neg_nonneg.mpr hq.2.2) hq.2.1
          (by have t := hq.1.1; rw [abs_of_nonneg hq.2.1, abs_of_nonpos hq.2.2] at t; linarith)
        rw [hax] at haf' hbx
        rcases hm.2.2.2 f' haf' with rfl | rfl
        · have ht := hm.2.1.mp haf'
          refine Or.inr (Or.inr (Or.inl ⟨⟨hy, ht.le, hq.2.2⟩,
            by rw [hbg, hag, hopp₃, ← hg₃_step]; exact act_invol g₂ f₂, ?_⟩))
          rw [hbx, hopp₃]; have := congrArg (glueCLM f₂) (hg23 (y.ofLp 2) (-y.ofLp 1))
          rw [glueCLM_invol] at this; simpa [φ2, φ3, ht] using this.symm
        · have hs : y.ofLp 1 = 0 := neg_eq_zero.mp (hm.2.2.1.mp haf')
          refine Or.inl ⟨⟨hy, hq.2.1, hs.ge⟩, by rw [hbg, hag, hf₃]; exact act_invol g₀ (oppFacet f₀ i₀), ?_⟩
          simpa [φ3, φ0, hs, hg30] using hbx
    have hclosed : ∀ a b, Relation.EqvGen rdGluing.glueStep a b → S a → S b := by
      intro a b hab hsa
      rcases (rdRel_eq_eqvGen a b).mp hab with
        ⟨e1, e2⟩ | ⟨f', haf, hbg, hbx⟩ | ⟨fa, fb, h1, h2, hbg, hbx⟩ | ⟨j₁, _, haj, _, _⟩
      · exact (Sigma.ext e1 (heq_of_eq (Subtype.ext e2))) ▸ hsa
      · exact hstepS a b hsa ⟨f', haf, hbg, hbx⟩
      · exact hstepS _ b (hstepS a ⟨act a.1 fa, ⟨glueCLM fa a.2.1, (glueCLM_mapsTo fa h1).1⟩⟩
          hsa ⟨fa, h1, rfl, rfl⟩) ⟨fb, h2, hbg, hbx⟩
      · exfalso
        rcases hsa with ⟨hq, _, hax⟩ | ⟨hq, _, hax⟩ | ⟨hq, _, hax⟩ | ⟨hq, _, hax⟩
        · exact hnotV_pt f₀ i₀ false hq.1.2 hq.2.1 hq.2.2
            (by have t := hq.1.1; rwa [abs_of_nonneg hq.2.1, abs_of_nonneg hq.2.2] at t) j₁ (hax.symm.trans haj)
        · exact hnotV_pt f₁ i₁ fl_1 hq.1.2 hq.2.2 (neg_nonneg.mpr hq.2.1)
            (by have t := hq.1.1; rw [abs_of_nonpos hq.2.1, abs_of_nonneg hq.2.2] at t; linarith) j₁ (hax.symm.trans haj)
        · exact hnotV_pt f₂ i₂ fl_2 hq.1.2 (neg_nonneg.mpr hq.2.1) (neg_nonneg.mpr hq.2.2)
            (by have t := hq.1.1; rw [abs_of_nonpos hq.2.1, abs_of_nonpos hq.2.2] at t; linarith) j₁ (hax.symm.trans haj)
        · exact hnotV_pt f₃ i₃ fl_3 hq.1.2 (neg_nonneg.mpr hq.2.2) hq.2.1
            (by have t := hq.1.1; rw [abs_of_nonneg hq.2.1, abs_of_nonpos hq.2.2] at t; linarith) j₁ (hax.symm.trans haj)
    rcases le_total 0 (y.ofLp 0) with a | a <;> rcases le_total 0 (y.ofLp 1) with b | b
    · have hq : y ∈ Q0 := ⟨hy, a, b⟩
      rw [hΨ0 y hq] at he; simp only [Ψ0, hq, ↓reduceDIte, Quot.eq] at he
      exact hclosed _ p he.symm (Or.inl ⟨hq, rfl, rfl⟩)
    · have hq : y ∈ Q3 := ⟨hy, a, b⟩
      rw [hΨ3 y hq] at he; simp only [Ψ3, hq, ↓reduceDIte, Quot.eq] at he
      exact hclosed _ p he.symm (Or.inr (Or.inr (Or.inr ⟨hq, rfl, rfl⟩)))
    · have hq : y ∈ Q1 := ⟨hy, a, b⟩
      rw [hΨ1 y hq] at he; simp only [Ψ1, hq, ↓reduceDIte, Quot.eq] at he
      exact hclosed _ p he.symm (Or.inr (Or.inl ⟨hq, rfl, rfl⟩))
    · have hq : y ∈ Q2 := ⟨hy, a, b⟩
      rw [hΨ2 y hq] at he; simp only [Ψ2, hq, ↓reduceDIte, Quot.eq] at he
      exact hclosed _ p he.symm (Or.inr (Or.inr (Or.inl ⟨hq, rfl, rfl⟩)))
  rcases edge_wedge_inv_continuous f₀ i₀ with ⟨inv0, hci0, hr0, hl0⟩
  rcases edge_wedge_inv_continuous f₁ i₁ with ⟨inv1, hci1, hr1, hl1⟩
  rcases edge_wedge_inv_continuous f₂ i₂ with ⟨inv2, hci2, hr2, hl2⟩
  rcases edge_wedge_inv_continuous f₃ i₃ with ⟨inv3, hci3, hr3, hl3⟩
  have hτf_inv : ∀ fl τ, τf fl (τf fl τ) = τ := fun fl τ => by cases fl <;> simp [τf]
  have hy₀W : vec3 0 0 τ₀ ∈ W := by
    refine ⟨?_, ?_⟩ <;> simp [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, hδ0, hε0]
  refine chart_of_compact_inj hB hW hWB hy₀W Ψ hcont ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ he
    have hinj_pt : ∀ (f : Fin 12) (i : Fin 4) (fl : Bool) (inv : Euclid3 → Euclid3),
        (∀ τ s t, inv ((1 - τ) • vtx (fVert f i) + τ • vtx (fVert f (i + 1)) +
          s • edgeInVec (oppFacet f i) (fVert f i) (fVert f (i + 1)) +
          t • edgeInVec f (fVert f i) (fVert f (i + 1))) = vec3 s t τ) →
        ∀ τ₁ s₁ t₁ τ₂ s₂ t₂, pt f i fl τ₁ s₁ t₁ = pt f i fl τ₂ s₂ t₂ →
          s₁ = s₂ ∧ t₁ = t₂ ∧ τ₁ = τ₂ := by
      intro f i fl inv hl τ₁ s₁ t₁ τ₂ s₂ t₂ hp
      have := congrArg inv hp; simp only [pt, hl] at this
      refine ⟨congrArg (fun z : Euclid3 => z.ofLp 0) this,
        congrArg (fun z : Euclid3 => z.ofLp 1) this, ?_⟩
      have hτe : τf fl τ₁ = τf fl τ₂ := congrArg (fun z : Euclid3 => z.ofLp 2) this
      have := congrArg (τf fl) hτe; rwa [hτf_inv, hτf_inv] at this
    -- Pick a representative of Ψ y₁
    have hrep : ∃ p : rdGluing.CellPoint, Quot.mk rdGluing.glueStep p = Ψ y₁ :=
      Quot.exists_rep (Ψ y₁)
    rcases hrep with ⟨p, hp1⟩
    have hp2 : Quot.mk rdGluing.glueStep p = Ψ y₂ := hp1.trans he
    rcases hfiber y₁ hy₁ p hp1 with ⟨_, eg1, ex1⟩ | ⟨_, eg1, ex1⟩ | ⟨_, eg1, ex1⟩ | ⟨_, eg1, ex1⟩ <;>
      rcases hfiber y₂ hy₂ p hp2 with ⟨_, eg2, ex2⟩ | ⟨_, eg2, ex2⟩ | ⟨_, eg2, ex2⟩ | ⟨_, eg2, ex2⟩
    · rcases hinj_pt f₀ i₀ false inv0 hl0 (y₁.ofLp 2) (y₁.ofLp 0) (y₁.ofLp 1) (y₂.ofLp 2) (y₂.ofLp 0) (y₂.ofLp 1) (ex1.symm.trans ex2) with ⟨a, b, c⟩; exact euclid3_ext a b c
    · exact False.elim (hne01 (eg1.symm.trans eg2))
    · exact False.elim (hne02 (eg1.symm.trans eg2))
    · exact False.elim (hne03 (eg1.symm.trans eg2))
    · exact False.elim (hne01 (eg2.symm.trans eg1))
    · rcases hinj_pt f₁ i₁ fl_1 inv1 hl1 (y₁.ofLp 2) (y₁.ofLp 1) (-y₁.ofLp 0) (y₂.ofLp 2) (y₂.ofLp 1) (-y₂.ofLp 0) (ex1.symm.trans ex2) with ⟨a, b, c⟩; exact euclid3_ext (neg_injective b) a c
    · exact False.elim (hne12 (eg1.symm.trans eg2))
    · exact False.elim (hne13 (eg1.symm.trans eg2))
    · exact False.elim (hne02 (eg2.symm.trans eg1))
    · exact False.elim (hne12 (eg2.symm.trans eg1))
    · rcases hinj_pt f₂ i₂ fl_2 inv2 hl2 (y₁.ofLp 2) (-y₁.ofLp 0) (-y₁.ofLp 1) (y₂.ofLp 2) (-y₂.ofLp 0) (-y₂.ofLp 1) (ex1.symm.trans ex2) with ⟨a, b, c⟩; exact euclid3_ext (neg_injective a) (neg_injective b) c
    · exact False.elim (hne23 (eg1.symm.trans eg2))
    · exact False.elim (hne03 (eg2.symm.trans eg1))
    · exact False.elim (hne13 (eg2.symm.trans eg1))
    · exact False.elim (hne23 (eg2.symm.trans eg1))
    · rcases hinj_pt f₃ i₃ fl_3 inv3 hl3 (y₁.ofLp 2) (-y₁.ofLp 1) (y₁.ofLp 0) (y₂.ofLp 2) (-y₂.ofLp 1) (y₂.ofLp 0) (ex1.symm.trans ex2) with ⟨a, b, c⟩; exact euclid3_ext b (neg_injective a) c
  · have hq0 : vec3 0 0 τ₀ ∈ Q0 := ⟨hWB hy₀W, le_rfl, le_rfl⟩
    rw [hΨ0 _ hq0]; dsimp only [Ψ0]; rw [dif_pos hq0]
    congr 2; apply Subtype.ext; simp [φ0, pt, τf, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]
  · rw [isOpen_sigma_iff]; intro g
    by_cases e0 : g = g₀
    · subst e0
      change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' W}
      refine edge_quad_isOpen g f₀ i₀ false W hW Ψ (fun s t => (s, t)) continuous_id
        (fun a b => (a, b)) (fun _ _ => rfl) (fun _ _ => rfl) (fun x y hyW he => ?_)
        (fun x y hyW hs ht hpe => ?_)
      · rcases hfiber y (hWB hyW) ⟨g, x⟩ he.symm with
          ⟨_, _, hx⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩
        · exact hx
        · exact False.elim (hne01 hg)
        · exact False.elim (hne02 hg)
        · exact False.elim (hne03 hg)
      · have hq : y ∈ Q0 := ⟨hWB hyW, hs, ht⟩
        rw [hΨ0 y hq]; dsimp only [Ψ0]; rw [dif_pos hq]
        exact congrArg (Quot.mk rdGluing.glueStep) (Sigma.ext rfl (heq_of_eq (Subtype.ext hpe)))
    · by_cases e1 : g = g₁
      · subst e1
        change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g₁, x⟩ ∈ Ψ '' W}
        refine edge_quad_isOpen g₁ f₁ i₁ fl_1 W hW Ψ (fun s t => (-t, s))
          (continuous_snd.neg.prodMk continuous_fst) (fun a b => (b, -a))
          (fun a b => Prod.ext (neg_neg a) rfl) (fun s t => Prod.ext rfl (neg_neg t))
          (fun x y hyW he => ?_) (fun x y hyW hs ht hpe => ?_)
        · rcases hfiber y (hWB hyW) ⟨g₁, x⟩ he.symm with
            ⟨_, hg, _⟩ | ⟨_, _, hx⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩
          · exact False.elim (hne01 hg.symm)
          · exact hx
          · exact False.elim (hne12 hg)
          · exact False.elim (hne13 hg)
        · have hq : y ∈ Q1 := ⟨hWB hyW, neg_nonneg.mp ht, hs⟩
          rw [hΨ1 y hq]; dsimp only [Ψ1]; rw [dif_pos hq]
          exact congrArg (Quot.mk rdGluing.glueStep) (Sigma.ext rfl (heq_of_eq (Subtype.ext hpe)))
      · by_cases e2 : g = g₂
        · subst e2
          change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g₂, x⟩ ∈ Ψ '' W}
          refine edge_quad_isOpen g₂ f₂ i₂ fl_2 W hW Ψ (fun s t => (-s, -t))
            (continuous_fst.neg.prodMk continuous_snd.neg) (fun a b => (-a, -b))
            (fun a b => Prod.ext (neg_neg a) (neg_neg b))
            (fun s t => Prod.ext (neg_neg s) (neg_neg t))
            (fun x y hyW he => ?_) (fun x y hyW hs ht hpe => ?_)
          · rcases hfiber y (hWB hyW) ⟨g₂, x⟩ he.symm with
              ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, _, hx⟩ | ⟨_, hg, _⟩
            · exact False.elim (hne02 hg.symm)
            · exact False.elim (hne12 hg.symm)
            · exact hx
            · exact False.elim (hne23 hg)
          · have hq : y ∈ Q2 := ⟨hWB hyW, neg_nonneg.mp hs, neg_nonneg.mp ht⟩
            rw [hΨ2 y hq]; dsimp only [Ψ2]; rw [dif_pos hq]
            exact congrArg (Quot.mk rdGluing.glueStep) (Sigma.ext rfl (heq_of_eq (Subtype.ext hpe)))
        · by_cases e3 : g = g₃
          · subst e3
            change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g₃, x⟩ ∈ Ψ '' W}
            refine edge_quad_isOpen g₃ f₃ i₃ fl_3 W hW Ψ (fun s t => (t, -s))
              (continuous_snd.prodMk continuous_fst.neg) (fun a b => (-b, a))
              (fun a b => Prod.ext rfl (neg_neg b)) (fun s t => Prod.ext (neg_neg s) rfl)
              (fun x y hyW he => ?_) (fun x y hyW hs ht hpe => ?_)
            · rcases hfiber y (hWB hyW) ⟨g₃, x⟩ he.symm with
                ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, _, hx⟩
              · exact False.elim (hne03 hg.symm)
              · exact False.elim (hne13 hg.symm)
              · exact False.elim (hne23 hg.symm)
              · exact hx
            · have hq : y ∈ Q3 := ⟨hWB hyW, ht, neg_nonneg.mp hs⟩
              rw [hΨ3 y hq]; dsimp only [Ψ3]; rw [dif_pos hq]
              exact congrArg (Quot.mk rdGluing.glueStep) (Sigma.ext rfl (heq_of_eq (Subtype.ext hpe)))
          · convert isOpen_empty; ext x
            simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
            rintro ⟨y, hyW, he⟩
            rcases hfiber y (hWB hyW) ⟨g, x⟩ he.symm with
              ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩
            · exact e0 hg
            · exact e1 hg
            · exact e2 hg
            · exact e3 hg

/-- Chart 4: vertex `vtx k₀` via the 14 central pyramids of the solid cuboctahedron. -/
def cubFace : Fin 14 → Fin 14
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 2 | 5 => 3
  | 6 => 7 | 7 => 9 | 8 => 6 | 9 => 8 | 10 => 11 | 11 => 13 | 12 => 10 | 13 => 12

def cubFaceInv : Fin 14 → Fin 14
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 3 | 5 => 2
  | 6 => 8 | 7 => 6 | 8 => 9 | 9 => 7 | 10 => 12 | 11 => 10 | 12 => 13 | 13 => 11

lemma cubFace_left_inv (k : Fin 14) : cubFaceInv (cubFace k) = k := by fin_cases k <;> rfl
lemma cubFace_right_inv (c : Fin 14) : cubFace (cubFaceInv c) = c := by fin_cases c <;> rfl

noncomputable def cornerL (k : Fin 14) : Euclid3 →L[ℝ] Euclid3 :=
  (1 / 2 : ℝ) • match k with
    | 0 => mat3CLM (vec3 (-2) 0 0) (vec3 0 (-1) 1) (vec3 0 (-1) (-1))
    | 1 => mat3CLM (vec3 (-2) 0 0) (vec3 0 1 1) (vec3 0 (-1) 1)
    | 2 => mat3CLM (vec3 1 0 (-1)) (vec3 1 0 1) (vec3 0 2 0)
    | 3 => mat3CLM (vec3 1 0 1) (vec3 (-1) 0 1) (vec3 0 2 0)
    | 4 => mat3CLM (vec3 1 1 0) (vec3 0 0 (-2)) (vec3 1 (-1) 0)
    | 5 => mat3CLM (vec3 1 (-1) 0) (vec3 0 0 (-2)) (vec3 (-1) (-1) 0)
    | 6 => mat3CLM (vec3 (-1) (-2) (-1)) (vec3 (-2) (-1) (-1)) (vec3 1 1 2)
    | 7 => mat3CLM (vec3 (-1) (-1) 2) (vec3 1 2 (-1)) (vec3 2 1 (-1))
    | 8 => mat3CLM (vec3 (-1) 1 (-2)) (vec3 (-1) 2 (-1)) (vec3 (-2) 1 (-1))
    | 9 => mat3CLM (vec3 (-1) 2 1) (vec3 2 (-1) (-1)) (vec3 (-1) 1 2)
    | 10 => mat3CLM (vec3 (-1) 1 2) (vec3 1 (-2) (-1)) (vec3 (-2) 1 1)
    | 11 => mat3CLM (vec3 (-1) 2 (-1)) (vec3 (-2) 1 (-1)) (vec3 (-1) 1 (-2))
    | 12 => mat3CLM (vec3 (-1) (-2) 1) (vec3 2 1 (-1)) (vec3 1 1 (-2))
    | 13 => mat3CLM (vec3 (-1) (-1) (-2)) (vec3 (-1) (-2) (-1)) (vec3 2 1 1)

noncomputable def cornerLinv (k : Fin 14) : Euclid3 →L[ℝ] Euclid3 :=
  (1 / 2 : ℝ) • match k with
    | 0 => mat3CLM (vec3 (-2) 0 0) (vec3 0 (-2) (-2)) (vec3 0 2 (-2))
    | 1 => mat3CLM (vec3 (-2) 0 0) (vec3 0 2 (-2)) (vec3 0 2 2)
    | 2 => mat3CLM (vec3 2 2 0) (vec3 0 0 2) (vec3 (-2) 2 0)
    | 3 => mat3CLM (vec3 2 (-2) 0) (vec3 0 0 2) (vec3 2 2 0)
    | 4 => mat3CLM (vec3 2 0 2) (vec3 2 0 (-2)) (vec3 0 (-2) 0)
    | 5 => mat3CLM (vec3 2 0 (-2)) (vec3 (-2) 0 (-2)) (vec3 0 (-2) 0)
    | 6 => mat3CLM (vec3 1 (-3) (-1)) (vec3 (-3) 1 (-1)) (vec3 1 1 3)
    | 7 => mat3CLM (vec3 1 (-1) 3) (vec3 1 3 (-1)) (vec3 3 1 1)
    | 8 => mat3CLM (vec3 1 1 (-3)) (vec3 (-1) 3 (-1)) (vec3 (-3) 1 1)
    | 9 => mat3CLM (vec3 1 3 1) (vec3 3 1 (-1)) (vec3 (-1) 1 3)
    | 10 => mat3CLM (vec3 1 (-1) (-3)) (vec3 (-1) (-3) (-1)) (vec3 3 1 (-1))
    | 11 => mat3CLM (vec3 1 (-3) 1) (vec3 3 (-1) (-1)) (vec3 1 1 (-3))
    | 12 => mat3CLM (vec3 1 3 (-1)) (vec3 (-3) (-1) (-1)) (vec3 (-1) 1 (-3))
    | 13 => mat3CLM (vec3 1 1 3) (vec3 1 (-3) (-1)) (vec3 (-3) 1 (-1))

lemma cornerL_left_inv (k : Fin 14) (x : Euclid3) : cornerLinv k (cornerL k x) = x := by
  fin_cases k <;> apply euclid3_ext <;>
    simp only [cornerL, cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
    ring

lemma cornerL_right_inv (k : Fin 14) (y : Euclid3) : cornerL k (cornerLinv k y) = y := by
  fin_cases k <;> apply euclid3_ext <;>
    simp only [cornerL, cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
    ring

noncomputable def cornerLZ : Fin 14 → Fin 3 → ℤ × ℤ × ℤ
  | 0 => ![((-2), 0, 0), (0, (-1), 1), (0, (-1), (-1))]
  | 1 => ![((-2), 0, 0), (0, 1, 1), (0, (-1), 1)]
  | 2 => ![(1, 0, (-1)), (1, 0, 1), (0, 2, 0)]
  | 3 => ![(1, 0, 1), ((-1), 0, 1), (0, 2, 0)]
  | 4 => ![(1, 1, 0), (0, 0, (-2)), (1, (-1), 0)]
  | 5 => ![(1, (-1), 0), (0, 0, (-2)), ((-1), (-1), 0)]
  | 6 => ![((-1), (-2), (-1)), ((-2), (-1), (-1)), (1, 1, 2)]
  | 7 => ![((-1), (-1), 2), (1, 2, (-1)), (2, 1, (-1))]
  | 8 => ![((-1), 1, (-2)), ((-1), 2, (-1)), ((-2), 1, (-1))]
  | 9 => ![((-1), 2, 1), (2, (-1), (-1)), ((-1), 1, 2)]
  | 10 => ![((-1), 1, 2), (1, (-2), (-1)), ((-2), 1, 1)]
  | 11 => ![((-1), 2, (-1)), ((-2), 1, (-1)), ((-1), 1, (-2))]
  | 12 => ![((-1), (-2), 1), (2, 1, (-1)), (1, 1, (-2))]
  | 13 => ![((-1), (-1), (-2)), ((-1), (-2), (-1)), (2, 1, 1)]

noncomputable def cornerLinvZ : Fin 14 → Fin 3 → ℤ × ℤ × ℤ
  | 0 => ![((-2), 0, 0), (0, (-2), (-2)), (0, 2, (-2))]
  | 1 => ![((-2), 0, 0), (0, 2, (-2)), (0, 2, 2)]
  | 2 => ![(2, 2, 0), (0, 0, 2), ((-2), 2, 0)]
  | 3 => ![(2, (-2), 0), (0, 0, 2), (2, 2, 0)]
  | 4 => ![(2, 0, 2), (2, 0, (-2)), (0, (-2), 0)]
  | 5 => ![(2, 0, (-2)), ((-2), 0, (-2)), (0, (-2), 0)]
  | 6 => ![(1, (-3), (-1)), ((-3), 1, (-1)), (1, 1, 3)]
  | 7 => ![(1, (-1), 3), (1, 3, (-1)), (3, 1, 1)]
  | 8 => ![(1, 1, (-3)), ((-1), 3, (-1)), ((-3), 1, 1)]
  | 9 => ![(1, 3, 1), (3, 1, (-1)), ((-1), 1, 3)]
  | 10 => ![(1, (-1), (-3)), ((-1), (-3), (-1)), (3, 1, (-1))]
  | 11 => ![(1, (-3), 1), (3, (-1), (-1)), (1, 1, (-3))]
  | 12 => ![(1, 3, (-1)), ((-3), (-1), (-1)), ((-1), 1, (-3))]
  | 13 => ![(1, 1, 3), (1, (-3), (-1)), ((-3), 1, (-1))]

def addZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def subZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def smulZ (s : ℤ) (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (s * a.1, s * a.2.1, s * a.2.2)
def tupZ (v : Fin 3 → ℤ) : ℤ × ℤ × ℤ := (v 0, v 1, v 2)
def dot3Z (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def mulMatZ (M : Fin 3 → ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (dot3Z (M 0) v, dot3Z (M 1) v, dot3Z (M 2) v)
def mulMatTZ (M : Fin 3 → ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  addZ (addZ (smulZ v.1 (M 0)) (smulZ v.2.1 (M 1))) (smulZ v.2.2 (M 2))
noncomputable def toVec3Z (a : ℤ × ℤ × ℤ) : Euclid3 := vec3 (a.1 : ℝ) (a.2.1 : ℝ) (a.2.2 : ℝ)

lemma cornerL_eq_Z (k : Fin 14) :
    cornerL k = (1 / 2 : ℝ) • mat3CLM (toVec3Z (cornerLZ k 0))
      (toVec3Z (cornerLZ k 1)) (toVec3Z (cornerLZ k 2)) := by
  fin_cases k <;> simp [cornerL, cornerLZ, toVec3Z]

lemma cornerLinv_eq_Z (k : Fin 14) :
    cornerLinv k = (1 / 2 : ℝ) • mat3CLM (toVec3Z (cornerLinvZ k 0))
      (toVec3Z (cornerLinvZ k 1)) (toVec3Z (cornerLinvZ k 2)) := by
  fin_cases k <;> simp [cornerLinv, cornerLinvZ, toVec3Z]

lemma cornerL_toVec3Z (k : Fin 14) (a : ℤ × ℤ × ℤ) :
    cornerL k (toVec3Z a) = (1 / 2 : ℝ) • toVec3Z (mulMatZ (cornerLZ k) a) := by
  rw [cornerL_eq_Z]
  apply euclid3_ext <;>
    (simp only [smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, toVec3Z, mulMatZ, dot3Z,
       vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; push_cast; ring)

lemma inner_cornerLinv_nrm (k : Fin 14) (f : Fin 12) (y : Euclid3) :
    ⟪cornerLinv k y, nrm f⟫ = (1 / 2 : ℝ) * ⟪y, toVec3Z (mulMatTZ (cornerLinvZ k) (tupZ (nrmZ f)))⟫ := by
  rw [cornerLinv_eq_Z]
  simp only [smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, nrm_eq_nrmZ,
    toVec3Z, mulMatTZ, tupZ, addZ, smulZ,
    vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]
  push_cast; ring

lemma vtx_eq_toVec3Z (k : Fin 14) : vtx k = toVec3Z (tupZ (vtxZ k)) := by
  apply euclid3_ext <;> simp [vtx_eq_vtxZ, toVec3Z, tupZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma nrm_eq_toVec3Z (f : Fin 12) : nrm f = toVec3Z (tupZ (nrmZ f)) := by
  apply euclid3_ext <;> simp [nrm_eq_nrmZ, toVec3Z, tupZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma toVec3Z_add (a b : ℤ × ℤ × ℤ) : toVec3Z (addZ a b) = toVec3Z a + toVec3Z b := by
  apply euclid3_ext <;>
    simp [toVec3Z, addZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma toVec3Z_sub (a b : ℤ × ℤ × ℤ) : toVec3Z (subZ a b) = toVec3Z a - toVec3Z b := by
  apply euclid3_ext <;>
    simp [toVec3Z, subZ, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma toVec3Z_smul (s : ℤ) (a : ℤ × ℤ × ℤ) : toVec3Z (smulZ s a) = (s : ℝ) • toVec3Z a := by
  apply euclid3_ext <;>
    simp [toVec3Z, smulZ, smul_eq_mul, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]

lemma cornerL_glue_compat (f : Fin 12) (i : Fin 4) (x : Euclid3) (hxf : ⟪x, nrm f⟫ = 2) :
    cornerL (fVert f (sigmaSwap i)) (glueCLM f x - vtx (fVert f (sigmaSwap i))) =
      cornerL (fVert f i) (x - vtx (fVert f i)) := by
  have hdec := euclid3_decomp_facet f x
  rw [hxf] at hdec
  set s := (1 / 2 : ℝ) * ⟪x, d1 f⟫
  set t := ⟪x, d2 f⟫
  have hx : x = nrm f + s • d1 f + t • d2 f := by simpa [one_smul] using hdec
  have hgx : glueCLM f x = nrm f + t • d1 f + s • d2 f := by
    rw [hx]; simpa using glueCLM_linear_combo f 1 s t
  rw [hgx, hx]
  clear hx hgx hdec hxf
  have hd1 : d1 f = toVec3Z (subZ (tupZ (vtxZ (fVert f 0))) (tupZ (nrmZ f))) := by
    rcases facet_basis_props f with ⟨hq0, _⟩
    have he : d1 f = vtx (fVert f 0) - nrm f := by rw [hq0]; abel
    rw [he, vtx_eq_toVec3Z, nrm_eq_toVec3Z, ← toVec3Z_sub]
  have hd2 : d2 f = toVec3Z (subZ (tupZ (vtxZ (fVert f 1))) (tupZ (nrmZ f))) := by
    rcases facet_basis_props f with ⟨_, _, htp, _⟩
    have he : d2 f = vtx (fVert f 1) - nrm f := by rw [htp]; abel
    rw [he, vtx_eq_toVec3Z, nrm_eq_toVec3Z, ← toVec3Z_sub]
  have h0Z : mulMatZ (cornerLZ (fVert f (sigmaSwap i))) (subZ (tupZ (nrmZ f)) (tupZ (vtxZ (fVert f (sigmaSwap i))))) =
      mulMatZ (cornerLZ (fVert f i)) (subZ (tupZ (nrmZ f)) (tupZ (vtxZ (fVert f i)))) := by
    fin_cases f <;> fin_cases i <;> rfl
  have h1Z : mulMatZ (cornerLZ (fVert f (sigmaSwap i))) (subZ (tupZ (vtxZ (fVert f 1))) (tupZ (nrmZ f))) =
      mulMatZ (cornerLZ (fVert f i)) (subZ (tupZ (vtxZ (fVert f 0))) (tupZ (nrmZ f))) := by
    fin_cases f <;> fin_cases i <;> rfl
  have h2Z : mulMatZ (cornerLZ (fVert f (sigmaSwap i))) (subZ (tupZ (vtxZ (fVert f 0))) (tupZ (nrmZ f))) =
      mulMatZ (cornerLZ (fVert f i)) (subZ (tupZ (vtxZ (fVert f 1))) (tupZ (nrmZ f))) := by
    fin_cases f <;> fin_cases i <;> rfl
  rw [show nrm f + t • d1 f + s • d2 f - vtx (fVert f (sigmaSwap i)) =
        (nrm f - vtx (fVert f (sigmaSwap i))) + s • d2 f + t • d1 f by abel,
      show nrm f + s • d1 f + t • d2 f - vtx (fVert f i) =
        (nrm f - vtx (fVert f i)) + s • d1 f + t • d2 f by abel]
  simp only [map_add, map_smul, hd1, hd2, nrm_eq_toVec3Z, vtx_eq_toVec3Z, ← toVec3Z_sub,
    cornerL_toVec3Z, h0Z, h1Z, h2Z]

def cubClosed : Set Euclid3 :=
  {y | ∀ c : Fin 14, ⟪y, vtx c⟫ ≤ 1 / 2}

def cubOpen : Set Euclid3 :=
  {y | ∀ c : Fin 14, ⟪y, vtx c⟫ < 1 / 2}

def cubPyr (k : Fin 14) : Set Euclid3 :=
  {y ∈ cubClosed | ∀ c : Fin 14, ⟪y, vtx c⟫ ≤ ⟪y, vtx (cubFace k)⟫}

/-- Minimal 3- or 4-inequality characterization of each cuboctahedron pyramid `cubPyr k`. -/
def cubPyrMin (c : Fin 14) (a b d : ℝ) : Prop :=
  match c with
  | 0 => -b - d ≤ a ∧ -b + d ≤ a ∧ b - d ≤ a ∧ b + d ≤ a
  | 1 => -b - d ≤ -a ∧ -b + d ≤ -a ∧ b - d ≤ -a ∧ b + d ≤ -a
  | 2 => -a - d ≤ b ∧ -a + d ≤ b ∧ a - d ≤ b ∧ a + d ≤ b
  | 3 => -a - d ≤ -b ∧ -a + d ≤ -b ∧ a - d ≤ -b ∧ a + d ≤ -b
  | 4 => -a - b ≤ d ∧ -a + b ≤ d ∧ a - b ≤ d ∧ a + b ≤ d
  | 5 => -a - b ≤ -d ∧ -a + b ≤ -d ∧ a - b ≤ -d ∧ a + b ≤ -d
  | 6 => a ≤ b + d ∧ b ≤ a + d ∧ d ≤ a + b
  | 7 => a ≤ b - d ∧ b ≤ a - d ∧ -d ≤ a + b
  | 8 => a ≤ -b + d ∧ -b ≤ a + d ∧ d ≤ a - b
  | 9 => a ≤ -b - d ∧ -b ≤ a - d ∧ -d ≤ a - b
  | 10 => -a ≤ b + d ∧ b ≤ -a + d ∧ d ≤ -a + b
  | 11 => -a ≤ b - d ∧ b ≤ -a - d ∧ -d ≤ -a + b
  | 12 => -a ≤ -b + d ∧ -b ≤ -a + d ∧ d ≤ -a - b
  | 13 => -a ≤ -b - d ∧ -b ≤ -a - d ∧ -d ≤ -a - b

lemma cubPyrMin_iff (c : Fin 14) (y : Euclid3) :
    (∀ c' : Fin 14, ⟪y, vtx c'⟫ ≤ ⟪y, vtx c⟫) ↔ cubPyrMin c (y.ofLp 0) (y.ofLp 1) (y.ofLp 2) := by
  have hsq : ∀ u v w : ℝ,
      (-v - w ≤ u ∧ -v + w ≤ u ∧ v - w ≤ u ∧ v + w ≤ u) →
      (2 * u ≤ 2 * u ∧ -2 * u ≤ 2 * u ∧ 2 * v ≤ 2 * u ∧ -2 * v ≤ 2 * u ∧
       2 * w ≤ 2 * u ∧ -2 * w ≤ 2 * u ∧
       u + v + w ≤ 2 * u ∧ u + v - w ≤ 2 * u ∧ u - v + w ≤ 2 * u ∧ u - v - w ≤ 2 * u ∧
       -u + v + w ≤ 2 * u ∧ -u + v - w ≤ 2 * u ∧ -u - v + w ≤ 2 * u ∧ -u - v - w ≤ 2 * u) := by
    rintro u v w ⟨h1, h2, h3, h4⟩
    exact ⟨le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  have htri : ∀ u v w : ℝ,
      (u ≤ v + w ∧ v ≤ u + w ∧ w ≤ u + v) →
      (2 * u ≤ u + v + w ∧ -2 * u ≤ u + v + w ∧ 2 * v ≤ u + v + w ∧ -2 * v ≤ u + v + w ∧
       2 * w ≤ u + v + w ∧ -2 * w ≤ u + v + w ∧
       u + v + w ≤ u + v + w ∧ u + v - w ≤ u + v + w ∧ u - v + w ≤ u + v + w ∧
       u - v - w ≤ u + v + w ∧ -u + v + w ≤ u + v + w ∧ -u + v - w ≤ u + v + w ∧
       -u - v + w ≤ u + v + w ∧ -u - v - w ≤ u + v + w) := by
    rintro u v w ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  set a := y.ofLp 0; set b := y.ofLp 1; set d := y.ofLp 2
  have hv : ∀ j : Fin 14, ⟪y, vtx j⟫ = a * (vtx j).ofLp 0 + b * (vtx j).ofLp 1 + d * (vtx j).ofLp 2 :=
    fun j => inner_expand y (vtx j)
  constructor
  · intro h
    fin_cases c <;> dsimp only <;> simp only [cubPyrMin]
    · exact ⟨by have t := h 9; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 8; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 7; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 6; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 13; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 12; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 11; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 10; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 11; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 10; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 7; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 6; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 13; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 12; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 9; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 8; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 12; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 10; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 8; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 6; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 13; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 11; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 9; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 7; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 0; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 2; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 4; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 0; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 2; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 5; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 0; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 3; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 4; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 0; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 3; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 5; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 1; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 2; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 4; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 1; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 2; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 5; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 1; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 3; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 4; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · exact ⟨by have t := h 1; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 3; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith, by have t := h 5; rw [hv, hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
  · intro hm c'
    rw [hv c', hv c]
    have hall : (2 * a ≤ ⟪y, vtx c⟫ ∧ -2 * a ≤ ⟪y, vtx c⟫ ∧
        2 * b ≤ ⟪y, vtx c⟫ ∧ -2 * b ≤ ⟪y, vtx c⟫ ∧
        2 * d ≤ ⟪y, vtx c⟫ ∧ -2 * d ≤ ⟪y, vtx c⟫ ∧
        a + b + d ≤ ⟪y, vtx c⟫ ∧ a + b - d ≤ ⟪y, vtx c⟫ ∧
        a - b + d ≤ ⟪y, vtx c⟫ ∧ a - b - d ≤ ⟪y, vtx c⟫ ∧
        -a + b + d ≤ ⟪y, vtx c⟫ ∧ -a + b - d ≤ ⟪y, vtx c⟫ ∧
        -a - b + d ≤ ⟪y, vtx c⟫ ∧ -a - b - d ≤ ⟪y, vtx c⟫) := by
      rw [hv c]
      fin_cases c
      · have q := hsq a b d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := hsq (-a) b d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := hsq b a d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := hsq (-b) a d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := hsq d a b hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := hsq (-d) a b hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri a b d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri a b (-d) hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri a (-b) d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri a (-b) (-d) hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri (-a) b d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri (-a) b (-d) hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri (-a) (-b) d hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
      · have q := htri (-a) (-b) (-d) hm; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring_nf at q ⊢; tauto
    rw [← hv c]
    fin_cases c' <;> simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] <;>
      ring_nf at hall ⊢ <;> tauto

def pyrCert : Fin 14 → Fin 12 → Sum (Fin 4) (ℕ × Fin 14 × ℕ × Fin 14 × ℕ × Fin 14)
  | 0 => ![
      Sum.inr (0,0,2,4,0,0), Sum.inr (0,0,2,2,0,0), Sum.inr (0,0,2,3,0,0), Sum.inr (0,0,2,5,0,0), Sum.inr (0,0,2,8,0,0), Sum.inr (0,0,2,7,0,0),
      Sum.inl 0, Sum.inl 0, Sum.inr (0,0,2,6,0,0), Sum.inr (0,0,2,9,0,0), Sum.inl 2, Sum.inl 2]
  | 1 => ![
      Sum.inr (0,0,2,3,0,0), Sum.inr (0,0,2,4,0,0), Sum.inr (0,0,2,5,0,0), Sum.inr (0,0,2,2,0,0), Sum.inl 0, Sum.inl 0,
      Sum.inr (0,0,2,13,0,0), Sum.inr (0,0,2,10,0,0), Sum.inl 2, Sum.inl 2, Sum.inr (0,0,2,12,0,0), Sum.inr (0,0,2,11,0,0)]
  | 2 => ![
      Sum.inr (0,0,2,9,0,0), Sum.inr (0,0,2,11,0,0), Sum.inl 2, Sum.inl 2, Sum.inr (0,0,2,3,0,0), Sum.inr (0,0,2,1,0,0),
      Sum.inr (0,0,2,0,0,0), Sum.inr (0,0,2,2,0,0), Sum.inr (0,0,2,13,0,0), Sum.inl 0, Sum.inr (0,0,2,7,0,0), Sum.inl 0]
  | 3 => ![
      Sum.inl 2, Sum.inl 2, Sum.inr (0,0,2,12,0,0), Sum.inr (0,0,2,6,0,0), Sum.inr (0,0,2,1,0,0), Sum.inr (0,0,2,2,0,0),
      Sum.inr (0,0,2,3,0,0), Sum.inr (0,0,2,0,0,0), Sum.inl 0, Sum.inr (0,0,2,10,0,0), Sum.inl 0, Sum.inr (0,0,2,8,0,0)]
  | 4 => ![
      Sum.inr (0,0,2,10,0,0), Sum.inl 0, Sum.inr (0,0,2,7,0,0), Sum.inl 0, Sum.inr (0,0,2,11,0,0), Sum.inl 2,
      Sum.inr (0,0,2,6,0,0), Sum.inl 2, Sum.inr (0,0,2,1,0,0), Sum.inr (0,0,2,5,0,0), Sum.inr (0,0,2,4,0,0), Sum.inr (0,0,2,0,0,0)]
  | 5 => ![
      Sum.inl 0, Sum.inr (0,0,2,8,0,0), Sum.inl 0, Sum.inr (0,0,2,13,0,0), Sum.inl 2, Sum.inr (0,0,2,12,0,0),
      Sum.inl 2, Sum.inr (0,0,2,9,0,0), Sum.inr (0,0,2,4,0,0), Sum.inr (0,0,2,1,0,0), Sum.inr (0,0,2,0,0,0), Sum.inr (0,0,2,5,0,0)]
  | 6 => ![
      Sum.inr (0,0,2,9,0,0), Sum.inr (2,0,2,4,0,0), Sum.inr (2,1,2,5,0,0), Sum.inl 1, Sum.inr (0,0,2,11,0,0), Sum.inr (2,0,4,10,0,0),
      Sum.inr (2,0,4,13,0,0), Sum.inl 1, Sum.inr (0,0,2,6,0,0), Sum.inr (2,1,2,2,0,0), Sum.inr (2,0,2,3,0,0), Sum.inl 1]
  | 7 => ![
      Sum.inr (2,1,2,3,0,0), Sum.inr (0,0,2,8,0,0), Sum.inl 3, Sum.inr (2,0,2,2,0,0), Sum.inr (2,1,2,5,0,0), Sum.inr (0,0,2,7,0,0),
      Sum.inl 3, Sum.inr (2,0,2,4,0,0), Sum.inr (0,0,2,13,0,0), Sum.inr (2,0,4,11,0,0), Sum.inr (2,0,4,12,0,0), Sum.inl 3]
  | 8 => ![
      Sum.inr (2,0,2,3,0,0), Sum.inl 3, Sum.inr (0,0,2,7,0,0), Sum.inr (2,1,2,2,0,0), Sum.inr (0,0,2,8,0,0), Sum.inr (2,1,2,4,0,0),
      Sum.inr (2,0,2,5,0,0), Sum.inl 3, Sum.inr (2,0,4,12,0,0), Sum.inr (0,0,2,10,0,0), Sum.inl 3, Sum.inr (2,0,4,11,0,0)]
  | 9 => ![
      Sum.inl 1, Sum.inr (2,1,2,4,0,0), Sum.inr (2,0,2,5,0,0), Sum.inr (0,0,2,6,0,0), Sum.inr (2,0,4,13,0,0), Sum.inr (0,0,2,12,0,0),
      Sum.inl 1, Sum.inr (2,0,4,10,0,0), Sum.inr (2,1,2,3,0,0), Sum.inr (0,0,2,9,0,0), Sum.inl 1, Sum.inr (2,0,2,2,0,0)]
  | 10 => ![
      Sum.inr (0,0,2,10,0,0), Sum.inr (2,0,2,2,0,0), Sum.inr (2,1,2,3,0,0), Sum.inl 3, Sum.inr (2,1,2,4,0,0), Sum.inl 3,
      Sum.inr (0,0,2,13,0,0), Sum.inr (2,0,2,5,0,0), Sum.inr (2,0,4,10,0,0), Sum.inl 3, Sum.inr (0,0,2,7,0,0), Sum.inr (2,0,4,13,0,0)]
  | 11 => ![
      Sum.inr (2,1,2,4,0,0), Sum.inr (0,0,2,11,0,0), Sum.inl 1, Sum.inr (2,0,2,5,0,0), Sum.inl 1, Sum.inr (2,0,4,11,0,0),
      Sum.inr (2,0,4,12,0,0), Sum.inr (0,0,2,9,0,0), Sum.inr (2,1,2,2,0,0), Sum.inl 1, Sum.inr (0,0,2,12,0,0), Sum.inr (2,0,2,3,0,0)]
  | 12 => ![
      Sum.inr (2,0,2,4,0,0), Sum.inl 1, Sum.inr (0,0,2,12,0,0), Sum.inr (2,1,2,5,0,0), Sum.inr (2,0,4,12,0,0), Sum.inl 1,
      Sum.inr (0,0,2,6,0,0), Sum.inr (2,0,4,11,0,0), Sum.inl 1, Sum.inr (2,1,2,3,0,0), Sum.inr (2,0,2,2,0,0), Sum.inr (0,0,2,11,0,0)]
  | 13 => ![
      Sum.inl 3, Sum.inr (2,1,2,2,0,0), Sum.inr (2,0,2,3,0,0), Sum.inr (0,0,2,13,0,0), Sum.inl 3, Sum.inr (2,1,2,5,0,0),
      Sum.inr (2,0,2,4,0,0), Sum.inr (0,0,2,10,0,0), Sum.inl 3, Sum.inr (2,0,4,13,0,0), Sum.inr (2,0,4,10,0,0), Sum.inr (0,0,2,8,0,0)]

def intLe7Bool (z : ℤ) : Bool :=
  match 7 - z with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

lemma intLe7Bool_true {z : ℤ} (h : intLe7Bool z = true) : z ≤ 7 := by
  dsimp [intLe7Bool] at h
  cases hm : 7 - z with
  | ofNat n => have : 7 - z = (n : ℤ) := hm; omega
  | negSucc n => rw [hm] at h; cases h

def pyrCertOK (k : Fin 14) (f : Fin 12) : Bool :=
  let d := dotZ (vtxZ k) (nrmZ f)
  let w := mulMatTZ (cornerLinvZ k) (tupZ (nrmZ f))
  let vcf := tupZ (vtxZ (cubFace k))
  match pyrCert k f with
  | Sum.inl i =>
    (fVert f i == k) && ((d == 2) &&
      (w == smulZ 2 (subZ (tupZ (vtxZ (cubFace (fVert f (sigmaSwap i))))) vcf)))
  | Sum.inr (a₁, c₁, a₂, c₂, b₁, c₃) =>
    intLe7Bool (4 * d + (a₁ : ℤ) + (a₂ : ℤ)) &&
      (w == addZ (addZ (smulZ (a₁ : ℤ) (tupZ (vtxZ c₁))) (smulZ (a₂ : ℤ) (tupZ (vtxZ c₂))))
                 (smulZ (b₁ : ℤ) (subZ (tupZ (vtxZ c₃)) vcf)))

lemma pyrCertOK_all (k : Fin 14) (f : Fin 12) : pyrCertOK k f = true := by
  fin_cases k <;> fin_cases f <;> rfl

lemma pyr_pair_bound (k : Fin 14) (f : Fin 12) {y : Euclid3} (hy : y ∈ cubPyr k) :
    ⟪vtx k + cornerLinv k y, nrm f⟫ ≤ 2 ∧
    (⟪vtx k + cornerLinv k y, nrm f⟫ = 2 →
      ∃ i : Fin 4, fVert f i = k ∧
        ⟪y, vtx (cubFace (fVert f (sigmaSwap i)))⟫ = ⟪y, vtx (cubFace k)⟫) := by
  have hok := pyrCertOK_all k f
  dsimp only [pyrCertOK] at hok
  rw [inner_add_left, inner_vtx_nrm, inner_cornerLinv_nrm]
  cases hc : pyrCert k f with
  | inl i =>
    rw [hc] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hfi, hd, hw⟩
    rw [hd, hw, toVec3Z_smul, toVec3Z_sub, ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z,
      inner_smul_right, inner_sub_right]
    have hle := hy.2 (cubFace (fVert f (sigmaSwap i)))
    push_cast
    exact ⟨by linarith, fun h2 => ⟨i, hfi, by linarith⟩⟩
  | inr cert =>
    rcases cert with ⟨a₁, c₁, a₂, c₂, b₁, c₃⟩
    rw [hc] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hd7 : (4 * dotZ (vtxZ k) (nrmZ f) + (a₁ : ℤ) + (a₂ : ℤ) : ℝ) ≤ 7 := by
      exact_mod_cast intLe7Bool_true hok.1
    rw [hok.2, toVec3Z_add, toVec3Z_add, toVec3Z_smul, toVec3Z_smul, toVec3Z_smul, toVec3Z_sub,
      ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_sub_right]
    have h1 : (a₁ : ℝ) * ⟪y, vtx c₁⟫ ≤ (a₁ : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hy.1 c₁) (Nat.cast_nonneg a₁)
    have h2 : (a₂ : ℝ) * ⟪y, vtx c₂⟫ ≤ (a₂ : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hy.1 c₂) (Nat.cast_nonneg a₂)
    have h3 : (b₁ : ℝ) * (⟪y, vtx c₃⟫ - ⟪y, vtx (cubFace k)⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg b₁) (sub_nonpos.mpr (hy.2 c₃))
    push_cast at hd7 ⊢
    have hstrict : (dotZ (vtxZ k) (nrmZ f) : ℝ) +
        1 / 2 * ((a₁ : ℝ) * ⟪y, vtx c₁⟫ + (a₂ : ℝ) * ⟪y, vtx c₂⟫ +
          (b₁ : ℝ) * (⟪y, vtx c₃⟫ - ⟪y, vtx (cubFace k)⟫)) ≤ 7 / 4 := by linarith
    exact ⟨by linarith, fun heq => by linarith⟩

lemma pyr_to_rdCell (k : Fin 14) {y : Euclid3} (hy : y ∈ cubPyr k) :
    vtx k + cornerLinv k y ∈ rdCell ∧
    (∀ f : Fin 12, vtx k + cornerLinv k y ∈ rdFacet f →
      ∃ i : Fin 4, fVert f i = k ∧
        ⟪y, vtx (cubFace (fVert f (sigmaSwap i)))⟫ = ⟪y, vtx (cubFace k)⟫) :=
  ⟨fun f => (pyr_pair_bound k f hy).1, fun f hxf => (pyr_pair_bound k f hy).2 hxf.2⟩

lemma rdCell_to_pyr (k : Fin 14) {x : Euclid3} (hx : x ∈ rdCell)
    (htop : ⟪cornerL k (x - vtx k), vtx (cubFace k)⟫ ≤ 1 / 2) :
    cornerL k (x - vtx k) ∈ cubPyr k := by
  set y := cornerL k (x - vtx k)
  have hx_eq : x = vtx k + cornerLinv k y := by rw [cornerL_left_inv]; abel
  have hadj : ∀ (f : Fin 12) {i : Fin 4}, pyrCert k f = Sum.inl i →
      ⟪y, vtx (cubFace (fVert f (sigmaSwap i)))⟫ ≤ ⟪y, vtx (cubFace k)⟫ := by
    intro f i hc
    have hok := pyrCertOK_all k f; dsimp only [pyrCertOK] at hok; rw [hc] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hle : ⟪vtx k + cornerLinv k y, nrm f⟫ ≤ 2 := hx_eq ▸ hx f
    rw [inner_add_left, inner_vtx_nrm, hok.2.1, inner_cornerLinv_nrm, hok.2.2,
      toVec3Z_smul, toVec3Z_sub, ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z,
      inner_smul_right, inner_sub_right] at hle
    push_cast at hle; linarith
  have hmax : ∀ c : Fin 14, ⟪y, vtx c⟫ ≤ ⟪y, vtx (cubFace k)⟫ := by
    rw [cubPyrMin_iff]
    fin_cases k
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 11 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 6 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 7 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 10 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 4 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 8 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 9 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 5 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 9 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 3 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 2 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 11 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 0 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 8 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 10 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 1 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 5 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 1 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 3 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 7 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 2 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 4 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 6 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 0 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 7 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 3 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 11 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 11 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 6 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 2 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 10 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 7 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 1 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 6 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 0 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 10 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 9 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 5 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 3 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 4 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 2 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 9 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 5 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 1 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 8 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
    · dsimp only [cubFace, cubPyrMin]
      exact ⟨by have t := hadj 8 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 4 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
        by have t := hadj 0 rfl; rw [inner_expand, inner_expand] at t; norm_num [cubFace, fVert, sigmaSwap, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
  exact ⟨fun c => (hmax c).trans htop, hmax⟩

lemma pyr_sq_tri_step {k₁ k₂ : Fin 14} (hk₁ : k₁.1 < 6) (hk₂ : 6 ≤ k₂.1)
    {y : Euclid3} (hy1 : y ∈ cubPyr k₁) (hy2 : y ∈ cubPyr k₂) (hy0 : y ≠ 0) :
    ∃ (f : Fin 12) (i : Fin 4), fVert f i = k₁ ∧ fVert f (sigmaSwap i) = k₂ ∧
      vtx k₁ + cornerLinv k₁ y ∈ rdFacet f := by
  have heq : ⟪y, vtx (cubFace k₁)⟫ = ⟪y, vtx (cubFace k₂)⟫ :=
    le_antisymm (hy2.2 (cubFace k₁)) (hy1.2 (cubFace k₂))
  have hpos : 0 < ⟪y, vtx (cubFace k₁)⟫ := by
    by_contra hle
    apply hy0; apply euclid3_ext <;> simp only [WithLp.ofLp_zero, Pi.zero_apply]
    · linarith [hy1.2 0, hy1.2 1,
        show ⟪y, vtx 0⟫ = 2 * y.ofLp 0 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 1⟫ = -2 * y.ofLp 0 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
    · linarith [hy1.2 2, hy1.2 3,
        show ⟪y, vtx 2⟫ = 2 * y.ofLp 1 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 3⟫ = -2 * y.ofLp 1 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
    · linarith [hy1.2 4, hy1.2 5,
        show ⟪y, vtx 4⟫ = 2 * y.ofLp 2 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 5⟫ = -2 * y.ofLp 2 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
  have hx1D : vtx k₁ + cornerLinv k₁ y ∈ rdCell := (pyr_to_rdCell k₁ hy1).1
  have hadj_eq : ∀ (k : Fin 14) (f : Fin 12) (i : Fin 4), pyrCert k f = Sum.inl i →
      ⟪y, vtx (cubFace k)⟫ = ⟪y, vtx (cubFace (fVert f (sigmaSwap i)))⟫ →
      ⟪vtx k + cornerLinv k y, nrm f⟫ = 2 := by
    intro k f i hc he
    have hok := pyrCertOK_all k f; dsimp only [pyrCertOK] at hok; rw [hc] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rw [inner_add_left, inner_vtx_nrm, hok.2.1, inner_cornerLinv_nrm, hok.2.2,
      toVec3Z_smul, toVec3Z_sub, ← vtx_eq_toVec3Z, ← vtx_eq_toVec3Z,
      inner_smul_right, inner_sub_right, he, sub_self, mul_zero]; norm_num
  have hfind : ∃ (f : Fin 12) (i : Fin 4), fVert f i = k₁ ∧ fVert f (sigmaSwap i) = k₂ ∧
      ⟪vtx k₁ + cornerLinv k₁ y, nrm f⟫ = 2 := by
    rcases (⟨⟨k₁.1, hk₁⟩, rfl⟩ : ∃ r₁ : Fin 6, k₁ = ⟨r₁.1, by omega⟩) with ⟨r₁, hr₁⟩
    rcases (⟨⟨k₂.1 - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩ :
      ∃ r₂ : Fin 8, k₂ = ⟨r₂.1 + 6, by omega⟩) with ⟨r₂, hr₂⟩
    rw [hr₁, hr₂] at heq ⊢; rw [hr₁] at hpos
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp only [Fin.reduceFinMk, Nat.reduceAdd] at heq hpos ⊢
    · exact ⟨7, 0, rfl, rfl, hadj_eq 0 7 0 rfl heq⟩
    · exact ⟨11, 2, rfl, rfl, hadj_eq 0 11 2 rfl heq⟩
    · exact ⟨10, 2, rfl, rfl, hadj_eq 0 10 2 rfl heq⟩
    · exact ⟨6, 0, rfl, rfl, hadj_eq 0 6 0 rfl heq⟩
    · exfalso; have ho := hy1.2 7; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 9; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 6; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 8; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 11; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 13; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 10; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 12; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨9, 2, rfl, rfl, hadj_eq 1 9 2 rfl heq⟩
    · exact ⟨4, 0, rfl, rfl, hadj_eq 1 4 0 rfl heq⟩
    · exact ⟨5, 0, rfl, rfl, hadj_eq 1 5 0 rfl heq⟩
    · exact ⟨8, 2, rfl, rfl, hadj_eq 1 8 2 rfl heq⟩
    · exact ⟨11, 0, rfl, rfl, hadj_eq 2 11 0 rfl heq⟩
    · exact ⟨2, 2, rfl, rfl, hadj_eq 2 2 2 rfl heq⟩
    · exfalso; have ho := hy1.2 7; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 9; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨3, 2, rfl, rfl, hadj_eq 2 3 2 rfl heq⟩
    · exact ⟨9, 0, rfl, rfl, hadj_eq 2 9 0 rfl heq⟩
    · exfalso; have ho := hy1.2 11; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 13; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 6; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 8; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨1, 2, rfl, rfl, hadj_eq 3 1 2 rfl heq⟩
    · exact ⟨10, 0, rfl, rfl, hadj_eq 3 10 0 rfl heq⟩
    · exfalso; have ho := hy1.2 10; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 12; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨8, 0, rfl, rfl, hadj_eq 3 8 0 rfl heq⟩
    · exact ⟨0, 2, rfl, rfl, hadj_eq 3 0 2 rfl heq⟩
    · exact ⟨3, 0, rfl, rfl, hadj_eq 4 3 0 rfl heq⟩
    · exfalso; have ho := hy1.2 7; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨7, 2, rfl, rfl, hadj_eq 4 7 2 rfl heq⟩
    · exfalso; have ho := hy1.2 6; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨5, 2, rfl, rfl, hadj_eq 4 5 2 rfl heq⟩
    · exfalso; have ho := hy1.2 11; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨1, 0, rfl, rfl, hadj_eq 4 1 0 rfl heq⟩
    · exfalso; have ho := hy1.2 10; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exfalso; have ho := hy1.2 9; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨6, 2, rfl, rfl, hadj_eq 5 6 2 rfl heq⟩
    · exfalso; have ho := hy1.2 8; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨0, 0, rfl, rfl, hadj_eq 5 0 0 rfl heq⟩
    · exfalso; have ho := hy1.2 13; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨2, 0, rfl, rfl, hadj_eq 5 2 0 rfl heq⟩
    · exfalso; have ho := hy1.2 12; rw [hr₁] at ho
      rw [inner_expand, inner_expand] at heq ho; rw [inner_expand] at hpos
      dsimp only [Fin.reduceFinMk, cubFace, vtx] at heq ho hpos
      simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq ho hpos; linarith
    · exact ⟨4, 2, rfl, rfl, hadj_eq 5 4 2 rfl heq⟩
  rcases hfind with ⟨f, i, e1, e2, h2⟩
  exact ⟨f, i, e1, e2, hx1D, h2⟩

lemma pyr_overlap_rel (v₀ : CellIdx) (k₁ k₂ : Fin 14) {y : Euclid3}
    (hy1 : y ∈ cubPyr k₁) (hy2 : y ∈ cubPyr k₂) :
    Quot.mk rdGluing.glueStep (mkPt (vtxCell v₀ k₁) (vtx k₁ + cornerLinv k₁ y) (pyr_to_rdCell k₁ hy1).1) =
    Quot.mk rdGluing.glueStep (mkPt (vtxCell v₀ k₂) (vtx k₂ + cornerLinv k₂ y) (pyr_to_rdCell k₂ hy2).1) := by
  by_cases hk : k₁ = k₂
  · subst hk; rfl
  by_cases hy0 : y = 0
  · subst hy0
    rw [quot_eq_iff_rdRel]
    refine Or.inr (Or.inr (Or.inr ⟨k₁, k₂, by simp [mkPt], by simp [mkPt], ?_⟩))
    simp [mkPt, vtxOrb_vtxCell]
  have hst : ∀ (a b : Fin 14), a.1 < 6 → 6 ≤ b.1 → ∀ (ha : y ∈ cubPyr a) (hb : y ∈ cubPyr b),
      Quot.mk rdGluing.glueStep (mkPt (vtxCell v₀ a) (vtx a + cornerLinv a y) (pyr_to_rdCell a ha).1) =
      Quot.mk rdGluing.glueStep (mkPt (vtxCell v₀ b) (vtx b + cornerLinv b y) (pyr_to_rdCell b hb).1) := by
    intro a b ha6 hb6 ha hb
    rcases pyr_sq_tri_step ha6 hb6 ha hb hy0 with ⟨f, i, rfl, rfl, hxf⟩
    rw [quot_eq_iff_rdRel]
    refine Or.inr (Or.inl ⟨f, hxf, ?_, ?_⟩)
    · have ho := vtxOrb_step (vtxCell v₀ (fVert f i)) f i
      rw [vtxOrb_vtxCell] at ho
      have hv := vtxCell_vtxOrb (act (vtxCell v₀ (fVert f i)) f) (fVert f (sigmaSwap i))
      rw [ho] at hv; exact hv
    · have hc := cornerL_glue_compat f i (vtx (fVert f i) + cornerLinv (fVert f i) y) hxf.2
      simp only [add_sub_cancel_left, cornerL_right_inv] at hc
      have := congrArg (cornerLinv (fVert f (sigmaSwap i))) hc
      rw [cornerL_left_inv] at this
      dsimp [mkPt]; rw [← this]; abel
  have hpos : 0 < ⟪y, vtx (cubFace k₁)⟫ := by
    by_contra hle; apply hy0; apply euclid3_ext <;> simp only [WithLp.ofLp_zero, Pi.zero_apply]
    · linarith [hy1.2 0, hy1.2 1,
        show ⟪y, vtx 0⟫ = 2 * y.ofLp 0 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 1⟫ = -2 * y.ofLp 0 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
    · linarith [hy1.2 2, hy1.2 3,
        show ⟪y, vtx 2⟫ = 2 * y.ofLp 1 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 3⟫ = -2 * y.ofLp 1 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
    · linarith [hy1.2 4, hy1.2 5,
        show ⟪y, vtx 4⟫ = 2 * y.ofLp 2 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring,
        show ⟪y, vtx 5⟫ = -2 * y.ofLp 2 by rw [inner_expand]; simp only [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring]
  have heq : ⟪y, vtx (cubFace k₁)⟫ = ⟪y, vtx (cubFace k₂)⟫ :=
    le_antisymm (hy2.2 (cubFace k₁)) (hy1.2 (cubFace k₂))
  rcases lt_or_ge k₁.1 6 with h1 | h1 <;> rcases lt_or_ge k₂.1 6 with h2 | h2
  · -- Both square faces: find an intermediate triangle face c with 6 <= c and <y, vtx c> = M
    have hmid : ∃ c : Fin 14, 6 ≤ c.1 ∧ ⟪y, vtx c⟫ = ⟪y, vtx (cubFace k₁)⟫ := by
      have hc1 : (cubFace k₁).1 < 6 := by revert h1; fin_cases k₁ <;> simp [cubFace]
      have hc2 : (cubFace k₂).1 < 6 := by revert h2; fin_cases k₂ <;> simp [cubFace]
      have hcne : cubFace k₁ ≠ cubFace k₂ := fun e =>
        hk (by rw [← cubFace_left_inv k₁, e, cubFace_left_inv])
      have hmin1 : cubPyrMin (cubFace k₁) (y.ofLp 0) (y.ofLp 1) (y.ofLp 2) :=
        (cubPyrMin_iff (cubFace k₁) y).mp hy1.2
      let sqMid : Fin 6 → Fin 6 → Fin 14
        | 0 => ![6, 6, 6, 8, 6, 7]
        | 1 => ![6, 6, 10, 12, 10, 11]
        | 2 => ![6, 10, 6, 6, 6, 7]
        | 3 => ![8, 12, 6, 6, 8, 9]
        | 4 => ![6, 10, 6, 8, 6, 6]
        | 5 => ![7, 11, 7, 9, 6, 6]
      rcases (⟨⟨(cubFace k₁).1, hc1⟩, rfl⟩ : ∃ r₁ : Fin 6, cubFace k₁ = ⟨r₁.1, by omega⟩) with ⟨r₁, er₁⟩
      rcases (⟨⟨(cubFace k₂).1, hc2⟩, rfl⟩ : ∃ r₂ : Fin 6, cubFace k₂ = ⟨r₂.1, by omega⟩) with ⟨r₂, er₂⟩
      have hrne : r₁ ≠ r₂ := fun e => hcne (by rw [er₁, er₂, e])
      rw [er₁, er₂] at heq; rw [er₁] at hpos hmin1 ⊢
      clear er₁ er₂ hc1 hc2 hcne h1 h2 hk hy0 hy1 hy2
      refine ⟨sqMid r₁ r₂, ?_, ?_⟩
      · fin_cases r₁ <;> fin_cases r₂ <;> simp [sqMid]
      · rw [inner_expand, inner_expand] at heq ⊢; rw [inner_expand] at hpos
        fin_cases r₁ <;> fin_cases r₂
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · dsimp only [Fin.reduceFinMk, sqMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3, m4⟩; linarith
        · exact False.elim (hrne rfl)
    rcases hmid with ⟨c, hc6, hce⟩
    let km := cubFaceInv c
    have hkm6 : 6 ≤ km.1 := by dsimp [km]; revert hc6; fin_cases c <;> simp [cubFaceInv]
    have hym : y ∈ cubPyr km := ⟨hy1.1, fun c' => by
      rw [show cubFace km = c from cubFace_right_inv c, hce]; exact hy1.2 c'⟩
    exact (hst k₁ km h1 hkm6 hy1 hym).trans (hst k₂ km h2 hkm6 hy2 hym).symm
  · exact hst k₁ k₂ h1 h2 hy1 hy2
  · exact (hst k₂ k₁ h2 h1 hy2 hy1).symm
  · -- Both triangle faces: find an intermediate square face c < 6 with <y, vtx c> = M
    have hmid : ∃ c : Fin 14, c.1 < 6 ∧ ⟪y, vtx c⟫ = ⟪y, vtx (cubFace k₁)⟫ := by
      have hc1 : 6 ≤ (cubFace k₁).1 := by revert h1; fin_cases k₁ <;> simp [cubFace]
      have hc2 : 6 ≤ (cubFace k₂).1 := by revert h2; fin_cases k₂ <;> simp [cubFace]
      have hcne : cubFace k₁ ≠ cubFace k₂ := fun e =>
        hk (by rw [← cubFace_left_inv k₁, e, cubFace_left_inv])
      have hmin1 : cubPyrMin (cubFace k₁) (y.ofLp 0) (y.ofLp 1) (y.ofLp 2) :=
        (cubPyrMin_iff (cubFace k₁) y).mp hy1.2
      let triMid : Fin 8 → Fin 8 → Fin 14
        | 0 => ![0, 0, 0, 0, 2, 0, 0, 0]
        | 1 => ![0, 0, 0, 0, 0, 2, 0, 0]
        | 2 => ![0, 0, 0, 0, 0, 0, 3, 0]
        | 3 => ![0, 0, 0, 0, 0, 0, 0, 3]
        | 4 => ![2, 0, 0, 0, 0, 1, 1, 0]
        | 5 => ![0, 2, 0, 0, 1, 0, 0, 1]
        | 6 => ![0, 0, 3, 0, 1, 0, 0, 1]
        | 7 => ![0, 0, 0, 3, 0, 1, 1, 0]
      rcases (⟨⟨(cubFace k₁).1 - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩ :
        ∃ r₁ : Fin 8, cubFace k₁ = ⟨r₁.1 + 6, by omega⟩) with ⟨r₁, er₁⟩
      rcases (⟨⟨(cubFace k₂).1 - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩ :
        ∃ r₂ : Fin 8, cubFace k₂ = ⟨r₂.1 + 6, by omega⟩) with ⟨r₂, er₂⟩
      have hrne : r₁ ≠ r₂ := fun e => hcne (by rw [er₁, er₂, e])
      rw [er₁, er₂] at heq; rw [er₁] at hpos hmin1 ⊢
      clear er₁ er₂ hc1 hc2 hcne h1 h2 hk hy0 hy1 hy2
      refine ⟨triMid r₁ r₂, ?_, ?_⟩
      · fin_cases r₁ <;> fin_cases r₂ <;> simp [triMid]
      · rw [inner_expand, inner_expand] at heq ⊢; rw [inner_expand] at hpos
        fin_cases r₁ <;> fin_cases r₂
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · dsimp only [Fin.reduceFinMk, Nat.reduceAdd, triMid, cubPyrMin, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq hpos hmin1 ⊢
          simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at heq hpos ⊢
          rcases hmin1 with ⟨m1, m2, m3⟩; linarith
        · exact False.elim (hrne rfl)
    rcases hmid with ⟨c, hc6, hce⟩
    let km := cubFaceInv c
    have hkm6 : km.1 < 6 := by dsimp [km]; revert hc6; fin_cases c <;> simp [cubFaceInv]
    have hym : y ∈ cubPyr km := ⟨hy1.1, fun c' => by
      rw [show cubFace km = c from cubFace_right_inv c, hce]; exact hy1.2 c'⟩
    exact (hst km k₁ hkm6 h1 hym hy1).symm.trans (hst km k₂ hkm6 h2 hym hy2)

lemma cornerLinv_norm_sq_le (k : Fin 14) (y : Euclid3) (hy : y ∈ cubClosed) :
    ((cornerLinv k y).ofLp 0) ^ 2 + ((cornerLinv k y).ofLp 1) ^ 2 +
      ((cornerLinv k y).ofLp 2) ^ 2 ≤ 5 / 8 := by
  set a := y.ofLp 0; set b := y.ofLp 1; set c := y.ofLp 2
  have hv : ∀ j : Fin 14, ⟪y, vtx j⟫ = a * (vtx j).ofLp 0 + b * (vtx j).ofLp 1 + c * (vtx j).ofLp 2 :=
    fun j => inner_expand y (vtx j)
  have ha : |a| ≤ 1 / 4 := abs_le.mpr
    ⟨by have t := hy 1; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
     by have t := hy 0; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
  have hb : |b| ≤ 1 / 4 := abs_le.mpr
    ⟨by have t := hy 3; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
     by have t := hy 2; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
  have hc : |c| ≤ 1 / 4 := abs_le.mpr
    ⟨by have t := hy 5; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith,
     by have t := hy 4; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t; linarith⟩
  have hs : |a| + |b| + |c| ≤ 1 / 2 := by
    rcases le_total 0 a with sa | sa <;> rcases le_total 0 b with sb | sb <;>
      rcases le_total 0 c with sc | sc
    · have t := hy 6; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonneg sa, abs_of_nonneg sb, abs_of_nonneg sc]; linarith
    · have t := hy 7; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonneg sa, abs_of_nonneg sb, abs_of_nonpos sc]; linarith
    · have t := hy 8; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonneg sa, abs_of_nonpos sb, abs_of_nonneg sc]; linarith
    · have t := hy 9; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonneg sa, abs_of_nonpos sb, abs_of_nonpos sc]; linarith
    · have t := hy 10; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonpos sa, abs_of_nonneg sb, abs_of_nonneg sc]; linarith
    · have t := hy 11; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonpos sa, abs_of_nonneg sb, abs_of_nonpos sc]; linarith
    · have t := hy 12; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonpos sa, abs_of_nonpos sb, abs_of_nonneg sc]; linarith
    · have t := hy 13; rw [hv] at t; norm_num [vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at t
      rw [abs_of_nonpos sa, abs_of_nonpos sb, abs_of_nonpos sc]; linarith
  have hsq_sum : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 / 8 := by
    rw [← sq_abs a, ← sq_abs b, ← sq_abs c]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have htri_bd : ∀ u v w : ℝ, |u| ≤ 1 / 4 → |v| ≤ 1 / 4 → |w| ≤ 1 / 4 →
      |u| + |v| + |w| ≤ 1 / 2 →
      (1 / 4 : ℝ) * (11 * (u ^ 2 + v ^ 2 + w ^ 2) + 10 * (-u * v + u * w + v * w)) ≤ 1 / 2 := by
    intro u v w hu hv' hw huvw
    have hss : |u| ^ 2 + |v| ^ 2 + |w| ^ 2 ≤ 1 / 8 := by
      nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]
    have p1 : -u * v ≤ |u| * |v| := by rw [← abs_neg u, ← abs_mul]; exact le_abs_self ((-u) * v)
    have p2 : u * w ≤ |u| * |w| := by rw [← abs_mul]; exact le_abs_self (u * w)
    have p3 : v * w ≤ |v| * |w| := by rw [← abs_mul]; exact le_abs_self (v * w)
    have hid : 11 * (u ^ 2 + v ^ 2 + w ^ 2) + 10 * (-u * v + u * w + v * w) ≤
        5 * (|u| + |v| + |w|) ^ 2 + 6 * (|u| ^ 2 + |v| ^ 2 + |w| ^ 2) := by
      have e2 : 5 * (|u| + |v| + |w|) ^ 2 + 6 * (|u| ^ 2 + |v| ^ 2 + |w| ^ 2) =
          11 * (|u| ^ 2 + |v| ^ 2 + |w| ^ 2) + 10 * (|u| * |v| + |u| * |w| + |v| * |w|) := by ring
      rw [e2, sq_abs u, sq_abs v, sq_abs w]; linarith
    nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]
  have hna : |-a| = |a| := abs_neg a
  have hnb : |-b| = |b| := abs_neg b
  have hnc : |-c| = |c| := abs_neg c
  fin_cases k
  · have he : ((cornerLinv 0 y).ofLp 0) ^ 2 + ((cornerLinv 0 y).ofLp 1) ^ 2 + ((cornerLinv 0 y).ofLp 2) ^ 2 =
        1 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 0 y).ofLp 0) ^ 2 + ((cornerLinv 0 y).ofLp 1) ^ 2 + ((cornerLinv 0 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have he : ((cornerLinv 1 y).ofLp 0) ^ 2 + ((cornerLinv 1 y).ofLp 1) ^ 2 + ((cornerLinv 1 y).ofLp 2) ^ 2 =
        1 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 1 y).ofLp 0) ^ 2 + ((cornerLinv 1 y).ofLp 1) ^ 2 + ((cornerLinv 1 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have he : ((cornerLinv 2 y).ofLp 0) ^ 2 + ((cornerLinv 2 y).ofLp 1) ^ 2 + ((cornerLinv 2 y).ofLp 2) ^ 2 =
        2 * a ^ 2 + 2 * b ^ 2 + 1 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 2 y).ofLp 0) ^ 2 + ((cornerLinv 2 y).ofLp 1) ^ 2 + ((cornerLinv 2 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have he : ((cornerLinv 3 y).ofLp 0) ^ 2 + ((cornerLinv 3 y).ofLp 1) ^ 2 + ((cornerLinv 3 y).ofLp 2) ^ 2 =
        2 * a ^ 2 + 2 * b ^ 2 + 1 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 3 y).ofLp 0) ^ 2 + ((cornerLinv 3 y).ofLp 1) ^ 2 + ((cornerLinv 3 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have he : ((cornerLinv 4 y).ofLp 0) ^ 2 + ((cornerLinv 4 y).ofLp 1) ^ 2 + ((cornerLinv 4 y).ofLp 2) ^ 2 =
        2 * a ^ 2 + 1 * b ^ 2 + 2 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 4 y).ofLp 0) ^ 2 + ((cornerLinv 4 y).ofLp 1) ^ 2 + ((cornerLinv 4 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have he : ((cornerLinv 5 y).ofLp 0) ^ 2 + ((cornerLinv 5 y).ofLp 1) ^ 2 + ((cornerLinv 5 y).ofLp 2) ^ 2 =
        2 * a ^ 2 + 1 * b ^ 2 + 2 * c ^ 2 := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 5 y).ofLp 0) ^ 2 + ((cornerLinv 5 y).ofLp 1) ^ 2 + ((cornerLinv 5 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have hbd := htri_bd a b c ha hb hc (by linarith)
    have he : ((cornerLinv 6 y).ofLp 0) ^ 2 + ((cornerLinv 6 y).ofLp 1) ^ 2 + ((cornerLinv 6 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + b ^ 2 + c ^ 2) + 10 * (-a * b + a * c + b * c)) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 6 y).ofLp 0) ^ 2 + ((cornerLinv 6 y).ofLp 1) ^ 2 + ((cornerLinv 6 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a (-b) c ha (hnb.symm ▸ hb) hc (by rw [hnb]; linarith)
    have he : ((cornerLinv 7 y).ofLp 0) ^ 2 + ((cornerLinv 7 y).ofLp 1) ^ 2 + ((cornerLinv 7 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + (-b) ^ 2 + c ^ 2) + 10 * (-a * (-b) + a * c + (-b) * c)) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 7 y).ofLp 0) ^ 2 + ((cornerLinv 7 y).ofLp 1) ^ 2 + ((cornerLinv 7 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a b (-c) ha hb (hnc.symm ▸ hc) (by rw [hnc]; linarith)
    have he : ((cornerLinv 8 y).ofLp 0) ^ 2 + ((cornerLinv 8 y).ofLp 1) ^ 2 + ((cornerLinv 8 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + b ^ 2 + (-c) ^ 2) + 10 * (-a * b + a * (-c) + b * (-c))) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 8 y).ofLp 0) ^ 2 + ((cornerLinv 8 y).ofLp 1) ^ 2 + ((cornerLinv 8 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a (-b) (-c) ha (hnb.symm ▸ hb) (hnc.symm ▸ hc) (by rw [hnb, hnc]; linarith)
    have he : ((cornerLinv 9 y).ofLp 0) ^ 2 + ((cornerLinv 9 y).ofLp 1) ^ 2 + ((cornerLinv 9 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + (-b) ^ 2 + (-c) ^ 2) + 10 * (-a * (-b) + a * (-c) + (-b) * (-c))) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 9 y).ofLp 0) ^ 2 + ((cornerLinv 9 y).ofLp 1) ^ 2 + ((cornerLinv 9 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a (-b) (-c) ha (hnb.symm ▸ hb) (hnc.symm ▸ hc) (by rw [hnb, hnc]; linarith)
    have he : ((cornerLinv 10 y).ofLp 0) ^ 2 + ((cornerLinv 10 y).ofLp 1) ^ 2 + ((cornerLinv 10 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + (-b) ^ 2 + (-c) ^ 2) + 10 * (-a * (-b) + a * (-c) + (-b) * (-c))) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 10 y).ofLp 0) ^ 2 + ((cornerLinv 10 y).ofLp 1) ^ 2 + ((cornerLinv 10 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a b (-c) ha hb (hnc.symm ▸ hc) (by rw [hnc]; linarith)
    have he : ((cornerLinv 11 y).ofLp 0) ^ 2 + ((cornerLinv 11 y).ofLp 1) ^ 2 + ((cornerLinv 11 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + b ^ 2 + (-c) ^ 2) + 10 * (-a * b + a * (-c) + b * (-c))) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 11 y).ofLp 0) ^ 2 + ((cornerLinv 11 y).ofLp 1) ^ 2 + ((cornerLinv 11 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a (-b) c ha (hnb.symm ▸ hb) hc (by rw [hnb]; linarith)
    have he : ((cornerLinv 12 y).ofLp 0) ^ 2 + ((cornerLinv 12 y).ofLp 1) ^ 2 + ((cornerLinv 12 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + (-b) ^ 2 + c ^ 2) + 10 * (-a * (-b) + a * c + (-b) * c)) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 12 y).ofLp 0) ^ 2 + ((cornerLinv 12 y).ofLp 1) ^ 2 + ((cornerLinv 12 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith
  · have hbd := htri_bd a b c ha hb hc (by linarith)
    have he : ((cornerLinv 13 y).ofLp 0) ^ 2 + ((cornerLinv 13 y).ofLp 1) ^ 2 + ((cornerLinv 13 y).ofLp 2) ^ 2 =
        (1 / 4 : ℝ) * (11 * (a ^ 2 + b ^ 2 + c ^ 2) + 10 * (-a * b + a * c + b * c)) := by
      simp only [cornerLinv, smul_apply, ofLp_smul, mat3CLM_apply, inner_expand, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two]; ring
    change ((cornerLinv 13 y).ofLp 0) ^ 2 + ((cornerLinv 13 y).ofLp 1) ^ 2 + ((cornerLinv 13 y).ofLp 2) ^ 2 ≤ 5 / 8
    rw [he]; linarith

lemma corner_disjoint (k₁ k₂ : Fin 14) (hne : k₁ ≠ k₂) {x : Euclid3} (hx : x ∈ rdCell)
    (h1 : ⟪cornerL k₁ (x - vtx k₁), vtx (cubFace k₁)⟫ ≤ 1 / 2)
    (h2 : ⟪cornerL k₂ (x - vtx k₂), vtx (cubFace k₂)⟫ ≤ 1 / 2) : False := by
  have hy1 : cornerL k₁ (x - vtx k₁) ∈ cubPyr k₁ := rdCell_to_pyr k₁ hx h1
  have hy2 : cornerL k₂ (x - vtx k₂) ∈ cubPyr k₂ := rdCell_to_pyr k₂ hx h2
  have hn1 := cornerLinv_norm_sq_le k₁ _ hy1.1
  have hn2 := cornerLinv_norm_sq_le k₂ _ hy2.1
  rw [cornerL_left_inv k₁ (x - vtx k₁)] at hn1
  rw [cornerL_left_inv k₂ (x - vtx k₂)] at hn2
  have hsep := vtx_sep hne
  have htri : ∀ j : Fin 3, ((vtx k₁ - vtx k₂).ofLp j) ^ 2 ≤
      2 * ((x - vtx k₁).ofLp j) ^ 2 + 2 * ((x - vtx k₂).ofLp j) ^ 2 := fun j => by
    simp only [ofLp_sub]; nlinarith [sq_nonneg ((x.ofLp j - (vtx k₁).ofLp j) + (x.ofLp j - (vtx k₂).ofLp j))]
  linarith [htri 0, htri 1, htri 2]

open Classical in
lemma chart_vertex (g₀ : CellIdx) (k₀ : Fin 14) :
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧ Quot.mk rdGluing.glueStep (mkPt g₀ (vtx k₀) (vtx_mem_rdCell k₀)) ∈ U ∧
      IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  let v₀ := vtxOrb g₀ k₀
  have hBcl : IsClosed cubClosed := by
    rw [show cubClosed = ⋂ c : Fin 14, {y : Euclid3 | ⟪y, vtx c⟫ ≤ 1 / 2} by ext y; simp [cubClosed]]
    exact isClosed_iInter fun c =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hB : IsCompact cubClosed := by
    refine Metric.isCompact_of_isClosed_isBounded hBcl
      (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun y hy => ?_⟩)
    have ha : |y.ofLp 0| ≤ 1 / 4 := abs_le.mpr ⟨by
      have := hy 1; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith, by
      have := hy 0; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith⟩
    have hb : |y.ofLp 1| ≤ 1 / 4 := abs_le.mpr ⟨by
      have := hy 3; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith, by
      have := hy 2; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith⟩
    have hc : |y.ofLp 2| ≤ 1 / 4 := abs_le.mpr ⟨by
      have := hy 5; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith, by
      have := hy 4; simp [inner_expand, vtx, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at this; linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have a2' : (y.ofLp 0) ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 0)]
    have b2' : (y.ofLp 1) ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 1)]
    have c2' : (y.ofLp 2) ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.ofLp 2)]
    calc √(∑ j : Fin 3, ‖y.ofLp j‖ ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by
          simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]; linarith)
      _ = 1 := Real.sqrt_one
  have hW : IsOpen cubOpen := by
    rw [show cubOpen = ⋂ c : Fin 14, {y : Euclid3 | ⟪y, vtx c⟫ < 1 / 2} by ext y; simp [cubOpen]]
    exact isOpen_iInter_of_finite fun c =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hWB : cubOpen ⊆ cubClosed := fun y hy c => (hy c).le
  have h0W : (0 : Euclid3) ∈ cubOpen := fun c => by rw [inner_zero_left]; norm_num
  have hcover : ∀ y ∈ cubClosed, ∃ k : Fin 14, y ∈ cubPyr k := fun y hy => by
    rcases Finset.exists_max_image Finset.univ (fun c : Fin 14 => ⟪y, vtx c⟫)
      Finset.univ_nonempty with ⟨c, _, hc⟩
    exact ⟨cubFaceInv c, hy, fun c' => by rw [cubFace_right_inv]; exact hc c' (Finset.mem_univ _)⟩
  let Ψk : Fin 14 → Euclid3 → rdGluing.gluedSpace := fun k y =>
    Quot.mk rdGluing.glueStep ⟨vtxCell v₀ k,
      if h : y ∈ cubPyr k then ⟨vtx k + cornerLinv k y, (pyr_to_rdCell k h).1⟩ else ⟨vtx 0, vtx_mem_rdCell 0⟩⟩
  let Ψ : Euclid3 → rdGluing.gluedSpace := fun y =>
    if h : ∃ k : Fin 14, y ∈ cubPyr k then Ψk (Classical.choose h) y
    else Quot.mk rdGluing.glueStep (mkPt v₀ (vtx 0) (vtx_mem_rdCell 0))
  have hΨ_eq : ∀ (k : Fin 14) {y : Euclid3}, y ∈ cubPyr k → Ψ y = Ψk k y := by
    intro k y hy
    have hex : ∃ j : Fin 14, y ∈ cubPyr j := ⟨k, hy⟩
    dsimp only [Ψ]; rw [dif_pos hex]
    set j := Classical.choose hex
    have hj : y ∈ cubPyr j := Classical.choose_spec hex
    dsimp only [Ψk, mkPt]; rw [dif_pos hj, dif_pos hy]
    exact pyr_overlap_rel v₀ j k hj hy
  have hcont : ContinuousOn Ψ cubClosed := by
    have hclPyr : ∀ k : Fin 14, IsClosed (cubPyr k) := fun k =>
      by
        rw [show cubPyr k = cubClosed ∩ ⋂ c : Fin 14, {y : Euclid3 | ⟪y, vtx c⟫ ≤ ⟪y, vtx (cubFace k)⟫} by
          ext y; simp [cubPyr]]
        exact hBcl.inter (isClosed_iInter fun c =>
          isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    have hcΨk : ∀ k : Fin 14, ContinuousOn Ψ (cubPyr k) := fun k =>
      (continuous_mkPt (vtxCell v₀ k) (fun y => vtx k + cornerLinv k y)
        (continuous_const.add (cornerLinv k).continuous).continuousOn
        (fun y hy => (pyr_to_rdCell k hy).1)).congr fun y hy => hΨ_eq k hy
    rw [continuousOn_iff_isClosed]
    intro K hK
    choose C hC heC using fun k => continuousOn_iff_isClosed.mp (hcΨk k) K hK
    refine ⟨⋃ k : Fin 14, cubPyr k ∩ C k, isClosed_iUnion_of_finite fun k => (hclPyr k).inter (hC k), ?_⟩
    ext y; constructor
    · rintro ⟨hyK, hyB⟩
      rcases hcover y hyB with ⟨k, hyk⟩
      have hk := (Set.ext_iff.mp (heC k) y).mp ⟨hyK, hyk⟩
      exact ⟨mem_iUnion.mpr ⟨k, hyk, hk.1⟩, hyB⟩
    · rintro ⟨hyU, hyB⟩
      rcases mem_iUnion.mp hyU with ⟨k, hyk, hyCk⟩
      exact ⟨((Set.ext_iff.mp (heC k) y).mpr ⟨hyCk, hyk⟩).1, hyB⟩
  -- Complete fiber of Ψ y: closed under glueStep!
  have hfiber : ∀ y ∈ cubClosed, ∀ p : rdGluing.CellPoint,
      Quot.mk rdGluing.glueStep p = Ψ y →
        ∃ (k : Fin 14), y ∈ cubPyr k ∧ p.1 = vtxCell v₀ k ∧ p.2.1 = vtx k + cornerLinv k y := by
    intro y hy p he
    let S : rdGluing.CellPoint → Prop := fun q =>
      ∃ k : Fin 14, y ∈ cubPyr k ∧ q.1 = vtxCell v₀ k ∧ q.2.1 = vtx k + cornerLinv k y
    have hstepS : ∀ a b : rdGluing.CellPoint, S a → rdGluing.glueStep a b → S b := by
      rintro a b ⟨k, hyk, hag, hax⟩ ⟨f, haf, hbg, hbx⟩
      change b.1 = act a.1 f at hbg; change b.2.1 = glueCLM f a.2.1 at hbx
      rw [hax] at haf hbx
      rcases (pyr_to_rdCell k hyk).2 f haf with ⟨i, rfl, hceq⟩
      let k' := fVert f (sigmaSwap i)
      have hyk' : y ∈ cubPyr k' := ⟨hy, fun c => (hyk.2 c).trans hceq.symm.le⟩
      refine ⟨k', hyk', ?_, ?_⟩
      · rw [hbg, hag]
        have ho := vtxOrb_step (vtxCell v₀ (fVert f i)) f i
        rw [vtxOrb_vtxCell] at ho
        exact (ho ▸ vtxCell_vtxOrb (act (vtxCell v₀ (fVert f i)) f) k').symm
      · rw [hbx]
        have hc := cornerL_glue_compat f i (vtx (fVert f i) + cornerLinv (fVert f i) y) haf.2
        simp only [add_sub_cancel_left, cornerL_right_inv] at hc
        have := congrArg (cornerLinv k') hc
        rw [cornerL_left_inv] at this
        rw [← this]; abel
    rcases hcover y hy with ⟨k, hyk⟩
    rw [hΨ_eq k hyk] at he; dsimp only [Ψk, mkPt] at he; rw [dif_pos hyk, quot_eq_iff_rdRel] at he
    have hrel : rdRel ⟨vtxCell v₀ k, ⟨vtx k + cornerLinv k y, (pyr_to_rdCell k hyk).1⟩⟩ p :=
      rdRel_symm he
    have hz0 : S ⟨vtxCell v₀ k, ⟨vtx k + cornerLinv k y, (pyr_to_rdCell k hyk).1⟩⟩ :=
      ⟨k, hyk, rfl, rfl⟩
    rcases hrel with ⟨e1, e2⟩ | ⟨f', hzf, hpg, hpx⟩ | ⟨f₁, f₂, h1, h2, hpg, hpx⟩ |
      ⟨j₁, j₂, hzj, hpj, horb⟩
    · exact ⟨k, hyk, e1.symm, e2.symm⟩
    · exact hstepS _ p hz0 ⟨f', hzf, hpg, hpx⟩
    · exact hstepS _ p (hstepS _ ⟨act (vtxCell v₀ k) f₁, ⟨glueCLM f₁ _, (glueCLM_mapsTo f₁ h1).1⟩⟩
        hz0 ⟨f₁, h1, rfl, rfl⟩) ⟨f₂, h2, hpg, hpx⟩
    · have hkj : k = j₁ := by
        by_contra hne
        have t1 : ⟪cornerL k ((vtx k + cornerLinv k y) - vtx k), vtx (cubFace k)⟫ ≤ 1 / 2 := by
          rw [add_sub_cancel_left, cornerL_right_inv]; exact hyk.1 _
        have t2 : ⟪cornerL j₁ ((vtx k + cornerLinv k y) - vtx j₁), vtx (cubFace j₁)⟫ ≤ 1 / 2 := by
          rw [show vtx k + cornerLinv k y = vtx j₁ from hzj, sub_self, map_zero, inner_zero_left]
          norm_num
        exact corner_disjoint k j₁ hne (pyr_to_rdCell k hyk).1 t1 t2
      subst hkj
      have hy0 : y = 0 := by
        have hcy : cornerLinv k y = 0 :=
          add_left_cancel ((show vtx k + cornerLinv k y = vtx k + 0 by
            simpa only [add_zero] using hzj))
        simpa [cornerL_right_inv] using congrArg (cornerL k) hcy
      have hgp : p.1 = vtxCell v₀ j₂ := by
        have ho' : vtxOrb p.1 j₂ = v₀ := by
          rw [← horb]; exact vtxOrb_vtxCell v₀ k
        exact (vtxCell_vtxOrb p.1 j₂).symm.trans (congrArg (fun u => vtxCell u j₂) ho')
      exact ⟨j₂, hy0 ▸ ⟨hWB h0W, fun c => by simp only [inner_zero_left, le_rfl]⟩,
        hgp, by simp [hy0, hpj]⟩
  refine chart_of_compact_inj hB hW hWB h0W Ψ hcont ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ he
    rcases Quot.exists_rep (Ψ y₁) with ⟨p, hp1⟩
    rcases hfiber y₁ hy₁ p hp1 with ⟨k₁, hyk₁, _, hx1⟩
    rcases hfiber y₂ hy₂ p (hp1.trans he) with ⟨k₂, hyk₂, _, hx2⟩
    have hk : k₁ = k₂ := by
      by_contra hne
      have h1 : ⟪cornerL k₁ (p.2.1 - vtx k₁), vtx (cubFace k₁)⟫ ≤ 1 / 2 := by
        rw [hx1, add_sub_cancel_left, cornerL_right_inv]; exact hyk₁.1 _
      have h2 : ⟪cornerL k₂ (p.2.1 - vtx k₂), vtx (cubFace k₂)⟫ ≤ 1 / 2 := by
        rw [hx2, add_sub_cancel_left, cornerL_right_inv]; exact hyk₂.1 _
      exact corner_disjoint k₁ k₂ hne p.2.2 h1 h2
    subst hk
    have := congrArg (fun z => cornerL k₁ (z - vtx k₁)) (hx1.symm.trans hx2)
    simpa [cornerL_right_inv] using this
  · have h0k : (0 : Euclid3) ∈ cubPyr k₀ :=
      ⟨hWB h0W, fun c => by simp only [inner_zero_left, le_rfl]⟩
    rw [hΨ_eq k₀ h0k]; dsimp only [Ψk, mkPt]; rw [dif_pos h0k]
    have hg : vtxCell v₀ k₀ = g₀ := vtxCell_vtxOrb g₀ k₀
    refine congrArg (Quot.mk rdGluing.glueStep) (Sigma.ext hg (heq_of_eq (Subtype.ext ?_)))
    simp only [map_zero, add_zero]
  · rw [isOpen_sigma_iff]; intro g
    let Uk : Fin 14 → Set Euclid3 := fun k =>
      {x | ⟪cornerL k (x - vtx k), vtx (cubFace k)⟫ < 1 / 2}
    have hUk : ∀ k : Fin 14, IsOpen (Uk k) := fun k =>
      isOpen_lt (((cornerL k).continuous.comp (continuous_id.sub continuous_const)).inner
        continuous_const) continuous_const
    have heq : {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' cubOpen} =
        ⋃ (k : Fin 14) (_ : g = vtxCell v₀ k), Subtype.val ⁻¹' Uk k := by
      ext ⟨x, hxD⟩; simp only [mem_ofPred, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨y, hyW, he⟩
        rcases hfiber y (hWB hyW) ⟨g, ⟨x, hxD⟩⟩ he.symm with ⟨k, _, hg, rfl⟩
        exact ⟨k, hg, by simp only [Uk, mem_ofPred, add_sub_cancel_left, cornerL_right_inv]; exact hyW _⟩
      · rintro ⟨k, rfl, hlt⟩
        set y := cornerL k (x - vtx k)
        have hyk : y ∈ cubPyr k := rdCell_to_pyr k hxD hlt.le
        have hyW : y ∈ cubOpen := fun c => (hyk.2 c).trans_lt hlt
        refine ⟨y, hyW, ?_⟩
        rw [hΨ_eq k hyk]; dsimp only [Ψk, mkPt]; rw [dif_pos hyk]
        congr 2; apply Subtype.ext; dsimp only [y]; rw [cornerL_left_inv]; abel
    change IsOpen {x : rdCell | Quot.mk rdGluing.glueStep ⟨g, x⟩ ∈ Ψ '' cubOpen}
    rw [heq]
    exact isOpen_iUnion fun k => isOpen_iUnion fun _ => (hUk k).preimage continuous_subtype_val

lemma rdGluing_locally_euclidean (p : rdGluing.gluedSpace) :
    ∃ (U : Set rdGluing.gluedSpace) (V : Set Euclid3),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  rcases Quot.exists_rep p with ⟨⟨g, ⟨x, hxD⟩⟩, rfl⟩
  by_cases hany : ∃ f : Fin 12, x ∈ rdFacet f
  · rcases hany with ⟨f, hxf⟩
    by_cases htwo : ∃ f' : Fin 12, f' ≠ f ∧ x ∈ rdFacet f'
    · rcases htwo with ⟨f', hne, hxf'⟩
      rcases rdFacet_inter_side f x hxf f' hxf' hne with ⟨k, rfl⟩ | ⟨i, τ, _, h0, h1, rfl⟩
      · exact chart_vertex g k
      · exact chart_edge_interior g f i h0 h1
    · push Not at htwo
      exact chart_facet_interior g f x hxf fun f' hf' => by_contra fun h => htwo f' h hf'
  · push Not at hany
    exact chart_cell_interior g x fun f =>
      lt_of_le_of_ne (hxD f) fun he => hany f ⟨hxD, he⟩

lemma secondCountable_of_compact_charts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hcharts : ∀ p : X, ∃ (U : Set X) (V : Set Euclid3),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)) :
    SecondCountableTopology X := by
  choose U V hU hpU hV he using hcharts
  rcases isCompact_univ.elim_finite_subcover U hU (fun p _ => mem_iUnion.mpr ⟨p, hpU p⟩)
    with ⟨F, hF⟩
  have hsc : ∀ p : X, SecondCountableTopology (U p) := fun p => by
    rcases he p with ⟨h⟩
    exact h.secondCountableTopology
  let B : X → Set (Set X) := fun p =>
    (fun W : Set (U p) => (Subtype.val : U p → X) '' W) '' TopologicalSpace.countableBasis (U p)
  have hcnt : (⋃ p ∈ F, B p).Countable :=
    F.countable_toSet.biUnion fun p _ => (TopologicalSpace.countable_countableBasis (U p)).image _
  refine ⟨⟨⋃ p ∈ F, B p, hcnt, (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro _ hW
    rcases mem_iUnion₂.mp hW with ⟨p, _, W₀, hW₀, rfl⟩
    exact (hU p).isOpenMap_subtype_val W₀ (TopologicalSpace.isOpen_of_mem_countableBasis hW₀)
  · intro x O hxO hO
    rcases mem_iUnion₂.mp (hF (mem_univ x)) with ⟨p, hpF, hxp⟩
    have hO' : IsOpen ((Subtype.val : U p → X) ⁻¹' O) := hO.preimage continuous_subtype_val
    rcases (TopologicalSpace.isBasis_countableBasis (U p)).exists_subset_of_mem_open
      (show (⟨x, hxp⟩ : U p) ∈ Subtype.val ⁻¹' O from hxO) hO' with ⟨W₀, hW₀, hxW₀, hsub⟩
    refine ⟨Subtype.val '' W₀, mem_iUnion₂.mpr ⟨p, hpF, W₀, hW₀, rfl⟩, ⟨⟨x, hxp⟩, hxW₀, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; exact hsub hz

theorem rdGluing_isTopological : rdGluing.IsTopological := by
  have : CompactSpace rdGluing.CellPoint := compactSpace_cellPoint
  have : CompactSpace rdGluing.gluedSpace :=
    Quot.mk_surjective.compactSpace continuous_quot_mk
  exact ⟨fun p => glueCLM_diffeo p.2, t2Space_rdGlued,
    secondCountable_of_compact_charts rdGluing_locally_euclidean,
    rdGluing_locally_euclidean⟩

/-! ### Section 3: Euclidean angle inequalities for convex quadrilaterals and degree-4 cones -/

lemma inner_eq_norm_norm_cos (u v : Euclid3) :
    ⟪u, v⟫ = ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) := by
  by_cases hu : u = 0
  · simp [hu]
  · by_cases hv : v = 0
    · simp [hv]
    · have hp : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
      rw [InnerProductGeometry.cos_angle, mul_div_cancel₀ _ hp]

lemma strict_angle_triangle {u v w : Euclid3} (hli : LinearIndependent ℝ ![u, v, w]) :
    InnerProductGeometry.angle u w <
      InnerProductGeometry.angle u v + InnerProductGeometry.angle v w := by
  have hu0 : u ≠ 0 := hli.ne_zero 0
  have hv0 : v ≠ 0 := hli.ne_zero 1
  have hw0 : w ≠ 0 := hli.ne_zero 2
  set a := ‖u‖⁻¹ • u; set b := ‖v‖⁻¹ • v; set c := ‖w‖⁻¹ • w
  have ha1 : ‖a‖ = 1 := by simp [a, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  have hb1 : ‖b‖ = 1 := by simp [b, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hc1 : ‖c‖ = 1 := by simp [c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hang_uv : InnerProductGeometry.angle a b = InnerProductGeometry.angle u v := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hu0)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hv0))]
  have hang_vw : InnerProductGeometry.angle b c = InnerProductGeometry.angle v w := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hv0)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw0))]
  have hang_uw : InnerProductGeometry.angle a c = InnerProductGeometry.angle u w := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hu0)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hw0))]
  rw [← hang_uv, ← hang_vw, ← hang_uw]
  set θ₁ := InnerProductGeometry.angle a b
  set θ₂ := InnerProductGeometry.angle b c
  set θ₃ := InnerProductGeometry.angle a c
  have hcos1 : ⟪a, b⟫ = Real.cos θ₁ := by
    simpa [ha1, hb1] using (InnerProductGeometry.cos_angle a b).symm
  have hcos2 : ⟪c, b⟫ = Real.cos θ₂ := by
    rw [real_inner_comm]; simpa [hb1, hc1] using (InnerProductGeometry.cos_angle b c).symm
  have hcos3 : ⟪a, c⟫ = Real.cos θ₃ := by
    simpa [ha1, hc1] using (InnerProductGeometry.cos_angle a c).symm
  set aₚ := a - ⟪a, b⟫ • b
  set cₚ := c - ⟪c, b⟫ • b
  have haₚ_norm : ‖aₚ‖ = Real.sin θ₁ := by
    have hsq : ‖aₚ‖ ^ 2 = Real.sin θ₁ ^ 2 := by
      have h1 : ‖a - Real.cos θ₁ • b‖ ^ 2 =
          ‖a‖ ^ 2 - 2 * ⟪a, Real.cos θ₁ • b⟫ + ‖Real.cos θ₁ • b‖ ^ 2 :=
        norm_sub_sq_real a (Real.cos θ₁ • b)
      rw [ha1, inner_smul_right, hcos1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb1] at h1
      change ‖a - ⟪a, b⟫ • b‖ ^ 2 = Real.sin θ₁ ^ 2
      rw [hcos1]
      linarith [Real.sin_sq_add_cos_sq θ₁]
    have hs0 : 0 ≤ Real.sin θ₁ := InnerProductGeometry.sin_angle_nonneg a b
    nlinarith [norm_nonneg aₚ]
  have hcₚ_norm : ‖cₚ‖ = Real.sin θ₂ := by
    have hsq : ‖cₚ‖ ^ 2 = Real.sin θ₂ ^ 2 := by
      have h1 : ‖c - Real.cos θ₂ • b‖ ^ 2 =
          ‖c‖ ^ 2 - 2 * ⟪c, Real.cos θ₂ • b⟫ + ‖Real.cos θ₂ • b‖ ^ 2 :=
        norm_sub_sq_real c (Real.cos θ₂ • b)
      rw [hc1, inner_smul_right, hcos2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb1] at h1
      change ‖c - ⟪c, b⟫ • b‖ ^ 2 = Real.sin θ₂ ^ 2
      rw [hcos2]
      linarith [Real.sin_sq_add_cos_sq θ₂]
    have hs0 : 0 ≤ Real.sin θ₂ := InnerProductGeometry.sin_angle_nonneg b c
    nlinarith [norm_nonneg cₚ]
  have hinner : ⟪a, c⟫ = Real.cos θ₁ * Real.cos θ₂ + ⟪aₚ, cₚ⟫ := by
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
    have hab0 : ⟪aₚ, b⟫ = 0 := by
      have hsub : ⟪a - ⟪a, b⟫ • b, b⟫ = ⟪a, b⟫ - ⟪⟪a, b⟫ • b, b⟫ :=
        inner_sub_left a (⟪a, b⟫ • b) b
      rw [real_inner_smul_left b b ⟪a, b⟫, hbb, mul_one, sub_self] at hsub; exact hsub
    have hcb0 : ⟪b, cₚ⟫ = 0 := by
      rw [real_inner_comm]
      have hsub : ⟪c - ⟪c, b⟫ • b, b⟫ = ⟪c, b⟫ - ⟪⟪c, b⟫ • b, b⟫ :=
        inner_sub_left c (⟪c, b⟫ • b) b
      rw [real_inner_smul_left b b ⟪c, b⟫, hbb, mul_one, sub_self] at hsub; exact hsub
    have ha_eq : a = ⟪a, b⟫ • b + aₚ := by simp [aₚ]
    have hc_eq : c = ⟪c, b⟫ • b + cₚ := by simp [cₚ]
    conv_lhs => rw [ha_eq, hc_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hab0, hcb0, hbb, hcos1, hcos2]; ring
  have hstrict : -‖aₚ‖ * ‖cₚ‖ < ⟪aₚ, cₚ⟫ := by
    have hcs : -‖aₚ‖ * ‖cₚ‖ ≤ ⟪aₚ, cₚ⟫ := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm aₚ cₚ); linarith
    refine lt_of_le_of_ne hcs fun heq => ?_
    have hsum_sq : ‖‖cₚ‖ • aₚ + ‖aₚ‖ • cₚ‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg (norm_nonneg cₚ), Real.norm_of_nonneg (norm_nonneg aₚ)]
      simp only [conj_trivial]; rw [← heq]; ring
    have hsum : ‖cₚ‖ • aₚ + ‖aₚ‖ • cₚ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)
    have hdep := Fintype.linearIndependent_iff.mp hli
    by_cases hc0 : ‖cₚ‖ = 0
    · have : cₚ = 0 := norm_eq_zero.mp hc0
      have hlin : (0 : ℝ) • u + (-⟪c, b⟫ * ‖v‖⁻¹) • v + ‖w‖⁻¹ • w = 0 := by
        have : c - ⟪c, b⟫ • b = 0 := this
        simp only [b, c, smul_smul] at this
        convert this using 1; module
      have hw' := hdep ![0, -⟪c, b⟫ * ‖v‖⁻¹, ‖w‖⁻¹]
        (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 2
      exact (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) hw'
    · have hlin : (‖cₚ‖ * ‖u‖⁻¹) • u +
          (-(‖cₚ‖ * ⟪a, b⟫ + ‖aₚ‖ * ⟪c, b⟫) * ‖v‖⁻¹) • v +
          (‖aₚ‖ * ‖w‖⁻¹) • w = 0 := by
        rw [← hsum]; dsimp only [aₚ, cₚ, a, b, c]
        simp only [smul_sub, smul_smul]; module
      have hu' := hdep ![‖cₚ‖ * ‖u‖⁻¹, -(‖cₚ‖ * ⟪a, b⟫ + ‖aₚ‖ * ⟪c, b⟫) * ‖v‖⁻¹,
        ‖aₚ‖ * ‖w‖⁻¹] (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 0
      exact mul_ne_zero hc0 (inv_ne_zero (norm_ne_zero_iff.mpr hu0)) hu'
  have hcos_gt : Real.cos (θ₁ + θ₂) < Real.cos θ₃ := by
    rw [Real.cos_add, ← hcos3, hinner, ← haₚ_norm, ← hcₚ_norm]; linarith
  rcases lt_or_ge Real.pi (θ₁ + θ₂) with hpi | hpi
  · exact (InnerProductGeometry.angle_le_pi a c).trans_lt hpi
  · by_contra hge
    push Not at hge
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨add_nonneg (InnerProductGeometry.angle_nonneg a b) (InnerProductGeometry.angle_nonneg b c), hpi⟩
      ⟨InnerProductGeometry.angle_nonneg a c, InnerProductGeometry.angle_le_pi a c⟩ hge
    linarith

lemma angle_add_of_crossing {p₀ p₁ p₂ p₃ : Euclid3} {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcross : (1 - α) • p₀ + α • p₂ = (1 - β) • p₁ + β • p₃)
    (hncol : ¬ ∃ r : ℝ, p₁ - p₀ = r • (p₂ - p₀)) :
    InnerProductGeometry.angle (p₁ - p₀) (p₃ - p₀) =
      InnerProductGeometry.angle (p₁ - p₀) (p₂ - p₀) +
      InnerProductGeometry.angle (p₂ - p₀) (p₃ - p₀) := by
  set u := p₁ - p₀; set v := p₂ - p₀; set w := p₃ - p₀
  have hrel : (1 - β) • u + β • w = α • v := by
    calc (1 - β) • (p₁ - p₀) + β • (p₃ - p₀)
        = ((1 - β) • p₁ + β • p₃) - p₀ := by module
      _ = ((1 - α) • p₀ + α • p₂) - p₀ := by rw [hcross]
      _ = α • (p₂ - p₀) := by module
  have hu0 : u ≠ 0 := fun h => hncol ⟨0, by simp [u, h]⟩
  have hb1 : 0 < 1 - β := by linarith
  have hw0 : w ≠ 0 := fun h => by
    rw [h, smul_zero, add_zero] at hrel
    exact hncol ⟨α / (1 - β), by
      have := congrArg ((1 - β)⁻¹ • ·) hrel
      simpa [smul_smul, inv_mul_cancel₀ hb1.ne', div_eq_inv_mul] using this⟩
  by_cases hv : v = 0
  · rw [hv, smul_zero] at hrel
    have hw_eq : w = (-((1 - β) / β)) • u := by
      have := congrArg (β⁻¹ • ·) (eq_neg_of_add_eq_zero_right hrel)
      simpa [smul_smul, inv_mul_cancel₀ hβ0.ne', div_eq_mul_inv, mul_comm] using this
    rw [hv, hw_eq, InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_left,
      InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_neg_of_pos (div_pos hb1 hβ0)),
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hu0]
    ring
  · set b := ‖v‖⁻¹ • v
    have hb_norm : ‖b‖ = 1 := by simp [b, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    set uₚ := u - ⟪u, b⟫ • b
    set wₚ := w - ⟪w, b⟫ • b
    have huₚ0 : uₚ ≠ 0 := fun h => hncol ⟨⟪u, b⟫ * ‖v‖⁻¹, by
      simpa [uₚ, b, smul_smul] using sub_eq_zero.mp h⟩
    have hrel_perp : (1 - β) • uₚ + β • wₚ = 0 := by
      have hvb : v = ‖v‖ • b := by
        simp [b, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
      have hav : α • v = (α * ‖v‖) • b := by conv_lhs => rw [hvb]; rw [smul_smul]
      have hip : ⟪(1 - β) • u + β • w, b⟫ = α * ‖v‖ := by
        rw [hrel, hav, inner_smul_left, conj_trivial, hbb, mul_one]
      simp only [inner_add_left, inner_smul_left, conj_trivial] at hip
      simp only [uₚ, wₚ, smul_sub, smul_smul]
      calc (1 - β) • u - ((1 - β) * ⟪u, b⟫) • b + (β • w - (β * ⟪w, b⟫) • b)
          = ((1 - β) • u + β • w) - ((1 - β) * ⟪u, b⟫ + β * ⟪w, b⟫) • b := by module
        _ = (α * ‖v‖) • b - (α * ‖v‖) • b := by rw [hrel, hip, hav]
        _ = 0 := sub_self _
    have hwₚ : wₚ = (-((1 - β) / β)) • uₚ := by
      have := congrArg (β⁻¹ • ·) (eq_neg_of_add_eq_zero_right hrel_perp)
      simpa [smul_smul, inv_mul_cancel₀ hβ0.ne', div_eq_mul_inv, mul_comm] using this
    set θ₁ := InnerProductGeometry.angle u v
    set θ₂ := InnerProductGeometry.angle v w
    set θ₃ := InnerProductGeometry.angle u w
    have hθ1b : θ₁ = InnerProductGeometry.angle u b :=
      (InnerProductGeometry.angle_smul_right_of_pos u v (inv_pos.mpr (norm_pos_iff.mpr hv))).symm
    have hθ2b : θ₂ = InnerProductGeometry.angle b w :=
      (InnerProductGeometry.angle_smul_left_of_pos v w (inv_pos.mpr (norm_pos_iff.mpr hv))).symm
    have hub : ⟪u, b⟫ = ‖u‖ * Real.cos θ₁ := by
      rw [hθ1b]
      simpa [hb_norm] using inner_eq_norm_norm_cos u b
    have hwb : ⟪w, b⟫ = ‖w‖ * Real.cos θ₂ := by
      rw [hθ2b, real_inner_comm]
      simpa [hb_norm] using inner_eq_norm_norm_cos b w
    have huₚn : ‖uₚ‖ = ‖u‖ * Real.sin θ₁ := by
      have hsq : ‖uₚ‖ ^ 2 = (‖u‖ * Real.sin θ₁) ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hb_norm, hub]; nlinarith [Real.sin_sq_add_cos_sq θ₁, sq_nonneg ‖u‖]
      have h0 : 0 ≤ ‖u‖ * Real.sin θ₁ :=
        mul_nonneg (norm_nonneg u) (InnerProductGeometry.sin_angle_nonneg u v)
      nlinarith [norm_nonneg uₚ]
    have hwₚn : ‖wₚ‖ = ‖w‖ * Real.sin θ₂ := by
      have hsq : ‖wₚ‖ ^ 2 = (‖w‖ * Real.sin θ₂) ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hb_norm, hwb]; nlinarith [Real.sin_sq_add_cos_sq θ₂, sq_nonneg ‖w‖]
      have h0 : 0 ≤ ‖w‖ * Real.sin θ₂ :=
        mul_nonneg (norm_nonneg w) (InnerProductGeometry.sin_angle_nonneg v w)
      nlinarith [norm_nonneg wₚ]
    have hup_wp : ⟪uₚ, wₚ⟫ = -‖uₚ‖ * ‖wₚ‖ := by
      have hk : 0 < (1 - β) / β := div_pos hb1 hβ0
      have hwn : ‖wₚ‖ = ((1 - β) / β) * ‖uₚ‖ := by
        rw [hwₚ, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hb1 hβ0)]
      rw [hwn]; rw [hwₚ, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hcos_eq : Real.cos θ₃ = Real.cos (θ₁ + θ₂) := by
      have huw : ⟪u, w⟫ = ⟪u, b⟫ * ⟪w, b⟫ + ⟪uₚ, wₚ⟫ := by
        have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
        have hub0 : ⟪uₚ, b⟫ = 0 := by
          have hsub : ⟪u - ⟪u, b⟫ • b, b⟫ = ⟪u, b⟫ - ⟪⟪u, b⟫ • b, b⟫ :=
            inner_sub_left u (⟪u, b⟫ • b) b
          rw [real_inner_smul_left b b ⟪u, b⟫, hbb, mul_one, sub_self] at hsub; exact hsub
        have hwb0 : ⟪wₚ, b⟫ = 0 := by
          have hsub : ⟪w - ⟪w, b⟫ • b, b⟫ = ⟪w, b⟫ - ⟪⟪w, b⟫ • b, b⟫ :=
            inner_sub_left w (⟪w, b⟫ • b) b
          rw [real_inner_smul_left b b ⟪w, b⟫, hbb, mul_one, sub_self] at hsub; exact hsub
        have t1 : ⟪⟪u, b⟫ • b, ⟪w, b⟫ • b⟫ = ⟪u, b⟫ * ⟪w, b⟫ := by
          rw [real_inner_smul_left b (⟪w, b⟫ • b) ⟪u, b⟫,
            real_inner_smul_right b b ⟪w, b⟫, hbb, mul_one]
        have t2 : ⟪⟪u, b⟫ • b, wₚ⟫ = 0 := by
          rw [real_inner_smul_left b wₚ ⟪u, b⟫, real_inner_comm wₚ b, hwb0, mul_zero]
        have t3 : ⟪uₚ, ⟪w, b⟫ • b⟫ = 0 := by
          rw [real_inner_smul_right uₚ b ⟪w, b⟫, hub0, mul_zero]
        calc ⟪u, w⟫ = ⟪⟪u, b⟫ • b + uₚ, ⟪w, b⟫ • b + wₚ⟫ := by
              rw [show ⟪u, b⟫ • b + uₚ = u by simp [uₚ], show ⟪w, b⟫ • b + wₚ = w by simp [wₚ]]
          _ = (⟪⟪u, b⟫ • b, ⟪w, b⟫ • b⟫ + ⟪⟪u, b⟫ • b, wₚ⟫) +
              (⟪uₚ, ⟪w, b⟫ • b⟫ + ⟪uₚ, wₚ⟫) := by
              rw [inner_add_left, inner_add_right, inner_add_right]
          _ = ⟪u, b⟫ * ⟪w, b⟫ + ⟪uₚ, wₚ⟫ := by rw [t1, t2, t3]; ring
      have huw2 := inner_eq_norm_norm_cos u w
      rw [huw, hup_wp, huₚn, hwₚn, hub, hwb] at huw2
      have hprod : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0)
      rw [Real.cos_add]
      nlinarith
    have hsin_pos : 0 < Real.sin (θ₁ + θ₂) := by
      have h1 : (1 - β) * (‖u‖ * Real.sin θ₁) = β * (‖w‖ * Real.sin θ₂) := by
        rw [← huₚn, ← hwₚn, hwₚ, norm_smul, Real.norm_eq_abs,
          abs_of_neg (neg_neg_of_pos (div_pos hb1 hβ0))]
        field_simp
      have h2 : (1 - β) * (‖u‖ * Real.cos θ₁) + β * (‖w‖ * Real.cos θ₂) = α * ‖v‖ := by
        rw [← hub, ← hwb]
        have := congrArg (fun z => ⟪z, b⟫) hrel
        simp only [inner_add_left, inner_smul_left, conj_trivial] at this
        rw [this, show ⟪v, b⟫ = ‖v‖ by
          dsimp only [b]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
          have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
          field_simp]
      have hs1 : 0 < Real.sin θ₁ := by
        have := norm_pos_iff.mpr huₚ0; rw [huₚn] at this
        exact pos_of_mul_pos_right this (norm_nonneg u)
      have hs2 : 0 < Real.sin θ₂ := by
        have : 0 < β * (‖w‖ * Real.sin θ₂) := by rw [← h1]; positivity
        exact pos_of_mul_pos_right (pos_of_mul_pos_right this hβ0.le) (norm_nonneg w)
      have h3 : (1 - β) * ‖u‖ * Real.sin (θ₁ + θ₂) = α * ‖v‖ * Real.sin θ₂ := by
        rw [Real.sin_add]
        calc (1 - β) * ‖u‖ * (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂)
            = ((1 - β) * (‖u‖ * Real.sin θ₁)) * Real.cos θ₂ +
              (1 - β) * (‖u‖ * Real.cos θ₁) * Real.sin θ₂ := by ring
          _ = (β * (‖w‖ * Real.sin θ₂)) * Real.cos θ₂ +
              (1 - β) * (‖u‖ * Real.cos θ₁) * Real.sin θ₂ := by rw [h1]
          _ = ((1 - β) * (‖u‖ * Real.cos θ₁) + β * (‖w‖ * Real.cos θ₂)) * Real.sin θ₂ := by ring
          _ = α * ‖v‖ * Real.sin θ₂ := by rw [h2]
      have hrhs : 0 < α * ‖v‖ * Real.sin θ₂ := mul_pos (mul_pos hα0 (norm_pos_iff.mpr hv)) hs2
      rw [← h3] at hrhs
      exact pos_of_mul_pos_right hrhs (mul_nonneg hb1.le (norm_nonneg u))
    have hsum_le : θ₁ + θ₂ ≤ Real.pi := by
      by_contra hgt
      have h2pi : θ₁ + θ₂ ≤ 2 * Real.pi := by
        linarith [InnerProductGeometry.angle_le_pi u v, InnerProductGeometry.angle_le_pi v w]
      have : Real.sin (θ₁ + θ₂) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ₁ + θ₂ - Real.pi)
          (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg u w, InnerProductGeometry.angle_le_pi u w⟩
      ⟨add_nonneg (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_nonneg v w),
        hsum_le⟩ hcos_eq

lemma triangle_angles_sum {a b c : Euclid3} (hab : a ≠ b) (_hbc : b ≠ c) (_hca : c ≠ a) :
    InnerProductGeometry.angle (b - a) (c - a) +
    InnerProductGeometry.angle (a - b) (c - b) +
    InnerProductGeometry.angle (a - c) (b - c) = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := a) (p₂ := b) c hab.symm
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at h
  rw [InnerProductGeometry.angle_comm (b - c) (a - c), InnerProductGeometry.angle_comm (c - a) (b - a)] at h
  linarith

lemma planar_quad_crossing (p : Fin 4 → Euclid3)
    (hrank : Module.finrank ℝ (affineSpan ℝ (range p)).direction ≤ 2)
    (hext : ∀ k : Fin 4, p k ∉ convexHull ℝ {p j | j ≠ k})
    (hdisj02 : Disjoint (segment ℝ (p 0) (p 1)) (segment ℝ (p 2) (p 3)))
    (hdisj13 : Disjoint (segment ℝ (p 1) (p 2)) (segment ℝ (p 3) (p 0))) :
    ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      (1 - α) • p 0 + α • p 2 = (1 - β) • p 1 + β • p 3 ∧
      (¬ ∃ r : ℝ, p 1 - p 0 = r • (p 2 - p 0)) ∧
      (¬ ∃ r : ℝ, p 1 - p 2 = r • (p 0 - p 2)) := by
  -- p 1 - p 0, p 2 - p 0, p 3 - p 0 live in a <= 2-dimensional subspace, so are linearly dependent
  set W := (affineSpan ℝ (range p)).direction
  have hmemW : ∀ k : Fin 4, p k - p 0 ∈ W := fun k => by
    change p k - p 0 ∈ (affineSpan ℝ (range p)).direction; rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (mem_range_self k) (mem_range_self 0)
  have hnot_li : ¬ LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0, p 3 - p 0] := by
    intro hli
    let g : Fin 3 → W := fun j =>
      ⟨![p 1 - p 0, p 2 - p 0, p 3 - p 0] j, by fin_cases j <;> exact hmemW _⟩
    have hgli : LinearIndependent ℝ g :=
      LinearIndependent.of_comp W.subtype (by convert hli; ext j; rfl)
    have h3 : 3 ≤ Module.finrank ℝ W := by simpa using hgli.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨c, hc, j₀, hcj₀⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  let μ : Fin 4 → ℝ := ![-(c 0 + c 1 + c 2), c 0, c 1, c 2]
  have hμsum : μ 0 + μ 1 + μ 2 + μ 3 = 0 := by simp [μ]; ring
  have hμp : μ 0 • p 0 + μ 1 • p 1 + μ 2 • p 2 + μ 3 • p 3 = 0 := by
    simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hc]; module
  have hμ_ne : ∃ k : Fin 4, μ k ≠ 0 := by
    fin_cases j₀
    · exact ⟨1, hcj₀⟩
    · exact ⟨2, hcj₀⟩
    · exact ⟨3, hcj₀⟩
  -- Cannot have 3 nonneg (and 1 neg) or 3 nonpos (and 1 pos), by hext!
  have hno_one : ∀ k : Fin 4, ¬ (0 < μ k ∧ ∀ j : Fin 4, j ≠ k → μ j ≤ 0) := by
    rintro k ⟨hk, hj⟩
    apply hext k
    have hmem : ∀ j : Fin 4, j ≠ k → p j ∈ convexHull ℝ {p i | i ≠ k} :=
      fun j hjk => subset_convexHull ℝ _ ⟨j, hjk, rfl⟩
    let S : Finset (Fin 4) := Finset.univ.erase k
    have hw0 : ∀ j ∈ S, 0 ≤ (-μ j) / μ k := fun j hjS =>
      div_nonneg (neg_nonneg.mpr (hj j (Finset.ne_of_mem_erase hjS))) hk.le
    have hw1 : ∑ j ∈ S, (-μ j) / μ k = 1 := by
      rw [← Finset.sum_div, div_eq_iff hk.ne', one_mul]
      have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k)
      have hs0 : ∑ j : Fin 4, μ j = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hμsum
      have hn : ∑ j ∈ S, -μ j = -∑ j ∈ S, μ j := by rw [Finset.sum_neg_distrib]
      linarith
    have hpk : p k = ∑ j ∈ S, ((-μ j) / μ k) • p j := by
      have hmul : μ k • (p k - ∑ j ∈ S, ((-μ j) / μ k) • p j) = 0 := by
        rw [smul_sub, Finset.smul_sum]
        have hsimp : ∑ j ∈ S, μ k • (((-μ j) / μ k) • p j) = ∑ j ∈ S, (-μ j) • p j :=
          Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_div_cancel₀ _ hk.ne']
        rw [hsimp]
        have hsplit : μ k • p k + ∑ j ∈ S, μ j • p j = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => μ j • p j) (Finset.mem_univ k)]
          simpa [Fin.sum_univ_four, add_assoc] using hμp
        have hneg : ∑ j ∈ S, (-μ j) • p j = -∑ j ∈ S, μ j • p j := by
          simp [neg_smul, Finset.sum_neg_distrib]
        rw [hneg, sub_neg_eq_add, hsplit]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hk.ne')
    rw [hpk]
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun j hjS => hmem j (Finset.ne_of_mem_erase hjS)
  have hno_one_neg : ∀ k : Fin 4, ¬ (μ k < 0 ∧ ∀ j : Fin 4, j ≠ k → 0 ≤ μ j) := by
    rintro k ⟨hk, hj⟩
    -- Replace μ by -μ
    apply hext k
    let S : Finset (Fin 4) := Finset.univ.erase k
    have hnk : 0 < -μ k := neg_pos.mpr hk
    have hw0 : ∀ j ∈ S, 0 ≤ μ j / (-μ k) := fun j hjS =>
      div_nonneg (hj j (Finset.ne_of_mem_erase hjS)) hnk.le
    have hw1 : ∑ j ∈ S, μ j / (-μ k) = 1 := by
      rw [← Finset.sum_div, div_eq_iff hnk.ne', one_mul]
      have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k)
      have hs0 : ∑ j : Fin 4, μ j = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hμsum
      linarith
    have hpk : p k = ∑ j ∈ S, (μ j / (-μ k)) • p j := by
      have hmul : (-μ k) • (p k - ∑ j ∈ S, (μ j / (-μ k)) • p j) = 0 := by
        rw [smul_sub, Finset.smul_sum]
        have hsimp : ∑ j ∈ S, (-μ k) • ((μ j / (-μ k)) • p j) = ∑ j ∈ S, μ j • p j :=
          Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_div_cancel₀ _ hnk.ne']
        rw [hsimp]
        have hsplit : μ k • p k + ∑ j ∈ S, μ j • p j = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => μ j • p j) (Finset.mem_univ k)]
          simpa [Fin.sum_univ_four, add_assoc] using hμp
        rw [neg_smul, neg_sub_left, add_comm, hsplit, neg_zero]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hnk.ne')
    rw [hpk]
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun j hjS =>
      subset_convexHull ℝ _ ⟨j, Finset.ne_of_mem_erase hjS, rfl⟩
  -- Cannot separate (0, 1) from (2, 3) by hdisj02, nor (1, 2) from (3, 0) by hdisj13!
  have hno_sep : ∀ a b c d : Fin 4,
      μ a • p a + μ b • p b + μ c • p c + μ d • p d = 0 →
      μ a + μ b + μ c + μ d = 0 →
      Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)) →
      ¬ (0 ≤ μ a ∧ 0 ≤ μ b ∧ 0 < μ a + μ b ∧ μ c ≤ 0 ∧ μ d ≤ 0) := by
    rintro a b c d hp hs hdisj ⟨ha, hb, hab, hc', hd'⟩
    have hcd : μ a + μ b = (-μ c) + (-μ d) := by linarith
    set s := μ a + μ b
    have h1 : (μ a / s) • p a + (μ b / s) • p b ∈ segment ℝ (p a) (p b) :=
      ⟨μ a / s, μ b / s, div_nonneg ha hab.le, div_nonneg hb hab.le,
        by rw [← add_div, div_self hab.ne'], rfl⟩
    have h2 : ((-μ c) / s) • p c + ((-μ d) / s) • p d ∈ segment ℝ (p c) (p d) :=
      ⟨(-μ c) / s, (-μ d) / s, div_nonneg (neg_nonneg.mpr hc') hab.le,
        div_nonneg (neg_nonneg.mpr hd') hab.le,
        by rw [← add_div, ← hcd, div_self hab.ne'], rfl⟩
    have heq : (μ a / s) • p a + (μ b / s) • p b = ((-μ c) / s) • p c + ((-μ d) / s) • p d := by
      have hmul : s • (((μ a / s) • p a + (μ b / s) • p b) -
          (((-μ c) / s) • p c + ((-μ d) / s) • p d)) = 0 := by
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hab.ne']
        rw [← hp]; module
      exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hab.ne')
    exact disjoint_left.mp hdisj h1 (heq ▸ h2)
  -- Hence (μ 0 > 0 ∧ μ 2 > 0 ∧ μ 1 < 0 ∧ μ 3 < 0) or the opposite signs!
  have halt : (0 < μ 0 ∧ μ 1 < 0 ∧ 0 < μ 2 ∧ μ 3 < 0) ∨
      (μ 0 < 0 ∧ 0 < μ 1 ∧ μ 2 < 0 ∧ 0 < μ 3) := by
    have o0 : ∀ h : 0 < μ 0 ∧ μ 1 ≤ 0 ∧ μ 2 ≤ 0 ∧ μ 3 ≤ 0, False := fun h =>
      hno_one 0 ⟨h.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2⟩
    have o1 : ∀ h : μ 0 ≤ 0 ∧ 0 < μ 1 ∧ μ 2 ≤ 0 ∧ μ 3 ≤ 0, False := fun h =>
      hno_one 1 ⟨h.2.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.2.1 | exact h.2.2.2⟩
    have o2 : ∀ h : μ 0 ≤ 0 ∧ μ 1 ≤ 0 ∧ 0 < μ 2 ∧ μ 3 ≤ 0, False := fun h =>
      hno_one 2 ⟨h.2.2.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.1 | exact h.2.2.2⟩
    have o3 : ∀ h : μ 0 ≤ 0 ∧ μ 1 ≤ 0 ∧ μ 2 ≤ 0 ∧ 0 < μ 3, False := fun h =>
      hno_one 3 ⟨h.2.2.2, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.1 | exact h.2.2.1⟩
    have n0 : ∀ h : μ 0 < 0 ∧ 0 ≤ μ 1 ∧ 0 ≤ μ 2 ∧ 0 ≤ μ 3, False := fun h =>
      hno_one_neg 0 ⟨h.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2⟩
    have n1 : ∀ h : 0 ≤ μ 0 ∧ μ 1 < 0 ∧ 0 ≤ μ 2 ∧ 0 ≤ μ 3, False := fun h =>
      hno_one_neg 1 ⟨h.2.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.2.1 | exact h.2.2.2⟩
    have n2 : ∀ h : 0 ≤ μ 0 ∧ 0 ≤ μ 1 ∧ μ 2 < 0 ∧ 0 ≤ μ 3, False := fun h =>
      hno_one_neg 2 ⟨h.2.2.1, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.1 | exact h.2.2.2⟩
    have n3 : ∀ h : 0 ≤ μ 0 ∧ 0 ≤ μ 1 ∧ 0 ≤ μ 2 ∧ μ 3 < 0, False := fun h =>
      hno_one_neg 3 ⟨h.2.2.2, fun j hj => by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2.1 | exact h.2.2.1⟩
    have s01 := hno_sep 0 1 2 3 hμp hμsum hdisj02
    have s23 := hno_sep 2 3 0 1 (by rw [← hμp]; module) (by linarith) hdisj02.symm
    have s12 := hno_sep 1 2 3 0 (by rw [← hμp]; module) (by linarith) hdisj13
    have s30 := hno_sep 3 0 1 2 (by rw [← hμp]; module) (by linarith) hdisj13.symm
    by_cases a0 : 0 ≤ μ 0 <;> by_cases a1 : 0 ≤ μ 1 <;>
      by_cases a2 : 0 ≤ μ 2 <;> by_cases a3 : 0 ≤ μ 3
    · exfalso
      rcases hμ_ne with ⟨k, hk⟩
      fin_cases k
      · exact hk (show μ 0 = 0 by linarith)
      · exact hk (show μ 1 = 0 by linarith)
      · exact hk (show μ 2 = 0 by linarith)
      · exact hk (show μ 3 = 0 by linarith)
    · exfalso; exact n3 ⟨a0, a1, a2, by linarith⟩
    · exfalso; exact n2 ⟨a0, a1, by linarith, a3⟩
    · exfalso; exact s01 ⟨a0, a1, by linarith, by linarith, by linarith⟩
    · exfalso; exact n1 ⟨a0, by linarith, a2, a3⟩
    · refine Or.inl ⟨lt_of_le_of_ne a0 fun e => ?_, by linarith,
        lt_of_le_of_ne a2 fun e => ?_, by linarith⟩
      · exact o2 ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact o0 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; exact s30 ⟨a3, a0, by linarith, by linarith, by linarith⟩
    · exfalso; exact o0 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; exact n0 ⟨by linarith, a1, a2, a3⟩
    · exfalso; exact s12 ⟨a1, a2, by linarith, by linarith, by linarith⟩
    · refine Or.inr ⟨by linarith, lt_of_le_of_ne a1 fun e => ?_,
        by linarith, lt_of_le_of_ne a3 fun e => ?_⟩
      · exact o3 ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact o1 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; exact o1 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; exact s23 ⟨a2, a3, by linarith, by linarith, by linarith⟩
    · exfalso; exact o2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; exact o3 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; linarith
  have hncol : ∀ (a b c : Fin 4), a ≠ b → b ≠ c → c ≠ a →
      ¬ ∃ r : ℝ, p b - p a = r • (p c - p a) := by
    rintro a b c hab hbc hca ⟨r, hr⟩
    have hmem_seg : ∀ (x y z : Fin 4) {t : ℝ}, x ≠ y → x ≠ z → 0 ≤ t → t ≤ 1 →
        p x = (1 - t) • p y + t • p z → False := by
      intro x y z t hxy hxz ht0 ht1 he
      apply hext x; rw [he]
      have hyS : p y ∈ {p j | j ≠ x} := ⟨y, hxy.symm, rfl⟩
      have hzS : p z ∈ {p j | j ≠ x} := ⟨z, hxz.symm, rfl⟩
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hyS)
        (subset_convexHull ℝ _ hzS) (by linarith) ht0 (by ring)
    rcases le_or_gt r 0 with hr0 | hr0
    · have ht0 : 0 ≤ -r / (1 - r) := div_nonneg (neg_nonneg.mpr hr0) (by linarith)
      have ht1 : -r / (1 - r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine hmem_seg a b c hab hca.symm ht0 ht1 ?_
      have hne : (1 - r) ≠ 0 := by linarith
      have : (1 - r) • (p a - ((1 - -r / (1 - r)) • p b + (-r / (1 - r)) • p c)) = 0 := by
        have h1 : (1 - r) * (1 - -r / (1 - r)) = 1 := by field_simp; ring
        have h2 : (1 - r) * (-r / (1 - r)) = -r := by field_simp
        simp only [smul_sub, smul_add, smul_smul, h1, h2]
        calc (1 - r) • p a - ((1 : ℝ) • p b + (-r) • p c)
            = -(p b - p a - r • (p c - p a)) := by module
          _ = 0 := by rw [hr, sub_self, neg_zero]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left hne)
    · rcases le_or_gt r 1 with hr1 | hr1
      · exact hmem_seg b a c hab.symm hbc hr0.le hr1 (by
          calc p b = p a + (p b - p a) := by abel
            _ = (1 - r) • p a + r • p c := by rw [hr]; module)
      · have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
        have hrinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
        exact hmem_seg c a b hca hbc.symm hrinv0 hrinv1 (by
          have := congrArg (r⁻¹ • ·) hr
          rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at this
          calc p c = p a + (p c - p a) := by abel
            _ = (1 - r⁻¹) • p a + r⁻¹ • p b := by rw [← this]; module)
  have hmk : ∀ (ν : Fin 4 → ℝ), 0 < ν 0 → ν 1 < 0 → 0 < ν 2 → ν 3 < 0 →
      ν 0 + ν 1 + ν 2 + ν 3 = 0 →
      ν 0 • p 0 + ν 1 • p 1 + ν 2 • p 2 + ν 3 • p 3 = 0 →
      ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        (1 - α) • p 0 + α • p 2 = (1 - β) • p 1 + β • p 3 := by
    intro ν h0 h1 h2 h3 hs hp
    set s := ν 0 + ν 2
    have hs0 : 0 < s := by linarith
    have hs' : (-ν 1) + (-ν 3) = s := by linarith
    refine ⟨ν 2 / s, (-ν 3) / s, div_pos h2 hs0, (div_lt_one hs0).mpr (by linarith),
      div_pos (neg_pos.mpr h3) hs0, (div_lt_one hs0).mpr (by linarith), ?_⟩
    have h1a : 1 - ν 2 / s = ν 0 / s := by field_simp [hs0.ne']; dsimp [s]; ring
    have h1b : 1 - (-ν 3) / s = (-ν 1) / s := by field_simp [hs0.ne']; linarith
    rw [h1a, h1b]
    have hmul : s • (((ν 0 / s) • p 0 + (ν 2 / s) • p 2) -
        (((-ν 1) / s) • p 1 + ((-ν 3) / s) • p 3)) = 0 := by
      simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hs0.ne']
      rw [← hp]; module
    exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hs0.ne')
  rcases (match halt with
    | Or.inl ⟨a0, a1, a2, a3⟩ => hmk μ a0 a1 a2 a3 hμsum hμp
    | Or.inr ⟨a0, a1, a2, a3⟩ => hmk (fun k => -μ k) (neg_pos.mpr a0) (neg_lt_zero.mpr a1)
        (neg_pos.mpr a2) (neg_lt_zero.mpr a3) (by linarith)
        (by simp only [neg_smul]; rw [show -(μ 0 • p 0) + -(μ 1 • p 1) + -(μ 2 • p 2) +
          -(μ 3 • p 3) = -(μ 0 • p 0 + μ 1 • p 1 + μ 2 • p 2 + μ 3 • p 3) by module,
          hμp, neg_zero])) with ⟨α, β, hα0, hα1, hβ0, hβ1, hcr⟩
  exact ⟨α, β, hα0, hα1, hβ0, hβ1, hcr,
    hncol 0 1 2 (by simp) (by simp) (by simp),
    hncol 2 1 0 (by simp) (by simp) (by simp)⟩

lemma convex_quad_angle_sum (p : Fin 4 → Euclid3)
    (hrank : Module.finrank ℝ (affineSpan ℝ (range p)).direction ≤ 2)
    (hext : ∀ k : Fin 4, p k ∉ convexHull ℝ {p j | j ≠ k})
    (hdisj02 : Disjoint (segment ℝ (p 0) (p 1)) (segment ℝ (p 2) (p 3)))
    (hdisj13 : Disjoint (segment ℝ (p 1) (p 2)) (segment ℝ (p 3) (p 0))) :
    ∑ k : Fin 4, InnerProductGeometry.angle (p (k - 1) - p k) (p (k + 1) - p k) =
      2 * Real.pi := by
  rcases planar_quad_crossing p hrank hext hdisj02 hdisj13 with
    ⟨α, β, hα0, hα1, hβ0, hβ1, hcr, hnc0, hnc2⟩
  have hne : ∀ a b : Fin 4, a ≠ b → p a ≠ p b := fun a b hab he =>
    hext a (he ▸ subset_convexHull ℝ _ ⟨b, hab.symm, rfl⟩)
  have ha0 := angle_add_of_crossing hα0 hβ0 hβ1 hcr hnc0
  have hcr2 : (1 - (1 - α)) • p 2 + (1 - α) • p 0 = (1 - β) • p 1 + β • p 3 := by
    rw [← hcr]; module
  have ha2 := angle_add_of_crossing (show 0 < 1 - α by linarith) hβ0 hβ1 hcr2 hnc2
  have ht1 := triangle_angles_sum (hne 0 1 (by simp)) (hne 1 2 (by simp)) (hne 2 0 (by simp))
  have ht2 := triangle_angles_sum (hne 0 3 (by simp)) (hne 3 2 (by simp)) (hne 2 0 (by simp))
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceAdd]
  have c1 := InnerProductGeometry.angle_comm (p 2 - p 1) (p 0 - p 1)
  have c2 := InnerProductGeometry.angle_comm (p 1 - p 2) (p 0 - p 2)
  have c3 := InnerProductGeometry.angle_comm (p 3 - p 2) (p 0 - p 2)
  have c4 := InnerProductGeometry.angle_comm (p 2 - p 3) (p 0 - p 3)
  have c0 := InnerProductGeometry.angle_comm (p 3 - p 0) (p 1 - p 0)
  have c5 := InnerProductGeometry.angle_comm (p 3 - p 0) (p 2 - p 0)
  linarith

lemma convex_deg4_cone_angle_sum_lt (p : Euclid3) (w : Fin 4 → Euclid3)
    (φ : Fin 4 → Euclid3 →L[ℝ] ℝ)
    (hz0 : ∀ k : Fin 4, φ k (w k - p) = 0)
    (hz1 : ∀ k : Fin 4, φ k (w (k + 1) - p) = 0)
    (hn2 : ∀ k : Fin 4, φ k (w (k + 2) - p) < 0)
    (hn3 : ∀ k : Fin 4, φ k (w (k + 3) - p) < 0) :
    ∑ k : Fin 4, InnerProductGeometry.angle (w k - p) (w (k + 1) - p) < 2 * Real.pi := by
  let ψ : Euclid3 →L[ℝ] ℝ := -(φ 0 + φ 1 + φ 2 + φ 3)
  have hψ_pos : ∀ k : Fin 4, 0 < ψ (w k - p) := by
    intro k
    fin_cases k
    · have t0 := hz0 0; have t1 := hn3 1; have t2 := hn2 2; have t3 := hz1 3
      change (φ 1) (w 0 - p) < 0 at t1; change (φ 2) (w 0 - p) < 0 at t2; change (φ 3) (w 0 - p) = 0 at t3
      change -((φ 0) (w 0 - p) + (φ 1) (w 0 - p) + (φ 2) (w 0 - p) + (φ 3) (w 0 - p)) > 0; linarith
    · have t0 := hz1 0; have t1 := hz0 1; have t2 := hn3 2; have t3 := hn2 3
      change (φ 0) (w 1 - p) = 0 at t0; change (φ 2) (w 1 - p) < 0 at t2; change (φ 3) (w 1 - p) < 0 at t3
      change -((φ 0) (w 1 - p) + (φ 1) (w 1 - p) + (φ 2) (w 1 - p) + (φ 3) (w 1 - p)) > 0; linarith
    · have t0 := hn2 0; have t1 := hz1 1; have t2 := hz0 2; have t3 := hn3 3
      change (φ 0) (w 2 - p) < 0 at t0; change (φ 1) (w 2 - p) = 0 at t1; change (φ 3) (w 2 - p) < 0 at t3
      change -((φ 0) (w 2 - p) + (φ 1) (w 2 - p) + (φ 2) (w 2 - p) + (φ 3) (w 2 - p)) > 0; linarith
    · have t0 := hn3 0; have t1 := hn2 1; have t2 := hz1 2; have t3 := hz0 3
      change (φ 0) (w 3 - p) < 0 at t0; change (φ 1) (w 3 - p) < 0 at t1; change (φ 2) (w 3 - p) = 0 at t2
      change -((φ 0) (w 3 - p) + (φ 1) (w 3 - p) + (φ 2) (w 3 - p) + (φ 3) (w 3 - p)) > 0; linarith
  let t : Fin 4 → ℝ := fun k => (ψ (w k - p))⁻¹
  have ht_pos : ∀ k : Fin 4, 0 < t k := fun k => inv_pos.mpr (hψ_pos k)
  let A : Fin 4 → Euclid3 := fun k => p + t k • (w k - p)
  have hψA : ∀ k : Fin 4, ψ (A k - p) = 1 := fun k => by
    simp only [A, t, add_sub_cancel_left, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ (hψ_pos k).ne'
  have hφA0 : ∀ k, φ k (A k - p) = 0 := fun k => by simp [A, hz0 k]
  have hφA1 : ∀ k, φ k (A (k + 1) - p) = 0 := fun k => by simp [A, hz1 k]
  have hφA2 : ∀ k, φ k (A (k + 2) - p) < 0 := fun k => by
    simp only [A, add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (ht_pos _) (hn2 k)
  have hφA3 : ∀ k, φ k (A (k + 3) - p) < 0 := fun k => by
    simp only [A, add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (ht_pos _) (hn3 k)
  -- The 4 slice points A k lie in the plane {y | ψ (y - p) = 1}, so finrank <= 2
  have hrank : Module.finrank ℝ (affineSpan ℝ (range A)).direction ≤ 2 := by
    set W := (affineSpan ℝ (range A)).direction
    have hsub : W ≤ LinearMap.ker ψ.toLinearMap := by
      change (affineSpan ℝ (range A)).direction ≤ _; rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      change ψ (A a - A b) = 0
      rw [show A a - A b = (A a - p) - (A b - p) by abel, map_sub, hψA, hψA, sub_self]
    have hle := Submodule.finrank_le W; rw [finrank_euclid3] at hle
    by_contra hgt
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_euclid3]; omega)
    have : ψ (A 0 - p) = 0 := hsub (htop ▸ Submodule.mem_top)
    linarith [hψA 0]
  have hext : ∀ k : Fin 4, A k ∉ convexHull ℝ {A j | j ≠ k} := by
    intro k hk
    let ξ : Euclid3 →L[ℝ] ℝ := φ k + φ (k + 3)
    have hξk : ξ (A k) = ξ p := by
      have : ξ (A k - p) = 0 := by
        simp only [ξ, add_apply, hφA0 k]
        have := hφA1 (k + 3); rw [show k + 3 + 1 = k by fin_cases k <;> rfl] at this
        linarith
      rw [map_sub] at this; linarith
    have hξlt : ∀ j : Fin 4, j ≠ k → ξ (A j) < ξ p := by
      intro j hjk
      suffices ξ (A j - p) < 0 by rw [map_sub] at this; linarith
      simp only [ξ, add_apply]
      have z00 := hφA0 0; have z01 : φ 0 (A 1 - p) = 0 := hφA1 0
      have n02 : φ 0 (A 2 - p) < 0 := hφA2 0; have n03 : φ 0 (A 3 - p) < 0 := hφA3 0
      have z11 := hφA0 1; have z12 : φ 1 (A 2 - p) = 0 := hφA1 1
      have n13 : φ 1 (A 3 - p) < 0 := hφA2 1; have n10 : φ 1 (A 0 - p) < 0 := hφA3 1
      have z22 := hφA0 2; have z23 : φ 2 (A 3 - p) = 0 := hφA1 2
      have n20 : φ 2 (A 0 - p) < 0 := hφA2 2; have n21 : φ 2 (A 1 - p) < 0 := hφA3 2
      have z33 := hφA0 3; have z30 : φ 3 (A 0 - p) = 0 := hφA1 3
      have n31 : φ 3 (A 1 - p) < 0 := hφA2 3; have n32 : φ 3 (A 2 - p) < 0 := hφA3 3
      fin_cases k <;> fin_cases j <;> dsimp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceSub] at hjk ⊢ <;>
        first | exact False.elim (hjk rfl) | linarith
    have hsub : convexHull ℝ {A j | j ≠ k} ⊆ {y : Euclid3 | ξ y < ξ p} :=
      convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact hξlt j hj)
        (convex_halfSpace_lt ξ.toLinearMap.isLinear (ξ p))
    exact (hsub hk).ne hξk
  have hseg_disj : ∀ k : Fin 4,
      Disjoint (segment ℝ (A k) (A (k + 1))) (segment ℝ (A (k + 2)) (A (k + 3))) := by
    intro k; rw [disjoint_left]
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, he⟩
    have hl : φ k ((a • A k + b • A (k + 1)) - p) = 0 := by
      rw [show a • A k + b • A (k + 1) - p = a • (A k - p) + b • (A (k + 1) - p) by
        calc a • A k + b • A (k + 1) - p = a • A k + b • A (k + 1) - (a + b) • p := by rw [hab, one_smul]
          _ = a • (A k - p) + b • (A (k + 1) - p) := by module]
      simp [hφA0 k, hφA1 k]
    have hr : φ k ((c • A (k + 2) + d • A (k + 3)) - p) < 0 := by
      rw [show c • A (k + 2) + d • A (k + 3) - p = c • (A (k + 2) - p) + d • (A (k + 3) - p) by
        calc c • A (k + 2) + d • A (k + 3) - p = c • A (k + 2) + d • A (k + 3) - (c + d) • p := by rw [hcd, one_smul]
          _ = c • (A (k + 2) - p) + d • (A (k + 3) - p) := by module]
      simp only [map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le hc with rfl | hc'
      · have hd' : d = 1 := by linarith
        rw [hd']; linarith [hφA3 k]
      · have t1 : c * φ k (A (k + 2) - p) < 0 := mul_neg_of_pos_of_neg hc' (hφA2 k)
        have t2 : d * φ k (A (k + 3) - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (hφA3 k).le
        linarith
    rw [he] at hr; linarith
  have hquad := convex_quad_angle_sum A hrank hext (hseg_disj 0) (hseg_disj 1)
  have hcone_eq : ∀ k : Fin 4,
      InnerProductGeometry.angle (A k - p) (A (k + 1) - p) =
      InnerProductGeometry.angle (w k - p) (w (k + 1) - p) := fun k => by
    simp only [A, add_sub_cancel_left]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (ht_pos k),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (ht_pos (k + 1))]
  have htri_sum : ∀ k : Fin 4,
      InnerProductGeometry.angle (A k - p) (A (k + 1) - p) +
      InnerProductGeometry.angle (p - A k) (A (k + 1) - A k) +
      InnerProductGeometry.angle (A k - A (k + 1)) (p - A (k + 1)) = Real.pi := by
    intro k
    have hp1 : p ≠ A k := fun h => by have := hψA k; rw [← h, sub_self, map_zero] at this; norm_num at this
    have hp2 : A (k + 1) ≠ p := fun h => by have := hψA (k + 1); rw [h, sub_self, map_zero] at this; norm_num at this
    have h12 : A k ≠ A (k + 1) := fun h =>
      hext k (h ▸ subset_convexHull ℝ _ ⟨k + 1, by fin_cases k <;> simp, rfl⟩)
    have := triangle_angles_sum hp1 h12 hp2
    rwa [InnerProductGeometry.angle_comm (A k - A (k + 1)) (p - A (k + 1))]
  have hsph : ∀ k : Fin 4,
      InnerProductGeometry.angle (A (k - 1) - A k) (A (k + 1) - A k) <
      InnerProductGeometry.angle (A (k - 1) - A k) (p - A k) +
      InnerProductGeometry.angle (p - A k) (A (k + 1) - A k) := by
    intro k
    apply strict_angle_triangle
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have eψ : g 1 = 0 := by
      have := congrArg ψ hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
      have z0 : ψ (A (k - 1) - A k) = 0 := by
        rw [show A (k - 1) - A k = (A (k - 1) - p) - (A k - p) by abel, map_sub, hψA, hψA, sub_self]
      have z1 : ψ (p - A k) = -1 := by
        rw [show p - A k = -(A k - p) by abel, map_neg, hψA]
      have z2 : ψ (A (k + 1) - A k) = 0 := by
        rw [show A (k + 1) - A k = (A (k + 1) - p) - (A k - p) by abel, map_sub, hψA, hψA, sub_self]
      rw [z0, z1, z2] at this; linarith
    have eg0 : g 0 = 0 := by
      have := congrArg (φ k) hg
      rw [eψ, zero_smul, add_zero] at this
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
      have z0 : φ k (A (k - 1) - A k) < 0 := by
        rw [show A (k - 1) - A k = (A (k - 1) - p) - (A k - p) by abel, map_sub, hφA0 k, sub_zero,
          show k - 1 = k + 3 by fin_cases k <;> rfl]
        exact hφA3 k
      have z2 : φ k (A (k + 1) - A k) = 0 := by
        rw [show A (k + 1) - A k = (A (k + 1) - p) - (A k - p) by abel, map_sub, hφA1 k, hφA0 k, sub_self]
      rw [z2] at this; nlinarith
    have eg2 : g 2 = 0 := by
      have := congrArg (φ (k + 3)) hg
      rw [eψ, eg0, zero_smul, zero_smul, add_zero, zero_add, map_smul, smul_eq_mul, map_zero] at this
      have z2 : φ (k + 3) (A (k + 1) - A k) < 0 := by
        rw [show A (k + 1) - A k = (A (k + 1) - p) - (A k - p) by abel, map_sub]
        have a1 : k + 3 + 1 = k := by fin_cases k <;> rfl
        have a2 : k + 3 + 2 = k + 1 := by fin_cases k <;> rfl
        linarith [a1 ▸ hφA1 (k + 3), a2 ▸ hφA2 (k + 3)]
      nlinarith
    fin_cases j
    · exact eg0
    · exact eψ
    · exact eg2
  simp_rw [← hcone_eq]
  rw [Fin.sum_univ_four] at hquad ⊢
  have t0 := htri_sum 0; have t1 := htri_sum 1; have t2 := htri_sum 2; have t3 := htri_sum 3
  have s0 := hsph 0; have s1 := hsph 1; have s2 := hsph 2; have s3 := hsph 3
  simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceSub] at hquad t0 t1 t2 t3 s0 s1 s2 s3 ⊢
  linarith

lemma angle_eq_of_dist_eq {a b c a' b' c' : Euclid3}
    (hab : dist a' b' = dist a b) (hac : dist a' c' = dist a c) (hbc : dist b' c' = dist b c) :
    InnerProductGeometry.angle (b' - a') (c' - a') =
    InnerProductGeometry.angle (b - a) (c - a) := by
  have hnb : ‖b' - a'‖ = ‖b - a‖ := by simpa [dist_eq_norm, norm_sub_rev] using hab
  have hnc : ‖c' - a'‖ = ‖c - a‖ := by simpa [dist_eq_norm, norm_sub_rev] using hac
  have hnbc : ‖(b' - a') - (c' - a')‖ = ‖(b - a) - (c - a)‖ := by
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hbc
  by_cases hb0 : b - a = 0
  · have hb0' : b' - a' = 0 := norm_eq_zero.mp (by rw [hnb, hb0, norm_zero])
    simp [hb0, hb0']
  · by_cases hc0 : c - a = 0
    · have hc0' : c' - a' = 0 := norm_eq_zero.mp (by rw [hnc, hc0, norm_zero])
      simp [hc0, hc0']
    · have hin : ⟪b' - a', c' - a'⟫ = ⟪b - a, c - a⟫ := by
        have s1 := norm_sub_sq_real (b' - a') (c' - a')
        have s2 := norm_sub_sq_real (b - a) (c - a)
        rw [hnbc, hnb, hnc] at s1; linarith
      have hc1 := inner_eq_norm_norm_cos (b' - a') (c' - a')
      have hc2 := inner_eq_norm_norm_cos (b - a) (c - a)
      rw [hin, hnb, hnc] at hc1
      have hprod : 0 < ‖b - a‖ * ‖c - a‖ :=
        mul_pos (norm_pos_iff.mpr hb0) (norm_pos_iff.mpr hc0)
      have hcos : Real.cos (InnerProductGeometry.angle (b' - a') (c' - a')) =
          Real.cos (InnerProductGeometry.angle (b - a) (c - a)) := by nlinarith
      exact Real.injOn_cos
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos

/-! ### Section 4: Double-counting face angles and non-realizability of `rdGluing` -/

/-- The 4 cyclic incident `(facet, Q-slot)` pairs around each degree-4 vertex `q : Fin 6`. -/
def qFacet : Fin 6 → Fin 4 → Fin 12
  | 0 => ![6, 10, 7, 11]
  | 1 => ![4, 9, 5, 8]
  | 2 => ![2, 11, 3, 9]
  | 3 => ![0, 8, 1, 10]
  | 4 => ![1, 5, 3, 7]
  | 5 => ![0, 6, 2, 4]

def qSlot : Fin 6 → Fin 4 → Bool
  | 0 => ![false, true, false, true]
  | 1 => ![false, true, false, true]
  | 2 => ![true, false, true, false]
  | 3 => ![true, false, true, false]
  | 4 => ![false, true, false, true]
  | 5 => ![false, true, false, true]

def qNbr : Fin 6 → Fin 4 → Fin 14
  | 0 => ![7, 9, 8, 6]
  | 1 => ![13, 11, 10, 12]
  | 2 => ![11, 7, 6, 10]
  | 3 => ![9, 13, 12, 8]
  | 4 => ![8, 12, 10, 6]
  | 5 => ![13, 9, 7, 11]

def slotToFin4 (b : Bool) : Fin 4 :=
  if b then 2 else 0

lemma qInc_props (q : Fin 6) (k : Fin 4) :
    let f := qFacet q k
    let s := slotToFin4 (qSlot q k)
    fVert f s = ⟨q.1, by omega⟩ ∧
    fVert f (s - 1) = qNbr q k ∧
    fVert f (s + 1) = qNbr q (k + 1) ∧
    vtx (qNbr q (k + 2)) ∉ rdFacet f ∧
    vtx (qNbr q (k + 3)) ∉ rdFacet f := by
  have h2 : (dotZ (vtxZ (qNbr q (k + 2))) (nrmZ (qFacet q k)) == 2) = false := by
    fin_cases q <;> fin_cases k <;> rfl
  have h3 : (dotZ (vtxZ (qNbr q (k + 3))) (nrmZ (qFacet q k)) == 2) = false := by
    fin_cases q <;> fin_cases k <;> rfl
  refine ⟨by fin_cases q <;> fin_cases k <;> rfl,
    by fin_cases q <;> fin_cases k <;> rfl,
    by fin_cases q <;> fin_cases k <;> rfl,
    fun h => ?_, fun h => ?_⟩
  · have hz : dotZ (vtxZ (qNbr q (k + 2))) (nrmZ (qFacet q k)) = 2 := by
      exact_mod_cast (inner_vtx_nrm _ _).symm.trans h.2
    exact Bool.false_ne_true (h2.symm.trans (beq_iff_eq.mpr hz))
  · have hz : dotZ (vtxZ (qNbr q (k + 3))) (nrmZ (qFacet q k)) = 2 := by
      exact_mod_cast (inner_vtx_nrm _ _).symm.trans h.2
    exact Bool.false_ne_true (h3.symm.trans (beq_iff_eq.mpr hz))

def qInv : Fin 12 → Bool → Fin 6 × Fin 4
  | 0, false => (5, 0) | 0, true => (3, 0)
  | 1, false => (4, 0) | 1, true => (3, 2)
  | 2, false => (5, 2) | 2, true => (2, 0)
  | 3, false => (4, 2) | 3, true => (2, 2)
  | 4, false => (1, 0) | 4, true => (5, 3)
  | 5, false => (1, 2) | 5, true => (4, 1)
  | 6, false => (0, 0) | 6, true => (5, 1)
  | 7, false => (0, 2) | 7, true => (4, 3)
  | 8, false => (3, 1) | 8, true => (1, 3)
  | 9, false => (2, 3) | 9, true => (1, 1)
  | 10, false => (3, 3) | 10, true => (0, 1)
  | 11, false => (2, 1) | 11, true => (0, 3)

lemma qInc_bijection :
    ∃ inv : Fin 12 × Bool → Fin 6 × Fin 4,
      Function.LeftInverse inv (fun p : Fin 6 × Fin 4 => (qFacet p.1 p.2, qSlot p.1 p.2)) ∧
      Function.RightInverse inv (fun p : Fin 6 × Fin 4 => (qFacet p.1 p.2, qSlot p.1 p.2)) :=
  ⟨fun p => qInv p.1 p.2,
    fun ⟨q, k⟩ => by fin_cases q <;> fin_cases k <;> rfl,
    fun ⟨f, b⟩ => by fin_cases f <;> cases b <;> rfl⟩

lemma unique_vtx_by_facets (k : Fin 14) (x : Euclid3) (_hx : x ∈ rdCell)
    (hall : ∀ f : Fin 12, vtx k ∈ rdFacet f → x ∈ rdFacet f) : x = vtx k := by
  fin_cases k
  · have h1 := (hall 6 (fVert_mem_rdFacet 6 0)).2; have h2 := (hall 7 (fVert_mem_rdFacet 7 0)).2
    have h3 := (hall 10 (fVert_mem_rdFacet 10 2)).2; have h4 := (hall 11 (fVert_mem_rdFacet 11 2)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 4 (fVert_mem_rdFacet 4 0)).2; have h2 := (hall 5 (fVert_mem_rdFacet 5 0)).2
    have h3 := (hall 8 (fVert_mem_rdFacet 8 2)).2; have h4 := (hall 9 (fVert_mem_rdFacet 9 2)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 2 (fVert_mem_rdFacet 2 2)).2; have h2 := (hall 3 (fVert_mem_rdFacet 3 2)).2
    have h3 := (hall 9 (fVert_mem_rdFacet 9 0)).2; have h4 := (hall 11 (fVert_mem_rdFacet 11 0)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 0 (fVert_mem_rdFacet 0 2)).2; have h2 := (hall 1 (fVert_mem_rdFacet 1 2)).2
    have h3 := (hall 8 (fVert_mem_rdFacet 8 0)).2; have h4 := (hall 10 (fVert_mem_rdFacet 10 0)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 1 (fVert_mem_rdFacet 1 0)).2; have h2 := (hall 3 (fVert_mem_rdFacet 3 0)).2
    have h3 := (hall 5 (fVert_mem_rdFacet 5 2)).2; have h4 := (hall 7 (fVert_mem_rdFacet 7 2)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 0 (fVert_mem_rdFacet 0 0)).2; have h2 := (hall 2 (fVert_mem_rdFacet 2 0)).2
    have h3 := (hall 4 (fVert_mem_rdFacet 4 2)).2; have h4 := (hall 6 (fVert_mem_rdFacet 6 2)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3 h4
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 3 (fVert_mem_rdFacet 3 1)).2; have h2 := (hall 7 (fVert_mem_rdFacet 7 1)).2
    have h3 := (hall 11 (fVert_mem_rdFacet 11 1)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 2 (fVert_mem_rdFacet 2 3)).2; have h2 := (hall 6 (fVert_mem_rdFacet 6 3)).2
    have h3 := (hall 11 (fVert_mem_rdFacet 11 3)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 1 (fVert_mem_rdFacet 1 3)).2; have h2 := (hall 7 (fVert_mem_rdFacet 7 3)).2
    have h3 := (hall 10 (fVert_mem_rdFacet 10 3)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 0 (fVert_mem_rdFacet 0 1)).2; have h2 := (hall 6 (fVert_mem_rdFacet 6 1)).2
    have h3 := (hall 10 (fVert_mem_rdFacet 10 1)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 3 (fVert_mem_rdFacet 3 3)).2; have h2 := (hall 5 (fVert_mem_rdFacet 5 3)).2
    have h3 := (hall 9 (fVert_mem_rdFacet 9 3)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 2 (fVert_mem_rdFacet 2 1)).2; have h2 := (hall 4 (fVert_mem_rdFacet 4 1)).2
    have h3 := (hall 9 (fVert_mem_rdFacet 9 1)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 1 (fVert_mem_rdFacet 1 1)).2; have h2 := (hall 5 (fVert_mem_rdFacet 5 1)).2
    have h3 := (hall 8 (fVert_mem_rdFacet 8 1)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)
  · have h1 := (hall 0 (fVert_mem_rdFacet 0 3)).2; have h2 := (hall 4 (fVert_mem_rdFacet 4 3)).2
    have h3 := (hall 8 (fVert_mem_rdFacet 8 3)).2
    simp only [inner_expand, nrm, vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two] at h1 h2 h3
    exact euclid3_ext (by simp [vtx, vec3_ofLp_zero]; linarith)
      (by simp [vtx, vec3_ofLp_one]; linarith) (by simp [vtx, vec3_ofLp_two]; linarith)

theorem rdGluing_not_realizable : ¬ HasEuclideanRealization rdGluing := by
  rintro ⟨E, ⟨hEiso, _⟩, eCell, eFacet, h, hPart, hFac, hGlue⟩
  let P : CellIdx → Set Euclid3 := fun g => E.cell (eCell g)
  let F' : CellIdx → Fin 12 → Set Euclid3 := fun g f => E.facet (eCell g) (eFacet g f)
  let H : CellIdx → Fin 14 → Euclid3 := fun g k => (h g ⟨vtx k, vtx_mem_rdCell k⟩).1
  have hP_conv : ∀ g : CellIdx, Convex ℝ (P g) := fun g => by
    rcases (E.isPoly (eCell g)).1 with ⟨V, hV⟩
    dsimp only [P]; rw [hV]; exact convex_convexHull ℝ (V : Set Euclid3)
  have hF'_facet : ∀ g f, IsFacet (P g) (F' g f) := fun g f =>
    (E.facet_iff (eCell g) _).mp ⟨eFacet g f, rfl⟩
  choose φ c hφ0 hφle hF'_eq using fun g f => (hF'_facet g f).2.1
  have hF'_conv : ∀ g f, Convex ℝ (F' g f) := fun g f => by
    rw [hF'_eq g f]
    intro x ⟨hxP, hxc⟩ y ⟨hyP, hyc⟩ a b ha hb hab
    refine ⟨hP_conv g hxP hyP ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxc, hyc,
      show a * c g f + b * c g f = (a + b) * c g f by ring, hab, one_mul]
  have hH_mem : ∀ g k, H g k ∈ P g := fun g k => (h g ⟨vtx k, vtx_mem_rdCell k⟩).2
  have hH_fac : ∀ g k f, H g k ∈ F' g f ↔ vtx k ∈ rdFacet f := fun g k f =>
    (hFac g f ⟨vtx k, vtx_mem_rdCell k⟩).symm
  have hφ_eq : ∀ g k f, vtx k ∈ rdFacet f → φ g f (H g k) = c g f := fun g k f hk => by
    have := (hH_fac g k f).mpr hk; rw [hF'_eq g f] at this; exact this.2
  have hφ_lt : ∀ g k f, vtx k ∉ rdFacet f → φ g f (H g k) < c g f := fun g k f hk =>
    lt_of_le_of_ne (hφle g f _ (hH_mem g k)) fun he =>
      hk ((hH_fac g k f).mp (by rw [hF'_eq g f]; exact ⟨hH_mem g k, he⟩))
  -- Strict exposedness of every realized vertex H g k in P g
  have hH_exp : ∀ g k, ∃ Φ : Euclid3 →L[ℝ] ℝ, ∀ y ∈ P g, y ≠ H g k → Φ y < Φ (H g k) := by
    intro g k
    let S : Finset (Fin 12) := Finset.univ.filter fun f => ⟪vtx k, nrm f⟫ = 2
    refine ⟨∑ f ∈ S, φ g f, fun y hyP hyne => ?_⟩
    rw [show (∑ f ∈ S, φ g f) y = ∑ f ∈ S, φ g f y from map_sum (ContinuousLinearMap.apply ℝ ℝ y) (φ g) S,
        show (∑ f ∈ S, φ g f) (H g k) = ∑ f ∈ S, φ g f (H g k) from map_sum (ContinuousLinearMap.apply ℝ ℝ (H g k)) (φ g) S]
    have hle : ∀ f ∈ S, φ g f y ≤ φ g f (H g k) := fun f hf => by
      rw [hφ_eq g k f ⟨vtx_mem_rdCell k, (Finset.mem_filter.mp hf).2⟩]
      exact hφle g f y hyP
    have hex : ∃ f ∈ S, φ g f y < φ g f (H g k) := by
      by_contra hall; push Not at hall
      let x := (h g).symm ⟨y, hyP⟩
      have hx_eq : x.1 = vtx k := unique_vtx_by_facets k x.1 x.2 fun f hf => by
        have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩
        have hyf : y ∈ F' g f := by
          rw [hF'_eq g f]
          exact ⟨hyP, le_antisymm (hφle g f y hyP) ((hφ_eq g k f hf) ▸ hall f hfS)⟩
        exact (hFac g f x).mpr (by simpa [x] using hyf)
      apply hyne
      have : h g x = h g ⟨vtx k, vtx_mem_rdCell k⟩ := congrArg (h g) (Subtype.ext hx_eq)
      simpa [x, H] using congrArg Subtype.val this
    exact Finset.sum_lt_sum hle hex
  -- Corner angle α(g, f, i) of the realized quadrilateral F' g f at slot i : Fin 4
  let α : CellIdx → Fin 12 → Fin 4 → ℝ := fun g f i =>
    InnerProductGeometry.angle (H g (fVert f (i - 1)) - H g (fVert f i))
      (H g (fVert f (i + 1)) - H g (fVert f i))
  -- 1. Every realized facet has interior angle sum 2 * pi
  have hfacet_sum : ∀ g f, ∑ i : Fin 4, α g f i = 2 * Real.pi := by
    intro g f
    let p : Fin 4 → Euclid3 := fun i => H g (fVert f i)
    refine convex_quad_angle_sum p ?_ ?_ ?_ ?_
    · have hsub : range p ⊆ F' g f := by
        rintro _ ⟨i, rfl⟩; exact (hH_fac g _ f).mpr (fVert_mem_rdFacet f i)
      exact (Submodule.finrank_mono
        (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))).trans (hF'_facet g f).2.2.le
    · intro i hi
      rcases hH_exp g (fVert f i) with ⟨Φ, hΦ⟩
      have hvinj : ∀ j : Fin 4, j ≠ i → fVert f j ≠ fVert f i := by
        intro j hji he; apply hji
        have hb : (fVert f j == fVert f i) = (j == i) := by fin_cases f <;> fin_cases i <;> fin_cases j <;> rfl
        exact beq_iff_eq.mp (hb ▸ beq_iff_eq.mpr he)
      have hsub : convexHull ℝ {p j | j ≠ i} ⊆ {y : Euclid3 | Φ y < Φ (p i)} :=
        convexHull_min (by
          rintro _ ⟨j, hji, rfl⟩
          refine hΦ (p j) (hH_mem g _) fun he => hvinj j hji ?_
          have hinj := Subtype.ext_iff.mp ((h g).injective (Subtype.ext he))
          exact vtx_inj hinj)
          (convex_halfSpace_lt Φ.toLinearMap.isLinear (Φ (p i)))
      exact lt_irrefl (Φ (p i)) (hsub hi)
    · -- [p 0, p 1] ∩ [p 2, p 3] = ∅ since F_f ∩ F_{opp f 0} ∩ F_{opp f 2} = ∅
      rw [disjoint_left]; intro z hz1 hz2
      have hmem_side : ∀ i : Fin 4, segment ℝ (p i) (p (i + 1)) ⊆ F' g (oppFacet f i) := fun i =>
        (hF'_conv g _).segment_subset ((hH_fac g _ _).mpr (fVert_mem_oppFacet f i).1)
          ((hH_fac g _ _).mpr (fVert_mem_oppFacet f i).2)
      have hzP : z ∈ P g := (hF'_facet g _).1 (hmem_side 0 hz1)
      let x := (h g).symm ⟨z, hzP⟩
      have hx0 : x.1 ∈ rdFacet (oppFacet f 0) := (hFac g _ x).mpr (by simpa [x] using hmem_side 0 hz1)
      have hx2 : x.1 ∈ rdFacet (oppFacet f 2) := (hFac g _ x).mpr (by simpa [x] using hmem_side 2 hz2)
      have hxf : ⟪x.1, nrm f⟫ ≤ 2 := x.2 f
      rw [← (oppFacet_nrm_add f).1, inner_add_right, hx0.2, hx2.2] at hxf
      linarith
    · rw [disjoint_left]; intro z hz1 hz2
      have hmem_side : ∀ i : Fin 4, segment ℝ (p i) (p (i + 1)) ⊆ F' g (oppFacet f i) := fun i =>
        (hF'_conv g _).segment_subset ((hH_fac g _ _).mpr (fVert_mem_oppFacet f i).1)
          ((hH_fac g _ _).mpr (fVert_mem_oppFacet f i).2)
      have hzP : z ∈ P g := (hF'_facet g _).1 (hmem_side 1 hz1)
      let x := (h g).symm ⟨z, hzP⟩
      have hx1 : x.1 ∈ rdFacet (oppFacet f 1) := (hFac g _ x).mpr (by simpa [x] using hmem_side 1 hz1)
      have hx3 : x.1 ∈ rdFacet (oppFacet f 3) := (hFac g _ x).mpr (by simpa [x] using hmem_side 3 hz2)
      have hxf : ⟪x.1, nrm f⟫ ≤ 2 := x.2 f
      rw [← (oppFacet_nrm_add f).2, inner_add_right, hx1.2, hx3.2] at hxf
      linarith
  -- 2. Isometric gluing identifies T-corner angles with partner Q-corner angles
  have hiso_angle : ∀ g f, α g f 1 = α (act g f) f 0 ∧ α g f 3 = α (act g f) f 2 := by
    intro g f
    have hdist : ∀ i j : Fin 4,
        dist (H (act g f) (fVert f (sigmaSwap i))) (H (act g f) (fVert f (sigmaSwap j))) =
        dist (H g (fVert f i)) (H g (fVert f j)) := by
      intro i j
      have ei := hGlue g f ⟨vtx (fVert f i), vtx_mem_rdCell _⟩
        ⟨vtx (fVert f (sigmaSwap i)), vtx_mem_rdCell _⟩ (fVert_mem_rdFacet f i)
        (glueCLM_fVert f i).symm
      have ej := hGlue g f ⟨vtx (fVert f j), vtx_mem_rdCell _⟩
        ⟨vtx (fVert f (sigmaSwap j)), vtx_mem_rdCell _⟩ (fVert_mem_rdFacet f j)
        (glueCLM_fVert f j).symm
      change H (act g f) (fVert f (sigmaSwap i)) =
        E.glue ⟨eCell g, eFacet g f⟩ (H g (fVert f i)) at ei
      change H (act g f) (fVert f (sigmaSwap j)) =
        E.glue ⟨eCell g, eFacet g f⟩ (H g (fVert f j)) at ej
      rw [ei, ej]
      exact (hEiso ⟨eCell g, eFacet g f⟩).2.2.2.2
        _ ((hH_fac g _ f).mpr (fVert_mem_rdFacet f i))
        _ ((hH_fac g _ f).mpr (fVert_mem_rdFacet f j))
    constructor
    · dsimp [α]
      rw [InnerProductGeometry.angle_comm (H (act g f) (fVert f 3) - H (act g f) (fVert f 0))
        (H (act g f) (fVert f 1) - H (act g f) (fVert f 0))]
      exact (angle_eq_of_dist_eq (hdist 1 0) (hdist 1 2) (hdist 0 2)).symm
    · dsimp [α]
      rw [InnerProductGeometry.angle_comm (H (act g f) (fVert f 1) - H (act g f) (fVert f 2))
        (H (act g f) (fVert f 3) - H (act g f) (fVert f 2))]
      exact (angle_eq_of_dist_eq (hdist 3 2) (hdist 3 0) (hdist 2 0)).symm
  -- 3. Every degree-4 Q-vertex (g, q) has angle sum strictly less than 2 * pi
  have hq_lt : ∀ (g : CellIdx) (q : Fin 6),
      ∑ k : Fin 4, α g (qFacet q k) (slotToFin4 (qSlot q k)) < 2 * Real.pi := by
    intro g q
    let qv : Fin 14 := ⟨q.1, by omega⟩
    let w : Fin 4 → Euclid3 := fun k => H g (qNbr q k)
    let ψ : Fin 4 → Euclid3 →L[ℝ] ℝ := fun k => φ g (qFacet q k)
    have hlt := convex_deg4_cone_angle_sum_lt (H g qv) w ψ
      (fun k => by
        rcases qInc_props q k with ⟨eq, em1, _, _, _⟩
        rw [map_sub, hφ_eq g (qNbr q k) (qFacet q k) (by rw [← em1]; exact fVert_mem_rdFacet _ _),
          hφ_eq g qv (qFacet q k) (by dsimp only [qv]; rw [← eq]; exact fVert_mem_rdFacet _ _), sub_self])
      (fun k => by
        rcases qInc_props q k with ⟨eq, _, ep1, _, _⟩
        rw [map_sub, hφ_eq g (qNbr q (k + 1)) (qFacet q k) (by rw [← ep1]; exact fVert_mem_rdFacet _ _),
          hφ_eq g qv (qFacet q k) (by dsimp only [qv]; rw [← eq]; exact fVert_mem_rdFacet _ _), sub_self])
      (fun k => by
        rcases qInc_props q k with ⟨eq, _, _, hn2, _⟩
        rw [map_sub, hφ_eq g qv (qFacet q k) (by dsimp only [qv]; rw [← eq]; exact fVert_mem_rdFacet _ _)]
        linarith [hφ_lt g _ _ hn2])
      (fun k => by
        rcases qInc_props q k with ⟨eq, _, _, _, hn3⟩
        rw [map_sub, hφ_eq g qv (qFacet q k) (by dsimp only [qv]; rw [← eq]; exact fVert_mem_rdFacet _ _)]
        linarith [hφ_lt g _ _ hn3])
    convert hlt using 2 with k
    rcases qInc_props q k with ⟨eq, em1, ep1, _, _⟩
    dsimp [α, w, qv]; rw [eq, em1, ep1]
  -- 4. Global double-count: Qsum = 288 * pi and Qsum < 288 * pi!
  let Qsum : ℝ := ∑ g : CellIdx, ∑ f : Fin 12, (α g f 0 + α g f 2)
  have hcardG : (Fintype.card CellIdx : ℝ) = 24 := by
    have : Fintype.card CellIdx = 24 := by
      simp [CellIdx, Fintype.card_prod, ZMod.card]
    exact_mod_cast this
  have hTsum : (∑ g : CellIdx, ∑ f : Fin 12, (α g f 1 + α g f 3)) = Qsum := by
    have hQ : Qsum = ∑ f : Fin 12, ∑ g : CellIdx, (α g f 0 + α g f 2) := Finset.sum_comm
    rw [Finset.sum_comm, hQ]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : ∑ g : CellIdx, (α g f 1 + α g f 3) =
        ∑ g : CellIdx, (α (act g f) f 0 + α (act g f) f 2) :=
      Finset.sum_congr rfl fun g _ => by rw [(hiso_angle g f).1, (hiso_angle g f).2]
    rw [h1]
    let e : CellIdx ≃ CellIdx :=
      { toFun := fun g => act g f
        invFun := fun g => act g f
        left_inv := fun g => act_invol g f
        right_inv := fun g => act_invol g f }
    exact Equiv.sum_comp e fun g => α g f 0 + α g f 2
  have hQ_eq : Qsum = 288 * Real.pi := by
    have htot : ∑ g : CellIdx, ∑ f : Fin 12, ∑ i : Fin 4, α g f i = 576 * Real.pi := by
      simp only [hfacet_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hcardG]
      ring
    have hsplit : ∑ g : CellIdx, ∑ f : Fin 12, ∑ i : Fin 4, α g f i =
        Qsum + ∑ g : CellIdx, ∑ f : Fin 12, (α g f 1 + α g f 3) := by
      dsimp [Qsum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_four]; ring
    linarith
  have hQ_lt : Qsum < 288 * Real.pi := by
    rcases qInc_bijection with ⟨inv, hlinv, hrinv⟩
    let e : Fin 6 × Fin 4 ≃ Fin 12 × Bool :=
      { toFun := fun p => (qFacet p.1 p.2, qSlot p.1 p.2)
        invFun := inv
        left_inv := hlinv
        right_inv := hrinv }
    have hregroup : ∀ g : CellIdx,
        ∑ f : Fin 12, (α g f 0 + α g f 2) =
        ∑ q : Fin 6, ∑ k : Fin 4, α g (qFacet q k) (slotToFin4 (qSlot q k)) := by
      intro g
      have hb : ∑ f : Fin 12, (α g f 0 + α g f 2) =
          ∑ p : Fin 12 × Bool, α g p.1 (slotToFin4 p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Fintype.sum_bool]; dsimp only [slotToFin4]; exact add_comm _ _
      rw [hb, ← Equiv.sum_comp e (fun p : Fin 12 × Bool => α g p.1 (slotToFin4 p.2)),
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => rfl
    have hlt : Qsum < ∑ _g : CellIdx, ∑ _q : Fin 6, (2 * Real.pi) := by
      dsimp [Qsum]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => ?_
      rw [hregroup g]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => hq_lt g q
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcardG] at hlt
    norm_num at hlt; linarith
  linarith

end

end OMA.P_mo_143187

/-- Disproof of MathOverflow 143187: not every topological polyhedral 3-manifold admits a Euclidean
polyhedral realization. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143187.main) := by
  intro h
  exact OMA.P_mo_143187.rdGluing_not_realizable
    (h OMA.P_mo_143187.rdGluing OMA.P_mo_143187.rdGluing_isTopological)

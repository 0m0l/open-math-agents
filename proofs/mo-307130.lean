import OMAStatements.S_mo_307130

-- Problem: MO 307130, computable lattice tiling.
-- Lean statement: by14. The cyclic extension originates in Joseph O’Rourke’s question.

namespace OMA.S_mo_307130

/-- O'Rourke's definition: no shared edge length, no shared vertex angle,
and different areas. -/
def Incommensurate (S T : Tile) : Prop :=
  (∀ i j : Fin 3, side S i ≠ side T j) ∧
  (∀ i j : Fin 3, angleAt S i ≠ angleAt T j) ∧
  twiceArea S ≠ twiceArea T

/-- `tile` is a tiling of the plane by nondegenerate lattice triangles. -/
def IsTiling (tile : ℕ → Tile) : Prop :=
  (∀ n, 0 < twiceArea (tile n)) ∧
  (∀ z : ℂ, ∃ n, z ∈ region (tile n)) ∧
  (∀ m n : ℕ, m ≠ n →
    Disjoint (interior (region (tile m))) (interior (region (tile n))))

/-- The question: is there a computable tiling of the plane by pairwise
incommensurate lattice triangles? -/
def Statement : Prop :=
  ∃ tile : ℕ → Tile,
    (∀ i : Fin 3, Computable (fun n => tile n i)) ∧
    IsTiling tile ∧
    ∀ m n : ℕ, m ≠ n → Incommensurate (tile m) (tile n)

end OMA.S_mo_307130

/-! ## Annulus -/
section
/-! Coordinates in this file are barycentric relative to the old triangle.
The outer triangle extends the three sides cyclically. -/
namespace LatticeTiling

variable {t u v x y z : ℝ}

/-- The oriented outer half-plane at the side joining the extensions with
parameters `t` and `u`. The other two are cyclic permutations. -/
def edgeForm (t u x y z : ℝ) : ℝ :=
  u * ((1 + t) * y + t * x) + (1 + t) * (1 + u) * z

/-- The coordinate conditions that identify one of the three added triangles. -/
def wedge (t u x y z : ℝ) : Prop :=
  0 ≤ x ∧ z ≤ 0 ∧ 0 ≤ edgeForm t u x y z

/-- Explicit convex coefficients in the triangle formed by the first two
extended vertices and the second old vertex. -/
theorem wedge_coefficients (ht : 0 < t) (hu : 0 < u)
    (hs : x + y + z = 1) (hw : wedge t u x y z) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      x = (1 + t) * a ∧ y = -t * a + (1 + u) * b + c ∧ z = -u * b := by
  obtain ⟨hx, hz, he⟩ := hw
  have hp : 0 < 1 + t := by linarith
  let a := x / (1 + t)
  let b := -z / u
  let c := y + t * a - (1 + u) * b
  have ha : a * (1 + t) = x := div_mul_cancel₀ x (ne_of_gt hp)
  have hb : b * u = -z := div_mul_cancel₀ (-z) (ne_of_gt hu)
  have hf : c * ((1 + t) * u) = edgeForm t u x y z := by
    dsimp only [c, edgeForm]
    calc
      (y + t * a - (1 + u) * b) * ((1 + t) * u) =
          u * ((1 + t) * y + t * (a * (1 + t))) -
            (1 + t) * (1 + u) * (b * u) := by ring
      _ = _ := by rw [ha, hb]; ring
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (hf ▸ he) (mul_pos hp hu)
  refine ⟨a, b, c, div_nonneg hx hp.le, div_nonneg (by linarith) hu.le, hc,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [c]
    nlinarith only [hs, ha, hb]
  · nlinarith only [ha]
  · dsimp only [c]
    ring
  · nlinarith only [hb]

/-- Every point of the outer triangle belongs to the old triangle or to one of
the three wedges. This avoids a measure-theoretic area argument. -/
theorem annulus_cover (hs : x + y + z = 1)
    (h₁ : 0 ≤ edgeForm t u x y z)
    (h₂ : 0 ≤ edgeForm u v y z x)
    (h₃ : 0 ≤ edgeForm v t z x y) :
    (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ wedge t u x y z ∨ wedge u v y z x ∨
      wedge v t z x y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · exact Or.inl ⟨hx, hy, hz⟩
  · exact Or.inr (Or.inl ⟨hx, le_of_lt (lt_of_not_ge hz), h₁⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hz, le_of_lt (lt_of_not_ge hy), h₃⟩))
  · exact Or.inr (Or.inl ⟨hx, le_of_lt (lt_of_not_ge hz), h₁⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hy, le_of_lt (lt_of_not_ge hx), h₂⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hy, le_of_lt (lt_of_not_ge hx), h₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hz, le_of_lt (lt_of_not_ge hy), h₃⟩))
  · have hnx := lt_of_not_ge hx
    have hny := lt_of_not_ge hy
    have hnz := lt_of_not_ge hz
    linarith

abbrev middle (x y z : ℝ) : Prop := 0 < x ∧ 0 < y ∧ 0 < z
abbrev strictWedge (x z : ℝ) : Prop := 0 < x ∧ z < 0

/-- Distinct pieces cannot overlap in their strict coordinate regions. -/
theorem annulus_disjoint :
    ¬ (middle x y z ∧ strictWedge x z) ∧
    ¬ (middle x y z ∧ strictWedge y x) ∧
    ¬ (middle x y z ∧ strictWedge z y) ∧
    ¬ (strictWedge x z ∧ strictWedge y x) ∧
    ¬ (strictWedge x z ∧ strictWedge z y) ∧
    ¬ (strictWedge y x ∧ strictWedge z y) := by
  exact ⟨fun h => (not_lt_of_gt h.1.2.2) h.2.2,
    fun h => (not_lt_of_gt h.1.1) h.2.2,
    fun h => (not_lt_of_gt h.1.2.1) h.2.2,
    fun h => (not_lt_of_gt h.1.1) h.2.2,
    fun h => (not_lt_of_gt h.2.1) h.1.2,
    fun h => (not_lt_of_gt h.1.1) h.2.2⟩

/-- Determinant of the matrix expressing outer corners in old coordinates. -/
def outerDet (t u v : ℝ) : ℝ :=
  1 + t + u + v + t * u + u * v + v * t

theorem outer_coefficients (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : x + y + z = 1) :
    (0 ≤ edgeForm t u x y z ∧ 0 ≤ edgeForm u v y z x ∧
      0 ≤ edgeForm v t z x y) ↔
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      x = (1 + t) * a - v * c ∧
      y = (1 + u) * b - t * a ∧
      z = (1 + v) * c - u * b := by
  have hd : 0 < outerDet t u v := by unfold outerDet; positivity
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    let d := outerDet t u v
    let a := edgeForm u v y z x / d
    let b := edgeForm v t z x y / d
    let c := edgeForm t u x y z / d
    refine ⟨a, b, c, div_nonneg h₂ hd.le, div_nonneg h₃ hd.le,
      div_nonneg h₁ hd.le, ?_, ?_, ?_, ?_⟩
    · have hsum : edgeForm u v y z x + edgeForm v t z x y +
          edgeForm t u x y z = d * (x + y + z) := by
        dsimp only [d, outerDet, edgeForm]
        ring
      dsimp only [a,b,c]
      rw [← add_div, ← add_div, hsum, hs, mul_one, div_self (ne_of_gt hd)]
    · dsimp only [a,b,c,d,edgeForm,outerDet]
      field_simp
      ring
    · dsimp only [a,b,c,d,edgeForm,outerDet]
      field_simp
      ring
    · dsimp only [a,b,c,d,edgeForm,outerDet]
      field_simp
      ring
  · rintro ⟨a, b, c, ha, hb, hc, _, hx, hy, hz⟩
    rw [hx,hy,hz]
    have h₁ : edgeForm t u ((1+t)*a-v*c) ((1+u)*b-t*a) ((1+v)*c-u*b) =
        outerDet t u v * c := by unfold edgeForm outerDet; ring
    have h₂ : edgeForm u v ((1+u)*b-t*a) ((1+v)*c-u*b) ((1+t)*a-v*c) =
        outerDet t u v * a := by unfold edgeForm outerDet; ring
    have h₃ : edgeForm v t ((1+v)*c-u*b) ((1+t)*a-v*c) ((1+u)*b-t*a) =
        outerDet t u v * b := by unfold edgeForm outerDet; ring
    rw [h₁,h₂,h₃]
    exact ⟨mul_nonneg hd.le hc, mul_nonneg hd.le ha, mul_nonneg hd.le hb⟩

end LatticeTiling
end

/-! ## Avoidance -/
section
namespace LatticeTiling

open Finset Fintype MvPolynomial

/-- In a box large enough for the degree of a product of forbidden
polynomials, some single triple avoids every zero set. -/
theorem exists_avoid {n : ℕ} (ps : Finset (MvPolynomial (Fin n) ℤ))
    (hp : ∀ p ∈ ps, p ≠ 0) (S : Finset ℤ)
    (hS : (∏ p ∈ ps, p).totalDegree < #S) :
    ∃ f : Fin n → ℤ, (∀ i, f i ∈ S) ∧ ∀ p ∈ ps, eval f p ≠ 0 := by
  classical
  let P := ∏ p ∈ ps, p
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  have hcard : 0 < (#S : ℚ≥0) := by exact_mod_cast Nat.zero_lt_of_lt hS
  by_contra! H
  have hfilter : {f ∈ piFinset (fun _ : Fin n ↦ S) | eval f P = 0} =
      piFinset (fun _ : Fin n ↦ S) := by
    apply Finset.filter_true_of_mem
    intro f hf
    obtain ⟨p, hps, hzero⟩ := H f (mem_piFinset.mp hf)
    change eval f (∏ p ∈ ps, p) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hps hzero
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, card_piFinset_const] at hz
  push_cast at hz
  rw [div_self (pow_ne_zero _ (ne_of_gt hcard))] at hz
  have hle := (le_div_iff₀ hcard).mp hz
  rw [one_mul] at hle
  have hlt : (P.totalDegree : ℚ≥0) < (#S : ℚ≥0) := by exact_mod_cast hS
  exact (not_lt_of_ge hle) hlt

end LatticeTiling
end

/-! ## Search -/
section
namespace LatticeTiling

/-- A decidable, total integer-candidate search is computable in Mathlib's
sense. The existence proof supplies termination, but is not an oracle. -/
theorem computable_find {α : Type*} [Primcodable α] {accept : α → ℕ → Bool}
    (ha : Computable₂ accept) (hex : ∀ a, ∃ n, accept a n = true) :
    Computable (fun a => Nat.find (hex a)) := by
  have hpartial : Partrec (fun a => Nat.rfind (fun n => (accept a n : Part Bool))) :=
    Partrec.rfind ha.partrec₂
  apply Partrec.of_eq_tot hpartial
  intro a
  apply Nat.mem_rfind.mpr
  constructor
  · exact ⟨trivial, Nat.find_spec (hex a)⟩
  · intro k hk
    have hn : accept a k ≠ true := Nat.find_min (hex a) hk
    exact ⟨trivial, Bool.eq_false_of_not_eq_true hn⟩

/-- Recursively applying a computable stage update gives a computable sequence. -/
theorem computable_stages {σ : Type*} [Primcodable σ] (initial : σ)
    {step : ℕ → σ → σ} (hs : Computable₂ step) :
    Computable (fun n => Nat.rec (motive := fun _ => σ) initial step n) := by
  have h : Computable₂ (fun (_ : ℕ) (p : ℕ × σ) => step p.1 p.2) :=
    (hs.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  exact Computable.nat_rec Computable.id (Computable.const initial) h

end LatticeTiling
end

/-! ## Signatures -/
section
namespace LatticeTiling

abbrev LatticePoint := ℤ × ℤ

def delta (a b : LatticePoint) : LatticePoint := (b.1 - a.1, b.2 - a.2)
def dot (a b : LatticePoint) : ℤ := a.1 * b.1 + a.2 * b.2
def normSq (a : LatticePoint) : ℤ := dot a a

noncomputable def toComplex (a : LatticePoint) : ℂ :=
  ⟨(a.1 : ℝ), (a.2 : ℝ)⟩

theorem toComplex_delta (a b : LatticePoint) :
    toComplex (delta a b) = toComplex b - toComplex a := by
  apply Complex.ext <;> simp [toComplex, delta]

theorem normSq_cast (a : LatticePoint) :
    (normSq a : ℝ) = ‖toComplex a‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [normSq, dot, toComplex, Complex.normSq_apply]

theorem dot_cast (a b : LatticePoint) :
    (dot a b : ℝ) = inner ℝ (toComplex a) (toComplex b) := by
  rw [Complex.inner]
  simp [dot, toComplex, Complex.mul_re]
  ring

/-- Matching real side lengths force the integer squared lengths to match. -/
theorem squaredLength_eq_of_dist_eq {a b c d : LatticePoint}
    (h : dist (toComplex a) (toComplex b) = dist (toComplex c) (toComplex d)) :
    normSq (delta a b) = normSq (delta c d) := by
  apply Int.cast_injective (α := ℝ)
  rw [normSq_cast, normSq_cast, toComplex_delta, toComplex_delta,
      ← dist_eq_norm, ← dist_eq_norm, dist_comm (toComplex b), dist_comm (toComplex d), h]

/-- Polynomial comparison for the angles between two pairs of lattice vectors. -/
def angleCollision (a b c d : LatticePoint) : ℤ :=
  dot a b ^ 2 * (normSq c * normSq d) -
    dot c d ^ 2 * (normSq a * normSq b)

/-- Nonzero comparison certifies distinct Euclidean angles. This proof
does not divide by the lengths, so it also holds for zero vectors. -/
theorem angleCollision_zero_of_eq {a b c d : LatticePoint}
    (h : InnerProductGeometry.angle (toComplex a) (toComplex b) =
         InnerProductGeometry.angle (toComplex c) (toComplex d)) :
    angleCollision a b c d = 0 := by
  apply Int.cast_injective (α := ℝ)
  simp only [angleCollision, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero,
    normSq_cast, dot_cast]
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, h]
  ring

/-- Negating a vector supplements its angle. So the same polynomial check
also certifies that the two angles are not supplementary. -/
theorem angleCollision_zero_of_supplement {a b c d : LatticePoint}
    (h : InnerProductGeometry.angle (toComplex a) (toComplex b) =
         Real.pi - InnerProductGeometry.angle (toComplex c) (toComplex d)) :
    angleCollision a b c d = 0 := by
  let nd : LatticePoint := (-d.1, -d.2)
  have hnd : toComplex nd = -toComplex d := by
    apply Complex.ext <;> simp [toComplex, nd]
  have hc := angleCollision_zero_of_eq (a := a) (b := b) (c := c) (d := nd)
      (by rw [hnd, InnerProductGeometry.angle_neg_right]; exact h)
  have heq : angleCollision a b c nd = angleCollision a b c d := by
    unfold angleCollision normSq dot nd
    ring
  exact heq ▸ hc

end LatticeTiling
end

/-! ## Geometry -/
section
open Set

namespace LatticeTiling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The convex hull of an ordered triple, allowing boundary points. -/
def hull (A B C : E) : Set E := convexHull ℝ (range (![A, B, C] : Fin 3 → E))

theorem mem_hull {A B C p : E} :
    p ∈ hull A B C ↔
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      p = a • A + b • B + c • C := by
  unfold hull
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw, hsum, hcomb⟩
    classical
    let W : Fin 3 → ℝ := fun i => if i ∈ s then w i else 0
    have hW : ∀ i, 0 ≤ W i := by
      intro i
      by_cases hi : i ∈ s <;> simp [W, hi, hw]
    have hWsum : ∑ i, W i = 1 := by
      simpa [W, Finset.sum_ite_mem] using hsum
    have hWcomb : (∑ i, W i • (![A, B, C] : Fin 3 → E) i) = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
      simpa [W, ite_smul, Finset.sum_ite_mem] using hcomb
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hWcomb hWsum
    exact ⟨W 0, W 1, W 2, hW 0, hW 1, hW 2, hWsum, hWcomb.symm⟩
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    let w : Fin 3 → ℝ := ![a, b, c]
    have hw : ∑ i, w i = 1 := by simpa [Fin.sum_univ_three, w] using hsum
    refine ⟨Finset.univ, w, ?_, hw, ?_⟩
    · intro i _
      fin_cases i <;> assumption
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      simp [Fin.sum_univ_three, w]

/-- Outward extension of the directed edge from A toward B. -/
def extend (A B : E) (t : ℝ) : E := (1 + t) • A - t • B

/-- The four closed pieces cover the extended triangle. This result is valid
even before imposing affine independence of the original three vertices. -/
theorem hull_annulus_cover (A B C : E) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) {p : E}
    (hp : p ∈ hull (extend A B t) (extend B C u) (extend C A v)) :
    p ∈ hull A B C ∨ p ∈ hull (extend A B t) (extend B C u) B ∨
      p ∈ hull (extend B C u) (extend C A v) C ∨
      p ∈ hull (extend C A v) (extend A B t) A := by
  obtain ⟨a,b,c,ha,hb,hc,hs,hp⟩ := mem_hull.mp hp
  let x := (1+t)*a-v*c
  let y := (1+u)*b-t*a
  let z := (1+v)*c-u*b
  have hsum : x+y+z = 1 := by dsimp only [x,y,z]; nlinarith only [hs]
  have hrep : p = x • A + y • B + z • C := by
    rw [hp]
    dsimp only [extend,x,y,z]
    module
  obtain ⟨h₁,h₂,h₃⟩ := (outer_coefficients ht hu hv hsum).mpr
    ⟨a,b,c,ha,hb,hc,hs,rfl,rfl,rfl⟩
  rcases annulus_cover hsum h₁ h₂ h₃ with h | h | h | h
  · exact Or.inl (mem_hull.mpr ⟨x,y,z,h.1,h.2.1,h.2.2,hsum,hrep⟩)
  · obtain ⟨a',b',c',ha',hb',hc',hs',hx',hy',hz'⟩ :=
      wedge_coefficients ht hu hsum h
    apply Or.inr ∘ Or.inl
    refine mem_hull.mpr ⟨a',b',c',ha',hb',hc',hs',?_⟩
    rw [hrep,hx',hy',hz']
    unfold extend
    module
  · obtain ⟨a',b',c',ha',hb',hc',hs',hy',hz',hx'⟩ :=
      wedge_coefficients hu hv (by linarith only [hsum]) h
    apply Or.inr ∘ Or.inr ∘ Or.inl
    refine mem_hull.mpr ⟨a',b',c',ha',hb',hc',hs',?_⟩
    rw [hrep,hx',hy',hz']
    unfold extend
    module
  · obtain ⟨a',b',c',ha',hb',hc',hs',hz',hx',hy'⟩ :=
      wedge_coefficients hv ht (by linarith only [hsum]) h
    apply Or.inr ∘ Or.inr ∘ Or.inr
    refine mem_hull.mpr ⟨a',b',c',ha',hb',hc',hs',?_⟩
    rw [hrep,hx',hy',hz']
    unfold extend
    module

end LatticeTiling

namespace LatticeTiling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem map_combo (f : E →ᵃ[ℝ] ℝ) (A B C : E) {a b c : ℝ}
    (h : a+b+c=1) :
    f (a • A + b • B + c • C) = a*f A + b*f B + c*f C := by
  let p : Fin 3 → E := ![A,B,C]
  let w : Fin 3 → ℝ := ![a,b,c]
  have hs : Finset.univ.sum w = 1 := by simpa [Fin.sum_univ_three,w] using h
  have hh := Finset.univ.map_affineCombination p w hs f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,
    Finset.affineCombination_eq_linear_combination _ _ _ hs] at hh
  simpa [Fin.sum_univ_three,p,w] using hh

private theorem map_extend (f : E →ᵃ[ℝ] ℝ) (A B : E) (t : ℝ) :
    f (extend A B t) = (1+t)*f A - t*f B := by
  have h := map_combo f A B A (a := 1+t) (b := -t) (c := 0) (by ring)
  simpa [extend,neg_smul,sub_eq_add_neg] using h

private theorem strict_wedge_of_interior (b : AffineBasis (Fin 3) ℝ E)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {p : E}
    (hp : p ∈ interior (hull (extend (b i) (b j) t) (extend (b j) (b k) u) (b j))) :
    strictWedge (b.coord i p) (b.coord k p) := by
  let : FiniteDimensional ℝ E := b.finiteDimensional
  let H := hull (extend (b i) (b j) t) (extend (b j) (b k) u) (b j)
  have hs : H ⊆ (b.coord i) ⁻¹' Ici 0 ∩ (b.coord k) ⁻¹' Iic 0 := by
    intro q hq
    obtain ⟨a, d, c, ha, hd, _, hsum, hq'⟩ := mem_hull.mp hq
    constructor
    · change 0 ≤ b.coord i q
      rw [hq', map_combo _ _ _ _ hsum, map_extend, map_extend]
      simp [hij, hki.symm]
      positivity
    · change b.coord k q ≤ 0
      rw [hq', map_combo _ _ _ _ hsum, map_extend, map_extend]
      simp [hki, hjk.symm]
      nlinarith only [mul_nonneg hd hu.le]
  have h₁ := interior_mono (fun q hq => (hs hq).1) hp
  have h₂ := interior_mono (fun q hq => (hs hq).2) hp
  rw [← (isOpenMap_barycentric_coord b i).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord b i), interior_Ici] at h₁
  rw [← (isOpenMap_barycentric_coord b k).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord b k), interior_Iic] at h₂
  exact ⟨h₁, h₂⟩

/-- The interiors of the four closed pieces of an annulus are pairwise disjoint.
Affine independence and full dimension are carried by the old affine basis. -/
theorem hull_annulus_disjoint (b : AffineBasis (Fin 3) ℝ E) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    let o := interior (hull (b 0) (b 1) (b 2))
    let x := interior (hull (extend (b 0) (b 1) t) (extend (b 1) (b 2) u) (b 1))
    let y := interior (hull (extend (b 1) (b 2) u) (extend (b 2) (b 0) v) (b 2))
    let z := interior (hull (extend (b 2) (b 0) v) (extend (b 0) (b 1) t) (b 0))
    Disjoint o x ∧ Disjoint o y ∧ Disjoint o z ∧
      Disjoint x y ∧ Disjoint x z ∧ Disjoint y z := by
  dsimp only
  have old {p : E} (hp : p ∈ interior (hull (b 0) (b 1) (b 2))) :
      middle (b.coord 0 p) (b.coord 1 p) (b.coord 2 p) := by
    have hr : (![b 0, b 1, b 2] : Fin 3 → E) = b := by
      funext i
      fin_cases i <;> rfl
    rw [hull, hr, b.interior_convexHull] at hp
    exact ⟨hp 0, hp 1, hp 2⟩
  have hx := @strict_wedge_of_interior E _ _ b 0 1 2 (by decide) (by decide) (by decide) t u ht hu
  have hy := @strict_wedge_of_interior E _ _ b 1 2 0 (by decide) (by decide) (by decide) u v hu hv
  have hz := @strict_wedge_of_interior E _ _ b 2 0 1 (by decide) (by decide) (by decide) v t hv ht
  simp only [Set.disjoint_left]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact fun _ ho hₓ => annulus_disjoint.1 ⟨old ho, hx hₓ⟩
  · exact fun _ ho hᵧ => annulus_disjoint.2.1 ⟨old ho, hy hᵧ⟩
  · exact fun _ ho h_z => annulus_disjoint.2.2.1 ⟨old ho, hz h_z⟩
  · exact fun _ hₓ hᵧ => annulus_disjoint.2.2.2.1 ⟨hx hₓ, hy hᵧ⟩
  · exact fun _ hₓ h_z => annulus_disjoint.2.2.2.2.1 ⟨hx hₓ, hz h_z⟩
  · exact fun _ hᵧ h_z => annulus_disjoint.2.2.2.2.2 ⟨hy hᵧ, hz h_z⟩

end LatticeTiling

namespace LatticeTiling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem hull_subset_of_vertices {A B C : E} {S : Set E} (hS : Convex ℝ S)
    (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S) : hull A B C ⊆ S := by
  apply convexHull_min _ hS
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> assumption

theorem hull_old_subset_outer (A B C : E) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    hull A B C ⊆ hull (extend A B t) (extend B C u) (extend C A v) := by
  intro p hp
  obtain ⟨x,y,z,hx,hy,hz,hs,hp⟩ := mem_hull.mp hp
  have h₁ : 0 ≤ edgeForm t u x y z := by unfold edgeForm; positivity
  have h₂ : 0 ≤ edgeForm u v y z x := by unfold edgeForm; positivity
  have h₃ : 0 ≤ edgeForm v t z x y := by unfold edgeForm; positivity
  obtain ⟨a,b,c,ha,hb,hc,hs',hx',hy',hz'⟩ :=
    (outer_coefficients ht hu hv hs).mp ⟨h₁,h₂,h₃⟩
  refine mem_hull.mpr ⟨a,b,c,ha,hb,hc,hs',?_⟩
  rw [hp,hx',hy',hz']
  unfold extend
  module

/-- The exact equality of closed regions for one extension of the tiling. -/
theorem hull_annulus (A B C : E) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    hull (extend A B t) (extend B C u) (extend C A v) =
    hull A B C ∪ hull (extend A B t) (extend B C u) B ∪
      hull (extend B C u) (extend C A v) C ∪
      hull (extend C A v) (extend A B t) A := by
  let X := extend A B t
  let Y := extend B C u
  let Z := extend C A v
  let S := hull X Y Z
  have ho : hull A B C ⊆ S := hull_old_subset_outer A B C ht hu hv
  have cv : Convex ℝ S := convex_convexHull _ _
  have xS : X ∈ S := subset_convexHull ℝ _ ⟨0,rfl⟩
  have yS : Y ∈ S := subset_convexHull ℝ _ ⟨1,rfl⟩
  have zS : Z ∈ S := subset_convexHull ℝ _ ⟨2,rfl⟩
  have aS : A ∈ S := ho (subset_convexHull ℝ _ ⟨0,rfl⟩)
  have bS : B ∈ S := ho (subset_convexHull ℝ _ ⟨1,rfl⟩)
  have cS : C ∈ S := ho (subset_convexHull ℝ _ ⟨2,rfl⟩)
  refine Subset.antisymm ?_ (union_subset
    (union_subset (union_subset ho (hull_subset_of_vertices cv xS yS bS))
      (hull_subset_of_vertices cv yS zS cS)) (hull_subset_of_vertices cv zS xS aS))
  intro p hp
  have h := hull_annulus_cover A B C ht hu hv hp
  simp only [mem_union]
  tauto

end LatticeTiling
end

/-! ## Exhaustion -/
section
namespace LatticeTiling

/-- An explicit determinant bound for the outer edge, uniform over a box.
Here `D` is the determinant of the two edge directions, and `a,b,c`
are the coefficients of the lower-order terms. -/
theorem box_edge_bound {D a b c N t u R : ℝ}
    (hD : 1 ≤ D) (hR : 0 ≤ R)
    (hN : 1 + 2*(|a| +|b|) + |c| + R ≤ N)
    (ht₁ : N ≤ t) (ht₂ : t ≤ 2*N) (hu₁ : N ≤ u) (hu₂ : u ≤ 2*N) :
    R * N < D*t*u + a*t + b*u + c := by
  have hN₁ : 1 ≤ N := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hN₀ : 0 ≤ N := by linarith
  have ht : 0 ≤ t := hN₀.trans ht₁
  have hu : 0 ≤ u := hN₀.trans hu₁
  have hmain : N*N ≤ D*t*u := calc
    N*N ≤ t*u := mul_le_mul ht₁ hu₁ hN₀ ht
    _ = 1*t*u := by ring
    _ ≤ D*t*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD ht) hu
  have ha : -(2*N*|a|) ≤ a*t := calc
    -(2*N*|a|) = -|a| * (2*N) := by ring
    _ ≤ -|a| * t := mul_le_mul_of_nonpos_left ht₂ (neg_nonpos.mpr (abs_nonneg a))
    _ ≤ a*t := mul_le_mul_of_nonneg_right (neg_abs_le a) ht
  have hb : -(2*N*|b|) ≤ b*u := calc
    -(2*N*|b|) = -|b| * (2*N) := by ring
    _ ≤ -|b| * u := mul_le_mul_of_nonpos_left hu₂ (neg_nonpos.mpr (abs_nonneg b))
    _ ≤ b*u := mul_le_mul_of_nonneg_right (neg_abs_le b) hu
  have hc : -(N*|c|) ≤ c := calc
    -(N*|c|) ≤ -(1*|c|) := neg_le_neg (mul_le_mul_of_nonneg_right hN₁ (abs_nonneg c))
    _ ≤ c := by simpa using neg_abs_le c
  have hmargin := mul_le_mul_of_nonneg_right hN hN₀
  nlinarith only [hmain,ha,hb,hc,hmargin,hN₁]

/-- A centered coordinate square has a uniform bound against each edge direction. -/
theorem square_cross_bound {x y a b r : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |a*y - b*x| ≤ r*(|a| +|b|) := by
  calc
    |a*y - b*x| ≤ |a*y| + |b*x| := abs_sub _ _
    _ = |a| *|y| + |b| *|x| := by simp only [abs_mul]
    _ ≤ |a| *r + |b| *r := add_le_add
      (mul_le_mul_of_nonneg_left hy (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg b))
    _ = _ := by ring

end LatticeTiling
end

/-! ## Variation -/
section
namespace LatticeTiling

def prodDot (x y : ℝ × ℝ) : ℝ := x.1*y.1 + x.2*y.2
def prodDet (x y : ℝ × ℝ) : ℝ := x.1*y.2 - x.2*y.1
def ray (w d : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (w.1+s*d.1, w.2+s*d.2)

/-- The squared dot product with a fixed nonzero ray cannot have a
constant ratio to squared length along a line avoiding the origin.
This is a nonidentity result for the polynomial angle test. -/
theorem fixed_ray_varies (a w d : ℝ × ℝ) (ha : a ≠ (0,0))
    (hd : prodDet w d ≠ 0) (k : ℝ) :
    ∃ s : ℝ, prodDot a (ray w d s) ^ 2 ≠ k * prodDot (ray w d s) (ray w d s) := by
  by_contra! H
  have h₀ := H 0
  have h₁ := H 1
  have hneg := H (-1)
  have e₁ : prodDot a w ^ 2 = k * prodDot w w := by
    simpa [prodDot,ray] using h₀
  have e₂ : prodDot a d ^ 2 = k * prodDot d d := by
    unfold prodDot ray at h₀ h₁ hneg 
    unfold prodDot
    norm_num at h₀ h₁ hneg
    linarith only [h₀,h₁,hneg]
  have e₃ : prodDot a w * prodDot a d = k * prodDot w d := by
    unfold prodDot ray at h₁ hneg 
    unfold prodDot
    norm_num at h₁ hneg
    linarith only [h₁,hneg]
  have hgram : prodDot w w * prodDot d d - prodDot w d ^ 2 = prodDet w d ^ 2 := by
    unfold prodDot prodDet
    ring
  have hkprod : k^2 * prodDet w d ^ 2 = 0 := calc
    _ = (k * prodDot w w) * (k * prodDot d d) - (k * prodDot w d)^2 := by
      rw [← hgram]
      ring
    _ = _ := by rw [← e₁, ← e₂, ← e₃]; ring
  have hk : k = 0 := by
    rcases mul_eq_zero.mp hkprod with h | h
    · exact eq_zero_of_pow_eq_zero h
    · exact (hd (eq_zero_of_pow_eq_zero h)).elim
  have hw : prodDot a w = 0 := by
    rw [hk,zero_mul] at e₁
    exact eq_zero_of_pow_eq_zero e₁
  have hd' : prodDot a d = 0 := by
    rw [hk,zero_mul] at e₂
    exact eq_zero_of_pow_eq_zero e₂
  have hx : a.1 * prodDet w d = 0 := calc
    _ = prodDot a w * d.2 - prodDot a d * w.2 := by unfold prodDet prodDot; ring
    _ = _ := by rw [hw,hd']; ring
  have hy : a.2 * prodDet w d = 0 := calc
    _ = w.1 * prodDot a d - d.1 * prodDot a w := by unfold prodDet prodDot; ring
    _ = _ := by rw [hw,hd']; ring
  exact ha (Prod.ext ((mul_eq_zero.mp hx).resolve_right hd)
    ((mul_eq_zero.mp hy).resolve_right hd))

/-- An angle also varies when the shared vertex moves while the other
two stay fixed. Both rays have the same nonzero drift vector. -/
theorem moving_vertex_varies (a b d : ℝ × ℝ) (hd : d ≠ (0,0))
    (hab : prodDet a b ≠ 0) (k : ℝ) :
    ∃ s : ℝ, prodDot (ray a d s) (ray b d s) ^ 2 ≠
      k * (prodDot (ray a d s) (ray a d s) * prodDot (ray b d s) (ray b d s)) := by
  by_contra! H
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  have hn₁ := H (-1)
  have hn₂ := H (-2)
  have htop : (prodDot d d)^2 = k * (prodDot d d)^2 := by
    unfold prodDot ray at h₀ h₁ h₂ hn₁ hn₂ 
    unfold prodDot
    norm_num at h₀ h₁ h₂ hn₁ hn₂
    linarith only [h₀, h₁, h₂, hn₁, hn₂]
  have hdnn : prodDot d d ≠ 0 := by
    intro hh
    have he : d.1^2 + d.2^2 = 0 := by unfold prodDot at hh; nlinarith only [hh]
    have hx : d.1 = 0 := by nlinarith [sq_nonneg d.2, sq_nonneg d.1]
    have hy : d.2 = 0 := by nlinarith [sq_nonneg d.2, sq_nonneg d.1]
    exact hd (Prod.ext hx hy)
  have hk : k = 1 := by
    have hh : (1-k) * (prodDot d d)^2 = 0 := by linarith only [htop]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hdnn))).symm
  have hbase : prodDot a b ^ 2 = prodDot a a * prodDot b b := by
    simpa [prodDot,ray,hk] using h₀
  have hid : prodDot a a * prodDot b b - prodDot a b ^ 2 = prodDet a b ^ 2 := by
    unfold prodDot prodDet
    ring
  exact hab (eq_zero_of_pow_eq_zero (by rw [← hid, hbase]; ring : prodDet a b ^ 2 = 0))

end LatticeTiling
end

/-! ## Plane -/
section
namespace LatticeTiling

def cross (A B : ℂ) : ℝ := A.re * B.im - A.im * B.re
def orient (A B C : ℂ) : ℝ := cross (B-A) (C-A)

theorem cross_cyclic (A B C : ℂ) :
    orient A B C = orient B C A := by
  simp only [orient,cross,Complex.sub_re,Complex.sub_im]
  ring

/-- Noncollinear corners form an affine basis of the real plane. -/
theorem triangle_independent (A B C : ℂ) (h : orient A B C ≠ 0) :
    AffineIndependent ℝ (![A,B,C] : Fin 3 → ℂ) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hs hw i
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hw hs
  change w 0 • A + w 1 • B + w 2 • C = 0 at hw
  have hr := congrArg Complex.re hw
  have hi := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.zero_re, Complex.zero_im] at hr hi
  have h₁ : w 1 * orient A B C = 0 := by
    simp only [orient,cross,Complex.sub_re,Complex.sub_im]
    linear_combination (C.im-A.im)*hr - (C.re-A.re)*hi +
      (A.im*C.re-A.re*C.im)*hs
  have h₂ : w 2 * orient A B C = 0 := by
    simp only [orient,cross,Complex.sub_re,Complex.sub_im]
    linear_combination (B.re-A.re)*hi - (B.im-A.im)*hr +
      (A.re*B.im-A.im*B.re)*hs
  have h₁' : w 1 = 0 := (mul_eq_zero.mp h₁).resolve_right h
  have h₂' : w 2 = 0 := (mul_eq_zero.mp h₂).resolve_right h
  have h₀' : w 0 = 0 := by linarith
  fin_cases i <;> assumption

noncomputable def triangleBasis (A B C : ℂ) (h : orient A B C ≠ 0) :
    AffineBasis (Fin 3) ℝ ℂ :=
  ⟨![A,B,C], triangle_independent A B C h,
    (triangle_independent A B C h).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Complex.finrank_real_complex])⟩

/-- The closed, positively oriented triangle is the intersection of its three
inward-facing closed half-planes. -/
theorem mem_hull_of_inward {A B C p : ℂ} (h : 0 < orient A B C)
    (ha : 0 ≤ orient B C p) (hb : 0 ≤ orient C A p) (hc : 0 ≤ orient A B p) :
    p ∈ hull A B C := by
  let D := orient A B C
  let a := orient B C p / D
  let b := orient C A p / D
  let c := orient A B p / D
  have hd : D ≠ 0 := ne_of_gt h
  have hs : orient B C p + orient C A p + orient A B p = D := by
    dsimp only [D,orient,cross,Complex.sub_re,Complex.sub_im]
    ring
  refine mem_hull.mpr ⟨a,b,c,div_nonneg ha h.le,div_nonneg hb h.le,
    div_nonneg hc h.le, ?_, ?_⟩
  · dsimp only [a,b,c]
    rw [← add_div, ← add_div, hs, div_self hd]
  · apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,a,b,c]
    all_goals
      simp only [smul_eq_mul]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
      symm
      apply (div_eq_iff hd).2
      dsimp only [D,orient,cross,Complex.sub_re,Complex.sub_im]
      ring

theorem orientation_outer (A B C : ℂ) (t u v : ℝ) :
    orient (extend A B t) (extend B C u) (extend C A v) =
      outerDet t u v * orient A B C := by
  simp only [orient,cross,extend,outerDet,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im]
  ring

theorem orientation_first_piece (A B C : ℂ) (t u : ℝ) :
    orient (extend A B t) (extend B C u) B = u*(1+t)*orient A B C := by
  simp only [orient,cross,extend,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im]
  ring

/-- Signed determinant at zero and a bound on the components of an outer
edge imply the entire centered square is on its inside. -/
theorem inward_of_cross_margin {A B p : ℂ} {r : ℝ} (hpr : |p.re| ≤ r)
    (hpi : |p.im| ≤ r) (hm : r * (|(B-A).re| + |(B-A).im|) ≤ cross A B) :
    0 ≤ orient A B p := by
  have h := square_cross_bound (a := (B-A).re) (b := (B-A).im) hpr hpi
  have hr : orient A B p = cross A B + cross (B-A) p := by
    simp only [orient,cross,Complex.sub_re,Complex.sub_im]
    ring
  rw [hr]
  have hs := neg_abs_le (cross (B-A) p)
  change |cross (B-A) p| ≤ _ at h
  linarith only [h,hm,hs]

end LatticeTiling

namespace LatticeTiling

def lOne (z : ℂ) : ℝ := |z.re| + |z.im|

def edgeScale (A B C : ℂ) : ℝ :=
  lOne (B-A) + 2*(lOne (A-B) + lOne (B-C))

def edgeBound (A B C : ℂ) (r : ℝ) : ℝ :=
  1 + 2*(|cross (A-B) B| + |cross A (B-C)|) + |cross A B| +
    r * edgeScale A B C

private theorem component_bound {p a b t u N : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ 2*N) (hu : 0 ≤ u) (huu : u ≤ 2*N) (hN : 1 ≤ N) :
    |p + u*b - t*a| ≤ N*(|p| + 2*(|a|+|b|)) := by
  calc
    |p + u*b - t*a| ≤ |p + u*b| + |t*a| := abs_sub _ _
    _ ≤ |p| + |u*b| + |t*a| := add_le_add (abs_add_le ..) le_rfl
    _ = |p| + u*|b| + t*|a| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg ht]
    _ ≤ 1*|p| + (2*N)*|b| + (2*N)*|a| := by
      simp only [one_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right huu (abs_nonneg b)))
        (mul_le_mul_of_nonneg_right htu (abs_nonneg a))
    _ ≤ N*|p| + (2*N)*|b| + (2*N)*|a| := by
      gcongr
    _ = _ := by ring

private theorem edge_components (A B C : ℂ) {N t u : ℝ}
    (hN : 1 ≤ N) (ht : N ≤ t) (htu : t ≤ 2*N) (hu : N ≤ u) (huu : u ≤ 2*N) :
    lOne (extend B C u - extend A B t) ≤ N * edgeScale A B C := by
  have hr : (extend B C u - extend A B t).re =
      (B-A).re + u*(B-C).re - t*(A-B).re := by
    simp only [extend,Complex.sub_re,Complex.smul_re,smul_eq_mul]
    ring
  have hi : (extend B C u - extend A B t).im =
      (B-A).im + u*(B-C).im - t*(A-B).im := by
    simp only [extend,Complex.sub_im,Complex.smul_im,smul_eq_mul]
    ring
  have h₀ : 0 ≤ N := by linarith
  have hr' := component_bound (p := (B-A).re) (a := (A-B).re) (b := (B-C).re)
    (h₀.trans ht) htu (h₀.trans hu) huu hN
  have hi' := component_bound (p := (B-A).im) (a := (A-B).im) (b := (B-C).im)
    (h₀.trans ht) htu (h₀.trans hu) huu hN
  rw [lOne,hr,hi]
  unfold edgeScale lOne
  linarith only [hr',hi']

/-- Every choice in this parameter box puts the given centered square
on the inward side of the edge from the first extension to the second. -/
theorem edge_margin (A B C : ℂ) {N t u r : ℝ} (hr : 0 ≤ r)
    (hD : 1 ≤ orient A B C) (hN : edgeBound A B C r ≤ N)
    (ht : N ≤ t) (htu : t ≤ 2*N) (hu : N ≤ u) (huu : u ≤ 2*N) :
    r * lOne (extend B C u - extend A B t) ≤ cross (extend A B t) (extend B C u) := by
  have hL : 0 ≤ edgeScale A B C := by unfold edgeScale lOne; positivity
  have hN' : 1 ≤ N := by
    unfold edgeBound at hN
    linarith [abs_nonneg (cross (A-B) B), abs_nonneg (cross A (B-C)),
      abs_nonneg (cross A B), mul_nonneg hr hL]
  have hlim := box_edge_bound (D := orient A B C)
    (a := cross (A-B) B) (b := cross A (B-C)) (c := cross A B)
    hD (mul_nonneg hr hL) hN ht htu hu huu
  have hcross : cross (extend A B t) (extend B C u) =
      orient A B C*t*u + cross (A-B) B*t + cross A (B-C)*u + cross A B := by
    simp only [cross,orient,extend,Complex.sub_re,Complex.sub_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hb := mul_le_mul_of_nonneg_left (edge_components A B C hN' ht htu hu huu) hr
  rw [hcross]
  linarith only [hlim,hb]

/-- Quantitative, uniform exhaustion by the outer triangles. -/
theorem hull_contains_square (A B C : ℂ) {N t u v r : ℝ} (hr : 0 ≤ r)
    (hD : 1 ≤ orient A B C)
    (hN₁ : edgeBound A B C r ≤ N) (hN₂ : edgeBound B C A r ≤ N)
    (hN₃ : edgeBound C A B r ≤ N)
    (ht : N ≤ t) (htu : t ≤ 2*N) (hu : N ≤ u) (huu : u ≤ 2*N)
    (hv : N ≤ v) (hvu : v ≤ 2*N) {p : ℂ} (hpr : |p.re| ≤ r) (hpi : |p.im| ≤ r) :
    p ∈ hull (extend A B t) (extend B C u) (extend C A v) := by
  have hL : 0 ≤ edgeScale A B C := by unfold edgeScale lOne; positivity
  have hN' : 1 ≤ N := by
    unfold edgeBound at hN₁
    linarith [abs_nonneg (cross (A-B) B), abs_nonneg (cross A (B-C)),
      abs_nonneg (cross A B), mul_nonneg hr hL]
  have hD₂ : 1 ≤ orient B C A := (cross_cyclic A B C) ▸ hD
  have hD₃ : 1 ≤ orient C A B := (cross_cyclic B C A) ▸ hD₂
  apply mem_hull_of_inward
  · rw [orientation_outer]
    have ht' : 0 < t := by linarith
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have hD' : 0 < orient A B C := by linarith
    unfold outerDet
    positivity
  · exact inward_of_cross_margin hpr hpi (edge_margin B C A hr hD₂ hN₂ hu huu hv hvu)
  · exact inward_of_cross_margin hpr hpi (edge_margin C A B hr hD₃ hN₃ hv hvu ht htu)
  · exact inward_of_cross_margin hpr hpi (edge_margin A B C hr hD hN₁ ht htu hu huu)

end LatticeTiling
end

/-! ## TargetBridge -/
section
namespace LatticeTiling

open OMA.S_mo_307130

def signedArea (T : Tile) : ℤ :=
  let a := T 0
  let b := T 1
  let c := T 2
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem orient_vertices (T : Tile) :
    orient (vertex T 0) (vertex T 1) (vertex T 2) = (signedArea T : ℝ) := by
  simp [orient,cross,vertex,signedArea]

theorem twiceArea_pos_of_signedArea_pos {T : Tile} (h : 0 < signedArea T) :
    0 < twiceArea T := abs_pos.mpr (ne_of_gt h)

def extendLattice (A B : LatticePoint) (t : ℤ) : LatticePoint :=
  ((1+t)*A.1-t*B.1, (1+t)*A.2-t*B.2)

def outerTile (T : Tile) (t : Fin 3 → ℤ) : Tile :=
  fun i => extendLattice (T i) (T (i+1)) (t i)

def nextPiece (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) : Tile :=
  ![outerTile T t i, outerTile T t (i+1), T (i+1)]

theorem vertex_outer (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    vertex (outerTile T t) i = extend (vertex T i) (vertex T (i+1)) (t i : ℝ) := by
  apply Complex.ext <;> simp [vertex,outerTile,extendLattice,extend]

theorem region_eq_hull (T : Tile) :
    region T = hull (vertex T 0) (vertex T 1) (vertex T 2) := by
  have hh : (![vertex T 0, vertex T 1, vertex T 2] : Fin 3 → ℂ) = vertex T := by
    funext i
    fin_cases i <;> rfl
  rw [region,hull,hh]

private theorem region_piece (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    region (nextPiece T t i) =
      hull (extend (vertex T i) (vertex T (i+1)) (t i : ℝ))
        (extend (vertex T (i+1)) (vertex T (i+1+1)) (t (i+1) : ℝ)) (vertex T (i+1)) := by
  rw [region_eq_hull]
  change hull (vertex (outerTile T t) i) (vertex (outerTile T t) (i+1)) (vertex T (i+1)) = _
  rw [vertex_outer,vertex_outer]

/-- The region of a lattice extension is exactly the old region and its
three added triangles, in the original target's representation. -/
theorem region_outer_eq (T : Tile) (t : Fin 3 → ℤ) (ht : ∀ i, 0 < t i) :
    region (outerTile T t) = region T ∪ region (nextPiece T t 0) ∪
      region (nextPiece T t 1) ∪ region (nextPiece T t 2) := by
  rw [region_eq_hull (outerTile T t),region_eq_hull T,
    vertex_outer,vertex_outer,vertex_outer,region_piece,region_piece,region_piece]
  exact hull_annulus (vertex T 0) (vertex T 1) (vertex T 2)
    (by exact_mod_cast ht 0) (by exact_mod_cast ht 1) (by exact_mod_cast ht 2)

theorem piece_interiors_disjoint (T : Tile) (t : Fin 3 → ℤ) (ht : ∀ i, 0 < t i)
    (hs : 0 < signedArea T) :
    let o := interior (region T)
    let x := interior (region (nextPiece T t 0))
    let y := interior (region (nextPiece T t 1))
    let z := interior (region (nextPiece T t 2))
    Disjoint o x ∧ Disjoint o y ∧ Disjoint o z ∧
      Disjoint x y ∧ Disjoint x z ∧ Disjoint y z := by
  dsimp only
  simp only [region_eq_hull T,region_piece]
  have hp : orient (vertex T 0) (vertex T 1) (vertex T 2) ≠ 0 := by
    rw [orient_vertices]
    exact_mod_cast ne_of_gt hs
  exact hull_annulus_disjoint (triangleBasis (vertex T 0) (vertex T 1) (vertex T 2) hp)
    (by exact_mod_cast ht 0) (by exact_mod_cast ht 1) (by exact_mod_cast ht 2)

/-- The positivity of the outer orientation is invariant under extension. -/
theorem signedArea_outer_pos (T : Tile) (t : Fin 3 → ℤ) (ht : ∀ i, 0 < t i)
    (hs : 0 < signedArea T) : 0 < signedArea (outerTile T t) := by
  have h₀ : 0 < (t 0 : ℝ) := by exact_mod_cast ht 0
  have h₁ : 0 < (t 1 : ℝ) := by exact_mod_cast ht 1
  have h₂ : 0 < (t 2 : ℝ) := by exact_mod_cast ht 2
  have hD : 0 < (signedArea T : ℝ) := by exact_mod_cast hs
  suffices 0 < (signedArea (outerTile T t) : ℝ) by exact_mod_cast this
  rw [← orient_vertices, vertex_outer, vertex_outer, vertex_outer]
  change 0 < orient (extend (vertex T 0) (vertex T 1) (t 0 : ℝ))
    (extend (vertex T 1) (vertex T 2) (t 1 : ℝ))
    (extend (vertex T 2) (vertex T 0) (t 2 : ℝ))
  rw [orientation_outer,orient_vertices]
  unfold outerDet
  positivity

end LatticeTiling

namespace LatticeTiling

open OMA.S_mo_307130

theorem signedArea_piece_pos (T : Tile) (t : Fin 3 → ℤ) (ht : ∀ i, 0 < t i)
    (hs : 0 < signedArea T) (i : Fin 3) : 0 < signedArea (nextPiece T t i) := by
  have hD : 0 < orient (vertex T 0) (vertex T 1) (vertex T 2) := by
    rw [orient_vertices]
    exact_mod_cast hs
  have hpos (j : Fin 3) : 0 < (t j : ℝ) := by exact_mod_cast ht j
  suffices 0 < (signedArea (nextPiece T t i) : ℝ) by exact_mod_cast this
  rw [← orient_vertices]
  change 0 < orient (vertex (outerTile T t) i) (vertex (outerTile T t) (i+1)) (vertex T (i+1))
  rw [vertex_outer,vertex_outer,orientation_first_piece]
  have h : 0 < orient (vertex T i) (vertex T (i+1)) (vertex T (i+1+1)) := by
    fin_cases i
    · exact hD
    · change 0 < orient (vertex T 1) (vertex T 2) (vertex T 0)
      rw [← cross_cyclic (vertex T 0) (vertex T 1) (vertex T 2)]
      exact hD
    · change 0 < orient (vertex T 2) (vertex T 0) (vertex T 1)
      rw [cross_cyclic (vertex T 2) (vertex T 0) (vertex T 1)]
      exact hD
  exact mul_pos (mul_pos (hpos (i+1)) (by linarith [hpos i])) h

def outerAt (seed : Tile) (params : ℕ → Fin 3 → ℤ) : ℕ → Tile
  | 0 => seed
  | n+1 => outerTile (outerAt seed params n) (params n)

def pieceAt (seed : Tile) (params : ℕ → Fin 3 → ℤ) (n : ℕ) (i : Fin 3) : Tile :=
  nextPiece (outerAt seed params n) (params n) i

/-- Tile 0 is the seed, followed by the three tiles of each successive ring. -/
def enumerate (seed : Tile) (params : ℕ → Fin 3 → ℤ) : ℕ → Tile
  | 0 => seed
  | n+1 => pieceAt seed params (n/3) ⟨n%3, Nat.mod_lt _ (by decide)⟩

theorem enumerate_piece (seed : Tile) (params : ℕ → Fin 3 → ℤ) (n : ℕ) (i : Fin 3) :
    enumerate seed params (3*n+i.val+1) = pieceAt seed params n i := by
  have hm : (3*n+i.val) % 3 = i.val := by have := i.isLt; omega
  have hd : (3*n+i.val) / 3 = n := by have := i.isLt; omega
  simp only [enumerate, hd]
  congr 1
  exact Fin.ext hm

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem region_contains_prior_tiles (seed : Tile) (params : ℕ → Fin 3 → ℤ)
    (ht : ∀ n i, 0 < params n i) (n : ℕ) :
    ∀ m ≤ 3*n, region (enumerate seed params m) ⊆ region (outerAt seed params n) := by
  induction n with
  | zero =>
      intro m hm
      have h : m = 0 := by omega
      subst m
      exact Set.Subset.rfl
  | succ n ih =>
      intro m hm
      rw [outerAt,region_outer_eq _ _ (ht n)]
      by_cases h : m ≤ 3*n
      · exact (ih m h).trans (fun _ hz => Or.inl (Or.inl (Or.inl hz)))
      · have hi : m-3*n-1 < 3 := by omega
        let i : Fin 3 := ⟨m-3*n-1,hi⟩
        have hi' : m = 3*n+i.val+1 := by dsimp only [i]; omega
        rw [hi',enumerate_piece]
        change region (nextPiece _ _ i) ⊆ _
        rcases fin3_cases i with hi₀ | hi₁ | hi₂
        · rw [hi₀]
          exact fun _ hz => Or.inl (Or.inl (Or.inr hz))
        · rw [hi₁]
          exact fun _ hz => Or.inl (Or.inr hz)
        · rw [hi₂]
          exact fun _ hz => Or.inr hz

theorem region_covered_by_tiles (seed : Tile) (params : ℕ → Fin 3 → ℤ)
    (ht : ∀ n i, 0 < params n i) (n : ℕ) :
    ∀ p ∈ region (outerAt seed params n), ∃ m ≤ 3*n, p ∈ region (enumerate seed params m) := by
  induction n with
  | zero => exact fun p hp => ⟨0, Nat.zero_le _, hp⟩
  | succ n ih =>
      intro p hp
      rw [outerAt,region_outer_eq _ _ (ht n)] at hp
      simp only [Set.mem_union] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · obtain ⟨m,hm,hh⟩ := ih p hp
        exact ⟨m, by omega, hh⟩
      · exact ⟨3*n+0+1, by omega, (enumerate_piece seed params n 0).symm ▸ hp⟩
      · exact ⟨3*n+1+1, by omega, (enumerate_piece seed params n 1).symm ▸ hp⟩
      · exact ⟨3*n+2+1, by omega, (enumerate_piece seed params n 2).symm ▸ hp⟩

end LatticeTiling

namespace LatticeTiling

open OMA.S_mo_307130

theorem signedArea_outerAt_pos (seed : Tile) (params : ℕ → Fin 3 → ℤ)
    (hseed : 0 < signedArea seed) (ht : ∀ n i, 0 < params n i) (n : ℕ) :
    0 < signedArea (outerAt seed params n) := by
  induction n with
  | zero => exact hseed
  | succ n ih => exact signedArea_outer_pos _ _ (ht n) ih

/-- Once the outer triangles exhaust the plane, the enumerated lattice
triangles meet all the geometric requirements of the target. -/
theorem isTiling_of_exhaustion (seed : Tile) (params : ℕ → Fin 3 → ℤ)
    (hseed : 0 < signedArea seed) (ht : ∀ n i, 0 < params n i)
    (hex : ∀ p, ∃ n, p ∈ region (outerAt seed params n)) :
    IsTiling (enumerate seed params) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    apply twiceArea_pos_of_signedArea_pos
    cases m with
    | zero => exact hseed
    | succ m =>
        exact signedArea_piece_pos _ _ (ht (m/3))
          (signedArea_outerAt_pos seed params hseed ht (m/3)) _
  · intro p
    obtain ⟨n,hn⟩ := hex p
    obtain ⟨m,_,hm⟩ := region_covered_by_tiles seed params ht n p hn
    exact ⟨m,hm⟩
  · suffices hlt : ∀ m n, m < n →
        Disjoint (interior (region (enumerate seed params m)))
          (interior (region (enumerate seed params n))) by
      intro m n h
      rcases lt_or_gt_of_ne h with h | h
      · exact hlt m n h
      · exact (hlt n m h).symm
    intro m n h
    cases n with
    | zero => omega
    | succ n =>
      let k := n / 3
      let j : Fin 3 := ⟨n % 3,Nat.mod_lt _ (by decide)⟩
      have hnj : n+1 = 3*k+j.val+1 := by dsimp [k,j]; omega
      have hd := piece_interiors_disjoint (outerAt seed params k) (params k) (ht k)
        (signedArea_outerAt_pos seed params hseed ht k)
      dsimp only at hd
      rw [hnj,enumerate_piece]
      change Disjoint _ (interior (region (nextPiece (outerAt seed params k) (params k) j)))
      by_cases hm : m ≤ 3*k
      · have hsub := interior_mono (region_contains_prior_tiles seed params ht k m hm)
        apply Disjoint.mono_left hsub
        rcases fin3_cases j with hj | hj | hj
        · rw [hj]; exact hd.1
        · rw [hj]; exact hd.2.1
        · rw [hj]; exact hd.2.2.1
      · let i : Fin 3 := ⟨m-3*k-1, by have := j.isLt; omega⟩
        have hmi : m = 3*k+i.val+1 := by dsimp [i]; omega
        have hij : i.val < j.val := by omega
        rw [hmi,enumerate_piece]
        change Disjoint (interior (region (nextPiece (outerAt seed params k) (params k) i))) _
        rcases fin3_cases i with hi | hi | hi <;> rcases fin3_cases j with hj | hj | hj <;>
          rw [hi,hj] at hij ⊢ <;> try (exfalso; omega)
        · exact hd.2.2.2.1
        · exact hd.2.2.2.2.1
        · exact hd.2.2.2.2.2

end LatticeTiling
end

/-! ## Extension -/
section
namespace LatticeTiling

open OMA.S_mo_307130
open scoped BigOperators

/-- Any finite list of nonzero collision polynomials can be avoided while
growing the lattice hull to cover an arbitrarily large centered square. -/
theorem exists_growing_avoiding_extension (T : Tile) (hT : 0 < signedArea T)
    (r : ℝ) (hr : 0 ≤ r) (ps : Finset (MvPolynomial (Fin 3) ℤ))
    (hps : ∀ p ∈ ps, p ≠ 0) :
    ∃ t : Fin 3 → ℤ, (∀ i, 0 < t i) ∧ (∀ p ∈ ps, MvPolynomial.eval t p ≠ 0) ∧
      ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → z ∈ region (outerTile T t) := by
  let A := vertex T 0
  let B := vertex T 1
  let C := vertex T 2
  let d := (∏ p ∈ ps, p).totalDegree
  let bound := max (max 1 (d : ℝ))
    (max (edgeBound A B C r) (max (edgeBound B C A r) (edgeBound C A B r)))
  obtain ⟨N,hN⟩ := exists_nat_ge bound
  have hN₁ : (1 : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNd : (d : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hdN : d ≤ N := by exact_mod_cast hNd
  have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have hL : max (edgeBound A B C r) (max (edgeBound B C A r) (edgeBound C A B r)) ≤
      (N : ℝ) := (le_max_right _ _).trans hN
  have hA := (le_max_left (edgeBound A B C r) _).trans hL
  have hB := ((le_max_left (edgeBound B C A r) _).trans (le_max_right (edgeBound A B C r) _)).trans hL
  have hC := ((le_max_right (edgeBound B C A r) _).trans (le_max_right (edgeBound A B C r) _)).trans hL
  let S := (Finset.range (d+1)).image (fun k : ℕ => (N : ℤ) + (k : ℤ))
  have hcard : S.card = d+1 := by
    unfold S
    rw [Finset.card_image_of_injective _]
    · exact Finset.card_range _
    · intro a b hab
      exact_mod_cast (add_left_cancel hab)
  obtain ⟨t,ht,havoid⟩ := exists_avoid ps hps S (by rw [hcard]; exact Nat.lt_succ_self d)
  have hb (i : Fin 3) : (N : ℤ) ≤ t i ∧ t i ≤ 2*(N : ℤ) := by
    obtain ⟨k,hk,heq⟩ := Finset.mem_image.mp (ht i)
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h' : (k : ℤ) ≤ (N : ℤ) := by exact_mod_cast hkd.trans hdN
    rw [← heq]
    have hk' : (0 : ℤ) ≤ (k : ℤ) := by positivity
    omega
  refine ⟨t,fun i => lt_of_lt_of_le (by exact_mod_cast hNpos) (hb i).1,havoid,?_⟩
  intro z hz₁ hz₂
  have hD : 1 ≤ orient A B C := by
    change 1 ≤ orient (vertex T 0) (vertex T 1) (vertex T 2)
    rw [orient_vertices]
    exact_mod_cast (show (1 : ℤ) ≤ signedArea T by omega)
  have hbr (i : Fin 3) : (N : ℝ) ≤ (t i : ℝ) ∧ (t i : ℝ) ≤ 2*(N : ℝ) :=
    ⟨by exact_mod_cast (hb i).1,by exact_mod_cast (hb i).2⟩
  rw [region_eq_hull,vertex_outer,vertex_outer,vertex_outer]
  exact hull_contains_square A B C hr hD hA hB hC
    (hbr 0).1 (hbr 0).2 (hbr 1).1 (hbr 1).2 (hbr 2).1 (hbr 2).2 hz₁ hz₂

end LatticeTiling
end

/-! ## FeaturePolynomial -/
section
noncomputable section
namespace LatticeTiling

open MvPolynomial OMA.S_mo_307130

abbrev Poly := MvPolynomial (Fin 3) ℤ
abbrev PPoint := Poly × Poly
abbrev PTile := Fin 3 → PPoint

def constPoint (a : LatticePoint) : PPoint := (C a.1,C a.2)
def evalPoint (t : Fin 3 → ℤ) (p : PPoint) : LatticePoint := (eval t p.1,eval t p.2)
def extendPoly (A B : LatticePoint) (i : Fin 3) : PPoint :=
  ((1+X i)*C A.1-X i*C B.1, (1+X i)*C A.2-X i*C B.2)
def outerPoly (T : Tile) : PTile := fun i => extendPoly (T i) (T (i+1)) i
def piecePoly (T : Tile) (i : Fin 3) : PTile :=
  ![outerPoly T i,outerPoly T (i+1),constPoint (T (i+1))]

theorem eval_constPoint (t : Fin 3 → ℤ) (a : LatticePoint) :
    evalPoint t (constPoint a) = a := by
  simp [evalPoint,constPoint]

theorem eval_outerPoly (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    evalPoint t (outerPoly T i) = outerTile T t i := by
  simp [evalPoint, outerPoly, extendPoly, outerTile, extendLattice]

theorem eval_piecePoly (T : Tile) (t : Fin 3 → ℤ) (i j : Fin 3) :
    evalPoint t (piecePoly T i j) = nextPiece T t i j := by
  fin_cases j
  · exact eval_outerPoly T t i
  · exact eval_outerPoly T t (i+1)
  · exact eval_constPoint t (T (i+1))

def pDelta (a b : PPoint) : PPoint := (b.1-a.1,b.2-a.2)
def pDot (a b : PPoint) : Poly := a.1*b.1+a.2*b.2
def pNormSq (a : PPoint) : Poly := pDot a a
def pCross (a b : PPoint) : Poly := a.1*b.2-a.2*b.1
def pArea (T : PTile) : Poly := pCross (pDelta (T 0) (T 1)) (pDelta (T 0) (T 2))
def pLength (T : PTile) (j : Fin 3) : Poly := pNormSq (pDelta (T j) (T (j+1)))
def pAngle (a b c d : PPoint) : Poly :=
  pDot a b ^ 2 * (pNormSq c * pNormSq d) -
    pDot c d ^ 2 * (pNormSq a * pNormSq b)

@[simp] theorem eval_delta (t : Fin 3 → ℤ) (a b : PPoint) :
    evalPoint t (pDelta a b) = delta (evalPoint t a) (evalPoint t b) := by
  simp [evalPoint,pDelta,delta]

@[simp] theorem eval_dot (t : Fin 3 → ℤ) (a b : PPoint) :
    eval t (pDot a b) = dot (evalPoint t a) (evalPoint t b) := by
  simp [pDot,dot,evalPoint]

theorem eval_area (t : Fin 3 → ℤ) (T : PTile) :
    eval t (pArea T) = signedArea (fun i => evalPoint t (T i)) := by
  simp [pArea,pCross,pDelta,evalPoint,signedArea]

theorem eval_length (t : Fin 3 → ℤ) (T : PTile) (j : Fin 3) :
    eval t (pLength T j) = normSq (delta (evalPoint t (T j)) (evalPoint t (T (j+1)))) := by
  simp [pLength, pNormSq, normSq]

theorem eval_angle (t : Fin 3 → ℤ) (a b c d : PPoint) :
    eval t (pAngle a b c d) = angleCollision (evalPoint t a) (evalPoint t b)
      (evalPoint t c) (evalPoint t d) := by
  simp [pAngle,pNormSq,angleCollision,normSq]

/-- An actual length collision makes the corresponding comparison polynomial zero. -/
theorem length_comparison_of_eq (t : Fin 3 → ℤ) (U V : PTile) (i j : Fin 3)
    (h : side (fun k => evalPoint t (U k)) i = side (fun k => evalPoint t (V k)) j) :
    eval t (pLength U i - pLength V j) = 0 := by
  rw [map_sub,eval_length,eval_length]
  exact sub_eq_zero.mpr (squaredLength_eq_of_dist_eq h)

/-- An actual angle collision makes the corresponding comparison polynomial zero. -/
theorem angle_comparison_of_eq (t : Fin 3 → ℤ) (U V : PTile) (i j : Fin 3)
    (h : angleAt (fun k => evalPoint t (U k)) i = angleAt (fun k => evalPoint t (V k)) j) :
    eval t (pAngle (pDelta (U i) (U (i+1))) (pDelta (U i) (U (i+2)))
      (pDelta (V j) (V (j+1))) (pDelta (V j) (V (j+2)))) = 0 := by
  simp only [eval_angle,eval_delta]
  apply angleCollision_zero_of_eq
  rw [toComplex_delta,toComplex_delta,toComplex_delta,toComplex_delta]
  exact h

end LatticeTiling
end
end

/-! ## Seed -/
section
namespace LatticeTiling

open OMA.S_mo_307130

def seed : Tile := ![(0,0),(4,0),(1,2)]

theorem seed_area : 0 < signedArea seed := by decide

theorem seed_sides_distinct {i j : Fin 3} (h : i ≠ j) : side seed i ≠ side seed j := by
  intro he
  have hz := squaredLength_eq_of_dist_eq he
  fin_cases i <;> fin_cases j <;> first | exact h rfl | exact (by decide : _ ≠ _) hz

theorem seed_angles_distinct {i j : Fin 3} (h : i ≠ j) :
    angleAt seed i ≠ angleAt seed j := by
  intro he
  have hz : angleCollision (delta (seed i) (seed (i+1))) (delta (seed i) (seed (i+2)))
        (delta (seed j) (seed (j+1))) (delta (seed j) (seed (j+2))) = 0 := by
    apply angleCollision_zero_of_eq
    rw [toComplex_delta,toComplex_delta,toComplex_delta,toComplex_delta]
    exact he
  fin_cases i <;> fin_cases j <;> first | exact h rfl | exact (by decide : _ ≠ _) hz

theorem angle_acute_of_dot_pos {a b : LatticePoint} (h : 0 < dot a b) :
    InnerProductGeometry.angle (toComplex a) (toComplex b) < Real.pi/2 := by
  have hh : 0 < (dot a b : ℝ) := by exact_mod_cast h
  rw [dot_cast] at hh
  have ha : toComplex a ≠ 0 := by
    intro h₀
    simp [h₀] at hh
  have hb : toComplex b ≠ 0 := by
    intro h₀
    simp [h₀] at hh
  unfold InnerProductGeometry.angle
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos hh (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))

theorem seed_angles_acute (i : Fin 3) : angleAt seed i < Real.pi/2 := by
  have h : 0 < dot (delta (seed i) (seed (i+1))) (delta (seed i) (seed (i+2))) := by
    fin_cases i <;> decide
  have H := angle_acute_of_dot_pos h
  rw [toComplex_delta,toComplex_delta] at H
  exact H

theorem seed_supplement_avoids (i j : Fin 3) : Real.pi - angleAt seed i ≠ angleAt seed j := by
  have hi := seed_angles_acute i
  have hj := seed_angles_acute j
  linarith

end LatticeTiling
end

/-! ## AreaPolynomial -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

theorem area_piece_eval (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    eval t (pArea (piecePoly T i)) = t (i+1) * (1+t i) * signedArea T := by
  rw [eval_area]
  have hh : (fun j => evalPoint t (piecePoly T i j)) = nextPiece T t i := by
    funext j
    exact eval_piecePoly T t i j
  rw [hh]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [← orient_vertices, ← orient_vertices]
  change orient (vertex (outerTile T t) i) (vertex (outerTile T t) (i+1)) (vertex T (i+1)) = _
  rw [vertex_outer,vertex_outer,orientation_first_piece]
  have h : orient (vertex T i) (vertex T (i+1)) (vertex T (i+1+1)) =
      orient (vertex T 0) (vertex T 1) (vertex T 2) := by
    fin_cases i
    · rfl
    · exact (cross_cyclic _ _ _).symm
    · exact cross_cyclic _ _ _
  rw [h]

theorem area_old_nonzero (T : Tile) (K : ℤ) (hK : K ≠ 0) (i : Fin 3) :
    pArea (piecePoly T i) - C K ≠ 0 := by
  intro h
  have H := congrArg (eval (fun _ : Fin 3 => (0 : ℤ))) h
  simp only [map_sub,map_zero,eval_C,area_piece_eval,zero_mul,zero_sub,neg_eq_zero] at H
  exact hK H

theorem area_cross_nonzero (T : Tile) (hT : 0 < signedArea T)
    {i j : Fin 3} (hij : i ≠ j) :
    pArea (piecePoly T i) - pArea (piecePoly T j) ≠ 0 := by
  intro hh
  let t : Fin 3 → ℤ := fun k => if k=i+1 then 0 else 1
  have hi : t (i+1) = 0 := by simp [t]
  have hj : t (j+1) = 1 := by
    have h : j+1 ≠ i+1 := fun h => hij (add_right_cancel h).symm
    simp [t,h]
  have hp : 0 < 1+t j := by dsimp [t]; split <;> decide
  have h := congrArg (eval t) hh
  simp only [map_sub, map_zero,area_piece_eval,hi,hj,zero_mul,one_mul,zero_sub,neg_eq_zero] at h
  exact (ne_of_gt (mul_pos hp hT)) h

end LatticeTiling
end

/-! ## AngleStructure -/
section
namespace LatticeTiling

open OMA.S_mo_307130 InnerProductGeometry

theorem fixed_angle_at_corner (A B C : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    angle (extend A B a - B) (extend B C b - B) =
      Real.pi - angle (C-B) (A-B) := by
  have h₁ : extend A B a - B = (1+a) • (A-B) := by unfold extend; module
  have h₂ : extend B C b - B = b • (-(C-B)) := by unfold extend; module
  rw [h₁,h₂,angle_smul_left_of_pos _ _ (by linarith),angle_smul_right_of_pos _ _ hb,
    angle_neg_right,angle_comm (A-B) (C-B)]

/-- The one constant angle in a new triangle is exactly the supplement
of the corresponding old outer corner angle. -/
theorem fixed_piece_angle (T : Tile) (t : Fin 3 → ℤ) (ht : ∀ i, 0 < t i) (i : Fin 3) :
    angleAt (nextPiece T t i) 2 = Real.pi - angleAt T (i+1) := by
  unfold angleAt
  change angle (vertex (outerTile T t) i - vertex T (i+1))
    (vertex (outerTile T t) (i+1) - vertex T (i+1)) = _
  rw [vertex_outer,vertex_outer,fixed_angle_at_corner _ _ _
    (by exact_mod_cast ht i) (by exact_mod_cast ht (i+1))]
  congr 2
  have h : ∀ j : Fin 3, j+1+2 = j := by decide
  rw [h]

end LatticeTiling
end

/-! ## LengthPolynomial -/
section
namespace LatticeTiling

open MvPolynomial OMA.S_mo_307130

def addPoint (a b : LatticePoint) : LatticePoint := (a.1+b.1,a.2+b.2)
def scalePoint (s : ℤ) (a : LatticePoint) : LatticePoint := (s*a.1,s*a.2)
def spike (k : Fin 3) (s : ℤ) : Fin 3 → ℤ := fun i => if i = k then s else 0

theorem square_affine_second_difference (u v : LatticePoint) :
    normSq (addPoint u v) + normSq (addPoint u (scalePoint (-1) v)) -
      2*normSq u = 2*normSq v := by
  unfold normSq dot addPoint scalePoint
  ring

noncomputable def secondDifference (p : Poly) (k : Fin 3) : ℤ :=
  eval (spike k 1) p + eval (spike k (-1)) p - 2*eval (spike k 0) p

theorem poly_ne_of_secondDifference_ne {p q : Poly} (k : Fin 3)
    (h : secondDifference p k ≠ secondDifference q k) : p-q ≠ 0 :=
  fun hz => h (congrArg (fun p => secondDifference p k) (sub_eq_zero.mp hz))

def driftOuter (T : Tile) (k i : Fin 3) : LatticePoint :=
  if i=k then delta (T (i+1)) (T i) else (0,0)

def basePiece (T : Tile) (i : Fin 3) : Tile := ![T i,T (i+1),T (i+1)]

def driftPiece (T : Tile) (i k : Fin 3) : Tile :=
  ![driftOuter T k i,driftOuter T k (i+1),(0,0)]

theorem outer_spike (T : Tile) (i k : Fin 3) (s : ℤ) :
    outerTile T (spike k s) i = addPoint (T i) (scalePoint s (driftOuter T k i)) := by
  by_cases hi : i=k <;>
    apply Prod.ext <;> simp [outerTile,spike,driftOuter,extendLattice,addPoint,scalePoint,hi,delta] <;> ring

theorem piece_spike (T : Tile) (i j k : Fin 3) (s : ℤ) :
    nextPiece T (spike k s) i j =
      addPoint (basePiece T i j) (scalePoint s (driftPiece T i k j)) := by
  fin_cases j
  · exact outer_spike T i k s
  · exact outer_spike T (i+1) k s
  · simp [nextPiece,basePiece,driftPiece,addPoint,scalePoint]

theorem length_spike (T : Tile) (i j k : Fin 3) (s : ℤ) :
    eval (spike k s) (pLength (piecePoly T i) j) =
      normSq (addPoint (delta (basePiece T i j) (basePiece T i (j+1)))
        (scalePoint s (delta (driftPiece T i k j) (driftPiece T i k (j+1))))) := by
  rw [eval_length,eval_piecePoly,eval_piecePoly,piece_spike,piece_spike]
  congr 1
  apply Prod.ext <;> simp [delta,addPoint,scalePoint] <;> ring

/-- The second difference detects whether a new edge genuinely depends on a
coordinate: it is twice the squared length of the difference of corner drifts. -/
theorem length_secondDifference (T : Tile) (i j k : Fin 3) :
    secondDifference (pLength (piecePoly T i) j) k =
      2*normSq (delta (driftPiece T i k j) (driftPiece T i k (j+1))) := by
  unfold secondDifference
  rw [length_spike,length_spike,length_spike]
  simp only [scalePoint,one_mul,zero_mul]
  change normSq (addPoint _ _) + normSq (addPoint _ (scalePoint (-1) _)) -
    2*normSq (addPoint _ (0,0)) = _
  rw [show ∀ a : LatticePoint, addPoint a (0,0) = a from by
    intro a; apply Prod.ext <;> simp [addPoint]]
  exact square_affine_second_difference _ _

end LatticeTiling
end

/-! ## LengthAvoidance -/
section
namespace LatticeTiling

open MvPolynomial OMA.S_mo_307130

theorem normSq_zero (p : LatticePoint) : normSq p = 0 ↔ p = (0,0) := by
  rcases p with ⟨a,b⟩
  change a*a+b*b = 0 ↔ (a,b) = (0,0)
  constructor
  · intro h
    have ha : a*a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b*b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    exact Prod.ext (mul_self_eq_zero.mp ha) (mul_self_eq_zero.mp hb)
  · rintro h
    cases h
    rfl

theorem delta_zero (a b : LatticePoint) : delta a b = (0,0) ↔ b = a := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
  · rintro rfl
    simp [delta]

theorem adjacent_distinct (T : Tile) (h : 0 < signedArea T) (i : Fin 3) :
    T i ≠ T (i+1) := by
  intro hh
  have hz : signedArea T = 0 := by
    fin_cases i
    · change T 0 = T 1 at hh
      simp [signedArea, ← hh]
    · change T 1 = T 2 at hh
      simp [signedArea, ← hh] ; ring
    · change T 2 = T 0 at hh
      simp [signedArea, hh]
  omega

def lengthUses (i j k : Fin 3) : Prop :=
  if j=0 then k=i ∨ k=i+1 else if j=1 then k=i+1 else k=i

instance (i j k : Fin 3) : Decidable (lengthUses i j k) := by
  unfold lengthUses
  infer_instance

theorem length_secondDifference_zero (T : Tile) (h : 0 < signedArea T) (i j k : Fin 3) :
    secondDifference (pLength (piecePoly T i) j) k = 0 ↔ ¬ lengthUses i j k := by
  rw [length_secondDifference, mul_eq_zero, or_iff_right (by decide : (2 : ℤ) ≠ 0),
    normSq_zero, delta_zero]
  have h0 : delta (T 1) (T 0) ≠ (0,0) :=
    fun h' => adjacent_distinct T h 0 ((delta_zero _ _).mp h')
  have h1 : delta (T 2) (T 1) ≠ (0,0) :=
    fun h' => adjacent_distinct T h 1 ((delta_zero _ _).mp h')
  have h2 : delta (T 0) (T 2) ≠ (0,0) :=
    fun h' => adjacent_distinct T h 2 ((delta_zero _ _).mp h')
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [lengthUses, driftPiece, driftOuter, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

private theorem has_length_parameter (i j : Fin 3) : ∃ k, lengthUses i j k := by
  have h : ∀ i j : Fin 3, ∃ k, lengthUses i j k := by decide
  exact h i j

private theorem separate_length_support (i j i' j' : Fin 3) (h : i ≠ i') :
    (∃ k, lengthUses i j k ∧ ¬ lengthUses i' j' k) ∨
    (∃ k, lengthUses i' j' k ∧ ¬ lengthUses i j k) ∨
    (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) := by
  have hs : ∀ i j i' j' : Fin 3, i ≠ i' →
    (∃ k, lengthUses i j k ∧ ¬ lengthUses i' j' k) ∨
    (∃ k, lengthUses i' j' k ∧ ¬ lengthUses i j k) ∨
    (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) := by decide
  exact hs i j i' j' h

theorem length_old_nonzero (T : Tile) (h : 0 < signedArea T) (i j : Fin 3) (c : ℤ) :
    pLength (piecePoly T i) j - C c ≠ 0 := by
  obtain ⟨k,hk⟩ := has_length_parameter i j
  apply poly_ne_of_secondDifference_ne k
  have hc : secondDifference (C c) k = 0 := by
    simp only [secondDifference, eval_C]
    ring
  rw [hc]
  exact fun hz => (length_secondDifference_zero T h i j k).mp hz hk

private theorem length_at_origin (T : Tile) (i j : Fin 3) :
    eval (fun _ : Fin 3 => (0 : ℤ)) (pLength (piecePoly T i) j) =
      normSq (delta (basePiece T i j) (basePiece T i (j+1))) := by
  have h : (fun _ : Fin 3 => (0 : ℤ)) = spike 0 0 := by
    funext x
    simp [spike]
  rw [h, length_spike]
  simp [addPoint,scalePoint]

private theorem length_at_origin_short (T : Tile) (i : Fin 3) :
    eval (fun _ : Fin 3 => (0 : ℤ)) (pLength (piecePoly T i) 1) = 0 := by
  rw [length_at_origin]
  change normSq (delta (T (i+1)) (T (i+1))) = 0
  simp [normSq,dot,delta]

private theorem length_at_origin_long (T : Tile) (h : 0 < signedArea T) (i : Fin 3) :
    eval (fun _ : Fin 3 => (0 : ℤ)) (pLength (piecePoly T i) 2) ≠ 0 := by
  rw [length_at_origin]
  change normSq (delta (T (i+1)) (T i)) ≠ 0
  rw [ne_eq,normSq_zero,delta_zero]
  exact adjacent_distinct T h i

theorem length_new_nonzero (T : Tile) (hT : 0 < signedArea T) {i i' : Fin 3} (h : i ≠ i')
    (j j' : Fin 3) : pLength (piecePoly T i) j - pLength (piecePoly T i') j' ≠ 0 := by
  rcases separate_length_support i j i' j' h with ⟨k,hk,hk'⟩ | ⟨k,hk,hk'⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply poly_ne_of_secondDifference_ne k
    rw [(length_secondDifference_zero T hT i' j' k).mpr hk']
    exact fun hz => (length_secondDifference_zero T hT i j k).mp hz hk
  · apply poly_ne_of_secondDifference_ne k
    rw [(length_secondDifference_zero T hT i j k).mpr hk']
    exact fun hz => (length_secondDifference_zero T hT i' j' k).mp hz.symm hk
  · intro hz
    have hh := congrArg (eval (fun _ : Fin 3 => (0 : ℤ))) (sub_eq_zero.mp hz)
    rw [length_at_origin_short] at hh
    exact length_at_origin_long T hT i' hh.symm
  · intro hz
    have hh := congrArg (eval (fun _ : Fin 3 => (0 : ℤ))) (sub_eq_zero.mp hz)
    rw [length_at_origin_short] at hh
    exact length_at_origin_long T hT i hh

end LatticeTiling
end

/-! ## LengthAreaStep -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

/-- Old squared lengths and doubled areas can be represented by finite sets
of integers. This is the family of forbidden polynomials for those features. -/
noncomputable def lengthAreaFamily (T : Tile) (ls as_ : Finset ℤ) : Finset Poly :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).product ls).image
    (fun p => pLength (piecePoly T p.1.1) p.1.2 - C p.2) ∪
  ((Finset.univ : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).filter
    (fun p => p.1.1 ≠ p.2.1)).image
    (fun p => pLength (piecePoly T p.1.1) p.1.2 - pLength (piecePoly T p.2.1) p.2.2) ∪
  ((Finset.univ : Finset (Fin 3)).product as_).image
    (fun p => pArea (piecePoly T p.1) - C p.2) ∪
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => pArea (piecePoly T p.1) - pArea (piecePoly T p.2))

theorem lengthAreaFamily_nonzero (T : Tile) (hT : 0 < signedArea T)
    {ls as_ : Finset ℤ} (ha : ∀ a ∈ as_, a ≠ 0)
    (p : Poly) (hp : p ∈ lengthAreaFamily T ls as_) : p ≠ 0 := by
  simp only [lengthAreaFamily,Finset.mem_union] at hp
  rcases hp with ((h | h) | h) | h
  · obtain ⟨⟨⟨i,j⟩,a⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact length_old_nonzero T hT i j a
  · obtain ⟨⟨⟨i,j⟩,⟨i',j'⟩⟩,hm,rfl⟩ := Finset.mem_image.mp h
    exact length_new_nonzero T hT (Finset.mem_filter.mp hm).2 j j'
  · obtain ⟨⟨i,a⟩,hm,rfl⟩ := Finset.mem_image.mp h
    exact area_old_nonzero T a (ha a (Finset.mem_product.mp hm).2) i
  · obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
    exact area_cross_nonzero T hT (Finset.mem_filter.mp hm).2

def sideKey (T : Tile) (i : Fin 3) : ℤ := normSq (delta (T i) (T (i+1)))

theorem length_piece_eval (T : Tile) (t : Fin 3 → ℤ) (i j : Fin 3) :
    eval t (pLength (piecePoly T i) j) = sideKey (nextPiece T t i) j := by
  rw [eval_length,eval_piecePoly,eval_piecePoly]
  rfl

/-- Without yet imposing angle constraints, every stage can add three
pieces whose lengths and areas are fresh and whose hull covers the square.
An extra family of nonzero polynomials can be required simultaneously. -/
theorem grow_with_length_area (T : Tile) (hT : 0 < signedArea T) (r : ℝ) (hr : 0 ≤ r)
    (ls as_ : Finset ℤ) (ha : ∀ a ∈ as_, a ≠ 0)
    (extra : Finset Poly) (he : ∀ p ∈ extra, p ≠ 0) :
    ∃ t : Fin 3 → ℤ, (∀ i, 0 < t i) ∧
      (∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → z ∈ region (outerTile T t)) ∧
      (∀ p ∈ extra, eval t p ≠ 0) ∧
      (∀ i j, sideKey (nextPiece T t i) j ∉ ls) ∧
      (∀ i i', i ≠ i' → ∀ j j', sideKey (nextPiece T t i) j ≠ sideKey (nextPiece T t i') j') ∧
      (∀ i, signedArea (nextPiece T t i) ∉ as_) ∧
      (∀ i i', i ≠ i' → signedArea (nextPiece T t i) ≠ signedArea (nextPiece T t i')) := by
  classical
  let F := lengthAreaFamily T ls as_
  obtain ⟨t,ht,havoid,hcover⟩ := exists_growing_avoiding_extension T hT r hr (F ∪ extra) (by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact lengthAreaFamily_nonzero T hT ha p hp
    · exact he p hp)
  have hF : ∀ p ∈ F, eval t p ≠ 0 := fun p hp => havoid p (Finset.mem_union.mpr (Or.inl hp))
  refine ⟨t,ht,hcover,fun p hp => havoid p (Finset.mem_union.mpr (Or.inr hp)),?_,?_,?_,?_⟩
  · intro i j hh
    have hmem : pLength (piecePoly T i) j - C (sideKey (nextPiece T t i) j) ∈ F := by
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨((i,j),_),Finset.mem_product.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩))))))
    exact hF _ hmem (by simp [length_piece_eval])
  · intro i i' hi j j' hh
    have hmem : pLength (piecePoly T i) j - pLength (piecePoly T i') j' ∈ F := by
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨((i,j),(i',j')),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩))))))
    exact hF _ hmem (by simp [length_piece_eval,hh])
  · intro i hh
    have hmem : pArea (piecePoly T i) - C (signedArea (nextPiece T t i)) ∈ F := by
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(i,_),Finset.mem_product.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩))))
    exact hF _ hmem (by
      rw [map_sub,eval_C,eval_area]
      apply sub_eq_zero.mpr
      congr 1
      funext j
      exact eval_piecePoly T t i j)
  · intro i i' hi hh
    have hmem : pArea (piecePoly T i) - pArea (piecePoly T i') ∈ F := by
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(i,i'),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩))
    have ee (k : Fin 3) : eval t (pArea (piecePoly T k)) = signedArea (nextPiece T t k) := by
      rw [eval_area]
      congr 1
      funext j
      exact eval_piecePoly T t k j
    exact hF _ hmem (by simp [ee,hh])

end LatticeTiling
end

/-! ## AngleCompare -/
section
namespace LatticeTiling

open InnerProductGeometry

/-- A numerator and squared denominator for the cosine of a lattice angle. -/
abbrev AngleKey := ℤ × ℤ

def angleKey (a b : LatticePoint) : AngleKey :=
  (dot a b, normSq a * normSq b)

def sameAngleKey (u v : AngleKey) : Prop :=
  u.1 ^ 2 * v.2 = v.1 ^ 2 * u.2 ∧ 0 ≤ u.1 * v.1

instance (u v : AngleKey) : Decidable (sameAngleKey u v) := by
  unfold sameAngleKey
  infer_instance

def supplementaryKey (u : AngleKey) : AngleKey := (-u.1,u.2)

private theorem toComplex_ne_zero {p : LatticePoint} (h : p ≠ (0,0)) : toComplex p ≠ 0 := by
  intro H
  apply h
  have hr := congrArg Complex.re H
  have hi := congrArg Complex.im H
  apply Prod.ext
  · change p.1 = 0
    exact_mod_cast (show (p.1 : ℝ) = 0 from hr)
  · change p.2 = 0
    exact_mod_cast (show (p.2 : ℝ) = 0 from hi)

private theorem equal_of_equal_squares_of_product_nonneg {x y : ℝ}
    (hs : x^2 = y^2) (hxy : 0 ≤ x*y) : x=y := by
  have h : (x-y)*(x+y)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have hy : y = -x := by linarith only [h]
    rw [hy] at hxy
    have h0 : x*x = 0 := by nlinarith [mul_self_nonneg x]
    rw [hy,mul_self_eq_zero.mp h0,neg_zero]

/-- The signed comparison, unlike its squared-only counterpart, distinguishes
an angle from its supplement whenever the two angles differ. -/
theorem sameAngleKey_iff {a b c d : LatticePoint}
    (ha : a ≠ (0,0)) (hb : b ≠ (0,0)) (hc : c ≠ (0,0)) (hd : d ≠ (0,0)) :
    sameAngleKey (angleKey a b) (angleKey c d) ↔
      angle (toComplex a) (toComplex b) = angle (toComplex c) (toComplex d) := by
  let X := ‖toComplex a‖ * ‖toComplex b‖
  let Y := ‖toComplex c‖ * ‖toComplex d‖
  have hX : 0 < X := mul_pos (norm_pos_iff.mpr (toComplex_ne_zero ha))
    (norm_pos_iff.mpr (toComplex_ne_zero hb))
  have hY : 0 < Y := mul_pos (norm_pos_iff.mpr (toComplex_ne_zero hc))
    (norm_pos_iff.mpr (toComplex_ne_zero hd))
  have eX : ((normSq a * normSq b : ℤ) : ℝ) = X^2 := by
    rw [Int.cast_mul,normSq_cast,normSq_cast]
    dsimp [X]
    ring
  have eY : ((normSq c * normSq d : ℤ) : ℝ) = Y^2 := by
    rw [Int.cast_mul,normSq_cast,normSq_cast]
    dsimp [Y]
    ring
  have eqcos :
      Real.cos (angle (toComplex a) (toComplex b)) =
        Real.cos (angle (toComplex c) (toComplex d)) ↔
      (dot a b : ℝ)*Y = (dot c d : ℝ)*X := by
    rw [cos_angle,cos_angle,← dot_cast,← dot_cast]
    exact div_eq_div_iff (ne_of_gt hX) (ne_of_gt hY)
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₁' : (((dot a b : ℤ) : ℝ)*Y)^2 = (((dot c d : ℤ) : ℝ)*X)^2 := by
      have hr := congrArg (fun z : ℤ => (z : ℝ)) h₁
      change (((dot a b)^2 * (normSq c * normSq d) : ℤ) : ℝ) =
        (((dot c d)^2 * (normSq a * normSq b) : ℤ) : ℝ) at hr
      push_cast at hr
      have ex : (normSq a : ℝ) * (normSq b : ℝ) = X^2 := by simpa only [Int.cast_mul] using eX
      have ey : (normSq c : ℝ) * (normSq d : ℝ) = Y^2 := by simpa only [Int.cast_mul] using eY
      rw [ex,ey] at hr
      simpa only [mul_pow] using hr
    have h₂' : 0 ≤ ((dot a b : ℝ)*Y)*((dot c d : ℝ)*X) := by
      have h : 0 ≤ (dot a b : ℝ)*(dot c d : ℝ) := by exact_mod_cast h₂
      calc
        _ = ((dot a b : ℝ)*(dot c d : ℝ))*(Y*X) := by ring
        _ ≥ 0 := mul_nonneg h (mul_nonneg hY.le hX.le)
    apply Real.injOn_cos ⟨angle_nonneg _ _,angle_le_pi _ _⟩
      ⟨angle_nonneg _ _,angle_le_pi _ _⟩
    exact eqcos.mpr (equal_of_equal_squares_of_product_nonneg h₁' h₂')
  · intro h
    constructor
    · exact sub_eq_zero.mp (angleCollision_zero_of_eq h)
    · change 0 ≤ dot a b * dot c d
      suffices h' : 0 ≤ (dot a b : ℝ)*(dot c d : ℝ) by exact_mod_cast h'
      rw [dot_cast,dot_cast,← cos_angle_mul_norm_mul_norm,← cos_angle_mul_norm_mul_norm,h]
      change 0 ≤ (Real.cos (angle (toComplex c) (toComplex d))*X) *
        (Real.cos (angle (toComplex c) (toComplex d))*Y)
      rw [show ∀ z : ℝ, z*X*(z*Y) = z^2*(X*Y) from by intro z; ring]
      positivity

end LatticeTiling
end

/-! ## IntComputable -/
section
namespace LatticeTiling

open Encodable Denumerable

private theorem ofNat_int_decode (n : ℕ) :
    Denumerable.ofNat ℤ n = if n.bodd then Int.negSucc n.div2 else Int.ofNat n.div2 := by
  change Equiv.intEquivNat.symm n = _
  cases h : n.bodd <;>
    simp [Equiv.intEquivNat, Equiv.natSumNatEquivNat_symm_apply, Equiv.intEquivNatSumNat, h]

theorem int_ofNat_prim : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact Primrec.nat_double.of_eq (fun n => by
    change 2*n = Equiv.intEquivNat (Int.ofNat n)
    rfl)

theorem int_negSucc_prim : Primrec Int.negSucc := by
  apply Primrec.encode_iff.mp
  exact Primrec.nat_double_succ.of_eq (fun n => by
    change 2*n+1 = Equiv.intEquivNat (Int.negSucc n)
    rfl)

theorem nat_difference_prim : Primrec₂ Int.subNatNat := by
  change Primrec (fun p : ℕ × ℕ => Int.subNatNat p.1 p.2)
  have h : Primrec (fun p : ℕ × ℕ =>
      Nat.casesOn (motive := fun _ => ℤ) (p.2-p.1) (Int.ofNat (p.1-p.2)) Int.negSucc) :=
    Primrec.nat_casesOn (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (int_ofNat_prim.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (int_negSucc_prim.comp Primrec.snd).to₂
  exact h.of_eq (fun p => by cases e : p.2-p.1 <;> simp [Int.subNatNat,e])

theorem int_toNat_prim : Primrec Int.toNat := by
  apply Primrec.ofNat_iff.mpr
  have h := Primrec.cond Primrec.nat_bodd (Primrec.const (0 : ℕ)) Primrec.nat_div2
  exact h.of_eq (fun n => by rw [ofNat_int_decode]; cases n.bodd <;> simp)

theorem int_negToNat_prim : Primrec (fun z : ℤ => (-z).toNat) := by
  apply Primrec.ofNat_iff.mpr
  have h := Primrec.cond Primrec.nat_bodd (Primrec.succ.comp Primrec.nat_div2) (Primrec.const (0 : ℕ))
  exact h.of_eq (fun n => by rw [ofNat_int_decode]; cases n.bodd <;> simp)

theorem int_neg_prim : Primrec (fun z : ℤ => -z) := by
  apply (nat_difference_prim.comp int_negToNat_prim int_toNat_prim).of_eq
  intro z
  rw [Int.subNatNat_eq_coe]
  linarith only [Int.toNat_sub_toNat_neg z]

theorem int_add_prim : Primrec₂ (fun a b : ℤ => a + b) := by
  let P := int_toNat_prim
  let N := int_negToNat_prim
  change Primrec (fun p : ℤ × ℤ => p.1+p.2)
  apply (nat_difference_prim.comp (Primrec.nat_add.comp (P.comp Primrec.fst) (P.comp Primrec.snd))
    (Primrec.nat_add.comp (N.comp Primrec.fst) (N.comp Primrec.snd))).of_eq
  rintro ⟨a,b⟩
  rw [Int.subNatNat_eq_coe]
  push_cast
  linarith only [Int.toNat_sub_toNat_neg a,Int.toNat_sub_toNat_neg b]

theorem int_sub_prim : Primrec₂ (fun a b : ℤ => a - b) := by
  exact (int_add_prim.comp Primrec.fst (int_neg_prim.comp Primrec.snd)).to₂.of_eq
    (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem int_mul_prim : Primrec₂ (fun a b : ℤ => a * b) := by
  let P₁ := int_toNat_prim.comp (@Primrec.fst ℤ ℤ _ _)
  let P₂ := int_toNat_prim.comp (@Primrec.snd ℤ ℤ _ _)
  let N₁ := int_negToNat_prim.comp (@Primrec.fst ℤ ℤ _ _)
  let N₂ := int_negToNat_prim.comp (@Primrec.snd ℤ ℤ _ _)
  change Primrec (fun p : ℤ × ℤ => p.1*p.2)
  apply (nat_difference_prim.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp P₁ P₂) (Primrec.nat_mul.comp N₁ N₂))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp P₁ N₂) (Primrec.nat_mul.comp N₁ P₂))).of_eq
  rintro ⟨a,b⟩
  rw [Int.subNatNat_eq_coe]
  push_cast
  calc
    _ = ((a.toNat : ℤ) - ((-a).toNat : ℤ))*((b.toNat : ℤ) - ((-b).toNat : ℤ)) := by ring
    _ = a*b := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

theorem int_le_prim : PrimrecRel (fun a b : ℤ => a ≤ b) := by
  let P₁ := int_toNat_prim.comp (@Primrec.fst ℤ ℤ _ _)
  let P₂ := int_toNat_prim.comp (@Primrec.snd ℤ ℤ _ _)
  let N₁ := int_negToNat_prim.comp (@Primrec.fst ℤ ℤ _ _)
  let N₂ := int_negToNat_prim.comp (@Primrec.snd ℤ ℤ _ _)
  apply (Primrec.nat_le.comp (Primrec.nat_add.comp P₁ N₂) (Primrec.nat_add.comp P₂ N₁)).of_eq
  rintro ⟨a,b⟩
  have ha := Int.toNat_sub_toNat_neg a
  have hb := Int.toNat_sub_toNat_neg b
  constructor <;> omega

end LatticeTiling
end

/-! ## FeatureComputable -/
section
namespace LatticeTiling

private theorem dot_prim : Primrec₂ dot :=
  int_add_prim.comp₂
    ((int_mul_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂)
    ((int_mul_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂)

theorem normSq_prim : Primrec normSq :=
  dot_prim.comp Primrec.id Primrec.id

theorem delta_prim : Primrec₂ delta := by
  change Primrec (fun p : LatticePoint × LatticePoint =>
    (p.2.1 - p.1.1, p.2.2 - p.1.2))
  exact (int_sub_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).pair
    (int_sub_prim.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

theorem angleKey_prim : Primrec₂ angleKey := by
  change Primrec (fun p : LatticePoint × LatticePoint =>
    (dot p.1 p.2,normSq p.1 * normSq p.2))
  exact (show Primrec (fun p : LatticePoint × LatticePoint => dot p.1 p.2) from dot_prim).pair (int_mul_prim.comp (normSq_prim.comp Primrec.fst) (normSq_prim.comp Primrec.snd))

theorem supplementaryKey_prim : Primrec supplementaryKey :=
  (int_neg_prim.comp Primrec.fst).pair Primrec.snd

private theorem sq_prim : Primrec (fun x : ℤ => x ^ 2) :=
  (int_mul_prim.comp Primrec.id Primrec.id).of_eq (fun z => (pow_two z).symm)

theorem sameAngleKey_prim : PrimrecRel sameAngleKey := by
  let u := @Primrec.fst AngleKey AngleKey _ _
  let v := @Primrec.snd AngleKey AngleKey _ _
  have p₁ := int_mul_prim.comp (sq_prim.comp (Primrec.fst.comp u)) (Primrec.snd.comp v)
  have p₂ := int_mul_prim.comp (sq_prim.comp (Primrec.fst.comp v)) (Primrec.snd.comp u)
  have pp := int_mul_prim.comp (Primrec.fst.comp u) (Primrec.fst.comp v)
  exact (Primrec.eq.comp p₁ p₂).and (int_le_prim.comp (Primrec.const 0) pp)

end LatticeTiling
end

/-! ## AngleWitness -/
section
namespace LatticeTiling

/-- Three positive test values suffice to detect the nonconstant fixed-ray ratio. -/
theorem fixed_ray_finite_witness (a w d : ℝ × ℝ) (ha : a ≠ (0,0))
    (hd : prodDet w d ≠ 0) (k : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 3 ∧
      prodDot a (ray w d n) ^ 2 ≠ k * prodDot (ray w d n) (ray w d n) := by
  by_contra! H
  have h₁ := H 1 (by decide) (by decide)
  have h₂ := H 2 (by decide) (by decide)
  have h₃ := H 3 (by decide) (by decide)
  obtain ⟨s,hs⟩ := fixed_ray_varies a w d ha hd k
  apply hs
  unfold prodDot ray at h₁ h₂ h₃ ⊢
  norm_num at h₁ h₂ h₃
  linear_combination ((s-2)*(s-3)/2)*h₁ - ((s-1)*(s-3))*h₂ + ((s-1)*(s-2)/2)*h₃

/-- Five positive test values detect the nonconstant ratio at a moving vertex. -/
theorem moving_vertex_finite_witness (a b d : ℝ × ℝ) (hd : d ≠ (0,0))
    (hab : prodDet a b ≠ 0) (k : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 ∧
      prodDot (ray a d n) (ray b d n) ^ 2 ≠
        k * (prodDot (ray a d n) (ray a d n) * prodDot (ray b d n) (ray b d n)) := by
  by_contra! H
  have h₁ := H 1 (by decide) (by decide)
  have h₂ := H 2 (by decide) (by decide)
  have h₃ := H 3 (by decide) (by decide)
  have h₄ := H 4 (by decide) (by decide)
  have h₅ := H 5 (by decide) (by decide)
  obtain ⟨s,hs⟩ := moving_vertex_varies a b d hd hab k
  apply hs
  unfold prodDot ray at h₁ h₂ h₃ h₄ h₅ ⊢
  norm_num at h₁ h₂ h₃ h₄ h₅
  linear_combination ((s-2)*(s-3)*(s-4)*(s-5)/24)*h₁ -
    ((s-1)*(s-3)*(s-4)*(s-5)/6)*h₂ +
    ((s-1)*(s-2)*(s-4)*(s-5)/4)*h₃ -
    ((s-1)*(s-2)*(s-3)*(s-5)/6)*h₄ +
    ((s-1)*(s-2)*(s-3)*(s-4)/24)*h₅

end LatticeTiling
end

/-! ## AngleNormalize -/
section
namespace LatticeTiling

open OMA.S_mo_307130

def squareAngleKey (a b : LatticePoint) : ℤ × ℤ :=
  (dot a b ^ 2,normSq a * normSq b)

def tileSquareAngleKey (T : Tile) (j : Fin 3) : ℤ × ℤ :=
  squareAngleKey (delta (T j) (T (j+1))) (delta (T j) (T (j+2)))

def edgeU (T : Tile) (i : Fin 3) : LatticePoint := delta (T i) (T (i+1))
def edgeV (T : Tile) (i : Fin 3) : LatticePoint := delta (T (i+1+1)) (T (i+1))
def diagonalUV (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) : LatticePoint :=
  addPoint (scalePoint (1+t i) (edgeU T i)) (scalePoint (t (i+1)) (edgeV T i))

/-- At the two new endpoints each squared-cosine key is the key of the
same diagonal against a fixed old edge, times a scalar. -/
theorem normalized_new_first (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    tileSquareAngleKey (nextPiece T t i) 0 =
      scalePoint ((1+t i)^2) (squareAngleKey (edgeU T i) (diagonalUV T t i)) := by
  change squareAngleKey (delta (outerTile T t i) (outerTile T t (i+1)))
    (delta (outerTile T t i) (T (i+1))) = _
  apply Prod.ext <;>
    simp only [squareAngleKey,scalePoint,normSq,dot,outerTile,extendLattice,delta,
      diagonalUV,edgeU,edgeV,addPoint] <;> ring

theorem normalized_new_second (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    tileSquareAngleKey (nextPiece T t i) 1 =
      scalePoint ((t (i+1))^2) (squareAngleKey (edgeV T i) (diagonalUV T t i)) := by
  change squareAngleKey (delta (outerTile T t (i+1)) (T (i+1)))
    (delta (outerTile T t (i+1)) (outerTile T t i)) = _
  apply Prod.ext <;>
    simp only [squareAngleKey,scalePoint,normSq,dot,outerTile,extendLattice,delta,
      diagonalUV,edgeU,edgeV,addPoint] <;> ring

theorem normalized_new_fixed (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    tileSquareAngleKey (nextPiece T t i) 2 =
      scalePoint (((1+t i)*t (i+1))^2) (squareAngleKey (edgeU T i) (edgeV T i)) := by
  change squareAngleKey (delta (T (i+1)) (outerTile T t i))
    (delta (T (i+1)) (outerTile T t (i+1))) = _
  apply Prod.ext <;>
    simp only [squareAngleKey,scalePoint,normSq,dot,outerTile,extendLattice,delta,
      edgeU,edgeV] <;> ring

def crossZ (a b : LatticePoint) : ℤ := a.1*b.2-a.2*b.1

theorem cross_edges (T : Tile) (i : Fin 3) :
    crossZ (edgeU T i) (edgeV T i) = -signedArea T := by
  fin_cases i
  · change crossZ (delta (T 0) (T 1)) (delta (T 2) (T 1)) = _
    simp only [signedArea,crossZ,delta]
    ring
  · change crossZ (delta (T 1) (T 2)) (delta (T 0) (T 2)) = _
    simp only [signedArea,crossZ,delta]
    ring
  · change crossZ (delta (T 2) (T 0)) (delta (T 1) (T 0)) = _
    simp only [signedArea,crossZ,delta]
    ring

end LatticeTiling
end

/-! ## NewAngleWitness -/
section
namespace LatticeTiling

open OMA.S_mo_307130

def keyCross (a b : ℤ × ℤ) : ℤ := a.1*b.2-b.1*a.2

theorem keyCross_scale_left (c : ℤ) (a b : ℤ × ℤ) :
    keyCross (scalePoint c a) b = c * keyCross a b := by
  simp only [keyCross,scalePoint]
  ring

def rpoint (p : LatticePoint) : ℝ × ℝ := (p.1,p.2)

theorem rpoint_ne_zero {p : LatticePoint} (h : p ≠ (0,0)) : rpoint p ≠ (0,0) := by
  intro hh
  apply h
  exact Prod.ext (by exact_mod_cast (show (p.1 : ℝ) = 0 from congrArg Prod.fst hh))
    (by exact_mod_cast (show (p.2 : ℝ) = 0 from congrArg Prod.snd hh))

theorem lattice_ray_witness (a w d : LatticePoint) (q : ℤ × ℤ)
    (ha : a ≠ (0,0)) (hd : crossZ w d ≠ 0) (hq : q.2 ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 3 ∧
      keyCross (squareAngleKey a (addPoint w (scalePoint n d))) q ≠ 0 := by
  have hd' : prodDet (rpoint w) (rpoint d) ≠ 0 := by
    have h : (crossZ w d : ℝ) ≠ 0 := by exact_mod_cast hd
    simpa [crossZ,prodDet,rpoint] using h
  let c : ℝ := ((q.1 : ℝ) * prodDot (rpoint a) (rpoint a)) / (q.2 : ℝ)
  obtain ⟨n,hn,hn',hh⟩ := fixed_ray_finite_witness
    (rpoint a) (rpoint w) (rpoint d) (rpoint_ne_zero ha) hd' c
  refine ⟨n,hn,hn',?_⟩
  intro h
  apply hh
  unfold c
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by exact_mod_cast hq)).mpr
  have hh' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [keyCross,squareAngleKey,normSq,dot,addPoint,scalePoint,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_zero] at hh'
  simp only [prodDot,ray,rpoint]
  nlinarith only [hh']

def probe (k : Fin 3) (n : ℕ) : Fin 3 → ℤ := fun i => if i=k then n else 1

theorem probe_positive (k : Fin 3) {n : ℕ} (h : 1 ≤ n) (i : Fin 3) : 0 < probe k n i := by
  unfold probe
  split
  · exact_mod_cast Nat.zero_lt_of_lt h
  · decide

private theorem index_ne_next (i : Fin 3) : i ≠ i+1 :=
  (by decide : ∀ i : Fin 3, i ≠ i+1) i

private theorem diagonal_probe_first (T : Tile) (i : Fin 3) (n : ℕ) :
    diagonalUV T (probe i n) i =
      addPoint (addPoint (edgeU T i) (edgeV T i)) (scalePoint n (edgeU T i)) := by
  have hi := (index_ne_next i).symm
  unfold diagonalUV
  apply Prod.ext <;> simp [probe,hi,addPoint,scalePoint] <;> ring

private theorem diagonal_probe_second (T : Tile) (i : Fin 3) (n : ℕ) :
    diagonalUV T (probe (i+1) n) i =
      addPoint (scalePoint 2 (edgeU T i)) (scalePoint n (edgeV T i)) := by
  simp [diagonalUV,probe,index_ne_next i]

/-- Either variable in a new triangle's two nonconstant angles can be
adjusted while the other is held at 1 to avoid any specified squared angle. -/
theorem new_angle_avoids_fixed (T : Tile) (hT : 0 < signedArea T)
    (i j k : Fin 3) (hj : j ≠ 2) (hk : k=i ∨ k=i+1)
    (q : ℤ × ℤ) (hq : q.2 ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 3 ∧
      keyCross (tileSquareAngleKey (nextPiece T (probe k n) i) j) q ≠ 0 := by
  let U := edgeU T i
  let V := edgeV T i
  have hd : crossZ U V ≠ 0 := by
    change crossZ (edgeU T i) (edgeV T i) ≠ 0
    rw [cross_edges]
    omega
  have haU : U ≠ (0,0) := by
    intro h
    apply hd
    simp [crossZ,h]
  have haV : V ≠ (0,0) := by
    intro h
    apply hd
    simp [crossZ,h]
  have hd₁ : crossZ (addPoint U V) U ≠ 0 := by
    have hh : crossZ (addPoint U V) U = -crossZ U V := by
      simp only [crossZ,addPoint]
      ring
    rwa [hh,neg_ne_zero]
  have hd₂ : crossZ (scalePoint 2 U) V ≠ 0 := by
    have hh : crossZ (scalePoint 2 U) V = 2*crossZ U V := by
      simp only [crossZ,scalePoint]
      ring
    rw [hh]
    exact mul_ne_zero (by decide) hd
  have pick (a : LatticePoint) (ha : a ≠ (0,0)) :
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 3 ∧
        keyCross (squareAngleKey a (diagonalUV T (probe k n) i)) q ≠ 0 := by
    rcases hk with rfl | rfl
    · simpa only [diagonal_probe_first] using lattice_ray_witness a (addPoint U V) U q ha hd₁ hq
    · simpa only [diagonal_probe_second] using lattice_ray_witness a (scalePoint 2 U) V q ha hd₂ hq
  have cases_j : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases cases_j j with rfl | rfl | rfl
  · obtain ⟨n,hn,hn',hc⟩ := pick U haU
    refine ⟨n,hn,hn',?_⟩
    rw [normalized_new_first,keyCross_scale_left]
    exact mul_ne_zero (pow_ne_zero _ (by have := probe_positive k hn i; omega)) hc
  · obtain ⟨n,hn,hn',hc⟩ := pick V haV
    refine ⟨n,hn,hn',?_⟩
    rw [normalized_new_second,keyCross_scale_left]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt (probe_positive k hn (i+1)))) hc
  · exact (hj rfl).elim

end LatticeTiling
end

/-! ## AngleAvoidance -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

theorem angleKey_denominator_ne_zero (T : Tile) (h : 0 < signedArea T) (j : Fin 3) :
    (tileSquareAngleKey T j).2 ≠ 0 := by
  have ha : delta (T j) (T (j+1)) ≠ (0,0) := by
    intro hh
    exact adjacent_distinct T h j ((delta_zero _ _).mp hh).symm
  have hb : delta (T j) (T (j+2)) ≠ (0,0) := by
    intro hh
    have hn : (j+2)+1 = j := (by decide : ∀ j : Fin 3, (j+2)+1=j) j
    exact adjacent_distinct T h (j+2) (by rw [hn]; exact (delta_zero _ _).mp hh)
  change normSq _ * normSq _ ≠ 0
  exact mul_ne_zero (fun he => ha ((normSq_zero _).mp he))
    (fun he => hb ((normSq_zero _).mp he))

noncomputable def pAngleAt (U V : PTile) (i j : Fin 3) : Poly :=
  pAngle (pDelta (U i) (U (i+1))) (pDelta (U i) (U (i+2)))
    (pDelta (V j) (V (j+1))) (pDelta (V j) (V (j+2)))

noncomputable def constTile (T : Tile) : PTile := fun j => constPoint (T j)

theorem eval_pAngleAt (t : Fin 3 → ℤ) (U V : PTile) (i j : Fin 3) :
    eval t (pAngleAt U V i j) =
      keyCross (tileSquareAngleKey (fun k => evalPoint t (U k)) i)
        (tileSquareAngleKey (fun k => evalPoint t (V k)) j) := by
  unfold pAngleAt
  simp only [eval_angle,eval_delta]
  rfl

theorem eval_piece_function (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    (fun j => evalPoint t (piecePoly T i j)) = nextPiece T t i := by
  funext j
  exact eval_piecePoly T t i j

theorem eval_const_function (T : Tile) (t : Fin 3 → ℤ) :
    (fun j => evalPoint t (constTile T j)) = T := by
  funext j
  exact eval_constPoint t (T j)

/-- For either variable angle in a new piece, the collision comparison to
any old tile's angle is a nonzero polynomial. -/
theorem new_angle_old_nonzero (T S : Tile)
    (hT : 0 < signedArea T) (hS : 0 < signedArea S)
    (i j k : Fin 3) (hj : j ≠ 2) :
    pAngleAt (piecePoly T i) (constTile S) j k ≠ 0 := by
  obtain ⟨n,_,_,hn⟩ := new_angle_avoids_fixed T hT i j i hj (Or.inl rfl)
    (tileSquareAngleKey S k) (angleKey_denominator_ne_zero S hS k)
  intro h
  have he := congrArg (eval (probe i n)) h
  rw [eval_pAngleAt,eval_piece_function,eval_const_function,map_zero] at he
  exact hn he

theorem probe_other_piece (T : Tile) (k i : Fin 3) (n : ℕ)
    (ha : k ≠ i) (hb : k ≠ i+1) :
    nextPiece T (probe k n) i = nextPiece T (fun _ => 1) i := by
  unfold nextPiece
  have h₁ : outerTile T (probe k n) i = outerTile T (fun _ => 1) i := by
    simp [outerTile,probe,ha.symm]
  have h₂ : outerTile T (probe k n) (i+1) = outerTile T (fun _ => 1) (i+1) := by
    simp [outerTile,probe,hb.symm]
  rw [h₁,h₂]

/-- Comparing a variable angle in one new piece with any angle in another
new piece yields a nonzero polynomial. -/
theorem new_angle_cross_nonzero (T : Tile) (hT : 0 < signedArea T)
    {i i' : Fin 3} (hi : i ≠ i') (j j' : Fin 3) (hj : j ≠ 2) :
    pAngleAt (piecePoly T i) (piecePoly T i') j j' ≠ 0 := by
  have choice : ∀ a b : Fin 3, a ≠ b →
      ∃ k : Fin 3, (k=a ∨ k=a+1) ∧ k ≠ b ∧ k ≠ b+1 := by decide
  obtain ⟨k,hk,hk₁,hk₂⟩ := choice i i' hi
  let S := nextPiece T (fun _ => 1) i'
  have hS : 0 < signedArea S := signedArea_piece_pos T (fun _ => 1) (fun _ => by decide) hT i'
  obtain ⟨n,_,_,hn⟩ := new_angle_avoids_fixed T hT i j k hj hk
    (tileSquareAngleKey S j') (angleKey_denominator_ne_zero S hS j')
  intro h
  have he := congrArg (eval (probe k n)) h
  rw [eval_pAngleAt,eval_piece_function,eval_piece_function,
    probe_other_piece T k i' n hk₁ hk₂,map_zero] at he
  exact hn he

end LatticeTiling
end

/-! ## OneStage -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

noncomputable def angleFamily (T : Tile) (past : Finset Tile) : Finset Poly :=
  (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.2 ≠ 2)).product
    (past.product (Finset.univ : Finset (Fin 3)))).image
      (fun p => pAngleAt (piecePoly T p.1.1) (constTile p.2.1) p.1.2 p.2.2) ∪
  ((Finset.univ : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).filter
    (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ 2)).image
      (fun p => pAngleAt (piecePoly T p.1.1) (piecePoly T p.2.1) p.1.2 p.2.2)

theorem angleFamily_nonzero (T : Tile) (hT : 0 < signedArea T)
    (past : Finset Tile) (hpast : ∀ S ∈ past, 0 < signedArea S)
    (p : Poly) (hp : p ∈ angleFamily T past) : p ≠ 0 := by
  simp only [angleFamily,Finset.mem_union] at hp
  rcases hp with hp | hp
  · obtain ⟨⟨⟨i,j⟩,⟨S,k⟩⟩,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hf,hs⟩ := Finset.mem_product.mp h
    exact new_angle_old_nonzero T S hT (hpast S (Finset.mem_product.mp hs).1)
      i j k (Finset.mem_filter.mp hf).2
  · obtain ⟨⟨⟨i,j⟩,⟨i',j'⟩⟩,h,rfl⟩ := Finset.mem_image.mp hp
    exact new_angle_cross_nonzero T hT (Finset.mem_filter.mp h).2.1 j j'
      (Finset.mem_filter.mp h).2.2

private theorem eval_piece_fn (T : Tile) (t : Fin 3 → ℤ) (i : Fin 3) :
    (fun j => evalPoint t (piecePoly T i j)) = nextPiece T t i := by
  funext j
  exact eval_piecePoly T t i j

private theorem eval_const_fn (T : Tile) (t : Fin 3 → ℤ) :
    (fun j => evalPoint t (constTile T j)) = T := by
  funext j
  exact eval_constPoint t (T j)

private theorem twiceArea_eq_signed {T : Tile} (h : 0 < signedArea T) :
    twiceArea T = signedArea T := abs_of_nonneg h.le

/-- Assuming the old outer hull's angle invariant, there is a growing
extension adding three fully incommensurate pieces. Further conditions can be
imposed by supplying additional nonzero polynomials. -/
theorem one_stage (T : Tile) (hT : 0 < signedArea T) (past : Finset Tile)
    (hpast : ∀ S ∈ past, 0 < signedArea S)
    (hdiff : ∀ i j : Fin 3, i ≠ j → angleAt T i ≠ angleAt T j)
    (hsupp : ∀ S ∈ past, ∀ i j : Fin 3, Real.pi - angleAt T i ≠ angleAt S j)
    (r : ℝ) (hr : 0 ≤ r)
    (extra : Finset Poly) (he : ∀ p ∈ extra, p ≠ 0) :
    ∃ t : Fin 3 → ℤ, (∀ i, 0 < t i) ∧
      (∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → z ∈ region (outerTile T t)) ∧
      (∀ p ∈ extra, eval t p ≠ 0) ∧
      (∀ S ∈ past, ∀ i, Incommensurate (nextPiece T t i) S) ∧
      (∀ i i', i ≠ i' → Incommensurate (nextPiece T t i) (nextPiece T t i')) := by
  classical
  let ls := (past.product (Finset.univ : Finset (Fin 3))).image (fun p => sideKey p.1 p.2)
  let as_ := past.image signedArea
  have ha : ∀ a ∈ as_, a ≠ 0 := by
    intro a hm
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hm
    exact ne_of_gt (hpast S hs)
  let F := angleFamily T past
  obtain ⟨t,ht,hcover,havoid,hlo,hln,hao,han⟩ :=
    grow_with_length_area T hT r hr ls as_ ha (F ∪ extra) (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact angleFamily_nonzero T hT past hpast p hp
      · exact he p hp)
  have hF (p : Poly) (hp : p ∈ F) : eval t p ≠ 0 :=
    havoid p (Finset.mem_union.mpr (Or.inl hp))
  have hstage (i : Fin 3) : 0 < signedArea (nextPiece T t i) :=
    signedArea_piece_pos T t ht hT i
  have hangleNew {i i' : Fin 3} (hi : i ≠ i') (j j' : Fin 3) (hj : j ≠ 2) :
      angleAt (nextPiece T t i) j ≠ angleAt (nextPiece T t i') j' := by
    intro hh
    have hm : pAngleAt (piecePoly T i) (piecePoly T i') j j' ∈ F :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨((i,j),(i',j')),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩))
    apply hF _ hm
    apply angle_comparison_of_eq
    rw [eval_piece_fn,eval_piece_fn]
    exact hh
  refine ⟨t,ht,hcover,fun p hp => havoid p (Finset.mem_union.mpr (Or.inr hp)),?_,?_⟩
  · intro S hS i
    refine ⟨?_,?_,?_⟩
    · intro j k hh
      have hx : sideKey (nextPiece T t i) j = sideKey S k :=
        squaredLength_eq_of_dist_eq hh
      apply hlo i j
      rw [hx]
      exact Finset.mem_image.mpr ⟨(S,k),Finset.mem_product.mpr ⟨hS,Finset.mem_univ _⟩,rfl⟩
    · intro j k
      by_cases hj : j=2
      · subst j
        rw [fixed_piece_angle T t ht i]
        exact hsupp S hS (i+1) k
      · intro hh
        have hm : pAngleAt (piecePoly T i) (constTile S) j k ∈ F :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
            ⟨((i,j),(S,k)),Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,
                Finset.mem_product.mpr ⟨hS,Finset.mem_univ _⟩⟩,rfl⟩))
        apply hF _ hm
        apply angle_comparison_of_eq
        rw [eval_piece_fn,eval_const_fn]
        exact hh
    · rw [twiceArea_eq_signed (hstage i),twiceArea_eq_signed (hpast S hS)]
      intro hh
      apply hao i
      rw [hh]
      exact Finset.mem_image_of_mem signedArea hS
  · intro i i' hi
    refine ⟨?_,?_,?_⟩
    · intro j j' hh
      exact hln i i' hi j j' (squaredLength_eq_of_dist_eq hh)
    · intro j j'
      by_cases hj : j ≠ 2
      · exact hangleNew hi j j' hj
      by_cases hj' : j' ≠ 2
      · exact fun h => hangleNew hi.symm j' j hj' h.symm
      push Not at hj hj'
      subst j
      subst j'
      rw [fixed_piece_angle T t ht i,fixed_piece_angle T t ht i']
      intro h
      apply hdiff (i+1) (i'+1) (fun e => hi (add_right_cancel e))
      linarith
    · rw [twiceArea_eq_signed (hstage i),twiceArea_eq_signed (hstage i')]
      exact han i i' hi

end LatticeTiling
end

/-! ## OuterAngleWitness -/
section
namespace LatticeTiling

open OMA.S_mo_307130

theorem keyCross_swap (a b : ℤ × ℤ) : keyCross a b = -keyCross b a := by
  simp only [keyCross]
  ring

theorem squareAngleKey_swap (a b : LatticePoint) : squareAngleKey a b = squareAngleKey b a := by
  apply Prod.ext <;> simp only [squareAngleKey,normSq,dot] <;> ring

private theorem lattice_moving_witness (a b d : LatticePoint) (q : ℤ × ℤ)
    (hd : d ≠ (0,0)) (hab : crossZ a b ≠ 0) (hq : q.2 ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 ∧
      keyCross (squareAngleKey (addPoint a (scalePoint n d)) (addPoint b (scalePoint n d))) q ≠ 0 := by
  have hab' : prodDet (rpoint a) (rpoint b) ≠ 0 := by
    have h : (crossZ a b : ℝ) ≠ 0 := by exact_mod_cast hab
    simpa [crossZ,prodDet,rpoint] using h
  obtain ⟨n,hn,hn',hh⟩ := moving_vertex_finite_witness
    (rpoint a) (rpoint b) (rpoint d) (rpoint_ne_zero hd) hab' ((q.1 : ℝ)/(q.2 : ℝ))
  refine ⟨n,hn,hn',?_⟩
  intro h
  apply hh
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by exact_mod_cast hq)).mpr
  have hh' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [keyCross,squareAngleKey,normSq,dot,addPoint,scalePoint,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_zero] at hh'
  simp only [prodDot,ray,rpoint]
  nlinarith only [hh']

private theorem next_pair (j : Fin 3) : j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2 :=
  (by decide : ∀ j : Fin 3, j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2) j

private theorem probe_outer_point (T : Tile) (k i : Fin 3) (n : ℕ) :
    outerTile T (probe k n) i =
      addPoint (outerTile T (probe k 0) i) (scalePoint n (driftOuter T k i)) := by
  by_cases h : i=k <;> apply Prod.ext <;>
    simp [outerTile,probe,driftOuter,extendLattice,addPoint,scalePoint,h,delta] <;> ring

private theorem probe_outer_ray (T : Tile) (k j l : Fin 3) (n : ℕ) :
    delta (outerTile T (probe k n) j) (outerTile T (probe k n) l) =
      addPoint (delta (outerTile T (probe k 0) j) (outerTile T (probe k 0) l))
        (scalePoint n (delta (driftOuter T k j) (driftOuter T k l))) := by
  rw [probe_outer_point T k j n,probe_outer_point T k l n]
  apply Prod.ext <;> simp [delta,addPoint,scalePoint] <;> ring

theorem signedArea_outer_nonneg_params (T : Tile) (t : Fin 3 → ℤ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < signedArea T) : 0 < signedArea (outerTile T t) := by
  have h₀ : 0 ≤ (t 0 : ℝ) := by exact_mod_cast ht 0
  have h₁ : 0 ≤ (t 1 : ℝ) := by exact_mod_cast ht 1
  have h₂ : 0 ≤ (t 2 : ℝ) := by exact_mod_cast ht 2
  have hD : 0 < (signedArea T : ℝ) := by exact_mod_cast hT
  suffices 0 < (signedArea (outerTile T t) : ℝ) by exact_mod_cast this
  rw [← orient_vertices, vertex_outer, vertex_outer, vertex_outer]
  change 0 < orient (extend (vertex T 0) (vertex T 1) (t 0 : ℝ))
    (extend (vertex T 1) (vertex T 2) (t 1 : ℝ))
    (extend (vertex T 2) (vertex T 0) (t 2 : ℝ))
  rw [orientation_outer,orient_vertices]
  unfold outerDet
  positivity

private theorem probe0_nonneg (j i : Fin 3) : 0 ≤ probe j 0 i := by
  unfold probe
  split <;> decide

theorem cross_at (T : Tile) (j : Fin 3) :
    crossZ (delta (T j) (T (j+1))) (delta (T j) (T (j+2))) = signedArea T := by
  fin_cases j
  · simp [crossZ,delta,signedArea]
  · change crossZ (delta (T 1) (T 2)) (delta (T 1) (T 0)) = _
    simp only [crossZ,delta,signedArea]
    ring
  · change crossZ (delta (T 2) (T 0)) (delta (T 2) (T 1)) = _
    simp only [crossZ,delta,signedArea]
    ring

private theorem edge_drift_det₁ (T : Tile) (j : Fin 3) :
    crossZ (delta (outerTile T (probe (j+1) 0) j) (outerTile T (probe (j+1) 0) (j+1)))
      (delta (T (j+2)) (T (j+1))) = -2*signedArea T := by
  have he : (j+1)+1 = j+2 := (by decide : ∀ j : Fin 3, (j+1)+1=j+2) j
  rw [← he]
  have h := cross_edges T j
  simp [outerTile,extendLattice,probe,(next_pair j).1]
  simp only [crossZ,edgeU,edgeV,delta] at h ⊢
  linear_combination 2*h

private theorem edge_drift_det₂ (T : Tile) (j : Fin 3) :
    crossZ (delta (outerTile T (probe (j+2) 0) j) (outerTile T (probe (j+2) 0) (j+2)))
      (delta (T j) (T (j+2))) = signedArea T := by
  have hn : j+2+1 = j := (by decide : ∀ j : Fin 3, j+2+1=j) j
  have h := cross_at T j
  simp [outerTile,extendLattice,probe,(next_pair j).2.1,hn]
  simp only [crossZ,delta] at h ⊢
  linear_combination h

private theorem probe_diff_fixed_nonzero (T : Tile) (hT : 0 < signedArea T)
    (k j l : Fin 3) (hl : l = j+1 ∨ l = j+2) :
    delta (outerTile T (probe k 0) j) (outerTile T (probe k 0) l) ≠ (0,0) := by
  let S := outerTile T (probe k 0)
  have hS : 0 < signedArea S := signedArea_outer_nonneg_params T _ (probe0_nonneg k) hT
  intro hh
  have h := (delta_zero _ _).mp hh
  rcases hl with rfl | rfl
  · exact adjacent_distinct S hS j h.symm
  · have hn : j+2+1=j := (by decide : ∀ j : Fin 3, j+2+1=j) j
    exact adjacent_distinct S hS (j+2) (by rw [hn]; exact h)

set_option maxHeartbeats 1500000 in
/-- Any of the three parameters makes each outer angle's squared key vary.
At most five positive integer witnesses are needed. -/
theorem outer_angle_avoids_fixed (T : Tile) (hT : 0 < signedArea T) (j k : Fin 3)
    (q : ℤ × ℤ) (hq : q.2 ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 ∧
      keyCross (tileSquareAngleKey (outerTile T (probe k n)) j) q ≠ 0 := by
  have cases_k : ∀ j k : Fin 3, k=j ∨ k=j+1 ∨ k=j+2 := by decide
  obtain ⟨h01,h02,h12⟩ := next_pair j
  have h12' : (j+1)+1 = j+2 := (by decide : ∀ j : Fin 3, (j+1)+1=j+2) j
  have h20 : (j+2)+1 = j := (by decide : ∀ j : Fin 3, (j+2)+1=j) j
  rcases cases_k j k with H | H | H
  · subst k
    let S := outerTile T (probe j 0)
    let a := delta (S j) (S (j+1))
    let b := delta (S j) (S (j+2))
    let d := delta (delta (T (j+1)) (T j)) (0,0)
    have hh : crossZ a b ≠ 0 := by
      change crossZ (delta (S j) (S (j+1))) (delta (S j) (S (j+2))) ≠ 0
      rw [cross_at]
      exact ne_of_gt (signedArea_outer_nonneg_params T _ (probe0_nonneg j) hT)
    have hd : d ≠ (0,0) := by
      intro H
      have h := (delta_zero _ _).mp H
      exact adjacent_distinct T hT j ((delta_zero _ _).mp h.symm)
    obtain ⟨n,hn,hn',h⟩ := lattice_moving_witness a b d q hd hh hq
    refine ⟨n,hn,hn',?_⟩
    unfold tileSquareAngleKey
    rw [probe_outer_ray T j j (j+1) n,probe_outer_ray T j j (j+2) n]
    simpa [driftOuter,h01.symm,h02.symm,a,b,d,S] using h
  · subst k
    let S := outerTile T (probe (j+1) 0)
    let a := delta (S j) (S (j+2))
    let w := delta (S j) (S (j+1))
    let d := delta (T (j+2)) (T (j+1))
    have hh : crossZ w d ≠ 0 := by
      dsimp only [w,d,S]
      rw [edge_drift_det₁]
      omega
    obtain ⟨n,hn,hn',h⟩ := lattice_ray_witness a w d q
      (probe_diff_fixed_nonzero T hT (j+1) j (j+2) (Or.inr rfl)) hh hq
    refine ⟨n,hn,by omega,?_⟩
    unfold tileSquareAngleKey
    rw [probe_outer_ray T (j+1) j (j+1) n,probe_outer_ray T (j+1) j (j+2) n,squareAngleKey_swap]
    simpa [driftOuter,h01,h12.symm,h12',addPoint,scalePoint,delta,a,w,d,S] using h
  · subst k
    let S := outerTile T (probe (j+2) 0)
    let a := delta (S j) (S (j+1))
    let w := delta (S j) (S (j+2))
    let d := delta (T j) (T (j+2))
    have hh : crossZ w d ≠ 0 := by
      dsimp only [w,d,S]
      rw [edge_drift_det₂]
      exact ne_of_gt hT
    obtain ⟨n,hn,hn',h⟩ := lattice_ray_witness a w d q
      (probe_diff_fixed_nonzero T hT (j+2) j (j+1) (Or.inl rfl)) hh hq
    refine ⟨n,hn,by omega,?_⟩
    unfold tileSquareAngleKey
    rw [probe_outer_ray T (j+2) j (j+1) n,probe_outer_ray T (j+2) j (j+2) n]
    simpa [driftOuter,h02,h12,h20,addPoint,scalePoint,delta,a,w,d,S] using h

end LatticeTiling
end

/-! ## OuterAvoidance -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

theorem eval_outer_function (T : Tile) (t : Fin 3 → ℤ) :
    (fun j => evalPoint t (outerPoly T j)) = outerTile T t := by
  funext j
  exact eval_outerPoly T t j

theorem outer_angle_old_nonzero (T S : Tile)
    (hT : 0 < signedArea T) (hS : 0 < signedArea S)
    (j k : Fin 3) : pAngleAt (outerPoly T) (constTile S) j k ≠ 0 := by
  obtain ⟨n,_,_,hn⟩ := outer_angle_avoids_fixed T hT j j
    (tileSquareAngleKey S k) (angleKey_denominator_ne_zero S hS k)
  intro h
  have he := congrArg (eval (probe j n)) h
  rw [eval_pAngleAt,eval_outer_function,eval_const_function,map_zero] at he
  exact hn he

private theorem edge_square_key_denom (T : Tile) (hT : 0 < signedArea T) (i : Fin 3) :
    (squareAngleKey (edgeU T i) (edgeV T i)).2 ≠ 0 := by
  have hd : crossZ (edgeU T i) (edgeV T i) ≠ 0 := by
    rw [cross_edges]
    omega
  have hu : edgeU T i ≠ (0,0) := by intro h; apply hd; simp [crossZ,h]
  have hv : edgeV T i ≠ (0,0) := by intro h; apply hd; simp [crossZ,h]
  change normSq _ * normSq _ ≠ 0
  exact mul_ne_zero (fun h => hu ((normSq_zero _).mp h)) (fun h => hv ((normSq_zero _).mp h))

theorem outer_angle_piece_nonzero (T : Tile) (hT : 0 < signedArea T)
    (i j k : Fin 3) : pAngleAt (outerPoly T) (piecePoly T i) j k ≠ 0 := by
  by_cases hk : k=2
  · subst k
    let q := squareAngleKey (edgeU T i) (edgeV T i)
    obtain ⟨n,hn,_,h⟩ := outer_angle_avoids_fixed T hT j j q (edge_square_key_denom T hT i)
    intro hz
    let t := probe j n
    have ht := probe_positive j hn
    have he := congrArg (eval t) hz
    rw [eval_pAngleAt,eval_outer_function,eval_piece_function,map_zero,
      normalized_new_fixed,keyCross_swap,keyCross_scale_left,keyCross_swap] at he
    have hscale : ((1+t i)*t (i+1))^2 ≠ 0 := by
      have h₁ : 0 < t i := ht i
      exact pow_ne_zero _ (mul_ne_zero (ne_of_gt (by linarith only [h₁] : 0 < 1+t i)) (ne_of_gt (ht (i+1))))
    exact h (by simpa [q,hscale] using he)
  · have choice : ∀ i : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ i+1 := by decide
    obtain ⟨l,hl,hl'⟩ := choice i
    let S := nextPiece T (fun _ => 1) i
    have hS : 0 < signedArea S := signedArea_piece_pos T _ (fun _ => by decide) hT i
    obtain ⟨n,_,_,hn⟩ := outer_angle_avoids_fixed T hT j l
      (tileSquareAngleKey S k) (angleKey_denominator_ne_zero S hS k)
    intro h
    have he := congrArg (eval (probe l n)) h
    rw [eval_pAngleAt,eval_outer_function,eval_piece_function,
      probe_other_piece T l i n hl hl',map_zero] at he
    exact hn he

theorem outer_length_alias (T : Tile) (i : Fin 3) :
    pLength (outerPoly T) i = pLength (piecePoly T i) 0 := rfl

theorem outer_lengths_nonzero (T : Tile) (hT : 0 < signedArea T)
    (i j : Fin 3) (h : i ≠ j) : pLength (outerPoly T) i - pLength (outerPoly T) j ≠ 0 := by
  rw [outer_length_alias,outer_length_alias]
  exact length_new_nonzero T hT h 0 0

theorem pAngleAt_zero_of_supplement (t : Fin 3 → ℤ) (U V : PTile) (i j : Fin 3)
    (h : angleAt (fun k => evalPoint t (U k)) i =
      Real.pi - angleAt (fun k => evalPoint t (V k)) j) :
    eval t (pAngleAt U V i j) = 0 := by
  unfold pAngleAt
  simp only [eval_angle,eval_delta]
  apply angleCollision_zero_of_supplement
  rw [toComplex_delta,toComplex_delta,toComplex_delta,toComplex_delta]
  exact h

end LatticeTiling
end

/-! ## OuterShape -/
section
namespace LatticeTiling

open OMA.S_mo_307130 InnerProductGeometry

theorem corner_orient (T : Tile) (i : Fin 3) :
    orient (vertex T i) (vertex T (i+1)) (vertex T (i+2)) = (signedArea T : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (cross_at T i)
  simpa [vertex,orient,cross,crossZ,delta] using h

private theorem nonflat_angle (a b c : ℂ) (h : orient a b c ≠ 0) :
    angle (b-a) (c-a) ≠ Real.pi := by
  intro he
  obtain ⟨_,r,_,hr⟩ := angle_eq_pi_iff.mp he
  apply h
  unfold orient
  rw [hr]
  simp only [cross,Complex.smul_re,Complex.smul_im]
  ring

theorem distinct_angles_of_distinct_sides (T : Tile) (hT : 0 < signedArea T)
    (hs : ∀ i j : Fin 3, i ≠ j → side T i ≠ side T j) :
    ∀ i j : Fin 3, i ≠ j → angleAt T i ≠ angleAt T j := by
  have step (i : Fin 3) : angleAt T (i+1) ≠ angleAt T (i+2) := by
    let A := vertex T i
    let B := vertex T (i+1)
    let C := vertex T (i+2)
    have H : ∀ i : Fin 3, (i+1)+1 = i+2 ∧ (i+1)+2 = i ∧
        (i+2)+1 = i ∧ (i+2)+2 = i+1 := by decide
    obtain ⟨ha,hb,hc,hd⟩ := H i
    intro he
    have H₁ : EuclideanGeometry.angle A B C = EuclideanGeometry.angle A C B := by
      unfold angleAt at he
      rw [ha,hb,hc,hd] at he
      change angle (A-B) (C-B) = angle (A-C) (B-C)
      rw [angle_comm (A-B) (C-B)]
      exact he
    have H₂ : EuclideanGeometry.angle B A C ≠ Real.pi := by
      apply nonflat_angle A B C
      change orient (vertex T i) (vertex T (i+1)) (vertex T (i+2)) ≠ 0
      rw [corner_orient]
      exact_mod_cast ne_of_gt hT
    have h := EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi H₁ H₂
    have hh : i ≠ i+2 := (by decide : ∀ i : Fin 3, i ≠ i+2) i
    apply hs i (i+2) hh
    unfold side
    rw [hc,dist_comm (vertex T (i+2))]
    exact h
  intro i j hij
  have H : ∀ i j : Fin 3, i ≠ j →
    (∃ k : Fin 3, i=k+1 ∧ j=k+2) ∨ (∃ k : Fin 3, j=k+1 ∧ i=k+2) := by decide
  rcases H i j hij with ⟨k,hk,hk'⟩ | ⟨k,hk,hk'⟩
  · rw [hk,hk']; exact step k
  · rw [hk,hk']; exact (step k).symm

end LatticeTiling
end

/-! ## RepeatStep -/
section
namespace LatticeTiling

open OMA.S_mo_307130 MvPolynomial

noncomputable def outerFamily (T : Tile) (past : Finset Tile) : Finset Poly :=
  ((Finset.univ : Finset (Fin 3)).product
    (past.product (Finset.univ : Finset (Fin 3)))).image
      (fun p => pAngleAt (outerPoly T) (constTile p.2.1) p.1 p.2.2) ∪
  (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image
      (fun p => pAngleAt (outerPoly T) (piecePoly T p.2.1) p.1 p.2.2) ∪
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≠ p.2)).image
      (fun p => pLength (outerPoly T) p.1 - pLength (outerPoly T) p.2)

theorem outerFamily_nonzero (T : Tile) (hT : 0 < signedArea T)
    (past : Finset Tile) (hpast : ∀ S ∈ past, 0 < signedArea S)
    (p : Poly) (hp : p ∈ outerFamily T past) : p ≠ 0 := by
  simp only [outerFamily,Finset.mem_union] at hp
  rcases hp with (hp|hp)|hp
  · obtain ⟨⟨j,S,k⟩,h,rfl⟩ := Finset.mem_image.mp hp
    exact outer_angle_old_nonzero T S hT (hpast S (Finset.mem_product.mp (Finset.mem_product.mp h).2).1) j k
  · obtain ⟨⟨j,i,k⟩,_,rfl⟩ := Finset.mem_image.mp hp
    exact outer_angle_piece_nonzero T hT i j k
  · obtain ⟨⟨j,k⟩,h,rfl⟩ := Finset.mem_image.mp hp
    exact outer_lengths_nonzero T hT j k (Finset.mem_filter.mp h).2

/-- The hypotheses needed to repeat the expansion from the current hull. -/
def StageInvariant (T : Tile) (past : Finset Tile) : Prop :=
  0 < signedArea T ∧ (∀ S ∈ past, 0 < signedArea S) ∧
    (∀ i j : Fin 3, i ≠ j → angleAt T i ≠ angleAt T j) ∧
    (∀ S ∈ past, ∀ i j : Fin 3, Real.pi - angleAt T i ≠ angleAt S j)

noncomputable def withPieces (past : Finset Tile) (T : Tile) (t : Fin 3 → ℤ) : Finset Tile := by
  classical
  exact past ∪ (Finset.univ : Finset (Fin 3)).image (nextPiece T t)

/-- A growing step adding three new incommensurate tiles preserves the
inductive invariant. -/
theorem repeatable_step (T : Tile) (past : Finset Tile) (hI : StageInvariant T past)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ t : Fin 3 → ℤ, (∀ i, 0 < t i) ∧
      (∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → z ∈ region (outerTile T t)) ∧
      (∀ S ∈ past, ∀ i, Incommensurate (nextPiece T t i) S) ∧
      (∀ i i', i ≠ i' → Incommensurate (nextPiece T t i) (nextPiece T t i')) ∧
      StageInvariant (outerTile T t) (withPieces past T t) := by
  classical
  obtain ⟨hT,hpast,hangle,hsupp⟩ := hI
  let F := outerFamily T past
  obtain ⟨t,ht,hcover,hF,hp,hn⟩ :=
    one_stage T hT past hpast hangle hsupp r hr F (outerFamily_nonzero T hT past hpast)
  refine ⟨t,ht,hcover,hp,hn,?_⟩
  have hOuter := signedArea_outer_pos T t ht hT
  refine ⟨hOuter,?_,?_,?_⟩
  · intro S hm
    rcases Finset.mem_union.mp hm with hm|hm
    · exact hpast S hm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      exact signedArea_piece_pos T t ht hT i
  · apply distinct_angles_of_distinct_sides _ hOuter
    intro i j hij hh
    have hmem : pLength (outerPoly T) i - pLength (outerPoly T) j ∈ F :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩))
    apply hF _ hmem
    apply length_comparison_of_eq
    rw [eval_outer_function]
    exact hh
  · intro S hm i j hh
    have hrev : angleAt (outerTile T t) i = Real.pi - angleAt S j := by linarith
    rcases Finset.mem_union.mp hm with hm|hm
    · have hmem : pAngleAt (outerPoly T) (constTile S) i j ∈ F :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨(i,S,j),Finset.mem_product.mpr
            ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hm,Finset.mem_univ _⟩⟩,rfl⟩))))
      apply hF _ hmem
      apply pAngleAt_zero_of_supplement
      rw [eval_outer_function,eval_const_function]
      exact hrev
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hm
      have hmem : pAngleAt (outerPoly T) (piecePoly T k) i j ∈ F :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨(i,k,j),Finset.mem_univ _,rfl⟩))))
      apply hF _ hmem
      apply pAngleAt_zero_of_supplement
      rw [eval_outer_function,eval_piece_function]
      exact hrev

end LatticeTiling
end

/-! ## InfiniteTiling -/
section
namespace LatticeTiling

open OMA.S_mo_307130

structure GoodStep (T : Tile) (past : Finset Tile) (r : ℕ) (t : Fin 3 → ℤ) : Prop where
  positive : ∀ i, 0 < t i
  cover : ∀ z : ℂ, |z.re| ≤ (r : ℝ) → |z.im| ≤ (r : ℝ) → z ∈ region (outerTile T t)
  old : ∀ S ∈ past, ∀ i, Incommensurate (nextPiece T t i) S
  fresh : ∀ i j, i ≠ j → Incommensurate (nextPiece T t i) (nextPiece T t j)
  inv : StageInvariant (outerTile T t) (withPieces past T t)

theorem exists_goodStep (T : Tile) (past : Finset Tile) (h : StageInvariant T past) (r : ℕ) :
    ∃ t, GoodStep T past r t := by
  obtain ⟨t,hp,hc,ho,hf,hi⟩ := repeatable_step T past h r (by positivity)
  exact ⟨t,⟨hp,hc,ho,hf,hi⟩⟩

noncomputable def pastAt (params : ℕ → Fin 3 → ℤ) : ℕ → Finset Tile
  | 0 => {seed}
  | n+1 => withPieces (pastAt params n) (outerAt seed params n) (params n)

private theorem mem_pastAt (params : ℕ → Fin 3 → ℤ) (n : ℕ) :
    ∀ m ≤ 3*n, enumerate seed params m ∈ pastAt params n := by
  classical
  induction n with
  | zero =>
      intro m hm
      have h : m=0 := by omega
      subst m
      simp [enumerate,pastAt]
  | succ n ih =>
      intro m hm
      rw [pastAt]
      apply Finset.mem_union.mpr
      by_cases h : m ≤ 3*n
      · exact Or.inl (ih m h)
      · right
        let i : Fin 3 := ⟨m-3*n-1,by omega⟩
        have he : m = 3*n+i.val+1 := by dsimp only [i]; omega
        rw [he,enumerate_piece]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem incommensurate_symm {S T : Tile} (h : Incommensurate S T) : Incommensurate T S :=
  ⟨fun i j => (h.1 j i).symm, fun i j => (h.2.1 j i).symm, h.2.2.symm⟩

/-- Any implementation of the verified steps yields a full infinite
incommensurate tiling. Only computability depends on the selector. -/
theorem enumeration_good (params : ℕ → Fin 3 → ℤ)
    (good : ∀ n, GoodStep (outerAt seed params n) (pastAt params n) (n+1) (params n)) :
    IsTiling (enumerate seed params) ∧
      ∀ m n, m ≠ n → Incommensurate (enumerate seed params m) (enumerate seed params n) := by
  constructor
  · apply isTiling_of_exhaustion seed params seed_area (fun n => (good n).positive)
    intro z
    obtain ⟨k,hk⟩ := exists_nat_ge (max |z.re| |z.im|)
    have hr : |z.re| ≤ (k : ℝ) := (le_max_left _ _).trans hk
    have hi : |z.im| ≤ (k : ℝ) := (le_max_right _ _).trans hk
    have hk' : (k : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact ⟨k+1, (good k).cover z (hr.trans hk') (hi.trans hk')⟩
  · suffices hlt : ∀ m n, m < n →
        Incommensurate (enumerate seed params n) (enumerate seed params m) by
      intro m n h
      rcases lt_or_gt_of_ne h with h|h
      · exact incommensurate_symm (hlt m n h)
      · exact hlt n m h
    intro m n h
    cases n with
    | zero => omega
    | succ n =>
      let k := n/3
      let j : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
      have hn : n+1 = 3*k+j.val+1 := by dsimp [k,j]; omega
      rw [hn,enumerate_piece]
      by_cases hm : m ≤ 3*k
      · exact (good k).old _ (mem_pastAt params k m hm) j
      · let i : Fin 3 := ⟨m-3*k-1,by have := j.isLt; omega⟩
        have hi : m = 3*k+i.val+1 := by dsimp [i]; omega
        have hij : i.val < j.val := by omega
        rw [hi,enumerate_piece]
        exact (good k).fresh j i (fun he => by rw [he] at hij; omega)

structure StageState where
  outer : Tile
  past : Finset Tile
  valid : StageInvariant outer past

noncomputable def initial : StageState := by
  classical
  refine ⟨seed,{seed},seed_area,?_,?_,?_⟩
  · intro S h
    simpa [Finset.mem_singleton.mp h] using seed_area
  · exact fun _ _ h => seed_angles_distinct h
  · intro S h i j
    rw [Finset.mem_singleton.mp h]
    exact seed_supplement_avoids i j

noncomputable def chooseStep (s : StageState) (r : ℕ) : Fin 3 → ℤ :=
  Classical.choose (exists_goodStep s.outer s.past s.valid r)

theorem chooseStep_good (s : StageState) (r : ℕ) :
    GoodStep s.outer s.past r (chooseStep s r) :=
  Classical.choose_spec (exists_goodStep s.outer s.past s.valid r)

noncomputable def chosenState : ℕ → StageState
  | 0 => initial
  | n+1 => let s := chosenState n
    let t := chooseStep s (n+1)
    ⟨outerTile s.outer t, withPieces s.past s.outer t, (chooseStep_good s (n+1)).inv⟩

noncomputable def classicalParams (n : ℕ) : Fin 3 → ℤ := chooseStep (chosenState n) (n+1)

theorem chosenState_eq (n : ℕ) : (chosenState n).outer = outerAt seed classicalParams n ∧
    (chosenState n).past = pastAt classicalParams n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · change outerTile (chosenState n).outer (classicalParams n) =
        outerTile (outerAt seed classicalParams n) (classicalParams n)
      rw [ih.1]
    · change withPieces (chosenState n).past (chosenState n).outer (classicalParams n) =
        withPieces (pastAt classicalParams n) (outerAt seed classicalParams n) (classicalParams n)
      rw [ih.1,ih.2]

/-- The full tiling conclusion other than the computability clause. -/
theorem exists_incommensurate_tiling :
    ∃ tile : ℕ → Tile, IsTiling tile ∧
      ∀ m n, m ≠ n → Incommensurate (tile m) (tile n) := by
  refine ⟨enumerate seed classicalParams, enumeration_good classicalParams ?_⟩
  intro n
  have h := chooseStep_good (chosenState n) (n+1)
  change GoodStep (chosenState n).outer (chosenState n).past (n+1) (classicalParams n) at h
  rw [(chosenState_eq n).1,(chosenState_eq n).2] at h
  exact h

end LatticeTiling
end

/-! ## BoxCheck -/
section
namespace LatticeTiling

open OMA.S_mo_307130

private theorem orient_add (A B z : ℂ) : orient A B z = cross A B + cross (B-A) z := by
  simp only [orient,cross,Complex.sub_re,Complex.sub_im]
  ring

theorem inward_of_mem_hull {A B C z : ℂ} (h : 0 ≤ orient A B C) (hz : z ∈ hull A B C) :
    0 ≤ orient A B z := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := mem_hull.mp hz
  have hh : orient A B (a • A + b • B + c • C) = c * orient A B C := by
    simp only [orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    linear_combination ((B.re-A.re)*A.im - (B.im-A.im)*A.re)*hs
  rw [hh]
  exact mul_nonneg hc h

theorem edge_margin_of_square {A B C : ℂ} {r : ℝ} (h : 0 ≤ orient A B C)
    (hr : 0 ≤ r) (hs : ∀ z : ℂ, |z.re| ≤ r → |z.im| ≤ r → z ∈ hull A B C) :
    r * lOne (B-A) ≤ cross A B := by
  let e := B-A
  let z : ℂ := ⟨if 0 ≤ e.im then r else -r, if 0 ≤ e.re then -r else r⟩
  have hrx : |z.re| ≤ r := by change |(if 0 ≤ e.im then r else -r)| ≤ r; split <;> simp [abs_of_nonneg hr]
  have hry : |z.im| ≤ r := by change |(if 0 ≤ e.re then -r else r)| ≤ r; split <;> simp [abs_of_nonneg hr]
  have hm : cross e z = -(r * lOne e) := by
    change e.re*(if 0 ≤ e.re then -r else r)-e.im*(if 0 ≤ e.im then r else -r) =
      -(r*(|e.re|+|e.im|))
    split_ifs with h₁ h₂ <;>
      simp [abs_of_nonneg,abs_of_neg,lt_of_not_ge, *] <;> ring
  have hi := inward_of_mem_hull h (hs z hrx hry)
  rw [orient_add] at hi
  change 0 ≤ cross A B + cross e z at hi
  rw [hm] at hi
  linarith

def edgeCheck (A B : LatticePoint) (r : ℕ) : Prop :=
    (r : ℤ) * (|(delta A B).1| + |(delta A B).2|) ≤ crossZ A B

instance (A B : LatticePoint) (r : ℕ) : Decidable (edgeCheck A B r) := by
  unfold edgeCheck
  infer_instance

theorem edgeCheck_iff_real (T : Tile) (i : Fin 3) (r : ℕ) :
    edgeCheck (T i) (T (i+1)) r ↔ (r : ℝ)*lOne (vertex T (i+1)-vertex T i) ≤
      cross (vertex T i) (vertex T (i+1)) := by
  unfold edgeCheck
  rw [← Int.cast_le (R := ℝ)]
  simp [crossZ,cross,lOne,delta,vertex]

/-- The exact integer test for containing the centered coordinate square. -/
theorem box_check_iff (T : Tile) (hT : 0 < signedArea T) (r : ℕ) :
    (∀ i : Fin 3, edgeCheck (T i) (T (i+1)) r) ↔
      ∀ z : ℂ, |z.re| ≤ (r : ℝ) → |z.im| ≤ (r : ℝ) → z ∈ region T := by
  have ho (i : Fin 3) : 0 < orient (vertex T i) (vertex T (i+1)) (vertex T (i+2)) := by
    rw [corner_orient]
    exact_mod_cast hT
  constructor
  · intro H z hx hy
    rw [region_eq_hull]
    apply mem_hull_of_inward (ho 0)
    · exact inward_of_cross_margin hx hy ((edgeCheck_iff_real T 1 r).mp (H 1))
    · exact inward_of_cross_margin hx hy ((edgeCheck_iff_real T 2 r).mp (H 2))
    · exact inward_of_cross_margin hx hy ((edgeCheck_iff_real T 0 r).mp (H 0))
  · intro H i
    apply (edgeCheck_iff_real T i r).mpr
    apply edge_margin_of_square (C := vertex T (i+2)) (ho i).le (by positivity)
    intro z hx hy
    have hz := H z hx hy
    fin_cases i
    · exact (region_eq_hull T) ▸ hz
    · change z ∈ hull (vertex T 1) (vertex T 2) (vertex T 0)
      obtain ⟨a,b,c,ha,hb,hc,hs,he⟩ := mem_hull.mp ((region_eq_hull T) ▸ hz)
      exact mem_hull.mpr ⟨b,c,a,hb,hc,ha,by linarith,by rw [he]; abel⟩
    · change z ∈ hull (vertex T 2) (vertex T 0) (vertex T 1)
      obtain ⟨a,b,c,ha,hb,hc,hs,he⟩ := mem_hull.mp ((region_eq_hull T) ▸ hz)
      exact mem_hull.mpr ⟨c,a,b,hc,ha,hb,by linarith,by rw [he]; abel⟩

end LatticeTiling
end

/-! ## Packed -/
section
namespace LatticeTiling

open OMA.S_mo_307130

abbrev PackedTile := LatticePoint × LatticePoint × LatticePoint
abbrev PackedParams := ℤ × ℤ × ℤ

def unpack (T : PackedTile) : Tile := ![T.1,T.2.1,T.2.2]
def pack (T : Tile) : PackedTile := (T 0,T 1,T 2)
def unpackParams (t : PackedParams) : Fin 3 → ℤ := ![t.1,t.2.1,t.2.2]
def packParams (t : Fin 3 → ℤ) : PackedParams := (t 0,t 1,t 2)

set_option maxHeartbeats 1800000 in
@[simp] theorem unpack_pack (T : Tile) : unpack (pack T) = T := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1800000 in
@[simp] theorem unpackParams_packParams (t : Fin 3 → ℤ) : unpackParams (packParams t) = t := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1800000 in
theorem vertex_prim (i : Fin 3) : Primrec (fun T : PackedTile => unpack T i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

set_option maxHeartbeats 1800000 in
theorem param_prim (i : Fin 3) : Primrec (fun t : PackedParams => unpackParams t i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

set_option maxHeartbeats 1800000 in
theorem cross_prim : Primrec₂ crossZ := by
  change Primrec (fun p : LatticePoint × LatticePoint =>
    p.1.1*p.2.2-p.1.2*p.2.1)
  exact int_sub_prim.comp
    (int_mul_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (int_mul_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

set_option maxHeartbeats 1800000 in
theorem area_prim : Primrec (fun T : PackedTile => signedArea (unpack T)) :=
  cross_prim.comp (delta_prim.comp (vertex_prim 0) (vertex_prim 1))
    (delta_prim.comp (vertex_prim 0) (vertex_prim 2))

set_option maxHeartbeats 1800000 in
theorem sideKey_prim (i : Fin 3) : Primrec (fun T : PackedTile => sideKey (unpack T) i) :=
  normSq_prim.comp (delta_prim.comp (vertex_prim i) (vertex_prim (i+1)))

def tileAngleKey (T : Tile) (i : Fin 3) : AngleKey :=
  angleKey (delta (T i) (T (i+1))) (delta (T i) (T (i+2)))

set_option maxHeartbeats 1800000 in
theorem tileAngleKey_prim (i : Fin 3) : Primrec (fun T : PackedTile => tileAngleKey (unpack T) i) :=
  angleKey_prim.comp (delta_prim.comp (vertex_prim i) (vertex_prim (i+1)))
    (delta_prim.comp (vertex_prim i) (vertex_prim (i+2)))

set_option maxHeartbeats 1800000 in
private theorem int_abs_prim : Primrec (fun a : ℤ => |a|) :=
  (Primrec.ite (int_le_prim.comp (Primrec.const 0) Primrec.id)
    Primrec.id int_neg_prim).of_eq (fun a => by
      by_cases h : 0 ≤ a
      · simp [h,abs_of_nonneg]
      · simp [h,abs_of_neg (lt_of_not_ge h)])

set_option maxHeartbeats 1800000 in
theorem edgeCheck_prim (i : Fin 3) :
    PrimrecRel (fun (T : PackedTile) (r : ℕ) =>
      edgeCheck (unpack T i) (unpack T (i+1)) r) := by
  let A := (vertex_prim i).comp (@Primrec.fst PackedTile ℕ _ _)
  let B := (vertex_prim (i+1)).comp (@Primrec.fst PackedTile ℕ _ _)
  let D := delta_prim.comp A B
  let abs₁ := int_abs_prim.comp (Primrec.fst.comp D)
  let abs₂ := int_abs_prim.comp (Primrec.snd.comp D)
  exact int_le_prim.comp
    (int_mul_prim.comp (int_ofNat_prim.comp Primrec.snd) (int_add_prim.comp abs₁ abs₂))
    (cross_prim.comp A B)

set_option maxHeartbeats 1800000 in
/-- The old edge extension is primitive recursive on packed coordinates. -/
theorem extend_prim (i : Fin 3) :
    Primrec₂ (fun (T : PackedTile) (t : PackedParams) =>
      outerTile (unpack T) (unpackParams t) i) := by
  let A := (vertex_prim i).comp (@Primrec.fst PackedTile PackedParams _ _)
  let B := (vertex_prim (i+1)).comp (@Primrec.fst PackedTile PackedParams _ _)
  let L := (param_prim i).comp (@Primrec.snd PackedTile PackedParams _ _)
  let P := int_add_prim.comp (Primrec.const 1) L
  exact (int_sub_prim.comp (int_mul_prim.comp P (Primrec.fst.comp A))
    (int_mul_prim.comp L (Primrec.fst.comp B))).pair
    (int_sub_prim.comp (int_mul_prim.comp P (Primrec.snd.comp A))
      (int_mul_prim.comp L (Primrec.snd.comp B)))

def outerPacked (T : PackedTile) (t : PackedParams) : PackedTile :=
  pack (outerTile (unpack T) (unpackParams t))

def piecePacked (T : PackedTile) (t : PackedParams) (i : Fin 3) : PackedTile :=
  pack (nextPiece (unpack T) (unpackParams t) i)

set_option maxHeartbeats 1800000 in
theorem outerPacked_prim : Primrec₂ outerPacked := by
  change Primrec (fun p : PackedTile × PackedParams => outerPacked p.1 p.2)
  exact (show Primrec _ from extend_prim 0).pair
    ((show Primrec _ from extend_prim 1).pair (show Primrec _ from extend_prim 2))

set_option maxHeartbeats 1800000 in
theorem piecePacked_prim (i : Fin 3) : Primrec₂ (fun T t => piecePacked T t i) := by
  change Primrec (fun p : PackedTile × PackedParams => piecePacked p.1 p.2 i)
  exact (show Primrec _ from extend_prim i).pair
    ((show Primrec _ from extend_prim (i+1)).pair ((vertex_prim (i+1)).comp Primrec.fst))

end LatticeTiling
end

/-! ## PrimitivePredicates -/
section
namespace LatticeTiling

theorem forall3_prim {α : Type*} [Primcodable α] {p : α → Fin 3 → Prop}
    (hp : ∀ i, PrimrecPred (fun a => p a i)) :
    PrimrecPred (fun a => ∀ i, p a i) := by
  apply ((hp 0).and ((hp 1).and (hp 2))).of_eq
  intro a
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem list_all_prim {α β : Type*} [Primcodable α] [Primcodable β] {R : α → β → Prop}
    [DecidableRel R] (hR : PrimrecRel R) :
    PrimrecRel (fun a (xs : List β) => ∀ x ∈ xs, R a x) := by
  let f (p : α × List β) (xs : β × Bool) := decide (R p.1 xs.1) && xs.2
  have h : Primrec₂ f :=
    ((Primrec.and.comp
      (hR.decide.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).to₂
  have K := Primrec.list_foldr Primrec.snd (Primrec.const true) h
  have hK : PrimrecPred (fun p : α × List β =>
      p.2.foldr (fun b s => f p (b,s)) true = true) := by
    apply Primrec.primrecPred
    exact K.of_eq (fun p => by cases (p.2.foldr (fun b s => f p (b,s)) true) <;> rfl)
  apply hK.of_eq
  rintro ⟨a,xs⟩
  change List.foldr (fun x s => decide (R a x) && s) true xs = true ↔ ∀ x ∈ xs, R a x
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

end LatticeTiling
end

/-! ## TileChecks -/
section
namespace LatticeTiling

open OMA.S_mo_307130

set_option maxHeartbeats 1800000 in
theorem nonzero_triangle_ray (T : Tile) (hT : 0 < signedArea T) (i : Fin 3) :
    delta (T i) (T (i+1)) ≠ (0,0) ∧ delta (T i) (T (i+2)) ≠ (0,0) := by
  constructor <;> intro h
  · exact adjacent_distinct T hT i ((delta_zero _ _).mp h).symm
  · have hn : (i+2)+1 = i := (by decide : ∀ i : Fin 3, (i+2)+1=i) i
    exact adjacent_distinct T hT (i+2) (by rw [hn]; exact (delta_zero _ _).mp h)

set_option maxHeartbeats 1800000 in
theorem tileAngleKey_exact (T S : Tile) (hT : 0 < signedArea T) (hS : 0 < signedArea S)
    (i j : Fin 3) : sameAngleKey (tileAngleKey T i) (tileAngleKey S j) ↔
      angleAt T i = angleAt S j := by
  obtain ⟨h₁,h₂⟩ := nonzero_triangle_ray T hT i
  obtain ⟨h₃,h₄⟩ := nonzero_triangle_ray S hS j
  change sameAngleKey (angleKey _ _) (angleKey _ _) ↔ _
  rw [sameAngleKey_iff h₁ h₂ h₃ h₄,toComplex_delta,toComplex_delta,toComplex_delta,toComplex_delta]
  rfl

set_option maxHeartbeats 1800000 in
theorem supplement_exact (T S : Tile) (hT : 0 < signedArea T) (hS : 0 < signedArea S)
    (i j : Fin 3) : sameAngleKey (supplementaryKey (tileAngleKey T i)) (tileAngleKey S j) ↔
      Real.pi - angleAt T i = angleAt S j := by
  obtain ⟨h₁,h₂⟩ := nonzero_triangle_ray T hT i
  obtain ⟨h₃,h₄⟩ := nonzero_triangle_ray S hS j
  let a := delta (T i) (T (i+1))
  let b := delta (T i) (T (i+2))
  let nb := scalePoint (-1) b
  have hb : nb ≠ (0,0) := by
    intro h
    apply h₂
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext
    · change (b.1 : ℤ) = 0
      change (-1)*b.1 = 0 at h₁
      omega
    · change (b.2 : ℤ) = 0
      change (-1)*b.2 = 0 at h₂
      omega
  have hkey : supplementaryKey (tileAngleKey T i) = angleKey a nb := by
    change supplementaryKey (angleKey a b) = _
    apply Prod.ext <;> simp only [supplementaryKey,angleKey,dot,normSq,nb,scalePoint] <;> ring
  have hc : toComplex nb = -toComplex b := by
    apply Complex.ext <;> simp [toComplex,nb,scalePoint]
  rw [hkey]
  change sameAngleKey (angleKey a nb) (angleKey _ _) ↔ _
  rw [sameAngleKey_iff h₁ hb h₃ h₄,hc,InnerProductGeometry.angle_neg_right]
  dsimp only [a,b]
  rw [toComplex_delta,toComplex_delta,toComplex_delta,toComplex_delta]
  rfl

set_option maxHeartbeats 1800000 in
theorem sideKey_exact (T S : Tile) (i j : Fin 3) :
    sideKey T i = sideKey S j ↔ side T i = side S j := by
  constructor
  · intro hh
    have he := congrArg (fun z : ℤ => (z : ℝ)) hh
    unfold sideKey at he
    rw [normSq_cast,normSq_cast,toComplex_delta,toComplex_delta,← dist_eq_norm,← dist_eq_norm] at he
    rw [dist_comm (toComplex (T (i+1))),dist_comm (toComplex (S (j+1)))] at he
    change (side T i)^2 = (side S j)^2 at he
    have hn₁ : 0 ≤ side T i := dist_nonneg
    have hn₂ : 0 ≤ side S j := dist_nonneg
    nlinarith
  · exact squaredLength_eq_of_dist_eq

def CheckDifferent (T S : PackedTile) : Prop :=
  (∀ i j : Fin 3, sideKey (unpack T) i ≠ sideKey (unpack S) j) ∧
    (∀ i j : Fin 3, ¬ sameAngleKey (tileAngleKey (unpack T) i) (tileAngleKey (unpack S) j)) ∧
    signedArea (unpack T) ≠ signedArea (unpack S)

instance (T S : PackedTile) : Decidable (CheckDifferent T S) := by unfold CheckDifferent; infer_instance

set_option maxHeartbeats 1800000 in
theorem different_exact (T S : PackedTile) (hT : 0 < signedArea (unpack T))
    (hS : 0 < signedArea (unpack S)) :
    CheckDifferent T S ↔ Incommensurate (unpack T) (unpack S) := by
  unfold CheckDifferent Incommensurate
  simp only [ne_eq,sideKey_exact,tileAngleKey_exact _ _ hT hS]
  have ht : twiceArea (unpack T) = signedArea (unpack T) := abs_of_nonneg hT.le
  have hs : twiceArea (unpack S) = signedArea (unpack S) := abs_of_nonneg hS.le
  rw [ht,hs]

set_option maxHeartbeats 1800000 in
theorem different_prim : PrimrecRel CheckDifferent := by
  let A := @Primrec.fst PackedTile PackedTile _ _
  let B := @Primrec.snd PackedTile PackedTile _ _
  have h₁ (i j : Fin 3) := (Primrec.eq.comp ((sideKey_prim i).comp A) ((sideKey_prim j).comp B)).not
  have h₂ (i j : Fin 3) :=
    (sameAngleKey_prim.comp ((tileAngleKey_prim i).comp A) ((tileAngleKey_prim j).comp B)).not
  exact (forall3_prim (fun i => forall3_prim (h₁ i))).and
    ((forall3_prim (fun i => forall3_prim (h₂ i))).and
      (Primrec.eq.comp (area_prim.comp A) (area_prim.comp B)).not)

def CheckSupp (T S : PackedTile) : Prop :=
  ∀ i j : Fin 3, ¬ sameAngleKey (supplementaryKey (tileAngleKey (unpack T) i))
    (tileAngleKey (unpack S) j)

instance (T S : PackedTile) : Decidable (CheckSupp T S) := by unfold CheckSupp; infer_instance

set_option maxHeartbeats 1800000 in
theorem checkSupp_prim : PrimrecRel CheckSupp := by
  let A := @Primrec.fst PackedTile PackedTile _ _
  let B := @Primrec.snd PackedTile PackedTile _ _
  have h (i j : Fin 3) :=
    (sameAngleKey_prim.comp (supplementaryKey_prim.comp ((tileAngleKey_prim i).comp A))
      ((tileAngleKey_prim j).comp B)).not
  exact forall3_prim (fun i => forall3_prim (h i))

def CheckDistinctAngles (T : PackedTile) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ¬ sameAngleKey (tileAngleKey (unpack T) i) (tileAngleKey (unpack T) j)

instance (T : PackedTile) : Decidable (CheckDistinctAngles T) := by unfold CheckDistinctAngles; infer_instance

set_option maxHeartbeats 1800000 in
theorem checkDistinctAngles_prim : PrimrecPred CheckDistinctAngles := by
  have h (i j : Fin 3) : PrimrecPred (fun (T : PackedTile) =>
      i ≠ j → ¬ sameAngleKey (tileAngleKey (unpack T) i) (tileAngleKey (unpack T) j)) := by
    by_cases he : i=j
    · apply Primrec.primrecPred
      exact (Primrec.const true).of_eq (by intro x; simp [he])
    · exact ((sameAngleKey_prim.comp (tileAngleKey_prim i) (tileAngleKey_prim j)).not).of_eq (by simp [he])
  exact forall3_prim (fun i => forall3_prim (h i))

def PositiveArea (T : PackedTile) : Prop := 0 < signedArea (unpack T)

instance (T : PackedTile) : Decidable (PositiveArea T) := by unfold PositiveArea; infer_instance

set_option maxHeartbeats 1800000 in
theorem positiveArea_prim : PrimrecPred PositiveArea :=
  (int_le_prim.comp area_prim (Primrec.const 0)).not.of_eq (by simp [PositiveArea,not_le])

end LatticeTiling
end

/-! ## PackedStage -/
section
namespace LatticeTiling

open OMA.S_mo_307130

abbrev PackedState := PackedTile × List PackedTile
abbrev Config := ℕ × PackedState

noncomputable def pastOf (s : PackedState) : Finset Tile := by
  classical exact (s.2.map unpack).toFinset

set_option maxHeartbeats 2000000 in
private theorem all_past_iff (s : PackedState) (p : Tile → Prop) :
    (∀ S ∈ s.2, p (unpack S)) ↔ ∀ T ∈ pastOf s, p T := by
  classical
  constructor
  · intro h T hT
    have ht : T ∈ s.2.map unpack := by simpa [pastOf] using hT
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp ht
    exact h S hS
  · intro h S hS
    apply h
    have he : unpack S ∈ s.2.map unpack := List.mem_map.mpr ⟨S,hS,rfl⟩
    simpa [pastOf] using he

def CheckInv (s : PackedState) : Prop :=
  PositiveArea s.1 ∧ (∀ S ∈ s.2, PositiveArea S) ∧ CheckDistinctAngles s.1 ∧
    ∀ S ∈ s.2, CheckSupp s.1 S

instance (s : PackedState) : Decidable (CheckInv s) := by
  unfold CheckInv
  infer_instance

set_option maxHeartbeats 2000000 in
theorem checkInv_exact (s : PackedState) :
    CheckInv s ↔ StageInvariant (unpack s.1) (pastOf s) := by
  unfold CheckInv StageInvariant PositiveArea at *
  rw [all_past_iff s (fun T => 0 < signedArea T)]
  constructor
  · rintro ⟨hT,hPast,hDistinct,hSupp⟩
    refine ⟨hT,hPast,?_,(all_past_iff s _).mp ?_⟩
    · intro i j hij
      exact fun he => hDistinct i j hij ((tileAngleKey_exact _ _ hT hT i j).mpr he)
    · intro S hS i j h
      have hs : 0 < signedArea (unpack S) := (all_past_iff s _).mpr hPast S hS
      exact hSupp S hS i j ((supplement_exact _ _ hT hs i j).mpr h)
  · rintro ⟨hT,hPast,hDistinct,hSupp⟩
    refine ⟨hT,hPast,?_,?_⟩
    · intro i j hij h
      exact hDistinct i j hij ((tileAngleKey_exact _ _ hT hT i j).mp h)
    · intro S hS i j h
      have hs : 0 < signedArea (unpack S) := (all_past_iff s _).mpr hPast S hS
      exact (all_past_iff s _).mpr hSupp S hS i j ((supplement_exact _ _ hT hs i j).mp h)

set_option maxHeartbeats 2000000 in
theorem checkInv_prim : PrimrecPred CheckInv := by
  have hP : PrimrecRel (fun (_ : PackedTile) (S : PackedTile) => PositiveArea S) :=
    positiveArea_prim.comp Primrec.snd
  exact (positiveArea_prim.comp Primrec.fst).and
    ((list_all_prim hP).and
      ((checkDistinctAngles_prim.comp Primrec.fst).and (list_all_prim checkSupp_prim)))

def packedNext (s : PackedState) (t : PackedParams) : PackedState :=
  (outerPacked s.1 t, piecePacked s.1 t 0 :: piecePacked s.1 t 1 :: piecePacked s.1 t 2 :: s.2)

set_option maxHeartbeats 2000000 in
theorem packedNext_prim : Primrec₂ packedNext := by
  let A := (@Primrec.fst PackedState PackedParams _ _)
  let B := (@Primrec.snd PackedState PackedParams _ _)
  let T := Primrec.fst.comp A
  let L := Primrec.snd.comp A
  have h (i : Fin 3) := (piecePacked_prim i).comp T B
  change Primrec (fun p : PackedState × PackedParams => packedNext p.1 p.2)
  exact (outerPacked_prim.comp T B).pair
    (Primrec.list_cons.comp (h 0) (Primrec.list_cons.comp (h 1) (Primrec.list_cons.comp (h 2) L)))

set_option maxHeartbeats 2000000 in
@[simp] theorem unpack_outerPacked (s : PackedTile) (t : PackedParams) :
    unpack (outerPacked s t) = outerTile (unpack s) (unpackParams t) := unpack_pack _

set_option maxHeartbeats 2000000 in
@[simp] theorem unpack_piecePacked (s : PackedTile) (t : PackedParams) (i : Fin 3) :
    unpack (piecePacked s t i) = nextPiece (unpack s) (unpackParams t) i := unpack_pack _

set_option maxHeartbeats 2000000 in
theorem packedNext_past (s : PackedState) (t : PackedParams) :
    pastOf (packedNext s t) = withPieces (pastOf s) (unpack s.1) (unpackParams t) := by
  classical
  ext T
  simp only [pastOf,packedNext,List.map_cons,List.mem_toFinset,List.mem_cons,
    unpack_piecePacked,withPieces,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (he|he|he|he)
    · exact Or.inr ⟨0,he.symm⟩
    · exact Or.inr ⟨1,he.symm⟩
    · exact Or.inr ⟨2,he.symm⟩
    · exact Or.inl he
  · rintro (h|⟨i,hi⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · have h : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
      rcases h i with rfl|rfl|rfl
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr (Or.inl hi.symm))

def CheckStep (c : Config) (t : PackedParams) : Prop :=
  (∀ i, 0 < unpackParams t i) ∧
  (∀ i : Fin 3, edgeCheck (unpack (outerPacked c.2.1 t) i)
    (unpack (outerPacked c.2.1 t) (i+1)) c.1) ∧
  (∀ i, ∀ S ∈ c.2.2, CheckDifferent (piecePacked c.2.1 t i) S) ∧
  (∀ i j, i ≠ j → CheckDifferent (piecePacked c.2.1 t i) (piecePacked c.2.1 t j)) ∧
  CheckInv (packedNext c.2 t)

instance (c : Config) (t : PackedParams) : Decidable (CheckStep c t) := by unfold CheckStep; infer_instance

set_option maxHeartbeats 2000000 in
theorem checkStep_prim : PrimrecRel CheckStep := by
  let P := @Primrec.fst Config PackedParams _ _
  let t := @Primrec.snd Config PackedParams _ _
  let r := Primrec.fst.comp P
  let s := Primrec.snd.comp P
  let T := Primrec.fst.comp s
  let L := Primrec.snd.comp s
  let O := outerPacked_prim.comp T t
  have C (i : Fin 3) := (piecePacked_prim i).comp T t
  have hp (i : Fin 3) : PrimrecPred (fun p : Config × PackedParams => 0 < unpackParams p.2 i) :=
    (int_le_prim.comp ((param_prim i).comp t) (Primrec.const 0)).not.of_eq (fun _ => not_le)
  have hb i := (edgeCheck_prim i).comp O r
  have ho i := (list_all_prim different_prim).comp (C i) L
  have hf (i j : Fin 3) : PrimrecPred (fun p : Config × PackedParams =>
      i ≠ j → CheckDifferent (piecePacked p.1.2.1 p.2 i) (piecePacked p.1.2.1 p.2 j)) := by
    by_cases he : i=j
    · apply Primrec.primrecPred
      exact (Primrec.const true).of_eq (by intro x; simp [he])
    · exact (different_prim.comp (C i) (C j)).of_eq (by simp [he])
  exact (forall3_prim hp).and ((forall3_prim hb).and ((forall3_prim ho).and
    ((forall3_prim (fun i => forall3_prim (hf i))).and
      (checkInv_prim.comp (packedNext_prim.comp s t)))))

set_option maxHeartbeats 2000000 in
theorem checkStep_exact (c : Config) (t : PackedParams) (hI : CheckInv c.2) :
    CheckStep c t ↔ GoodStep (unpack c.2.1) (pastOf c.2) c.1 (unpackParams t) := by
  let T := unpack c.2.1
  let a := unpackParams t
  have I := (checkInv_exact c.2).mp hI
  have reduce (hp : ∀ i, 0 < a i) :
      (∀ i : Fin 3, edgeCheck (unpack (outerPacked c.2.1 t) i)
          (unpack (outerPacked c.2.1 t) (i+1)) c.1) ↔
        ∀ z : ℂ, |z.re| ≤ (c.1 : ℝ) → |z.im| ≤ (c.1 : ℝ) → z ∈ region (outerTile T a) := by
    simp only [unpack_outerPacked]
    exact box_check_iff (outerTile T a) (signedArea_outer_pos T a hp I.1) c.1
  have inv : CheckInv (packedNext c.2 t) ↔ StageInvariant (outerTile T a)
      (withPieces (pastOf c.2) T a) := by
    rw [checkInv_exact,packedNext_past]
    change StageInvariant (unpack (outerPacked c.2.1 t)) _ ↔ _
    rw [unpack_outerPacked]
  have d (hp : ∀ i, 0 < a i) (i : Fin 3) : 0 < signedArea (nextPiece T a i) :=
    signedArea_piece_pos T a hp I.1 i
  constructor
  · rintro ⟨hp,hb,ho,hf,hi⟩
    refine ⟨hp,(reduce hp).mp hb,?_,?_,inv.mp hi⟩
    · intro S hS i
      apply (all_past_iff c.2 (fun S => Incommensurate (nextPiece T a i) S)).mp ?_ S hS
      intro Q hQ
      have hPos : 0 < signedArea (unpack Q) := (all_past_iff c.2 _).mpr I.2.1 Q hQ
      simpa only [unpack_piecePacked] using (different_exact (piecePacked c.2.1 t i) Q
        (by simpa only [unpack_piecePacked] using d hp i) hPos).mp (ho i Q hQ)
    · intro i j hij
      simpa only [unpack_piecePacked] using (different_exact (piecePacked c.2.1 t i)
        (piecePacked c.2.1 t j) (by simpa only [unpack_piecePacked] using d hp i)
        (by simpa only [unpack_piecePacked] using d hp j)).mp (hf i j hij)
  · intro h
    refine ⟨h.positive,(reduce h.positive).mpr h.cover,?_,?_,inv.mpr h.inv⟩
    · intro i S hS
      have hPos : 0 < signedArea (unpack S) := (all_past_iff c.2 _).mpr I.2.1 S hS
      have hOld := (all_past_iff c.2 (fun S => Incommensurate (nextPiece T a i) S)).mpr
        (fun T hT => h.old T hT i) S hS
      apply (different_exact (piecePacked c.2.1 t i) S
        (by simpa only [unpack_piecePacked] using d h.positive i) hPos).mpr
      simpa only [unpack_piecePacked] using hOld
    · intro i j hij
      apply (different_exact (piecePacked c.2.1 t i) (piecePacked c.2.1 t j)
        (by simpa only [unpack_piecePacked] using d h.positive i)
        (by simpa only [unpack_piecePacked] using d h.positive j)).mpr
      simpa only [unpack_piecePacked] using h.fresh i j hij

end LatticeTiling
end

/-! ## ComputableTiling -/
section
namespace LatticeTiling
open OMA.S_mo_307130
open Denumerable Encodable

def accept (c : Config) (n : ℕ) : Bool :=
  if CheckInv c.2 then decide (CheckStep c (Denumerable.ofNat PackedParams n)) else true

set_option maxHeartbeats 3000000 in
theorem accept_prim : Primrec₂ accept := by
  let A := @Primrec.fst Config ℕ _ _
  let B := @Primrec.snd Config ℕ _ _
  change Primrec (fun p : Config × ℕ => accept p.1 p.2)
  exact Primrec.ite (checkInv_prim.comp (Primrec.snd.comp A))
    (checkStep_prim.decide.comp A ((Primrec.ofNat PackedParams).comp B))
    (Primrec.const true)

set_option maxHeartbeats 3000000 in
theorem accept_exists (c : Config) : ∃ n, accept c n = true := by
  by_cases h : CheckInv c.2
  · have I := (checkInv_exact c.2).mp h
    obtain ⟨t,ht⟩ := exists_goodStep (unpack c.2.1) (pastOf c.2) I c.1
    refine ⟨encode (packParams t),?_⟩
    unfold accept
    rw [if_pos h,ofNat_encode]
    apply decide_eq_true_eq.mpr
    apply (checkStep_exact _ _ h).mpr
    simpa only [unpackParams_packParams] using ht
  · exact ⟨0,by simp [accept,h]⟩

def choosePacked (c : Config) : PackedParams :=
  Denumerable.ofNat PackedParams (Nat.find (accept_exists c))

set_option maxHeartbeats 3000000 in
theorem choosePacked_comp : Computable choosePacked :=
  (Primrec.ofNat PackedParams).to_comp.comp (computable_find accept_prim.to_comp accept_exists)

set_option maxHeartbeats 3000000 in
theorem choosePacked_passes (c : Config) (h : CheckInv c.2) :
    CheckStep c (choosePacked c) := by
  have hf := Nat.find_spec (accept_exists c)
  simpa only [accept,if_pos h,decide_eq_true_eq,choosePacked] using hf

def packedInitial : PackedState := (pack seed,[pack seed])

set_option maxHeartbeats 3000000 in
theorem packedInitial_valid : CheckInv packedInitial := by
  classical
  apply (checkInv_exact packedInitial).mpr
  simpa [packedInitial,pastOf,initial] using initial.valid

def packedStep (n : ℕ) (s : PackedState) : PackedState :=
  packedNext s (choosePacked (n+1,s))

set_option maxHeartbeats 3000000 in
theorem packedStep_comp : Computable₂ packedStep := by
  change Computable (fun p : ℕ × PackedState => packedStep p.1 p.2)
  exact packedNext_prim.to_comp.comp Computable.snd
    (choosePacked_comp.comp ((Primrec.succ.to_comp.comp Computable.fst).pair Computable.snd))

def packedRun (n : ℕ) : PackedState :=
  Nat.rec packedInitial packedStep n

set_option maxHeartbeats 3000000 in
theorem packedRun_comp : Computable packedRun :=
  computable_stages packedInitial packedStep_comp

set_option maxHeartbeats 3000000 in
theorem packedRun_valid (n : ℕ) : CheckInv (packedRun n) := by
  induction n with
  | zero => exact packedInitial_valid
  | succ n ih =>
    have h := choosePacked_passes (n+1,packedRun n) ih
    exact h.2.2.2.2

def packedCfg (n : ℕ) : Config := (n+1,packedRun n)
set_option maxHeartbeats 3000000 in
theorem packedCfg_comp : Computable packedCfg :=
  Primrec.succ.to_comp.pair packedRun_comp

def packedParamAt (n : ℕ) : PackedParams := choosePacked (packedCfg n)
set_option maxHeartbeats 3000000 in
theorem packedParamAt_comp : Computable packedParamAt :=
  choosePacked_comp.comp packedCfg_comp

def finalParams (n : ℕ) : Fin 3 → ℤ := unpackParams (packedParamAt n)

set_option maxHeartbeats 3000000 in
theorem packedRun_eq (n : ℕ) :
    unpack (packedRun n).1 = outerAt seed finalParams n ∧
    pastOf (packedRun n) = pastAt finalParams n := by
  induction n with
  | zero =>
    classical
    constructor
    · exact unpack_pack seed
    · simp [packedRun,packedInitial,pastOf,pastAt]
  | succ n ih =>
    constructor
    · change unpack (outerPacked (packedRun n).1 (packedParamAt n)) =
        outerTile (outerAt seed finalParams n) (finalParams n)
      rw [unpack_outerPacked,ih.1]
      rfl
    · change pastOf (packedNext (packedRun n) (packedParamAt n)) =
        withPieces (pastAt finalParams n) (outerAt seed finalParams n) (finalParams n)
      rw [packedNext_past,ih.1,ih.2]
      rfl

set_option maxHeartbeats 3000000 in
theorem finalParams_good (n : ℕ) :
    GoodStep (outerAt seed finalParams n) (pastAt finalParams n) (n+1) (finalParams n) := by
  have h := choosePacked_passes (packedCfg n) (packedRun_valid n)
  have he := (checkStep_exact (packedCfg n) (packedParamAt n) (packedRun_valid n)).mp h
  change GoodStep (unpack (packedRun n).1) (pastOf (packedRun n)) (n+1) (finalParams n) at he
  rw [(packedRun_eq n).1,(packedRun_eq n).2] at he
  exact he

private def pieceCorner (j i : Fin 3) (n : ℕ) : LatticePoint :=
  unpack (piecePacked (packedRun (n/3)).1 (packedParamAt (n/3)) i) j

set_option maxHeartbeats 3000000 in
private theorem pieceCorner_comp (j i : Fin 3) : Computable (pieceCorner j i) := by
  let D := (Primrec.nat_div.comp Primrec.id (Primrec.const 3)).to_comp
  exact (vertex_prim j).to_comp.comp
    ((piecePacked_prim i).to_comp.comp
      (Computable.fst.comp (packedRun_comp.comp D)) (packedParamAt_comp.comp D))

private def afterSeedCorner (j : Fin 3) (n : ℕ) : LatticePoint :=
  if n%3=0 then pieceCorner j 0 n else if n%3=1 then pieceCorner j 1 n else pieceCorner j 2 n

set_option maxHeartbeats 3000000 in
private theorem afterSeedCorner_comp (j : Fin 3) : Computable (afterSeedCorner j) := by
  let D := Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  exact (Computable.cond ((Primrec.eq.comp D (Primrec.const 0)).decide.to_comp)
    (pieceCorner_comp j 0)
    (Computable.cond ((Primrec.eq.comp D (Primrec.const 1)).decide.to_comp)
      (pieceCorner_comp j 1) (pieceCorner_comp j 2))).of_eq (fun n => by
        simp [afterSeedCorner,Bool.cond_decide])

set_option maxHeartbeats 3000000 in
private theorem afterSeedCorner_eq (j : Fin 3) (n : ℕ) :
    afterSeedCorner j n = enumerate seed finalParams (n+1) j := by
  let i : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
  have e (k : Fin 3) : pieceCorner j k n =
      pieceAt seed finalParams (n/3) k j := by
    unfold pieceCorner
    rw [unpack_piecePacked,(packedRun_eq (n/3)).1]
    rfl
  change afterSeedCorner j n = pieceAt seed finalParams (n/3) i j
  unfold afterSeedCorner
  by_cases h₀ : n%3=0
  · have hi : i=0 := Fin.ext h₀
    rw [if_pos h₀,hi,e]
  · rw [if_neg h₀]
    by_cases h₁ : n%3=1
    · have hi : i=1 := Fin.ext h₁
      rw [if_pos h₁,hi,e]
    · have hi : i=2 := Fin.ext (by dsimp [i]; omega)
      rw [if_neg h₁,hi,e]

set_option maxHeartbeats 3000000 in
theorem finalCorner_comp (j : Fin 3) : Computable (fun n => enumerate seed finalParams n j) := by
  have h : Computable₂ (fun (_ : ℕ) n => afterSeedCorner j n) :=
    ((afterSeedCorner_comp j).comp Computable.snd).to₂
  apply (Computable.nat_casesOn Computable.id (Computable.const (seed j)) h).of_eq
  intro n
  cases n with
  | zero => rfl
  | succ n => exact afterSeedCorner_eq j n

end LatticeTiling

open LatticeTiling OMA.S_mo_307130

theorem OMA.solution : type_of% @OMA.S_mo_307130.main := by
  let tile := enumerate seed finalParams
  obtain ⟨htiling, hinc⟩ := enumeration_good finalParams finalParams_good
  obtain ⟨harea, hcover, hdisjoint⟩ := htiling
  refine ⟨tile, finalCorner_comp, harea, hcover, ?_⟩
  intro m n hmn
  obtain ⟨hside, hangle, harea_ne⟩ := hinc m n hmn
  exact ⟨hdisjoint m n hmn, harea_ne, fun i j => ⟨hside i j, hangle i j⟩⟩

end

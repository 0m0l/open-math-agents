import Mathlib

/-!
# Ideal Boundary of Non-Simply-Connected Hyperbolic Manifolds Need Not Be a Sphere

Source: https://mathoverflow.net/questions/273827
(Question body modeling hyperbolic n-space H^n as the polar cap of the ray projectivization
of Minkowski space R^{n,1}, the ideal boundary S^{n-1} as the projectivization of the
future light cone, limit set L(Gamma) = closure(Gamma x) intersect S^{n-1}, ordinary set
O(Gamma) = S^{n-1} \ L(Gamma), and boundary dM = O(Gamma)/Gamma; comment [4] by Lee Mosher
pointing out that dM being homeomorphic to S^{n-1} holds in the simply connected case,
NOT more generally.)

We formalize the Minkowski / Klein projective model and prove:
1. For every n >= 1, ray projectivization proj n maps the future timelike cone inH n
   surjectively onto the open Klein ball kleinDisk n and the future light cone inLight n
   surjectively onto the ideal sphere idealSphere n, with exact positive-ray fibers.
2. For n = 2, the cyclic Lorentz-boost group Gamma = {boostDisk k | k in Z} preserves the
   Minkowski bilinear form, preserves inH 2 and inLight 2, acts freely on kleinDisk 2,
   and has exact limit set L(Gamma) = {![1, 0], ![-1, 0]} subset idealSphere 2 (the
   closure of the orbit of 0 intersected with idealSphere 2).
3. The ordinary set ordSet = {u : idealSphere 2 | u.1 ∉ {![1, 0], ![-1, 0]}} equals
   {u : idealSphere 2 | u.1 1 != 0}; the quotient dM = ordSet / Gamma is homeomorphic
   to Bool x AddCircle (1 : R) (two disjoint circles S^1 + S^1), is NOT connected, and
   is therefore NOT homeomorphic to idealSphere 2 (which IS connected).
4. By contrast, in the simply connected case (trivial subgroup Gamma = {1}), the limit
   set is empty and the boundary quotient is homeomorphic to idealSphere n for all n >= 1.

What is not stated: the general Ratcliffe Theorem 12.6.5 that (H^n union O(Gamma))/Gamma
is a manifold with boundary for arbitrary discrete torsion-free Gamma subset Isom(H^n), or
the multiplicity of smooth structures on the compactification (comment [2]).

Credit: @yhay81
-/

namespace OMA.S_mo_273827

/-- Minkowski space `R^{n,1}` written as `(x_0, (x_1, ..., x_n))`. -/
abbrev Mink (n : ℕ) : Type := ℝ × (Fin n → ℝ)

/-- The Minkowski bilinear form `x_1 y_1 + ... + x_n y_n - x_0 y_0`. -/
def minkForm (n : ℕ) (x y : Mink n) : ℝ :=
  (∑ i : Fin n, x.2 i * y.2 i) - x.1 * y.1

/-- Future timelike cone representing `H^n` before projectivization. -/
def inH (n : ℕ) (x : Mink n) : Prop :=
  minkForm n x x < 0 ∧ 0 < x.1

/-- Future light cone representing `S^{n-1}` before projectivization. -/
def inLight (n : ℕ) (x : Mink n) : Prop :=
  minkForm n x x = 0 ∧ 0 < x.1

/-- Ray projectivization onto the affine chart `{x_0 = 1}`. -/
noncomputable def proj (n : ℕ) (x : Mink n) : Fin n → ℝ :=
  fun i => x.2 i / x.1

/-- Open Klein disk model of hyperbolic `n`-space. -/
def kleinDisk (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∑ i : Fin n, u i ^ 2 < 1}

/-- Ideal boundary sphere `S^{n-1}` in the Klein model. -/
def idealSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∑ i : Fin n, u i ^ 2 = 1}

/-- Lorentz boost of rapidity `t` in `R^{2,1}` along the first spatial axis. -/
noncomputable def boost (t : ℝ) (x : Mink 2) : Mink 2 :=
  (Real.cosh t * x.1 + Real.sinh t * x.2 0,
   ![Real.sinh t * x.1 + Real.cosh t * x.2 0, x.2 1])

/-- Projective action of `boost t` on the Klein disk and its boundary `S^1`. -/
noncomputable def boostDisk (t : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(Real.sinh t + Real.cosh t * u 0) / (Real.cosh t + Real.sinh t * u 0),
    u 1 / (Real.cosh t + Real.sinh t * u 0)]

/-- The two limit points `{(1, 0), (-1, 0)}` of the cyclic boost group on `S^1`. -/
def limitPts : Set (Fin 2 → ℝ) :=
  {![1, 0], ![-1, 0]}

/-- Ordinary set `O(Gamma) = S^1 \ L(Gamma)` as a subtype of `idealSphere 2`. -/
def ordSet : Type :=
  {u : idealSphere 2 // u.1 ∉ limitPts}

instance : TopologicalSpace ordSet := instTopologicalSpaceSubtype

/-- Equivalence relation on `ordSet` identifying points in the same `Gamma = <boostDisk 1>` orbit. -/
def ordSetoid : Setoid ordSet where
  r u v := ∃ k : ℤ, v.1.1 = boostDisk (k : ℝ) u.1.1
  iseqv :=
    { refl := fun u => ⟨0, by
        funext i; fin_cases i <;> simp [boostDisk]⟩
      symm := fun {u v} ⟨k, hk⟩ => ⟨-k, by
        rw [hk]
        have hden : ∀ (t : ℝ) (x : Fin 2 → ℝ), x ∈ idealSphere 2 →
            0 < Real.cosh t + Real.sinh t * x 0 := by
          intro t x hx
          have hsq : x 0 ^ 2 ≤ 1 := by
            simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hx
            nlinarith [sq_nonneg (x 1)]
          have hlt : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
            have := Real.cosh_sq_sub_sinh_sq t; linarith
          have hch : 0 < Real.cosh t := Real.cosh_pos t
          nlinarith [sq_nonneg (Real.cosh t + Real.sinh t * x 0)]
        have hd1 := (hden (k : ℝ) u.1.1 u.1.2).ne'
        have hd2 : Real.cosh (-(k : ℝ)) + Real.sinh (-(k : ℝ)) *
            ((Real.sinh (k : ℝ) + Real.cosh (k : ℝ) * u.1.1 0) /
              (Real.cosh (k : ℝ) + Real.sinh (k : ℝ) * u.1.1 0)) =
            (Real.cosh (k : ℝ) + Real.sinh (k : ℝ) * u.1.1 0)⁻¹ := by
          rw [Real.cosh_neg, Real.sinh_neg]
          field_simp [hd1]
          have := Real.cosh_sq_sub_sinh_sq (k : ℝ)
          linarith
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, boostDisk, Matrix.cons_val_zero, Int.cast_neg]
          have hd1' : Real.cosh (k : ℝ) + u.1.1 0 * Real.sinh (k : ℝ) ≠ 0 := by
            intro h0; exact hd1 (by linear_combination h0)
          rw [hd2, Real.cosh_neg, Real.sinh_neg]
          field_simp [hd1, hd1']
          have := Real.cosh_sq_sub_sinh_sq (k : ℝ)
          linear_combination -u.1.1 0 * this
        · simp only [Fin.mk_one, Fin.isValue, boostDisk, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.head_cons, Int.cast_neg]
          rw [hd2]; field_simp [hd1]⟩
      trans := fun {u v w} ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨k2 + k1, by
        rw [h2, h1]
        have hden : ∀ (t : ℝ) (x : Fin 2 → ℝ), x ∈ idealSphere 2 →
            0 < Real.cosh t + Real.sinh t * x 0 := by
          intro t x hx
          have hsq : x 0 ^ 2 ≤ 1 := by
            simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hx
            nlinarith [sq_nonneg (x 1)]
          have hlt : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
            have := Real.cosh_sq_sub_sinh_sq t; linarith
          have hch : 0 < Real.cosh t := Real.cosh_pos t
          nlinarith [sq_nonneg (Real.cosh t + Real.sinh t * x 0)]
        have hd1 := (hden (k1 : ℝ) u.1.1 u.1.2).ne'
        have hadd : ∀ s t : ℝ, Real.cosh (s + t) = Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t ∧
            Real.sinh (s + t) = Real.sinh s * Real.cosh t + Real.cosh s * Real.sinh t :=
          fun s t => ⟨Real.cosh_add s t, Real.sinh_add s t⟩
        have hc := (hadd (k2 : ℝ) (k1 : ℝ)).1
        have hs := (hadd (k2 : ℝ) (k1 : ℝ)).2
        have hden_eq : Real.cosh (k2 : ℝ) + Real.sinh (k2 : ℝ) *
            ((Real.sinh (k1 : ℝ) + Real.cosh (k1 : ℝ) * u.1.1 0) /
              (Real.cosh (k1 : ℝ) + Real.sinh (k1 : ℝ) * u.1.1 0)) =
            (Real.cosh ((k2 : ℝ) + (k1 : ℝ)) + Real.sinh ((k2 : ℝ) + (k1 : ℝ)) * u.1.1 0) /
              (Real.cosh (k1 : ℝ) + Real.sinh (k1 : ℝ) * u.1.1 0) := by
          rw [hc, hs]; field_simp [hd1]; ring
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, boostDisk, Matrix.cons_val_zero, Int.cast_add]
          rw [hden_eq, hc, hs]; field_simp [hd1]; ring
        · simp only [Fin.mk_one, Fin.isValue, boostDisk, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.head_cons, Int.cast_add]
          rw [hden_eq]; field_simp [hd1]⟩ }

/-- Topological quotient `dM = O(Gamma) / Gamma` for the hyperbolic cylinder `H^2 / Z`. -/
def cylBoundary : Type := Quotient ordSetoid

instance : TopologicalSpace cylBoundary := instTopologicalSpaceQuotient

theorem main : (∀ n : ℕ, 1 ≤ n → (∀ x : Mink n, inH n x → proj n x ∈ kleinDisk n) ∧ (∀ u ∈ kleinDisk n, ∃ x : Mink n, inH n x ∧ proj n x = u) ∧ (∀ x : Mink n, inLight n x → proj n x ∈ idealSphere n) ∧ (∀ u ∈ idealSphere n, ∃ x : Mink n, inLight n x ∧ proj n x = u) ∧ (∀ x y : Mink n, 0 < x.1 → 0 < y.1 → (proj n x = proj n y ↔ ∃ c : ℝ, 0 < c ∧ y = (c * x.1, c • x.2)))) ∧ (∀ s t : ℝ, ∀ x y : Mink 2, boost 0 x = x ∧ boost (s + t) x = boost s (boost t x) ∧ minkForm 2 (boost t x) (boost t y) = minkForm 2 x y ∧ (inH 2 x → inH 2 (boost t x)) ∧ (inLight 2 x → inLight 2 (boost t x)) ∧ (0 < x.1 → boostDisk t (proj 2 x) = proj 2 (boost t x))) ∧ (∀ k : ℤ, ∀ u ∈ kleinDisk 2, boostDisk (k : ℝ) u = u → k = 0) ∧ (closure {u : Fin 2 → ℝ | ∃ k : ℤ, u = boostDisk (k : ℝ) 0} ∩ idealSphere 2 = limitPts) ∧ (∀ u : idealSphere 2, u.1 ∉ limitPts ↔ u.1 1 ≠ 0) ∧ Nonempty (cylBoundary ≃ₜ Bool × AddCircle (1 : ℝ)) ∧ ConnectedSpace (idealSphere 2) ∧ ¬ ConnectedSpace cylBoundary ∧ ¬ Nonempty (cylBoundary ≃ₜ idealSphere 2) ∧ (∀ n : ℕ, Nonempty (Quotient (⊥ : Setoid (idealSphere n)) ≃ₜ idealSphere n)) := by sorry

end OMA.S_mo_273827

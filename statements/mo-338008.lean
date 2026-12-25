import Mathlib

/-!
# Algebraic cusp disk `y^2 = x^3`, trefoil complement `SL(2, ℝ)/SL(2, ℤ)`, and ideal tetrahedra

Source: https://mathoverflow.net/questions/338008
Where the claims appear:
- Question body: asks for descriptions of `S^3 \ ν(K)`, `B^4 \ ν(D)`, and `∂(B^4 \ ν(D))` for
  knots such as the trefoil and figure-eight knot.
- Question comments [3] and [5]: identify the cone disk of the trefoil knot with the algebraic
  cusp curve `y^2 = x^3` in `ℂ^2`, note that the complement of the cone disk splits as
  `(S^3 \ K) × ℝ`, identify the trefoil complement with `SL(2, ℝ) / SL(2, ℤ)`, and note the
  figure-eight knot complement triangulation by two regular ideal hyperbolic tetrahedra.

This formalization establishes:
1. Unique weighted `ℝ_{>0}`-scaling retraction (Comments [3] and [5]): under the weighted
   action `t · (x, y) = (t^2 x, t^3 y)` (`t > 0`), the cusp curve `{y^2 = x^3} ⊂ ℂ^2` and its
   complement `ℂ^2 \ {y^2 = x^3}` are invariant; every nonzero `(x, y) ∈ ℂ^2` meets the unit
   sphere `S^3 = {|x|^2 + |y|^2 = 1}` in a UNIQUE orbit point `t · (x, y)`, yielding an explicit
   bijection `ℂ^2 \ {y^2 = x^3} ≃ (S^3 \ K_{2,3}) × ℝ_{>0}`.
2. Exact `(2, 3)`-torus-knot parametrization and unique cusp singularity: there is a unique
   `r ∈ (0, 1)` with `r^2 + r^3 = 1`, the map `θ ↦ (r · e^{2iθ}, r^{3/2} · e^{3iθ})` (for
   `e^{iθ} ∈ S^1`, i.e., `u : {u : ℂ // ‖u‖ = 1} ↦ (r • u^2, s • u^3)` with `r^2 = s^{4/3}` —
   equivalently `u ↦ (a^2 * u^2, a^3 * u^3)` with `a > 0` unique root of `a^4 + a^6 = 1`) is a
   bijection from the unit circle `S^1` onto `K_{2,3} = {y^2 = x^3 ∧ ‖x‖^2 + ‖y‖^2 = 1}`; and
   the gradient `(-3 x^2, 2 y)` of `y^2 - x^3` vanishes iff `(x, y) = (0, 0)`.
3. Exact trefoil-group / `B_3` / `SL(2, ℤ)` algebraic relations (Comment [5]):
   - The standard `SL(2, ℤ)` matrices `σ_1 = [[1, 1], [0, 1]]`, `σ_2 = [[1, 0], [-1, 1]]`
     satisfy the braid relation `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2`, and with `u = σ_1 σ_2 σ_1`,
     `v = σ_1 σ_2`, we have `u^2 = v^3 = -I`, `u^4 = v^6 = I`, `σ_1 = v⁻¹ u`, and `σ_2 = u⁻¹ v^2`
     (so `SL(2, ℤ)` is a quotient of the trefoil knot group `⟨u, v | u^2 = v^3⟩ ≅ B_3`).
   - Free-group relation equivalence: in any group `G`, elements `u, v` satisfy `u^2 = v^3` iff
     `σ_1 = v⁻¹ u` and `σ_2 = u⁻¹ v^2` satisfy `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2` with `u = σ_1 σ_2 σ_1`
     and `v = σ_1 σ_2`.
   - The abelianization homomorphism `u ↦ 3, v ↦ 2` satisfies `2 * 3 = 3 * 2` and sends `σ_1`
     and `σ_2` to `1` (`H_1(S^3 \ K_{2,3}) ≅ ℤ`).
4. Thurston's two regular ideal hyperbolic tetrahedra for the figure-eight knot complement
   (Comment [5]): `ω = (1 + i √3) / 2 ∈ ℂ` satisfies `ω^2 - ω + 1 = 0`, `1 - ω = ω⁻¹`,
   `‖ω‖ = 1`, `‖1 - ω‖ = 1`, `0 < ω.im`, `ω^3 = -1`, `ω^6 = 1`, and the gluing equations
   `ω^2 * (1 - ω)⁻¹ * ω^2 * (1 - ω)⁻¹ = 1` and `ω * (1 - ω) = 1` (each edge meeting `6` dihedral
   angles of `π/3`, summing to `2π`).

Not formalized here: diffeomorphism between `S^3 \ K_{2,3}` and `SL(2, ℝ) / SL(2, ℤ)`, or the
complete hyperbolic metric on `S^3 \ 4_1`.

Credit: @yhay81
-/

namespace OMA.S_mo_338008

/-- Complex cusp curve `{y^2 = x^3} ⊂ ℂ^2`. -/
def cuspSet : Set (ℂ × ℂ) :=
  {p | p.2 ^ 2 = p.1 ^ 3}

/-- Unit 3-sphere `{|x|^2 + |y|^2 = 1} ⊂ ℂ^2`. -/
def sphere3 : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The trefoil knot `K_{2,3} = cuspSet ∩ sphere3 ⊂ S^3`. -/
def trefoil : Set (ℂ × ℂ) :=
  cuspSet ∩ sphere3

/-- Weighted `ℝ_{>0}`-scaling action `t · (x, y) = (t^2 x, t^3 y)`. -/
def wScale (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((t ^ 2 : ℂ) * p.1, (t ^ 3 : ℂ) * p.2)

/-- Braid generators `σ_1 = [[1, 1], [0, 1]]` and `σ_2 = [[1, 0], [-1, 1]]` in `SL(2, ℤ)`. -/
def sig1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
def sig2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 1]]

/-- Regular ideal tetrahedron shape parameter `ω = (1 + i √3) / 2`. -/
noncomputable def omegaShape : ℂ :=
  ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem main :
    ((∀ (t : ℝ) (p : ℂ × ℂ), 0 < t → (wScale t p ∈ cuspSet ↔ p ∈ cuspSet)) ∧
      ∃ f : {p : ℂ × ℂ // p ∉ cuspSet} → {p : ℂ × ℂ // p ∈ sphere3 ∧ p ∉ cuspSet} × {t : ℝ // 0 < t},
        Function.Bijective f ∧ ∀ p, wScale (f p).2.1 (f p).1.1 = p.1) ∧
    ((∃! a : ℝ, 0 < a ∧ a ^ 4 + a ^ 6 = 1) ∧
      (∀ a : ℝ, 0 < a → a ^ 4 + a ^ 6 = 1 →
        let f : {z : ℂ // ‖z‖ = 1} → ℂ × ℂ := fun u => ((a : ℂ) ^ 2 * u.1 ^ 2, (a : ℂ) ^ 3 * u.1 ^ 3);
        (∀ u, f u ∈ trefoil) ∧ Function.Injective f ∧ ∀ p ∈ trefoil, ∃ u, f u = p) ∧
      (∀ p : ℂ × ℂ, p ∈ cuspSet → (-3 * p.1 ^ 2 = 0 ∧ 2 * p.2 = 0 ↔ p = (0, 0)))) ∧
    ((sig1.det = 1 ∧ sig2.det = 1 ∧
        sig1 * sig2 * sig1 = sig2 * sig1 * sig2 ∧
        (let u := sig1 * sig2 * sig1; let v := sig1 * sig2;
          u ^ 2 = -1 ∧ v ^ 3 = -1 ∧ u ^ 2 = v ^ 3 ∧ u ^ 4 = 1 ∧ v ^ 6 = 1 ∧
          v * sig1 = u ∧ u * sig2 = v ^ 2)) ∧
      (∀ (G : Type) [Group G] (u v : G),
        u ^ 2 = v ^ 3 ↔
          (let s1 := v⁻¹ * u; let s2 := u⁻¹ * v ^ 2;
            s1 * s2 * s1 = s2 * s1 * s2 ∧ s1 * s2 * s1 = u ∧ s1 * s2 = v)) ∧
      (2 * (3 : ℤ) = 3 * 2 ∧ (3 : ℤ) - 2 = 1)) ∧
    (omegaShape ^ 2 - omegaShape + 1 = 0 ∧
      omegaShape * (1 - omegaShape) = 1 ∧
      ‖omegaShape‖ = 1 ∧ ‖1 - omegaShape‖ = 1 ∧
      0 < omegaShape.im ∧
      omegaShape ^ 3 = -1 ∧ omegaShape ^ 6 = 1 ∧
      omegaShape ^ 2 * (1 - omegaShape)⁻¹ * omegaShape ^ 2 * (1 - omegaShape)⁻¹ = 1) := by
  sorry

end OMA.S_mo_338008

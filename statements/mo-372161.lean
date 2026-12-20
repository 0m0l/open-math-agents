import Mathlib

/-!
# The Hitchin translation identity does not force constant fiber dimension

Sources: https://mathoverflow.net/questions/372161/hitchin-map-and-vector-bundles
and https://arxiv.org/abs/1202.2961 (Remark 2.3 and Proposition 5.1).

The question asks why the spaces H⁰(X, End₀(E) ⊗ K_X(-x)) form a vector bundle
and whether the Hitchin translation identity forces their dimensions to be constant.
In the paper, X has genus at least four and E is generic stable. Remark 2.3 and
Serre duality give surjective evaluation at every point. The evaluation map from
the trivial bundle of global sections to End₀(E) ⊗ K_X then splits locally by
lifting a local frame. Its kernel is locally free and its fiber at x is precisely
the space of sections vanishing at x.

For the semistable E in the question, the identity can hold at every point even
when the dimensions differ. We formalize this counterexample in coordinates.

Use the smooth double cover of the complex projective line with affine charts
y² = x⁹ − x and z² = t − t⁹, with t = 1/x and z = y/x⁵ on the overlap.
Both branch polynomials have simple roots. The cover is finite, hence projective,
and has ten simple branch points, hence genus four. Let p be the point at infinity
and q = (0, 0). The differential dx/y is a local frame on the affine chart and
equals −t³ dt/z on the other chart. The function t has order two at p, so the
divisor of dx/y is 6p. Let L = O(q − p) and E = O ⊕ L. Both summands have degree
zero. Every line subbundle has a nonzero projection into a summand, so has degree
at most zero. This proves semistability of this rank-two bundle.

Write A = ℂ[x,y]/(y² − x⁹ + x). A trace-free section in the rational canonical
frame dx/y has diagonal entries a and −a, L entry b, and L⁻¹ entry xc. The
divisor bounds for these three independent entries are 6p, 5p + q, and 7p − q.
On the affine chart the allowable functions for the entries are A,
A + (y/x)ℂ[x], and the ideal (x,y) of A, respectively. At p, x and y have pole
orders two and nine. In the expression f(x) + y g(x) the even and odd pole
orders cannot cancel. Even the term y/x has pole order seven, above the bound
for b. The L⁻¹ entry is divisible by x after excluding the y terms. The resulting
coefficient spaces for a, b, and c are exactly polynomials of degrees at most
3, 2, and 2. Coefficients are indexed from degree zero.

Away from p and q, evaluation uses dx/y and the rational frame of L. At q the
local frame of L is y/x. In this frame the off-diagonal entries are b x/y and
yc, both zero at q. At p the odd off-diagonal pole bounds cannot be attained, so
both entries vanish there too. The diagonal evaluation at p is the degree-three
coefficient in the frame x³ dx/y.

The top Hitchin component is the determinant. A section of K_X² lies in
H⁰(K_X²(-x)) precisely when its value in the local frame is zero. Thus the
pointwise determinant test in the theorem is the full translation identity,
with the test applied to every global trace-free section whose determinant
vanishes at x. The kernels at q and (1, 0) have dimensions nine and seven.
The branch polynomial is nonsquare, so the curve is irreducible, and these
spaces cannot be the fibers of a vector bundle on it.
-/

namespace OMA.S_mo_372161

noncomputable section

abbrev Point := Option {uv : ℂ × ℂ // uv.2 ^ 2 = uv.1 ^ 9 - uv.1}

def q : Point := some ⟨(0, 0), by norm_num⟩

def s : Point := some ⟨(1, 0), by norm_num⟩

abbrev Sections := (Fin 4 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)

abbrev Entries := ℂ × ℂ × ℂ

/-- Coefficients are indexed from the constant term. -/
def evalPoly (n : ℕ) (x : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun a := ∑ i : Fin n, a i * x ^ (i : ℕ)
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' k a := by simp [mul_assoc, Finset.mul_sum]

def diagonal (f : Sections →ₗ[ℂ] ℂ) : Sections →ₗ[ℂ] Entries :=
  f.prod 0

def diagAt (x : ℂ) : Sections →ₗ[ℂ] ℂ :=
  (evalPoly 4 x).comp (LinearMap.fst ℂ _ _)

def affineEval (x : ℂ) : Sections →ₗ[ℂ] Entries :=
  (diagAt x).prod
    (((evalPoly 3 x).comp (LinearMap.fst ℂ _ _)).prod
      ((x • evalPoly 3 x).comp (LinearMap.snd ℂ _ _)) |>.comp (LinearMap.snd ℂ _ _))

def evalFiber : Point → Sections →ₗ[ℂ] Entries
  | none => diagonal ((LinearMap.proj (3 : Fin 4)).comp (LinearMap.fst ℂ _ _))
  | some uv =>
      if uv.1.1 = 0 then diagonal (diagAt 0) else affineEval uv.1.1

/-- The space of sections vanishing at the specified point. -/
def vanishing (x : Point) : Submodule ℂ Sections := (evalFiber x).ker

/-- The value of the determinant in the induced frame of the squared canonical bundle. -/
def hitchinValue (x : Point) (u : Sections) : ℂ :=
  let v := evalFiber x u;
  -v.1 ^ 2 - v.2.1 * v.2.2

theorem main :
    (∀ (x : Point) (u : Sections),
      u ∈ vanishing x ↔
        ∀ v : Sections, hitchinValue x v = 0 → hitchinValue x (u + v) = 0) ∧
    Module.finrank ℂ (vanishing q) = 9 ∧
    Module.finrank ℂ (vanishing s) = 7 := by
  sorry

end

end OMA.S_mo_372161

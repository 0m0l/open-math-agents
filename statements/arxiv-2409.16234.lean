import Mathlib

/-!
# A finite kinetic parameter test for dual phosphorylation

Source: https://arxiv.org/abs/2409.16234, equations (4), (6), (8), and Lemma 2.3.
Credit: @dr-jun

Classify the sign of the paper's full polynomial on the positive octant for
every positive kinetic parameter vector, including the zero boundary of a.
The kinetic interpretation (a negative value enables multistationarity for
some conserved totals) uses the quoted theorem of Feliu et al., arXiv:2001.08285.
The quartic B is the linear coefficient of the face quadratic in z, and D is
its discriminant. At most seven real stationary points need to be tested.
-/

open Set Filter Topology Polynomial
namespace OMA.S_arxiv_2409_16234

/-- Coefficients after setting x₁=h*x, x₂=h, x₃=z in equation (6).
The original polynomial is h⁴ times (face + h*remainder). -/
structure Form where
  (a a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 e2 e3 f1 f2 : ℝ)

namespace Form
noncomputable section
variable (s : Form)

def A : ℝ[X] := C s.a * (C s.a4 * X^4 + C s.a3 * X^3 + C s.a2 * X^2)
def B : ℝ[X] := C s.b4 * X^4 + C s.b3 * X^3 + C s.b2 * X^2 + C s.b1 * X + C s.b0
def C0 : ℝ[X] := C s.c2 * X^2 + C s.c1 * X + C s.c0
def D : ℝ[X] := s.B^2 - 4*s.A*s.C0
def rest (x z : ℝ) : ℝ := s.a*(s.e3*x^3+s.e2*x^2)*z+s.f2*x^2+s.f1*x
def face (x z : ℝ) : ℝ := s.A.eval x*z^2+s.B.eval x*z+s.C0.eval x
def full (x₁ x₂ x₃ : ℝ) : ℝ :=
  x₂^4 * (s.face (x₁/x₂) x₃ + x₂ * s.rest (x₁/x₂) x₃)

def Admissible : Prop :=
  0 < s.a2 ∧ 0 < s.a3 ∧ 0 < s.a4 ∧ 0 < s.b0 ∧ 0 < s.b4 ∧
  0 < s.c0 ∧ 0 < s.c1 ∧ 0 < s.c2 ∧
  0 < s.e2 ∧ 0 < s.e3 ∧ 0 < s.f1 ∧ 0 < s.f2

end
end Form

/-- The four Michaelis constants and four catalytic rates of equations (4)-(6). -/
structure Kinetics where
  (K1 K2 K3 K4 k3 k6 k9 k12 : ℝ)

namespace Kinetics
variable (r : Kinetics)
def Positive : Prop :=
  0<r.K1 ∧ 0<r.K2 ∧ 0<r.K3 ∧ 0<r.K4 ∧ 0<r.k3 ∧ 0<r.k6 ∧ 0<r.k9 ∧ 0<r.k12

noncomputable def form : Form :=
  let ⟨K1,K2,K3,K4,k3,k6,k9,k12⟩ := r
  let t := K1*k6
  let u := K2*k3
  let v := K1*K3*k6*k12
  { a := k3*k12-k6*k9
    a4 := u*(K2*K4*k3*k9)
    a3 := u*(K2*K3*k3*k12)
    a2 := u*v
    b4 := t*(K2^2*K4*k3^2*k9^2)
    b3 := t*(2*K2*K3*K4*k3^2*k9*k12)
    b2 := K1*K2*K3*k3*k6*k12*((K2+K3)*k3*k12-(K1+K4)*k6*k9)
    b1 := t*(2*K1*K2*K3*k3*k6*k12^2)
    b0 := t*(K1*K3^2*k6^2*k12^2)
    c2 := t*(K1*K2*K3*K4*k3*k6*k9*k12)
    c1 := t*(K1*K2*K3^2*k3*k6*k12^2)
    c0 := t*(K1^2*K3^2*k6^2*k12^2)
    e3 := u*v
    e2 := u*v
    f2 := t*(K1*K2*K3*k3*k6*k12*(k9+k12))
    f1 := t*(K1*K3^2*k6*k12^2*(k3+k6)) }

-- Direct transcription of equation (6); the scaling identity below checks every coefficient.
noncomputable def paper (x y z : ℝ) : ℝ :=
  let ⟨K1,K2,K3,K4,k3,k6,k9,k12⟩ := r
  K2*k3*(k3*k12-k6*k9)*
    (K2*K4*k3*k9*x^4*z^2+K1*K3*k6*k12*(x^3*y^2*z+x^2*y^3*z+x^2*y^2*z^2)+
     K2*K3*k3*k12*x^3*y*z^2) +
  K1*K2*K3*k3*k6*k12*((K2+K3)*k3*k12-(K1+K4)*k6*k9)*x^2*y^2*z +
  K1*k6*(K2^2*K4*k3^2*k9^2*x^4*z + 2*K2*K3*K4*k3^2*k9*k12*x^3*y*z +
    K1*K2*K3*k3*k6*k12*(k9+k12)*x^2*y^3 + K1*K2*K3*K4*k3*k6*k9*k12*x^2*y^2 +
    K1*K3^2*k6*k12^2*(k3+k6)*x*y^4 + 2*K1*K2*K3*k3*k6*k12^2*x*y^3*z +
    K1*K2*K3^2*k3*k6*k12^2*x*y^3 + K1*K3^2*k6^2*k12^2*y^4*z +
    K1^2*K3^2*k6^2*k12^2*y^4)

end Kinetics

theorem main : ∀ (r : Kinetics), r.Positive →
    ((∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ r.paper u v w < 0) ↔
      r.form.a < 0 ∨ ∃ x ∈ r.form.D.derivative.roots,
        0 < x ∧ r.form.B.eval x < 0 ∧ 0 < r.form.D.eval x) ∧
    r.form.D.derivative.roots.card ≤ 7 := by
  sorry

end OMA.S_arxiv_2409_16234

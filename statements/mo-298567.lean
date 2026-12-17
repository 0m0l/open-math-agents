import Mathlib

/-!
# SU(2) × SU(2) invariant SU(3)-structure on {t} × M⁶

Source: https://mathoverflow.net/questions/298567 (Inquisitive, 23 April 2018)
Credit: @sobrien032

$\DeclareMathOperator\SU{SU}$

> How can we see that the metric $g_t$ (and in general the $\SU(3)$ structure as given) is $\SU(2)\times\SU(2)$ invariant?
>
> Why does an extra $\operatorname U(1)$ symmetry force $A_2=A_3$, $B_2=B_3$?
>
> Why does an extra $\SU(2)$ symmetry force $A_1=A_2=A_3$, $B_1=B_2=B_3$?

`main` states the three affirmative assertions for the given structure on a regular slice.

Conventions:
* The two copies of the unit real quaternions are the usual quaternion models of
  $S^3\cong\mathrm{SU}(2)$. The coordinate basis of imaginary quaternions is
  $(\mathbf i,\mathbf j,\mathbf k)$, in that order. In the direct sum Lie algebra
  the plus and minus bases are $(e_i,e_i)$ and $(e_i,-e_i)$ respectively.
  Their dual left-invariant coframe is $\eta^\pm_i$.
* `Directions` gives the components in that coframe at every point: a vector
  with components $(u^+,u^-)$ at $(p_1,p_2)$ has ambient quaternion components
  $(p_1(u^++u^-),p_2(u^+-u^-))$, identifying triples with imaginary quaternions.
  The lift of left multiplication leaves these components fixed. The extra action
  is simultaneous right translation by $q^{-1}$, with tangent components
  conjugated by $q$ in both summands. The extra circle is the unit quaternions
  in the real span of $1$ and $\mathbf i$ (the $T_1^+$ axis in answer 359342).
* The diagonal terms of $g_t$ are tensor squares of the one-forms. The wedge
  symbols in the displayed metric would give zero. `omega` and `volume` are
  the two-form and complex volume of the indicated SU(3)-structure, using the
  normalized real coframe $2B_i\eta_i^-,2A_i\eta_i^+$ and the convention
  $z_i=2B_i\eta_i^-+\mathrm{i}\,2A_i\eta_i^+$. The real and imaginary parts
  of `volume` give the two real three-forms. A constant unit phase or the
  opposite convention $(\omega,\Omega)\mapsto(-\omega,\bar\Omega)$ gives
  equivalent invariance equations.
* Indices 1, 2, 3 are encoded as 0, 1, 2 in `Fin 3`. The functions are read
  at an arbitrary regular slice, where $A_i$ and $B_i$ are positive coframe
  lengths. The radial term and evolution of the coefficients play no role
  in the assertions on that slice.
-/

namespace OMA.S_mo_298567

open scoped Quaternion BigOperators

/-- The unit real quaternions. -/
def SU2 := {q : ℍ[ℝ] // Quaternion.normSq q = 1}

/-- The principal orbit as a product of the two unit quaternion spheres. -/
abbrev Slice := SU2 × SU2

/-- Plus and minus tangent components in the left-invariant frame. -/
abbrev Directions := (Fin 3 → ℝ) × (Fin 3 → ℝ)

noncomputable def su2Mul (p q : SU2) : SU2 :=
  ⟨p.val * q.val, by rw [map_mul, p.property, q.property, one_mul]⟩

noncomputable def su2Inv (q : SU2) : SU2 :=
  ⟨star q.val, (Quaternion.normSq_star q.val).trans q.property⟩

/-- The base map and tangent map of a slice symmetry in the given trivialization. -/
structure SliceMap where
  point : Slice → Slice
  tangent : Slice → Directions → Directions

noncomputable def leftAction (h : Slice) : SliceMap :=
  ⟨fun p => (su2Mul h.1 p.1, su2Mul h.2 p.2), fun _ u => u⟩

noncomputable def imaginaryQuaternion (u : Fin 3 → ℝ) : ℍ[ℝ] :=
  QuaternionAlgebra.mk 0 (u 0) (u 1) (u 2)

def imaginaryCoordinates (q : ℍ[ℝ]) : Fin 3 → ℝ :=
  ![q.imI, q.imJ, q.imK]

noncomputable def adjointCoordinates (q : SU2) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  imaginaryCoordinates (q.val * imaginaryQuaternion u * star q.val)

/-- The diagonal right action, written as a left action using the inverse. -/
noncomputable def rightAction (q : SU2) : SliceMap :=
  ⟨fun p => (su2Mul p.1 (su2Inv q), su2Mul p.2 (su2Inv q)),
    fun _ u => (adjointCoordinates q u.1, adjointCoordinates q u.2)⟩

def FirstCircle (q : SU2) : Prop :=
  q.val.imJ = 0 ∧ q.val.imK = 0

/-- The metric in left-trivialized tangent coordinates. -/
noncomputable def metric (A B : Fin 3 → ℝ) (_ : Slice) (u v : Directions) : ℝ :=
  ∑ i, ((2 * A i)^2 * u.1 i * v.1 i + (2 * B i)^2 * u.2 i * v.2 i)

/-- The real two-form of the SU(3)-structure. -/
noncomputable def omega (A B : Fin 3 → ℝ) (_ : Slice) (u v : Directions) : ℝ :=
  ∑ i, 4 * A i * B i * (u.2 i * v.1 i - v.2 i * u.1 i)

/-- The wedge of the three normalized complex coframe elements, evaluated on three vectors. -/
noncomputable def volume (A B : Fin 3 → ℝ) (_ : Slice) (u v w : Directions) : ℂ :=
  Matrix.det fun i j =>
    let x := (![u, v, w] : Fin 3 → Directions) j
    (2 * B i * x.2 i : ℝ) + Complex.I * (2 * A i * x.1 i : ℝ)

/-- Equality of the metric and the two defining forms with their pullbacks. -/
def Preserves (A B : Fin 3 → ℝ) (f : SliceMap) : Prop :=
  (∀ p u v, metric A B (f.point p) (f.tangent p u) (f.tangent p v) = metric A B p u v) ∧
  (∀ p u v, omega A B (f.point p) (f.tangent p u) (f.tangent p v) = omega A B p u v) ∧
  (∀ p u v w, volume A B (f.point p) (f.tangent p u) (f.tangent p v) (f.tangent p w) =
    volume A B p u v w)

theorem main : ∀ A B : Fin 3 → ℝ, (∀ i, 0 < A i) → (∀ i, 0 < B i) →
    (∀ h : Slice, Preserves A B (leftAction h)) ∧
    ((∀ q : SU2, FirstCircle q → Preserves A B (rightAction q)) →
      A 1 = A 2 ∧ B 1 = B 2) ∧
    ((∀ q : SU2, Preserves A B (rightAction q)) →
      (A 0 = A 1 ∧ A 1 = A 2) ∧ (B 0 = B 1 ∧ B 1 = B 2)) := by
  sorry

end OMA.S_mo_298567

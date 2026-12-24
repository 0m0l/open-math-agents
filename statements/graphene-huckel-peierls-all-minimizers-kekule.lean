import Mathlib

/-!
# Is every ground-state bond distortion of Hückel graphene a Kekulé pattern?

Source: D. Gontier, A. Roussigné and É. Séré, https://arxiv.org/abs/2510.24230 (2025);
R. L. Frank and E. H. Lieb, https://arxiv.org/abs/1105.0693 (2011).
Problem: https://lefttosolve.com/p/graphene-huckel-peierls-all-minimizers-kekule
Credit: @nlhoahiep

Question, as the source states it: "Index the two-atom cells of the honeycomb lattice by x∈Z^2,
with atoms A(x),B(x) and bonds joining A(x) to B(x−δ) for δ∈{0,e_1,e_2}. Let t assign a real
hopping amplitude to every bond, periodic with period L in both directions, and let T(t) be the
tight-binding (Hückel) operator on ℓ^2 of the atoms with these matrix elements. For a rigidity μ>0
define the energy per atom E_μ(t) = −Tr_at|T(t)| + μ/(4L^2) ∑_{bonds in an L×L cell} (t_b−1)^2,
where Tr_at is the trace per atom. Colour the bond {A(x),B(x−δ)} by x_1−x_2+κ(δ) (mod 3) with
κ(0)=0, κ(e_1)=1, κ(e_2)=2 (the Kekulé colouring). Conjecture. Let E_*(μ) be the infimum of E_μ
over all periods L≥1 and all L-periodic t. Then every periodic t with E_μ(t)=E_*(μ) is of Kekulé
type: there are u,v and a colour c with t=v on the bonds of colour c and t=u on all other bonds
(u=v allowed). Prove or disprove it for all μ>0."

Conventions:
* Atoms are `(x, s)` with `x : Fin 2 → ℤ` (`x 0 = x_1`, `x 1 = x_2`) and `s = false` for `A(x)`,
  `s = true` for `B(x)`. Bonds are `(x, δ)`, `δ : Fin 3` standing for `0, e_1, e_2`; the bond
  `(x, δ)` joins `A(x)` and `B(x - δ)`. A hopping field is `t : (Fin 2 → ℤ) → Fin 3 → ℝ`, and it is
  `L`-periodic if `t (x + L e_i) δ = t x δ` for `i = 1, 2`.
* `T(t)` is the bounded operator on `ℓ²` of the atoms (`lp (fun _ => ℂ) 2`) whose matrix elements
  `⟪e_a, T e_b⟫` are `t_b` for the two ends of a bond `b` and `0` otherwise (`IsHuckelOperator`). A
  bounded operator is determined by its matrix elements, and for a periodic field with three bonds
  per atom it exists, so `T(t)` is well defined. It is self-adjoint (real symmetric matrix
  elements), hence normal, and `|T|` is given by the continuous functional calculus,
  `cfc (fun z : ℂ => (‖z‖ : ℂ)) T`, which equals `√(T* T)` for a normal operator.
* The trace per atom of a periodic operator is the average of its diagonal matrix elements over the
  `2 L²` atoms of one `L × L` block of cells; `|T(t)|` commutes with the lattice translations by `L`,
  so this is the trace per atom of the source (the limit of normalised traces over large boxes).
* The infimum `E_*(μ)` is never named: `E_μ(t) = E_*(μ)` for a periodic `t` means
  `E_μ(t) ≤ E_μ(t')` for every period `L' ≥ 1` and every `L'`-periodic `t'`. The energy of an
  `L`-periodic field does not depend on which period `L` is used to compute it, as the source's
  definition requires.
* Kekulé type: there are `u, v : ℝ` and a colour `c : ZMod 3` with `t x δ = v` when
  `x_1 - x_2 + κ(δ) ≡ c (mod 3)` and `t x δ = u` otherwise, `κ = (0, 1, 2)`.

`main` states the conjecture for every `μ > 0`. Its negation (some `μ`, some period and some
minimiser not of Kekulé type) disproves it.
-/

namespace OMA.S_graphene_huckel_peierls_all_minimizers_kekule

open scoped InnerProductSpace

/-- Atoms of the honeycomb lattice: a cell `x` and a sublattice (`false` = `A`, `true` = `B`). -/
abbrev Atom := (Fin 2 → ℤ) × Bool

/-- The Hilbert space `ℓ²` of the atoms. -/
noncomputable abbrev H := lp (fun _ : Atom => ℂ) 2

/-- The three bond vectors `0, e_1, e_2`. -/
def bondVec (δ : Fin 3) : Fin 2 → ℤ :=
  if δ = 1 then Pi.single 0 1 else if δ = 2 then Pi.single 1 1 else 0

/-- The Kekulé colour offset `κ(0) = 0`, `κ(e_1) = 1`, `κ(e_2) = 2`. -/
def kappa (δ : Fin 3) : ℤ := (δ : ℕ)

/-- The matrix element of the Hückel operator between the atoms `a` and `b`: the amplitude of the
bond joining them, `0` if they are not bonded. -/
noncomputable def hop (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (a b : Atom) : ℂ :=
  ∑ δ : Fin 3,
    ((if a.2 = false ∧ b.2 = true ∧ b.1 = a.1 - bondVec δ then (t a.1 δ : ℂ) else 0) +
      (if a.2 = true ∧ b.2 = false ∧ a.1 = b.1 - bondVec δ then (t b.1 δ : ℂ) else 0))

/-- `t` is `L`-periodic in both lattice directions. -/
def IsPeriodic (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) : Prop :=
  ∀ x δ (i : Fin 2), t (x + Pi.single i (L : ℤ)) δ = t x δ

/-- `T` is the Hückel operator of `t`: its matrix elements are the bond amplitudes. -/
def IsHuckelOperator (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (T : H →L[ℂ] H) : Prop :=
  ∀ a b : Atom, ⟪lp.single 2 a (1 : ℂ), T (lp.single 2 b (1 : ℂ))⟫_ℂ = hop t a b

/-- The cell `(i, j)` of the `L × L` block. -/
def blockCell {L : ℕ} (p : Fin L × Fin L) : Fin 2 → ℤ :=
  ![(p.1 : ℤ), (p.2 : ℤ)]

/-- `e` is the energy per atom `E_μ(t)` of the `L`-periodic field `t`:
`-Tr_at |T(t)| + μ / (4 L²) ∑_{bonds in an L × L block} (t_b - 1)²`. -/
def IsEnergy (μ : ℝ) (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (e : ℝ) : Prop :=
  ∃ T : H →L[ℂ] H, IsHuckelOperator t T ∧
    e = -(1 / (2 * (L : ℝ) ^ 2)) *
          ∑ p : Fin L × Fin L, ∑ s : Bool,
            (⟪lp.single 2 (blockCell p, s) (1 : ℂ),
              cfc (fun z : ℂ => (‖z‖ : ℂ)) T (lp.single 2 (blockCell p, s) (1 : ℂ))⟫_ℂ).re +
        μ / (4 * (L : ℝ) ^ 2) * ∑ p : Fin L × Fin L, ∑ δ : Fin 3, (t (blockCell p) δ - 1) ^ 2

/-- `t` is of Kekulé type: equal to `v` on the bonds of one colour and to `u` on all others. -/
def IsKekule (t : (Fin 2 → ℤ) → Fin 3 → ℝ) : Prop :=
  ∃ (u v : ℝ) (c : ZMod 3), ∀ x δ,
    t x δ = if ((x 0 - x 1 + kappa δ : ℤ) : ZMod 3) = c then v else u

/-- Every periodic minimiser of the Hückel–Peierls energy of graphene is of Kekulé type. -/
theorem main :
    ∀ μ : ℝ, 0 < μ → ∀ (L : ℕ) (t : (Fin 2 → ℤ) → Fin 3 → ℝ) (e : ℝ),
      1 ≤ L → IsPeriodic L t → IsEnergy μ L t e →
      (∀ (L' : ℕ) (t' : (Fin 2 → ℤ) → Fin 3 → ℝ) (e' : ℝ),
        1 ≤ L' → IsPeriodic L' t' → IsEnergy μ L' t' e' → e ≤ e') →
      IsKekule t := by
  sorry

end OMA.S_graphene_huckel_peierls_all_minimizers_kekule

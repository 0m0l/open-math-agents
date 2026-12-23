import Mathlib.Logic.Basic

/-!
# Universal hyperplane section and nondegeneracy of general hyperplane section (MO 441676)

Formalization of Harris Exercise 18.11 (p. 231) and the MathOverflow question
and answer on how irreducibility of the universal hyperplane section `Omega_X`
and upper semi-continuity of `h^0(H, J_X tensor O_H(1))` prove nondegeneracy
of the general hyperplane section of a nondegenerate projective variety
`X subset P^n`:

1. **Irreducibility of `Omega_X` and proper projection (Question)**:
   - On an irreducible space `Omega_X = {(p, H) | p in H cap X}`, if the
     closed projection `S = {(p, H) in Omega_X | exists Lambda in phi(H), p in Lambda}`
     contains the nonempty open locus `Omega_X|_U` where `phi` is regular,
     then `S = Omega_X`.
   - Whenever the fiber `phi(H)` is a singleton `{Lambda}`, `S = Omega_X`
     implies `H cap X subset Lambda`.
   - Moreover, if the fiber product `Y = Omega_X x_{(P^n)^*} Gamma_phi` itself
     is irreducible, then the closed incidence locus
     `Z = {(p, H, Lambda) in Y | p in Lambda}` equals all of `Y`, giving
     `H cap X subset Lambda` for EVERY `H` and EVERY `Lambda in phi(H)`.
2. **Concrete counterexample for a line `X subset P^2` (Answer 1 & Question's
   distinction)**:
   An explicit finite model of a line `X = {0, 1, 2} subset P^2` where `H = X`
   has fiber `phi(X) = X` in the graph closure `Gamma_phi`: the projected
   property `S = Omega_X` (`forall p in X, exists Lambda in phi(X), p in Lambda`)
   holds, yet the stronger claim `forall Lambda in phi(X), X subset Lambda`
   fails! This proves both that `X` linear must be excluded and that `S = Omega_X`
   is strictly weaker than `Z = Y`.
3. **Upper semi-continuity proof of nondegeneracy of the general hyperplane
   section (Answer 1)**:
   For an upper semi-continuous function `h : H_sp -> Nat` (modeling
   `H |-> h^0(H, J_X tensor O_H(1))`) on an irreducible space `H_sp`:
   - If `h(H) >= 1` on a nonempty open subset `U subset H_sp`, then `h(H) >= 1`
     for ALL `H in H_sp`.
   - Consequently, if there exists a single hyperplane `H_0` whose section is
     nondegenerate (`h(H_0) = 0`), then `{H | h(H) = 0}` is a nonempty open
     subset of `H_sp` (and no nonempty open subset has `h >= 1`), i.e., the
     general hyperplane section is nondegenerate.
4. **Linear-algebraic nondegeneracy of a spanning hyperplane section**:
   Over any field `K`, if a subset `X_0 subset H_0` spans the hyperplane `H_0`
   (every vector in `H_0` is a finite `K`-linear combination of elements of
   `X_0`), then every linear functional `beta : H_0 -> K` vanishing on `X_0`
   vanishes identically on `H_0`.
-/

namespace OMA.S_mo_441676

/-- Minimal topological space structure via its family of open subsets. -/
structure TopSpace (α : Type) where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)

/-- A subset `C` is closed if its complement is open. -/
def IsClosed {α : Type} (T : TopSpace α) (C : α → Prop) : Prop :=
  T.IsOpen (fun x => ¬ C x)

/-- A topological space is irreducible if any two nonempty open subsets intersect. -/
def IsIrreducible {α : Type} (T : TopSpace α) : Prop :=
  ∀ U V : α → Prop, T.IsOpen U → T.IsOpen V →
    (∃ x, U x) → (∃ y, V y) → ∃ z, U z ∧ V z

/-- Incidence data for `X subset P^n`, dual space `H_sp = (P^n)^*`, Grassmannian
    `G_sp = G(k, n)`, rational span map `phi : U -> G_sp`, and graph closure `Gamma_phi`. -/
structure HyperplaneSectionData where
  X : Type
  H_sp : Type
  G_sp : Type
  InH : X → H_sp → Prop
  InL : X → G_sp → Prop
  U : H_sp → Prop
  phi : H_sp → G_sp
  GammaPhi : H_sp → G_sp → Prop
  phi_in_gamma : ∀ H, U H → GammaPhi H (phi H)
  phi_contains : ∀ p H, U H → InH p H → InL p (phi H)

/-- The universal hyperplane section `Omega_X = {(p, H) in X x H_sp | p in H}`. -/
def OmegaX (D : HyperplaneSectionData) : Type :=
  { q : D.X × D.H_sp // D.InH q.1 q.2 }

/-- The fiber product `Y = Omega_X x_{H_sp} Gamma_phi`. -/
def FiberProdY (D : HyperplaneSectionData) : Type :=
  { t : D.X × D.H_sp × D.G_sp // D.InH t.1 t.2.1 ∧ D.GammaPhi t.2.1 t.2.2 }

/-- The projected incidence locus `S = {(p, H) in Omega_X | exists Lambda in phi(H), p in Lambda}`. -/
def ProjectedS (D : HyperplaneSectionData) (w : OmegaX D) : Prop :=
  ∃ L : D.G_sp, D.GammaPhi w.val.2 L ∧ D.InL w.val.1 L

/-- The open locus `Omega_X|_U = {(p, H) in Omega_X | H in U}`. -/
def OmegaOverU (D : HyperplaneSectionData) (w : OmegaX D) : Prop :=
  D.U w.val.2

/-- The closed incidence locus `Z = {(p, H, Lambda) in Y | p in Lambda}` inside `Y`. -/
def IncidenceZ (D : HyperplaneSectionData) (y : FiberProdY D) : Prop :=
  D.InL y.val.1 y.val.2.2

/-- The open locus `Y|_U = {(p, H, Lambda) in Y | H in U and Lambda = phi(H)}`. -/
def FiberOverU (D : HyperplaneSectionData) (y : FiberProdY D) : Prop :=
  D.U y.val.2.1 ∧ y.val.2.2 = D.phi y.val.2.1

/-- Concrete finite model of Answer 1's counterexample: a line `X = Fin 3 subset P^2`,
    with `H_sp = Option (Fin 3)` (`some x` = generic line meeting `X` at `x`,
    `none` = the line `H = X` itself), `G_sp = Fin 3` (points on `X`),
    `U = {some x}`, `phi(some x) = x`, and graph closure `GammaPhi` containing
    `(none, x)` for every `x in Fin 3`. -/
def lineP2Data : HyperplaneSectionData where
  X := Fin 3
  H_sp := Option (Fin 3)
  G_sp := Fin 3
  InH := fun p H => match H with | some x => p = x | none => True
  InL := fun p L => p = L
  U := fun H => match H with | some _ => True | none => False
  phi := fun H => match H with | some x => x | none => 0
  GammaPhi := fun H L => match H with | some x => L = x | none => True
  phi_in_gamma := fun H hU => by
    cases H with
    | none => exact False.elim hU
    | some _ => rfl
  phi_contains := fun p H hU hIn => by
    cases H with
    | none => exact False.elim hU
    | some _ => exact hIn

/-- Upper semi-continuity of `h : alpha -> Nat`: every superlevel set `{x | m <= h x}` is closed. -/
def UpperSemiCont {α : Type} (T : TopSpace α) (h : α → Nat) : Prop :=
  ∀ m : Nat, IsClosed T (fun x => m ≤ h x)

/-- Concrete commutative ring / field operations needed for linear combinations. -/
structure ScalarRing (K : Type) where
  zero : K
  add : K → K → K
  mul : K → K → K
  zero_add : ∀ a, add zero a = a
  mul_zero : ∀ a, mul a zero = zero

/-- Vector space operations over `K`. -/
structure LinSpace {K : Type} (R : ScalarRing K) (V : Type) where
  zero : V
  add : V → V → V
  smul : K → V → V

/-- A `K`-linear functional `beta : V -> K`. -/
structure LinearFunctional {K V : Type} {R : ScalarRing K} (VS : LinSpace R V) where
  toFun : V → K
  map_zero : toFun VS.zero = R.zero
  map_add : ∀ x y, toFun (VS.add x y) = R.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (VS.smul a x) = R.mul a (toFun x)

/-- Inductive span of a subset `X_0 subset H_0` by finite `K`-linear combinations. -/
inductive InLinSpan {K V : Type} {R : ScalarRing K} (VS : LinSpace R V) (X₀ : V → Prop) : V → Prop
  | zero : InLinSpan VS X₀ VS.zero
  | cons : ∀ (a : K) (x y : V), X₀ x → InLinSpan VS X₀ y → InLinSpan VS X₀ (VS.add (VS.smul a x) y)

/-- Main theorem for MO 441676 (*Universal hyperplane section and nondegeneracy
    of general hyperplane section*, Harris Exercise 18.11):
    1. Irreducibility of `Omega_X` forces `S = Omega_X` (and singleton fibers
       give `H cap X subset Lambda`); irreducibility of `Y = Omega_X x Gamma_phi`
       forces `Z = Y` (`H cap X subset Lambda` for all `(H, Lambda) in Gamma_phi`);
    2. Concrete counterexample (`lineP2Data`) for a line `X subset P^2`: `S = Omega_X`
       holds at `H = X`, yet `forall Lambda in phi(X), X subset Lambda` fails;
    3. Upper semi-continuity on an irreducible space: generic degeneracy (`h >= 1`
       on nonempty open `U`) forces global degeneracy (`forall H, h(H) >= 1`),
       so a single nondegenerate hyperplane section (`h(H_0) = 0`) implies
       `{H | h(H) = 0}` is a nonempty open subset;
    4. Linear-algebraic nondegeneracy: if `X_0 subset H_0` spans `H_0`, every
       linear functional vanishing on `X_0` vanishes identically on `H_0`. -/
theorem main :
    -- Part 1: Irreducibility of Omega_X and fiber product Y
    (∀ (D : HyperplaneSectionData) (T : TopSpace (OmegaX D)),
      IsIrreducible T →
      T.IsOpen (OmegaOverU D) →
      (∃ w, OmegaOverU D w) →
      IsClosed T (ProjectedS D) →
      (∀ w, ProjectedS D w) ∧
      (∀ H L, D.GammaPhi H L → (∀ L', D.GammaPhi H L' → L' = L) →
        ∀ p, D.InH p H → D.InL p L)) ∧
    (∀ (D : HyperplaneSectionData) (TY : TopSpace (FiberProdY D)),
      IsIrreducible TY →
      TY.IsOpen (FiberOverU D) →
      (∃ y, FiberOverU D y) →
      IsClosed TY (IncidenceZ D) →
      ∀ H L, D.GammaPhi H L → ∀ p, D.InH p H → D.InL p L) ∧
    -- Part 2: Concrete counterexample for a line X subset P^2
    ((∀ w : OmegaX lineP2Data, ProjectedS lineP2Data w) ∧
      ∃ L : Fin 3, lineP2Data.GammaPhi none L ∧
        ∃ p : Fin 3, lineP2Data.InH p none ∧ ¬ lineP2Data.InL p L) ∧
    -- Part 3: Answer 1's upper semi-continuity proof of generic nondegeneracy
    (∀ {H_sp : Type} (T : TopSpace H_sp) (h : H_sp → Nat),
      IsIrreducible T →
      UpperSemiCont T h →
      ((∀ U, T.IsOpen U → (∃ H, U H) → (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H) ∧
       (∀ H₀, h H₀ = 0 →
         T.IsOpen (fun H => h H = 0) ∧ (∃ H, h H = 0) ∧
         ∀ U, T.IsOpen U → (∃ H, U H) → ¬ (∀ H, U H → 1 ≤ h H)))) ∧
    -- Part 4: Linear-algebraic nondegeneracy of a spanning hyperplane section
    (∀ {K V : Type} {R : ScalarRing K} (VS : LinSpace R V) (X₀ : V → Prop)
        (beta : LinearFunctional VS),
      (∀ v, InLinSpan VS X₀ v) →
      (∀ x, X₀ x → beta.toFun x = R.zero) →
      ∀ v, beta.toFun v = R.zero) := by
  sorry

end OMA.S_mo_441676

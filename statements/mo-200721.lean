import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_200721

/-!
# Formalization of MO 200721: Goldie's Theorem for Semigroups

We formalize the Fountain–Petrich–Gould theory of **left orders in completely 0-simple
(Rees matrix) semigroups**, which is the classical semigroup analogue of Goldie's theorem
for prime Noetherian rings, together with explicit witnesses demonstrating both the
positive lifting theorem and the obstructions that make the semigroup theory subtler than
the ring-theoretic case:

1. **Group Inverses & Rees Matrix Semigroups $\mathcal{M}^0(G; I, \Lambda; P)$**:
   Uniqueness of group inverses $a^\#$ in any semigroup, and the Rees structure properties
   of $\mathcal{M}^0(G; I, \Lambda; P)$ with a regular sandwich matrix $P$: regularity,
   0-simplicity, primitivity of nonzero idempotents, and exact characterization of
   group-invertible elements.
2. **Constructive Ore's Theorem (1-by-1 Semigroup Goldie Case)**:
   Every nonempty cancellative left-Ore semigroup embeds into a group of left quotients.
3. **Fountain–Petrich Semigroup Goldie Correspondence**:
   - **(3a) Necessary Structure of Left Orders in $\mathcal{M}^0(G; I, \Lambda; P)$**:
     Any left order $S$ in a regular Rees matrix semigroup $Q = \mathcal{M}^0(G; I, \Lambda; P)$
     is straight, 0-prime, meets every nonzero $\mathcal{H}$-class of $Q$, restricts on every
     group $\mathcal{H}$-class to a cancellative left-Ore subsemigroup, and satisfies
     $x^2 \neq 0 \iff x$ is square-cancellable for all nonzero $x \in S$.
   - **(3b) Constructive Rees Matrix Order Lifting**:
     For any nonempty cancellative left-Ore semigroup $T$ and regular sandwich matrix
     $P : \Lambda \times I \to \mathrm{Option}\, T$, the Rees matrix semigroup
     $\mathcal{M}^0(T; I, \Lambda; P)$ embeds canonically as a straight left order into
     $\mathcal{M}^0(Q_{\mathrm{Ore}}(T); I, \Lambda; \iota \circ P)$.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **(4a) Cancellative 0-prime obstruction**: There exists a 0-prime semigroup with zero
     whose nonzero elements form a cancellative subsemigroup, yet which fails the left-Ore
     condition and admits no left-order embedding into any regular Rees matrix semigroup.
   - **(4b) Non-regular, non-cancellative, non-commutative Rees matrix order**:
     There exists a non-commutative, non-regular semigroup with zero (having nonzero
     nilpotent elements $x \neq 0, x^2 = 0$) that is a straight left order in a regular
     Rees matrix semigroup $\mathcal{M}^0(G; I, \Lambda; P)$ with $|I| = |\Lambda| = 2$.
   - **(4c) Finite 0-prime obstruction**: There exists a finite (3-element), commutative,
     regular, 0-prime semigroup with zero that admits no injective 0-preserving homomorphism
     into ANY regular Rees matrix semigroup $\mathcal{M}^0(G; I, \Lambda; P)$, demonstrating
     why prime + finite/Noetherian does not suffice for Rees matrix quotient semigroups
     without primitivity or a wider target class.
-/

/-- A semigroup `(S, ·)`. -/
structure Semigroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

/-- A group `(G, ·, 1, ⁻¹)`. -/
structure Group extends Semigroup where
  one : Carrier
  inv : Carrier → Carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A semigroup with absorbing zero `(S, ·, 0)`. -/
structure Semigroup0 extends Semigroup where
  zero : Carrier
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

/-- A homomorphism of semigroups. -/
structure SemigroupHom (S T : Semigroup) where
  toFun : S.Carrier → T.Carrier
  map_mul : ∀ a b, toFun (S.mul a b) = T.mul (toFun a) (toFun b)

/-- A zero-preserving homomorphism of semigroups with zero. -/
structure Semigroup0Hom (S T : Semigroup0) where
  toFun : S.Carrier → T.Carrier
  map_zero : toFun S.zero = T.zero
  map_mul : ∀ a b, toFun (S.mul a b) = T.mul (toFun a) (toFun b)

/-- Cancellativity of a semigroup `S`. -/
def IsCancellative (S : Semigroup) : Prop :=
  (∀ a x y, S.mul a x = S.mul a y → x = y) ∧
  (∀ a x y, S.mul x a = S.mul y a → x = y)

/-- The left Ore condition on a semigroup `S`: any two elements have a common left multiple. -/
def IsLeftOre (S : Semigroup) : Prop :=
  ∀ a b : S.Carrier, ∃ u v : S.Carrier, S.mul u a = S.mul v b

/-- `b` is a **group inverse** `a♯` of `a` in a semigroup `S` (i.e., `a` and `b` are mutual
inverses in a subgroup of `S`). -/
def IsGroupInv (S : Semigroup) (a b : S.Carrier) : Prop :=
  S.mul (S.mul a b) a = a ∧
  S.mul (S.mul b a) b = b ∧
  S.mul a b = S.mul b a

/-- An element `a` lies in a subgroup of `S` iff it has a group inverse. -/
def IsGroupElem (S : Semigroup) (a : S.Carrier) : Prop :=
  ∃ b : S.Carrier, IsGroupInv S a b

/-- Square-cancellability of `a` in a semigroup `S` (including with adjoined identity `S¹`). -/
def IsSquareCancellable (S : Semigroup) (a : S.Carrier) : Prop :=
  (∀ x y : S.Carrier, S.mul (S.mul a a) x = S.mul (S.mul a a) y → S.mul a x = S.mul a y) ∧
  (∀ x y : S.Carrier, S.mul x (S.mul a a) = S.mul y (S.mul a a) → S.mul x a = S.mul y a) ∧
  (∀ x : S.Carrier, S.mul (S.mul a a) x = S.mul a a → S.mul a x = a) ∧
  (∀ x : S.Carrier, S.mul x (S.mul a a) = S.mul a a → S.mul x a = a)

/-- Von Neumann regularity of a semigroup `S`. -/
def IsRegular (S : Semigroup) : Prop :=
  ∀ a : S.Carrier, ∃ x : S.Carrier, S.mul (S.mul a x) a = a

/-- 0-primeness of a semigroup with zero: for all nonzero `x, y`, there is `s` with `x s y ≠ 0`. -/
def IsZeroPrime (S : Semigroup0) : Prop :=
  ∀ x y : S.Carrier, x ≠ S.zero → y ≠ S.zero → ∃ s : S.Carrier, S.mul (S.mul x s) y ≠ S.zero

/-- 0-simplicity of a semigroup with zero: `S² ≠ {0}` and every nonzero `a` generates `S` as a
two-sided ideal (`S a S = S`). -/
def IsZeroSimple (S : Semigroup0) : Prop :=
  (∃ x y : S.Carrier, S.mul x y ≠ S.zero) ∧
  ∀ a b : S.Carrier, a ≠ S.zero → ∃ x y : S.Carrier, S.mul (S.mul x a) y = b

/-- Primitivity of nonzero idempotents in `S`: if `e, f ≠ 0` are idempotents with `ef = fe = e`,
then `e = f`. -/
def HasPrimitiveIdempotents (S : Semigroup0) : Prop :=
  ∀ e f : S.Carrier, e ≠ S.zero → f ≠ S.zero →
    S.mul e e = e → S.mul f f = f →
    S.mul e f = e → S.mul f e = e → e = f

/-- A **Fountain–Petrich left order** embedding `ι : S ↪ Q` between semigroups with zero:
1. `ι` is an injective 0-preserving homomorphism;
2. every square-cancellable element of `S` maps to a group element of `Q`;
3. every element `q ∈ Q` can be written as `q = a♯ · b` for some `a, b ∈ S` with `a`
   square-cancellable in `S` and `a♯` the group inverse of `ι(a)` in `Q`. -/
def IsLeftOrder (S Q : Semigroup0) (ι : Semigroup0Hom S Q) : Prop :=
  (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y) ∧
  (∀ a : S.Carrier, IsSquareCancellable S.toSemigroup a → IsGroupElem Q.toSemigroup (ι.toFun a)) ∧
  (∀ q : Q.Carrier, ∃ (a b : S.Carrier) (aInv : Q.Carrier),
    IsSquareCancellable S.toSemigroup a ∧
    IsGroupInv Q.toSemigroup (ι.toFun a) aInv ∧
    q = Q.mul aInv (ι.toFun b))

/-- A **straight left order** additionally requires that every `q ∈ Q` has a quotient
representation `q = a♯ · b` with `ι(a) ℛ ι(b)` in `Q`, equivalently `ι(a) · a♯ · ι(b) = ι(b)`. -/
def IsStraightLeftOrder (S Q : Semigroup0) (ι : Semigroup0Hom S Q) : Prop :=
  (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y) ∧
  (∀ a : S.Carrier, IsSquareCancellable S.toSemigroup a → IsGroupElem Q.toSemigroup (ι.toFun a)) ∧
  (∀ q : Q.Carrier, ∃ (a b : S.Carrier) (aInv : Q.Carrier),
    IsSquareCancellable S.toSemigroup a ∧
    IsGroupInv Q.toSemigroup (ι.toFun a) aInv ∧
    Q.mul (Q.mul (ι.toFun a) aInv) (ι.toFun b) = ι.toFun b ∧
    q = Q.mul aInv (ι.toFun b))

/-- A sandwich matrix `P : Λ × I → Option T` is **regular** iff every row and every column
contains at least one nonzero (`some`) entry. -/
def IsRegularMatrix {I Λ T : Type} (P : Λ → I → Option T) : Prop :=
  (∀ l : Λ, ∃ i : I, ∃ t : T, P l i = some t) ∧
  (∀ i : I, ∃ l : Λ, ∃ t : T, P l i = some t)

/-- Multiplication in the Rees matrix semigroup `ℳ⁰(T; I, Λ; P)` over any semigroup `T`. -/
def reesMul (T : Semigroup) {I Λ : Type} (P : Λ → I → Option T.Carrier) :
    Option (I × T.Carrier × Λ) → Option (I × T.Carrier × Λ) → Option (I × T.Carrier × Λ)
  | none, _ => none
  | _, none => none
  | some (i, g, l), some (j, h, m) =>
      match P l j with
      | none => none
      | some p => some (i, T.mul (T.mul g p) h, m)

/-- The **Rees matrix semigroup with zero** `ℳ⁰(T; I, Λ; P)` over an arbitrary semigroup `T`. -/
def reesMatrixSemigroup (T : Semigroup) (I Λ : Type) (P : Λ → I → Option T.Carrier) : Semigroup0 where
  Carrier := Option (I × T.Carrier × Λ)
  zero := none
  mul := reesMul T P
  zero_mul := fun _ => rfl
  mul_zero := fun x => by cases x <;> rfl
  mul_assoc := fun a b c => by
    cases a with
    | none => rfl
    | some a =>
        rcases a with ⟨i, g, l⟩
        cases b with
        | none => rfl
        | some b =>
            rcases b with ⟨j, h, m⟩
            cases c with
            | none =>
                dsimp only [reesMul]
                cases P l j <;> rfl
            | some c =>
                rcases c with ⟨k, r, n⟩
                dsimp only [reesMul]
                cases h1 : P l j with
                | none =>
                    cases h2 : P m k <;> simp only [h1]
                | some p =>
                    cases h2 : P m k with
                    | none => simp only [h2]
                    | some q =>
                        simp only [h1, h2]
                        congr 1
                        exact Prod.ext rfl (Prod.ext (by simp only [T.mul_assoc]) rfl)

/-- A semigroup `S` is **finite of size `n`** iff its carrier is equivalent to `Fin n`. -/
def IsFiniteOfSize (S : Semigroup0) (n : Nat) : Prop :=
  Nonempty (S.Carrier ≃ Fin n)

/--
Main theorem for MO 200721 (*Goldie's Theorem for Semigroups*):
1. **Group Inverses & Rees Matrix Semigroup Structure**:
   Uniqueness of group inverses in any semigroup, and for any regular Rees matrix semigroup
   `Q = ℳ⁰(G; I, Λ; P)` over a group `G` (with `I` and `Λ` inhabited): `Q` is regular,
   0-simple, has primitive nonzero idempotents, and `some (i, g, l)` is a group element iff
   `P l i` is nonzero, with explicit group inverse `some (i, p⁻¹ g⁻¹ p⁻¹, l)`.
2. **Constructive Ore's Theorem (1×1 Semigroup Goldie Case)**:
   Every nonempty cancellative left-Ore semigroup `S` embeds injectively into a group `G`
   such that every element of `G` has the form `ι(a)⁻¹ · ι(b)`.
3. **Fountain–Petrich Semigroup Goldie Correspondence**:
   - (3a) Any left order `S` in a regular Rees matrix semigroup `Q = ℳ⁰(G; I, Λ; P)` is
     automatically straight, 0-prime, meets every nonzero `ℋ`-class `H_{i,l}`, restricts on
     every group `ℋ`-class (`P l i = some p`) to a left-Ore cancellative subsemigroup, and
     satisfies `x² ≠ 0 ↔ IsSquareCancellable S x` for all nonzero `x ∈ S`.
   - (3b) Conversely, for any nonempty cancellative left-Ore semigroup `T` and regular
     sandwich matrix `P : Λ → I → Option T`, `ℳ⁰(T; I, Λ; P)` embeds canonically as a
     straight left order into `ℳ⁰(G; I, Λ; ι ∘ P)` for a group of left quotients `G` of `T`.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - (4a) A 0-prime semigroup with zero whose nonzero elements form a cancellative semigroup
     failing the left-Ore condition, admitting no left-order embedding into any regular Rees
     matrix semigroup `ℳ⁰(G; I, Λ; P)`.
   - (4b) A non-commutative, non-regular semigroup with zero (having a nonzero nilpotent
     element `x ≠ 0, x² = 0`) that is a straight left order in a regular Rees matrix
     semigroup `ℳ⁰(G; Bool, Bool; P)`.
   - (4c) A finite (size 3), commutative, regular, 0-prime semigroup with zero that admits
     no injective 0-preserving homomorphism into ANY regular Rees matrix semigroup
     `ℳ⁰(G; I, Λ; P)`.
-/
theorem main :
    -- Part 1: Group inverses & Rees matrix semigroup structure
    ((∀ (S : Semigroup) (a b c : S.Carrier),
        IsGroupInv S a b → IsGroupInv S a c → b = c) ∧
     (∀ (S : Semigroup) (a : S.Carrier),
        IsGroupElem S a → IsSquareCancellable S a) ∧
     (∀ (G : Group) (I Λ : Type) (_ : I) (_ : Λ) (P : Λ → I → Option G.Carrier),
        IsRegularMatrix P →
        let Q := reesMatrixSemigroup G.toSemigroup I Λ P
        IsRegular Q.toSemigroup ∧
        IsZeroSimple Q ∧
        HasPrimitiveIdempotents Q ∧
        (∀ (i : I) (g : G.Carrier) (l : Λ),
          IsGroupElem Q.toSemigroup (some (i, g, l)) ↔ ∃ p : G.Carrier, P l i = some p) ∧
        (∀ (i : I) (g p : G.Carrier) (l : Λ),
          P l i = some p →
          IsGroupInv Q.toSemigroup (some (i, g, l))
            (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l))))) ∧
    -- Part 2: Constructive Ore's Theorem (1×1 Semigroup Goldie Case)
    (∀ (S : Semigroup) (_ : S.Carrier),
      IsCancellative S → IsLeftOre S →
      ∃ (G : Group) (ι : SemigroupHom S G.toSemigroup),
        (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y) ∧
        (∀ g : G.Carrier, ∃ a b : S.Carrier, g = G.mul (G.inv (ι.toFun a)) (ι.toFun b))) ∧
    -- Part 3a: Necessary structure of left orders in regular Rees matrix semigroups (Fountain–Petrich)
    (∀ (S : Semigroup0) (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
        (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
      IsRegularMatrix P →
      IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι →
      let Q := reesMatrixSemigroup G.toSemigroup I Λ P
      IsStraightLeftOrder S Q ι ∧
      IsZeroPrime S ∧
      (∀ (i : I) (l : Λ), ∃ (s : S.Carrier) (g : G.Carrier), ι.toFun s = some (i, g, l)) ∧
      (∀ (i : I) (l : Λ) (p : G.Carrier), P l i = some p →
        ∀ (a b : S.Carrier) (ga gb : G.Carrier),
          ι.toFun a = some (i, ga, l) → ι.toFun b = some (i, gb, l) →
          ∃ (u v : S.Carrier) (gu gv : G.Carrier),
            ι.toFun u = some (i, gu, l) ∧ ι.toFun v = some (i, gv, l) ∧
            S.mul u a = S.mul v b) ∧
      (∀ x : S.Carrier, x ≠ S.zero →
        (S.mul x x ≠ S.zero ↔ IsSquareCancellable S.toSemigroup x))) ∧
    -- Part 3b: Constructive Rees matrix order lifting theorem
    (∀ (T : Semigroup) (_ : T.Carrier) (I Λ : Type) (P : Λ → I → Option T.Carrier),
      IsCancellative T → IsLeftOre T → IsRegularMatrix P →
      ∃ (G : Group) (ιT : SemigroupHom T G.toSemigroup)
        (ι : Semigroup0Hom (reesMatrixSemigroup T I Λ P)
          (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun))),
        (∀ x y : T.Carrier, ιT.toFun x = ιT.toFun y → x = y) ∧
        IsRegularMatrix (fun l i => (P l i).map ιT.toFun) ∧
        IsStraightLeftOrder (reesMatrixSemigroup T I Λ P)
          (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun)) ι) ∧
    -- Part 4a: Cancellative 0-prime semigroup failing left-Ore, with no left-order into any M⁰(G; I, Λ; P)
    (∃ S : Semigroup0,
      IsZeroPrime S ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul a x = S.mul a y → x = y) ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul x a = S.mul y a → x = y) ∧
      (∃ a b : S.Carrier, a ≠ S.zero ∧ b ≠ S.zero ∧
        ∀ u v : S.Carrier, u ≠ S.zero → v ≠ S.zero → S.mul u a ≠ S.mul v b) ∧
      (∀ (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι)) ∧
    -- Part 4b: Non-commutative, non-regular straight left order in a 2×2 Rees matrix semigroup
    (∃ (S : Semigroup0) (G : Group) (P : Bool → Bool → Option G.Carrier)
       (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup Bool Bool P)),
      IsRegularMatrix P ∧
      IsStraightLeftOrder S (reesMatrixSemigroup G.toSemigroup Bool Bool P) ι ∧
      (∃ x y : S.Carrier, S.mul x y ≠ S.mul y x) ∧
      (∃ x : S.Carrier, x ≠ S.zero ∧ S.mul x x = S.zero) ∧
      ¬ IsRegular S.toSemigroup) ∧
    -- Part 4c: Finite (size 3), commutative, regular, 0-prime semigroup with NO embedding into any M⁰(G; I, Λ; P)
    (∃ S : Semigroup0,
      IsFiniteOfSize S 3 ∧
      (∀ x y : S.Carrier, S.mul x y = S.mul y x) ∧
      IsRegular S.toSemigroup ∧
      IsZeroPrime S ∧
      (∀ (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y))) := by
  sorry

end OMA.S_mo_200721

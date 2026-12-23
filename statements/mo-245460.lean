import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 245460: Quasi isomorphism for bicomplexes both defining cyclic cohomology
https://mathoverflow.net/questions/245460/quasi-isomorphism-for-bicomplexes-both-defining-cyclic-cohomology

For a cyclic cochain complex (such as the cyclic cochain complex C^n(A) of a unital
associative algebra A over a commutative ring) with Hochschild coboundary b, bar
coboundary b', cyclic operator λ, norm operator N, and extra codegeneracy s satisfying
b' s + s b' = id (and s b' = id in degree 0), the total complex Tot C(A) of the
cyclic bicomplex (even columns b, odd columns -b', horizontal differentials 1 - λ
and N) and the total complex Tot B(A) of the (b, B)-bicomplex (vertical differential
b and horizontal differential B = N s (1 - λ)) are explicitly chain homotopy equivalent.

Specifically:
1. Both Tot C(A) and Tot B(A) are cochain complexes (δ² = 0 and (δ')² = 0).
2. With B0 = s (1 - λ), the maps
     I : Tot B(A) -> Tot C(A)   (even column 2r: id; odd column 2r+1: B0 = s(1 - λ))
     J : Tot C(A) -> Tot B(A)   (column r: id on col 2r plus N s on col 2r-1)
   are explicit additive chain maps.
3. With chain homotopies
     h : Tot C(A)^{n+1} -> Tot C(A)^n  (s on odd columns, 0 on even columns)
     g : Tot B(A)^{n+1} -> Tot B(A)^n  (N s² B0 = N s³ (1 - λ) shifting (r, m+3) -> (r+1, m))
   which lower total degree by 1 (in particular g lowers the cochain degree by 3 while
   increasing the column index by 1, so total degree 2r + (m + 3) -> 2(r + 1) + m),
   one has exact chain homotopy identities
     I ∘ J = id + δ h + h δ,    J ∘ I = id + δ' g + g δ'
   in all degrees n ≥ 0 without assuming s² = 0 (unnormalized cochains).
4. Positive non-degenerate witness: the cyclic cochain complex C^n(Z) = Z of the
   unital ring Z satisfies all axioms with non-trivial Connes boundary B ≠ 0,
   unnormalized s² ≠ 0, and non-trivial 0-cocycle.
5. Negative non-degenerate witness: on C^n(Z), both the swapped naive map
   I_naive (using N s in odd columns) fails to be a chain map, and applying s
   to all columns (even and odd) fails the chain homotopy identity.
-/

namespace OMA.S_mo_245460

/-- Self-contained additive abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Additive group homomorphism. -/
structure AddHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (G.neg a) = H.neg (toFun a)

/-- Subtraction in an `AbGroup`. -/
def abSub (G : AbGroup) (a b : G.Carrier) : G.Carrier :=
  G.add a (G.neg b)

/--
A cyclic cochain complex with extra codegeneracy `s` (abstracting the unnormalized
cochain complex `C^n(A) = Hom_k(A^{⊗(n+1)}, k)` of a unital associative algebra `A`).
-/
structure CyclicCochainData where
  C : Nat → AbGroup
  b : ∀ n, AddHom (C n) (C (n + 1))
  b' : ∀ n, AddHom (C n) (C (n + 1))
  lam : ∀ n, AddHom (C n) (C n)
  norm : ∀ n, AddHom (C n) (C n)
  s : ∀ n, AddHom (C (n + 1)) (C n)
  b_sq : ∀ n x, (b (n + 1)).toFun ((b n).toFun x) = (C (n + 2)).zero
  b'_sq : ∀ n x, (b' (n + 1)).toFun ((b' n).toFun x) = (C (n + 2)).zero
  one_sub_lam_b : ∀ n x,
    abSub (C (n + 1)) ((b n).toFun x) ((lam (n + 1)).toFun ((b n).toFun x)) =
      (b' n).toFun (abSub (C n) x ((lam n).toFun x))
  norm_b' : ∀ n x,
    (norm (n + 1)).toFun ((b' n).toFun x) = (b n).toFun ((norm n).toFun x)
  one_sub_lam_norm : ∀ n x,
    abSub (C n) ((norm n).toFun x) ((lam n).toFun ((norm n).toFun x)) = (C n).zero
  norm_one_sub_lam : ∀ n x,
    (norm n).toFun (abSub (C n) x ((lam n).toFun x)) = (C n).zero
  s_b'_zero : ∀ x, (s 0).toFun ((b' 0).toFun x) = x
  b'_s_add_s_b' : ∀ n x,
    (C (n + 1)).add ((b' n).toFun ((s n).toFun x)) ((s (n + 1)).toFun ((b' (n + 1)).toFun x)) = x

/-- The operator `1 - λ` in degree `n`. -/
def oneSubLam (D : CyclicCochainData) (n : Nat) (x : (D.C n).Carrier) : (D.C n).Carrier :=
  abSub (D.C n) x ((D.lam n).toFun x)

/-- The operator `B_0 = s (1 - λ) : C^{n+1} → C^n`. -/
def B0op (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) : (D.C n).Carrier :=
  (D.s n).toFun (oneSubLam D (n + 1) x)

/-- Connes' boundary operator `B = N s (1 - λ) : C^{n+1} → C^n`. -/
def Bop (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) : (D.C n).Carrier :=
  (D.norm n).toFun (B0op D n x)

/--
Total complex `(Tot C)^n = ⨁_{p + q = n} C^q` of the cyclic bicomplex `C(A)`,
represented without index subtraction as dependent sections over `p + q = n`.
-/
def TotC (D : CyclicCochainData) (n : Nat) : Type :=
  ∀ p q : Nat, p + q = n → (D.C q).Carrier

/-- Zero element of `(Tot C)^n`. -/
def totCZero (D : CyclicCochainData) (n : Nat) : TotC D n :=
  fun _ q _ => (D.C q).zero

/-- Pointwise addition on `(Tot C)^n`. -/
def totCAdd (D : CyclicCochainData) (n : Nat) (y1 y2 : TotC D n) : TotC D n :=
  fun p q h => (D.C q).add (y1 p q h) (y2 p q h)

/--
Total complex `(Tot B)^n = ⨁_{2r + m = n} C^m` of the `(b, B)`-bicomplex `B(A)`,
represented without index subtraction as dependent sections over `2 * r + m = n`.
-/
def TotB (D : CyclicCochainData) (n : Nat) : Type :=
  ∀ r m : Nat, 2 * r + m = n → (D.C m).Carrier

/-- Zero element of `(Tot B)^n`. -/
def totBZero (D : CyclicCochainData) (n : Nat) : TotB D n :=
  fun _ m _ => (D.C m).zero

/-- Pointwise addition on `(Tot B)^n`. -/
def totBAdd (D : CyclicCochainData) (n : Nat) (x1 x2 : TotB D n) : TotB D n :=
  fun r m h => (D.C m).add (x1 r m h) (x2 r m h)

/-- Total differential `δ : (Tot C)^n → (Tot C)^{n+1}` of the cyclic bicomplex. -/
def deltaC (D : CyclicCochainData) (n : Nat) (y : TotC D n) : TotC D (n + 1) :=
  fun p q hpq =>
    match p, q with
    | 0, 0 => False.elim (by omega)
    | 0, q' + 1 => (D.b q').toFun (y 0 q' (by omega))
    | p' + 1, 0 =>
      if p' % 2 = 0 then
        oneSubLam D 0 (y p' 0 (by omega))
      else
        (D.norm 0).toFun (y p' 0 (by omega))
    | p' + 1, q' + 1 =>
      if p' % 2 = 0 then
        abSub (D.C (q' + 1)) (oneSubLam D (q' + 1) (y p' (q' + 1) (by omega)))
          ((D.b' q').toFun (y (p' + 1) q' (by omega)))
      else
        (D.C (q' + 1)).add ((D.norm (q' + 1)).toFun (y p' (q' + 1) (by omega)))
          ((D.b q').toFun (y (p' + 1) q' (by omega)))

/-- Total differential `δ' = b + B : (Tot B)^n → (Tot B)^{n+1}` of the `(b, B)`-bicomplex. -/
def deltaB (D : CyclicCochainData) (n : Nat) (x : TotB D n) : TotB D (n + 1) :=
  fun r m hrm =>
    match r, m with
    | 0, 0 => False.elim (by omega)
    | 0, m' + 1 => (D.b m').toFun (x 0 m' (by omega))
    | r' + 1, 0 => Bop D 0 (x r' 1 (by omega))
    | r' + 1, m' + 1 =>
      (D.C (m' + 1)).add ((D.b m').toFun (x (r' + 1) m' (by omega)))
        (Bop D (m' + 1) (x r' (m' + 2) (by omega)))

/-- Explicit chain map `I = id + B_0 : Tot B → Tot C` (with `B_0 = s (1 - λ)` in odd columns). -/
def mapI (D : CyclicCochainData) (n : Nat) (x : TotB D n) : TotC D n :=
  fun p q hpq =>
    if h : p % 2 = 0 then
      x (p / 2) q (by omega)
    else
      B0op D q (x (p / 2) (q + 1) (by omega))

/-- Explicit chain map `J = id + N s : Tot C → Tot B`. -/
def mapJ (D : CyclicCochainData) (n : Nat) (y : TotC D n) : TotB D n :=
  fun r m hrm =>
    match r with
    | 0 => y 0 m (by omega)
    | r' + 1 =>
      (D.C m).add (y (2 * r' + 2) m (by omega))
        ((D.norm m).toFun ((D.s m).toFun (y (2 * r' + 1) (m + 1) (by omega))))

/-- Explicit chain homotopy `h : (Tot C)^{n+1} → (Tot C)^n` (`s` on odd columns, `0` on even). -/
def homotopyH (D : CyclicCochainData) (n : Nat) (y : TotC D (n + 1)) : TotC D n :=
  fun p q hpq =>
    if h : p % 2 = 0 then
      (D.C q).zero
    else
      (D.s q).toFun (y p (q + 1) (by omega))

/--
Explicit chain homotopy `g = N s² B_0 : (Tot B)^{n+1} → (Tot B)^n`,
shifting `(r', m + 3) ↦ (r' + 1, m)` and thus lowering total degree by `1`.
-/
def homotopyG (D : CyclicCochainData) (n : Nat) (x : TotB D (n + 1)) : TotB D n :=
  fun r m hrm =>
    match r with
    | 0 => (D.C m).zero
    | r' + 1 =>
      (D.norm m).toFun ((D.s m).toFun ((D.s (m + 1)).toFun (B0op D (m + 2) (x r' (m + 3) (by omega)))))

/-- The naive swapped map `I_naive` placing `N s` in odd columns (as in the OP's attempt). -/
def mapINaive (D : CyclicCochainData) (n : Nat) (x : TotB D n) : TotC D n :=
  fun p q hpq =>
    if h : p % 2 = 0 then
      x (p / 2) q (by omega)
    else
      (D.norm q).toFun ((D.s q).toFun (x (p / 2) (q + 1) (by omega)))

/-- The naive homotopy `h_all` applying `s` on every column (even and odd). -/
def homotopyHAll (D : CyclicCochainData) (n : Nat) (y : TotC D (n + 1)) : TotC D n :=
  fun p q hpq => (D.s q).toFun (y p (q + 1) (by omega))

/-- Additive `Int` as an `AbGroup`, used for the concrete unital ring witness `C^n(Z) = Z`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/--
Main theorem for MathOverflow 245460:
1. `Tot C` and `Tot B` are additive cochain complexes (`δ² = 0`, `(δ')² = 0`).
2. `I = id + s(1 - λ)` and `J = id + N s` are additive chain maps between `Tot B` and `Tot C`.
3. `h` (`s` on odd columns) and `g = N s² B_0` (shifting `(r, m+3) ↦ (r+1, m)`) witness the
   exact chain homotopy equivalence `I ∘ J = id + δ h + h δ` and `J ∘ I = id + δ' g + g δ'`
   in all degrees `n ≥ 0` (without requiring `s² = 0`).
4. Non-degenerate positive witness: there exists a cyclic cochain complex `D` (realizing
   `C^n(Z) = Z`) with non-trivial Connes boundary `B ≠ 0`, unnormalized `s² ≠ 0`, and
   non-trivial 0-cocycle.
5. Non-degenerate negative witness: on the same concrete complex `D`, `I_naive` (using `N s`
   in odd columns) fails to be a chain map, and `h_all` (applying `s` on all columns) fails
   the chain homotopy equation.
-/
theorem main :
    -- Part 1: Tot C and Tot B are cochain complexes
    (∀ (D : CyclicCochainData) (n : Nat),
      (∀ y1 y2, deltaC D n (totCAdd D n y1 y2) = totCAdd D (n + 1) (deltaC D n y1) (deltaC D n y2)) ∧
      (∀ y, deltaC D (n + 1) (deltaC D n y) = totCZero D (n + 2)) ∧
      (∀ x1 x2, deltaB D n (totBAdd D n x1 x2) = totBAdd D (n + 1) (deltaB D n x1) (deltaB D n x2)) ∧
      (∀ x, deltaB D (n + 1) (deltaB D n x) = totBZero D (n + 2))) ∧
    -- Part 2: I and J are additive chain maps
    (∀ (D : CyclicCochainData) (n : Nat),
      (∀ x1 x2, mapI D n (totBAdd D n x1 x2) = totCAdd D n (mapI D n x1) (mapI D n x2)) ∧
      (∀ x, deltaC D n (mapI D n x) = mapI D (n + 1) (deltaB D n x)) ∧
      (∀ y1 y2, mapJ D n (totCAdd D n y1 y2) = totBAdd D n (mapJ D n y1) (mapJ D n y2)) ∧
      (∀ y, deltaB D n (mapJ D n y) = mapJ D (n + 1) (deltaC D n y))) ∧
    -- Part 3: Exact chain homotopy equivalence in all degrees
    (∀ (D : CyclicCochainData),
      (∀ y : TotC D 0,
        mapI D 0 (mapJ D 0 y) = totCAdd D 0 y (homotopyH D 0 (deltaC D 0 y))) ∧
      (∀ (n : Nat) (y : TotC D (n + 1)),
        mapI D (n + 1) (mapJ D (n + 1) y) =
          totCAdd D (n + 1) y
            (totCAdd D (n + 1) (deltaC D n (homotopyH D n y))
              (homotopyH D (n + 1) (deltaC D (n + 1) y)))) ∧
      (∀ x : TotB D 0,
        mapJ D 0 (mapI D 0 x) = totBAdd D 0 x (homotopyG D 0 (deltaB D 0 x))) ∧
      (∀ (n : Nat) (x : TotB D (n + 1)),
        mapJ D (n + 1) (mapI D (n + 1) x) =
          totBAdd D (n + 1) x
            (totBAdd D (n + 1) (deltaB D n (homotopyG D n x))
              (homotopyG D (n + 1) (deltaB D (n + 1) x))))) ∧
    -- Part 4 & Part 5: Non-degenerate positive and negative witnesses on C^n(Z) = Z
    (∃ D : CyclicCochainData,
      (∀ n, D.C n = intAbGroup) ∧
      (∃ u : (D.C 1).Carrier, Bop D 0 u ≠ (D.C 0).zero) ∧
      (∃ w : (D.C 2).Carrier, (D.s 0).toFun ((D.s 1).toFun w) ≠ (D.C 0).zero) ∧
      (∃ x0 : TotB D 0, x0 ≠ totBZero D 0 ∧ deltaB D 0 x0 = totBZero D 1) ∧
      (∃ x1 : TotB D 1, deltaC D 1 (mapINaive D 1 x1) ≠ mapINaive D 2 (deltaB D 1 x1)) ∧
      (∃ y1 : TotC D 1,
        mapI D 1 (mapJ D 1 y1) ≠
          totCAdd D 1 y1
            (totCAdd D 1 (deltaC D 0 (homotopyHAll D 0 y1))
              (homotopyHAll D 1 (deltaC D 1 y1))))) := by
  sorry

end OMA.S_mo_245460

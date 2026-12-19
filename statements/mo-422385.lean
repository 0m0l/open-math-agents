import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_422385

/-!
# TAQ-Complete Spectra and Homotopy Completion (MathOverflow 422385)

For an operad `O` in spectra and an `O`-algebra `X`, Harper-Hess construct the
homotopy completion tower `kappa : X -> holim_{n >= 1} tau_n(O) o_O X`.
MathOverflow 422385 asks:
1. For which spectra `X` is `kappa` an equivalence (`O`-complete / TAQ-complete)?
2. Is `kappa` an equivalence when `O = d_* id` is the spectral Lie operad and
   `X = H Q`?

We formalize the core structural results governing both questions:
1. **Completion tower equivalence criteria & stabilization**:
   For any inverse completion tower `kappa_n : X -> T_n` with compatible transition
   maps `proj_n : T_{n+1} -> T_n`, the map `toInvLim : X -> InvLim W` is injective
   iff the tower is separated (`∀ n, kappa_n x = kappa_n y -> x = y`), bijective
   iff it is separated and every compatible sequence lifts to `X`, and automatically
   bijective whenever the tower stabilizes at some stage `N` (as for nilpotent
   `O`-algebras).
2. **Harper-Hess connectivity criterion vs. the spectral Lie threshold**:
   For a `0`-connected operad `O`, the `n`-th term connectivity lower bound
   `connBoundGen c n = n*(c + 1) - 1` diverges to `+infty` whenever `0 <= c`;
   for the spectral Lie operad `d_* id` (whose `n`-th term lies in degree `1 - n`),
   the connectivity lower bound `connBoundLie c n = n * c` diverges to `+infty`
   if and only if `1 <= c` (simply-connected spectra), so `X = H Q` (`c = -1`)
   lies strictly outside the general connectivity regime.
3. **Rational shifted Lie (`sLie`) stabilization on `H Q`**:
   In any `3`-torsion-free shifted Lie algebra (where the degree-`0` bracket is
   symmetric and satisfies the Jacobi identity), `3 * [x, [x, x]] = 0`, hence
   `[x, [x, x]] = 0` and all iterated brackets of arity `>= 3` on a single degree-`0`
   generator vanish; moreover, the explicit free `sLie`-algebra on one degree-`0`
   generator `Int x Int` has `[x, x] != 0` at arity `2` and vanishes identically
   at all arities `>= 3`, explaining rational `tau_2`-stabilization on `H Q`.
4. **Explicit non-complete polynomial vs. power-series tower**:
   The finitely-supported sequence tower (`Fin n`-truncations of `Nat -> Int`) is
   separated (`toInvLim` injective) yet fails surjectivity (the constant-`1`
   compatible sequence has no finitely-supported preimage).
-/

/-- An abstract completion tower `kappa_n : X -> T n` with compatible projections. -/
structure CompletionTower where
  X : Type
  T : Nat → Type
  proj : ∀ n : Nat, T (n + 1) → T n
  κ : ∀ n : Nat, X → T n
  compat : ∀ (n : Nat) (x : X), proj n (κ (n + 1) x) = κ n x

/-- The inverse limit of a completion tower. -/
def InvLim (W : CompletionTower) : Type :=
  { seq : ∀ n : Nat, W.T n // ∀ n : Nat, W.proj n (seq (n + 1)) = seq n }

/-- The canonical completion map `kappa : X -> InvLim W`. -/
def toInvLim (W : CompletionTower) (x : W.X) : InvLim W :=
  ⟨fun n => W.κ n x, fun n => W.compat n x⟩

/-- Connectivity lower bound `n*(c + 1) - 1` for a `0`-connected operad acting on a `c`-connected spectrum. -/
def connBoundGen (c : Int) (n : Nat) : Int :=
  Int.ofNat n * (c + 1) - 1

/-- Connectivity lower bound `n * c` for the spectral Lie operad `d_* id` acting on a `c`-connected spectrum. -/
def connBoundLie (c : Int) (n : Nat) : Int :=
  Int.ofNat n * c

/-- A shifted Lie algebra (degree-0 sector) over a `3`-torsion-free abelian group,
    with symmetric bracket and Jacobi identity. -/
structure ShiftedLieAlg where
  L : Type
  zero : L
  add : L → L → L
  br : L → L → L
  add_assoc : ∀ a b c : L, add (add a b) c = add a (add b c)
  zero_add : ∀ a : L, add zero a = a
  br_zero_right : ∀ a : L, br a zero = zero
  br_symm : ∀ a b : L, br a b = br b a
  jacobi : ∀ a b c : L, add (add (br a (br b c)) (br b (br c a))) (br c (br a b)) = zero
  no_3_torsion : ∀ a : L, add (add a a) a = zero → a = zero

/-- Iterated right-nested bracket `[x, [x, ..., [x, x]...]]` of arity `n + 1`. -/
def iterBr (A : ShiftedLieAlg) (x : A.L) : Nat → A.L
  | 0 => x
  | n + 1 => A.br x (iterBr A x n)

/-- Explicit free shifted Lie algebra on one degree-0 generator over `Int` (or `Q`):
    basis `(x, [x, x])` with symmetric bracket `(a, b) * (c, d) = (0, a * c)`. -/
def freeSLieOne : ShiftedLieAlg where
  L := Int × Int
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  br u v := (0, u.1 * v.1)
  add_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  br_zero_right a := Prod.ext rfl (Int.mul_zero a.1)
  br_symm a b := Prod.ext rfl (Int.mul_comm a.1 b.1)
  jacobi _ _ _ := Prod.ext rfl (by simp)
  no_3_torsion a h := by
    have h1 : a.1 + a.1 + a.1 = 0 := congrArg Prod.fst h
    have h2 : a.2 + a.2 + a.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)

/-- The polynomial-vs-power-series truncation tower: finitely-supported sequences
    mapped to their length-`n` prefixes `Fin n -> Int`. -/
def polyTruncTower : CompletionTower where
  X := { f : Nat → Int // ∃ N : Nat, ∀ k : Nat, N ≤ k → f k = 0 }
  T n := Fin n → Int
  proj n v i := v ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  κ _ x i := x.val i.val
  compat _ _ := rfl

/--
Main theorem for `mo-422385`:
1. Completion tower equivalence criteria:
   (a) `toInvLim W` is injective iff `W` is separated;
   (b) `toInvLim W` is bijective iff `W` is separated and every compatible sequence lifts;
   (c) Stabilization criterion: if there exists `N : Nat` such that `W.κ N` is bijective
       and `W.proj n` is bijective for all `n >= N`, then `toInvLim W` is bijective.
2. Harper-Hess connectivity criteria:
   (a) For `0 <= c`, `connBoundGen c n` diverges to `+infty` as `n -> infty`;
   (b) For the spectral Lie operad, `(∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ connBoundLie c n) ↔ 1 ≤ c`
       (hence `H Q` at `c = -1` and `0`-connected spectra at `c = 0` do not satisfy divergence).
3. Rational shifted Lie stabilization on a single degree-0 generator:
   (a) In any `ShiftedLieAlg`, `iterBr A x n = A.zero` for all `n >= 2` (arity `>= 3`);
   (b) In `freeSLieOne` with generator `g = (1, 0)`, `iterBr freeSLieOne g 1 = (0, 1) != (0, 0)`
       while `iterBr freeSLieOne g n = (0, 0)` for all `n >= 2`.
4. Non-complete polynomial tower:
   `toInvLim polyTruncTower` is injective yet not surjective.
-/
theorem main :
    ((∀ W : CompletionTower,
        (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ↔
        (∀ x y : W.X, (∀ n : Nat, W.κ n x = W.κ n y) → x = y)) ∧
      (∀ W : CompletionTower,
        ((∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ∧
          (∀ s : InvLim W, ∃ x : W.X, toInvLim W x = s)) ↔
        ((∀ x y : W.X, (∀ n : Nat, W.κ n x = W.κ n y) → x = y) ∧
          (∀ s : InvLim W, ∃ x : W.X, ∀ n : Nat, W.κ n x = s.val n))) ∧
      (∀ (W : CompletionTower) (N : Nat),
        (∀ x y : W.X, W.κ N x = W.κ N y → x = y) →
        (∀ t : W.T N, ∃ x : W.X, W.κ N x = t) →
        (∀ n : Nat, N ≤ n → ∀ t1 t2 : W.T (n + 1), W.proj n t1 = W.proj n t2 → t1 = t2) →
        (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ∧
        (∀ s : InvLim W, ∃ x : W.X, toInvLim W x = s))) ∧
    ((∀ c : Int, 0 ≤ c → ∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ connBoundGen c n) ∧
      (∀ c : Int,
        (∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ connBoundLie c n) ↔ 1 ≤ c)) ∧
    ((∀ (A : ShiftedLieAlg) (x : A.L) (n : Nat), 2 ≤ n → iterBr A x n = A.zero) ∧
      (iterBr freeSLieOne ((1 : Int), (0 : Int)) 1 = ((0 : Int), (1 : Int)) ∧
        iterBr freeSLieOne ((1 : Int), (0 : Int)) 1 ≠ freeSLieOne.zero ∧
        ∀ n : Nat, 2 ≤ n → iterBr freeSLieOne ((1 : Int), (0 : Int)) n = freeSLieOne.zero)) ∧
    ((∀ x y : polyTruncTower.X, toInvLim polyTruncTower x = toInvLim polyTruncTower y → x = y) ∧
      ¬ ∀ s : InvLim polyTruncTower, ∃ x : polyTruncTower.X, toInvLim polyTruncTower x = s) := by
  sorry

end OMA.S_mo_422385

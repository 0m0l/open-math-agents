import Mathlib.Logic.Equiv.Defs

/-!
# Explicit Description of the Connes Periodicity Operator `S : HC_{n+2} → HC_n`
# for Associative, Differential Graded (dg), and A_infty Algebras (mo-303779)

In characteristic 0 (over Q), Loday's Theorem 2.2.7 gives an explicit formula for the
Connes periodicity map `S : H^lambda_n(A) → H^lambda_{n-2}(A)` of a unital associative
algebra `A` using `b^{[2]}` with prefactor `-1 / (n (n - 1))`.

For dg algebras and A_infty-algebras, the total Hochschild and bar differentials
`b = b_alg + b_hi` and `b' = b'_alg + b'_hi` incorporate the internal differential `d`
and higher multiplications `m_k` and mix simplicial lengths. Using the length-weight
operator `Lambda` (acting as `(p + 1) * id` on tensors of simplicial length `p`) and the
explicit cyclic contracting operator `sigmaTilde = Lambda^{-1} ∘ sigma`
(where `sigma = -sum_{j=1}^p j t^j` satisfies `(1 - t) ∘ sigmaTilde = id - Lambda^{-1} N`),
the universal explicit periodicity operator

  S_expl(x) := -Lambda_n^{-1} (b'_{n+1} (sigmaTilde_{n+1} (b_{n+2} (x))))

is well-defined on cyclic homology `H^lambda_{n+2} → H^lambda_n`, agrees on homology with
the period-2 shift `S_CC` on the total cyclic bicomplex `Tot CC`, specializes to Loday's
`-1 / ((n + 2)(n + 1))` formula in the associative (homogeneous length) case, and
explicitly decomposes into four terms incorporating `d` and higher A_infty multiplications.
-/

namespace OMA.S_mo_303779

/-- A Q-vector space (minimal self-contained interface over core `Rat`). -/
structure QVec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Rat → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul 1 a = a
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)

/-- Subtraction in a Q-vector space. -/
def qSub (V : QVec) (a b : V.Carrier) : V.Carrier :=
  V.add a (V.neg b)

/-- A Q-linear map between Q-vector spaces. -/
structure QHom (V W : QVec) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (V.smul r a) = W.smul r (toFun a)

/--
Generalized Q-linear cyclic chain data `(C_bullet, b, b', t, N, Lambda, LambdaInv, sigma)`.

This axiomatizes the total cyclic bicomplex data of any unital associative algebra,
dg algebra (with `b = b_alg + d_int`, `b' = b'_alg + d_int`), or strictly unital
A_infty-algebra (with `b = sum_{k >= 1} b_k`, `b' = sum_{k >= 1} b'_k`):
- `Lambda n` is the invertible length-weight operator (acting as `(p + 1) * id` on
  the length-`p` summand), with inverse `LambdaInv n`;
- `sigma n` is the unnormalized cyclic homotopy `-sum_{j=1}^p j t^j`, and
  `sigmaTilde n := LambdaInv n ∘ sigma n` satisfies
  `(1 - t) ∘ sigmaTilde = id - LambdaInv ∘ N` and
  `sigmaTilde ∘ (1 - t) = id - LambdaInv ∘ N`.
-/
structure GenCyclicData where
  C : Nat → QVec
  b : (n : Nat) → QHom (C (n + 1)) (C n)
  b' : (n : Nat) → QHom (C (n + 1)) (C n)
  t : (n : Nat) → QHom (C n) (C n)
  norm : (n : Nat) → QHom (C n) (C n)
  lam : (n : Nat) → QHom (C n) (C n)
  lamInv : (n : Nat) → QHom (C n) (C n)
  sigma : (n : Nat) → QHom (C n) (C n)
  b_sq : ∀ n x, (b n).toFun ((b (n + 1)).toFun x) = (C n).zero
  b'_sq : ∀ n x, (b' n).toFun ((b' (n + 1)).toFun x) = (C n).zero
  one_sub_t_b' : ∀ n x,
    qSub (C n) ((b' n).toFun x) ((t n).toFun ((b' n).toFun x)) =
      (b n).toFun (qSub (C (n + 1)) x ((t (n + 1)).toFun x))
  b'_norm : ∀ n x,
    (b' n).toFun ((norm (n + 1)).toFun x) = (norm n).toFun ((b n).toFun x)
  one_sub_t_norm : ∀ n x,
    qSub (C n) ((norm n).toFun x) ((t n).toFun ((norm n).toFun x)) = (C n).zero
  norm_one_sub_t : ∀ n x,
    (norm n).toFun (qSub (C n) x ((t n).toFun x)) = (C n).zero
  lam_lamInv : ∀ n x, (lam n).toFun ((lamInv n).toFun x) = x
  lamInv_lam : ∀ n x, (lamInv n).toFun ((lam n).toFun x) = x
  norm_lamInv_comm : ∀ n x,
    (norm n).toFun ((lamInv n).toFun x) = (lamInv n).toFun ((norm n).toFun x)
  one_sub_t_sigmaTilde : ∀ n x,
    qSub (C n) ((lamInv n).toFun ((sigma n).toFun x))
      ((t n).toFun ((lamInv n).toFun ((sigma n).toFun x))) =
      qSub (C n) x ((lamInv n).toFun ((norm n).toFun x))
  sigmaTilde_one_sub_t : ∀ n x,
    (lamInv n).toFun ((sigma n).toFun (qSub (C n) x ((t n).toFun x))) =
      qSub (C n) x ((lamInv n).toFun ((norm n).toFun x))

/-- The operator `(1 - t_n)` on `C_n`. -/
def oneSubT (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) : (D.C n).Carrier :=
  qSub (D.C n) x ((D.t n).toFun x)

/-- Normalized cyclic contracting operator `sigmaTilde_n = Lambda_n^{-1} ∘ sigma_n`. -/
def sigmaTilde (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) : (D.C n).Carrier :=
  (D.lamInv n).toFun ((D.sigma n).toFun x)

/--
Total chain group `Tot CC_n(D) = prod_{p + q = n} C_q` of the cyclic bicomplex
(cast-free dependent-section representation).
-/
def TotCC (D : GenCyclicData) (n : Nat) : Type :=
  ∀ p q, p + q = n → (D.C q).Carrier

/-- Zero total chain in `Tot CC_n(D)`. -/
def totCCZero (D : GenCyclicData) (n : Nat) : TotCC D n :=
  fun _ q _ => (D.C q).zero

/-- Pointwise addition in `Tot CC_n(D)`. -/
def totCCAdd (D : GenCyclicData) (n : Nat) (x y : TotCC D n) : TotCC D n :=
  fun p q h => (D.C q).add (x p q h) (y p q h)

/-- Pointwise Q-scalar multiplication in `Tot CC_n(D)`. -/
def totCCSmul (D : GenCyclicData) (n : Nat) (r : Rat) (x : TotCC D n) : TotCC D n :=
  fun p q h => (D.C q).smul r (x p q h)

/--
Total differential `delta_CC : Tot CC_{n+1}(D) → Tot CC_n(D)` of the cyclic bicomplex:
- on even columns `p` (`p % 2 = 0`): `b(xi_{p, q+1}) + (1 - t)(xi_{p+1, q})`;
- on odd columns `p` (`p % 2 ≠ 0`): `-b'(xi_{p, q+1}) + N(xi_{p+1, q})`.
-/
def deltaCC (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 1)) : TotCC D n :=
  fun p q h =>
    match p % 2 with
    | 0 =>
      (D.C q).add
        ((D.b q).toFun (xi p (q + 1) (congrArg Nat.succ h)))
        (oneSubT D q (xi (p + 1) q (Nat.succ_add p q ▸ congrArg Nat.succ h)))
    | _ =>
      (D.C q).add
        ((D.C q).neg ((D.b' q).toFun (xi p (q + 1) (congrArg Nat.succ h))))
        ((D.norm q).toFun (xi (p + 1) q (Nat.succ_add p q ▸ congrArg Nat.succ h)))

/--
Canonical period-2 shift `S_CC : Tot CC_{n+2}(D) → Tot CC_n(D)` on the cyclic bicomplex:
`(S_CC xi)_{p, q} = xi_{p+2, q}`.
-/
def shiftCC (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 2)) : TotCC D n :=
  fun p q h =>
    xi (p + 2) q (by rw [Nat.add_right_comm, h])

/--
Universal explicit Connes periodicity operator `S_expl : C_{n+2} → C_n`:
`S_expl(x) = -Lambda_n^{-1}(b'_{n+1}(sigmaTilde_{n+1}(b_{n+2}(x))))`.
-/
def explicitS (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) : (D.C n).Carrier :=
  (D.C n).neg ((D.lamInv n).toFun ((D.b' n).toFun (sigmaTilde D (n + 1) ((D.b (n + 1)).toFun x))))

/-- Unnormalized variant `S_raw(x) = -b'_{n+1}(sigma_{n+1}(b_{n+2}(x)))` omitting `Lambda^{-1}`. -/
def rawS (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) : (D.C n).Carrier :=
  (D.C n).neg ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x)))

/-- Predicate: `x ∈ C_n` represents a cycle in Connes's cyclic complex `C^lambda_n = C_n / im(1 - t)`. -/
def IsCyclicCycle (D : GenCyclicData) : (n : Nat) → (D.C n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => ∃ w : (D.C n).Carrier, (D.b n).toFun x = oneSubT D n w

/-- Predicate: `x ∈ C_n` represents a boundary in `C^lambda_n` (i.e. `x ∈ im(b) + im(1 - t)`). -/
def IsCyclicBoundary (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) : Prop :=
  ∃ u : (D.C (n + 1)).Carrier, ∃ v : (D.C n).Carrier,
    x = (D.C n).add ((D.b n).toFun u) (oneSubT D n v)

/-- Predicate: `x, y ∈ C_n` represent the same class in `H^lambda_n(D)`. -/
def CyclicHomologous (D : GenCyclicData) (n : Nat) (x y : (D.C n).Carrier) : Prop :=
  IsCyclicBoundary D n (qSub (D.C n) x y)

/--
A dg / A_infty splitting of the differentials `b = b_alg + b_hi`, `b' = b'_alg + b'_hi`,
separating the associative simplicial part (`b_alg`, `b'_alg`) from the internal
differential `d` and higher A_infty multiplications (`b_hi`, `b'_hi`).
-/
structure DifferentialSplitting (D : GenCyclicData) where
  bAlg : (n : Nat) → QHom (D.C (n + 1)) (D.C n)
  bHi : (n : Nat) → QHom (D.C (n + 1)) (D.C n)
  b'Alg : (n : Nat) → QHom (D.C (n + 1)) (D.C n)
  b'Hi : (n : Nat) → QHom (D.C (n + 1)) (D.C n)
  b_eq : ∀ n x, (D.b n).toFun x = (D.C n).add ((bAlg n).toFun x) ((bHi n).toFun x)
  b'_eq : ∀ n x, (D.b' n).toFun x = (D.C n).add ((b'Alg n).toFun x) ((b'Hi n).toFun x)

/--
Main Theorem (`mo-303779`):
1. The total cyclic bicomplex `(Tot CC(D), delta_CC)` is a Q-linear chain complex and
   the period-2 shift `S_CC` is a Q-linear chain map.
2. The universal explicit operator `S_expl = -Lambda^{-1} ∘ b' ∘ sigmaTilde ∘ b` is Q-linear,
   preserves cyclic cycles, and sends cyclic boundaries to cyclic boundaries, hence induces
   a well-defined map `H^lambda_{n+2}(D) → H^lambda_n(D)`.
3. For every bicomplex cycle `xi ∈ Tot CC_{n+2}(D)`, `S_expl(xi_{0, n+2})` is homologous in
   `H^lambda_n(D)` to `(S_CC xi)_{0, n} = xi_{2, n}`. Moreover, in the classical associative
   case where `Lambda_m = (m + 1) * id`, `S_expl` reduces identically to Loday's Theorem 2.2.7
   formula `-1 / ((n + 2)(n + 1)) * b'_{n+1}(sigma_{n+1}(b_{n+2}(x)))`.
4. Under any dg / A_infty differential splitting `b = b_alg + b_hi`, `b' = b'_alg + b'_hi`,
   `S_expl` decomposes explicitly into the four contributions combining `b_alg, b'_alg` with
   `b_hi, b'_hi`.
5. Non-degenerate positive and negative witnesses on a concrete dg cyclic complex over Q:
   there exist `D`, a splitting `sp` with `b_hi ≠ 0`, and a bicomplex 2-cycle `xi` whose
   periodicity image `(S_CC xi)_{0, 0}` is non-trivial in `H^lambda_0(D)` and equals
   `S_expl(xi_{0, 2})`, while (i) dropping `b_hi` fails to make `xi_{0, 2}` a cyclic cycle
   (`b_alg(xi_{0, 2}) ∉ im(1 - t)`), and (ii) omitting the `Lambda^{-1}` weight normalization
   (`rawS`) fails to represent `(S_CC xi)_{0, 0}` in `H^lambda_0(D)`.
-/
theorem main :
    -- Part 1: Cyclic bicomplex chain complex and period-2 shift chain map
    (∀ (D : GenCyclicData) (n : Nat),
      (∀ x y : TotCC D (n + 1),
        deltaCC D n (totCCAdd D (n + 1) x y) =
          totCCAdd D n (deltaCC D n x) (deltaCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 1)),
        deltaCC D n (totCCSmul D (n + 1) r x) =
          totCCSmul D n r (deltaCC D n x)) ∧
      (∀ x : TotCC D (n + 2),
        deltaCC D n (deltaCC D (n + 1) x) = totCCZero D n) ∧
      (∀ x y : TotCC D (n + 2),
        shiftCC D n (totCCAdd D (n + 2) x y) =
          totCCAdd D n (shiftCC D n x) (shiftCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 2)),
        shiftCC D n (totCCSmul D (n + 2) r x) =
          totCCSmul D n r (shiftCC D n x)) ∧
      (∀ x : TotCC D (n + 3),
        shiftCC D n (deltaCC D (n + 2) x) =
          deltaCC D n (shiftCC D (n + 1) x))) ∧
    -- Part 2: Explicit periodicity operator S_expl is well-defined on H^lambda
    (∀ (D : GenCyclicData) (n : Nat),
      (∀ x y : (D.C (n + 2)).Carrier,
        explicitS D n ((D.C (n + 2)).add x y) =
          (D.C n).add (explicitS D n x) (explicitS D n y)) ∧
      (∀ (r : Rat) (x : (D.C (n + 2)).Carrier),
        explicitS D n ((D.C (n + 2)).smul r x) =
          (D.C n).smul r (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicCycle D (n + 2) x → IsCyclicCycle D n (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicBoundary D (n + 2) x → IsCyclicBoundary D n (explicitS D n x))) ∧
    -- Part 3: Exact agreement with S_CC on homology + Loday 2.2.7 associative specialization
    (∀ (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 2)),
      deltaCC D (n + 1) xi = totCCZero D (n + 1) →
      IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) ∧
      IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
      CyclicHomologous D n
        (explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))))
        (shiftCC D n xi 0 n (Nat.zero_add n))) ∧
    (∀ (D : GenCyclicData) (n : Nat),
      (∀ (m : Nat) (z : (D.C m).Carrier),
        (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z) →
      ∀ x : (D.C (n + 2)).Carrier,
        explicitS D n x =
          (D.C n).smul (-(((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹))
            ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x)))) ∧
    -- Part 4: Explicit 4-term dg / A_infty decomposition of S_expl
    (∀ (D : GenCyclicData) (sp : DifferentialSplitting D) (n : Nat) (x : (D.C (n + 2)).Carrier),
      explicitS D n x =
        (D.C n).neg ((D.lamInv n).toFun
          ((D.C n).add
            ((D.C n).add
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))
            ((D.C n).add
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))))) ∧
    -- Part 5: Non-degenerate positive and negative witnesses on a concrete dg cyclic complex
    (∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl)) := by
  sorry

end OMA.S_mo_303779

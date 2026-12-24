import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Basic

namespace OMA.S_mo_425757

/-!
# MathOverflow 425757: p-adic Hecke operators in the Iwahori-Hecke algebra C_c(J \ G(F) / J)

For G = GL_n(F) over a non-archimedean local field F with residue cardinality q and Iwahori
subgroup J, the Iwahori-Hecke algebra H = C_c(J \ G(F) / J) has basis T_w = ch(J w J) indexed by
the extended affine Weyl group W_tilde = S_n \ltimes Z^n. Dominant cocharacters lambda satisfy
T_{lambda + mu} = T_lambda * T_mu, and Bernstein's realization sets T_tilde_lambda = T_{lambda'} * T_{lambda''}^{-1}.

We formalize:
1. The concrete extended affine Weyl group W_tilde_2 = S_2 \ltimes Z^2 for GL_2(F) and its
   concrete Iwahori-Hecke algebra multiplication on finite linear combinations of basis elements
   T_w (over any commutative ring R with parameter q), proving the Iwahori-Matsumoto quadratic,
   shift-conjugation, and length-additivity relations.
2. The explicit inversion formula for every basis element T_w (w in W_tilde_2) when q is
   invertible, proving both left and right inverse identities, exact Bruhat-length and
   determinant-valuation support bounds, and leading coefficient q^{-l(w)} at w^{-1}.
3. Dominant length additivity, multiplicativity T_{lambda + mu} = T_lambda * T_mu, and
   well-definedness and group-homomorphism properties of Bernstein's T_tilde_lambda = T_{lambda'} T_{lambda''}^{-1}.
4. The exact formula T_{(1,0)}^{-1} = q^{-1} T_{pi^{(-1,0)}} - (1 - q^{-1}) T_{omega^{-1}} for
   the fundamental coweight (1, 0) in GL_2(F), together with a proof that the question's proposed
   element q^{-1} T_{pi^{(-1,0)}} - c T_{w_2} fails to invert T_{(1,0)} for every scalar c when q != 1.
5. The general-n dominant affine length additivity on GL_n and the general Iwahori-Matsumoto
   word inversion identity in any associative ring with Hecke generators.
-/

/-- Extended affine Weyl group W_tilde_2 = S_2 \ltimes Z^2 for GL_2(F):
`(false, a, b)` represents `diag(pi^a, pi^b)` and
`(true, a, b)` represents `w_2 * diag(pi^a, pi^b)`. -/
abbrev W2 := Bool × Int × Int

/-- Group multiplication in W_tilde_2 (matrix multiplication of monomial matrices). -/
def mulW2 (u v : W2) : W2 :=
  match u, v with
  | (false, a, b), (false, c, d) => (false, a + c, b + d)
  | (false, a, b), (true, c, d)  => (true, b + c, a + d)
  | (true, a, b),  (false, c, d) => (true, a + c, b + d)
  | (true, a, b),  (true, c, d)  => (false, b + c, a + d)

/-- Group inverse in W_tilde_2. -/
def invW2 (u : W2) : W2 :=
  match u with
  | (false, a, b) => (false, -a, -b)
  | (true, a, b)  => (true, -b, -a)

/-- Affine Bruhat length on W_tilde_2 relative to the standard upper Iwahori subgroup J. -/
def lenW2 (u : W2) : Nat :=
  match u with
  | (false, a, b) => (a - b).natAbs
  | (true, a, b)  => (a - b - 1).natAbs

/-- Valuation of the determinant of a monomial matrix in W_tilde_2. -/
def detValW2 (u : W2) : Int := u.2.1 + u.2.2

/-- Finite simple reflection w_2 = [[0, 1], [1, 0]]. -/
def s1W2 : W2 := (true, 0, 0)

/-- Affine simple reflection s_0 = [[0, pi^{-1}], [pi, 0]]. -/
def s0W2 : W2 := (true, 1, -1)

/-- Length-0 Iwahori normalizer omega = [[0, 1], [pi, 0]] = w_2 * pi^{(1,0)}. -/
def omW2 : W2 := (true, 1, 0)

/-- Inverse shift omega^{-1} = [[0, pi^{-1}], [1, 0]]. -/
def omInvW2 : W2 := (true, 0, -1)

/-- Cocharacter lattice element pi^{(a,b)} = diag(pi^a, pi^b). -/
def piW2 (a b : Int) : W2 := (false, a, b)

/-- Coefficient function of a finite linear combination of Iwahori-Hecke basis elements T_w. -/
def heckeEval {R : Type} [CommRing R] (h : List (W2 × R)) (u : W2) : R :=
  (h.map (fun wc => if u = wc.1 then wc.2 else 0)).sum

/-- Left multiplication by T_{s_1} on finite linear combinations. -/
def heckeMulS1 {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) : List (W2 × R) :=
  h.flatMap (fun wc =>
    if lenW2 (mulW2 s1W2 wc.1) < lenW2 wc.1 then
      [(wc.1, wc.2 * (q - 1)), (mulW2 s1W2 wc.1, wc.2 * q)]
    else
      [(mulW2 s1W2 wc.1, wc.2)])

/-- Left multiplication by T_{s_0} on finite linear combinations. -/
def heckeMulS0 {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) : List (W2 × R) :=
  h.flatMap (fun wc =>
    if lenW2 (mulW2 s0W2 wc.1) < lenW2 wc.1 then
      [(wc.1, wc.2 * (q - 1)), (mulW2 s0W2 wc.1, wc.2 * q)]
    else
      [(mulW2 s0W2 wc.1, wc.2)])

/-- Left multiplication by a basis element T_w on finite linear combinations. -/
def heckeMulBasis {R : Type} [CommRing R] (q : R) (w : W2) (h : List (W2 × R)) : List (W2 × R) :=
  if lenW2 w = 0 then
    h.map (fun wc => (mulW2 w wc.1, wc.2))
  else if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then
    heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) h)
  else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then
    heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) h)
  else
    h
termination_by lenW2 w

/-- Concrete convolution product in the Iwahori-Hecke algebra H(W_tilde_2, q). -/
def heckeMul {R : Type} [CommRing R] (q : R) (h1 h2 : List (W2 × R)) : List (W2 × R) :=
  h1.flatMap (fun wc => (heckeMulBasis q wc.1 h2).map (fun ud => (ud.1, wc.2 * ud.2)))

/-- Explicit inverse T_w^{-1} of a basis element T_w in H(W_tilde_2, q) when q * qInv = 1. -/
def invBasis {R : Type} [CommRing R] (q qInv : R) (w : W2) : List (W2 × R) :=
  if lenW2 w = 0 then
    [(invW2 w, 1)]
  else if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then
    heckeMul q (invBasis q qInv (mulW2 s1W2 w)) [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]
  else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then
    heckeMul q (invBasis q qInv (mulW2 s0W2 w)) [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]
  else
    [(piW2 0 0, 1)]
termination_by lenW2 w

/-- Sum over i < j of (lam i - lam j) for a cocharacter lam : Fin n -> Int of GL_n. -/
def domLenSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, lam =>
      domLenSum n (fun i => lam i.succ) +
        (List.ofFn (fun i : Fin n => lam 0 - lam i.succ)).sum

/-- Ordered product of Hecke generators T_{s_{i_1}} * ... * T_{s_{i_l}} * T_omega^k in any ring A. -/
def heckeWordProd {A : Type} [Ring A] (gen : Nat → A) (om omInv : A)
    (word : List Nat) (k : Int) : A :=
  let prodS := word.foldl (fun acc i => acc * gen i) 1
  match k with
  | Int.ofNat m => prodS * om ^ m
  | Int.negSucc m => prodS * omInv ^ (m + 1)

/-- Explicit Iwahori-Matsumoto inverse of a reduced word in any ring A with central q, qInv. -/
def heckeWordInv {A : Type} [Ring A] (q qInv : A) (gen : Nat → A) (om omInv : A)
    (word : List Nat) (k : Int) : A :=
  let shiftInv :=
    match k with
    | Int.ofNat m => omInv ^ m
    | Int.negSucc m => om ^ (m + 1)
  word.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) shiftInv

/--
Main theorem for MathOverflow 425757:
1. In the concrete GL_2(F) Iwahori-Hecke algebra H(W_tilde_2, q) over any CommRing R:
   - Quadratic relations T_{s_1}^2 = (q-1)T_{s_1} + q, T_{s_0}^2 = (q-1)T_{s_0} + q;
   - Shift conjugation T_omega T_{s_1} T_{omega^{-1}} = T_{s_0}, T_omega T_{s_0} T_{omega^{-1}} = T_{s_1};
   - Length additivity T_{w_1} * T_{w_2} = T_{w_1 w_2} whenever l(w_1 w_2) = l(w_1) + l(w_2).
2. Explicit inversion of every basis element T_w (q * qInv = 1):
   - T_w * T_w^{-1} = 1 and T_w^{-1} * T_w = 1;
   - Support & leading-term theorem: every nonzero coefficient T_u in T_w^{-1} satisfies
     l(u) <= l(w) and detVal(u) = -detVal(w), and the coefficient at u = w^{-1} is qInv^{l(w)}.
3. Bernstein cocharacter realization on GL_2(F):
   - Dominant additivity T_{lambda + mu} = T_lambda * T_mu for dominant lambda, mu;
   - Well-definedness of T_tilde_lambda = T_{lambda'} * T_{lambda''}^{-1} independent of dominant
     decomposition lambda = lambda' - lambda'';
   - Homomorphism property T_tilde_lambda * T_tilde_mu = T_tilde_{lambda + mu}.
4. Exact fundamental coweight formula and refutation of the question's GL_2(F) example:
   - T_{(1,0)}^{-1} = q^{-1} T_{pi^{(-1,0)}} - (1 - q^{-1}) T_{omega^{-1}};
   - For any scalar c, the candidate E_c = q^{-1} T_{pi^{(-1,0)}} - c T_{w_2} has
     (T_{(1,0)} * E_c)(s_1) = 1 - q^{-1}, so T_{(1,0)} * E_c != 1 whenever q != 1.
5. General-n dominant length additivity on GL_n and general Iwahori-Matsumoto word inversion
   in any ring A with Hecke generators.
-/
theorem main :
    (∀ (R : Type) [CommRing R] (q : R),
      (heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, 1)]) =
        heckeEval [(s1W2, q - 1), (piW2 0 0, q)]) ∧
      (heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, 1)]) =
        heckeEval [(s0W2, q - 1), (piW2 0 0, q)]) ∧
      (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s1W2, 1)]) [(omInvW2, 1)]) =
        heckeEval [(s0W2, 1)]) ∧
      (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s0W2, 1)]) [(omInvW2, 1)]) =
        heckeEval [(s1W2, 1)]) ∧
      (∀ (w1 w2 : W2), lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2 →
        heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)])) ∧
    (∀ (R : Type) [CommRing R] (q qInv : R), q * qInv = 1 →
      (∀ (w : W2),
        heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, 1)] ∧
        heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, 1)]) ∧
      (∀ (w u : W2), heckeEval (invBasis q qInv w) u ≠ 0 →
        lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w) ∧
      (∀ (w : W2), heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w)) ∧
    (∀ (R : Type) [CommRing R] (q qInv : R), q * qInv = 1 →
      (∀ (a1 b1 a2 b2 : Int), b1 ≤ a1 → b2 ≤ a2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
          heckeEval [(piW2 (a1 + a2) (b1 + b2), 1)]) ∧
      (∀ (a1 b1 c1 d1 a2 b2 c2 d2 : Int),
        b1 ≤ a1 → d1 ≤ c1 → b2 ≤ a2 → d2 ≤ c2 →
        a1 - c1 = a2 - c2 → b1 - d1 = b2 - d2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) =
          heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) ∧
      (∀ (a1 b1 c1 d1 a2 b2 c2 d2 : Int),
        b1 ≤ a1 → d1 ≤ c1 → b2 ≤ a2 → d2 ≤ c2 →
        heckeEval
          (heckeMul q
            (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
            (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
          heckeEval
            (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
              (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))))) ∧
    (∀ (R : Type) [CommRing R] (q qInv : R), q * qInv = 1 →
      (heckeEval (invBasis q qInv (piW2 1 0)) =
        heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) ∧
      (heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
        heckeEval [(piW2 0 0, 1)]) ∧
      (∀ (c : R),
        heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 =
          1 - qInv) ∧
      (q ≠ 1 → ∀ (c : R),
        heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) ≠
          heckeEval [(piW2 0 0, 1)])) ∧
    ((∀ (n : Nat) (lam mu : Fin n → Int),
        domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu) ∧
     (∀ (A : Type) [Ring A] (q qInv : A) (gen : Nat → A) (om omInv : A),
        (∀ x : A, q * x = x * q) →
        (∀ x : A, qInv * x = x * qInv) →
        q * qInv = 1 →
        om * omInv = 1 →
        omInv * om = 1 →
        (∀ i : Nat, gen i * gen i = (q - 1) * gen i + q) →
        ∀ (word : List Nat) (k : Int),
          heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
          heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1)) := by
  sorry

end OMA.S_mo_425757

import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_458630

/-- Finite sum over `Fin n` defined from first principles. -/
def finSum {K : Type*} [AddCommMonoid K] : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- First-principles `K`-vector space axioms for scalar multiplication on an `AddCommGroup V`. -/
def IsVectorSpace {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V) : Prop :=
  (∀ a x y, smul a (x + y) = smul a x + smul a y) ∧
  (∀ a b x, smul (a + b) x = smul a x + smul b x) ∧
  (∀ a b x, smul (a * b) x = smul a (smul b x)) ∧
  (∀ x, smul 1 x = x)

/-- `K`-linearity of an endomorphism `T : V → V`. -/
def IsLinear {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V) (T : V → V) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧ (∀ a x, T (smul a x) = smul a (T x))

/-- Representation of the simple Lie algebra `sl₂(K)` via Chevalley generators `E, F, H`. -/
def IsSl2Rep {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V)
    (E F H : V → V) : Prop :=
  IsLinear smul E ∧ IsLinear smul F ∧ IsLinear smul H ∧
  (∀ v, H (E v) - E (H v) = smul 2 (E v)) ∧
  (∀ v, H (F v) - F (H v) = smul (-2) (F v)) ∧
  (∀ v, E (F v) - F (E v) = H v)

/-- Casimir element `Ω = H² + 2H + 4FE ∈ Z(U(sl₂))`. -/
def casimir {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V)
    (E F H : V → V) (v : V) : V :=
  H (H v) + smul 2 (H v) + smul 4 (F (E v))

/-- Iterated application `T^n v` of an operator `T : V → V`. -/
def opPow {V : Type*} (T : V → V) : ℕ → V → V
  | 0, v => v
  | n + 1, v => T (opPow T n v)

/-- Polynomial evaluation `P(T)(v)` for `P = [a₀, a₁, ..., a_m]` via Horner's rule. -/
def polyEvalOp {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V) :
    List K → (V → V) → V → V
  | [], _, _ => 0
  | a :: rest, T, v => smul a v + T (polyEvalOp smul rest T v)

/-- Zero vector in the universal Verma module `M_univ = ⊕_{n ≥ 0} K[t] v_n`. -/
def univZero {K : Type*} [Field K] : ℕ → ℕ → K := fun _ _ => 0

/-- Componentwise addition on `M_univ`. -/
def univAdd {K : Type*} [Field K] (u v : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => u n k + v n k

/-- Componentwise scalar multiplication on `M_univ`. -/
def univSmul {K : Type*} [Field K] (a : K) (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => a * u n k

/-- Finite-support predicate defining the direct sum `M_univ = ⊕_{n ≥ 0} K[t] v_n`. -/
def IsUnivElem {K : Type*} [Field K] (u : ℕ → ℕ → K) : Prop :=
  (∃ N, ∀ n, N ≤ n → ∀ k, u n k = 0) ∧ (∀ n, ∃ d, ∀ k, d ≤ k → u n k = 0)

/-- Highest-weight generator `v₀ ∈ M_univ`. -/
def univV0 {K : Type*} [Field K] : ℕ → ℕ → K :=
  fun n k => if n = 0 ∧ k = 0 then 1 else 0

/-- Multiplication by the polynomial indeterminate `t` on `K[t]`. -/
def polyMulT {K : Type*} [Field K] (p : ℕ → K) : ℕ → K :=
  fun k => if k = 0 then 0 else p (k - 1)

/-- Action of `H` on `M_univ`: `H · (p(t) v_n) = (t - 2n) p(t) v_n`. -/
def univH {K : Type*} [Field K] (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => polyMulT (u n) k - (2 * (n : K)) * u n k

/-- Action of `F` on `M_univ`: `F · (p(t) v_n) = p(t) v_{n+1}`. -/
def univF {K : Type*} [Field K] (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => if n = 0 then 0 else u (n - 1) k

/-- Action of `E` on `M_univ`: `E · (p(t) v_{n+1}) = (n + 1)(t - n) p(t) v_n`, `E · v₀ = 0`. -/
def univE {K : Type*} [Field K] (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => ((n + 1 : ℕ) : K) * (polyMulT (u (n + 1)) k - (n : K) * u (n + 1) k)

/-- Casimir operator `Ω = H² + 2H + 4FE` on `M_univ`. -/
def univCasimir {K : Type*} [Field K] (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => univH (univH u) n k + (2 : K) * univH u n k + (4 : K) * univF (univE u) n k

/-- Polynomial evaluation `P(Ω)(u)` on `M_univ`. -/
def univPolyEval {K : Type*} [Field K] : List K → (ℕ → ℕ → K) → ℕ → ℕ → K
  | [], _ => univZero
  | a :: rest, u => univAdd (univSmul a u) (univCasimir (univPolyEval rest u))

/-- Polynomial convolution `q(t) · u` on `M_univ`. -/
def univPolyMul {K : Type*} [Field K] (q : ℕ → K) (u : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun n k => finSum (n := k + 1) (fun i => q i.val * u n (k - i.val))

/--
Lie algebra representations outside of generalized central characters (MO-458630):
(1) Centrality of the Casimir element: in every `sl₂(K)`-representation `V`, `Ω = H² + 2H + 4FE`
    is `K`-linear and commutes with `E`, `F`, and `H`, hence every polynomial `P(Ω)` is an
    `sl₂`-endomorphism.
(2) Generalized central character decomposition (formal neighborhoods of closed points): if `V` is
    annihilated by `(Ω - c₁)^a (Ω - c₂)^b` with `c₁ ≠ c₂`, then `V` decomposes uniquely as a direct
    sum `ker((Ω - c₁)^a) ⊕ ker((Ω - c₂)^b)` of `sl₂`-subrepresentations.
(3) Indecomposable representation over the 1-dimensional positive-dimension fiber `Spec Z(sl₂) = 𝔸¹`:
    over any characteristic-0 field `K`, the universal Verma module `M_univ = ⊕_{n ≥ 0} K[t] v_n`
    (a) is a genuine `sl₂(K)`-representation preserving `IsUnivElem`;
    (b) has Casimir action `(Ω · u)_n = (t² + 2t) u_n`, so no nonzero polynomial `P(Ω)` annihilates
        `v₀` (its center action factors only through the zero ideal `(0) ⊂ K[Ω]`, i.e. the generic
        1-dimensional fiber, with zero generalized central-character vectors);
    (c) has endomorphism ring `End_{sl₂}(M_univ) ≅ K[t]` (every `sl₂`-endomorphism `Φ` is scalar
        multiplication `univPolyMul q` by a polynomial `q ∈ K[t]`), and consequently every
        idempotent `sl₂`-endomorphism satisfies `Φ = 0` or `Φ = id` on `M_univ`, proving that
        `M_univ` is strictly indecomposable.
-/
theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] (smul : K → V → V),
      IsVectorSpace smul →
      ∀ (E F H : V → V), IsSl2Rep smul E F H →
        let Ω := casimir smul E F H
        IsLinear smul Ω ∧
        (∀ v, Ω (E v) = E (Ω v)) ∧
        (∀ v, Ω (F v) = F (Ω v)) ∧
        (∀ v, Ω (H v) = H (Ω v)) ∧
        (∀ P, IsLinear smul (polyEvalOp smul P Ω) ∧
          (∀ v, polyEvalOp smul P Ω (E v) = E (polyEvalOp smul P Ω v)) ∧
          (∀ v, polyEvalOp smul P Ω (F v) = F (polyEvalOp smul P Ω v)) ∧
          (∀ v, polyEvalOp smul P Ω (H v) = H (polyEvalOp smul P Ω v)))) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] (smul : K → V → V),
      IsVectorSpace smul →
      ∀ (E F H : V → V), IsSl2Rep smul E F H →
      ∀ (c₁ c₂ : K), c₁ ≠ c₂ → ∀ (a b : ℕ),
        let T₁ := fun v => casimir smul E F H v - smul c₁ v
        let T₂ := fun v => casimir smul E F H v - smul c₂ v
        (∀ v, opPow T₁ a (opPow T₂ b v) = 0) →
        (∀ v, opPow T₁ a v = 0 →
          opPow T₁ a (E v) = 0 ∧ opPow T₁ a (F v) = 0 ∧ opPow T₁ a (H v) = 0) ∧
        (∀ v, opPow T₂ b v = 0 →
          opPow T₂ b (E v) = 0 ∧ opPow T₂ b (F v) = 0 ∧ opPow T₂ b (H v) = 0) ∧
        (∀ v, ∃ v₁ v₂, opPow T₁ a v₁ = 0 ∧ opPow T₂ b v₂ = 0 ∧ v = v₁ + v₂ ∧
          ∀ w₁ w₂, opPow T₁ a w₁ = 0 → opPow T₂ b w₂ = 0 → v = w₁ + w₂ →
            w₁ = v₁ ∧ w₂ = v₂)) ∧
    (∀ (K : Type) [Field K], (∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) →
      (IsUnivElem (K := K) univV0 ∧
       (∀ u : ℕ → ℕ → K, IsUnivElem u → IsUnivElem (univE u) ∧ IsUnivElem (univF u) ∧ IsUnivElem (univH u)) ∧
       (∀ (u : ℕ → ℕ → K) n k, univH (univE u) n k - univE (univH u) n k = (2 : K) * univE u n k) ∧
       (∀ (u : ℕ → ℕ → K) n k, univH (univF u) n k - univF (univH u) n k = (-2 : K) * univF u n k) ∧
       (∀ (u : ℕ → ℕ → K) n k, univE (univF u) n k - univF (univE u) n k = univH u n k)) ∧
      ((∀ (u : ℕ → ℕ → K) n k, univCasimir u n k = polyMulT (polyMulT (u n)) k + (2 : K) * polyMulT (u n) k) ∧
       (∀ (P : List K) (hne : P ≠ []), P.getLast hne ≠ 0 →
         univPolyEval P univV0 ≠ univZero)) ∧
      (∀ Φ : (ℕ → ℕ → K) → (ℕ → ℕ → K),
        (∀ u, IsUnivElem u → IsUnivElem (Φ u)) →
        (∀ u v, IsUnivElem u → IsUnivElem v → Φ (univAdd u v) = univAdd (Φ u) (Φ v)) →
        (∀ a u, IsUnivElem u → Φ (univSmul a u) = univSmul a (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univE u) = univE (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univF u) = univF (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univH u) = univH (Φ u)) →
        (∃ q : ℕ → K, (∃ d, ∀ k, d ≤ k → q k = 0) ∧
          ∀ u, IsUnivElem u → Φ u = univPolyMul q u) ∧
        ((∀ u, IsUnivElem u → Φ (Φ u) = Φ u) →
          (∀ u, IsUnivElem u → Φ u = univZero) ∨
          (∀ u, IsUnivElem u → Φ u = u)))) := by
  sorry

end OMA.S_mo_458630

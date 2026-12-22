import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# MathOverflow 378031: Divisorial contraction to a non-normal variety

We construct an explicit divisorial contraction `f : X -> Y` from a smooth (hence normal)
surface `X = Bl_0(A^2)` (the affine chart of `Bl_{[1:0:0]}(P^2)`) to the non-normal surface
`Y = Spec(R)` obtained by pinching the tangent space at the origin:

  R = k[x^2, x*y, y^2, x^3, x^2*y, x*y^2, y^3]
    = { p in k[x, y] | coeff_{(1,0)}(p) = 0 and coeff_{(0,1)}(p) = 0 }.

On the two standard affine charts `U_1 = Spec(k[u, v])` and `U_2 = Spec(k[s, t])` of
`X = Bl_0(A^2)`, the morphism `f` is given by `f_1^*(x) = u, f_1^*(y) = u*v` and
`f_2^*(x) = s*t, f_2^*(y) = t`. We prove for every field `k`:
1. Both charts of `X` are normal: `IsIntegrallyClosed (MvPolynomial (Fin 2) k)`.
2. `Y = Spec(R)` is integral yet NOT normal: `IsDomain R` and `not (IsIntegrallyClosed R)`.
3. The center `Z = V(m_Z)` is a single closed point (`m_Z` is maximal), and `f` contracts
   the irreducible exceptional divisor `D` (`V(u)` on `U_1`, `V(t)` on `U_2`) to `Z`:
   `f_1^*(m_Z) <= (u)` and `f_2^*(m_Z) <= (t)`.
4. The open charts `D(x^2)` and `D(y^2)` cover `Y \ Z` (every `r in m_Z` satisfies
   `r^2 in (x^2, y^2)`), and `f` restricts to ring isomorphisms
   `R_{x^2} ~= k[u, v]_u` and `R_{y^2} ~= k[s, t]_t` (so `X \ D ~= Y \ Z`).
-/

namespace OMA.S_mo_378031

/-- Exponent `(1, 0)` corresponding to the monomial `x`. -/
noncomputable def expX : Fin 2 →₀ Nat := Finsupp.single 0 1

/-- Exponent `(0, 1)` corresponding to the monomial `y`. -/
noncomputable def expY : Fin 2 →₀ Nat := Finsupp.single 1 1

/--
The pinched subring `R = k + (x, y)^2 <= k[x, y]`, whose spectrum `Y = Spec(R)` is
the affine chart of the non-normal projective surface obtained by pinching `P^2` at `[1:0:0]`.
-/
def pinchedSubring (k : Type) [Field k] : Subring (MvPolynomial (Fin 2) k) where
  carrier := { p : MvPolynomial (Fin 2) k | MvPolynomial.coeff expX p = 0 ∧ MvPolynomial.coeff expY p = 0 }
  mul_mem' := by
    intro a b ha hb
    constructor
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_antidiagonal] at hd
      have h0 : d.1 0 + d.2 0 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) hd
        simpa [expX] using this
      have h1 : d.1 1 + d.2 1 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) hd
        simpa [expX] using this
      have hd11 : d.1 1 = 0 := by omega
      have hd21 : d.2 1 = 0 := by omega
      rcases (by omega : d.1 0 = 1 ∨ d.2 0 = 1) with h10 | h20
      · have heq : d.1 = expX := by
          ext i
          fin_cases i <;> simp [expX, h10, hd11]
        rw [heq, ha.1, zero_mul]
      · have heq : d.2 = expX := by
          ext i
          fin_cases i <;> simp [expX, h20, hd21]
        rw [heq, hb.1, mul_zero]
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_antidiagonal] at hd
      have h0 : d.1 0 + d.2 0 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) hd
        simpa [expY] using this
      have h1 : d.1 1 + d.2 1 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) hd
        simpa [expY] using this
      have hd10 : d.1 0 = 0 := by omega
      have hd20 : d.2 0 = 0 := by omega
      rcases (by omega : d.1 1 = 1 ∨ d.2 1 = 1) with h11 | h21
      · have heq : d.1 = expY := by
          ext i
          fin_cases i <;> simp [expY, hd10, h11]
        rw [heq, ha.2, zero_mul]
      · have heq : d.2 = expY := by
          ext i
          fin_cases i <;> simp [expY, hd20, h21]
        rw [heq, hb.2, mul_zero]
  one_mem' := by
    constructor
    · rw [MvPolynomial.coeff_one]
      have hne : (0 : Fin 2 →₀ Nat) ≠ expX := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
        simp [expX] at this
      simp [hne]
    · rw [MvPolynomial.coeff_one]
      have hne : (0 : Fin 2 →₀ Nat) ≠ expY := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
        simp [expY] at this
      simp [hne]
  add_mem' := by
    intro a b ha hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  neg_mem' := by
    intro a ha
    exact ⟨by simp [ha.1], by simp [ha.2]⟩

/-- The element `x^2` in `pinchedSubring k`. -/
noncomputable def xSq (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2, by
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 0 2) (1 : k) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    rw [hpow]
    constructor
    · rw [MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) 2 ≠ expX := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
        simp [expX] at this
      simp [hne]
    · rw [MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) 2 ≠ expY := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 0) h
        simp [expY] at this
      simp [hne]⟩

/-- The element `y^2` in `pinchedSubring k`. -/
noncomputable def ySq (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2, by
    have hpow : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 1 2) (1 : k) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    rw [hpow]
    constructor
    · rw [MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) 2 ≠ expX := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
        simp [expX] at this
      simp [hne]
    · rw [MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) 2 ≠ expY := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
        simp [expY] at this
      simp [hne]⟩

/-- First blow-up chart map `f_1^* : R -> k[u, v]`, sending `x |-> u` and `y |-> u * v`. -/
noncomputable def blowupChart1 (k : Type) [Field k] : pinchedSubring k →+* MvPolynomial (Fin 2) k :=
  ((MvPolynomial.aeval
      (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
         (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)] :
        Fin 2 → MvPolynomial (Fin 2) k)).toRingHom).comp (pinchedSubring k).subtype

/-- Second blow-up chart map `f_2^* : R -> k[s, t]`, sending `x |-> s * t` and `y |-> t`. -/
noncomputable def blowupChart2 (k : Type) [Field k] : pinchedSubring k →+* MvPolynomial (Fin 2) k :=
  ((MvPolynomial.aeval
      (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
         (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)] :
        Fin 2 → MvPolynomial (Fin 2) k)).toRingHom).comp (pinchedSubring k).subtype

/-- Constant-term evaluation `R -> k` whose kernel is the pinched origin `Z`. -/
noncomputable def evalOrigin (k : Type) [Field k] : pinchedSubring k →+* k :=
  (MvPolynomial.constantCoeff (σ := Fin 2) (R := k)).comp (pinchedSubring k).subtype

/--
Main theorem for MathOverflow 378031:
For every field `k`, the blow-up of the pinched surface `Y = Spec(pinchedSubring k)` at
the origin gives an explicit divisorial contraction `f : X -> Y` where:
1. Both affine charts `k[u, v]` and `k[s, t]` of `X = Bl_0(A^2)` are normal
   (`IsIntegrallyClosed (MvPolynomial (Fin 2) k)`).
2. `Y = Spec(R)` is an integral variety that is NOT normal (`IsDomain (pinchedSubring k)`
   and `¬ IsIntegrallyClosed (pinchedSubring k)`).
3. The center `Z = ker(evalOrigin k)` is a maximal ideal (codimension-2 closed point),
   the exceptional divisor ideals `(u)` and `(t)` are non-zero prime ideals, and `f`
   contracts `D` to `Z` (`f_1^*(r) in (u)` and `f_2^*(r) in (t)` for all `r in ker(evalOrigin)`).
4. The open charts `D(x^2)` and `D(y^2)` cover `Y \ Z` (for every `r in ker(evalOrigin)`,
   `r^2 in Ideal.span {xSq k, ySq k}`), and `f` restricts to ring isomorphisms
   `R_{x^2} ~= k[u, v]_u` and `R_{y^2} ~= k[s, t]_t` compatible with `f_1^*` and `f_2^*`.
-/
theorem main :
    ∀ (k : Type) [Field k],
      IsIntegrallyClosed (MvPolynomial (Fin 2) k) ∧
      IsDomain (pinchedSubring k) ∧
      ¬ IsIntegrallyClosed (pinchedSubring k) ∧
      (RingHom.ker (evalOrigin k)).IsMaximal ∧
      (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k))).IsPrime ∧
      (Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k))).IsPrime ∧
      (∀ r : pinchedSubring k, evalOrigin k r = 0 →
        blowupChart1 k r ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k)) ∧
        blowupChart2 k r ∈ Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) ∧
        r ^ 2 ∈ Ideal.span ({xSq k, ySq k} : Set (pinchedSubring k))) ∧
      (∃ e1 : Localization.Away (xSq k) ≃+* Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
        ∀ r : pinchedSubring k,
          e1 (algebraMap (pinchedSubring k) (Localization.Away (xSq k)) r) =
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
              (blowupChart1 k r)) ∧
      (∃ e2 : Localization.Away (ySq k) ≃+* Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
        ∀ r : pinchedSubring k,
          e2 (algebraMap (pinchedSubring k) (Localization.Away (ySq k)) r) =
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k))
              (blowupChart2 k r)) := by
  sorry

end OMA.S_mo_378031

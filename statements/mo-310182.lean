import Mathlib

/-!
# Séminaire Henri Cartan: Eilenberg–Mac Lane spaces

Xing Gu asks whether Cartan’s comparison from H(X) to the integral homology of
K(π,n) is always an isomorphism.
https://mathoverflow.net/questions/310182

Statement credit @evnsnclr.

The question refers to the differential graded algebra described earlier in the
same section. Accordingly, r and summand specify the chosen finite direct sum
of cyclic groups from the opening paragraph of §5 on page 11-08. Each summand is
infinite cyclic or has order p^e for a prime p and positive e, as in items (i)–(iv).
The range n ≥ 1 comes from the opening of §4 on page 11-05. The words and the
signed elementary differentials come from §§2 and 4, including equations (9)
and (10). For p = 2, page 11-06 directs the reader to use the admissible words of
Exposé 9 just as for the odd primes. In item (iv), the index i labels the
order-p element p^(e−1)uᵢ of its cyclic summand.
https://www.numdam.org/article/SHC_1954-1955__7_1_A11_0.pdf
https://www.numdam.org/article/SHC_1954-1955__7_1_A9_0.pdf

The chain basis consists of monomials, with exterior exponents at odd degrees
and divided-power exponents at even degrees. Factors are ordered by their
natural-number encodings to fix the signs in the tensor differential. The empty
set of active primes indexes X₀, the singleton {p} indexes X₀ ⊗ X′ₚ, and the
other nonempty sets index the mixed tensor summands of §5.

The question grants surjectivity and the kernel description from Theorem 1 on
page 11-09. In each degree, the first isomorphism theorem identifies Cartan’s
target with the quotient by that kernel, taking Cartan’s f to the quotient
map. The kernel is the sum of the homologies of the mixed summands and the
q-primary subgroups of H(X₀ ⊗ X′ₚ) for q ≠ p. This gives a presentation of
the comparison on the underlying graded abelian groups. Degreewise bijectivity
is equivalent to isomorphism because Cartan’s f is a graded algebra homomorphism.

Controls run: for π = ℤ/3 and n = 2, the boundary matrices in degrees 2 and 4
have Smith invariants 3 and 6. The corresponding quotients have orders 3
and 3. In degree 4, the kernel has order 2, as in the asker’s final comment.
For π = ℤ/2 and n = 2 the analogous invariants and quotient orders are both
2 and 4. For π = ℤ/3 and n = 1 they are both 3 in degrees 1 and 3.
https://mathoverflow.net/questions/310182#comment773212_310182

Not stated here: the conditional request for a historical explanation and the
conditional request for an example. The universal isomorphism question is the
central claim.
-/

namespace OMA.S_mo_310182

inductive Letter
  | sigma | gamma | phi
  deriving DecidableEq, Encodable

def height (word : List Letter) : ℕ :=
  (word.filter (· != .gamma)).length

def degree (p : ℕ) : List Letter → ℕ
  | [] => 0
  | .sigma :: tail => degree p tail + 1
  | .gamma :: tail => p * degree p tail
  | .phi :: tail => p * degree p tail + 2

def admissibleTail : List Letter → Prop
  | [] => True
  | letter :: tail =>
      (letter ≠ .sigma → (tail.count .sigma) % 2 = 0) ∧ admissibleTail tail

/-- A summand of the chosen cyclic decomposition of the coefficient group. -/
inductive CyclicSummand
  | infinite
  | primary (p exponent : ℕ)

inductive Factor
  | free (i : ℕ)
  | torsion (i : ℕ)
  | word (i p suspensions : ℕ) (tail : List Letter)
  deriving DecidableEq, Encodable

def summandPrime : CyclicSummand → Option ℕ
  | .infinite => none
  | .primary p _ => some p

def admissibleFactor {r : ℕ} (summand : Fin r → CyclicSummand) (n : ℕ) :
    Factor → Prop
  | .free i =>
      ∃ hi : i < r, summand ⟨i, hi⟩ = .infinite
  | .torsion i =>
      ∃ (hi : i < r) (p e : ℕ), summand ⟨i, hi⟩ = .primary p e
  | .word i p k tail =>
      ∃ hi : i < r,
        p.Prime ∧
        height tail + k + 1 = n ∧
        degree p tail % 2 = 0 ∧
        admissibleTail tail ∧
        n + 1 < degree p (List.replicate k .sigma ++ .phi :: tail) ∧
        ((tail.getLast? = some .sigma ∧
          (summandPrime (summand ⟨i, hi⟩) = none ∨
           summandPrime (summand ⟨i, hi⟩) = some p)) ∨
         (tail.getLast? = some .phi ∧
          summandPrime (summand ⟨i, hi⟩) = some p))

def lowerDegree (n : ℕ) : Factor → ℕ
  | .free _ | .torsion _ => n
  | .word _ p k tail => degree p (List.replicate k .sigma ++ .phi :: tail) - 1

def factorPrime {r : ℕ} (summand : Fin r → CyclicSummand) : Factor → Option ℕ
  | .free _ => none
  | .torsion i => if hi : i < r then summandPrime (summand ⟨i, hi⟩) else none
  | .word _ p _ _ => some p

def differentialScalar {r : ℕ} (summand : Fin r → CyclicSummand) (n : ℕ) :
    Factor → ℤ
  | .free _ => 0
  | .torsion i =>
      if hi : i < r then
        match summand ⟨i, hi⟩ with
        | .infinite => 0
        | .primary p e => (-1) ^ (n - 1) * (p : ℤ) ^ e
      else 0
  | .word _ p k _ => (-1) ^ k * p

/-- The two exponent vectors of a monomial record the lower and upper generators. -/
abbrev Exponents := Factor →₀ ℕ

def monomialDegree (n : ℕ) (powers : Exponents × Exponents) : ℕ :=
  powers.1.sum (fun a j => j * lowerDegree n a) +
  powers.2.sum (fun a j => j * (lowerDegree n a + 1))

def validMonomial {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ)
    (powers : Exponents × Exponents) : Prop :=
  monomialDegree n powers = d ∧
  (∀ a ∈ powers.1.support ∪ powers.2.support, admissibleFactor summand n a) ∧
  (∀ a, lowerDegree n a % 2 = 1 → powers.1 a ≤ 1) ∧
  (∀ a, lowerDegree n a % 2 = 0 → powers.2 a ≤ 1) ∧
  (∀ i, powers.2 (.free i) = 0)

abbrev Monomial {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :=
  {powers // validMonomial summand n d powers}

abbrev Chains {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :=
  Monomial summand n d →₀ ℤ

def precedingDegree (n : ℕ) (powers : Exponents × Exponents) (a : Factor) : ℕ :=
  powers.1.sum (fun b j => if Encodable.encode b < Encodable.encode a then
    j * lowerDegree n b else 0) +
  powers.2.sum (fun b j => if Encodable.encode b < Encodable.encode a then
    j * (lowerDegree n b + 1) else 0)

noncomputable def differential {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :
    Chains summand n (d + 1) →ₗ[ℤ] Chains summand n d := by
  classical
  refine Finsupp.lift _ ℤ _ (fun m => ?_)
  exact ∑ a ∈ m.val.2.support,
    let powers := (m.val.1 + Finsupp.single a 1, m.val.2.update a (m.val.2 a - 1))
    if h : validMonomial summand n d powers then
      let xDegree := lowerDegree n a
      let sign := (-1 : ℤ) ^ (precedingDegree n m.val a + m.val.1 a * xDegree)
      let multiplicity := if xDegree % 2 = 0 then (m.val.1 a : ℤ) + 1 else 1
      Finsupp.single ⟨powers, h⟩ (sign * differentialScalar summand n a * multiplicity)
    else 0

noncomputable def cycles {r : ℕ} (summand : Fin r → CyclicSummand) (n : ℕ) :
    (d : ℕ) → Submodule ℤ (Chains summand n d)
  | 0 => ⊤
  | d + 1 => LinearMap.ker (differential summand n d)

noncomputable def boundaries {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :
    Submodule ℤ (cycles summand n d) :=
  (LinearMap.range (differential summand n d)).comap (cycles summand n d).subtype

abbrev Homology {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :=
  (cycles summand n d) ⧸ boundaries summand n d

noncomputable def monomialPrimes {r n d : ℕ} {summand : Fin r → CyclicSummand}
    (m : Monomial summand n d) : Finset ℕ := by
  classical
  exact (((m.val.1.support ∪ m.val.2.support).image (factorPrime summand)).erase none).image
    (fun p => p.getD 0)

noncomputable def homologySummand {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ)
    (primes : Finset ℕ) : Submodule ℤ (Homology summand n d) :=
  let chains := Submodule.span ℤ {c : Chains summand n d |
    ∃ m : Monomial summand n d, monomialPrimes m = primes ∧ c = Finsupp.single m 1}
  (chains.comap (cycles summand n d).subtype).map (boundaries summand n d).mkQ

def primaryComponent (A : Type*) [AddCommGroup A] (q : ℕ) : Submodule ℤ A where
  carrier := {x | ∃ k : ℕ, (q ^ k : ℕ) • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have hx : (q ^ (k + l) : ℕ) • x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hk, smul_zero]
    have hy : (q ^ (k + l) : ℕ) • y = 0 := by
      rw [pow_add, mul_smul, hl, smul_zero]
    rw [smul_add, hx, hy, add_zero]
  smul_mem' := by
    rintro a x ⟨k, hk⟩
    exact ⟨k, by rw [smul_comm, hk, smul_zero]⟩

/-- The kernel specified by Cartan’s Theorem 1 in degree d. -/
noncomputable def comparisonKernel {r : ℕ} (summand : Fin r → CyclicSummand)
    (n d : ℕ) : Submodule ℤ (Homology summand n d) :=
  (⨆ s : {s : Finset ℕ // 2 ≤ s.card}, homologySummand summand n d s.val) ⊔
    ⨆ (p : {p : ℕ // p.Prime}) (q : {q : ℕ // q.Prime ∧ q ≠ p.val}),
      homologySummand summand n d {p.val} ⊓ primaryComponent (Homology summand n d) q.val

/-- Cartan’s comparison in the quotient presentation of its target. -/
noncomputable def comparison {r : ℕ} (summand : Fin r → CyclicSummand) (n d : ℕ) :
    Homology summand n d →ₗ[ℤ] (Homology summand n d ⧸ comparisonKernel summand n d) :=
  (comparisonKernel summand n d).mkQ

theorem main :
    ∀ (r : ℕ) (summand : Fin r → CyclicSummand),
      (∀ i p e, summand i = .primary p e → p.Prime ∧ 1 ≤ e) →
      ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ), Function.Bijective (comparison summand n d) := by
  sorry

end OMA.S_mo_310182

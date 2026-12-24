import Mathlib

/-!
# Primitive necklaces and Frobenius lifts in Koszul duality

Source https://mathoverflow.net/questions/403924
Credit: @asieke

An example answering the specific question about Frobenius lifts.
Take the quadratic monomial algebra of words in a finite alphabet I,
with ij killed when A i j is false. The dual kills the complementary
pairs (orthogonal relations in the word basis). See Almousa, Reiner and
Sundaram, doi:10.5802/art.23, Example 2.9. For related digraph and matrix
formulas see Revisiting the Rédei-Berge Symmetric Functions via Matrix
Algebra, Electron. J. Combin. 32(4), P4.43.

In each word of positive length n, basis vectors of the Koszul complex
are cuts with a surviving prefix and a dual surviving suffix. Moving
the first letter of the suffix across the cut has coefficient 1 if the
result is allowed and 0 otherwise. The first assertion exhibits these
complexes as zero or a single isomorphism in adjacent degrees.

Keep the multidegrees in the character ring ℤ[Xᵢ]. Let H(t) be the Hilbert
series. Its degree n+1 term lists all walks of n steps, using a free
closing link in the transfer matrix. Let P_d and Q_d count primitive
length d necklaces of the graph and its dual, without a marked start.
Each letter i has weight Xᵢ. In this example tH'(t)/H(t) has coefficients
  ∑_{d ∣ n} d ψ_{n/d}(P_d − (−1)^n Q_d)
where ψ are the Adams operations of the split lambda ring. Thus the dual
sign depends on the length after repetition. To recover the integral
plethystic logarithm one needs an extra Frobenius lift precisely in
degrees 2 mod 4. Its coefficients L_d are given below. The theorem verifies
the lifting and composition laws and the full Newton recurrence over ℤ.
-/

namespace OMA.S_mo_403924

open Function Finset
open scoped Classical

variable {I : Type}

abbrev Rules (I : Type) := I → I → Bool
abbrev CharRing (I : Type) := MvPolynomial I ℤ

def dual (A : Rules I) : Rules I := fun i j => !(A i j)

def Cut (A : Rules I) (w : ℕ → I) (n k : ℕ) : Prop :=
  k ≤ n ∧
  (∀ i, i + 1 < k → A (w i) (w (i+1)) = true) ∧
  (∀ i, k ≤ i → i + 1 < n → dual A (w i) (w (i+1)) = true)

noncomputable def ψ (r : ℕ) : CharRing I →ₐ[ℤ] CharRing I :=
  MvPolynomial.aeval (fun i => (MvPolynomial.X i : CharRing I) ^ r)

noncomputable def reduce (p : ℕ) : CharRing I →+* MvPolynomial I (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p))

noncomputable def links (A : Rules I) : Matrix I I (CharRing I) :=
  Matrix.of fun i j => if A i j then MvPolynomial.X i else 0

noncomputable def freeLink (I : Type) : Matrix I I (CharRing I) :=
  Matrix.of fun i _ => MvPolynomial.X i

def shift (w : ℕ → I) : ℕ → I := fun i => w (i+1)

def orbit (w : ℕ → I) : Set (ℕ → I) := Set.range fun t : ℕ => shift^[t] w

noncomputable def reprWord (w : ℕ → I) : ℕ → I :=
  Classical.choose (show (orbit w).Nonempty from ⟨w, 0, rfl⟩)

def repeatWord {n : ℕ} (hn : 0 < n) (f : Fin n → I) : ℕ → I :=
  fun i => f ⟨i % n, Nat.mod_lt i hn⟩

noncomputable def wt (A : Rules I) (n : ℕ) (w : ℕ → I) : CharRing I :=
  ∏ i ∈ range n, links A (w i) (w (i+1))

variable [Fintype I]

noncomputable def words (I : Type) [Fintype I] (n : ℕ) : Finset (ℕ → I) :=
  if hn : 0 < n then univ.image (@repeatWord I n hn) else ∅

noncomputable def necklaces (A : Rules I) (d : ℕ) : CharRing I :=
  ∑ w ∈ words I d with minimalPeriod shift w = d ∧ reprWord w = w, wt A d w

noncomputable def logCoeff (A : Rules I) (d : ℕ) : CharRing I :=
  necklaces A d - (-1)^d * necklaces (dual A) d -
    if d % 4 = 2 then ψ 2 (necklaces (dual A) (d / 2)) else 0

noncomputable def ghost (A : Rules I) (n : ℕ) : CharRing I :=
  ∑ d ∈ n.divisors, (d : CharRing I) * ψ (n / d) (logCoeff A d)

variable [DecidableEq I]

noncomputable def hilb (A : Rules I) : ℕ → CharRing I
  | 0 => 1
  | n+1 => Matrix.trace (freeLink I * links A ^ n)

theorem main :
    (∀ (I : Type) (A : Rules I) (w : ℕ → I) (n : ℕ), 0 < n →
      (∀ k, ¬ Cut A w n k) ∨ (∃ b, ∀ k, Cut A w n k ↔ k = b ∨ k = b+1)) ∧
    (∀ (I : Type) (x : CharRing I),
      (∀ a b, ψ a (ψ b x) = ψ (a*b) x) ∧
      (∀ p : ℕ, p.Prime → reduce p (ψ p x) = (reduce p x)^p)) ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Rules I) (n : ℕ),
      (ghost A (n+1) =
        ∑ d ∈ (n+1).divisors, (d : CharRing I) *
          ψ ((n+1) / d) (necklaces A d - (-1)^(n+1) * necklaces (dual A) d)) ∧
      (((n+1 : ℕ) : CharRing I) * hilb A (n+1) =
        ∑ k ∈ range (n+1), ghost A (k+1) * hilb A (n-k)) := by
  sorry

end OMA.S_mo_403924

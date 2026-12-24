import Mathlib

/-!
# Birational geometry of blowups via Weyl chamber decompositions and actions on curves

Source: https://arxiv.org/abs/2410.18008
Credit: @pankajarm

What is stated: the three-case computation in the proof of the Proposition labelled
proposition curve orbit (Section Weyl r-planes) of the paper. On X = X^n_{n+3}, the blow-up of
P^n at s = n+3 points, a 1-cycle class c = δ h - Σ μ_i e_i is recorded as the pair (δ, μ).
The standard Cremona transformation Cr_Γ, for Γ ⊆ {1,...,n+3} with |Γ| = n+1, acts by
formula (Cremona curves): Cr_Γ(c) = (δ - (n-1) a) h - Σ_{i ∈ Γ} (μ_i - a) e_i - Σ_{i ∉ Γ} μ_i e_i
with a = Σ_{i ∈ Γ} μ_i - δ. The classes of Lemma who-sweeps-what are
c_{I,t} = (|I| + (n+1) t - 1) h - Σ_{i ∈ I} (t+1) e_i - Σ_{i ∉ I} t e_i.
Writing S = Γ ∪ {i,j} (so {i,j} is the complement of Γ), the paper shows:
Case 1: if I ⊆ Γ then Cr_Γ(c_{I,t}) = c_{J,t-1} with J = I ∪ {i,j};
Case 2: if the complement of I is contained in Γ then Cr_Γ(c_{I,t}) = c_{J,t+1} with J = I minus {i,j};
Case 3: if Γ contains neither I nor its complement then Cr_Γ(c_{I,t}) = c_{I,t}.
Reading choices: points are indexed by Fin (n+3); classes have integer coefficients; the
formulas are stated for every integer t and every index set I (the paper uses them for the
ranges 0 ≤ t ≤ n/2, |I| ≤ n - 2t, where they are special cases); n - 1 is integer subtraction.
Asks left out: the effectivity and orbit conclusions of the Proposition, which rest on geometry.
How it is settled: proved in the proof file by direct computation of a = 1, -1, 0 in the three cases.
-/

namespace OMA.S_arxiv_2410_18008

/-- Standard Cremona transformation Cr_Γ on curve classes (δ, μ) of X^n_{n+3}. -/
def cremona (n : ℕ) (Γ : Finset (Fin (n + 3))) (c : ℤ × (Fin (n + 3) → ℤ)) :
    ℤ × (Fin (n + 3) → ℤ) :=
  (c.1 - ((n : ℤ) - 1) * ((∑ i ∈ Γ, c.2 i) - c.1),
    fun i => if i ∈ Γ then c.2 i - ((∑ k ∈ Γ, c.2 k) - c.1) else c.2 i)

/-- The curve class c_{I,t} = (|I| + (n+1) t - 1) h - Σ_{i ∈ I} (t+1) e_i - Σ_{i ∉ I} t e_i. -/
def cls (n : ℕ) (I : Finset (Fin (n + 3))) (t : ℤ) : ℤ × (Fin (n + 3) → ℤ) :=
  ((I.card : ℤ) + ((n : ℤ) + 1) * t - 1, fun i => if i ∈ I then t + 1 else t)

theorem main : ∀ (n : ℕ) (I Γ : Finset (Fin (n + 3))) (t : ℤ), Γ.card = n + 1 →
    (I ⊆ Γ → cremona n Γ (cls n I t) = cls n (I ∪ Γᶜ) (t - 1)) ∧
    (Iᶜ ⊆ Γ → cremona n Γ (cls n I t) = cls n (I \ Γᶜ) (t + 1)) ∧
    (¬ I ⊆ Γ → ¬ Iᶜ ⊆ Γ → cremona n Γ (cls n I t) = cls n I t) := by
  sorry

end OMA.S_arxiv_2410_18008

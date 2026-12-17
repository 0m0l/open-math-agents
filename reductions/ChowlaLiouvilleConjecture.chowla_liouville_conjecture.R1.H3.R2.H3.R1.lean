import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2

-- Credit: @Oceanswave

/-!
# Primitive-Shift GCD Factorization & Canonical-Residue Reduction for Liouville Correlations

`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H3` asks that for every even
`k`, every strictly increasing tuple of positive shifts `g : Fin k → ℕ`, and every `ε > 0`,
there exists a modulus `q > 0` such that the Cesàro Liouville correlations with dilated shifts
`a * g` and `b * g` differ by at most `ε` whenever `1 ≤ a, b ≤ R`, `a ≡ b [MOD q]`, and `N`
is sufficiently large.

This reduction performs three simplifications:
1. Discharges the vacuous case `k = 0`, leaving even `k ≥ 2`.
2. Divides out `d := Finset.univ.gcd g`, reducing to **primitive** shift tuples
   (`Finset.univ.gcd g = 1`) by absorbing `d` into the dilation factor (`a * g i = (a * d) * g' i`).
3. Eliminates the second dilation variable `b` and pairwise congruence `a ≡ b [MOD q]` via the
   triangle inequality around the canonical positive residue representative `(a - 1) % q + 1`.

* `H1`: Primitive-shift GCD factorization for strictly increasing positive tuples `g : Fin k → ℕ`
  together with congruence invariance of the canonical positive residue `(a * d - 1) % q + 1`.
* `H2`: Single-dilation oscillation to the canonical positive residue representative for
  primitive even-length shift tuples with `2 ≤ k`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H3_R1

/-- Primitive-shift GCD factorization for nonempty strictly increasing positive tuples and
congruence invariance of the canonical positive residue `(a * d - 1) % q + 1`. -/
def H1 : Prop :=
  (∀ (k : ℕ) (g : Fin k → ℕ), 0 < k → StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∃ (d : ℕ) (g' : Fin k → ℕ),
      0 < d ∧ StrictMono g' ∧ (∀ i : Fin k, 0 < g' i) ∧
      Finset.univ.gcd g' = 1 ∧ ∀ i : Fin k, g i = d * g' i) ∧
  (∀ (q d a b : ℕ), 0 < q → 0 < d → 1 ≤ a → 1 ≤ b → a ≡ b [MOD q] →
    (a * d - 1) % q + 1 = (b * d - 1) % q + 1)

/-- Single-dilation structure for primitive even-length (`2 ≤ k`) shift tuples: every bounded
dilation `a` has correlation within `ε` of its canonical positive residue `(a - 1) % q + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    Finset.univ.gcd g = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 0 < q ∧ ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N a : ℕ, N₀ ≤ N →
      1 ≤ a → a ≤ R →
      let r := (a - 1) % q + 1
      |(∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * g i) : ℝ)) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + r * g i) : ℝ)) / (N : ℝ)| ≤ ε

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2.H3 := by
  intro ⟨hfact, hmod⟩ h2 k hk g hmono hpos ε hε
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, by decide, fun _ => ⟨0, fun N _ _ _ _ _ _ _ _ => ?_⟩⟩
    simp only [Fin.prod_univ_zero, sub_self, abs_zero]
    exact hε.le
  · have hk2 : 2 ≤ k := by
      obtain ⟨m, hm⟩ := hk
      omega
    obtain ⟨d, g', hd, hmono', hpos', hgcd', hg_eq⟩ := hfact k g (by omega) hmono hpos
    obtain ⟨q, hq, hosc⟩ := h2 k hk2 hk g' hmono' hpos' hgcd' (ε / 2) (by linarith)
    refine ⟨q, hq, fun R => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hosc (R * d)
    refine ⟨N₀, fun N a b hN ha haR hb hbR hab => ?_⟩
    have ha1 : 1 ≤ a * d := Nat.mul_pos ha hd
    have hb1 : 1 ≤ b * d := Nat.mul_pos hb hd
    have haR' : a * d ≤ R * d := Nat.mul_le_mul_right d haR
    have hbR' : b * d ≤ R * d := Nat.mul_le_mul_right d hbR
    have hr_eq : (a * d - 1) % q + 1 = (b * d - 1) % q + 1 :=
      hmod q d a b hq hd ha hb hab
    have hA := hN₀ N (a * d) hN ha1 haR'
    have hB := hN₀ N (b * d) hN hb1 hbR'
    dsimp only at hA hB
    rw [← hr_eq] at hB
    have hsum_eq : ∀ c : ℕ,
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) =
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + (c * d) * g' i) : ℝ)) := by
      intro c
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hg_eq i, mul_assoc]
    rw [hsum_eq a, hsum_eq b]
    have htri := abs_sub_le
      ((∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + (a * d) * g' i) : ℝ)) / (N : ℝ))
      ((∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + ((a * d - 1) % q + 1) * g' i) : ℝ)) /
        (N : ℝ))
      ((∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + (b * d) * g' i) : ℝ)) / (N : ℝ))
    rw [abs_sub_comm
      ((∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + ((a * d - 1) % q + 1) * g' i) : ℝ)) /
        (N : ℝ))] at htri
    linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H3_R1

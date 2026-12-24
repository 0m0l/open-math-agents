import OMAStatements.S_arxiv_2106_14953
import Mathlib

/-!
# Powerfree sums of proper divisors

The target is the density-one conjecture of Pollack and Singha Roy,
https://arxiv.org/abs/2106.14953. This file completes the conditional Lean
development of Joaquín Paz Marchese, *Powerfree sums of proper divisors:
the squarefree and cubefree cases*, https://hexagonmath.org/2612.03049v1
(manuscript). The density estimate comes from the area argument there.

Sources and changes in this file

* The PowerfreeAliquot sections are combined from
  https://github.com/Pollodumas/powerfree-aliquot at
  a87eb0f926741f82b9296735865aa86083dc6130 (Apache-2.0, see LICENSE).
  The author credits GPT-6.3 Astra for the proof and Claude Fable 5.2
  for the Lean formalization. Imports and file boundaries are adapted
  and comments condensed.
* The uniform sieve estimate is adapted from Paul Pollack's
  https://github.com/twonth/amicable-numbers-lean at
  cf43f38c7e1ba46c7825a5d2a2f0ebe85865089c, formalized by ChatGPT Astra.
  Includes Arend Mellendijk's PrimeNumberTheoremAnd sieve code and the
  modification in SieveSupport to restrict to the sieving primes.
  Copyright (c) 2023 Arend Mellendijk. All rights reserved.
  Released under Apache 2.0 as described in LICENSE.
  The port below combines modules, expands local notation, removes
  unnecessary options and attributes, and adjusts proofs for Lean 4.33.1.
* The final sections discharge both hypotheses. The reciprocal-prime
  divergence follows from the pole estimate by dominated convergence.
  The sieve bound is converted to base-two integer logarithms.
  Finally we pass from the exception estimate to the requested limit.

MIT License

Copyright (c) 2026 Paul Pollack

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
-- Basic
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem sigma_one_eq_s_add (n : ℕ) : σ 1 n = s n + n := by
  rw [sigma_one_apply, s]
  exact Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem s_le_sigma_one (n : ℕ) : s n ≤ σ 1 n := by
  rw [sigma_one_eq_s_add]; exact Nat.le_add_right _ _

@[simp] theorem s_one : s 1 = 0 := by simp [s]

theorem s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  simp [s, hp.properDivisors]

theorem s_pos {n : ℕ} (hn : 1 < n) : 0 < s n := by
  have h1 : (1 : ℕ) ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hn
  have : (1 : ℕ) ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
  exact this

theorem sigma_one_prime_mul {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) :
    σ 1 (p * a) = (p + 1) * σ 1 a := by
  have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).2 h
  have hp1 : σ 1 p = p + 1 := by
    rw [sigma_one_eq_s_add, s_prime hp, Nat.add_comm]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hp1]

theorem s_mul_of_coprime {A B : ℕ} (h : A.Coprime B) :
    s (A * B) = A * s B + s A * σ 1 B := by
  have hAB := sigma_one_eq_s_add (A * B)
  have hA := sigma_one_eq_s_add A
  have hB := sigma_one_eq_s_add B
  have hm : σ 1 (A * B) = σ 1 A * σ 1 B := isMultiplicative_sigma.map_mul_of_coprime h
  have key : s (A * B) + A * B = A * s B + s A * σ 1 B + A * B := by
    rw [← hAB, hm, hA, hB]; ring
  exact Nat.add_right_cancel key

theorem det_dvd_of_dvd {a₁ s₁ a₂ s₂ x y D : ℤ}
    (h₁ : D ∣ a₁ * x + s₁ * y) (h₂ : D ∣ a₂ * x + s₂ * y)
    (hy : IsCoprime y D) : D ∣ a₁ * s₂ - a₂ * s₁ := by
  have h : D ∣ y * (a₁ * s₂ - a₂ * s₁) := by
    have e : y * (a₁ * s₂ - a₂ * s₁) = a₁ * (a₂ * x + s₂ * y) - a₂ * (a₁ * x + s₁ * y) := by
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left h₂ _) (Dvd.dvd.mul_left h₁ _)
  exact hy.symm.dvd_of_dvd_mul_left h

end PowerfreeAliquot
end

section
-- Statements
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

def IsPowerFree (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

theorem isPowerFree_two_iff (n : ℕ) : IsPowerFree 2 n ↔ Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    exact h p hp (by rw [pow_two]; exact hd)
  · intro h p hp hd
    exact h p hp (by rw [← pow_two]; exact hd)

def powerfulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

open scoped Classical in

noncomputable def mainExceptions (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => powerfulPart (s n) ≠ powerfulPart n)

open scoped Classical in

noncomputable def conjectureExceptions (k N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ¬ (IsPowerFree k n ↔ IsPowerFree k (s n)))

open scoped Classical in

noncomputable def tailSet (K N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∃ r : ℕ, r.Prime ∧ K < r ∧ r ^ 2 ∣ s n)

theorem mem_mainExceptions {N n : ℕ} :
    n ∈ mainExceptions N ↔ (1 ≤ n ∧ n ≤ N) ∧ powerfulPart (s n) ≠ powerfulPart n := by
  simp [mainExceptions]

theorem mem_conjectureExceptions {k N n : ℕ} :
    n ∈ conjectureExceptions k N ↔
      (1 ≤ n ∧ n ≤ N) ∧ ¬ (IsPowerFree k n ↔ IsPowerFree k (s n)) := by
  simp [conjectureExceptions]

theorem mem_tailSet {K N n : ℕ} :
    n ∈ tailSet K N ↔ (1 ≤ n ∧ n ≤ N) ∧ ∃ r : ℕ, r.Prime ∧ K < r ∧ r ^ 2 ∣ s n := by
  simp [tailSet]

def MainTheorem : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M * (mainExceptions N).card ≤ N

def PollackSinghaRoyConjecture (k : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M * (conjectureExceptions k N).card ≤ N

def TailEstimate : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, 2 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    K * (tailSet K N).card ^ 3 ≤ C * N ^ 3

end PowerfreeAliquot
end

section
-- SelectionFinset
open Finset

namespace PowerfreeAliquot

theorem exists_selection_finset (P : Finset ℕ) (a b : ℚ)
    (hP : ∀ p ∈ P, 2 ≤ p) (ha : 1 ≤ a) (hne : P.Nonempty)
    (hmass : ∀ q ∈ P, a < ∏ p ∈ P.erase q, (p : ℚ))
    (hgap : ∀ q ∈ P, ∀ t ∈ P, t < q →
      ¬ (a * q < b * ∏ p ∈ P.filter (fun p => t ≤ p ∧ p < q), (p : ℚ) ∧
         a * ∏ p ∈ P.filter (fun p => t ≤ p ∧ p < q), (p : ℚ) < b * q)) :
    ∃ J, J ⊆ P ∧ ∃ l ∈ J, (∀ p ∈ J, l ≤ p) ∧ b < ∏ p ∈ J, (p : ℚ) ∧
      ∏ p ∈ J.erase l, (p : ℚ) ≤ a := by
  classical
  have hapos : (0 : ℚ) < a := lt_of_lt_of_le zero_lt_one ha
  have hpos : ∀ p ∈ P, (0 : ℚ) < (p : ℚ) := fun p hp => by
    have := hP p hp
    exact_mod_cast (by omega : 0 < p)
  have hprodpos : ∀ S : Finset ℕ, S ⊆ P → (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := fun S hS =>
    Finset.prod_pos (fun p hp => hpos p (hS hp))

  set U : ℕ → Finset ℕ := fun x => P.filter (fun p => x ≤ p) with hU

  set C : Finset ℕ := P.filter (fun x => a < ∏ p ∈ U x, (p : ℚ)) with hC
  have hCne : C.Nonempty := by
    refine ⟨P.min' hne, Finset.mem_filter.2 ⟨Finset.min'_mem P hne, ?_⟩⟩
    have hUmin : U (P.min' hne) = P := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact Finset.min'_le P p hp
    rw [hUmin]
    have hq := Finset.min'_mem P hne
    have h1 := hmass _ hq
    have h2 : (∏ p ∈ P, (p : ℚ)) = (P.min' hne : ℚ) * ∏ p ∈ P.erase (P.min' hne), (p : ℚ) :=
      (Finset.mul_prod_erase P (fun p => (p : ℚ)) hq).symm
    rw [h2]
    have h3 : (2 : ℚ) ≤ (P.min' hne : ℚ) := by exact_mod_cast hP _ hq
    nlinarith
  set q : ℕ := C.max' hCne with hq
  have hqC : q ∈ C := Finset.max'_mem C hCne
  have hqP : q ∈ P := (Finset.mem_filter.1 hqC).1
  have hA₀ : a < ∏ p ∈ U q, (p : ℚ) := (Finset.mem_filter.1 hqC).2
  have hqmax : ∀ y ∈ P, q < y → ¬ a < ∏ p ∈ U y, (p : ℚ) := by
    intro y hy hlt hay
    have : y ≤ q := Finset.le_max' C y (Finset.mem_filter.2 ⟨hy, hay⟩)
    omega

  set V : Finset ℕ := P.filter (fun p => q < p) with hV
  have hVle : ∏ p ∈ V, (p : ℚ) ≤ a := by
    rcases V.eq_empty_or_nonempty with hV0 | hVne
    · rw [hV0, Finset.prod_empty]; exact ha
    · set y := V.min' hVne with hy
      have hyV : y ∈ V := Finset.min'_mem V hVne
      have hyP : y ∈ P := (Finset.mem_filter.1 hyV).1
      have hqy : q < y := (Finset.mem_filter.1 hyV).2
      have hVU : V = U y := by
        ext p
        simp only [hV, hU, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hqp⟩
          exact ⟨hp, Finset.min'_le V p (Finset.mem_filter.2 ⟨hp, hqp⟩)⟩
        · rintro ⟨hp, hyp⟩
          exact ⟨hp, by omega⟩
      rw [hVU]
      exact not_lt.1 (hqmax y hyP hqy)
  have hUq : U q = insert q V := by
    ext p
    simp only [hV, hU, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hqp⟩
      rcases Nat.eq_or_lt_of_le hqp with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | ⟨hp, h⟩)
      · subst h; exact ⟨hqP, le_refl _⟩
      · exact ⟨hp, h.le⟩
  have hqV : q ∉ V := by
    intro h
    have := (Finset.mem_filter.1 h).2
    omega
  have hA₀' : ∏ p ∈ U q, (p : ℚ) = (q : ℚ) * ∏ p ∈ V, (p : ℚ) := by
    rw [hUq, Finset.prod_insert hqV]
  have hqpos : (0 : ℚ) < (q : ℚ) := hpos q hqP
  have hVpos : (0 : ℚ) < ∏ p ∈ V, (p : ℚ) := hprodpos V (Finset.filter_subset _ _)
  by_cases hb : b < ∏ p ∈ U q, (p : ℚ)
  · -- the first attempt exceeds `b`
    refine ⟨U q, Finset.filter_subset _ _, q, ?_, ?_, hb, ?_⟩
    · exact Finset.mem_filter.2 ⟨hqP, le_refl _⟩
    · intro p hp
      exact (Finset.mem_filter.1 hp).2
    · have : (U q).erase q = V := by
        rw [hUq, Finset.erase_insert hqV]
      rw [this]
      exact hVle
  · -- second attempt: drop `q`
    have hb' : (q : ℚ) * ∏ p ∈ V, (p : ℚ) ≤ b := by
      rw [← hA₀']; exact not_lt.1 hb
    have hA₀'' : a < (q : ℚ) * ∏ p ∈ V, (p : ℚ) := by rw [← hA₀']; exact hA₀

    set W : ℕ → Finset ℕ := fun x => P.filter (fun p => x ≤ p ∧ p ≠ q) with hW
    set Lq : Finset ℕ := P.filter (fun p => p < q) with hLq
    have hLne : Lq.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hPe : P.erase q = V := by
        ext p
        simp only [hV, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne', hp⟩
          refine ⟨hp, ?_⟩
          by_contra hle
          have hlt : p < q := by omega
          have : p ∈ Lq := Finset.mem_filter.2 ⟨hp, hlt⟩
          rw [hempty] at this
          exact absurd this (Finset.notMem_empty p)
        · rintro ⟨hp, hlt⟩
          exact ⟨by omega, hp⟩
      have h1 := hmass q hqP
      rw [hPe] at h1
      exact absurd h1 (not_lt.2 hVle)
    set D : Finset ℕ := Lq.filter (fun x => a < ∏ p ∈ W x, (p : ℚ)) with hD
    have hDne : D.Nonempty := by
      refine ⟨Lq.min' hLne, Finset.mem_filter.2 ⟨Finset.min'_mem Lq hLne, ?_⟩⟩
      have hx₀ := Finset.min'_mem Lq hLne
      have hx₀q : Lq.min' hLne < q := (Finset.mem_filter.1 hx₀).2
      have hWe : W (Lq.min' hLne) = P.erase q := by
        ext p
        simp only [hW, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hp, -, hne'⟩
          exact ⟨hne', hp⟩
        · rintro ⟨hne', hp⟩
          refine ⟨hp, ?_, hne'⟩
          by_cases hlt : p < q
          · exact Finset.min'_le Lq p (Finset.mem_filter.2 ⟨hp, hlt⟩)
          · omega
      rw [hWe]
      exact hmass q hqP
    set t : ℕ := D.max' hDne with ht
    have htD : t ∈ D := Finset.max'_mem D hDne
    have htL : t ∈ Lq := (Finset.mem_filter.1 htD).1
    have htP : t ∈ P := (Finset.mem_filter.1 htL).1
    have htq : t < q := (Finset.mem_filter.1 htL).2
    have hA₁ : a < ∏ p ∈ W t, (p : ℚ) := (Finset.mem_filter.1 htD).2
    have htmax : ∀ y ∈ P, t < y → y < q → ¬ a < ∏ p ∈ W y, (p : ℚ) := by
      intro y hy hty hyq hay
      have : y ≤ t :=
        Finset.le_max' D y (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy, hyq⟩, hay⟩)
      omega

    set V₂ : Finset ℕ := P.filter (fun p => t < p ∧ p ≠ q) with hV₂
    have hV₂le : ∏ p ∈ V₂, (p : ℚ) ≤ a := by
      set M : Finset ℕ := P.filter (fun p => t < p ∧ p < q) with hM
      rcases M.eq_empty_or_nonempty with hM0 | hMne
      · have hVV : V₂ = V := by
          ext p
          simp only [hV₂, hV, Finset.mem_filter]
          constructor
          · rintro ⟨hp, htp, hne'⟩
            refine ⟨hp, ?_⟩
            by_contra hle
            have hlt : p < q := by omega
            have : p ∈ M := Finset.mem_filter.2 ⟨hp, htp, hlt⟩
            rw [hM0] at this
            exact absurd this (Finset.notMem_empty p)
          · rintro ⟨hp, hqp⟩
            exact ⟨hp, by omega, by omega⟩
        rw [hVV]; exact hVle
      · set y := M.min' hMne with hy
        have hyM : y ∈ M := Finset.min'_mem M hMne
        have hyP : y ∈ P := (Finset.mem_filter.1 hyM).1
        have hty : t < y := (Finset.mem_filter.1 hyM).2.1
        have hyq : y < q := (Finset.mem_filter.1 hyM).2.2
        have hVW : V₂ = W y := by
          ext p
          simp only [hV₂, hW, Finset.mem_filter]
          constructor
          · rintro ⟨hp, htp, hne'⟩
            refine ⟨hp, ?_, hne'⟩
            by_cases hlt : p < q
            · exact Finset.min'_le M p (Finset.mem_filter.2 ⟨hp, htp, hlt⟩)
            · omega
          · rintro ⟨hp, hyp, hne'⟩
            exact ⟨hp, by omega, hne'⟩
        rw [hVW]
        exact not_lt.1 (htmax y hyP hty hyq)

    set Rset : Finset ℕ := P.filter (fun p => t ≤ p ∧ p < q) with hRset
    have hWt : W t = Rset ∪ V := by
      ext p
      simp only [hW, hRset, hV, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, htp, hne'⟩
        by_cases hlt : p < q
        · exact Or.inl ⟨hp, htp, hlt⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, htp, hlt⟩ | ⟨hp, hqp⟩)
        · exact ⟨hp, htp, by omega⟩
        · exact ⟨hp, by omega, by omega⟩
    have hdisj : Disjoint Rset V := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have h1 := (Finset.mem_filter.1 hp).2.2
      have h2 := (Finset.mem_filter.1 hp').2
      omega
    have hA₁' : ∏ p ∈ W t, (p : ℚ) = (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) := by
      rw [hWt, Finset.prod_union hdisj]
    have hRpos : (0 : ℚ) < ∏ p ∈ Rset, (p : ℚ) := hprodpos Rset (Finset.filter_subset _ _)
    have htW : t ∈ W t := Finset.mem_filter.2 ⟨htP, le_refl _, by omega⟩
    refine ⟨W t, Finset.filter_subset _ _, t, htW, ?_, ?_, ?_⟩
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1
    · -- the second attempt exceeds `b`, by the gap hypothesis
      by_contra hle
      have hle' : (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) ≤ b := by
        rw [← hA₁']; exact not_lt.1 hle
      have hA₁'' : a < (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) := by rw [← hA₁']; exact hA₁
      refine hgap q hqP t htP htq ⟨?_, ?_⟩
      · nlinarith [mul_pos (sub_pos.2 hA₁'') hqpos, mul_nonneg (sub_nonneg.2 hb') hRpos.le]
      · nlinarith [mul_pos (sub_pos.2 hA₀'') hRpos, mul_nonneg (sub_nonneg.2 hle') hqpos.le]
    · have hWe : (W t).erase t = V₂ := by
        ext p
        simp only [hW, hV₂, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne', hp, htp, hne''⟩
          exact ⟨hp, by omega, hne''⟩
        · rintro ⟨hp, htp, hne''⟩
          exact ⟨by omega, hp, by omega, hne''⟩
      rw [hWe]
      exact hV₂le

end PowerfreeAliquot
end

section
-- Reductions
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem succ_dvd_sigma_one {ℓ n : ℕ} (hℓ : ℓ.Prime) (h1 : ℓ ∣ n) (h2 : ¬ ℓ ^ 2 ∣ n) :
    ℓ + 1 ∣ σ 1 n := by
  obtain ⟨a, rfl⟩ := h1
  have hla : ¬ ℓ ∣ a := by
    rintro ⟨b, rfl⟩
    exact h2 ⟨b, by ring⟩
  rw [sigma_one_prime_mul hℓ hla]
  exact Dvd.intro _ rfl

theorem dvd_s_iff_of_dvd_sigma {d n : ℕ} (h : d ∣ σ 1 n) : d ∣ s n ↔ d ∣ n := by
  rw [sigma_one_eq_s_add] at h
  constructor
  · intro hs
    exact (Nat.dvd_add_right hs).1 h
  · intro hn
    exact (Nat.dvd_add_left hn).1 h

theorem pow_dvd_s_iff {p t ℓ n j : ℕ} (hℓ : ℓ.Prime) (hmod : p ^ t ∣ ℓ + 1) (h1 : ℓ ∣ n)
    (h2 : ¬ ℓ ^ 2 ∣ n) (hj : j ≤ t) : p ^ j ∣ s n ↔ p ^ j ∣ n :=
  dvd_s_iff_of_dvd_sigma
    (Dvd.dvd.trans (pow_dvd_pow p hj) (Dvd.dvd.trans hmod (succ_dvd_sigma_one hℓ h1 h2)))

theorem dvd_sigma_of_dvd_s_prime_mul {r m : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m)
    (h : r ∣ s (r * m)) : r ∣ σ 1 m := by
  have h1 := sigma_one_eq_s_add (r * m)
  rw [sigma_one_prime_mul hr hm] at h1
  have h2 : r ∣ (r + 1) * σ 1 m := by
    rw [h1]
    exact Dvd.dvd.add h (Dvd.intro _ rfl)
  rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
  · exfalso
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).1 h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  · exact h3

theorem not_dvd_sigma_of_dvd_s {r n : ℕ} (h : r ∣ s n) (hn : ¬ r ∣ n) : ¬ r ∣ σ 1 n :=
  fun h' => hn ((dvd_s_iff_of_dvd_sigma h').1 h)

theorem not_dvd_sigma_right {r A B : ℕ} (hc : A.Coprime B) (h : ¬ r ∣ σ 1 (A * B)) :
    ¬ r ∣ σ 1 B := by
  intro h'
  apply h
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Dvd.dvd.mul_left h' _

theorem s_mul_prime {m P : ℕ} (hP : P.Prime) (h : ¬ P ∣ m) :
    s (m * P) = s m * P + σ 1 m := by
  have hc : Nat.Coprime P m := (Nat.Prime.coprime_iff_not_dvd hP).2 h
  rw [Nat.mul_comm m P, s_mul_of_coprime hc, s_prime hP]
  ring

theorem dvd_of_dvd_s_of_dvd {g m P : ℕ} (h1 : g ∣ s m) (h2 : g ∣ s m * P + σ 1 m) : g ∣ m := by
  have h3 : g ∣ σ 1 m := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 P)).1 h2
  exact (dvd_s_iff_of_dvd_sigma h3).1 h1

theorem dvd_sub_of_dvd_linear {g M u c P P' : ℤ} (hg : g ≠ 0) (hcop : IsCoprime u M)
    (h : g * M ∣ g * u * P + c) (h' : g * M ∣ g * u * P' + c) : M ∣ P - P' := by
  have h1 : g * M ∣ g * (u * (P - P')) := by
    have e : g * (u * (P - P')) = (g * u * P + c) - (g * u * P' + c) := by ring
    rw [e]
    exact dvd_sub h h'
  have h2 : M ∣ u * (P - P') := (mul_dvd_mul_iff_left hg).1 h1
  exact hcop.symm.dvd_of_dvd_mul_left h2

theorem s_mul_succ_le (Q : ℕ) :
    ∀ A : ℕ, Squarefree A → (∀ p : ℕ, p.Prime → p ∣ A → Q ≤ p) →
      s A * (Q + 1) ≤ A.primeFactors.card * σ 1 A := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    intro hsq hQ
    have hA0 : A ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 A with h1 | h1
    · have hA1 : A ≠ 1 := by omega
      have hp : (A.minFac).Prime := Nat.minFac_prime hA1
      obtain ⟨a, ha⟩ : A.minFac ∣ A := Nat.minFac_dvd A
      set p := A.minFac with hpdef
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact hA0 ha
      have hpa : ¬ p ∣ a := by
        rintro ⟨b, rfl⟩
        have : p * p ∣ A := ⟨b, by rw [ha]; ring⟩
        exact hp.not_isUnit (hsq p this)
      have hsig : σ 1 A = (p + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hp hpa
      have hsA : s A = p * s a + σ 1 a := by
        have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
        rw [ha, s_mul_of_coprime hc, s_prime hp]
        ring
      have hQp : Q ≤ p := hQ p hp ⟨a, ha⟩
      have halt : a < A := by
        have h2p : 2 ≤ p := hp.two_le
        have : 0 < a := Nat.pos_of_ne_zero ha0
        nlinarith
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨p, by rw [ha]; ring⟩
      have haQ : ∀ p' : ℕ, p'.Prime → p' ∣ a → Q ≤ p' := fun p' hp' hd =>
        hQ p' hp' (Dvd.dvd.trans hd ⟨p, by rw [ha]; ring⟩)
      have hIH := ih a halt hasq haQ
      have hcard : A.primeFactors.card = a.primeFactors.card + 1 := by
        have hnot : p ∉ a.primeFactors := fun hmem => hpa (Nat.dvd_of_mem_primeFactors hmem)
        rw [ha, Nat.primeFactors_mul hp.ne_zero ha0, hp.primeFactors, ← Finset.insert_eq,
          Finset.card_insert_of_notMem hnot]
      rw [hsA, hsig, hcard]
      have e1 : p * (s a * (Q + 1)) ≤ p * (a.primeFactors.card * σ 1 a) :=
        Nat.mul_le_mul_left p hIH
      have e2 : σ 1 a * (Q + 1) ≤ σ 1 a * (p + 1) :=
        Nat.mul_le_mul_left (σ 1 a) (Nat.succ_le_succ hQp)
      nlinarith [e1, e2, Nat.zero_le (a.primeFactors.card * σ 1 a)]
    · have : A = 1 := by
        have : 0 < A := Nat.pos_of_ne_zero hA0
        omega
      subst this
      simp

theorem s_mul_le_two_mul {Q A : ℕ} (hsq : Squarefree A)
    (hQ : ∀ p : ℕ, p.Prime → p ∣ A → Q ≤ p) (hk : 2 * A.primeFactors.card ≤ Q) :
    s A * Q ≤ 2 * A.primeFactors.card * A := by
  have h := s_mul_succ_le Q A hsq hQ
  rw [sigma_one_eq_s_add] at h
  have h2 : 2 * A.primeFactors.card * s A ≤ Q * s A := Nat.mul_le_mul_right (s A) hk
  nlinarith [h, h2]

end PowerfreeAliquot
end

section
-- Choice
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

def largePrimes (Z n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => Z ≤ p)

theorem mem_largePrimes {Z n p : ℕ} :
    p ∈ largePrimes Z n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ Z ≤ p := by
  simp [largePrimes, Nat.mem_primeFactors, and_assoc]

structure IsGood (Z Y₁ Y₂ Θ Ω n : ℕ) : Prop where

  g1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n

  g2 : Θ ≤ ∏ p ∈ largePrimes Z n, p

  g3 : ∀ p, p.Prime → p ∣ n → Y₁ ≤ p → Y₂ < p

  g4 : ∀ q ∈ largePrimes Z n, ∀ S, S ⊆ (largePrimes Z n).erase q →
        ¬ (q < Ω * ∏ p ∈ S, p ∧ ∏ p ∈ S, p < Ω * q)

theorem prod_largePrimes_subset {Z n : ℕ} (hZ : 2 < Z)
    (hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) {J : Finset ℕ} (hJ : J ⊆ largePrimes Z n)
    (hJne : J.Nonempty) :
    (∏ p ∈ J, p) ∣ n ∧ 1 < ∏ p ∈ J, p ∧ Odd (∏ p ∈ J, p) ∧ Squarefree (∏ p ∈ J, p) ∧
      (∏ p ∈ J, p).Coprime (n / ∏ p ∈ J, p) ∧ (∏ p ∈ J, p).primeFactors = J := by
  have hprime : ∀ p ∈ J, p.Prime := fun p hp => (mem_largePrimes.1 (hJ hp)).1
  have hdvdn : ∀ p ∈ J, p ∣ n := fun p hp => (mem_largePrimes.1 (hJ hp)).2.1
  have hZle : ∀ p ∈ J, Z ≤ p := fun p hp => (mem_largePrimes.1 (hJ hp)).2.2.2
  have hAdvd : (∏ p ∈ J, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hprime p hp).prime) hdvdn
  have hApos : 0 < ∏ p ∈ J, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hPF : (∏ p ∈ J, p).primeFactors = J := Nat.primeFactors_prod hprime
  have hmemJ : ∀ x, x.Prime → x ∣ ∏ p ∈ J, p → x ∈ J := by
    intro x hx hxA
    rw [← hPF]
    exact Nat.mem_primeFactors.2 ⟨hx, hxA, hApos.ne'⟩
  obtain ⟨p₀, hp₀⟩ := hJne
  have h1 : 1 < ∏ p ∈ J, p := by
    have h2 : p₀ ≤ ∏ p ∈ J, p := Nat.le_of_dvd hApos (Finset.dvd_prod_of_mem _ hp₀)
    have h3 := hZle p₀ hp₀
    omega
  have hodd : Odd (∏ p ∈ J, p) := by
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro p hp
    have h3 := hZle p hp
    exact (hprime p hp).odd_of_ne_two (by omega)
  have hsq : Squarefree (∏ p ∈ J, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxJ : x ∈ J := hmemJ x hx (Dvd.dvd.trans (dvd_mul_right x x) hxx)
    refine hG1 x hx (hZle x hxJ) ?_
    rw [pow_two]
    exact hxx.trans hAdvd
  have hcop : (∏ p ∈ J, p).Coprime (n / ∏ p ∈ J, p) := by
    apply Nat.coprime_of_dvd
    intro x hx hxA hxB
    have hxJ : x ∈ J := hmemJ x hx hxA
    refine hG1 x hx (hZle x hxJ) ?_
    rw [pow_two]
    have h2 : x * x ∣ (∏ p ∈ J, p) * (n / ∏ p ∈ J, p) := Nat.mul_dvd_mul hxA hxB
    rwa [Nat.mul_div_cancel' hAdvd] at h2
  exact ⟨hAdvd, h1, hodd, hsq, hcop, hPF⟩

theorem exists_factorization {Z Y₁ Y₂ Θ Ω κ β γ n r : ℕ}
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω)
    (hgood : IsGood Z Y₁ Y₂ Θ Ω n)
    (hcard : (largePrimes Z n).card ≤ κ)
    (hr₁ : 2 * κ * γ ≤ r) (hr₂ : r * β ≤ Y₂) (hr₃ : Y₁ * r ≤ Θ * (2 * κ * γ)) :
    ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
      s A * γ ≤ r := by
  classical
  have hPne : (largePrimes Z n).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := hgood.g2
    rw [h, Finset.prod_empty] at h2
    omega
  have hκpos : 0 < κ := lt_of_lt_of_le (Finset.card_pos.2 hPne) hcard
  have hc0 : 0 < 2 * κ * γ := by positivity
  have hrpos : 0 < r := lt_of_lt_of_le hc0 hr₁
  have hprime : ∀ p ∈ largePrimes Z n, p.Prime := fun p hp => (mem_largePrimes.1 hp).1
  have hZle : ∀ p ∈ largePrimes Z n, Z ≤ p := fun p hp => (mem_largePrimes.1 hp).2.2.2
  have hdvd : ∀ p ∈ largePrimes Z n, p ∣ n := fun p hp => (mem_largePrimes.1 hp).2.1
  by_cases hbig : ∃ q ∈ largePrimes Z n, Y₂ < q
  · -- Case 1: a large prime above `Y₂`; take `A = q`
    obtain ⟨q, hqP, hq⟩ := hbig
    have hJ : ({q} : Finset ℕ) ⊆ largePrimes Z n := Finset.singleton_subset_iff.2 hqP
    obtain ⟨hAdvd, h1, hodd, hsq, hcop, -⟩ :=
      prod_largePrimes_subset hZ hgood.g1 hJ (Finset.singleton_nonempty q)
    rw [Finset.prod_singleton] at hAdvd h1 hodd hsq hcop
    refine ⟨q, n / q, (Nat.mul_div_cancel' hAdvd).symm, h1, hodd, hsq, hcop, by omega, ?_⟩
    rw [s_prime (hprime q hqP), one_mul]
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ (2 * κ) * γ := Nat.mul_le_mul_right γ (by omega)
      _ ≤ r := hr₁
  · -- Case 2: all large primes are below `Y₁`; two-step selection
    push Not at hbig
    have hsmall : ∀ q ∈ largePrimes Z n, q < Y₁ := by
      intro q hq
      by_contra hge
      have h2 := hgood.g3 q (hprime q hq) (hdvd q hq) (not_lt.1 hge)
      have h3 := hbig q hq
      omega
    have hcQ : (0 : ℚ) < 2 * (κ : ℚ) * (γ : ℚ) := by
      have : (0 : ℚ) < ((2 * κ * γ : ℕ) : ℚ) := by exact_mod_cast hc0
      push_cast at this
      exact this
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    have ha1 : (1 : ℚ) ≤ (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) := by
      rw [le_div_iff₀ hcQ, one_mul]
      have : ((2 * κ * γ : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr₁
      push_cast at this
      exact this
    have hmass : ∀ q ∈ largePrimes Z n,
        (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) < ∏ p ∈ (largePrimes Z n).erase q, (p : ℚ) := by
      intro q hq
      have hqpos : 0 < q := (hprime q hq).pos
      have hprod : q * ∏ p ∈ (largePrimes Z n).erase q, p = ∏ p ∈ largePrimes Z n, p :=
        Finset.mul_prod_erase (largePrimes Z n) (fun p => p) hq
      have key : r < (∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := by
        have h1 : q * r < Y₁ * r := Nat.mul_lt_mul_of_pos_right (hsmall q hq) hrpos
        have h2 : Y₁ * r ≤ (q * ∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := by
          rw [hprod]
          exact le_trans hr₃ (Nat.mul_le_mul_right _ hgood.g2)
        have h3 : q * r < q * ((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ)) := by
          calc q * r < Y₁ * r := h1
            _ ≤ (q * ∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := h2
            _ = q * ((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      rw [div_lt_iff₀ hcQ]
      have h4 : (r : ℚ) < ((((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) : ℕ)) : ℚ) := by
        exact_mod_cast key
      push_cast at h4
      exact h4
    have hgap : ∀ q ∈ largePrimes Z n, ∀ t ∈ largePrimes Z n, t < q →
        ¬ ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) * q <
              (r : ℚ) * (β : ℚ) *
                ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) ∧
           (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) *
                ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) <
              (r : ℚ) * (β : ℚ) * q) := by
      intro q hq t _ _
      rintro ⟨h1, h2⟩
      have hSsub : (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q) ⊆
          (largePrimes Z n).erase q := by
        intro p hp
        have h3 := Finset.mem_filter.1 hp
        exact Finset.mem_erase.2 ⟨by omega, h3.1⟩
      have hΩQ : (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) ≤ (Ω : ℚ) := by
        have : ((2 * κ * β * γ : ℕ) : ℚ) ≤ (Ω : ℚ) := by exact_mod_cast hΩ
        push_cast at this
        exact this
      have hRnn : (0 : ℚ) ≤ ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcQ] at h1 h2
      refine hgood.g4 q hq _ hSsub ⟨?_, ?_⟩
      · have h3 : (r : ℚ) * (q : ℚ) < (r : ℚ) * ((2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) := by
          calc (r : ℚ) * (q : ℚ) < (r : ℚ) * (β : ℚ) *
                (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) *
                  (2 * (κ : ℚ) * (γ : ℚ)) := h1
            _ = _ := by ring
        have h4 : (q : ℚ) < (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
          lt_of_mul_lt_mul_left h3 hrQ.le
        have h5 : (q : ℚ) < (Ω : ℚ) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
          lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hΩQ hRnn)
        rw [← Nat.cast_prod] at h5
        exact_mod_cast h5
      · have h3 : (r : ℚ) * (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (r : ℚ) * ((2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) * (q : ℚ)) := by
          calc (r : ℚ) * (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
                (r : ℚ) * (β : ℚ) * (q : ℚ) * (2 * (κ : ℚ) * (γ : ℚ)) := h2
            _ = _ := by ring
        have h4 : (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) * (q : ℚ) :=
          lt_of_mul_lt_mul_left h3 hrQ.le
        have h5 : (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (Ω : ℚ) * (q : ℚ) :=
          lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hΩQ hqnn)
        rw [← Nat.cast_prod] at h5
        exact_mod_cast h5
    obtain ⟨J, hJP, l, hlJ, hlmin, hbJ, haJ⟩ :=
      exists_selection_finset (largePrimes Z n) ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)))
        ((r : ℚ) * (β : ℚ)) (fun p hp => (hprime p hp).two_le) ha1 hPne hmass hgap
    obtain ⟨hAdvd, h1, hodd, hsq, hcop, hPF⟩ :=
      prod_largePrimes_subset hZ hgood.g1 hJP ⟨l, hlJ⟩
    refine ⟨∏ p ∈ J, p, n / ∏ p ∈ J, p, (Nat.mul_div_cancel' hAdvd).symm, h1, hodd, hsq, hcop,
      ?_, ?_⟩
    · -- `A > r·β`
      rw [← Nat.cast_prod] at hbJ
      exact_mod_cast hbJ
    · -- thinness: `s(A)·γ ≤ r`
      have hlZ : Z ≤ l := hZle l (hJP hlJ)
      have hlpos : 0 < l := by omega
      have hkκ : J.card ≤ κ := le_trans (Finset.card_le_card hJP) hcard
      have hQ : ∀ p, p.Prime → p ∣ ∏ p ∈ J, p → l ≤ p := by
        intro p hp hpA
        apply hlmin
        rw [← hPF]
        exact Nat.mem_primeFactors.2 ⟨hp, hpA, by omega⟩
      have hthin : s (∏ p ∈ J, p) * l ≤ 2 * (∏ p ∈ J, p).primeFactors.card * ∏ p ∈ J, p :=
        s_mul_le_two_mul hsq hQ (by rw [hPF]; omega)
      rw [hPF] at hthin
      have hAl : l * ∏ p ∈ J.erase l, p = ∏ p ∈ J, p :=
        Finset.mul_prod_erase J (fun p => p) hlJ
      have h2 : s (∏ p ∈ J, p) ≤ 2 * J.card * ∏ p ∈ J.erase l, p := by
        have h3 : s (∏ p ∈ J, p) * l ≤ (2 * J.card * ∏ p ∈ J.erase l, p) * l := by
          calc s (∏ p ∈ J, p) * l ≤ 2 * J.card * ∏ p ∈ J, p := hthin
            _ = 2 * J.card * (l * ∏ p ∈ J.erase l, p) := by rw [hAl]
            _ = (2 * J.card * ∏ p ∈ J.erase l, p) * l := by ring
        exact Nat.le_of_mul_le_mul_right h3 hlpos
      have h3 : ((s (∏ p ∈ J, p) : ℕ) : ℚ) ≤
          2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) := by
        have h4 : ((s (∏ p ∈ J, p) : ℕ) : ℚ) ≤
            (((2 * J.card * ∏ p ∈ J.erase l, p : ℕ)) : ℚ) := by exact_mod_cast h2
        push_cast at h4
        have hkq : (J.card : ℚ) ≤ (κ : ℚ) := by exact_mod_cast hkκ
        have hE0 : (0 : ℚ) ≤ ∏ p ∈ J.erase l, (p : ℚ) :=
          Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
        have h5 : (J.card : ℚ) * ∏ p ∈ J.erase l, (p : ℚ) ≤
            (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) :=
          mul_le_mul hkq haJ hE0 (Nat.cast_nonneg κ)
        linarith
      have h6 : 2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) * (γ : ℚ) = (r : ℚ) := by
        have hκQ : (κ : ℚ) ≠ 0 := by exact_mod_cast hκpos.ne'
        have hγQ : (γ : ℚ) ≠ 0 := by exact_mod_cast hγ.ne'
        field_simp
      have h7 : (((s (∏ p ∈ J, p) * γ : ℕ)) : ℚ) ≤ (r : ℚ) := by
        push_cast
        calc ((s (∏ p ∈ J, p) : ℕ) : ℚ) * (γ : ℚ) ≤
              2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) * (γ : ℚ) :=
              mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg γ)
          _ = (r : ℚ) := h6
      exact_mod_cast h7

end PowerfreeAliquot
end

section
-- Sums
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem harmonic_Ico_two_pow (k : ℕ) :
    ∑ j ∈ Ico 1 (2 ^ k), (1 : ℚ) / ((j : ℕ) : ℚ) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    rw [← Finset.sum_Ico_consecutive _ h1 h2]
    have h3 : ∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((j : ℕ) : ℚ) ≤ 1 := by
      calc ∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((j : ℕ) : ℚ)
          ≤ ∑ _j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj1 : 2 ^ k ≤ j := (Finset.mem_Ico.1 hj).1
            apply one_div_le_one_div_of_le
            · have : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
              exact_mod_cast this
            · exact_mod_cast hj1
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have h4 : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
            rw [h4]
            have hne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp
    push_cast
    linarith

theorem harmonic_le (n : ℕ) : ∑ j ∈ Icc 1 n, (1 : ℚ) / j ≤ (Nat.log 2 n : ℚ) + 1 := by
  have hsub : Icc 1 n ⊆ Ico 1 (2 ^ (Nat.log 2 n + 1)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact Finset.mem_Ico.2 ⟨h1, lt_of_le_of_lt h2 (Nat.lt_pow_succ_log_self (by norm_num) n)⟩
  calc ∑ j ∈ Icc 1 n, (1 : ℚ) / j ≤
        ∑ j ∈ Ico 1 (2 ^ (Nat.log 2 n + 1)), (1 : ℚ) / ((j : ℕ) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℚ) := harmonic_Ico_two_pow _
    _ = (Nat.log 2 n : ℚ) + 1 := by push_cast; ring

theorem sigma_one_le_mul_log (n : ℕ) : σ 1 n ≤ n * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h; simp
  have h1 : σ 1 n = ∑ d ∈ n.divisors, n / d := by
    rw [sigma_one_apply]
    exact (Nat.sum_div_divisors n (fun d => d)).symm
  have h2 : ((σ 1 n : ℕ) : ℚ) ≤ (n : ℚ) * ((Nat.log 2 n : ℚ) + 1) := by
    rw [h1, Nat.cast_sum]
    calc ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ≤ ∑ d ∈ n.divisors, (n : ℚ) * ((1 : ℚ) / d) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd0 : (d : ℚ) ≠ 0 := by
            have : 0 < d := Nat.pos_of_mem_divisors hd
            exact_mod_cast this.ne'
          have h3 : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdn
          rw [← h3]
          field_simp
          exact le_refl _
      _ ≤ ∑ d ∈ Icc 1 n, (n : ℚ) * ((1 : ℚ) / d) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
          · intro d _ _
            positivity
      _ = (n : ℚ) * ∑ d ∈ Icc 1 n, (1 : ℚ) / d := by rw [Finset.mul_sum]
      _ ≤ (n : ℚ) * ((Nat.log 2 n : ℚ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le n) (Nat.cast_nonneg n)
  exact_mod_cast h2

theorem s_le_mul_log (n : ℕ) : s n ≤ n * Nat.log 2 n := by
  have h1 := sigma_one_le_mul_log n
  rw [sigma_one_eq_s_add] at h1
  have h2 : n * (Nat.log 2 n + 1) = n * Nat.log 2 n + n := by ring
  omega

end PowerfreeAliquot
end

section
-- MediumPrimes
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

def BrunTitchmarsh (C : ℕ) : Prop :=
  ∀ M a y : ℕ, 0 < M → a.Coprime M → M ^ 4 ≤ y →
    ((Icc 1 y).filter (fun p => p.Prime ∧ p % M = a % M)).card * M.totient * Nat.log 2 y ≤ C * y

theorem le_two_mul_totient_of_dvd_prime_sq {r M : ℕ} (hr : r.Prime) (hM : M ∣ r ^ 2) :
    M ≤ 2 * M.totient := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hr).1 hM
  have h2 := hr.two_le
  interval_cases j
  · simp
  · rw [pow_one, Nat.totient_prime hr]
    omega
  · rw [Nat.totient_prime_pow hr (by norm_num : 0 < 2)]
    have h4 : r ^ (2 - 1) = r := by norm_num
    rw [h4]
    have h5 : r ≤ 2 * (r - 1) := by omega
    calc r ^ 2 = r * r := by ring
      _ ≤ r * (2 * (r - 1)) := Nat.mul_le_mul_left r h5
      _ = 2 * (r * (r - 1)) := by ring

theorem sum_multiples_le (N d : ℕ) (hd : 0 < d) :
    ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), (d : ℚ) / m ≤ (Nat.log 2 N : ℚ) + 1 := by
  classical
  have hset : (Icc 1 N).filter (fun m => d ∣ m) = (Icc 1 (N / d)).image (fun j => d * j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
        exact h2
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd h1, ?_⟩, dvd_mul_right d j⟩
      calc d * j ≤ d * (N / d) := Nat.mul_le_mul_left d h2
        _ ≤ N := Nat.mul_div_le N d
  rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  calc ∑ j ∈ Icc 1 (N / d), (d : ℚ) / ((d * j : ℕ) : ℚ)
      = ∑ j ∈ Icc 1 (N / d), (1 : ℚ) / j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj1 := (Finset.mem_Icc.1 hj).1
        have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        push_cast
        field_simp
    _ ≤ (Nat.log 2 (N / d) : ℚ) + 1 := harmonic_le _
    _ ≤ (Nat.log 2 N : ℚ) + 1 := by
        have h3 : Nat.log 2 (N / d) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N d)
        have h4 : ((Nat.log 2 (N / d) : ℕ) : ℚ) ≤ (Nat.log 2 N : ℚ) := by exact_mod_cast h3
        linarith

theorem sum_gcd_sq_div_le {r : ℕ} (N : ℕ) (hr : r.Prime) :
    ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m ≤ 3 * ((Nat.log 2 N : ℚ) + 1) := by
  classical
  have hterm : ∀ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m ≤
      (1 : ℚ) / m + (if r ∣ m then (r : ℚ) / m else 0) +
        (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0) := by
    intro m _
    obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow hr).1 (Nat.gcd_dvd_right m (r ^ 2))
    have hgm : Nat.gcd m (r ^ 2) ∣ m := Nat.gcd_dvd_left m (r ^ 2)
    have hnn1 : (0 : ℚ) ≤ (1 : ℚ) / m := by positivity
    have hnn2 : (0 : ℚ) ≤ (if r ∣ m then (r : ℚ) / m else 0) := by
      split_ifs <;> positivity
    have hnn3 : (0 : ℚ) ≤ (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0) := by
      split_ifs <;> positivity
    rw [hg] at hgm ⊢
    interval_cases j
    · simp only [pow_zero, Nat.cast_one]
      linarith
    · rw [pow_one] at hgm ⊢
      simp only [hgm, ↓reduceIte]
      linarith
    · simp only [hgm, ↓reduceIte]
      linarith
  calc ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m
      ≤ ∑ m ∈ Icc 1 N, ((1 : ℚ) / m + (if r ∣ m then (r : ℚ) / m else 0) +
          (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0)) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ Icc 1 N, (1 : ℚ) / m + ∑ m ∈ (Icc 1 N).filter (fun m => r ∣ m), (r : ℚ) / m +
          ∑ m ∈ (Icc 1 N).filter (fun m => r ^ 2 ∣ m), ((r ^ 2 : ℕ) : ℚ) / m := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ((Nat.log 2 N : ℚ) + 1) + ((Nat.log 2 N : ℚ) + 1) + ((Nat.log 2 N : ℚ) + 1) :=
        add_le_add (add_le_add (harmonic_le N) (sum_multiples_le N r hr.pos))
          (sum_multiples_le N (r ^ 2) (pow_pos hr.pos 2))
    _ = 3 * ((Nat.log 2 N : ℚ) + 1) := by ring

theorem sum_inv_sq_Ioc_le (K R : ℕ) (hK : 1 ≤ K) :
    ∑ r ∈ Ioc K R, (1 : ℚ) / ((r : ℚ) ^ 2) ≤ 1 / K := by
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  rcases Nat.lt_or_ge R K with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have key : ∀ R, K ≤ R →
        ∑ r ∈ Ioc K R, (1 : ℚ) / ((r : ℚ) ^ 2) ≤ 1 / (K : ℚ) - 1 / (R : ℚ) := by
      intro R hR
      induction R, hR using Nat.le_induction with
      | base => simp
      | succ R hR ih =>
        rw [Finset.sum_Ioc_succ_top hR]
        have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 0 < R)
        have h2 : (1 : ℚ) / R - 1 / ((R : ℚ) + 1) - 1 / ((R : ℚ) + 1) ^ 2 =
            1 / (R * ((R : ℚ) + 1) ^ 2) := by
          field_simp
          ring
        have h3 : (0 : ℚ) ≤ 1 / (R * ((R : ℚ) + 1) ^ 2) := by positivity
        push_cast
        linarith
    have h2 := key R h
    have h3 : (0 : ℚ) ≤ 1 / (R : ℚ) := by positivity
    linarith

def admissiblePrimes (N Z r m : ℕ) : Finset ℕ :=
  (Icc 1 (N / m)).filter (fun P => P.Prime ∧ Z ≤ P ∧ r ^ 2 ∣ s m * P + σ 1 m)

theorem card_admissiblePrimes_mul_le {N Z R₁ C r m : ℕ} (hBT : BrunTitchmarsh C)
    (hR₁Z : R₁ ^ 8 ≤ Z) (hr : r.Prime) (hrR : r < R₁) :
    (admissiblePrimes N Z r m).card * (m * r ^ 2 * Nat.log 2 Z) ≤
      2 * C * N * Nat.gcd m (r ^ 2) := by
  classical
  rcases (admissiblePrimes N Z r m).eq_empty_or_nonempty with h0 | ⟨P₀, hP₀⟩
  · rw [h0]
    simp
  obtain ⟨hP₀mem, hP₀prime, hZP₀, hP₀dvd⟩ := Finset.mem_filter.1 hP₀
  obtain ⟨-, hP₀le⟩ := Finset.mem_Icc.1 hP₀mem
  have hr2pos : 0 < r ^ 2 := pow_pos hr.pos 2
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (s m) (r ^ 2) := ⟨_, rfl⟩
  have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hr2pos
  have hgs : g ∣ s m := hg ▸ Nat.gcd_dvd_left _ _
  have hgr : g ∣ r ^ 2 := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨M, hM⟩ := hgr
  obtain ⟨u, hu⟩ := hgs
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.mul_zero] at hM
      omega
    · exact h
  have hcop : Nat.Coprime u M := by
    have h1 := Nat.coprime_div_gcd_div_gcd (m := s m) (n := r ^ 2) (hg ▸ hgpos)
    rw [← hg] at h1
    have e1 : s m / g = u := by rw [hu]; exact Nat.mul_div_cancel_left u hgpos
    have e2 : r ^ 2 / g = M := by rw [hM]; exact Nat.mul_div_cancel_left M hgpos
    rwa [e1, e2] at h1
  have hgs' : g ∣ s m := Dvd.intro u hu.symm
  have hgr' : g ∣ r ^ 2 := Dvd.intro M hM.symm
  have hMdvd : M ∣ r ^ 2 := Dvd.intro_left g hM.symm

  have hgm : g ∣ m := dvd_of_dvd_s_of_dvd hgs' (hgr'.trans hP₀dvd)
  have hgG : g ≤ Nat.gcd m (r ^ 2) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hr2pos) (Nat.dvd_gcd hgm hgr')

  have hlin : ∀ P : ℕ, r ^ 2 ∣ s m * P + σ 1 m →
      (g : ℤ) * (M : ℤ) ∣ (g : ℤ) * (u : ℤ) * (P : ℤ) + ((σ 1 m : ℕ) : ℤ) := by
    intro P hP
    have h1 : ((r ^ 2 : ℕ) : ℤ) ∣ ((s m * P + σ 1 m : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hP
    rw [hM, hu] at h1
    push_cast at h1
    exact h1
  have hcong : ∀ P ∈ admissiblePrimes N Z r m, P % M = P₀ % M := by
    intro P hP
    obtain ⟨-, -, -, hPdvd⟩ := Finset.mem_filter.1 hP
    have key : (M : ℤ) ∣ (P : ℤ) - (P₀ : ℤ) :=
      dvd_sub_of_dvd_linear (g := (g : ℤ)) (u := (u : ℤ)) (c := ((σ 1 m : ℕ) : ℤ))
        (by exact_mod_cast hgpos.ne') (Nat.isCoprime_iff_coprime.2 hcop)
        (hlin P hPdvd) (hlin P₀ hP₀dvd)
    have h2 : P₀ ≡ P [MOD M] := Nat.modEq_iff_dvd.2 key
    exact h2.symm

  have hR₁le : R₁ ≤ R₁ ^ 8 := Nat.le_self_pow (by norm_num) R₁
  have hP₀r : P₀ ≠ r := by omega
  have hcopP₀ : Nat.Coprime P₀ M :=
    Nat.Coprime.coprime_dvd_right hMdvd
      (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hP₀prime hr).2 hP₀r))

  have hMle : M ≤ r ^ 2 := Nat.le_of_dvd hr2pos hMdvd
  have hM4 : M ^ 4 ≤ N / m := by
    calc M ^ 4 ≤ (r ^ 2) ^ 4 := Nat.pow_le_pow_left hMle 4
      _ = r ^ 8 := by rw [← pow_mul]
      _ ≤ R₁ ^ 8 := Nat.pow_le_pow_left hrR.le 8
      _ ≤ Z := hR₁Z
      _ ≤ P₀ := hZP₀
      _ ≤ N / m := hP₀le
  have hBT' := hBT M P₀ (N / m) hMpos hcopP₀ hM4
  have hsub : admissiblePrimes N Z r m ⊆
      (Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M) := by
    intro P hP
    obtain ⟨hP1, hPp, -, -⟩ := Finset.mem_filter.1 hP
    exact Finset.mem_filter.2 ⟨hP1, hPp, hcong P hP⟩
  have hcard := Finset.card_le_card hsub
  have htot : M ≤ 2 * M.totient := le_two_mul_totient_of_dvd_prime_sq hr hMdvd
  have hlog : Nat.log 2 Z ≤ Nat.log 2 (N / m) := Nat.log_mono_right (hZP₀.trans hP₀le)
  have hdiv : N / m * m ≤ N := Nat.div_mul_le_self N m
  have h1 : (admissiblePrimes N Z r m).card * M * Nat.log 2 Z ≤
      2 * (((Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M)).card * M.totient *
        Nat.log 2 (N / m)) := by
    calc (admissiblePrimes N Z r m).card * M * Nat.log 2 Z
        ≤ ((Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M)).card * (2 * M.totient) *
            Nat.log 2 (N / m) := Nat.mul_le_mul (Nat.mul_le_mul hcard htot) hlog
      _ = _ := by ring
  have h2 : (admissiblePrimes N Z r m).card * M * Nat.log 2 Z ≤ 2 * (C * (N / m)) :=
    le_trans h1 (Nat.mul_le_mul_left 2 hBT')
  calc (admissiblePrimes N Z r m).card * (m * r ^ 2 * Nat.log 2 Z)
      = ((admissiblePrimes N Z r m).card * M * Nat.log 2 Z) * (g * m) := by rw [hM]; ring
    _ ≤ (2 * (C * (N / m))) * (g * m) := Nat.mul_le_mul_right _ h2
    _ = 2 * C * (N / m * m) * g := by ring
    _ ≤ 2 * C * N * g := Nat.mul_le_mul_right g (Nat.mul_le_mul_left (2 * C) hdiv)
    _ ≤ 2 * C * N * Nat.gcd m (r ^ 2) := Nat.mul_le_mul_left _ hgG

theorem card_medium_primes_le {N Z K R₁ C : ℕ} (hBT : BrunTitchmarsh C) (hZ : 2 ≤ Z)
    (hR₁Z : R₁ ^ 8 ≤ Z) (hK : 1 ≤ K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      (largePrimes Z n).Nonempty ∧ ∃ r, r.Prime ∧ K < r ∧ r < R₁ ∧ r ^ 2 ∣ s n) :
    (S.card : ℚ) ≤ 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
  classical
  have hsub : S ⊆ ((Ioo K R₁).filter Nat.Prime).biUnion (fun r => (Icc 1 N).biUnion (fun m =>
      (admissiblePrimes N Z r m).image (fun P => m * P))) := by
    intro n hn
    obtain ⟨hn1, hnN, hG1, ⟨P, hP⟩, r, hr, hKr, hrR, hr2⟩ := hS n hn
    obtain ⟨hPp, hPn, -, hZP⟩ := mem_largePrimes.1 hP
    obtain ⟨m, rfl⟩ := hPn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn1
    have hPm : ¬ P ∣ m := by
      rintro ⟨c, rfl⟩
      exact hG1 P hPp hZP ⟨c, by ring⟩
    have hs : s (m * P) = s m * P + σ 1 m := s_mul_prime hPp hPm
    have hmN : m ≤ N := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ P * m := Nat.mul_le_mul_right m hPp.pos
        _ ≤ N := hnN
    refine Finset.mem_biUnion.2
      ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hKr, hrR⟩, hr⟩, ?_⟩
    refine Finset.mem_biUnion.2
      ⟨m, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, hmN⟩, ?_⟩
    refine Finset.mem_image.2 ⟨P, Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨hPp.pos, ?_⟩, hPp, hZP, ?_⟩, Nat.mul_comm m P⟩
    · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)]
      exact hnN
    · rw [← hs, Nat.mul_comm m P]
      exact hr2
  have hcard : S.card ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
      (admissiblePrimes N Z r m).card := by
    calc S.card ≤ (((Ioo K R₁).filter Nat.Prime).biUnion (fun r => (Icc 1 N).biUnion (fun m =>
          (admissiblePrimes N Z r m).image (fun P => m * P)))).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ((Icc 1 N).biUnion (fun m =>
          (admissiblePrimes N Z r m).image (fun P => m * P))).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          (admissiblePrimes N Z r m).card := by
          apply Finset.sum_le_sum
          intro r _
          exact le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum (fun m _ => Finset.card_image_le))
  have hζ : (0 : ℚ) < (Nat.log 2 Z : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) hZ
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hinner : ∀ r ∈ (Ioo K R₁).filter Nat.Prime, ∀ m ∈ Icc 1 N,
      ((admissiblePrimes N Z r m).card : ℚ) ≤
        2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) * (((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m) := by
    intro r hr m hm
    obtain ⟨hr1, hrp⟩ := Finset.mem_filter.1 hr
    obtain ⟨-, hrR⟩ := Finset.mem_Ioo.1 hr1
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.1 hm
    have h := card_admissiblePrimes_mul_le (N := N) (m := m) hBT hR₁Z hrp hrR
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hrQ : (0 : ℚ) < (r : ℚ) ^ 2 := by
      have h3 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrp.pos
      positivity
    have h' : ((admissiblePrimes N Z r m).card : ℚ) * ((m : ℚ) * (r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ)) ≤
        2 * C * N * ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc ((admissiblePrimes N Z r m).card : ℚ) * ((r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ) * (m : ℚ))
        = ((admissiblePrimes N Z r m).card : ℚ) * ((m : ℚ) * (r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ)) := by
          ring
      _ ≤ 2 * C * N * ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) := h'
  calc (S.card : ℚ)
      ≤ ((∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          (admissiblePrimes N Z r m).card : ℕ) : ℚ) := by exact_mod_cast hcard
    _ = ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          ((admissiblePrimes N Z r m).card : ℚ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Nat.cast_sum]
    _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) * (((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m) :=
        Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun m hm => hinner r hr m hm))
    _ = ∑ r ∈ (Ioo K R₁).filter Nat.Prime, 2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) *
          ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, 2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) *
          (3 * ((Nat.log 2 N : ℚ) + 1)) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrp := (Finset.mem_filter.1 hr).2
        exact mul_le_mul_of_nonneg_left (sum_gcd_sq_div_le N hrp) (by positivity)
    _ = (6 * C * N * ((Nat.log 2 N : ℚ) + 1) / Nat.log 2 Z) *
          ∑ r ∈ (Ioo K R₁).filter Nat.Prime, (1 : ℚ) / (r : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hrp := (Finset.mem_filter.1 hr).2
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrp.pos.ne'
        field_simp
        ring
    _ ≤ (6 * C * N * ((Nat.log 2 N : ℚ) + 1) / Nat.log 2 Z) * (1 / K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ r ∈ (Ioo K R₁).filter Nat.Prime, (1 : ℚ) / (r : ℚ) ^ 2
            ≤ ∑ r ∈ Ioc K R₁, (1 : ℚ) / (r : ℚ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                obtain ⟨h1, -⟩ := Finset.mem_filter.1 hr
                obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 h1
                exact Finset.mem_Ioc.2 ⟨h2, h3.le⟩) (fun r _ _ => by positivity)
          _ ≤ 1 / K := sum_inv_sq_Ioc_le K R₁ hK
    _ = 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
        field_simp

end PowerfreeAliquot
end

section
-- Slopes
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem not_dvd_sigma_one_of_primeFactors_le {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ m : ℕ, Squarefree m → Odd m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) → ¬ q ∣ σ 1 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hsq hodd hle hdvd
    have hm0 : m ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · -- `m > 1`: peel off the least prime factor
      have hm1 : m ≠ 1 := by omega
      have hp : (m.minFac).Prime := Nat.minFac_prime hm1
      obtain ⟨a, ha⟩ : m.minFac ∣ m := Nat.minFac_dvd m
      set p := m.minFac with hpdef
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact hm0 ha
      have hpa : ¬ p ∣ a := by
        rintro ⟨b, rfl⟩
        have : p * p ∣ m := ⟨b, by rw [ha]; ring⟩
        exact hp.not_isUnit (hsq p this)
      have hsig : σ 1 m = (p + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hp hpa
      have hpodd : Odd p := by
        rcases hp.eq_two_or_odd' with h2 | h2
        · exfalso
          have : 2 ∣ m := by rw [← h2]; exact ⟨a, ha⟩
          rcases hodd with ⟨k, hk⟩
          omega
        · exact h2
      have hpq : p ≤ q := hle p hp ⟨a, ha⟩
      have halt : a < m := by
        have h2p : 2 ≤ p := hp.two_le
        have : 0 < a := Nat.pos_of_ne_zero ha0
        nlinarith
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨p, by rw [ha]; ring⟩
      have haodd : Odd a := by
        rcases Nat.even_or_odd a with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd with ⟨j, hj⟩
          have : m = 2 * (p * k) := by rw [ha, hk]; ring
          omega
        · exact ho
      have hale : ∀ p' : ℕ, p'.Prime → p' ∣ a → p' ≤ q := fun p' hp' hd =>
        hle p' hp' (Dvd.dvd.trans hd ⟨p, by rw [ha]; ring⟩)
      rw [hsig] at hdvd
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with hd | hd
      · -- `q ∣ p + 1` is impossible: `p + 1` is even, `q` is odd, and `p + 1 ≤ q + 1 < 2q`
        rcases hd with ⟨c, hc⟩
        have hqodd : Odd q := (hq.eq_two_or_odd').resolve_left hq2
        rcases hpodd with ⟨i, hi⟩
        rcases hqodd with ⟨j, hj⟩
        have hq3 : 2 ≤ q := hq.two_le

        rcases Nat.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
        · have hd0 : d ≠ 0 := by
            rintro rfl; simp at hd; subst hd; omega
          have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
          nlinarith
        · -- `c` odd would make `q * c` odd, but `p + 1` is even
          have : q * c = 2 * (2 * j * d + j + d) + 1 := by rw [hj, hd]; ring
          omega
      · exact ih a halt hasq haodd hale hd
    · -- `m = 1`
      have : m = 1 := by omega
      subst this
      rw [sigma_one] at hdvd
      exact hq.one_lt.ne' (Nat.dvd_one.1 hdvd)

theorem eq_of_mul_sigma_eq :
    ∀ A' : ℕ, Squarefree A' → Odd A' → ∀ A : ℕ, Squarefree A → Odd A →
      A * σ 1 A' = A' * σ 1 A → A = A' := by
  intro A'
  induction A' using Nat.strong_induction_on with
  | _ A' ih =>
    intro hsq' hodd' A hsq hodd heq
    have hA'0 : A' ≠ 0 := hsq'.ne_zero
    have hA0 : A ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 A' with h1 | h1
    · -- `A' > 1`: let `q` be its largest prime factor
      have hne : A'.primeFactors.Nonempty := by
        refine ⟨A'.minFac, ?_⟩
        exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd A', hA'0⟩
      obtain ⟨q, hqmem, hqmax⟩ := Finset.exists_max_image A'.primeFactors (fun p => p) hne
      have hq : q.Prime := (Nat.mem_primeFactors.1 hqmem).1
      have hqA' : q ∣ A' := (Nat.mem_primeFactors.1 hqmem).2.1
      have hle : ∀ p : ℕ, p.Prime → p ∣ A' → p ≤ q := fun p hp hd =>
        hqmax p (Nat.mem_primeFactors.2 ⟨hp, hd, hA'0⟩)
      have hq2 : q ≠ 2 := by
        rintro rfl
        rcases hodd' with ⟨k, hk⟩
        rcases hqA' with ⟨c, hc⟩
        omega

      have hqA : q ∣ A := by
        have h1 : q ∣ A * σ 1 A' := by rw [heq]; exact Dvd.dvd.mul_right hqA' _
        rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
        · exact h
        · exact absurd h (not_dvd_sigma_one_of_primeFactors_le hq hq2 A' hsq' hodd' hle)
      obtain ⟨a', ha'⟩ := hqA'
      obtain ⟨a, ha⟩ := hqA
      have hqa' : ¬ q ∣ a' := by
        rintro ⟨b, rfl⟩
        have : q * q ∣ A' := ⟨b, by rw [ha']; ring⟩
        exact hq.not_isUnit (hsq' q this)
      have hqa : ¬ q ∣ a := by
        rintro ⟨b, rfl⟩
        have : q * q ∣ A := ⟨b, by rw [ha]; ring⟩
        exact hq.not_isUnit (hsq q this)
      have hs' : σ 1 A' = (q + 1) * σ 1 a' := by rw [ha']; exact sigma_one_prime_mul hq hqa'
      have hs : σ 1 A = (q + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hq hqa
      have ha'0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hA'0 ha'
      have ha'lt : a' < A' := by
        have h2q : 2 ≤ q := hq.two_le
        have : 0 < a' := Nat.pos_of_ne_zero ha'0
        nlinarith
      have ha'sq : Squarefree a' := hsq'.squarefree_of_dvd ⟨q, by rw [ha']; ring⟩
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨q, by rw [ha]; ring⟩
      have ha'odd : Odd a' := by
        rcases Nat.even_or_odd a' with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd' with ⟨j, hj⟩
          have : A' = 2 * (q * k) := by rw [ha', hk]; ring
          omega
        · exact ho
      have haodd : Odd a := by
        rcases Nat.even_or_odd a with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd with ⟨j, hj⟩
          have : A = 2 * (q * k) := by rw [ha, hk]; ring
          omega
        · exact ho

      have hcancel : a * σ 1 a' = a' * σ 1 a := by
        have hpos : 0 < q * (q + 1) := Nat.mul_pos hq.pos (Nat.succ_pos q)
        have e : q * (q + 1) * (a * σ 1 a') = q * (q + 1) * (a' * σ 1 a) := by
          have := heq
          rw [hs', hs, ha, ha'] at this
          calc q * (q + 1) * (a * σ 1 a') = q * a * ((q + 1) * σ 1 a') := by ring
            _ = q * a' * ((q + 1) * σ 1 a) := this
            _ = q * (q + 1) * (a' * σ 1 a) := by ring
        exact Nat.eq_of_mul_eq_mul_left hpos e
      have := ih a' ha'lt ha'sq ha'odd a hasq haodd hcancel
      rw [ha, ha', this]
    · -- `A' = 1`: then `σ(A) = A`, so `A = 1`
      have hA'1 : A' = 1 := by
        have : 0 < A' := Nat.pos_of_ne_zero hA'0
        omega
      subst hA'1
      rw [sigma_one, Nat.mul_one, Nat.one_mul] at heq
      by_contra hne
      have hA1 : 1 < A := by
        have : 0 < A := Nat.pos_of_ne_zero hA0
        omega
      have := s_pos hA1
      have h2 := sigma_one_eq_s_add A
      omega

theorem eq_of_mul_s_eq {A₁ A₂ : ℕ} (h₁ : Squarefree A₁) (o₁ : Odd A₁)
    (h₂ : Squarefree A₂) (o₂ : Odd A₂) (h : A₁ * s A₂ = A₂ * s A₁) : A₁ = A₂ := by
  apply eq_of_mul_sigma_eq A₂ h₂ o₂ A₁ h₁ o₁
  rw [sigma_one_eq_s_add, sigma_one_eq_s_add, Nat.mul_add, Nat.mul_add, h, Nat.mul_comm A₁ A₂]

end PowerfreeAliquot
end

section
-- Area
namespace PowerfreeAliquot

def G (U V a s : ℚ) : ℚ :=
  if s * U ≤ V * a then U ^ 2 * s / a else 2 * U * V - V ^ 2 * a / s

theorem G_of_low {U V a s : ℚ} (h : s * U ≤ V * a) : G U V a s = U ^ 2 * s / a := by
  simp [G, h]

theorem G_of_high {U V a s : ℚ} (h : ¬ s * U ≤ V * a) :
    G U V a s = 2 * U * V - V ^ 2 * a / s := by
  simp [G, h]

theorem G_nonneg {U V a s : ℚ} (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V) :
    0 ≤ G U V a s := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · rw [G_of_low h]; positivity
  · rw [G_of_high h]
    have h' : V * a < s * U := not_le.1 h
    have hb : V ^ 2 * a / s ≤ U * V := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_lt_mul_of_pos_left h' hV]
    nlinarith [mul_pos hU hV]

theorem G_le {U V a s : ℚ} (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V) :
    G U V a s ≤ 2 * U * V := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · rw [G_of_low h, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h hU.le, mul_pos (mul_pos hU hV) ha]
  · rw [G_of_high h]
    have : 0 ≤ V ^ 2 * a / s := by positivity
    linarith

theorem det_le_G_sub {U V a s a' s' : ℚ}
    (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V)
    (ha' : 0 < a') (ha'U : a' ≤ U) (hs' : 0 < s') (hs'V : s' ≤ V)
    (hdet : 0 < a * s' - a' * s) :
    a * s' - a' * s ≤ G U V a' s' - G U V a s := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · by_cases h' : s' * U ≤ V * a'
    · -- both rays leave through the right side
      rw [G_of_low h, G_of_low h']
      have e : U ^ 2 * s' / a' - U ^ 2 * s / a = U ^ 2 * (a * s' - a' * s) / (a * a') := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos ha ha')]
      have haa : a * a' ≤ U ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 haa) hdet.le]
    · -- the first ray leaves through the right side, the second through the top
      rw [G_of_low h, G_of_high h']
      have h'' : V * a' ≤ s' * U := (not_le.1 h').le
      have e : 2 * U * V - V ^ 2 * a' / s' - U ^ 2 * s / a
          = (2 * U * V * (a * s') - V ^ 2 * a' * a - U ^ 2 * s * s') / (a * s') := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos ha hs')]
      have has' : a * s' ≤ U * V := by nlinarith
      nlinarith [mul_nonneg hdet.le (sub_nonneg.2 has'),
        mul_nonneg (sub_nonneg.2 h'') (sub_nonneg.2 h)]
  · by_cases h' : s' * U ≤ V * a'
    · -- impossible: the first ray is steeper than the diagonal, the second is not
      exfalso
      have h1 : V * a < s * U := not_le.1 h
      nlinarith [mul_pos (sub_pos.2 h1) hs', mul_nonneg (sub_nonneg.2 h') hs.le,
        mul_pos hV hdet]
    · -- both rays leave through the top side
      rw [G_of_high h, G_of_high h']
      have e : 2 * U * V - V ^ 2 * a' / s' - (2 * U * V - V ^ 2 * a / s)
          = V ^ 2 * (a * s' - a' * s) / (s * s') := by
        field_simp
        ring
      rw [e, le_div_iff₀ (mul_pos hs hs')]
      have hss : s * s' ≤ V ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hss) hdet.le]

def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

theorem det_eq_zero_of_slope_eq {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : slope p = slope q) : p.1 * q.2 - q.1 * p.2 = 0 := by
  have hp' : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.1 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold slope at h
  rw [div_eq_div_iff hp' hq'] at h
  have h2 : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast h
  linarith

theorem det_pos_of_slope_lt {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : slope p < slope q) : 0 < p.1 * q.2 - q.1 * p.2 := by
  have hp' : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast hp
  have hq' : (0 : ℚ) < (q.1 : ℚ) := by exact_mod_cast hq
  unfold slope at h
  rw [div_lt_div_iff₀ hp' hq'] at h
  have h2 : p.2 * q.1 < q.2 * p.1 := by exact_mod_cast h
  linarith

theorem card_sub_one_mul_le_G (U V D : ℤ) (S : Finset (ℤ × ℤ)) :
    (∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) →
    ∀ m ∈ S, (∀ x ∈ S, slope x ≤ slope m) →
      (((S.card : ℤ) - 1) * D : ℚ) ≤ G U V m.1 m.2 := by
  refine Finset.induction_on_max_value (motive := fun S : Finset (ℤ × ℤ) =>
    (∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) →
    ∀ m ∈ S, (∀ x ∈ S, slope x ≤ slope m) →
      (((S.card : ℤ) - 1) * D : ℚ) ≤ G U V m.1 m.2) slope S ?_ ?_
  · intro _ _ m hm
    exact absurd hm (Finset.notMem_empty m)
  · intro a S' haS' hmax ih hbox hdet m hm hmmax
    have hbox' : ∀ p ∈ S', 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V :=
      fun p hp => hbox p (Finset.mem_insert_of_mem hp)
    have hdet' : ∀ p ∈ S', ∀ q ∈ S', p ≠ q →
        p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2 :=
      fun p hp q hq hpq =>
        hdet p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq
    have haS : a ∈ insert a S' := Finset.mem_insert_self a S'
    obtain ⟨ha1, ha1U, ha2, ha2V⟩ := hbox a haS

    have hma : m = a := by
      by_contra hne
      have hmS' : m ∈ S' := by
        rcases Finset.mem_insert.1 hm with h | h
        · exact absurd h hne
        · exact h
      have h1 : slope m ≤ slope a := hmax m hmS'
      have h2 : slope a ≤ slope m := hmmax a haS
      have heq : slope m = slope a := le_antisymm h1 h2
      have hm1 : 0 < m.1 := (hbox m hm).1
      exact (hdet m hm a haS hne).1 (det_eq_zero_of_slope_eq hm1 ha1 heq)
    subst hma
    have hcard : (insert m S').card = S'.card + 1 := Finset.card_insert_of_notMem haS'
    rw [hcard]
    have hGm : (0 : ℚ) ≤ G U V m.1 m.2 :=
      G_nonneg (by exact_mod_cast ha1) (by exact_mod_cast ha1U)
        (by exact_mod_cast ha2) (by exact_mod_cast ha2V)
    rcases S'.eq_empty_or_nonempty with hS' | hS'
    · subst hS'
      simpa using hGm
    · -- let `m'` be the steepest point of `S'`
      obtain ⟨m', hm'S', hm'max⟩ := Finset.exists_max_image S' slope hS'
      have hm'ins : m' ∈ insert m S' := Finset.mem_insert_of_mem hm'S'
      obtain ⟨hb1, hb1U, hb2, hb2V⟩ := hbox m' hm'ins
      have hne : m' ≠ m := by
        rintro rfl
        exact haS' hm'S'
      have hslope : slope m' < slope m := by
        refine lt_of_le_of_ne (hmax m' hm'S') ?_
        intro heq
        exact (hdet m' hm'ins m haS hne).1 (det_eq_zero_of_slope_eq hb1 ha1 heq)
      have hpos : 0 < m'.1 * m.2 - m.1 * m'.2 := det_pos_of_slope_lt hb1 ha1 hslope
      have hdvd : D ∣ m'.1 * m.2 - m.1 * m'.2 := (hdet m' hm'ins m haS hne).2
      have hge : D ≤ m'.1 * m.2 - m.1 * m'.2 := Int.le_of_dvd hpos hdvd
      have hgeQ : (D : ℚ) ≤ (m'.1 : ℚ) * (m.2 : ℚ) - (m.1 : ℚ) * (m'.2 : ℚ) := by
        exact_mod_cast hge
      have hposQ : (0 : ℚ) < (m'.1 : ℚ) * (m.2 : ℚ) - (m.1 : ℚ) * (m'.2 : ℚ) := by
        exact_mod_cast hpos
      have hkey := det_le_G_sub (U := (U : ℚ)) (V := (V : ℚ))
        (a := (m'.1 : ℚ)) (s := (m'.2 : ℚ)) (a' := (m.1 : ℚ)) (s' := (m.2 : ℚ))
        (by exact_mod_cast hb1) (by exact_mod_cast hb1U)
        (by exact_mod_cast hb2) (by exact_mod_cast hb2V)
        (by exact_mod_cast ha1) (by exact_mod_cast ha1U)
        (by exact_mod_cast ha2) (by exact_mod_cast ha2V) hposQ
      have hih := ih hbox' hdet' m' hm'S' hm'max
      push_cast
      push_cast at hih
      linarith

theorem card_le_of_det (S : Finset (ℤ × ℤ)) (U V D : ℤ) (hD : 0 < D)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hbox : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
    (hdet : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) :
    ((S.card : ℤ) - 1) * D ≤ 2 * U * V := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have : 0 ≤ 2 * U * V := by positivity
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_mul, one_mul]
    linarith
  · obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S slope hS
    obtain ⟨h1, h1U, h2, h2V⟩ := hbox m hmS
    have hlow := card_sub_one_mul_le_G U V D S hbox hdet m hmS hmmax
    have hup : G U V m.1 m.2 ≤ 2 * (U : ℚ) * (V : ℚ) :=
      G_le (by exact_mod_cast h1) (by exact_mod_cast h1U)
        (by exact_mod_cast h2) (by exact_mod_cast h2V)
    have : (((S.card : ℤ) - 1) * D : ℚ) ≤ 2 * (U : ℚ) * (V : ℚ) := le_trans hlow hup
    exact_mod_cast this

end PowerfreeAliquot
end

section
-- Counting
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem card_mul_sq_le {r B U V : ℕ} (hr : r.Prime) (hB : ¬ r ∣ σ 1 B) (𝒜 : Finset ℕ)
    (h𝒜 : ∀ A ∈ 𝒜, 1 < A ∧ A ≤ U ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A ≤ V ∧
      r ^ 2 ∣ s (A * B)) :
    𝒜.card * r ^ 2 ≤ 2 * U * V + r ^ 2 := by

  set f : ℕ → ℤ × ℤ := fun A => ((A : ℤ), (s A : ℤ)) with hf
  have hinj : Function.Injective f := by
    intro A₁ A₂ h
    have : (A₁ : ℤ) = (A₂ : ℤ) := congrArg Prod.fst h
    exact_mod_cast this
  have hcard : (𝒜.image f).card = 𝒜.card := Finset.card_image_of_injective 𝒜 hinj
  have hD : (0 : ℤ) < (r : ℤ) ^ 2 := by
    have : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
    positivity
  have hcop : IsCoprime (σ 1 B : ℤ) ((r : ℤ) ^ 2) := by
    have h1 : Nat.Coprime (σ 1 B) (r ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hr).2 hB).symm
    have h2 := Nat.isCoprime_iff_coprime.2 h1
    simpa using h2
  have hbox : ∀ p ∈ 𝒜.image f, 0 < p.1 ∧ p.1 ≤ (U : ℤ) ∧ 0 < p.2 ∧ p.2 ≤ (V : ℤ) := by
    intro p hp
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, hU, -, -, -, hV, -⟩ := h𝒜 A hA
    have hs : 0 < s A := s_pos h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℤ) < (A : ℤ); exact_mod_cast (by omega : 0 < A)
    · show (A : ℤ) ≤ (U : ℤ); exact_mod_cast hU
    · show (0 : ℤ) < (s A : ℤ); exact_mod_cast hs
    · show (s A : ℤ) ≤ (V : ℤ); exact_mod_cast hV
  have hdet : ∀ p ∈ 𝒜.image f, ∀ q ∈ 𝒜.image f, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ (r : ℤ) ^ 2 ∣ p.1 * q.2 - q.1 * p.2 := by
    intro p hp q hq hpq
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨-, -, o₁, sq₁, c₁, -, d₁⟩ := h𝒜 A₁ hA₁
    obtain ⟨-, -, o₂, sq₂, c₂, -, d₂⟩ := h𝒜 A₂ hA₂
    have hne : A₁ ≠ A₂ := fun h => hpq (by rw [h])
    refine ⟨?_, ?_⟩
    · -- nonzero: distinct slopes
      show (A₁ : ℤ) * (s A₂ : ℤ) - (A₂ : ℤ) * (s A₁ : ℤ) ≠ 0
      intro h0
      have h1 : (A₁ : ℤ) * (s A₂ : ℤ) = (A₂ : ℤ) * (s A₁ : ℤ) := by linarith
      have h2 : A₁ * s A₂ = A₂ * s A₁ := by exact_mod_cast h1
      exact hne (eq_of_mul_s_eq sq₁ o₁ sq₂ o₂ h2)
    · -- divisible by `r²`: the determinant step
      show (r : ℤ) ^ 2 ∣ (A₁ : ℤ) * (s A₂ : ℤ) - (A₂ : ℤ) * (s A₁ : ℤ)
      have e₁ : ((r : ℤ) ^ 2) ∣ (A₁ : ℤ) * (s B : ℤ) + (s A₁ : ℤ) * (σ 1 B : ℤ) := by
        have := Int.natCast_dvd_natCast.2 d₁
        rw [s_mul_of_coprime c₁] at this
        simpa using this
      have e₂ : ((r : ℤ) ^ 2) ∣ (A₂ : ℤ) * (s B : ℤ) + (s A₂ : ℤ) * (σ 1 B : ℤ) := by
        have := Int.natCast_dvd_natCast.2 d₂
        rw [s_mul_of_coprime c₂] at this
        simpa using this
      exact det_dvd_of_dvd e₁ e₂ hcop
  have hmain := card_le_of_det (𝒜.image f) (U : ℤ) (V : ℤ) ((r : ℤ) ^ 2) hD
    (by positivity) (by positivity) hbox hdet
  rw [hcard] at hmain
  have : (𝒜.card : ℤ) * (r : ℤ) ^ 2 ≤ 2 * (U : ℤ) * (V : ℤ) + (r : ℤ) ^ 2 := by linarith
  exact_mod_cast this

end PowerfreeAliquot
end

section
-- LargePrimes
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem sigma_one_le_mul_self (n : ℕ) : σ 1 n ≤ n * n := by
  rw [sigma_one_apply]
  calc ∑ d ∈ n.divisors, d ≤ ∑ _d ∈ n.divisors, n :=
        Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = n.divisors.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n (Nat.card_divisors_le_self n)

theorem card_primeFactors_le_log {M : ℕ} (hM : M ≠ 0) : M.primeFactors.card ≤ Nat.log 2 M := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)

theorem log_two_mul_self_le (N : ℕ) : Nat.log 2 (N * N) ≤ 2 * Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : N * N < 2 ^ (2 * Nat.log 2 N + 2) := by
      calc N * N < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ (2 * Nat.log 2 N + 2) := by rw [← pow_add]; congr 1; ring
    have h3 := Nat.log_lt_of_lt_pow (Nat.mul_pos h h).ne' h2
    omega

theorem card_le_of_sq_dvd (N R : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ d, R ≤ d ∧ d ^ 2 ∣ n) :
    S.card ≤ ∑ d ∈ Icc R N, N / d ^ 2 := by
  classical
  have hsub : S ⊆ (Icc R N).biUnion (fun d => (Ioc 0 N).filter (fun x => d ^ 2 ∣ x)) := by
    intro n hn
    obtain ⟨h1, hN, d, hRd, hd⟩ := hS n hn
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
      omega
    have hdn : d ≤ n := by
      have h2 : d ^ 2 ≤ n := Nat.le_of_dvd (by omega) hd
      have h3 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      omega
    refine Finset.mem_biUnion.2 ⟨d, Finset.mem_Icc.2 ⟨hRd, by omega⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hN⟩, hd⟩
  calc S.card ≤ ((Icc R N).biUnion (fun d => (Ioc 0 N).filter (fun x => d ^ 2 ∣ x))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Icc R N, ((Ioc 0 N).filter (fun x => d ^ 2 ∣ x)).card := Finset.card_biUnion_le
    _ = ∑ d ∈ Icc R N, N / d ^ 2 := by
        apply Finset.sum_congr rfl
        intro d _
        exact Nat.Ioc_filter_dvd_card_eq_div N (d ^ 2)

theorem card_le_of_prime_dvd_once (N R : ℕ) (hR : 0 < R) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧
      ∃ r, r.Prime ∧ R ≤ r ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r ∣ s n) :
    S.card ≤ (N / R) * (2 * Nat.log 2 N + 2) := by
  classical
  set T : Finset ℕ :=
    (Icc 1 (N / R)).biUnion (fun m => (σ 1 m).primeFactors.image (fun r => r * m)) with hT
  have hsub : S ⊆ T := by
    intro n hn
    obtain ⟨h1, hN, r, hr, hRr, hrn, hr2, hrs⟩ := hS n hn
    obtain ⟨m, rfl⟩ := hrn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at h1
    have hrm : ¬ r ∣ m := by
      rintro ⟨c, rfl⟩
      exact hr2 ⟨c, by ring⟩
    have hsig : r ∣ σ 1 m := dvd_sigma_of_dvd_s_prime_mul hr hrm hrs
    have hmle : m ≤ N / R := by
      rw [Nat.le_div_iff_mul_le hR]
      calc m * R ≤ m * r := Nat.mul_le_mul_left m hRr
        _ = r * m := Nat.mul_comm m r
        _ ≤ N := hN
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, hmle⟩, ?_⟩
    refine Finset.mem_image.2 ⟨r, ?_, rfl⟩
    exact Nat.mem_primeFactors.2 ⟨hr, hsig, (sigma_pos 1 m hm0).ne'⟩
  have hcardT : T.card ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := by
    calc T.card ≤ ∑ m ∈ Icc 1 (N / R), ((σ 1 m).primeFactors.image (fun r => r * m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hm1, hmle⟩ := Finset.mem_Icc.1 hm
          have hm0 : m ≠ 0 := by omega
          have hmN : m ≤ N := le_trans hmle (Nat.div_le_self N R)
          have h1 : ((σ 1 m).primeFactors.image (fun r => r * m)).card ≤ (σ 1 m).primeFactors.card :=
            Finset.card_image_le
          have h2 : (σ 1 m).primeFactors.card ≤ Nat.log 2 (σ 1 m) :=
            card_primeFactors_le_log (sigma_pos 1 m hm0).ne'
          have h3 : Nat.log 2 (σ 1 m) ≤ Nat.log 2 (N * N) :=
            Nat.log_mono_right (le_trans (sigma_one_le_mul_self m) (Nat.mul_le_mul hmN hmN))
          have h4 := log_two_mul_self_le N
          omega
  calc S.card ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := hcardT
    _ = (N / R) * (2 * Nat.log 2 N + 2) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
        simp

theorem card_le_of_factorization_fixed {N r B γ : ℕ} (hr : r.Prime) (hB : 0 < B) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
      ∃ A, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A * γ ≤ r) :
    S.card ≤ 2 * (N / B) * (r / γ) / r ^ 2 + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with hS0 | ⟨n₀, hn₀⟩
  · subst hS0; simp

  have hσB : ¬ r ∣ σ 1 B := by
    obtain ⟨-, hrn, hr2, A, hnA, -, -, -, hcop, -⟩ := hS n₀ hn₀
    have hrs : r ∣ s n₀ := Dvd.dvd.trans (dvd_pow_self r (by norm_num)) hr2
    have h1 : ¬ r ∣ σ 1 n₀ := not_dvd_sigma_of_dvd_s hrs hrn
    rw [hnA] at h1
    exact not_dvd_sigma_right hcop h1

  have hinj : Set.InjOn (fun n => n / B) (S : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ heq
    obtain ⟨-, -, -, A₁, hA₁, -⟩ := hS n₁ h₁
    obtain ⟨-, -, -, A₂, hA₂, -⟩ := hS n₂ h₂
    have e1 : n₁ / B = A₁ := by rw [hA₁]; exact Nat.mul_div_cancel A₁ hB
    have e2 : n₂ / B = A₂ := by rw [hA₂]; exact Nat.mul_div_cancel A₂ hB
    have : A₁ = A₂ := by
      have h := heq
      simp only [] at h
      rw [e1, e2] at h
      exact h
    rw [hA₁, hA₂, this]
  have hcard : (S.image (fun n => n / B)).card = S.card := Finset.card_image_of_injOn hinj
  have hprop : ∀ A ∈ S.image (fun n => n / B),
      1 < A ∧ A ≤ N / B ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A ≤ r / γ ∧
        r ^ 2 ∣ s (A * B) := by
    intro A hA
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨hnN, -, hr2, A', hnA, h1, hodd, hsq, hcop, hsA⟩ := hS n hn
    have e : n / B = A' := by rw [hnA]; exact Nat.mul_div_cancel A' hB
    simp only [e]
    refine ⟨h1, ?_, hodd, hsq, hcop, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hB, ← hnA]; exact hnN
    · rw [Nat.le_div_iff_mul_le hγ]; exact hsA
    · rw [← hnA]; exact hr2
  have hmain := card_mul_sq_le hr hσB (S.image (fun n => n / B)) hprop
  rw [hcard] at hmain
  have hr2pos : 0 < r ^ 2 := pow_pos hr.pos 2
  have : S.card ≤ (2 * (N / B) * (r / γ) + r ^ 2) / r ^ 2 := by
    rw [Nat.le_div_iff_mul_le hr2pos]; exact hmain
  rwa [Nat.add_div_right _ hr2pos] at this

theorem card_le_of_factorization {N r β γ : ℕ} (hr : r.Prime) (hβ : 0 < β) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
      ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
        s A * γ ≤ r) :
    S.card ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
  classical
  set F : ℕ → Finset ℕ := fun B => S.filter (fun n =>
    ∃ A, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A * γ ≤ r) with hF
  have hrβ : 0 < r * β := Nat.mul_pos hr.pos hβ
  have hsub : S ⊆ (Icc 1 (N / (r * β))).biUnion F := by
    intro n hn
    obtain ⟨h1, hN, -, -, A, B, hnA, hA1, hodd, hsq, hcop, hAβ, hsA⟩ := hS n hn
    have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hnA
      omega
    have hBle : B ≤ N / (r * β) := by
      rw [Nat.le_div_iff_mul_le hrβ]
      calc B * (r * β) ≤ B * A := Nat.mul_le_mul_left B hAβ.le
        _ = A * B := Nat.mul_comm B A
        _ = n := hnA.symm
        _ ≤ N := hN
    refine Finset.mem_biUnion.2 ⟨B, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hB0, hBle⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hn, A, hnA, hA1, hodd, hsq, hcop, hsA⟩
  calc S.card ≤ ((Icc 1 (N / (r * β))).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ B ∈ Icc 1 (N / (r * β)), (F B).card := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro B hB
        have hBpos : 0 < B := (Finset.mem_Icc.1 hB).1
        apply card_le_of_factorization_fixed hr hBpos hγ (F B)
        intro n hn
        obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
        obtain ⟨-, hN, hrn, hr2, -⟩ := hS n hnS
        exact ⟨hN, hrn, hr2, hex⟩

def largePrimeBound (N R₁ β γ : ℕ) : ℕ :=
  (∑ d ∈ Icc R₁ N, N / d ^ 2) + (N / R₁) * (2 * Nat.log 2 N + 2)
    + ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1)

theorem card_large_primes_le {N R₁ β γ : ℕ} (hR₁ : 0 < R₁) (hβ : 0 < β) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N ∧ ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n ∧
      (¬ r ∣ n → ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
        s A * γ ≤ r)) :
    S.card ≤ largePrimeBound N R₁ β γ := by
  classical

  set S₁ : Finset ℕ := S.filter (fun n => ∃ d, R₁ ≤ d ∧ d ^ 2 ∣ n) with hS₁
  set S₂ : Finset ℕ := S.filter (fun n =>
    ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r ∣ s n) with hS₂
  set S₃ : ℕ → Finset ℕ := fun r => S.filter (fun n => ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
    ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
      s A * γ ≤ r) with hS₃
  set P : Finset ℕ := (Icc R₁ N).filter Nat.Prime with hP
  have hsub : S ⊆ S₁ ∪ S₂ ∪ P.biUnion S₃ := by
    intro n hn
    obtain ⟨h2, hN, r, hr, hRr, hr2, hfac⟩ := hS n hn
    by_cases hc1 : r ^ 2 ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hn, r, hRr, hc1⟩))
    · by_cases hc2 : r ∣ n
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn, ?_⟩))
        exact ⟨r, hr, hRr, hc2, hc1, Dvd.dvd.trans (dvd_pow_self r (by norm_num)) hr2⟩
      · -- `r ≤ N`, because `r² ≤ s(n) ≤ σ(n) ≤ n² ≤ N²`
        have hspos : 0 < s n := s_pos (by omega)
        have h1 : r ^ 2 ≤ s n := Nat.le_of_dvd hspos hr2
        have h3 : s n ≤ N * N :=
          le_trans (s_le_sigma_one n) (le_trans (sigma_one_le_mul_self n) (Nat.mul_le_mul hN hN))
        have hrN : r ≤ N := by
          by_contra hlt
          have hlt' : N < r := not_le.1 hlt
          have : N * N < r * r := Nat.mul_lt_mul'' hlt' hlt'
          nlinarith
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, ?_, ?_⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hRr, hrN⟩, hr⟩
        · exact Finset.mem_filter.2 ⟨hn, hc2, hr2, hfac hc2⟩
  have hc1 : S₁.card ≤ ∑ d ∈ Icc R₁ N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N R₁ S₁
    intro n hn
    obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
    obtain ⟨h2, hN, -⟩ := hS n hnS
    exact ⟨by omega, hN, hex⟩
  have hc2 : S₂.card ≤ (N / R₁) * (2 * Nat.log 2 N + 2) := by
    apply card_le_of_prime_dvd_once N R₁ hR₁ S₂
    intro n hn
    obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
    obtain ⟨h2, hN, -⟩ := hS n hnS
    exact ⟨by omega, hN, hex⟩
  have hc3 : (P.biUnion S₃).card ≤
      ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
    calc (P.biUnion S₃).card ≤ ∑ r ∈ P, (S₃ r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ P, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro r hrP
          have hr : r.Prime := (Finset.mem_filter.1 hrP).2
          apply card_le_of_factorization hr hβ hγ (S₃ r)
          intro n hn
          obtain ⟨hnS, hrn, hr2, hex⟩ := Finset.mem_filter.1 hn
          obtain ⟨h2, hN, -⟩ := hS n hnS
          exact ⟨by omega, hN, hrn, hr2, hex⟩
      _ ≤ ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  unfold largePrimeBound
  calc S.card ≤ (S₁ ∪ S₂ ∪ P.biUnion S₃).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + (P.biUnion S₃).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card + (P.biUnion S₃).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3

end PowerfreeAliquot
end

section
-- PropLarge
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem card_largePrimes_le {Z κ N n : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) (hNZ : N < Z ^ (κ + 1)) :
    (largePrimes Z n).card ≤ κ := by
  by_contra h
  have h1 : κ + 1 ≤ (largePrimes Z n).card := by omega
  have hZpos : 0 < Z := by
    rcases Nat.eq_zero_or_pos Z with h0 | h0
    · subst h0
      simp at hNZ
    · exact h0
  have h2 : Z ^ (largePrimes Z n).card ≤ ∏ p ∈ largePrimes Z n, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (mem_largePrimes.1 hp).2.2.2)
  have h3 : ∏ p ∈ largePrimes Z n, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (mem_largePrimes.1 hp).1.prime)
      (fun p hp => (mem_largePrimes.1 hp).2.1)
  have h4 : ∏ p ∈ largePrimes Z n, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3
  have h5 : Z ^ (κ + 1) ≤ Z ^ (largePrimes Z n).card := Nat.pow_le_pow_right hZpos h1
  omega

theorem card_good_large_primes_le {N Z Y₁ Y₂ Θ Ω κ β γ R₁ R₂ : ℕ}
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hβ : 0 < β) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω) (hR₁pos : 0 < R₁) (hR₁ : 2 * κ * γ ≤ R₁)
    (hR₂ : N * Nat.log 2 N < (R₂ + 1) ^ 2)
    (hY₂ : R₂ * β ≤ Y₂) (hY₁ : Y₁ * R₂ ≤ Θ * (2 * κ * γ))
    (hNZ : N < Z ^ (κ + 1))
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N ∧ IsGood Z Y₁ Y₂ Θ Ω n ∧
      ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n) :
    S.card ≤ largePrimeBound N R₁ β γ := by
  apply card_large_primes_le hR₁pos hβ hγ S
  intro n hn
  obtain ⟨h2, hnN, hgood, r, hr, hRr, hr2⟩ := hS n hn
  refine ⟨h2, hnN, r, hr, hRr, hr2, fun _ => ?_⟩
  have hn0 : n ≠ 0 := by omega

  have hrR₂ : r ≤ R₂ := by
    have h3 : r ^ 2 ≤ s n := Nat.le_of_dvd (s_pos (by omega)) hr2
    have h4 : s n ≤ n * Nat.log 2 n := s_le_mul_log n
    have h5 : n * Nat.log 2 n ≤ N * Nat.log 2 N :=
      Nat.mul_le_mul hnN (Nat.log_mono_right hnN)
    by_contra hlt
    have h6 : R₂ + 1 ≤ r := by omega
    have h7 : (R₂ + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h6 2
    omega
  exact exists_factorization hZ hκ hγ hΘ hΩ hgood (card_largePrimes_le hn0 hnN hNZ)
    (le_trans hR₁ hRr) (le_trans (Nat.mul_le_mul_right β hrR₂) hY₂)
    (le_trans (Nat.mul_le_mul_left Y₁ hrR₂) hY₁)

end PowerfreeAliquot
end

section
-- Exceptional
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

def smoothPart (Z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p < Z), p ^ n.factorization p

theorem smoothPart_pos (Z n : ℕ) : 0 < smoothPart Z n :=
  Finset.prod_pos (fun _ hp => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _)

theorem smoothPart_mul_rough {Z n : ℕ} (hn : n ≠ 0) :
    n = smoothPart Z n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z), p ^ n.factorization p := by
  unfold smoothPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_primeFactors_pow_factorization hn

theorem smoothPart_dvd {Z n : ℕ} (hn : n ≠ 0) : smoothPart Z n ∣ n :=
  Dvd.intro _ (smoothPart_mul_rough hn).symm

theorem eq_smoothPart_mul_prod_largePrimes {Z n : ℕ} (hn : n ≠ 0)
    (hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) :
    n = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := by
  have h2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z), p ^ n.factorization p =
      ∏ p ∈ largePrimes Z n, p := by
    have hset : n.primeFactors.filter (fun p => ¬ p < Z) = largePrimes Z n := by
      ext p
      simp [largePrimes, not_lt]
    rw [hset]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpp, hpn, -, hZp⟩ := mem_largePrimes.1 hp
    have h3 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn).1 hpn
    have h4 : ¬ 2 ≤ n.factorization p := fun h5 =>
      hG1 p hpp hZp ((hpp.pow_dvd_iff_le_factorization hn).2 h5)
    have h6 : n.factorization p = 1 := by omega
    rw [h6, pow_one]
  calc n = smoothPart Z n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z),
        p ^ n.factorization p := smoothPart_mul_rough hn
    _ = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := by rw [h2]

theorem card_smoothPart_gt_le {N Z μ : ℕ} (hZ : 2 ≤ Z) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ Z ^ μ < smoothPart Z n) :
    μ * S.card ≤ 4 * N + 4 * Z := by
  classical
  have hDpos : 0 < ∏ n ∈ S, smoothPart Z n := Finset.prod_pos (fun n _ => smoothPart_pos Z n)

  have hlow : (Z ^ μ) ^ S.card ≤ ∏ n ∈ S, smoothPart Z n :=
    Finset.pow_card_le_prod _ _ _ (fun n hn => (hS n hn).2.2.le)

  have hDfact : (∏ n ∈ S, smoothPart Z n) ∣ N.factorial := by
    have h1 : (∏ n ∈ S, smoothPart Z n) ∣ ∏ n ∈ S, n :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun n hn => smoothPart_dvd (by
        have h2 := (hS n hn).1
        omega))
    have hsub : S ⊆ Ico 1 (N + 1) := by
      intro n hn
      obtain ⟨h3, h4, -⟩ := hS n hn
      exact Finset.mem_Ico.2 ⟨h3, by omega⟩
    have h2 : (∏ n ∈ S, n) ∣ ∏ n ∈ Ico 1 (N + 1), n :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_Ico_id_eq_factorial] at h2
    exact h1.trans h2

  have hDdvd : (∏ n ∈ S, smoothPart Z n) ∣ Z.factorial ^ (4 * (N / Z + 1)) := by
    rw [← Nat.factorization_prime_le_iff_dvd hDpos.ne' (pow_ne_zero _ (Nat.factorial_ne_zero Z))]
    intro p hp
    rw [Nat.factorization_pow]
    change (∏ n ∈ S, smoothPart Z n).factorization p ≤
      4 * (N / Z + 1) * Z.factorial.factorization p
    by_cases hpZ : p < Z
    · have h1 : (∏ n ∈ S, smoothPart Z n).factorization p ≤ N.factorial.factorization p :=
        (Nat.factorization_prime_le_iff_dvd hDpos.ne' (Nat.factorial_ne_zero N)).2 hDfact p hp
      have h2 : N.factorial.factorization p ≤ N / (p - 1) :=
        Nat.factorization_factorial_le_div_pred hp N
      have h3 : Z / p ≤ Z.factorial.factorization p := by
        rw [Nat.factorization_factorial hp (b := Nat.log p Z + 2) (by omega)]
        have hmem : 1 ∈ Finset.Ico 1 (Nat.log p Z + 2) := Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩
        calc Z / p = Z / p ^ 1 := by rw [pow_one]
          _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p Z + 2), Z / p ^ i :=
              Finset.single_le_sum (f := fun i => Z / p ^ i) (fun i _ => Nat.zero_le _) hmem
      have h4 : N / (p - 1) ≤ 4 * (N / Z + 1) * (Z / p) := by
        apply Nat.div_le_of_le_mul
        obtain ⟨c, hc⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        have hc1 : 1 ≤ c := by have := hp.two_le; omega
        have hf : 1 ≤ Z / p := Nat.div_pos hpZ.le hp.pos
        have ha : N < Z * (N / Z + 1) := Nat.lt_mul_div_succ N (by omega)
        have hb : Z < p * (Z / p + 1) := Nat.lt_mul_div_succ Z hp.pos
        have hcsub : p - 1 = c := by omega
        rw [hcsub]
        obtain ⟨f, hfeq⟩ : ∃ f, f = Z / p := ⟨_, rfl⟩
        obtain ⟨a, haeq⟩ : ∃ a, a = N / Z + 1 := ⟨_, rfl⟩
        rw [← hfeq] at hf hb ⊢
        rw [← haeq] at ha ⊢
        rw [hc] at hb
        have hcf : 1 ≤ c * f := Nat.mul_pos hc1 hf
        have hcf1 : c ≤ c * f := Nat.le_mul_of_pos_right c hf
        have hcf2 : f ≤ c * f := Nat.le_mul_of_pos_left f hc1
        have h10 : Z ≤ 4 * (c * f) := by nlinarith
        calc N ≤ Z * a := ha.le
          _ ≤ 4 * (c * f) * a := Nat.mul_le_mul_right a h10
          _ = c * (4 * a * f) := by ring
      calc (∏ n ∈ S, smoothPart Z n).factorization p ≤ N / (p - 1) := h1.trans h2
        _ ≤ 4 * (N / Z + 1) * (Z / p) := h4
        _ ≤ 4 * (N / Z + 1) * Z.factorial.factorization p := Nat.mul_le_mul_left _ h3
    · have h1 : (∏ n ∈ S, smoothPart Z n).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpD
        obtain ⟨n, -, hpn⟩ := hp.prime.exists_mem_finset_dvd hpD
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpn
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
        have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
        have h2 : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).1 hpq'
        have h3 := (Finset.mem_filter.1 hq).2
        omega
      rw [h1]
      exact Nat.zero_le _
  have h5 : ∏ n ∈ S, smoothPart Z n ≤ Z.factorial ^ (4 * (N / Z + 1)) :=
    Nat.le_of_dvd (pow_pos (Nat.factorial_pos Z) _) hDdvd
  have h6 : Z.factorial ^ (4 * (N / Z + 1)) ≤ (Z ^ Z) ^ (4 * (N / Z + 1)) :=
    Nat.pow_le_pow_left (Nat.factorial_le_pow Z) _
  have h7 : Z ^ (μ * S.card) ≤ Z ^ (Z * (4 * (N / Z + 1))) := by
    calc Z ^ (μ * S.card) = (Z ^ μ) ^ S.card := by rw [pow_mul]
      _ ≤ ∏ n ∈ S, smoothPart Z n := hlow
      _ ≤ Z.factorial ^ (4 * (N / Z + 1)) := h5
      _ ≤ (Z ^ Z) ^ (4 * (N / Z + 1)) := h6
      _ = Z ^ (Z * (4 * (N / Z + 1))) := by rw [← pow_mul]
  have h8 : μ * S.card ≤ Z * (4 * (N / Z + 1)) := (Nat.pow_le_pow_iff_right (by omega)).1 h7
  have h9 : Z * (N / Z) ≤ N := Nat.mul_div_le N Z
  nlinarith

theorem card_not_g2_le {N Z Θ W μ : ℕ} (hZ : 2 ≤ Z) (hΘ : Θ * Z ^ μ * W ≤ N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ N < n * W ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      ∏ p ∈ largePrimes Z n, p < Θ) :
    μ * S.card ≤ 4 * N + 4 * Z := by
  apply card_smoothPart_gt_le hZ S
  intro n hn
  obtain ⟨hn1, hnN, hW, hG1, hT⟩ := hS n hn
  refine ⟨hn1, hnN, ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfac := eq_smoothPart_mul_prod_largePrimes hn0 hG1
  by_contra hle
  have hle' : smoothPart Z n ≤ Z ^ μ := not_lt.1 hle
  have h1 : n ≤ Z ^ μ * ∏ p ∈ largePrimes Z n, p := by
    calc n = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := hfac
      _ ≤ Z ^ μ * ∏ p ∈ largePrimes Z n, p := Nat.mul_le_mul_right _ hle'
  have h2 : Z ^ μ * ∏ p ∈ largePrimes Z n, p ≤ Z ^ μ * Θ := Nat.mul_le_mul_left _ hT.le
  have h3 : n * W ≤ Z ^ μ * Θ * W := Nat.mul_le_mul_right W (h1.trans h2)
  have h4 : Z ^ μ * Θ * W = Θ * Z ^ μ * W := by ring
  omega

theorem card_not_g3_le (N Y₁ Y₂ : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂) :
    S.card ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p := by
  classical
  have hsub : S ⊆ ((Icc Y₁ Y₂).filter Nat.Prime).biUnion
      (fun p => (Ioc 0 N).filter (fun x => p ∣ x)) := by
    intro n hn
    obtain ⟨hn1, hnN, p, hp, hpn, h1, h2⟩ := hS n hn
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnN⟩, hpn⟩⟩
  calc S.card ≤ (((Icc Y₁ Y₂).filter Nat.Prime).biUnion
        (fun p => (Ioc 0 N).filter (fun x => p ∣ x))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, ((Ioc 0 N).filter (fun x => p ∣ x)).card :=
        Finset.card_biUnion_le
    _ = ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p :=
        Finset.sum_congr rfl (fun p _ => Nat.Ioc_filter_dvd_card_eq_div N p)

def nearPrimes (Z N Ω R : ℕ) : Finset ℕ :=
  (Icc Z N).filter (fun q => q.Prime ∧ R < Ω * q ∧ q < Ω * R)

theorem cast_div_le_mul_one_div (a q : ℕ) : ((a / q : ℕ) : ℚ) ≤ (a : ℚ) * ((1 : ℚ) / q) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp
  · have h1 : ((a / q * q : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.div_mul_le_self a q
    have hq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast h
    rw [mul_one_div, le_div_iff₀ hq]
    push_cast at h1
    exact h1

theorem card_rough_squarefree_divisors_le {N Z κ x : ℕ} (hNZ : N < Z ^ (κ + 1))
    (hx : x ≠ 0) (hxN : x ≤ N) (D : Finset ℕ)
    (hD : ∀ R ∈ D, R ∣ x ∧ Squarefree R ∧ ∀ p, p.Prime → p ∣ R → Z ≤ p) :
    D.card ≤ 2 ^ κ := by
  classical
  have hmaps : Set.MapsTo (fun R : ℕ => R.primeFactors) (D : Set ℕ)
      ((largePrimes Z x).powerset : Set (Finset ℕ)) := by
    intro R hR
    obtain ⟨hRx, -, hRZ⟩ := hD R hR
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpR : p ∣ R := Nat.dvd_of_mem_primeFactors hp
    exact mem_largePrimes.2 ⟨hpp, hpR.trans hRx, hx, hRZ p hpp hpR⟩
  have hinj : Set.InjOn (fun R : ℕ => R.primeFactors) (D : Set ℕ) := by
    intro R₁ h₁ R₂ h₂ heq
    have e₁ := Nat.prod_primeFactors_of_squarefree (hD R₁ h₁).2.1
    have e₂ := Nat.prod_primeFactors_of_squarefree (hD R₂ h₂).2.1
    have heq' : R₁.primeFactors = R₂.primeFactors := heq
    rw [← e₁, ← e₂, heq']
  calc D.card ≤ ((largePrimes Z x).powerset).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ (largePrimes Z x).card := Finset.card_powerset _
    _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (card_largePrimes_le hx hxN hNZ)

theorem card_not_g4_le {N Z Ω κ : ℕ} {ε : ℚ} (hZ : 2 < Z) (hNZ : N < Z ^ (κ + 1))
    (hε : ∀ R, 1 ≤ R → R ≤ N → ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ ε)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
        q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q) :
    (S.card : ℚ) ≤ ε * 2 ^ κ * N := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨h2, h3, -⟩ := hS n hn
      omega
    rw [hSe, hN0]
    simp
  have hε0 : 0 ≤ ε :=
    le_trans (Finset.sum_nonneg (fun q _ => by positivity)) (hε 1 (le_refl 1) hNpos)

  set 𝓡 : Finset ℕ :=
    (Icc 1 N).filter (fun R => Squarefree R ∧ ∀ p, p.Prime → p ∣ R → Z ≤ p) with h𝓡

  have hsub : S ⊆ 𝓡.biUnion (fun R => (nearPrimes Z N Ω R).biUnion
      (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))) := by
    intro n hn
    obtain ⟨hn1, hnN, hG1, q, hq, T, hT, h1, h2⟩ := hS n hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨hqp, hqn, -, hZq⟩ := mem_largePrimes.1 hq
    have hTsub : T ⊆ largePrimes Z n := fun p hp => (Finset.mem_erase.1 (hT hp)).2
    have hqT : q ∉ T := fun h => (Finset.mem_erase.1 (hT h)).1 rfl
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_largePrimes.1 (hTsub hp)).1
    have hRpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTprime p hp).pos)

    have hqR : q * ∏ p ∈ T, p ∣ n := by
      have h3 : ∏ p ∈ insert q T, p ∣ n :=
        Finset.prod_primes_dvd n
          (fun p hp => by
            rcases Finset.mem_insert.1 hp with h | h
            · rw [h]; exact hqp.prime
            · exact (hTprime p h).prime)
          (fun p hp => by
            rcases Finset.mem_insert.1 hp with h | h
            · rw [h]; exact hqn
            · exact (mem_largePrimes.1 (hTsub h)).2.1)
      rwa [Finset.prod_insert hqT] at h3
    have hRn : ∏ p ∈ T, p ∣ n := (dvd_mul_left _ _).trans hqR
    have hRN : ∏ p ∈ T, p ≤ N := le_trans (Nat.le_of_dvd (by omega) hRn) hnN

    have hRsq : Squarefree (∏ p ∈ T, p) := by
      rcases T.eq_empty_or_nonempty with h0 | hne
      · rw [h0, Finset.prod_empty]
        exact squarefree_one
      · exact (prod_largePrimes_subset hZ hG1 hTsub hne).2.2.2.1
    have hRZ : ∀ p, p.Prime → p ∣ ∏ p ∈ T, p → Z ≤ p := by
      intro p hp hpR
      have h3 : p ∈ (∏ p ∈ T, p).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpR, hRpos.ne'⟩
      rw [Nat.primeFactors_prod hTprime] at h3
      exact (mem_largePrimes.1 (hTsub h3)).2.2.2
    refine Finset.mem_biUnion.2 ⟨∏ p ∈ T, p, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hRpos, hRN⟩, hRsq, hRZ⟩
    · refine Finset.mem_biUnion.2 ⟨q, ?_, ?_⟩
      · have hqN : q ≤ N := le_trans (Nat.le_of_dvd (by omega) hqn) hnN
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hZq, hqN⟩, hqp, h2, h1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnN⟩, hqR⟩
  have hcard : S.card ≤ ∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) := by
    calc S.card ≤ (𝓡.biUnion (fun R => (nearPrimes Z N Ω R).biUnion
          (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x)))).card := Finset.card_le_card hsub
      _ ≤ ∑ R ∈ 𝓡, ((nearPrimes Z N Ω R).biUnion
          (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))).card := Finset.card_biUnion_le
      _ ≤ ∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) := by
          apply Finset.sum_le_sum
          intro R _
          calc ((nearPrimes Z N Ω R).biUnion
                (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))).card
              ≤ ∑ q ∈ nearPrimes Z N Ω R, ((Ioc 0 N).filter (fun x => q * R ∣ x)).card :=
                Finset.card_biUnion_le
            _ = ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) :=
                Finset.sum_congr rfl (fun q _ => Nat.Ioc_filter_dvd_card_eq_div N (q * R))

  have hinner : ∀ R ∈ 𝓡, ((∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) ≤
      ((N / R : ℕ) : ℚ) * ε := by
    intro R hR
    obtain ⟨hR1, -⟩ := Finset.mem_filter.1 hR
    obtain ⟨hR1', hRN⟩ := Finset.mem_Icc.1 hR1
    rw [Nat.cast_sum]
    calc ∑ q ∈ nearPrimes Z N Ω R, ((N / (q * R) : ℕ) : ℚ)
        ≤ ∑ q ∈ nearPrimes Z N Ω R, ((N / R : ℕ) : ℚ) * ((1 : ℚ) / q) := by
          apply Finset.sum_le_sum
          intro q _
          have h3 : N / (q * R) = N / R / q := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [h3]
          exact cast_div_le_mul_one_div _ _
      _ = ((N / R : ℕ) : ℚ) * ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q := by
          rw [Finset.mul_sum]
      _ ≤ ((N / R : ℕ) : ℚ) * ε :=
          mul_le_mul_of_nonneg_left (hε R hR1' hRN) (Nat.cast_nonneg _)

  have hdouble : ∑ R ∈ 𝓡, N / R ≤ 2 ^ κ * N := by
    have h1 : ∑ R ∈ 𝓡, N / R = ∑ R ∈ 𝓡, ∑ x ∈ Ioc 0 N, (if R ∣ x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro R _
      rw [← Finset.card_filter]
      exact (Nat.Ioc_filter_dvd_card_eq_div N R).symm
    rw [h1, Finset.sum_comm]
    calc ∑ x ∈ Ioc 0 N, ∑ R ∈ 𝓡, (if R ∣ x then 1 else 0)
        ≤ ∑ _x ∈ Ioc 0 N, 2 ^ κ := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hx0, hxN⟩ := Finset.mem_Ioc.1 hx
          rw [← Finset.card_filter]
          apply card_rough_squarefree_divisors_le hNZ (by omega) hxN
          intro R hR
          obtain ⟨hR𝓡, hRx⟩ := Finset.mem_filter.1 hR
          obtain ⟨-, hsq, hRZ⟩ := Finset.mem_filter.1 hR𝓡
          exact ⟨hRx, hsq, hRZ⟩
      _ = 2 ^ κ * N := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Ioc, Nat.mul_comm]
          simp

  calc (S.card : ℚ) ≤ ((∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) := by
        exact_mod_cast hcard
    _ = ∑ R ∈ 𝓡, ((∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) := by rw [Nat.cast_sum]
    _ ≤ ∑ R ∈ 𝓡, ((N / R : ℕ) : ℚ) * ε := Finset.sum_le_sum hinner
    _ = ((∑ R ∈ 𝓡, N / R : ℕ) : ℚ) * ε := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ((2 ^ κ * N : ℕ) : ℚ) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε0
        exact_mod_cast hdouble
    _ = ε * 2 ^ κ * N := by push_cast; ring

end PowerfreeAliquot
end

section
-- Chebyshev
open Finset

namespace PowerfreeAliquot

def ChebyshevDyadic : Prop :=
  ∀ t : ℕ, ((Ioc t (2 * t)).filter Nat.Prime).card * Nat.log 2 t ≤ 2 * t

theorem chebyshevDyadic : ChebyshevDyadic := by
  intro t
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0
    simp
  have hdvd : ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p ∣ (2 * t).choose t := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.prime
    · intro p hp
      obtain ⟨hp1, hpp⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hp1
      exact hpp.dvd_choose h1 (by omega) h2
  have hpos : 0 < (2 * t).choose t := Nat.choose_pos (by omega)
  have h1 : t ^ ((Ioc t (2 * t)).filter Nat.Prime).card ≤
      ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p :=
    Finset.pow_card_le_prod _ _ _
      (fun p hp => (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1.le)
  have h2 : ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p ≤ (2 * t).choose t :=
    Nat.le_of_dvd hpos hdvd
  have h3 : (2 * t).choose t ≤ 2 ^ (2 * t) := Nat.choose_le_two_pow _ _
  have h4 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht.ne'
  have h5 : 2 ^ (Nat.log 2 t * ((Ioc t (2 * t)).filter Nat.Prime).card) ≤ 2 ^ (2 * t) := by
    calc 2 ^ (Nat.log 2 t * ((Ioc t (2 * t)).filter Nat.Prime).card)
        = (2 ^ Nat.log 2 t) ^ ((Ioc t (2 * t)).filter Nat.Prime).card := by rw [pow_mul]
      _ ≤ t ^ ((Ioc t (2 * t)).filter Nat.Prime).card := Nat.pow_le_pow_left h4 _
      _ ≤ ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p := h1
      _ ≤ (2 * t).choose t := h2
      _ ≤ 2 ^ (2 * t) := h3
  have h6 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h5
  rw [Nat.mul_comm]
  exact h6

theorem sum_inv_primes_block_le (hC : ChebyshevDyadic) {t : ℕ} (ht : 2 ≤ t) :
    ∑ p ∈ Ioc t (2 * t), (if p.Prime then (1 : ℚ) / p else 0) ≤ 2 / (Nat.log 2 t : ℚ) := by
  have hL : (0 : ℚ) < (Nat.log 2 t : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) ht
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [← Finset.sum_filter]
  calc ∑ p ∈ (Ioc t (2 * t)).filter Nat.Prime, (1 : ℚ) / p
      ≤ ∑ _p ∈ (Ioc t (2 * t)).filter Nat.Prime, (1 : ℚ) / t := by
        apply Finset.sum_le_sum
        intro p hp
        have hpt : t < p := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
        apply one_div_le_one_div_of_le htQ
        exact_mod_cast hpt.le
    _ = (((Ioc t (2 * t)).filter Nat.Prime).card : ℚ) / t := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 / (Nat.log 2 t : ℚ) := by
        rw [div_le_div_iff₀ htQ hL]
        exact_mod_cast hC t

theorem sum_inv_primes_Ioc_le (hC : ChebyshevDyadic) {A : ℕ} (hA : 2 ≤ A) (w : ℕ) :
    ∑ p ∈ Ioc A (A * 2 ^ w), (if p.Prime then (1 : ℚ) / p else 0) ≤
      2 * w / (Nat.log 2 A : ℚ) := by
  have hL : (0 : ℚ) < (Nat.log 2 A : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) hA
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 : A ≤ A * 2 ^ w := Nat.le_mul_of_pos_right A (by positivity)
    have h2 : A * 2 ^ w ≤ A * 2 ^ (w + 1) :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ w))
    rw [← Finset.sum_Ioc_consecutive _ h1 h2]
    have h3 : A * 2 ^ (w + 1) = 2 * (A * 2 ^ w) := by ring
    rw [h3]
    have h4 := sum_inv_primes_block_le hC (t := A * 2 ^ w) (le_trans hA h1)
    have h5 : (2 : ℚ) / (Nat.log 2 (A * 2 ^ w) : ℚ) ≤ 2 / (Nat.log 2 A : ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hL
      exact_mod_cast Nat.log_mono_right h1
    have h6 : (2 : ℚ) * ((w + 1 : ℕ) : ℚ) / (Nat.log 2 A : ℚ) =
        2 * w / (Nat.log 2 A : ℚ) + 2 / (Nat.log 2 A : ℚ) := by
      push_cast
      ring
    rw [h6]
    linarith

theorem sum_inv_primes_Icc_le (hC : ChebyshevDyadic) {A w Y₁ Y₂ : ℕ} (hA : 2 ≤ A)
    (h1 : A < Y₁) (h2 : Y₂ ≤ A * 2 ^ w) :
    ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, (1 : ℚ) / p ≤ 2 * w / (Nat.log 2 A : ℚ) := by
  rw [Finset.sum_filter]
  calc ∑ p ∈ Icc Y₁ Y₂, (if p.Prime then (1 : ℚ) / p else 0)
      ≤ ∑ p ∈ Ioc A (A * 2 ^ w), (if p.Prime then (1 : ℚ) / p else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hp
          exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
        · intro p _ _
          split_ifs <;> positivity
    _ ≤ 2 * w / (Nat.log 2 A : ℚ) := sum_inv_primes_Ioc_le hC hA w

theorem sum_inv_nearPrimes_le (hC : ChebyshevDyadic) {Z N Ω R w : ℕ} (hZ : 3 ≤ Z)
    (hw : 2 * Ω ^ 2 ≤ 2 ^ w) :
    ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ 2 * w / (Nat.log 2 (Z - 1) : ℚ) := by
  classical
  have hLZ : (0 : ℚ) < (Nat.log 2 (Z - 1) : ℚ) := by
    exact_mod_cast Nat.log_pos (by norm_num) (by omega : 2 ≤ Z - 1)
  rcases (nearPrimes Z N Ω R).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    positivity
  have hq₀mem : (nearPrimes Z N Ω R).min' hne ∈ nearPrimes Z N Ω R := Finset.min'_mem _ hne
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = (nearPrimes Z N Ω R).min' hne := ⟨_, rfl⟩
  rw [← hq₀] at hq₀mem
  obtain ⟨hq₀Icc, -, hRq₀, -⟩ := Finset.mem_filter.1 hq₀mem
  have hZq₀ : Z ≤ q₀ := (Finset.mem_Icc.1 hq₀Icc).1
  have hsub : nearPrimes Z N Ω R ⊆ (Icc q₀ (Ω ^ 2 * q₀)).filter Nat.Prime := by
    intro q hq
    obtain ⟨-, hqp, -, hqR⟩ := Finset.mem_filter.1 hq
    have h1 : q₀ ≤ q := by
      rw [hq₀]
      exact Finset.min'_le _ q hq
    have h2 : q ≤ Ω ^ 2 * q₀ := by
      calc q ≤ Ω * R := hqR.le
        _ ≤ Ω * (Ω * q₀) := Nat.mul_le_mul_left Ω hRq₀.le
        _ = Ω ^ 2 * q₀ := by ring
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hqp⟩
  have hA : 2 ≤ q₀ - 1 := by omega
  have hbound : Ω ^ 2 * q₀ ≤ (q₀ - 1) * 2 ^ w := by
    have h1 : q₀ ≤ 2 * (q₀ - 1) := by omega
    calc Ω ^ 2 * q₀ ≤ Ω ^ 2 * (2 * (q₀ - 1)) := Nat.mul_le_mul_left _ h1
      _ = (q₀ - 1) * (2 * Ω ^ 2) := by ring
      _ ≤ (q₀ - 1) * 2 ^ w := Nat.mul_le_mul_left _ hw
  have hlog : Nat.log 2 (Z - 1) ≤ Nat.log 2 (q₀ - 1) := Nat.log_mono_right (by omega)
  calc ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q
      ≤ ∑ q ∈ (Icc q₀ (Ω ^ 2 * q₀)).filter Nat.Prime, (1 : ℚ) / q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 2 * w / (Nat.log 2 (q₀ - 1) : ℚ) :=
        sum_inv_primes_Icc_le hC hA (by omega) hbound
    _ ≤ 2 * w / (Nat.log 2 (Z - 1) : ℚ) := by
        apply div_le_div_of_nonneg_left (by positivity) hLZ
        exact_mod_cast hlog

end PowerfreeAliquot
end

section
-- Tail
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem card_tailSet_le {N Z κ μ W Θ β γ R₁ R₂ Ω Y₁ Y₂ K C : ℕ} {ε : ℚ}
    (hBT : BrunTitchmarsh C)
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hβ : 0 < β) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω) (hR₁pos : 0 < R₁) (hR₁ : 2 * κ * γ ≤ R₁)
    (hR₂ : N * Nat.log 2 N < (R₂ + 1) ^ 2) (hY₂ : R₂ * β ≤ Y₂)
    (hY₁ : Y₁ * R₂ ≤ Θ * (2 * κ * γ)) (hNZ : N < Z ^ (κ + 1))
    (hΘN : Θ * Z ^ μ * W ≤ N) (hR₁Z : R₁ ^ 8 ≤ Z) (hK : 1 ≤ K) (hμ : 0 < μ) (hW : 0 < W)
    (hε : ∀ R, 1 ≤ R → R ≤ N → ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ ε) :
    ((tailSet K N).card : ℚ) ≤
      1 + (N : ℚ) / W + ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) + (4 * (N : ℚ) + 4 * Z) / μ +
        ((∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p : ℕ) : ℚ) + ε * 2 ^ κ * N +
        ((largePrimeBound N R₁ β γ : ℕ) : ℚ) +
        6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
  classical
  obtain ⟨A₀, hA₀⟩ : ∃ A, A = (tailSet K N).filter (fun n => n * W ≤ N) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => ∃ p, p.Prime ∧ Z ≤ p ∧ p ^ 2 ∣ n) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => N < n * W ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
        ∏ p ∈ largePrimes Z n, p < Θ) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂) := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
        ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
          q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q) := ⟨_, rfl⟩
  obtain ⟨A₅, hA₅⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => 2 ≤ n ∧ IsGood Z Y₁ Y₂ Θ Ω n ∧ ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n) :=
    ⟨_, rfl⟩
  obtain ⟨A₆, hA₆⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧ (largePrimes Z n).Nonempty ∧
        ∃ r, r.Prime ∧ K < r ∧ r < R₁ ∧ r ^ 2 ∣ s n) := ⟨_, rfl⟩

  have hcover : tailSet K N ⊆ {1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ := by
    intro n hn
    obtain ⟨⟨hn1, hnN⟩, r, hr, hKr, hr2⟩ := mem_tailSet.1 hn
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases h1 : n = 1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    by_cases h0 : n * W ≤ N
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
      rw [hA₀]
      exact Finset.mem_filter.2 ⟨hn, h0⟩
    by_cases hg1 : ∃ p, p.Prime ∧ Z ≤ p ∧ p ^ 2 ∣ n
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
      rw [hA₁]
      exact Finset.mem_filter.2 ⟨hn, hg1⟩
    have hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n := fun p hp hZp hpn => hg1 ⟨p, hp, hZp, hpn⟩
    by_cases hg2 : ∏ p ∈ largePrimes Z n, p < Θ
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      rw [hA₂]
      exact Finset.mem_filter.2 ⟨hn, not_le.1 h0, hG1, hg2⟩
    by_cases hg3 : ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂
    · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      rw [hA₃]
      exact Finset.mem_filter.2 ⟨hn, hg3⟩
    by_cases hg4 : ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
        q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [hA₄]
      exact Finset.mem_filter.2 ⟨hn, hG1, hg4⟩
    have hgood : IsGood Z Y₁ Y₂ Θ Ω n :=
      { g1 := hG1
        g2 := not_lt.1 hg2
        g3 := fun p hp hpn hY => by
          by_contra hle
          exact hg3 ⟨p, hp, hpn, hY, not_lt.1 hle⟩
        g4 := fun q hq T hT hqT => hg4 ⟨q, hq, T, hT, hqT.1, hqT.2⟩ }
    by_cases hrR : R₁ ≤ r
    · refine Or.inl (Or.inr ?_)
      rw [hA₅]
      exact Finset.mem_filter.2 ⟨hn, by omega, hgood, r, hr, hrR, hr2⟩
    · refine Or.inr ?_
      rw [hA₆]
      have hne : (largePrimes Z n).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h2 := hgood.g2
        rw [hemp, Finset.prod_empty] at h2
        omega
      exact Finset.mem_filter.2 ⟨hn, hG1, hne, r, hr, hKr, not_le.1 hrR, hr2⟩
  have hcardN : (tailSet K N).card ≤
      1 + A₀.card + A₁.card + A₂.card + A₃.card + A₄.card + A₅.card + A₆.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
    have h3 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
    have h4 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃) A₄
    have h5 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂) A₃
    have h6 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁) A₂
    have h7 := Finset.card_union_le ({1} ∪ A₀) A₁
    have h8 := Finset.card_union_le ({1} : Finset ℕ) A₀
    have h9 : ({1} : Finset ℕ).card = 1 := Finset.card_singleton 1
    omega

  have hmem : ∀ n ∈ tailSet K N, 1 ≤ n ∧ n ≤ N := fun n hn => (mem_tailSet.1 hn).1
  have hc0 : (A₀.card : ℚ) ≤ (N : ℚ) / W := by
    have h1 : A₀ ⊆ Icc 1 (N / W) := by
      intro n hn
      rw [hA₀] at hn
      obtain ⟨hnT, hnW⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨(hmem n hnT).1, (Nat.le_div_iff_mul_le hW).2 hnW⟩
    have h2 : A₀.card ≤ N / W := by
      have h3 := Finset.card_le_card h1
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
      exact h3
    calc (A₀.card : ℚ) ≤ ((N / W : ℕ) : ℚ) := by exact_mod_cast h2
      _ ≤ (N : ℚ) * ((1 : ℚ) / W) := cast_div_le_mul_one_div N W
      _ = (N : ℚ) / W := by rw [mul_one_div]
  have hc1 : A₁.card ≤ ∑ d ∈ Icc Z N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N Z A₁
    intro n hn
    rw [hA₁] at hn
    obtain ⟨hnT, p, -, hZp, hpn⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, p, hZp, hpn⟩
  have hc2 : (A₂.card : ℚ) ≤ (4 * (N : ℚ) + 4 * Z) / μ := by
    have h1 : μ * A₂.card ≤ 4 * N + 4 * Z := by
      apply card_not_g2_le (by omega : 2 ≤ Z) hΘN A₂
      intro n hn
      rw [hA₂] at hn
      obtain ⟨hnT, hW', hG1, hT⟩ := Finset.mem_filter.1 hn
      exact ⟨(hmem n hnT).1, (hmem n hnT).2, hW', hG1, hT⟩
    have hμQ : (0 : ℚ) < (μ : ℚ) := by exact_mod_cast hμ
    rw [le_div_iff₀ hμQ]
    have h2 : ((μ * A₂.card : ℕ) : ℚ) ≤ ((4 * N + 4 * Z : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hc3 : A₃.card ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p := by
    apply card_not_g3_le N Y₁ Y₂ A₃
    intro n hn
    rw [hA₃] at hn
    obtain ⟨hnT, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, h⟩
  have hc4 : (A₄.card : ℚ) ≤ ε * 2 ^ κ * N := by
    apply card_not_g4_le hZ hNZ hε A₄
    intro n hn
    rw [hA₄] at hn
    obtain ⟨hnT, hG1, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, hG1, h⟩
  have hc5 : A₅.card ≤ largePrimeBound N R₁ β γ := by
    apply card_good_large_primes_le hZ hκ hβ hγ hΘ hΩ hR₁pos hR₁ hR₂ hY₂ hY₁ hNZ A₅
    intro n hn
    rw [hA₅] at hn
    obtain ⟨hnT, h2, hgood, h⟩ := Finset.mem_filter.1 hn
    exact ⟨h2, (hmem n hnT).2, hgood, h⟩
  have hc6 : (A₆.card : ℚ) ≤ 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
    apply card_medium_primes_le hBT (by omega : 2 ≤ Z) hR₁Z hK A₆
    intro n hn
    rw [hA₆] at hn
    obtain ⟨hnT, hG1, hne, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, hG1, hne, h⟩
  have hcardQ : ((tailSet K N).card : ℚ) ≤
      1 + (A₀.card : ℚ) + A₁.card + A₂.card + A₃.card + A₄.card + A₅.card + A₆.card := by
    exact_mod_cast hcardN
  have hc1Q : (A₁.card : ℚ) ≤ ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) := by exact_mod_cast hc1
  have hc3Q : (A₃.card : ℚ) ≤ ((∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p : ℕ) : ℚ) := by
    exact_mod_cast hc3
  have hc5Q : (A₅.card : ℚ) ≤ ((largePrimeBound N R₁ β γ : ℕ) : ℚ) := by exact_mod_cast hc5
  linarith

theorem sum_div_sq_le (N : ℕ) {Z : ℕ} (hZ : 2 ≤ Z) :
    ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / Z := by
  have hset : Icc Z N = Ioc (Z - 1) N := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hZ1 : (0 : ℚ) < ((Z - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < Z - 1)
  have hZQ : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast (by omega : 0 < Z)
  have h1 : ∑ d ∈ Ioc (Z - 1) N, (1 : ℚ) / ((d : ℚ) ^ 2) ≤ 1 / ((Z - 1 : ℕ) : ℚ) :=
    sum_inv_sq_Ioc_le (Z - 1) N (by omega)
  have h2 : (1 : ℚ) / ((Z - 1 : ℕ) : ℚ) ≤ 2 / (Z : ℚ) := by
    rw [div_le_div_iff₀ hZ1 hZQ]
    have h3 : (Z : ℚ) ≤ 2 * ((Z - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : Z ≤ 2 * (Z - 1))
    linarith
  rw [Nat.cast_sum, hset]
  calc ∑ d ∈ Ioc (Z - 1) N, ((N / d ^ 2 : ℕ) : ℚ)
      ≤ ∑ d ∈ Ioc (Z - 1) N, (N : ℚ) * ((1 : ℚ) / ((d : ℚ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro d _
        have h4 := cast_div_le_mul_one_div N (d ^ 2)
        push_cast at h4
        exact h4
    _ = (N : ℚ) * ∑ d ∈ Ioc (Z - 1) N, (1 : ℚ) / ((d : ℚ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ (N : ℚ) * (2 / (Z : ℚ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)
    _ = 2 * (N : ℚ) / Z := by ring

theorem sum_div_le_mul_sum_inv (N : ℕ) (P : Finset ℕ) :
    ((∑ p ∈ P, N / p : ℕ) : ℚ) ≤ (N : ℚ) * ∑ p ∈ P, (1 : ℚ) / p := by
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => cast_div_le_mul_one_div N p)

theorem largePrimeBound_le {N R₁ β γ : ℕ} (hR₁ : 2 ≤ R₁) (hβ : 0 < β) (hγ : 0 < γ) :
    ((largePrimeBound N R₁ β γ : ℕ) : ℚ) ≤
      2 * (N : ℚ) / R₁ + (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ +
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
          ((Nat.log 2 N : ℚ) + 1) := by
  have hR₁Q : (0 : ℚ) < (R₁ : ℚ) := by exact_mod_cast (by omega : 0 < R₁)
  have hβQ : (0 : ℚ) < (β : ℚ) := by exact_mod_cast hβ
  have hγQ : (0 : ℚ) < (γ : ℚ) := by exact_mod_cast hγ
  have hL : (0 : ℚ) ≤ (Nat.log 2 N : ℚ) := Nat.cast_nonneg _
  have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg _
  unfold largePrimeBound
  push_cast

  have h1 : ((∑ d ∈ Icc R₁ N, N / d ^ 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / R₁ := sum_div_sq_le N hR₁
  rw [Nat.cast_sum] at h1

  have h2 : ((N / R₁ : ℕ) : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) ≤
      (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ := by
    have h3 := cast_div_le_mul_one_div N R₁
    calc ((N / R₁ : ℕ) : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2)
        ≤ ((N : ℚ) * ((1 : ℚ) / R₁)) * (2 * (Nat.log 2 N : ℚ) + 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ := by ring

  have hinner : ∀ r ∈ Icc R₁ N,
      ∑ B ∈ Icc 1 (N / (r * β)), (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) * ((1 : ℚ) / r) := by
    intro r hr
    have hr1 : R₁ ≤ r := (Finset.mem_Icc.1 hr).1
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hterm : ∀ B ∈ Icc 1 (N / (r * β)),
        (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
          2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) + 1 := by
      intro B hB
      have hB1 : 1 ≤ B := (Finset.mem_Icc.1 hB).1
      have hBQ : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB1
      have e1 := cast_div_le_mul_one_div (2 * (N / B) * (r / γ)) (r ^ 2)
      have e2 := cast_div_le_mul_one_div N B
      have e3 := cast_div_le_mul_one_div r γ
      have e2' : (0 : ℚ) ≤ ((N / B : ℕ) : ℚ) := Nat.cast_nonneg _
      have e3' : (0 : ℚ) ≤ ((r / γ : ℕ) : ℚ) := Nat.cast_nonneg _
      have e4 : ((N / B : ℕ) : ℚ) * ((r / γ : ℕ) : ℚ) ≤
          ((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ)) :=
        mul_le_mul e2 e3 e3' (by positivity)
      push_cast at e1
      have e5 : 2 * ((N / B : ℕ) : ℚ) * ((r / γ : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ 2) ≤
          2 * (((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ))) * ((1 : ℚ) / (r : ℚ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have e6 : 2 * (((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ))) *
          ((1 : ℚ) / (r : ℚ) ^ 2) = 2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) := by
        field_simp
      linarith
    calc ∑ B ∈ Icc 1 (N / (r * β)), (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1)
        ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) + 1) :=
          Finset.sum_le_sum hterm
      _ = 2 * (N : ℚ) / (γ * r) * ∑ B ∈ Icc 1 (N / (r * β)), (1 : ℚ) / B +
            ((N / (r * β) : ℕ) : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, mul_one]
          simp
      _ ≤ 2 * (N : ℚ) / (γ * r) * ((Nat.log 2 N : ℚ) + 1) + (N : ℚ) * ((1 : ℚ) / (r * β : ℕ)) := by
          have h3 : ∑ B ∈ Icc 1 (N / (r * β)), (1 : ℚ) / B ≤ (Nat.log 2 N : ℚ) + 1 := by
            have h4 := harmonic_le (N / (r * β))
            have h5 : Nat.log 2 (N / (r * β)) ≤ Nat.log 2 N :=
              Nat.log_mono_right (Nat.div_le_self N _)
            have h6 : ((Nat.log 2 (N / (r * β)) : ℕ) : ℚ) ≤ (Nat.log 2 N : ℚ) := by
              exact_mod_cast h5
            linarith
          have h7 := cast_div_le_mul_one_div N (r * β)
          have h8 : (0 : ℚ) ≤ 2 * (N : ℚ) / (γ * r) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 h8]
      _ = (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) * ((1 : ℚ) / r) := by
          push_cast
          field_simp
  have h3 : ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)),
      (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
          ((Nat.log 2 N : ℚ) + 1) := by
    calc ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)),
          (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1)
        ≤ ∑ r ∈ Icc R₁ N, (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ((1 : ℚ) / r) := Finset.sum_le_sum hinner
      _ = (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ∑ r ∈ Icc R₁ N, (1 : ℚ) / r := by rw [Finset.mul_sum]
      _ ≤ (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ((Nat.log 2 N : ℚ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ r ∈ Icc R₁ N, (1 : ℚ) / r ≤ ∑ r ∈ Icc 1 N, (1 : ℚ) / r :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun r hr => by
                    obtain ⟨h4, h5⟩ := Finset.mem_Icc.1 hr
                    exact Finset.mem_Icc.2 ⟨by omega, h5⟩)
                  (fun r _ _ => by positivity)
            _ ≤ (Nat.log 2 N : ℚ) + 1 := harmonic_le N
  linarith

end PowerfreeAliquot
end

section
-- Parameters
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem pow_le_two_pow_div (a e c : ℕ) (hc : 0 < c) (he : 0 < e) :
    ∃ ζ₀, ∀ ζ, ζ₀ ≤ ζ → (a * (ζ + 1)) ^ e ≤ 2 ^ (ζ / c) := by
  refine ⟨2 * e * c * (2 * a * e * c), fun ζ hζ => ?_⟩
  have hec : 0 < 2 * e * c := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = ζ / (2 * e * c) := ⟨_, rfl⟩
  have hk1 : 2 * a * e * c ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le hec]
    calc 2 * a * e * c * (2 * e * c) = 2 * e * c * (2 * a * e * c) := by ring
      _ ≤ ζ := hζ
  have hk2 : ζ < 2 * e * c * (k + 1) := by
    rw [hk]
    exact Nat.lt_mul_div_succ ζ hec
  have hk3 : k < 2 ^ k := Nat.lt_two_pow_self
  have hk4 : 2 * e * c * k ≤ ζ := by
    rw [hk]
    exact Nat.mul_div_le ζ (2 * e * c)

  have h1 : a * (ζ + 1) ≤ 2 ^ k * 2 ^ k := by
    calc a * (ζ + 1) ≤ a * (2 * e * c * (k + 1)) := Nat.mul_le_mul_left a (by omega)
      _ = (2 * a * e * c) * (k + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul (le_trans hk1 hk3.le) hk3

  have h2 : 2 * k * e ≤ ζ / c := by
    rw [Nat.le_div_iff_mul_le hc]
    calc 2 * k * e * c = 2 * e * c * k := by ring
      _ ≤ ζ := hk4
  calc (a * (ζ + 1)) ^ e ≤ (2 ^ k * 2 ^ k) ^ e := Nat.pow_le_pow_left h1 e
    _ = 2 ^ (2 * k * e) := by
        rw [← pow_add, ← pow_mul]
        congr 1
        ring
    _ ≤ 2 ^ (ζ / c) := Nat.pow_le_pow_right (by norm_num) h2

theorem pred_le_log_two_pow_sub_one {ζ : ℕ} (hζ : 1 ≤ ζ) : ζ - 1 ≤ Nat.log 2 (2 ^ ζ - 1) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  obtain ⟨z, rfl⟩ : ∃ z, ζ = z + 1 := ⟨ζ - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  rw [Nat.add_sub_cancel, pow_succ]
  omega

theorem sqrt_mul_le_two_pow {N ℓ m b ζ y : ℕ} (hN : N < 2 ^ (ℓ + 1)) (hℓb : ℓ ≤ b)
    (hc : m ^ 2 * b ^ 3 ≤ 2 ^ ζ) (hy : ℓ + 1 + ζ ≤ 2 * y) :
    Nat.sqrt (N * ℓ) * (m * b) ≤ 2 ^ y := by
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  calc (Nat.sqrt (N * ℓ) * (m * b)) ^ 2 = (Nat.sqrt (N * ℓ)) ^ 2 * (m ^ 2 * b ^ 2) := by ring
    _ ≤ (N * ℓ) * (m ^ 2 * b ^ 2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' (N * ℓ))
    _ ≤ (2 ^ (ℓ + 1) * b) * (m ^ 2 * b ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hN.le hℓb)
    _ = 2 ^ (ℓ + 1) * (m ^ 2 * b ^ 3) := by ring
    _ ≤ 2 ^ (ℓ + 1) * 2 ^ ζ := Nat.mul_le_mul_left _ hc
    _ = 2 ^ (ℓ + 1 + ζ) := by rw [← pow_add]
    _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right (by norm_num) hy
    _ = (2 ^ y) ^ 2 := by rw [← pow_mul, Nat.mul_comm]

theorem two_pow_mul_sqrt_le {N ℓ m u y Θ R₁ : ℕ} (hNlow : 2 ^ ℓ ≤ N) (hm : 0 < m)
    (hΘ : N ≤ 2 * (2 ^ u * m) * Θ) (hy : 2 * y + 2 * u ≤ ℓ) (hR : 4 * m ^ 2 * ℓ ≤ R₁ ^ 2) :
    2 ^ y * Nat.sqrt (N * ℓ) ≤ Θ * R₁ := by
  have hDpos : 0 < (2 * (2 ^ u * m)) ^ 2 := by positivity
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  apply Nat.le_of_mul_le_mul_right _ hDpos
  calc (2 ^ y * Nat.sqrt (N * ℓ)) ^ 2 * (2 * (2 ^ u * m)) ^ 2
      = (Nat.sqrt (N * ℓ)) ^ 2 * (2 ^ (2 * y + 2 * u) * (4 * m ^ 2)) := by ring
    _ ≤ (N * ℓ) * (2 ^ (2 * y + 2 * u) * (4 * m ^ 2)) :=
        Nat.mul_le_mul_right _ (Nat.sqrt_le' (N * ℓ))
    _ ≤ (N * ℓ) * (2 ^ ℓ * (4 * m ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hy))
    _ ≤ (N * ℓ) * (N * (4 * m ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hNlow)
    _ = N ^ 2 * (4 * m ^ 2 * ℓ) := by ring
    _ ≤ N ^ 2 * R₁ ^ 2 := Nat.mul_le_mul_left _ hR
    _ ≤ (2 * (2 ^ u * m) * Θ) ^ 2 * R₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hΘ 2)
    _ = (Θ * R₁) ^ 2 * (2 * (2 ^ u * m)) ^ 2 := by ring

theorem tail_bound_of_large {C m K N w : ℕ} (hBT : BrunTitchmarsh C) (hm : 8 ≤ m) (hK : 1 ≤ K)
    (hζ2 : 2 ≤ Nat.log 2 N / m ^ 2)
    (hd : (8 * m ^ 3 * (Nat.log 2 N + 1) ^ 2) ^ 8 ≤ 2 ^ (Nat.log 2 N / m ^ 2))
    (hw1 : 2 * (8 * m ^ 4 * (Nat.log 2 N + 1) ^ 3) ^ 2 ≤ 2 ^ w)
    (hw2 : 2 * w * 2 ^ (2 * m ^ 2) * m ≤ Nat.log 2 N / m ^ 2 - 1) :
    ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := by

  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ℓ / m ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ζ * m := ⟨_, rfl⟩
  rw [← hℓ, ← hζ] at hζ2 hw2
  rw [← hℓ, ← hζ, ← hb] at hd
  rw [← hℓ, ← hb] at hw1

  have hm1 : 1 ≤ m := by omega
  have hm2pos : 0 < m ^ 2 := by positivity
  have hℓlow : m ^ 2 * ζ ≤ ℓ := by
    rw [hζ]
    exact Nat.mul_div_le ℓ (m ^ 2)
  have hℓup : ℓ < m ^ 2 * ζ + m ^ 2 := by
    have h := Nat.lt_mul_div_succ ℓ hm2pos
    rw [← hζ, Nat.mul_add, Nat.mul_one] at h
    exact h
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.log_zero_right] at hℓ
    rw [hℓ, Nat.zero_div] at hζ
    omega
  have hNlow : 2 ^ ℓ ≤ N := by
    rw [hℓ]
    exact Nat.pow_log_le_self 2 hN0
  have hNup : N < 2 ^ (ℓ + 1) := by
    rw [hℓ]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hb1 : 1 ≤ b := by omega
  have hm2ζ : m ^ 2 ≤ m ^ 2 * ζ := Nat.le_mul_of_pos_right _ (by omega)
  have hζℓ : ζ ≤ ℓ := le_trans (Nat.le_mul_of_pos_left ζ hm2pos) hℓlow
  have hmu : m * u = m ^ 2 * ζ := by
    rw [hu]
    ring
  have h8ζ : 8 * ζ ≤ u := by
    rw [hu, Nat.mul_comm 8 ζ]
    exact Nat.mul_le_mul_left ζ hm
  have hu16 : 16 ≤ u := by omega
  have hum_le : u * m ≤ ℓ := by
    rw [Nat.mul_comm, hmu]
    exact hℓlow
  have h8u : 8 * u ≤ u * m := by
    rw [Nat.mul_comm u m]
    exact Nat.mul_le_mul_right u hm
  have h16m : 16 * m ≤ u * m := Nat.mul_le_mul_right m hu16

  obtain ⟨x, hxdef⟩ : ∃ x, x = 8 * m ^ 3 * b ^ 2 := ⟨_, rfl⟩
  have hx : x = 2 * (2 * m ^ 2) * (2 * m * b ^ 2) := by
    rw [hxdef]
    ring
  have hΩeq : 8 * m ^ 4 * b ^ 3 = 2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2) := by ring
  have h4m2 : 4 * m ^ 2 ≤ x := by
    have h1 : 1 ≤ 2 * m * b ^ 2 := Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) (pow_pos hb1 2)
    calc 4 * m ^ 2 = 4 * m ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ 4 * m ^ 2 * (2 * m * b ^ 2) := Nat.mul_le_mul_left _ h1
      _ = x := by rw [hxdef]; ring
  have hmx : m ≤ x := by
    have h1 : 0 < 8 * m ^ 2 * b ^ 2 := by positivity
    calc m ≤ m * (8 * m ^ 2 * b ^ 2) := Nat.le_mul_of_pos_right m h1
      _ = x := by rw [hxdef]; ring
  have hbx : b ≤ x := by
    have h1 : 0 < 8 * m ^ 3 * b := by positivity
    calc b ≤ b * (8 * m ^ 3 * b) := Nat.le_mul_of_pos_right b h1
      _ = x := by rw [hxdef]; ring
  have h2bm : 2 * b * m ≤ x := by
    have h1 : 0 < 4 * m ^ 2 * b := by positivity
    calc 2 * b * m ≤ 2 * b * m * (4 * m ^ 2 * b) := Nat.le_mul_of_pos_right _ h1
      _ = x := by rw [hxdef]; ring
  have hx1 : 1 ≤ x := le_trans hm1 hmx
  have hxZ : x ^ 8 ≤ 2 ^ ζ := by
    rw [hxdef]
    exact hd
  have hx_le : x ≤ 2 ^ ζ := le_trans (Nat.le_self_pow (by norm_num) x) hxZ
  have hc : m ^ 2 * b ^ 3 ≤ 2 ^ ζ := by
    calc m ^ 2 * b ^ 3 ≤ x ^ 2 * x ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hmx 2) (Nat.pow_le_pow_left hbx 3)
      _ = x ^ 5 := by ring
      _ ≤ x ^ 8 := Nat.pow_le_pow_right hx1 (by norm_num)
      _ ≤ 2 ^ ζ := hxZ

  have hZ2 : 2 < 2 ^ ζ := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ζ := Nat.pow_le_pow_right (by norm_num) hζ2
  have hκZ : 2 * (2 * m ^ 2) ≤ 2 ^ ζ := by
    calc 2 * (2 * m ^ 2) = 4 * m ^ 2 := by ring
      _ ≤ x := h4m2
      _ ≤ 2 ^ ζ := hx_le
  have hβ : 0 < m * b := Nat.mul_pos hm1 hb1
  have hγ : 0 < 2 * m * b ^ 2 := by positivity
  have hZm : (2 ^ ζ) ^ m = 2 ^ u := by rw [← pow_mul, hu]
  have hDpos : 0 < (2 ^ ζ) ^ m * m := by positivity
  have h2D : 2 * ((2 ^ ζ) ^ m * m) ≤ N := by
    rw [hZm]
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : m + 1 + u ≤ m * u := by
      have h3 : 8 * u ≤ m * u := Nat.mul_le_mul_right u hm
      have h4 : m * 16 ≤ m * u := Nat.mul_le_mul_left m hu16
      omega
    calc 2 * (2 ^ u * m) ≤ 2 * (2 ^ u * 2 ^ m) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h1.le)
      _ = 2 ^ (m + 1 + u) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ 2 ^ (m * u) := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by rw [hmu]; exact hℓlow)
      _ ≤ N := hNlow
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ, Θ = N / ((2 ^ ζ) ^ m * m) := ⟨_, rfl⟩
  have hΘ2 : 2 ≤ Θ := by
    rw [hΘdef]
    exact (Nat.le_div_iff_mul_le hDpos).2 h2D
  have hΘN : Θ * (2 ^ ζ) ^ m * m ≤ N := by
    rw [hΘdef, Nat.mul_assoc]
    exact Nat.div_mul_le_self N _
  have hΘlow : N ≤ 2 * (2 ^ u * m) * Θ := by
    have h1 := Nat.lt_mul_div_succ N hDpos
    rw [← hΘdef, hZm] at h1
    have h2 : 2 ^ u * m ≤ 2 ^ u * m * Θ := Nat.le_mul_of_pos_right _ (by omega)
    calc N ≤ 2 ^ u * m * (Θ + 1) := h1.le
      _ = 2 ^ u * m * Θ + 2 ^ u * m := by ring
      _ ≤ 2 ^ u * m * Θ + 2 ^ u * m * Θ := Nat.add_le_add_left h2 _
      _ = 2 * (2 ^ u * m) * Θ := by ring
  have hR₂ : N * Nat.log 2 N < (Nat.sqrt (N * ℓ) + 1) ^ 2 := by
    rw [← hℓ]
    exact Nat.lt_succ_sqrt' (N * ℓ)
  have hY₂ : Nat.sqrt (N * ℓ) * (m * b) ≤ 2 ^ (ℓ / 2 + u) :=
    sqrt_mul_le_two_pow hNup (by omega) hc (by omega)
  have hY₁ : 2 ^ (ℓ / 2 - 2 * u) * Nat.sqrt (N * ℓ) ≤
      Θ * (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) := by
    apply two_pow_mul_sqrt_le hNlow hm1 hΘlow (by omega)
    rw [← hx]
    calc 4 * m ^ 2 * ℓ ≤ x * x := Nat.mul_le_mul h4m2 (le_trans (by omega) hbx)
      _ = x ^ 2 := by ring
  have hNZ : N < (2 ^ ζ) ^ (2 * m ^ 2 + 1) := by
    rw [← pow_mul]
    have h1 : ℓ + 1 ≤ ζ * (2 * m ^ 2 + 1) := by
      have h2 : ζ * (2 * m ^ 2 + 1) = 2 * (m ^ 2 * ζ) + ζ := by ring
      rw [h2]
      omega
    exact lt_of_lt_of_le hNup (Nat.pow_le_pow_right (by norm_num) h1)
  have hR₁Z : (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) ^ 8 ≤ 2 ^ ζ := by
    rw [← hx]
    exact hxZ
  have hζ1Q : (0 : ℚ) < ((ζ - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < ζ - 1)
  have hε : ∀ R, 1 ≤ R → R ≤ N →
      ∑ q ∈ nearPrimes (2 ^ ζ) N (2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2)) R, (1 : ℚ) / q ≤
        2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) := by
    intro R _ _
    have h1 : 2 * (2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2)) ^ 2 ≤ 2 ^ w := by
      rw [← hΩeq]
      exact hw1
    have h2 := sum_inv_nearPrimes_le chebyshevDyadic (Z := 2 ^ ζ) (N := N) (R := R)
      (by omega : 3 ≤ 2 ^ ζ) h1
    refine le_trans h2 ?_
    apply div_le_div_of_nonneg_left (by positivity) hζ1Q
    exact_mod_cast pred_le_log_two_pow_sub_one (by omega : 1 ≤ ζ)
  have hmain := card_tailSet_le (N := N) (Z := 2 ^ ζ) (κ := 2 * m ^ 2) (μ := m) (W := m) (Θ := Θ)
    (β := m * b) (γ := 2 * m * b ^ 2) (R₁ := 2 * (2 * m ^ 2) * (2 * m * b ^ 2))
    (R₂ := Nat.sqrt (N * ℓ)) (Ω := 2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2))
    (Y₁ := 2 ^ (ℓ / 2 - 2 * u)) (Y₂ := 2 ^ (ℓ / 2 + u)) (K := K) (C := C)
    (ε := 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ))
    hBT hZ2 hκZ hβ hγ (by omega) (le_refl _) (by positivity) (le_refl _) hR₂ hY₂ hY₁ hNZ hΘN
    hR₁Z hK hm1 hm1 hε

  have hNQ : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
  have hT0 : (1 : ℚ) ≤ (N : ℚ) / m := by
    rw [le_div_iff₀ hmQ, one_mul]
    have h1 : m ≤ N :=
      le_trans hmx (le_trans hx_le (le_trans (Nat.pow_le_pow_right (by norm_num) hζℓ) hNlow))
    exact_mod_cast h1
  have hT1 : ((∑ d ∈ Icc (2 ^ ζ) N, N / d ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / m := by
    have h1 := sum_div_sq_le N (Z := 2 ^ ζ) (by omega)
    have h2 : 2 * m ≤ 2 ^ ζ := by
      have h3 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      omega
    have h3 : (2 : ℚ) * m ≤ ((2 ^ ζ : ℕ) : ℚ) := by exact_mod_cast h2
    have hZQ : (0 : ℚ) < ((2 ^ ζ : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 ^ ζ)
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ hZQ hmQ]
    have h4 := mul_le_mul_of_nonneg_left h3 hNQ
    linarith
  have hT2 : (4 * (N : ℚ) + 4 * ((2 ^ ζ : ℕ) : ℚ)) / m ≤ 8 * ((N : ℚ) / m) := by
    have h1 : 2 ^ ζ ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hζℓ) hNlow
    have h2 : ((2 ^ ζ : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast h1
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hmQ.le
    linarith
  have hT3 : ((∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime, N / p : ℕ) : ℚ)
      ≤ 64 * ((N : ℚ) / m) := by
    have hA : 2 ≤ 2 ^ (ℓ / 2 - 2 * u - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ℓ / 2 - 2 * u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2 ^ (ℓ / 2 - 2 * u - 1) < 2 ^ (ℓ / 2 - 2 * u) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (ℓ / 2 + u) ≤ 2 ^ (ℓ / 2 - 2 * u - 1) * 2 ^ (3 * u + 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := sum_inv_primes_Icc_le chebyshevDyadic hA h1 h2
    rw [Nat.log_pow (by norm_num)] at h3
    have h4 := sum_div_le_mul_sum_inv N
      ((Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime)
    have hden : (0 : ℚ) < ((ℓ / 2 - 2 * u - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < ℓ / 2 - 2 * u - 1)
    have h5 : 2 * ((3 * u + 1 : ℕ) : ℚ) / ((ℓ / 2 - 2 * u - 1 : ℕ) : ℚ) ≤ 64 / (m : ℚ) := by
      rw [div_le_div_iff₀ hden hmQ]
      have h6 : 2 * (3 * u + 1) * m ≤ 64 * (ℓ / 2 - 2 * u - 1) := by
        have h7 : 2 * (3 * u + 1) * m = 6 * (u * m) + 2 * m := by ring
        rw [h7]
        omega
      exact_mod_cast h6
    calc ((∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime, N / p : ℕ) : ℚ)
        ≤ (N : ℚ) * ∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime,
            (1 : ℚ) / p := h4
      _ ≤ (N : ℚ) * (64 / (m : ℚ)) := mul_le_mul_of_nonneg_left (h3.trans h5) hNQ
      _ = 64 * ((N : ℚ) / m) := by ring
  have hT4 : 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) * N ≤ (N : ℚ) / m := by
    have h1 : 2 * (w : ℚ) * 2 ^ (2 * m ^ 2) * m ≤ ((ζ - 1 : ℕ) : ℚ) := by exact_mod_cast hw2
    have h2 : 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) ≤ 1 / (m : ℚ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hζ1Q hmQ]
      linarith
    calc 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) * N
        ≤ (1 / (m : ℚ)) * N := mul_le_mul_of_nonneg_right h2 hNQ
      _ = (N : ℚ) / m := by ring
  have hT5 : ((largePrimeBound N (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) (m * b) (2 * m * b ^ 2) : ℕ) : ℚ)
      ≤ 4 * ((N : ℚ) / m) := by
    have hmsq : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    have hR₁2 : 2 ≤ 2 * (2 * m ^ 2) * (2 * m * b ^ 2) := by
      rw [← hx]
      omega
    have h1 := largePrimeBound_le (N := N) hR₁2 hβ hγ
    rw [← hℓ] at h1
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
    have hLb : (ℓ : ℚ) + 1 = (b : ℚ) := by
      rw [hb]
      push_cast
      ring
    have hRq : ((2 * (2 * m ^ 2) * (2 * m * b ^ 2) : ℕ) : ℚ) = (x : ℚ) := by
      rw [← hx]
    have hγq : ((2 * m * b ^ 2 : ℕ) : ℚ) = 2 * (m : ℚ) * (b : ℚ) ^ 2 := by push_cast; ring
    have hβq : ((m * b : ℕ) : ℚ) = (m : ℚ) * (b : ℚ) := by push_cast; ring
    rw [hRq, hγq, hβq] at h1
    have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx1
    have hx2m : (2 : ℚ) * m ≤ (x : ℚ) := by
      have h2 : 2 * m ≤ x := by omega
      exact_mod_cast h2
    have hx2b : (2 * (ℓ : ℚ) + 2) * m ≤ (x : ℚ) := by
      have h2 : (2 * ℓ + 2) * m ≤ x := by
        calc (2 * ℓ + 2) * m = 2 * b * m := by rw [hb]; ring
          _ ≤ x := h2bm
      exact_mod_cast h2
    have pA : 2 * (N : ℚ) / x ≤ (N : ℚ) / m := by
      rw [div_le_div_iff₀ hxQ hmQ]
      have h2 := mul_le_mul_of_nonneg_left hx2m hNQ
      linarith
    have pB : (N : ℚ) * (2 * (ℓ : ℚ) + 2) / x ≤ (N : ℚ) / m := by
      rw [div_le_div_iff₀ hxQ hmQ]
      have h2 := mul_le_mul_of_nonneg_left hx2b hNQ
      linarith
    have pC : (2 * (N : ℚ) * ((ℓ : ℚ) + 1) / (2 * (m : ℚ) * (b : ℚ) ^ 2) + (N : ℚ) / ((m : ℚ) * b)) *
        ((ℓ : ℚ) + 1) = 2 * ((N : ℚ) / m) := by
      rw [hLb]
      field_simp
      ring
    linarith
  have hT6 : 6 * (C : ℚ) * N * ((Nat.log 2 N : ℚ) + 1) / (K * (Nat.log 2 (2 ^ ζ) : ℚ)) ≤
      12 * C * (m : ℚ) ^ 2 / K * N := by
    rw [Nat.log_pow (by norm_num), ← hℓ]
    have hζQ : (0 : ℚ) < (ζ : ℚ) := by exact_mod_cast (by omega : 0 < ζ)
    have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
    have h1 : (ℓ : ℚ) + 1 ≤ 2 * (m : ℚ) ^ 2 * ζ := by
      have h2 : ℓ + 1 ≤ 2 * m ^ 2 * ζ := by
        have h3 : 2 * m ^ 2 * ζ = 2 * (m ^ 2 * ζ) := by ring
        rw [h3]
        omega
      exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    calc 6 * (C : ℚ) * N * ((ℓ : ℚ) + 1) ≤ 6 * (C : ℚ) * N * (2 * (m : ℚ) ^ 2 * ζ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 12 * C * (m : ℚ) ^ 2 / K * N * (K * ζ) := by
          field_simp
          ring
  have hfinal : (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N =
      80 * ((N : ℚ) / m) + 12 * C * (m : ℚ) ^ 2 / K * N := by ring
  rw [hfinal]
  linarith

theorem tail_bound {C : ℕ} (hBT : BrunTitchmarsh C) (m K : ℕ) (hm : 8 ≤ m) (hK : 1 ≤ K) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := by
  obtain ⟨ζd, hζd⟩ := pow_le_two_pow_div (8 * m ^ 7) 16 1 (by norm_num) (by norm_num)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 2 * 2 ^ (2 * m ^ 2) * m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    positivity
  obtain ⟨ζe, hζe⟩ := pow_le_two_pow_div (128 * m ^ 20) 6 (2 * c₀) (by positivity) (by norm_num)
  refine ⟨2 ^ (m ^ 2 * (ζd + ζe + 2)), fun N hN => ?_⟩
  have hm2pos : 0 < m ^ 2 := by positivity
  have hℓlow : m ^ 2 * (ζd + ζe + 2) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = ℓ / m ^ 2 := ⟨_, rfl⟩
  rw [← hℓdef] at hℓlow
  have hζ : ζd + ζe + 2 ≤ ζ := by
    rw [hζdef, Nat.le_div_iff_mul_le hm2pos, Nat.mul_comm]
    exact hℓlow
  have hℓup : ℓ + 1 ≤ m ^ 2 * (ζ + 1) := by
    have h := Nat.lt_mul_div_succ ℓ hm2pos
    rw [← hζdef] at h
    omega
  have hd : (8 * m ^ 3 * (ℓ + 1) ^ 2) ^ 8 ≤ 2 ^ ζ := by
    have h1 := hζd ζ (by omega)
    rw [Nat.div_one] at h1
    have h2 : ζ + 1 ≤ 8 * m ^ 7 * (ζ + 1) := Nat.le_mul_of_pos_left (ζ + 1) (by positivity)
    calc (8 * m ^ 3 * (ℓ + 1) ^ 2) ^ 8 ≤ (8 * m ^ 3 * (m ^ 2 * (ζ + 1)) ^ 2) ^ 8 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓup 2)) 8
      _ ≤ ((8 * m ^ 7 * (ζ + 1)) ^ 2) ^ 8 := by
          apply Nat.pow_le_pow_left
          calc 8 * m ^ 3 * (m ^ 2 * (ζ + 1)) ^ 2 = (8 * m ^ 7 * (ζ + 1)) * (ζ + 1) := by ring
            _ ≤ (8 * m ^ 7 * (ζ + 1)) * (8 * m ^ 7 * (ζ + 1)) := Nat.mul_le_mul_left _ h2
            _ = (8 * m ^ 7 * (ζ + 1)) ^ 2 := by ring
      _ = (8 * m ^ 7 * (ζ + 1)) ^ 16 := by rw [← pow_mul]
      _ ≤ 2 ^ ζ := h1
  obtain ⟨w, hwdef⟩ : ∃ w, w = (ζ - 1) / c₀ := ⟨_, rfl⟩
  have hw2 : 2 * w * 2 ^ (2 * m ^ 2) * m ≤ ζ - 1 := by
    have h := Nat.div_mul_le_self (ζ - 1) c₀
    rw [← hwdef, hc₀] at h
    calc 2 * w * 2 ^ (2 * m ^ 2) * m = w * (2 * 2 ^ (2 * m ^ 2) * m) := by ring
      _ ≤ ζ - 1 := h
  have hw1 : 2 * (8 * m ^ 4 * (ℓ + 1) ^ 3) ^ 2 ≤ 2 ^ w := by
    have h1 := hζe ζ (by omega)
    have h2 : ζ / (2 * c₀) ≤ w := by
      rw [hwdef, Nat.le_div_iff_mul_le hc₀pos]
      have h3 := Nat.div_mul_le_self ζ (2 * c₀)
      have h4 : ζ / (2 * c₀) * (2 * c₀) = 2 * (ζ / (2 * c₀) * c₀) := by ring
      rw [h4] at h3
      omega
    have ha : 1 ≤ 128 * m ^ 20 := Nat.mul_pos (by norm_num) (pow_pos hm1 20)
    calc 2 * (8 * m ^ 4 * (ℓ + 1) ^ 3) ^ 2 ≤ 2 * (8 * m ^ 4 * (m ^ 2 * (ζ + 1)) ^ 3) ^ 2 :=
          Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓup 3)) 2)
      _ = 128 * m ^ 20 * (ζ + 1) ^ 6 := by ring
      _ ≤ (128 * m ^ 20) ^ 6 * (ζ + 1) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      _ = (128 * m ^ 20 * (ζ + 1)) ^ 6 := (mul_pow _ _ _).symm
      _ ≤ 2 ^ (ζ / (2 * c₀)) := h1
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h2
  have hζ2 : 2 ≤ ζ := by omega
  exact tail_bound_of_large (N := N) (w := w) hBT hm hK
    (by rw [← hℓdef, ← hζdef]; exact hζ2)
    (by rw [← hℓdef, ← hζdef]; exact hd)
    (by rw [← hℓdef]; exact hw1)
    (by rw [← hℓdef, ← hζdef]; exact hw2)

theorem tailEstimate_of_brunTitchmarsh {C : ℕ} (hBT : BrunTitchmarsh C) : TailEstimate := by
  refine ⟨512 + 8 * (80 + 12 * C) ^ 3, fun K hK => ?_⟩
  have hcardN : ∀ N, (tailSet K N).card ≤ N := by
    intro N
    have h1 : tailSet K N ⊆ Icc 1 N := fun n hn => Finset.mem_Icc.2 (mem_tailSet.1 hn).1
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact h2
  by_cases hK512 : K < 512
  · refine ⟨0, fun N _ => ?_⟩
    calc K * (tailSet K N).card ^ 3 ≤ 512 * N ^ 3 :=
          Nat.mul_le_mul hK512.le (Nat.pow_le_pow_left (hcardN N) 3)
      _ ≤ (512 + 8 * (80 + 12 * C) ^ 3) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hK512' : 512 ≤ K := not_lt.1 hK512

    obtain ⟨m, hm8, hm3, hmK⟩ : ∃ m, 8 ≤ m ∧ m ^ 3 ≤ K ∧ K < (m + 1) ^ 3 := by
      refine ⟨Nat.findGreatest (fun m => m ^ 3 ≤ K) K, ?_, ?_, ?_⟩
      · exact Nat.le_findGreatest (P := fun m => m ^ 3 ≤ K) (by omega) (by norm_num; exact hK512')
      · exact Nat.findGreatest_spec (P := fun m => m ^ 3 ≤ K) (Nat.zero_le K) (by simp)
      · by_contra hnot
        have hle : (Nat.findGreatest (fun m => m ^ 3 ≤ K) K + 1) ^ 3 ≤ K := not_lt.1 hnot
        have hle2 : Nat.findGreatest (fun m => m ^ 3 ≤ K) K + 1 ≤ K :=
          le_trans (Nat.le_self_pow (by norm_num) _) hle
        exact Nat.findGreatest_is_greatest (P := fun m => m ^ 3 ≤ K) (Nat.lt_succ_self _) hle2 hle
    obtain ⟨N₀, hN₀⟩ := tail_bound hBT m K hm8 (by omega)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
    have h2 : (m : ℚ) * ((tailSet K N).card : ℚ) ≤ (80 + 12 * (C : ℚ)) * N := by
      have h3 : (m : ℚ) ^ 3 ≤ (K : ℚ) := by exact_mod_cast hm3
      have h4 : (m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) ≤ 80 + 12 * (C : ℚ) := by
        have h5 : (m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) =
            80 + 12 * C * ((m : ℚ) ^ 3 / K) := by
          field_simp
        rw [h5]
        have h6 : (m : ℚ) ^ 3 / K ≤ 1 := by
          rw [div_le_one hKQ]
          exact h3
        have h7 : 12 * (C : ℚ) * ((m : ℚ) ^ 3 / K) ≤ 12 * (C : ℚ) :=
          mul_le_of_le_one_right (by positivity) h6
        linarith
      calc (m : ℚ) * ((tailSet K N).card : ℚ)
          ≤ (m : ℚ) * ((80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N) :=
            mul_le_mul_of_nonneg_left h1 hmQ.le
        _ = ((m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K)) * N := by ring
        _ ≤ (80 + 12 * (C : ℚ)) * N := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N)
    have h3 : m * (tailSet K N).card ≤ (80 + 12 * C) * N := by exact_mod_cast h2
    have h4 : (m * (tailSet K N).card) ^ 3 ≤ ((80 + 12 * C) * N) ^ 3 := Nat.pow_le_pow_left h3 3
    have h5 : (m + 1) ^ 3 ≤ 8 * m ^ 3 := by
      have h6 : m + 1 ≤ 2 * m := by omega
      calc (m + 1) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left h6 3
        _ = 8 * m ^ 3 := by ring
    calc K * (tailSet K N).card ^ 3 ≤ (8 * m ^ 3) * (tailSet K N).card ^ 3 :=
          Nat.mul_le_mul_right _ (le_trans hmK.le h5)
      _ = 8 * (m * (tailSet K N).card) ^ 3 := by ring
      _ ≤ 8 * ((80 + 12 * C) * N) ^ 3 := Nat.mul_le_mul_left 8 h4
      _ = 8 * (80 + 12 * C) ^ 3 * N ^ 3 := by ring
      _ ≤ (512 + 8 * (80 + 12 * C) ^ 3) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end PowerfreeAliquot
end

section
-- SmallPrimes
open Finset

namespace PowerfreeAliquot

def unsifted (x : ℕ) (𝓛 : Finset ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => ∀ ℓ ∈ 𝓛, ¬ ℓ ∣ n)

theorem mem_unsifted {x n : ℕ} {𝓛 : Finset ℕ} :
    n ∈ unsifted x 𝓛 ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ ℓ ∈ 𝓛, ¬ ℓ ∣ n := by
  simp [unsifted]

theorem card_unsifted_insert {x ℓ : ℕ} {𝓛 : Finset ℕ} (hℓ : ℓ.Prime) (hℓ𝓛 : ℓ ∉ 𝓛)
    (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    (unsifted x (insert ℓ 𝓛)).card + (unsifted (x / ℓ) 𝓛).card = (unsifted x 𝓛).card := by
  classical
  have hunion : unsifted x 𝓛 =
      unsifted x (insert ℓ 𝓛) ∪ (unsifted (x / ℓ) 𝓛).image (fun n => ℓ * n) := by
    ext n
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_unsifted.1 hn
      by_cases hd : ℓ ∣ n
      · right
        obtain ⟨k, rfl⟩ := hd
        refine ⟨k, mem_unsifted.2 ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h | h
          · subst h
            simp at h1
          · exact h
        · rw [Nat.le_div_iff_mul_le hℓ.pos, Nat.mul_comm]
          exact h2
        · intro p hp hpk
          exact h3 p hp (Dvd.dvd.mul_left hpk ℓ)
      · left
        refine mem_unsifted.2 ⟨⟨h1, h2⟩, ?_⟩
        intro p hp
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]
          exact hd
        · exact h3 p h
    · rintro (hn | ⟨k, hk, rfl⟩)
      · obtain ⟨h12, h3⟩ := mem_unsifted.1 hn
        exact mem_unsifted.2 ⟨h12, fun p hp => h3 p (Finset.mem_insert_of_mem hp)⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_unsifted.1 hk
        refine mem_unsifted.2 ⟨⟨Nat.mul_pos hℓ.pos h1, ?_⟩, ?_⟩
        · calc ℓ * k ≤ ℓ * (x / ℓ) := Nat.mul_le_mul_left ℓ h2
            _ ≤ x := Nat.mul_div_le x ℓ
        · intro p hp hpd
          rcases (h𝓛 p hp).dvd_mul.1 hpd with h | h
          · have h4 : p = ℓ := (Nat.prime_dvd_prime_iff_eq (h𝓛 p hp) hℓ).1 h
            exact hℓ𝓛 (h4 ▸ hp)
          · exact h3 p hp h
  have hdisj : Disjoint (unsifted x (insert ℓ 𝓛))
      ((unsifted (x / ℓ) 𝓛).image (fun n => ℓ * n)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨-, hnot⟩ := mem_unsifted.1 hn
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hnot ℓ (Finset.mem_insert_self ℓ 𝓛) (dvd_mul_right ℓ k)
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hℓ.pos h)]

def sieveDensity (𝓛 : Finset ℕ) : ℚ := ∏ ℓ ∈ 𝓛, (1 - (1 : ℚ) / ℓ)

theorem sieveDensity_insert {ℓ : ℕ} {𝓛 : Finset ℕ} (hℓ : ℓ ∉ 𝓛) :
    sieveDensity (insert ℓ 𝓛) = (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 := by
  unfold sieveDensity
  rw [Finset.prod_insert hℓ]

theorem sieveDensity_nonneg_le_one {𝓛 : Finset ℕ} (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    0 ≤ sieveDensity 𝓛 ∧ sieveDensity 𝓛 ≤ 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty => simp [sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    obtain ⟨h0, h1⟩ := ih (fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp))
    have hp1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓp.pos
    have h2 : (0 : ℚ) ≤ (1 : ℚ) / ℓ := by positivity
    have h3 : (1 : ℚ) / ℓ ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hp1
    rw [sieveDensity_insert hℓ]
    refine ⟨mul_nonneg (by linarith) h0, ?_⟩
    calc (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 ≤ 1 * 1 :=
          mul_le_mul (by linarith) h1 h0 (by norm_num)
      _ = 1 := by norm_num

theorem abs_card_unsifted_sub_le (𝓛 : Finset ℕ) (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    ∀ x : ℕ, |((unsifted x 𝓛).card : ℚ) - x * sieveDensity 𝓛| ≤ 2 ^ 𝓛.card - 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty =>
    intro x
    simp [unsifted, sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    intro x
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    have h𝓛' : ∀ p ∈ 𝓛, p.Prime := fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp)
    have ih1 := abs_le.1 (ih h𝓛' x)
    have ih2 := abs_le.1 (ih h𝓛' (x / ℓ))
    have hrec := card_unsifted_insert (x := x) hℓp hℓ h𝓛'
    have hrecQ : ((unsifted x (insert ℓ 𝓛)).card : ℚ) =
        (unsifted x 𝓛).card - (unsifted (x / ℓ) 𝓛).card := by
      have h1 : ((unsifted x (insert ℓ 𝓛)).card : ℚ) + (unsifted (x / ℓ) 𝓛).card =
          (unsifted x 𝓛).card := by exact_mod_cast hrec
      linarith
    obtain ⟨hP0, hP1⟩ := sieveDensity_nonneg_le_one h𝓛'
    have hℓQ : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓp.pos
    have hfl1 : ((x / ℓ : ℕ) : ℚ) ≤ (x : ℚ) / ℓ := by
      have h1 := cast_div_le_mul_one_div x ℓ
      rwa [mul_one_div] at h1
    have hfl2 : (x : ℚ) / ℓ - 1 ≤ ((x / ℓ : ℕ) : ℚ) := by
      have h := Nat.lt_mul_div_succ x hℓp.pos
      have h' : (x : ℚ) < (ℓ : ℚ) * (((x / ℓ : ℕ) : ℚ) + 1) := by exact_mod_cast h
      rw [sub_le_iff_le_add, div_le_iff₀ hℓQ]
      linarith
    have hδ0 : 0 ≤ ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 :=
      mul_nonneg (by linarith) hP0
    have hδ1 : ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 ≤ 1 := by
      calc ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 ≤ 1 * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by norm_num)
        _ = 1 := by norm_num
    have hid : ((unsifted x 𝓛).card : ℚ) - (unsifted (x / ℓ) 𝓛).card -
        x * ((1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛) =
        (((unsifted x 𝓛).card : ℚ) - x * sieveDensity 𝓛) -
          (((unsifted (x / ℓ) 𝓛).card : ℚ) - ((x / ℓ : ℕ) : ℚ) * sieveDensity 𝓛) +
          ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 := by ring
    have hpow : (2 : ℚ) ^ (𝓛.card + 1) - 1 = 2 * (2 ^ 𝓛.card - 1) + 1 := by ring
    rw [Finset.card_insert_of_notMem hℓ, hrecQ, sieveDensity_insert hℓ, hid, hpow, abs_le]
    constructor <;> linarith [ih1.1, ih1.2, ih2.1, ih2.2]

theorem sieveDensity_mul_le_one {𝓛 : Finset ℕ} (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    sieveDensity 𝓛 * (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) ≤ 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty => simp [sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    have h𝓛' : ∀ p ∈ 𝓛, p.Prime := fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp)
    have ih' := ih h𝓛'
    obtain ⟨hP0, hP1⟩ := sieveDensity_nonneg_le_one h𝓛'
    have hx0 : (0 : ℚ) ≤ (1 : ℚ) / ℓ := by positivity
    have hx1 : (1 : ℚ) / ℓ ≤ 1 := by
      have h1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓp.pos
      rw [div_le_one (by linarith)]
      exact h1
    rw [sieveDensity_insert hℓ, Finset.sum_insert hℓ]
    have h1 : (1 - (1 : ℚ) / ℓ) * (sieveDensity 𝓛 * (1 + ∑ p ∈ 𝓛, (1 : ℚ) / p)) ≤
        (1 - (1 : ℚ) / ℓ) * 1 := mul_le_mul_of_nonneg_left ih' (by linarith)
    have h2 : (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * sieveDensity 𝓛 ≤
        (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * 1 :=
      mul_le_mul_of_nonneg_left hP1 (mul_nonneg (by linarith) hx0)
    have h3 : (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 * (1 + ((1 : ℚ) / ℓ + ∑ p ∈ 𝓛, (1 : ℚ) / p)) =
        (1 - (1 : ℚ) / ℓ) * (sieveDensity 𝓛 * (1 + ∑ p ∈ 𝓛, (1 : ℚ) / p)) +
          (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * sieveDensity 𝓛 := by ring
    have h4 : (0 : ℚ) ≤ (1 : ℚ) / ℓ * ((1 : ℚ) / ℓ) := mul_nonneg hx0 hx0
    rw [h3]
    linarith

theorem card_no_exact_prime_le {N Λ : ℕ} (hΛ : 2 ≤ Λ) (𝓛 : Finset ℕ)
    (h𝓛 : ∀ p ∈ 𝓛, p.Prime ∧ Λ ≤ p) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∀ ℓ ∈ 𝓛, ¬ (ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n)) :
    (S.card : ℚ) ≤ N / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) + 2 ^ 𝓛.card + 2 * N / Λ := by
  classical
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = S.filter (fun n => ∃ ℓ ∈ 𝓛, ℓ ^ 2 ∣ n) := ⟨_, rfl⟩
  have hsub : S ⊆ unsifted N 𝓛 ∪ S₂ := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hS n hn
    by_cases h4 : ∃ ℓ ∈ 𝓛, ℓ ^ 2 ∣ n
    · refine Finset.mem_union_right _ ?_
      rw [hS₂]
      exact Finset.mem_filter.2 ⟨hn, h4⟩
    · refine Finset.mem_union_left _ (mem_unsifted.2 ⟨⟨h1, h2⟩, ?_⟩)
      intro ℓ hℓ hd
      exact h3 ℓ hℓ ⟨hd, fun h5 => h4 ⟨ℓ, hℓ, h5⟩⟩
  have hc2 : S₂.card ≤ ∑ d ∈ Icc Λ N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N Λ S₂
    intro n hn
    rw [hS₂] at hn
    obtain ⟨hnS, ℓ, hℓ, hd⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1, h2, -⟩ := hS n hnS
    exact ⟨h1, h2, ℓ, (h𝓛 ℓ hℓ).2, hd⟩
  have hc2Q : (S₂.card : ℚ) ≤ 2 * (N : ℚ) / Λ :=
    le_trans (by exact_mod_cast hc2) (sum_div_sq_le N hΛ)
  have h𝓛p : ∀ p ∈ 𝓛, p.Prime := fun p hp => (h𝓛 p hp).1
  have hc1 := (abs_le.1 (abs_card_unsifted_sub_le 𝓛 h𝓛p N)).2
  have hdens := sieveDensity_mul_le_one h𝓛p
  have hS0 : (0 : ℚ) ≤ ∑ p ∈ 𝓛, (1 : ℚ) / p := Finset.sum_nonneg (fun p _ => by positivity)
  have hPi : sieveDensity 𝓛 ≤ 1 / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) := by
    rw [le_div_iff₀ (by linarith)]
    exact hdens
  have h2 : (N : ℚ) * sieveDensity 𝓛 ≤ N / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) := by
    have h3 := mul_le_mul_of_nonneg_left hPi (Nat.cast_nonneg N)
    rwa [mul_one_div] at h3
  have hcard : (S.card : ℚ) ≤ (unsifted N 𝓛).card + S₂.card := by
    have h3 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast h3
  linarith

def DirichletDivergence : Prop :=
  ∀ q : ℕ, 0 < q → ∀ B : ℕ, ∃ 𝓛 : Finset ℕ,
    (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ q ∣ ℓ + 1) ∧ (B : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ

theorem exists_large_primes (hD : DirichletDivergence) (q : ℕ) (hq : 0 < q) (B Λ : ℕ) :
    ∃ 𝓛 : Finset ℕ, (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ q ∣ ℓ + 1 ∧ Λ ≤ ℓ) ∧
      (B : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ := by
  classical
  obtain ⟨𝓛, h𝓛, hsum⟩ := hD q hq (B + Λ)
  refine ⟨𝓛.filter (fun ℓ => Λ ≤ ℓ), ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
    exact ⟨(h𝓛 ℓ h1).1, (h𝓛 ℓ h1).2, h2⟩
  · have hsplit : ∑ ℓ ∈ 𝓛.filter (fun ℓ => Λ ≤ ℓ), (1 : ℚ) / ℓ +
        ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ = ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ :=
      Finset.sum_filter_add_sum_filter_not 𝓛 _ _
    have hsmall : ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ ≤ (Λ : ℚ) := by
      calc ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ
          ≤ ∑ _ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            have hp := (h𝓛 ℓ (Finset.mem_filter.1 hℓ).1).1
            have h1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hp.pos
            rw [div_le_one (by linarith)]
            exact h1
        _ = ((𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ)).card : ℚ) := by simp
        _ ≤ (Λ : ℚ) := by
            have hsub : 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ) ⊆ Finset.range Λ := by
              intro ℓ hℓ
              have h1 := (Finset.mem_filter.1 hℓ).2
              exact Finset.mem_range.2 (by omega)
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_range] at h2
            exact_mod_cast h2
    push_cast at hsum
    linarith

end PowerfreeAliquot
end

section
-- Corollary
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem powerfulPart_dvd {n : ℕ} (hn : n ≠ 0) : powerfulPart n ∣ n := by
  have h := Finset.prod_dvd_prod_of_subset
    (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)) n.primeFactors
    (fun p => p ^ n.factorization p) (Finset.filter_subset _ _)
  rw [← Nat.prod_primeFactors_pow_factorization hn] at h
  exact h

theorem pow_dvd_powerfulPart_iff {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hk : 2 ≤ k) :
    p ^ k ∣ powerfulPart n ↔ p ^ k ∣ n := by
  constructor
  · intro h
    exact Dvd.dvd.trans h (powerfulPart_dvd hn)
  · intro h
    have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).1 h
    have hpn : p ∣ n := Dvd.dvd.trans (dvd_pow_self p (by omega)) h
    have hmem : p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p) :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩, by omega⟩
    exact Dvd.dvd.trans (pow_dvd_pow p hle)
      (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hmem)

theorem isPowerFree_iff_of_powerfulPart_eq {n m k : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hk : 2 ≤ k)
    (h : powerfulPart m = powerfulPart n) : IsPowerFree k n ↔ IsPowerFree k m := by
  unfold IsPowerFree
  constructor
  · intro H p hp hd
    apply H p hp
    rw [← pow_dvd_powerfulPart_iff hn hp hk, ← h]
    exact (pow_dvd_powerfulPart_iff hm hp hk).2 hd
  · intro H p hp hd
    apply H p hp
    rw [← pow_dvd_powerfulPart_iff hm hp hk, h]
    exact (pow_dvd_powerfulPart_iff hn hp hk).2 hd

theorem conjecture_of_mainTheorem (h : MainTheorem) (k : ℕ) (hk : 2 ≤ k) :
    PollackSinghaRoyConjecture k := by
  intro M hM
  obtain ⟨N₀, hN₀⟩ := h (2 * M) (by omega)
  refine ⟨max N₀ (2 * M), fun N hN => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * M ≤ N := le_trans (le_max_right _ _) hN
  have hmain := hN₀ N hN1
  have hsub : conjectureExceptions k N ⊆ insert 1 (mainExceptions N) := by
    intro n hn
    obtain ⟨hnI, hnot⟩ := mem_conjectureExceptions.1 hn
    by_cases h1 : n = 1
    · subst h1
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine mem_mainExceptions.2 ⟨hnI, fun heq => hnot ?_⟩
      have hn0 : n ≠ 0 := by omega
      have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
      exact isPowerFree_iff_of_powerfulPart_eq hn0 hs0 hk heq
  have hcard : (conjectureExceptions k N).card ≤ (mainExceptions N).card + 1 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have h3 : M * (conjectureExceptions k N).card ≤ M * ((mainExceptions N).card + 1) :=
    Nat.mul_le_mul_left M hcard
  nlinarith [h3, hmain, hN2]

end PowerfreeAliquot
end

section
-- Main
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem powerfulPart_eq_of_factorization {a b : ℕ}
    (h : ∀ p, p.Prime → (2 ≤ a.factorization p ∨ 2 ≤ b.factorization p) →
      a.factorization p = b.factorization p) :
    powerfulPart a = powerfulPart b := by
  unfold powerfulPart
  have hmem : ∀ c : ℕ, ∀ p, p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p) ↔
      p.Prime ∧ 2 ≤ c.factorization p := by
    intro c p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, h2⟩
    · rintro ⟨_, h2⟩
      refine ⟨?_, h2⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
  have hset : a.primeFactors.filter (fun p => 2 ≤ a.factorization p) =
      b.primeFactors.filter (fun p => 2 ≤ b.factorization p) := by
    ext p
    rw [hmem a p, hmem b p]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨hp, by rw [← h p hp (Or.inl h2)]; exact h2⟩
    · rintro ⟨hp, h2⟩
      exact ⟨hp, by rw [h p hp (Or.inr h2)]; exact h2⟩
  rw [hset]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpp, h2⟩ := (hmem b p).1 hp
  rw [h p hpp (Or.inr h2)]

theorem factorization_s_eq {p t ℓ n : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hmod : p ^ t ∣ ℓ + 1)
    (h1 : ℓ ∣ n) (h2 : ¬ ℓ ^ 2 ∣ n) (hn : 2 ≤ n) (hpt : ¬ p ^ t ∣ n) :
    (s n).factorization p = n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
  have hiff : ∀ j, j ≤ t → (p ^ j ∣ s n ↔ p ^ j ∣ n) :=
    fun j hj => pow_dvd_s_iff hℓ hmod h1 h2 hj
  have hlt : n.factorization p < t := by
    by_contra hge
    exact hpt ((hp.pow_dvd_iff_le_factorization hn0).2 (not_lt.1 hge))
  apply le_antisymm
  · by_contra hgt
    have h3 : n.factorization p + 1 ≤ (s n).factorization p := by omega
    have h4 : p ^ (n.factorization p + 1) ∣ s n := (hp.pow_dvd_iff_le_factorization hs0).2 h3
    have h5 : p ^ (n.factorization p + 1) ∣ n := (hiff _ (by omega)).1 h4
    have h6 := (hp.pow_dvd_iff_le_factorization hn0).1 h5
    omega
  · have h3 : p ^ (n.factorization p) ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 (le_refl _)
    have h4 : p ^ (n.factorization p) ∣ s n := (hiff _ hlt.le).2 h3
    exact (hp.pow_dvd_iff_le_factorization hs0).1 h4

theorem card_le_of_small_prime_pow_dvd (N K t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ p, 2 ≤ p ∧ p ≤ K ∧ p ^ t ∣ n) :
    S.card ≤ K * (N / 2 ^ t) := by
  classical
  have hsub : S ⊆ (Icc 2 K).biUnion (fun p => (Ioc 0 N).filter (fun x => p ^ t ∣ x)) := by
    intro n hn
    obtain ⟨h1, h2, p, hp2, hpK, hd⟩ := hS n hn
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_Icc.2 ⟨hp2, hpK⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, h2⟩, hd⟩⟩
  calc S.card ≤ ((Icc 2 K).biUnion (fun p => (Ioc 0 N).filter (fun x => p ^ t ∣ x))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Icc 2 K, ((Ioc 0 N).filter (fun x => p ^ t ∣ x)).card := Finset.card_biUnion_le
    _ = ∑ p ∈ Icc 2 K, N / p ^ t :=
        Finset.sum_congr rfl (fun p _ => Nat.Ioc_filter_dvd_card_eq_div N (p ^ t))
    _ ≤ ∑ _p ∈ Icc 2 K, N / 2 ^ t := by
        apply Finset.sum_le_sum
        intro p hp
        have h2p : 2 ≤ p := (Finset.mem_Icc.1 hp).1
        exact Nat.div_le_div_left (Nat.pow_le_pow_left h2p t) (by positivity)
    _ = (K + 1 - 2) * (N / 2 ^ t) := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    _ ≤ K * (N / 2 ^ t) := Nat.mul_le_mul_right _ (by omega)

theorem mainTheorem_of_hypotheses {C : ℕ} (hBT : BrunTitchmarsh C) (hD : DirichletDivergence) :
    MainTheorem := by
  classical
  intro M hM
  obtain ⟨m, hmdef⟩ : ∃ m, m = 640 * M := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = 96 * C * M * m ^ 2 + 8 * M + 2 := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = 4 * M * K := ⟨_, rfl⟩
  have hm8 : 8 ≤ m := by omega
  have hK2 : 2 ≤ K := by omega
  obtain ⟨N₁, hN₁⟩ := tail_bound hBT m K hm8 (by omega)
  have hL : ∀ p : ℕ, ∃ 𝓛 : Finset ℕ, 0 < p →
      (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ p ^ t ∣ ℓ + 1 ∧ 16 * M * K + 2 ≤ ℓ) ∧
        ((16 * M * K : ℕ) : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ := by
    intro p
    by_cases hp : 0 < p
    · obtain ⟨𝓛, h1, h2⟩ :=
        exists_large_primes hD (p ^ t) (pow_pos hp t) (16 * M * K) (16 * M * K + 2)
      exact ⟨𝓛, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose 𝓛 h𝓛 using hL
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ p ∈ Icc 1 K, 2 ^ (𝓛 p).card := ⟨_, rfl⟩
  refine ⟨max N₁ (16 * M * K * G), fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNG : 16 * M * K * G ≤ N := le_trans (le_max_right _ _) hN
  have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hNQ : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have h16 : (0 : ℚ) < 16 * (M : ℚ) * K := by positivity

  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℕ → Finset ℕ, E₁ = fun p => (mainExceptions N).filter
      (fun n => ∀ ℓ ∈ 𝓛 p, ¬ (ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = (mainExceptions N).filter
      (fun n => ∃ p, 2 ≤ p ∧ p ≤ K ∧ p ^ t ∣ n) := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E₃, E₃ = (mainExceptions N).filter
      (fun n => ∃ d, K + 1 ≤ d ∧ d ^ 2 ∣ n) := ⟨_, rfl⟩
  have hmemE : ∀ n ∈ mainExceptions N, 2 ≤ n ∧ n ≤ N := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, hne⟩ := mem_mainExceptions.1 hn
    refine ⟨?_, h2⟩
    by_contra hlt
    have h3 : n = 1 := by omega
    subst h3
    apply hne
    simp [powerfulPart, s_one]

  have hcover : mainExceptions N ⊆
      ((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂ ∪ E₃ ∪ tailSet K N := by
    intro n hn
    obtain ⟨hn2, hnN⟩ := hmemE n hn
    obtain ⟨-, hne⟩ := mem_mainExceptions.1 hn
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hn1, hn2'⟩, hn3⟩, hn4⟩ := hnot
    apply hne
    apply powerfulPart_eq_of_factorization
    intro p hp hor
    have hn0 : n ≠ 0 := by omega
    have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
    by_cases hpK : p ≤ K
    · have hpt : ¬ p ^ t ∣ n := by
        intro hd
        apply hn2'
        rw [hE₂]
        exact Finset.mem_filter.2 ⟨hn, p, hp.two_le, hpK, hd⟩
      have hex : ∃ ℓ ∈ 𝓛 p, ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n := by
        by_contra hno
        apply hn1
        refine Finset.mem_biUnion.2
          ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.pos, hpK⟩, hp⟩, ?_⟩
        rw [hE₁]
        exact Finset.mem_filter.2 ⟨hn, fun ℓ hℓ hd => hno ⟨ℓ, hℓ, hd⟩⟩
      obtain ⟨ℓ, hℓ, hℓn, hℓ2⟩ := hex
      obtain ⟨hℓp, hmod, -⟩ := (h𝓛 p hp.pos).1 ℓ hℓ
      exact factorization_s_eq hp hℓp hmod hℓn hℓ2 hn2 hpt
    · exfalso
      have hpK' : K < p := not_le.1 hpK
      rcases hor with h2 | h2
      · apply hn4
        exact mem_tailSet.2 ⟨⟨by omega, hnN⟩, p, hp, hpK',
          (hp.pow_dvd_iff_le_factorization hs0).2 h2⟩
      · apply hn3
        rw [hE₃]
        exact Finset.mem_filter.2
          ⟨hn, p, by omega, (hp.pow_dvd_iff_le_factorization hn0).2 h2⟩
  have hcardN : (mainExceptions N).card ≤
      ∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card + E₂.card + E₃.card +
        (tailSet K N).card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂ ∪ E₃)
      (tailSet K N)
    have h3 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂) E₃
    have h4 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁) E₂
    have h5 : (((Icc 1 K).filter Nat.Prime).biUnion E₁).card ≤
        ∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card := Finset.card_biUnion_le
    omega

  have hc1 : ∀ p ∈ (Icc 1 K).filter Nat.Prime,
      ((E₁ p).card : ℚ) ≤ (N : ℚ) / (4 * M * K) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨h𝓛1, h𝓛2⟩ := h𝓛 p hpp.pos
    have h1 := card_no_exact_prime_le (N := N) (by omega : 2 ≤ 16 * M * K + 2) (𝓛 p)
      (fun ℓ hℓ => ⟨(h𝓛1 ℓ hℓ).1, (h𝓛1 ℓ hℓ).2.2⟩) (E₁ p)
      (by
        intro n hn
        rw [hE₁] at hn
        obtain ⟨hnE, hno⟩ := Finset.mem_filter.1 hn
        have h2 := (hmemE n hnE).1
        exact ⟨by omega, (hmemE n hnE).2, hno⟩)
    have hS : (16 : ℚ) * M * K ≤ 1 + ∑ ℓ ∈ 𝓛 p, (1 : ℚ) / ℓ := by
      have h2 := h𝓛2
      push_cast at h2
      linarith
    have hi : (N : ℚ) / (1 + ∑ ℓ ∈ 𝓛 p, (1 : ℚ) / ℓ) ≤ (N : ℚ) / (16 * M * K) :=
      div_le_div_of_nonneg_left hNQ h16 hS
    have hii : (2 : ℚ) ^ (𝓛 p).card ≤ (N : ℚ) / (16 * M * K) := by
      rw [le_div_iff₀ h16]
      have h2 : 2 ^ (𝓛 p).card ≤ G := by
        rw [hG]
        exact Finset.single_le_sum (f := fun p => 2 ^ (𝓛 p).card)
          (fun _ _ => Nat.zero_le _) hpI
      have h3 : 2 ^ (𝓛 p).card * (16 * M * K) ≤ N := by
        calc 2 ^ (𝓛 p).card * (16 * M * K) ≤ G * (16 * M * K) := Nat.mul_le_mul_right _ h2
          _ = 16 * M * K * G := by ring
          _ ≤ N := hNG
      exact_mod_cast h3
    have hiii : 2 * (N : ℚ) / ((16 * M * K + 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / (16 * M * K) := by
      apply div_le_div_of_nonneg_left (by positivity) h16
      push_cast
      linarith
    have hsum : (N : ℚ) / (16 * M * K) + (N : ℚ) / (16 * M * K) + 2 * (N : ℚ) / (16 * M * K) =
        (N : ℚ) / (4 * M * K) := by
      field_simp
      ring
    linarith
  have hc1sum : ((∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card : ℕ) : ℚ) ≤
      (N : ℚ) / (4 * M) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, ((E₁ p).card : ℚ)
        ≤ ∑ _p ∈ (Icc 1 K).filter Nat.Prime, (N : ℚ) / (4 * M * K) := Finset.sum_le_sum hc1
      _ = (((Icc 1 K).filter Nat.Prime).card : ℚ) * ((N : ℚ) / (4 * M * K)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℚ) * ((N : ℚ) / (4 * M * K)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : ((Icc 1 K).filter Nat.Prime).card ≤ K := by
            have h2 := Finset.card_le_card (Finset.filter_subset Nat.Prime (Icc 1 K))
            rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
            exact h2
          exact_mod_cast h1
      _ = (N : ℚ) / (4 * M) := by
          field_simp

  have hc2 : (E₂.card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 : E₂.card ≤ K * (N / 2 ^ t) := by
      apply card_le_of_small_prime_pow_dvd N K t E₂
      intro n hn
      rw [hE₂] at hn
      obtain ⟨hnE, h⟩ := Finset.mem_filter.1 hn
      have h2 := (hmemE n hnE).1
      exact ⟨by omega, (hmemE n hnE).2, h⟩
    have h2 : (4 : ℚ) * M * K ≤ ((2 ^ t : ℕ) : ℚ) := by
      have h3 : 4 * M * K ≤ 2 ^ t := by
        rw [htdef]
        exact Nat.lt_two_pow_self.le
      exact_mod_cast h3
    have hT : (0 : ℚ) < ((2 ^ t : ℕ) : ℚ) := by exact_mod_cast (by positivity : 0 < 2 ^ t)
    have h4 := cast_div_le_mul_one_div N (2 ^ t)
    calc (E₂.card : ℚ) ≤ ((K * (N / 2 ^ t) : ℕ) : ℚ) := by exact_mod_cast h1
      _ = (K : ℚ) * ((N / 2 ^ t : ℕ) : ℚ) := by rw [Nat.cast_mul]
      _ ≤ (K : ℚ) * ((N : ℚ) * (1 / ((2 ^ t : ℕ) : ℚ))) :=
          mul_le_mul_of_nonneg_left h4 hKQ.le
      _ ≤ (N : ℚ) / (4 * M) := by
          rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ hT (by positivity)]
          have h5 := mul_le_mul_of_nonneg_left h2 hNQ
          linarith

  have hc3 : (E₃.card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 : E₃.card ≤ ∑ d ∈ Icc (K + 1) N, N / d ^ 2 := by
      apply card_le_of_sq_dvd N (K + 1) E₃
      intro n hn
      rw [hE₃] at hn
      obtain ⟨hnE, h⟩ := Finset.mem_filter.1 hn
      have h2 := (hmemE n hnE).1
      exact ⟨by omega, (hmemE n hnE).2, h⟩
    have h2 := sum_div_sq_le N (Z := K + 1) (by omega)
    have h3 : (8 : ℚ) * M ≤ ((K + 1 : ℕ) : ℚ) := by
      have h4 : 8 * M ≤ K + 1 := by omega
      exact_mod_cast h4
    have hK1 : (0 : ℚ) < ((K + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < K + 1)
    calc (E₃.card : ℚ) ≤ ((∑ d ∈ Icc (K + 1) N, N / d ^ 2 : ℕ) : ℚ) := by exact_mod_cast h1
      _ ≤ 2 * (N : ℚ) / ((K + 1 : ℕ) : ℚ) := h2
      _ ≤ (N : ℚ) / (4 * M) := by
          rw [div_le_div_iff₀ hK1 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_left h3 hNQ
          linarith

  have hc4 : ((tailSet K N).card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 := hN₁ N hNN₁
    have hmQ' : (m : ℚ) = 640 * M := by
      rw [hmdef]
      push_cast
      ring
    have h80 : 80 / (m : ℚ) = 1 / (8 * M) := by
      rw [hmQ']
      field_simp
      ring
    have h96 : 12 * (C : ℚ) * (m : ℚ) ^ 2 / K ≤ 1 / (8 * M) := by
      rw [div_le_div_iff₀ hKQ (by positivity)]
      have h2 : 96 * C * M * m ^ 2 ≤ K := by omega
      have h3 : (96 : ℚ) * C * M * (m : ℚ) ^ 2 ≤ K := by exact_mod_cast h2
      linarith
    calc ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := h1
      _ ≤ (1 / (8 * M) + 1 / (8 * M)) * N := by
          apply mul_le_mul_of_nonneg_right _ hNQ
          linarith [h80.le]
      _ = (N : ℚ) / (4 * M) := by
          field_simp
          ring

  have hfinalQ : ((mainExceptions N).card : ℚ) ≤ 4 * ((N : ℚ) / (4 * M)) := by
    have h1 : ((mainExceptions N).card : ℚ) ≤
        ((∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card : ℕ) : ℚ) + E₂.card + E₃.card +
          (tailSet K N).card := by exact_mod_cast hcardN
    linarith
  have h4 : 4 * ((N : ℚ) / (4 * M)) = (N : ℚ) / M := by
    field_simp
  rw [h4] at hfinalQ
  have hres : (M : ℚ) * ((mainExceptions N).card : ℚ) ≤ N := by
    calc (M : ℚ) * ((mainExceptions N).card : ℚ) ≤ (M : ℚ) * ((N : ℚ) / M) :=
          mul_le_mul_of_nonneg_left hfinalQ hMQ.le
      _ = N := by
          field_simp
  exact_mod_cast hres

theorem conjecture_of_hypotheses {C : ℕ} (hBT : BrunTitchmarsh C) (hD : DirichletDivergence)
    (k : ℕ) (hk : 2 ≤ k) : PollackSinghaRoyConjecture k :=
  conjecture_of_mainTheorem (mainTheorem_of_hypotheses hBT hD) k hk

end PowerfreeAliquot
end

noncomputable section
-- AuxResults
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ 
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end

noncomputable section
-- Basic
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - (BoundingSieve.nu (self := s)) p))

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = (BoundingSieve.nu (self := s)) d * ∏ p ∈ d.primeFactors, 1/(1 - (BoundingSieve.nu (self := s)) p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors (BoundingSieve.prodPrimes (self := s))) : (BoundingSieve.nu (self := s)) d ≠ 0 := by
  apply _root_.ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, (BoundingSieve.weights (self := s)) d * (delta) (Nat.gcd (BoundingSieve.prodPrimes (self := s)) d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) (hd_ne_one : d ≠ 1) : (BoundingSieve.nu (self := s)) d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ (BoundingSieve.prodPrimes (self := s))) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ (BoundingSieve.prodPrimes (self := s)) := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : (BoundingSieve.nu (self := s)) l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * ((BoundingSieve.nu (self := s)) d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree (BoundingSieve.nu (self := s)) s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact multiplicative_zero_of_zero_dvd (BoundingSieve.nu (self := s)) s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    ((BoundingSieve.nu (self := s)) d)⁻¹ = ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * ((BoundingSieve.nu (self := s)) y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by
  calc
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ (BoundingSieve.totalMass (self := s)) * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        (BoundingSieve.nu (self := s)) d1 * w d1 * (BoundingSieve.nu (self := s)) d2 * w d2 * ((BoundingSieve.nu (self := s)) (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ (BoundingSieve.prodPrimes (self := s)) :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s))) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (BoundingSieve.nu (self := s)) d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)), (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ (BoundingSieve.prodPrimes (self := s)) := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve
end

noncomputable section
-- Selberg
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) then
    ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0 := by
  by_cases h_dvd : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans (((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ (SelbergSieve.level (self := s))) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ (SelbergSieve.level (self := s)) _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
        1 / (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l *
          (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) (hm : m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    k * m ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if k ∣ d then
            (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ∣ d
          then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      (BoundingSieve.totalMass (self := SelbergSieve.toBoundingSieve (self := s))) / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ (BoundingSieve.totalMass (self := SelbergSieve.toBoundingSieve (self := s))) * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end

noncomputable section
-- SelbergBounds
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

namespace Sieve

lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem zeta_pos_of_prime : ∀ (p : ℕ), Nat.Prime p → (0:ℝ) < (↑ζ:ArithmeticFunction ℝ) p := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num

theorem zeta_lt_self_of_prime : ∀ (p : ℕ), Nat.Prime p → (↑ζ:ArithmeticFunction ℝ) p < (p:ℝ) := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num;
  exact Nat.succ_le_iff.mp (Nat.Prime.two_le hp)

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    constructor; constructor
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

lemma sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

lemma Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [if_neg, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end

noncomputable section
-- HarmonicCoprime
namespace AmicableHarmonic
open scoped BigOperators

theorem removeMultiples (F : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (_hpos : ∀ n ∈ F, 0 < n)
    (hclosed : ∀ n ∈ F, p ∣ n → n / p ∈ F) :
    (1 - (1 : ℝ) / p) * ∑ n ∈ F, (1 : ℝ) / n ≤
      ∑ n ∈ F.filter (fun n => ¬p ∣ n), (1 : ℝ) / n := by
  classical
  let D := F.filter (fun n => p ∣ n)
  have hinj : Set.InjOn (fun n : ℕ => n / p) D := by
    intro n hn m hm hnm
    have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have hm' := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    change n / p = m / p at hnm
    rw [hnm] at hn'
    omega
  have hsub : D.image (fun n => n / p) ⊆ F := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact hclosed n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have hdiv : ∑ n ∈ D, (1 : ℝ) / n ≤ (1 / p) * ∑ n ∈ F, (1 : ℝ) / n := by
    calc
      _ = (1 / p : ℝ) * ∑ n ∈ D, (1 : ℝ) / (n / p : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
        have hncast : ((n / p : ℕ) : ℝ) * p = n := by exact_mod_cast hn'
        rw [← hncast, one_div_mul_one_div]
        congr 1
        ring
      _ = (1 / p : ℝ) * ∑ a ∈ D.image (fun n => n / p), (1 : ℝ) / a := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)) (by positivity)
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun n => p ∣ n) (fun n => (1 : ℝ) / n)
  change (∑ n ∈ D, (1 : ℝ) / n) + _ = _ at hsplit
  nlinarith

theorem sieveHarmonicLower (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p)) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬p ∣ n), (1 : ℝ) / n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime := hP p (Finset.mem_insert_self _ _)
    have hP' := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let F := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ P, ¬q ∣ n)
    have hpos : ∀ n ∈ F, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hclosed : ∀ n ∈ F, p ∣ n → n / p ∈ F := by
      intro n hn hpn
      obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
      have hn0 := (Finset.mem_Icc.mp hnI).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn0 hpn) hprime.pos
      · exact (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hnI).2
      · intro q hq hqd
        exact hnP q hq (hqd.trans (Nat.div_dvd_of_dvd hpn))
    have hr := removeMultiples F hprime.pos hpos hclosed
    have hnonneg : 0 ≤ 1 - (1 : ℝ) / p := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
      norm_num at hh
      simpa only [one_div] using sub_nonneg.mpr hh
    rw [Finset.prod_insert hp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hP') hnonneg).trans ?_
    have hF : (Finset.Icc 1 N).filter (fun n => ∀ q ∈ insert p P, ¬q ∣ n) =
        F.filter (fun n => ¬p ∣ n) := by
      ext n
      simp [F, and_assoc, and_left_comm, and_comm]
    rw [hF]
    exact hr

theorem totientRatioProduct {d : ℕ} (hd : 0 < d) :
    (d.totient : ℝ) / d = ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / p) := by
  have hh := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at hh
  rw [hh]
  field_simp

theorem coprimePrimeFactors {d n : ℕ} (hd : d ≠ 0) :
    (∀ p ∈ d.primeFactors, ¬p ∣ n) ↔ n.Coprime d := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) hpn
  · intro h p hp hpn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hp, hpn, Nat.dvd_of_mem_primeFactors hp⟩) h

theorem coprimeHarmonicLower (N d : ℕ) (hd : 0 < d) :
    ((d.totient : ℝ) / d) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime d), (1 : ℝ) / n := by
  rw [totientRatioProduct hd]
  simpa only [coprimePrimeFactors hd.ne'] using
    sieveHarmonicLower d.primeFactors N (fun p hp => Nat.prime_of_mem_primeFactors hp)

end AmicableHarmonic
end

noncomputable section
-- SieveSupport
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
open BoundingSieve SelbergSieve Sieve
namespace AmicableSieve

theorem sieveDenominatorSupport (s : SelbergSieve)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    obtain ⟨hm, hsupport⟩ := Finset.mem_filter.mp hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · exact hsupport p hp
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem sieveDenominatorCoprime (s : SelbergSieve) (d : ℕ) (hd : 0 < d)
    (hnu : s.nu = (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → ¬p ∣ d → p ∣ s.prodPrimes) :
    (d.totient : ℝ) / d * (Real.log s.level / 2) ≤ s.selbergBoundingSum := by
  classical
  let I := Finset.Icc 1 ⌊Real.sqrt s.level⌋₊
  let C := I.filter (fun m => m.Coprime d)
  let F := I.filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes)
  have hCF : C ⊆ F := by
    intro m hm
    obtain ⟨hmI, hmC⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmI, fun p hp => ?_⟩
    apply hP p (Nat.prime_of_mem_primeFactors hp)
    · have hpm : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_mem_primeFactors hp
      have hmlevel : (m : ℝ) ≤ Real.sqrt s.level :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (Finset.mem_Icc.mp hmI).2
      exact hpm.trans (hmlevel.trans (Sieve.sqrt_le_self _ s.one_le_level))
    · intro hpd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpd⟩) hmC
  have hcomp : CompletelyMultiplicative s.nu := by
    rw [hnu]
    exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
  have hnonneg : ∀ n, 0 ≤ s.nu n := by
    intro n
    rw [hnu]
    apply div_nonneg
    · by_cases hn : n = 0 <;> simp [hn]
    · simp
  have hlt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1 := s.nu_lt_one_of_prime
  have hden := sieveDenominatorSupport s hcomp hnonneg hlt
  have heq : ∀ m ∈ F, s.nu m = 1 / (m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      omega
    simp [hnu, ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hm0]
  have hsum : ∑ m ∈ C, (1 : ℝ) / m ≤ s.selbergBoundingSum := by
    calc
      _ ≤ ∑ m ∈ F, (1 : ℝ) / m := Finset.sum_le_sum_of_subset_of_nonneg hCF
        (fun _ _ _ => by positivity)
      _ = ∑ m ∈ F, s.nu m := Finset.sum_congr rfl (fun m hm => (heq m hm).symm)
      _ ≤ _ := hden
  have hh := AmicableHarmonic.coprimeHarmonicLower ⌊Real.sqrt s.level⌋₊ d hd
  have hsqrt : 1 ≤ Real.sqrt s.level := by
    rw [Real.le_sqrt (by norm_num) (by linarith [s.one_le_level])]
    simpa using s.one_le_level
  have hlog := Aux.log_le_sum_inv (Real.sqrt s.level) hsqrt
  have hlog' : Real.log s.level / 2 ≤ ∑ n ∈ I, (1 : ℝ) / n := by
    rw [Real.log_sqrt (by linarith [s.one_le_level])] at hlog
    simpa only [one_div] using hlog
  exact ((mul_le_mul_of_nonneg_left hlog' (by positivity)).trans hh).trans hsum

end AmicableSieve
end

noncomputable section
-- ProgressionSieve
namespace AmicableProgressions
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega
open BoundingSieve SelbergSieve

theorem countResidueError (N d a : ℕ) (hd : 0 < d) :
    |(((Finset.range N).filter (fun n => Nat.ModEq d n a)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have hdivlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have hdivhi : (N : ℝ) / d < (N / d : ℕ) + 1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    have hh := Nat.mod_lt N hd
    have heq := Nat.div_add_mod N d
    have hh' : N < (N / d + 1) * d := by nlinarith
    exact_mod_cast hh'
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem congruenceIntersection {d q a n : ℕ} (hc : d.Coprime q) :
    (d ∣ n ∧ Nat.ModEq q n a) ↔ Nat.ModEq (d * q) n (Nat.chineseRemainder hc 0 a) := by
  constructor
  · rintro ⟨hd, hq⟩
    exact Nat.chineseRemainder_modEq_unique hc (Nat.modEq_zero_iff_dvd.mpr hd) hq
  · intro h
    have h1 := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
    refine ⟨Nat.modEq_zero_iff_dvd.mp ?_, ?_⟩
    · exact h1.1.trans (Nat.chineseRemainder hc 0 a).property.1
    · exact h1.2.trans (Nat.chineseRemainder hc 0 a).property.2

noncomputable def sievingPrimes (q : ℕ) (z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)

noncomputable def primeProduct (q : ℕ) (z : ℝ) : ℕ := ∏ p ∈ sievingPrimes q z, p

theorem primeProductSquarefree (q : ℕ) (z : ℝ) : Squarefree (primeProduct q z) := by
  apply (squarefree_primorial ⌊z⌋₊).squarefree_of_dvd
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem primeProductCoprime (q : ℕ) (z : ℝ) : (primeProduct q z).Coprime q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hpP, hpq⟩ := Finset.mem_filter.mp hp
  exact (Nat.prime_of_mem_primesLE hpP).coprime_iff_not_dvd.mpr hpq

noncomputable def progressionSieve (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (Finset.range N).filter (fun n => Nat.ModEq q n a)
  prodPrimes := primeProduct q z
  prodPrimes_squarefree := primeProductSquarefree q z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) / q
  nu := (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ => by
    simp [ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hp.ne_zero,
      Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hp.ne_zero, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  level := z
  one_le_level := hz

theorem progressionRemainder (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q)
    {d : ℕ} (hd : d ∣ primeProduct q z) :
    |(progressionSieve N q a z hz).rem d| ≤ 1 := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (primeProductSquarefree q z).ne_zero.bot_lt
  have hc : d.Coprime q := (primeProductCoprime q z).of_dvd_left hd
  let v := Nat.chineseRemainder hc 0 a
  have hmult : (progressionSieve N q a z hz).multSum d =
      (((Finset.range N).filter (fun n => Nat.ModEq (d * q) n v)).card : ℝ) := by
    simp only [multSum, progressionSieve]
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hset : ((Finset.range N).filter (fun n => Nat.ModEq q n a ∧ d ∣ n)) =
        (Finset.range N).filter (fun n => Nat.ModEq (d * q) n v) := by
      ext n
      simp only [Finset.mem_filter]
      rw [(and_comm : Nat.ModEq q n a ∧ d ∣ n ↔ d ∣ n ∧ Nat.ModEq q n a), congruenceIntersection hc]
    rw [hset]
    simp
  have hh := countResidueError N (d * q) v (mul_pos hd0 hq)
  rw [rem, hmult]
  have hnu : (progressionSieve N q a z hz).nu d = (1 : ℝ) / d := by
    simp [progressionSieve, ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hd0.ne']
  rw [hnu]
  change |(_ : ℝ) - (1 / d) * ((N : ℝ) / q)| ≤ 1
  convert hh using 2
  push_cast
  ring

theorem progressionDenominator (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q) :
    (q.totient : ℝ) / q * (Real.log z / 2) ≤
      (progressionSieve N q a z hz).selbergBoundingSum := by
  apply AmicableSieve.sieveDenominatorCoprime (progressionSieve N q a z hz) q hq rfl
  intro p hp hpz hpq
  change p ∣ ∏ r ∈ sievingPrimes q z, r
  apply Finset.dvd_prod_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpq⟩
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hpz, hp⟩

theorem progressionErrorSum (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q) :
    ∑ d ∈ (primeProduct q z).divisors,
      (if (d : ℝ) ≤ z then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
        |(progressionSieve N q a z hz).rem d| else 0) ≤ z * (1 + Real.log z) ^ 3 := by
  calc
    _ ≤ ∑ d ∈ (primeProduct q z).divisors,
        if (d : ℝ) ≤ z then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · exact mul_le_of_le_one_right (by positivity)
          (progressionRemainder N q a z hz hq (Nat.dvd_of_mem_divisors hd))
      · rfl
    _ ≤ _ := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow z hz (primeProductSquarefree q z)

theorem progressionSiftedBound (N q a : ℕ) (z : ℝ) (hz : 1 < z) (hq : 0 < q) :
    (progressionSieve N q a z hz.le).siftedSum ≤
      2 * N / ((q.totient : ℝ) * Real.log z) + z * (1 + Real.log z) ^ 3 := by
  have hden := progressionDenominator N q a z hz.le hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hlower : 0 < (q.totient : ℝ) / q * (Real.log z / 2) := by positivity
  have hmain : ((N : ℝ) / q) / (progressionSieve N q a z hz.le).selbergBoundingSum ≤
      2 * N / ((q.totient : ℝ) * Real.log z) := by
    calc
      _ ≤ ((N : ℝ) / q) / ((q.totient : ℝ) / q * (Real.log z / 2)) :=
        div_le_div_of_nonneg_left (by positivity) hlower hden
      _ = _ := by field_simp
  exact (SelbergSieve.selberg_bound_simple (progressionSieve N q a z hz.le)).trans
    (add_le_add hmain (progressionErrorSum N q a z hz.le hq))

theorem primeDivisorProductSmall {q p : ℕ} {z : ℝ} (hp : p.Prime)
    (hpd : p ∣ primeProduct q z) : p ≤ ⌊z⌋₊ := by
  have hm : p ∈ (primeProduct q z).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpd, (primeProductSquarefree q z).ne_zero⟩
  have hprod : (primeProduct q z).primeFactors = sievingPrimes q z :=
    Nat.primeFactors_prod (fun r hr => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hr).1)
  rw [hprod] at hm
  exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1).1

noncomputable def primeCount (N q a : ℕ) : ℕ :=
  (((Finset.range N).filter (fun n => Nat.ModEq q n a)).filter Nat.Prime).card

theorem progressionPrimeBound (N q a : ℕ) (z : ℝ) (hz : 1 < z) (hq : 0 < q) :
    (primeCount N q a : ℝ) ≤
      2 * N / ((q.totient : ℝ) * Real.log z) + 3 * z * (1 + Real.log z) ^ 3 := by
  classical
  let A := (Finset.range N).filter (fun n => Nat.ModEq q n a)
  let C := A.filter (fun n => (primeProduct q z).Coprime n)
  have hsub : A.filter Nat.Prime ⊆ C ∪ Finset.range (⌊z⌋₊ + 1) := by
    intro p hp
    obtain ⟨hpA, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hpd : p ∣ primeProduct q z
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (primeDivisorProductSmall hprime hpd)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hpA, (hprime.coprime_iff_not_dvd.mpr hpd).symm⟩)
  have hcard : primeCount N q a ≤ C.card + (⌊z⌋₊ + 1) := by
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le C (Finset.range (⌊z⌋₊ + 1)))
  have hsift : (C.card : ℝ) = (progressionSieve N q a z hz.le).siftedSum := by
    change (C.card : ℝ) = ∑ n ∈ A, if (primeProduct q z).Coprime n then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp [C]
  have hz0 : 0 ≤ z := by linarith
  have hsmall : (⌊z⌋₊ : ℝ) + 1 ≤ 2 * z := by linarith [Nat.floor_le hz0]
  have hpow : 1 ≤ (1 + Real.log z) ^ 3 := one_le_pow₀ (by linarith [Real.log_pos hz])
  have herr : 2 * z ≤ 2 * z * (1 + Real.log z) ^ 3 := le_mul_of_one_le_right (by positivity) hpow
  have hcast : (primeCount N q a : ℝ) ≤ C.card + ((⌊z⌋₊ : ℝ) + 1) := by exact_mod_cast hcard
  rw [hsift] at hcast
  have hb := progressionSiftedBound N q a z hz hq
  linarith

end AmicableProgressions
end

noncomputable section
-- ResidueCounting
namespace AmicableResidues
open scoped BigOperators

theorem oneResidueCard (B : Finset ℕ) (N d a : ℕ)
    (hB : ∀ n ∈ B, n ≤ N ∧ n % d = a) : B.card ≤ N / d + 1 := by
  classical
  have hinj : Set.InjOn (fun n : ℕ => n / d) B := by
    intro n hn m hm hnm
    have hnmod := (hB n hn).2
    have hmmod := (hB m hm).2
    have h1 := Nat.mod_add_div n d
    have h2 := Nat.mod_add_div m d
    change n / d = m / d at hnm
    rw [hnmod, hnm] at h1
    rw [hmmod] at h2
    omega
  calc
    B.card = (B.image (fun n => n / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card (by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB n hn).1)))
    _ = N / d + 1 := Finset.card_range _

theorem oneResidueRealBound (B : Finset ℕ) {T : ℝ} {d a : ℕ}
    (hd : 0 < d) (hT : 0 ≤ T)
    (hB : ∀ n ∈ B, (n : ℝ) ≤ T ∧ n % d = a) :
    (B.card : ℝ) ≤ 1 + T / d := by
  have hh := oneResidueCard B ⌊T⌋₊ d a (fun n hn =>
    ⟨(Nat.le_floor_iff hT).mpr (hB n hn).1, (hB n hn).2⟩)
  have hdiv : ((⌊T⌋₊ / d : ℕ) : ℝ) ≤ T / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    have hh : (⌊T⌋₊ / d) * d ≤ ⌊T⌋₊ := Nat.div_mul_le_self _ _
    exact (by exact_mod_cast hh : (⌊T⌋₊ / d : ℕ) * (d : ℝ) ≤ ⌊T⌋₊).trans (Nat.floor_le hT)
  have hcast : (B.card : ℝ) ≤ (⌊T⌋₊ / d : ℕ) + 1 := by exact_mod_cast hh
  linarith

theorem oneResidueBelowModulus (B : Finset ℕ) {d a : ℕ}
    (hB : ∀ n ∈ B, n < d ∧ n % d = a) : B.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro n hn m hm
  have hn' := (hB n hn).2
  have hm' := (hB m hm).2
  rw [Nat.mod_eq_of_lt (hB n hn).1] at hn'
  rw [Nat.mod_eq_of_lt (hB m hm).1] at hm'
  exact hn'.trans hm'.symm

end AmicableResidues
end

noncomputable section
-- SieveAsymptotics
namespace AmicableProgressions
open Filter
open scoped Topology

noncomputable def normalizedError (u : ℝ) : ℝ :=
  3 * u * (1 + u / 2) ^ 3 * Real.exp (-u / 2)

theorem normalizedError_tendsto : Tendsto normalizedError atTop (𝓝 0) := by
  have hk (k : ℕ) : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u / 2)) atTop (𝓝 0) := by
    have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (1 / 2) (by norm_num)
    simpa only [Real.rpow_natCast, neg_mul, one_div_mul_eq_div, neg_div] using hh
  have hh := (((hk 1).const_mul 3).add ((hk 2).const_mul (9 / 2))).add
    (((hk 3).const_mul (9 / 4)).add ((hk 4).const_mul (3 / 8)))
  convert hh using 1
  · ext u
    unfold normalizedError
    ring
  · norm_num

theorem sieveErrorEventually : ∀ᶠ u : ℝ in atTop,
    0 < u ∧ 3 * Real.exp (u / 2) * (1 + u / 2) ^ 3 ≤ Real.exp u / u := by
  filter_upwards [normalizedError_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with u hu hu0
  refine ⟨hu0, (le_div_iff₀ hu0).mpr ?_⟩
  have he : Real.exp (-u / 2) * Real.exp u = Real.exp (u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = normalizedError u * Real.exp u := by unfold normalizedError; rw [mul_assoc _ _ (Real.exp u), he]; ring
    _ ≤ 1 * Real.exp u := mul_le_mul_of_nonneg_right hu.le (Real.exp_pos u).le
    _ = _ := one_mul _

theorem progressionTrivialBound (N q a : ℕ) (hq : 0 < q) :
    (primeCount N q a : ℝ) ≤ 1 + (N : ℝ) / q := by
  apply AmicableResidues.oneResidueRealBound _ hq (Nat.cast_nonneg N)
  intro n hn
  obtain ⟨hnA, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnN, hnmod⟩ := Finset.mem_filter.mp hnA
  exact ⟨Nat.cast_le.mpr (Finset.mem_range.mp hnN).le, hnmod⟩

theorem brunTitchmarshUniform : ∃ C : ℝ, 0 < C ∧
    ∀ N q a : ℕ, 0 < q → q < N → (primeCount N q a : ℝ) ≤
      C * N / ((q.totient : ℝ) * Real.log ((N : ℝ) / q)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp sieveErrorEventually
  let C : ℝ := max 5 (2 * max U 1)
  have hC5 : 5 ≤ C := le_max_left _ _
  have hCU : 2 * max U 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun N q a hq hqN => ?_⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hq.trans hqN
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphiQ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  let t : ℝ := (N : ℝ) / q
  let u : ℝ := Real.log t
  let Z : ℝ := (N : ℝ) / ((q.totient : ℝ) * u)
  have ht1 : 1 < t := (one_lt_div hqR).mpr (by exact_mod_cast hqN)
  have hu : 0 < u := Real.log_pos ht1
  have ht : Real.exp u = t := Real.exp_log (by linarith)
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hratio : t / u ≤ Z := by
    have hh := div_le_div_of_nonneg_left hNR.le hphi hphiQ
    have hh' := div_le_div_of_nonneg_right hh hu.le
    simpa only [t, Z, div_div] using hh'
  change (primeCount N q a : ℝ) ≤ C * N / ((q.totient : ℝ) * u)
  suffices (primeCount N q a : ℝ) ≤ C * Z by simpa [Z, mul_div_assoc] using this
  by_cases hlarge : U ≤ u
  · have herr := (hU u hlarge).2
    have hz : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hb := progressionPrimeBound N q a (Real.exp (u / 2)) hz hq
    rw [Real.log_exp] at hb
    have hmain : 2 * (N : ℝ) / ((q.totient : ℝ) * (u / 2)) = 4 * Z := by
      dsimp [Z]
      field_simp
      ring
    rw [hmain] at hb
    rw [ht] at herr
    have htotal : (primeCount N q a : ℝ) ≤ 5 * Z := by linarith [herr.trans hratio]
    exact htotal.trans (mul_le_mul_of_nonneg_right hC5 hZ0)
  · have hb := progressionTrivialBound N q a hq
    have huU : u ≤ max U 1 := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hCu : 2 * u ≤ C := by linarith
    calc
      (primeCount N q a : ℝ) ≤ 1 + t := hb
      _ ≤ 2 * t := by linarith
      _ = 2 * u * (t / u) := by field_simp
      _ ≤ C * (t / u) := mul_le_mul_of_nonneg_right hCu (by positivity)
      _ ≤ C * Z := mul_le_mul_of_nonneg_left hratio hC0.le

end AmicableProgressions
end

namespace AliquotBridge

open Filter Topology ArithmeticFunction vonMangoldt PowerfreeAliquot Finset

/-- A bounded reciprocal sum would make the residue of the von Mangoldt
series vanish. Away from primes use the summable prime-power remainder. -/
theorem primeDivergence : DirichletDivergence := by
  classical
  intro q hq B
  let _ : NeZero q := ⟨hq.ne'⟩
  let a : ZMod q := -1
  have ha : IsUnit a := isUnit_one.neg
  let P := fun n : ℕ => n.Prime ∧ (n : ZMod q) = a
  let w := fun n : ℕ => if P n then (1 : ℝ) / n else 0
  by_contra h
  have hw : Summable w := by
    apply summable_of_sum_le (c := (B : ℝ))
    · intro n
      simp only [Pi.zero_apply, w]
      split <;> positivity
    intro t
    dsimp [w]
    rw [← sum_filter]
    by_contra! hs
    apply h
    refine ⟨t.filter P, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := (mem_filter.mp hp).2
      refine ⟨hp₁, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
      rw [Nat.cast_add, Nat.cast_one, hp₂]
      simp [a]
    · apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hs.le
  let F (x : ℝ) (n : ℕ) := (x - 1) * (residueClass a n / (n : ℝ) ^ x)
  have ht : Tendsto (fun x => ∑' n, F x n) (𝓝[>] 1) (𝓝 0) := by
    have hd := hw.add (summable_residueClass_non_primes_div a)
    suffices Tendsto (fun x => ∑' n, F x n) (𝓝[>] 1) (𝓝 (∑' _ : ℕ, (0 : ℝ))) by
      simpa using this
    refine tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0) hd ?_ ?_
    · intro n
      by_cases hn : n = 0
      · simp [hn, F]
      have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hc : ContinuousAt (fun x => F x n) 1 := by
        exact (continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.div (Real.continuousAt_const_rpow hp.ne')
            (Real.rpow_pos_of_pos hp _).ne')
      have he : F 1 n = 0 := by simp [F]
      rw [← he]
      exact tendsto_nhdsWithin_of_tendsto_nhds hc
    · filter_upwards [Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with x hx n
      have hx0 := sub_pos.mpr hx.1
      have hr := residueClass_nonneg a n
      change ‖(x - 1) * (residueClass a n / (n : ℝ) ^ x)‖ ≤
        w n + (if n.Prime then 0 else residueClass a n) / n
      rw [Real.norm_of_nonneg (by positivity)]
      rcases n.eq_zero_or_pos with hn | hn
      · simp [hn, w, P]
      have hp : (0 : ℝ) < n := by exact_mod_cast hn
      by_cases hprime : n.Prime
      · simp only [hprime, if_true, zero_div, add_zero, w, P, true_and]
        by_cases hna : (n : ZMod q) = a
        · simp only [hna, if_true, residueClass, Set.indicator_of_mem
            (show n ∈ {m : ℕ | (m : ZMod q) = a} from hna), vonMangoldt_apply_prime hprime]
          have hpos := Real.rpow_pos_of_pos hp (x - 1)
          have hlog := Real.log_le_sub_one_of_pos hpos
          rw [Real.log_rpow hp] at hlog
          have he : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
            rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
          rw [he, ← mul_div_assoc, div_mul_eq_div_div]
          exact div_le_div_of_nonneg_right ((div_le_one hpos).2 (by linarith)) hp.le
        · simp [residueClass, Set.indicator, hna]
      · simp only [hprime, if_false, w, P, false_and, zero_add]
        apply le_trans (b := residueClass a n / (n : ℝ) ^ x)
        · exact mul_le_of_le_one_left (by positivity) (by linarith [hx.2])
        · apply div_le_div_of_nonneg_left hr hp
          simpa using Real.rpow_le_rpow_of_exponent_le
            (show (1 : ℝ) ≤ n by exact_mod_cast hn) hx.1.le
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have ht' : Tendsto (fun x => (∑' n, F x n) + C * (x - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hix : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ht.add ((tendsto_const_nhds (x := C)).mul
      (hix.sub
        (tendsto_const_nhds (x := (1 : ℝ)))))
  have hn : (q.totient : ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto ht'
    filter_upwards [Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with x hx
    dsimp only [F]
    rw [tsum_mul_left, mul_comm C, ← mul_add]
    exact (div_le_iff₀' (sub_pos.mpr hx.1)).mp (sub_le_iff_le_add.mp (hC hx))
  exact (not_lt.mpr hn) (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hq))

end AliquotBridge

namespace AliquotBridge

open PowerfreeAliquot AmicableProgressions Finset

/-- Change the interval and log base in the uniform progression bound.
Here the hypothesis on the modulus even gives M² ≤ y. -/
theorem uniformBound : ∃ D : ℕ, BrunTitchmarsh D := by
  obtain ⟨C, hC, hc⟩ := brunTitchmarshUniform
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D, hD⟩ := exists_nat_gt (4 * C / Real.log 2)
  refine ⟨D, ?_⟩
  intro M a y hM _ hMy
  have hm2 : M ^ 2 ≤ y := (Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)).trans hMy
  have hmy : M ≤ y := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hm2
  have hy := hM.trans_le hmy
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hphi : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hcnt :
      ((Icc 1 y).filter (fun p => p.Prime ∧ p % M = a % M)).card ≤ primeCount (y+1) M a := by
    apply card_le_card
    intro p h
    obtain ⟨hI, hP, hmod⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hI).2),
      hmod⟩, hP⟩
  have hlog : (Nat.log 2 y : ℝ) * Real.log 2 ≤ 2 * Real.log ((y + 1 : ℝ) / M) := by
    rw [← Real.log_pow, show (2 : ℝ) * Real.log ((y + 1 : ℝ) / M) = Real.log (((y + 1 : ℝ) / M) ^ 2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have hb : (2 : ℝ) ^ Nat.log 2 y ≤ (y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
    refine hb.trans ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ht : (M : ℝ) ^ 2 ≤ y := by exact_mod_cast hm2
    nlinarith [mul_le_mul_of_nonneg_left ht hy'.le]
  have hr : 0 < Real.log (((y : ℝ) + 1) / M) := by
    apply Real.log_pos
    apply (one_lt_div hp).mpr
    exact_mod_cast Nat.lt_succ_of_le hmy
  have hbt := hc (y+1) M a hM (Nat.lt_succ_of_le hmy)
  push_cast at hbt
  have hs := (le_div_iff₀ (mul_pos hphi hr)).mp hbt
  have ht : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcnt)).trans ?_
  suffices (primeCount (y+1) M a : ℝ) * M.totient * (Nat.log 2 y : ℝ) ≤ (D : ℝ) * y by
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ h2
  rw [mul_assoc _ (Nat.log 2 y : ℝ)]
  apply (mul_le_mul_of_nonneg_left hlog (by positivity :
    0 ≤ (primeCount (y + 1) M a : ℝ) * M.totient)).trans
  have hD' := (div_lt_iff₀ h2).mp hD
  nlinarith [mul_le_mul_of_nonneg_right hD'.le hy'.le, mul_le_mul_of_nonneg_left ht hC.le]

end AliquotBridge

open PowerfreeAliquot AliquotBridge Finset Filter

private theorem pfEquivalent (k n : ℕ) :
    OMA.S_arxiv_2106_14953.Powerfree k n ↔ IsPowerFree k n := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h 2 Nat.prime_two (dvd_zero _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_14953.main := by
  classical
  intro k hk
  obtain ⟨D, hD⟩ := uniformBound
  have h := conjecture_of_hypotheses hD primeDivergence k hk
  let P := fun n => OMA.S_arxiv_2106_14953.Powerfree k n ↔
    OMA.S_arxiv_2106_14953.Powerfree k (OMA.S_arxiv_2106_14953.s n)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hm : 0 < M := by exact_mod_cast (div_pos one_pos hε).trans hM
  obtain ⟨N₀, hN₀⟩ := h M hm
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hn hn'
  have hs : {n : ℕ | n < N ∧ P n} = (↑((range N).filter P) : Set ℕ) := by
    ext n
    simp
  have sub : (range N).filter (fun n => ¬ P n) ⊆ conjectureExceptions k N := by
    intro n hn
    obtain ⟨hnN, hb⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hb (by simp [P, OMA.S_arxiv_2106_14953.s])
    refine mem_conjectureExceptions.mpr ⟨⟨Nat.pos_of_ne_zero hn0, (mem_range.mp hnN).le⟩, ?_⟩
    simpa only [P, pfEquivalent, OMA.S_arxiv_2106_14953.s, PowerfreeAliquot.s] using hb
  have hu := (Nat.mul_le_mul_left M (card_le_card sub)).trans (hN₀ N hn)
  have hadd := card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at hadd
  change dist (({n : ℕ | n < N ∧ P n}.ncard : ℝ) / N) 1 < ε
  rw [hs, Set.ncard_coe_finset, Real.dist_eq]
  have hN : (0 : ℝ) < N := by exact_mod_cast hn'
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hcast : (M : ℝ) * ((range N).filter (fun n => ¬ P n)).card ≤ N := by exact_mod_cast hu
  have ha : (((range N).filter P).card : ℝ) + ((range N).filter (fun n => ¬ P n)).card = N := by
    exact_mod_cast hadd
  have he : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hm', mul_comm]
    exact (div_lt_iff₀ hε).mp hM
  apply lt_of_le_of_lt _ he
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hN).mpr (by linarith))), le_div_iff₀ hm']
  field_simp
  nlinarith

import OMAStatements.S_arxiv_2601_07750
import Mathlib

/-!
# Reduction of arxiv-2601.07750: complete n = 1 proof and existence/minimality split for n ≥ 2

Proves `0 ∉ centralDegrees K n` for all `n ≥ 1`, proves `OMA.S_arxiv_2601_07750.main`
unconditionally for `n = 1` (via the degree-1 central polynomial `X₀`), and splits
`2 ≤ n` into degree-`(n^2 + 3n - 2)/2` central polynomial existence (`H1`) and
lower-bound minimality (`H2`).
-/

namespace OMA.R_arxiv_2601_07750_R1

open OMA.S_arxiv_2601_07750

private lemma zero_not_mem_centralDegrees (K : Type) [Field K] (n : ℕ) :
    0 ∉ centralDegrees K n := by
  rintro ⟨m, p, ⟨hp0, _, a, ha⟩, hsup⟩
  have hzero : p = 0 := by
    ext w
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hw
    have hw_supp : w ∈ p.support := Finsupp.mem_support_iff.mpr hw
    have hlen_le : w.length ≤ p.support.sup FreeMonoid.length := Finset.le_sup hw_supp
    rw [hsup] at hlen_le
    have hw1 : w = 1 := FreeMonoid.length_eq_zero.mp (Nat.eq_zero_of_le_zero hlen_le)
    rw [hw1] at hw
    exact hw hp0
  rw [hzero] at ha
  simp [evaluate] at ha

private lemma one_mem_centralDegrees (K : Type) [Field K] :
    1 ∈ centralDegrees K 1 := by
  let w0 : FreeMonoid (Fin 1) := FreeMonoid.of (0 : Fin 1)
  let p : NoncommPolynomial K 1 := Finsupp.single w0 (1 : K)
  refine ⟨1, p, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hne : (1 : FreeMonoid (Fin 1)) ≠ w0 := by
      intro h
      have hlen := congrArg FreeMonoid.length h
      simp [w0] at hlen
    simp [p, hne]
  · intro a
    refine ⟨a 0 0 0, ?_⟩
    simp [p, evaluate, w0]
    ext i j
    fin_cases i; fin_cases j
    simp
  · refine ⟨fun _ => (1 : Mat K 1), ?_⟩
    simp [p, evaluate, w0]
  · have hsupp : p.support = {w0} := Finsupp.support_single w0 one_ne_zero
    rw [hsupp, Finset.sup_singleton]
    simp [w0]

private lemma n1_case (K : Type) [Field K] :
    IsLeast (centralDegrees K 1) ((1 ^ 2 + 3 * 1 - 2) / 2) := by
  have h1 : (1 ^ 2 + 3 * 1 - 2) / 2 = 1 := by norm_num
  rw [h1]
  refine ⟨one_mem_centralDegrees K, ?_⟩
  intro k hk
  by_contra hlt
  have hk0 : k = 0 := by omega
  subst hk0
  exact zero_not_mem_centralDegrees K 1 hk

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
    ((n ^ 2 + 3 * n - 2) / 2) ∈ centralDegrees K n

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
    ∀ k ∈ centralDegrees K n, (n ^ 2 + 3 * n - 2) / 2 ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_07750.main := by
  intro h1 h2 K _ _ n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact n1_case K
  · have hge2 : 2 ≤ n := by omega
    exact ⟨h1 K n hge2, fun k hk => h2 K n hge2 k hk⟩

end OMA.R_arxiv_2601_07750_R1

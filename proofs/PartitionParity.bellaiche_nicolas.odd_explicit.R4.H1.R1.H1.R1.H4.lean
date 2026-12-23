import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1
import Mathlib

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H4: hypothesis H4 of reduction PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1
-- Credit: @ordinarybob, adapted from @justusklocke-cloud's verified H1/H4 proofs for R4.H1.R1.H2.R1.

/-!
# Proof of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1.H4`

Combines the mod-2 Jacobi triple product and Gaussian integer support criterion
(`p * m ^ 2` lies in the support of `Δ^5` mod 2 whenever `p ≡ 5 (mod 8)` is prime, `m` is odd,
and `¬ p ∣ m`) with the elementary Chebyshev bound, prime-power difference bound for `n ≡ 5 (mod 8)`,
Gaussian-Mellin inverse transform and tail estimate, and the Cauchy pole integral formula.
-/

section B5ProofSec

noncomputable section

open PowerSeries PowerSeries.WithPiTopology Finset
open scoped Polynomial Classical

namespace B5Proof

/- ### Part 1: Jacobi cube identity and two-square characterization of Delta^5 mod 2 -/

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly

private def qX : QPoly := Polynomial.X
private def zX : ZPoly := Polynomial.X

private def jacobiFactor (k : ℕ) : ZPoly :=
  (1 + Polynomial.C (qX ^ (2 * k + 1)) * zX) * (zX + Polynomial.C (qX ^ (2 * k + 1)))

private def jacobiF (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N, jacobiFactor k

private lemma jacobiFactor_expand (k : ℕ) :
    jacobiFactor k = Polynomial.C (qX ^ (2 * k + 1)) +
      Polynomial.C (1 + qX ^ (4 * k + 2)) * zX +
      Polynomial.C (qX ^ (2 * k + 1)) * zX ^ 2 := by
  unfold jacobiFactor zX
  have h1 : Polynomial.C (qX ^ (2 * k + 1)) * Polynomial.C (qX ^ (2 * k + 1)) =
      Polynomial.C (qX ^ (4 * k + 2)) := by
    rw [← map_mul, ← pow_add]
    congr 2; omega
  rw [map_add, map_one]
  calc (1 + Polynomial.C (qX ^ (2 * k + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (qX ^ (2 * k + 1)))
      = Polynomial.C (qX ^ (2 * k + 1)) +
        (1 + Polynomial.C (qX ^ (2 * k + 1)) * Polynomial.C (qX ^ (2 * k + 1))) * Polynomial.X +
        Polynomial.C (qX ^ (2 * k + 1)) * Polynomial.X ^ 2 := by ring
    _ = _ := by rw [h1]

private lemma jacobiFactor_natDegree_le (k : ℕ) : (jacobiFactor k).natDegree ≤ 2 := by
  rw [jacobiFactor_expand]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [zX])
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [zX])

private lemma jacobiF_natDegree_le (N : ℕ) : (jacobiF N).natDegree ≤ 2 * N := by
  unfold jacobiF
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact (Polynomial.natDegree_mul_le).trans (by linarith [jacobiFactor_natDegree_le N])

private lemma jacobiFactor_coeff (k j : ℕ) :
    (jacobiFactor k).coeff j =
      if j = 0 then qX ^ (2 * k + 1)
      else if j = 1 then 1 + qX ^ (4 * k + 2)
      else if j = 2 then qX ^ (2 * k + 1)
      else 0 := by
  rw [jacobiFactor_expand]
  simp only [zX, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases j with _ | _ | _ | j <;> simp

private lemma coeff_mul_top_of_natDegree_le {p r : ZPoly} {dp dr : ℕ}
    (hdp : p.natDegree ≤ dp) (hdr : r.natDegree ≤ dr) :
    (p * r).coeff (dp + dr) = p.coeff dp * r.coeff dr := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (dp, dr)]
  · intro x hx hne
    have hsum : x.1 + x.2 = dp + dr := by simpa using hx
    by_cases h1 : dp < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdp.trans_lt h1), zero_mul]
    · have h2 : dr < x.2 := by
        rcases x with ⟨a, b⟩
        dsimp at hsum h1 ⊢
        by_contra hle
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdr.trans_lt h2), mul_zero]
  · intro hnot
    exact (hnot (by simp)).elim

private lemma jacobiF_coeff_top (N : ℕ) :
    (jacobiF N).coeff (2 * N) = qX ^ (N ^ 2) := by
  induction N with
  | zero => simp [jacobiF]
  | succ N ih =>
    have hmul : jacobiF (N + 1) = jacobiF N * jacobiFactor N := by
      unfold jacobiF; rw [Finset.prod_range_succ]
    rw [hmul, show 2 * (N + 1) = 2 * N + 2 by omega]
    rw [coeff_mul_top_of_natDegree_le (jacobiF_natDegree_le N) (jacobiFactor_natDegree_le N)]
    rw [ih, jacobiFactor_coeff]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [← pow_add]
    congr 1; ring

private lemma jacobiFactor_palindromic (k j : ℕ) (hj : j ≤ 2) :
    (jacobiFactor k).coeff (2 - j) = (jacobiFactor k).coeff j := by
  interval_cases j <;> simp [jacobiFactor_coeff]

private lemma coeff_mul_palindromic {p r : ZPoly} {dp dr : ℕ}
    (hdp : p.natDegree ≤ dp) (hdr : r.natDegree ≤ dr)
    (hp : ∀ j ≤ dp, p.coeff (dp - j) = p.coeff j)
    (hr : ∀ j ≤ dr, r.coeff (dr - j) = r.coeff j)
    (j : ℕ) (hj : j ≤ dp + dr) :
    (p * r).coeff (dp + dr - j) = (p * r).coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  let φ : ℕ × ℕ → ℕ × ℕ := fun x => (dp - x.1, dr - x.2)
  have h1 : ∀ x ∈ HasAntidiagonal.antidiagonal (dp + dr - j),
      p.coeff x.1 * r.coeff x.2 =
        if x.1 ≤ dp ∧ x.2 ≤ dr then p.coeff (dp - x.1) * r.coeff (dr - x.2) else 0 := by
    intro x _
    split_ifs with h
    · rw [hp x.1 h.1, hr x.2 h.2]
    · push Not at h
      by_cases h1' : x.1 ≤ dp
      · have h2' : dr < x.2 := h h1'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdr.trans_lt h2'), mul_zero]
      · have h1'' : dp < x.1 := Nat.lt_of_not_ge h1'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdp.trans_lt h1''), zero_mul]
  have h2 : ∀ x ∈ HasAntidiagonal.antidiagonal j,
      p.coeff x.1 * r.coeff x.2 =
        if x.1 ≤ dp ∧ x.2 ≤ dr then p.coeff x.1 * r.coeff x.2 else 0 := by
    intro x _
    split_ifs with h
    · rfl
    · push Not at h
      by_cases h1' : x.1 ≤ dp
      · have h2' : dr < x.2 := h h1'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdr.trans_lt h2'), mul_zero]
      · have h1'' : dp < x.1 := Nat.lt_of_not_ge h1'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdp.trans_lt h1''), zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hsum, h1', h2'⟩
    have hsum' : x.1 + x.2 = dp + dr - j := by simpa using hsum
    refine ⟨?_, by dsimp [φ]; omega, by dsimp [φ]; omega⟩
    have : (dp - x.1) + (dr - x.2) = j := by omega
    simpa [φ] using this
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter] at hx₁ hx₂
    dsimp [φ] at heq
    have h1' := congrArg Prod.fst heq
    have h2' := congrArg Prod.snd heq
    ext <;> omega
  · intro y hy
    simp only [Finset.mem_filter] at hy
    rcases hy with ⟨hsum, h1', h2'⟩
    have hsum' : y.1 + y.2 = j := by simpa using hsum
    refine ⟨φ y, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨?_, by dsimp [φ]; omega, by dsimp [φ]; omega⟩
      have : (dp - y.1) + (dr - y.2) = dp + dr - j := by omega
      simpa [φ] using this
    · dsimp [φ]; ext <;> omega
  · intro x _; rfl

private lemma jacobiF_palindromic (N j : ℕ) (hj : j ≤ 2 * N) :
    (jacobiF N).coeff (2 * N - j) = (jacobiF N).coeff j := by
  induction N generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | succ N ih =>
    have hmul : jacobiF (N + 1) = jacobiF N * jacobiFactor N := by
      unfold jacobiF; rw [Finset.prod_range_succ]
    rw [hmul, show 2 * (N + 1) = 2 * N + 2 by omega]
    exact coeff_mul_palindromic (jacobiF_natDegree_le N) (jacobiFactor_natDegree_le N)
      ih (jacobiFactor_palindromic N) j (by omega)

private lemma jacobiF_functional_eq (N : ℕ) (hN : 1 ≤ N) :
    (zX + Polynomial.C (qX ^ (2 * N - 1))) * (jacobiF N).comp (Polynomial.C (qX ^ 2) * zX) =
      Polynomial.C (qX ^ (2 * N - 1)) * (1 + Polynomial.C (qX ^ (2 * N + 1)) * zX) * jacobiF N := by
  have hcomp_prod : (jacobiF N).comp (Polynomial.C (qX ^ 2) * zX) =
      (∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 3)) * zX)) *
      (∏ k ∈ Finset.range N, (Polynomial.C (qX ^ 2) * zX + Polynomial.C (qX ^ (2 * k + 1)))) := by
    unfold jacobiF jacobiFactor
    rw [Polynomial.prod_comp]
    simp_rw [Polynomial.mul_comp]
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, zX, ← mul_assoc, ← map_mul, ← pow_add]
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp [zX]
  have hF_split : jacobiF N =
      (∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 1)) * zX)) *
      (∏ k ∈ Finset.range N, (zX + Polynomial.C (qX ^ (2 * k + 1)))) := by
    unfold jacobiF jacobiFactor
    rw [Finset.prod_mul_distrib]
  have hA : (1 + Polynomial.C (qX ^ 1) * zX) *
      (∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 3)) * zX)) =
      (∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 1)) * zX)) *
      (1 + Polynomial.C (qX ^ (2 * N + 1)) * zX) := by
    have hshift : ∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 3)) * zX) =
        ∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * (k + 1) + 1)) * zX) :=
      Finset.prod_congr rfl fun k _ => by congr 3
    rw [hshift, mul_comm (1 + Polynomial.C (qX ^ 1) * zX)]
    have h1 : (∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * (k + 1) + 1)) * zX)) *
        (1 + Polynomial.C (qX ^ 1) * zX) =
        ∏ k ∈ Finset.range (N + 1), (1 + Polynomial.C (qX ^ (2 * k + 1)) * zX) := by
      rw [Finset.prod_range_succ']
    rw [h1, Finset.prod_range_succ]
  have hB : ∏ k ∈ Finset.range N, (Polynomial.C (qX ^ 2) * zX + Polynomial.C (qX ^ (2 * k + 1))) =
      Polynomial.C (qX ^ (2 * N - 1)) * (1 + Polynomial.C (qX ^ 1) * zX) *
      ∏ k ∈ Finset.range (N - 1), (zX + Polynomial.C (qX ^ (2 * k + 1))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [Finset.prod_range_succ']
    have h0 : Polynomial.C (qX ^ 2) * zX + Polynomial.C (qX ^ (2 * 0 + 1)) =
        Polynomial.C (qX ^ 1) * (1 + Polynomial.C (qX ^ 1) * zX) := by
      have hsq : Polynomial.C (qX ^ 1) * Polynomial.C (qX ^ 1) = Polynomial.C (qX ^ 2) := by
        rw [← map_mul, ← pow_add]
      calc Polynomial.C (qX ^ 2) * zX + Polynomial.C (qX ^ (2 * 0 + 1))
          = Polynomial.C (qX ^ 1) + Polynomial.C (qX ^ 2) * zX := by simp; ring
        _ = Polynomial.C (qX ^ 1) + (Polynomial.C (qX ^ 1) * Polynomial.C (qX ^ 1)) * zX := by
            rw [hsq]
        _ = _ := by ring
    have hrest : ∀ k ∈ Finset.range m,
        Polynomial.C (qX ^ 2) * zX + Polynomial.C (qX ^ (2 * (k + 1) + 1)) =
        Polynomial.C (qX ^ 2) * (zX + Polynomial.C (qX ^ (2 * k + 1))) := by
      intro k _
      have hexp : qX ^ (2 * (k + 1) + 1) = qX ^ 2 * qX ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp, map_mul, mul_add]
    rw [Finset.prod_congr rfl hrest, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← map_pow, ← pow_mul, h0]
    have hpow : Polynomial.C (qX ^ (2 * m)) * Polynomial.C (qX ^ 1) =
        Polynomial.C (qX ^ (2 * m + 1)) := by
      rw [← map_mul, ← pow_add]
    calc _ = (Polynomial.C (qX ^ (2 * m)) * Polynomial.C (qX ^ 1)) *
            (1 + Polynomial.C (qX ^ 1) * zX) *
            ∏ k ∈ Finset.range m, (zX + Polynomial.C (qX ^ (2 * k + 1))) := by ring
      _ = _ := by rw [hpow]
  have hC : (zX + Polynomial.C (qX ^ (2 * N - 1))) *
      ∏ k ∈ Finset.range (N - 1), (zX + Polynomial.C (qX ^ (2 * k + 1))) =
      ∏ k ∈ Finset.range N, (zX + Polynomial.C (qX ^ (2 * k + 1))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      Finset.prod_range_succ, mul_comm]
  rw [hcomp_prod, hB, hF_split]
  calc (zX + Polynomial.C (qX ^ (2 * N - 1))) *
        ((∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 3)) * zX)) *
        (Polynomial.C (qX ^ (2 * N - 1)) * (1 + Polynomial.C (qX ^ 1) * zX) *
        ∏ k ∈ Finset.range (N - 1), (zX + Polynomial.C (qX ^ (2 * k + 1)))))
      = Polynomial.C (qX ^ (2 * N - 1)) *
        ((1 + Polynomial.C (qX ^ 1) * zX) *
          ∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 3)) * zX)) *
        ((zX + Polynomial.C (qX ^ (2 * N - 1))) *
          ∏ k ∈ Finset.range (N - 1), (zX + Polynomial.C (qX ^ (2 * k + 1)))) := by ring
    _ = Polynomial.C (qX ^ (2 * N - 1)) *
        ((∏ k ∈ Finset.range N, (1 + Polynomial.C (qX ^ (2 * k + 1)) * zX)) *
          (1 + Polynomial.C (qX ^ (2 * N + 1)) * zX)) *
        ∏ k ∈ Finset.range N, (zX + Polynomial.C (qX ^ (2 * k + 1))) := by rw [hA, hC]
    _ = _ := by ring

private lemma coeff_comp_C_mul_X (p : ZPoly) (c : QPoly) (j : ℕ) :
    (p.comp (Polynomial.C c * zX)).coeff j = c ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    simp only [zX, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

private lemma jacobiF_coeff_rec (N m : ℕ) (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (1 - qX ^ (2 * N + 2 * m)) * (jacobiF N).coeff (N + m) =
      qX ^ (2 * m - 1) * (1 - qX ^ (2 * N - 2 * m + 2)) * (jacobiF N).coeff (N + m - 1) := by
  have hfe := congrArg (fun p => p.coeff (N + m)) (jacobiF_functional_eq N hN)
  have hsub : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((zX + Polynomial.C (qX ^ (2 * N - 1))) *
      (jacobiF N).comp (Polynomial.C (qX ^ 2) * zX)).coeff (N + m) =
      qX ^ (2 * (N + m - 1)) * (jacobiF N).coeff (N + m - 1) +
      qX ^ (2 * N - 1) * qX ^ (2 * (N + m)) * (jacobiF N).coeff (N + m) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hx : (zX * (jacobiF N).comp (Polynomial.C (qX ^ 2) * zX)).coeff (N + m) =
        ((jacobiF N).comp (Polynomial.C (qX ^ 2) * zX)).coeff (N + m - 1) := by
      rw [hsub]; exact Polynomial.coeff_X_mul _ _
    rw [hx, coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
    ring
  have hrhs : (Polynomial.C (qX ^ (2 * N - 1)) * (1 + Polynomial.C (qX ^ (2 * N + 1)) * zX) *
      jacobiF N).coeff (N + m) =
      qX ^ (2 * N - 1) * (jacobiF N).coeff (N + m) +
      qX ^ (2 * N - 1) * qX ^ (2 * N + 1) * (jacobiF N).coeff (N + m - 1) := by
    have hre : Polynomial.C (qX ^ (2 * N - 1)) * (1 + Polynomial.C (qX ^ (2 * N + 1)) * zX) *
        jacobiF N = Polynomial.C (qX ^ (2 * N - 1)) * jacobiF N +
        Polynomial.C (qX ^ (2 * N - 1) * qX ^ (2 * N + 1)) * (zX * jacobiF N) := by
      rw [map_mul]; ring
    rw [hre, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hx : (zX * jacobiF N).coeff (N + m) = (jacobiF N).coeff (N + m - 1) := by
      rw [hsub]; exact Polynomial.coeff_X_mul _ _
    rw [hx]
  rw [hlhs, hrhs] at hfe
  have hne : qX ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hne
  have hp1 : qX ^ (2 * N - 1) * qX ^ (2 * m - 1) = qX ^ (2 * (N + m - 1)) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : qX ^ (2 * N - 1) * qX ^ (2 * m - 1) * qX ^ (2 * N - 2 * m + 2) =
      qX ^ (2 * N - 1) * qX ^ (2 * N + 1) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hdiff : qX ^ (2 * N - 1) * ((1 - qX ^ (2 * N + 2 * m)) * (jacobiF N).coeff (N + m)) -
      qX ^ (2 * N - 1) * (qX ^ (2 * m - 1) * (1 - qX ^ (2 * N - 2 * m + 2)) *
        (jacobiF N).coeff (N + m - 1)) = 0 := by
    calc _ = (qX ^ (2 * N - 1) * (jacobiF N).coeff (N + m) +
              qX ^ (2 * N - 1) * qX ^ (2 * m - 1) * qX ^ (2 * N - 2 * m + 2) *
                (jacobiF N).coeff (N + m - 1)) -
             (qX ^ (2 * N - 1) * qX ^ (2 * m - 1) * (jacobiF N).coeff (N + m - 1) +
              qX ^ (2 * N - 1) * qX ^ (2 * (N + m)) * (jacobiF N).coeff (N + m)) := by ring
      _ = (qX ^ (2 * N - 1) * (jacobiF N).coeff (N + m) +
              qX ^ (2 * N - 1) * qX ^ (2 * N + 1) * (jacobiF N).coeff (N + m - 1)) -
             (qX ^ (2 * (N + m - 1)) * (jacobiF N).coeff (N + m - 1) +
              qX ^ (2 * N - 1) * qX ^ (2 * (N + m)) * (jacobiF N).coeff (N + m)) := by
            rw [hp2, hp1]
      _ = 0 := sub_eq_zero.mpr hfe.symm
  exact sub_eq_zero.mp hdiff

private def qProd (a b : ℕ) : QPoly :=
  ∏ k ∈ Finset.Icc a b, (1 - qX ^ (2 * k))

private lemma one_sub_qX_pow_ne_zero {d : ℕ} (hd : 1 ≤ d) : (1 - qX ^ d : QPoly) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : QPoly => p.coeff 0) h
  have hd0 : 0 ≠ d := by omega
  simp [qX, Polynomial.coeff_X_pow, hd0] at hc

private lemma jacobiF_coeff_formula (N : ℕ) (hN : 1 ≤ N) :
    ∀ m ≤ N, qProd 1 N * (jacobiF N).coeff (N + m) =
      qX ^ (m ^ 2) * qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) := by
  intro m hm
  obtain ⟨d, hd, hd_le⟩ : ∃ d, m = N - d ∧ d ≤ N := ⟨N - m, by omega, by omega⟩
  subst hd
  clear hm
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [show N + N = 2 * N by omega, jacobiF_coeff_top]
    rw [show qProd (2 * N + 1) (2 * N) = 1 by simp [qProd]]
    rw [show N - N + 1 = 1 by omega]
    ring
  | succ d ih =>
    have hdN : d ≤ N := by omega
    have ih' := ih hdN
    set m' := N - d with hm'
    have hm'1 : 1 ≤ m' := by omega
    have hm'N : m' ≤ N := by omega
    have hsub : N - (d + 1) = m' - 1 := by omega
    rw [hsub]
    have hrec := jacobiF_coeff_rec N m' hN hm'1 hm'N
    have hrec' := congrArg (fun p => qProd 1 N * p) hrec
    have hstep : (1 - qX ^ (2 * N + 2 * m')) *
        (qX ^ (m' ^ 2) * qProd (N - m' + 1) N * qProd (N + m' + 1) (2 * N)) =
        qX ^ (2 * m' - 1) * (1 - qX ^ (2 * N - 2 * m' + 2)) *
        (qProd 1 N * (jacobiF N).coeff (N + (m' - 1))) := by
      have hidx : N + m' - 1 = N + (m' - 1) := by omega
      calc _ = (1 - qX ^ (2 * N + 2 * m')) * (qProd 1 N * (jacobiF N).coeff (N + m')) := by
              rw [ih']
        _ = qProd 1 N * ((1 - qX ^ (2 * N + 2 * m')) * (jacobiF N).coeff (N + m')) := by ring
        _ = qProd 1 N * (qX ^ (2 * m' - 1) * (1 - qX ^ (2 * N - 2 * m' + 2)) *
              (jacobiF N).coeff (N + m' - 1)) := hrec'
        _ = _ := by rw [hidx]; ring
    have hq1 : qProd (N - m' + 1) N =
        (1 - qX ^ (2 * N - 2 * m' + 2)) * qProd (N - (m' - 1) + 1) N := by
      unfold qProd
      have hset : Finset.Icc (N - m' + 1) N =
          insert (N - m' + 1) (Finset.Icc (N - (m' - 1) + 1) N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (N - m' + 1) ∉ Finset.Icc (N - (m' - 1) + 1) N := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.prod_insert hnot]
      congr 2; congr 1; omega
    have hq2 : qProd (N + (m' - 1) + 1) (2 * N) =
        (1 - qX ^ (2 * N + 2 * m')) * qProd (N + m' + 1) (2 * N) := by
      unfold qProd
      have hset : Finset.Icc (N + (m' - 1) + 1) (2 * N) =
          insert (N + m') (Finset.Icc (N + m' + 1) (2 * N)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (N + m') ∉ Finset.Icc (N + m' + 1) (2 * N) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.prod_insert hnot]
      congr 2; congr 1; omega
    have hpow : qX ^ (m' ^ 2) = qX ^ (2 * m' - 1) * qX ^ ((m' - 1) ^ 2) := by
      rw [← pow_add]; congr 1
      have h2m : 1 ≤ 2 * m' := by omega
      zify [hm'1, h2m]
      ring
    have hne : qX ^ (2 * m' - 1) * (1 - qX ^ (2 * N - 2 * m' + 2)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (one_sub_qX_pow_ne_zero (by omega))
    apply mul_left_cancel₀ hne
    rw [← hstep, hpow, hq1, hq2]
    ring

private lemma jacobiF_eval_neg_qX (N : ℕ) (hN : 1 ≤ N) :
    (jacobiF N).eval (-qX) = 0 := by
  unfold jacobiF
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) ?_
  simp [jacobiFactor, zX]

private lemma jacobiF_deriv_eval_neg_qX (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.derivative (jacobiF N)).eval (-qX) =
      (-qX) ^ (N - 1) * (1 - qX ^ (2 * N)) * (qProd 1 (N - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show m + 1 - 1 = m by omega]
  have hsplit : jacobiF (m + 1) = (zX + Polynomial.C qX) *
      ((1 + Polynomial.C qX * zX) * ∏ k ∈ Finset.range m, jacobiFactor (k + 1)) := by
    unfold jacobiF
    rw [Finset.prod_range_succ']
    unfold jacobiFactor
    simp only [mul_zero, zero_add, pow_one]
    ring
  have hz0 : (zX + Polynomial.C qX).eval (-qX) = 0 := by simp [zX]
  have hdz : (Polynomial.derivative (zX + Polynomial.C qX)).eval (-qX) = 1 := by
    simp [zX]
  rw [hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_mul, hz0, hdz, zero_mul, add_zero, one_mul,
    Polynomial.eval_prod]
  have hfirst : (1 + Polynomial.C qX * zX).eval (-qX) = 1 - qX ^ 2 := by
    simp [zX, pow_two]; ring
  have hterm : ∀ k ∈ Finset.range m,
      (jacobiFactor (k + 1)).eval (-qX) =
        (-qX) * (1 - qX ^ (2 * (k + 2))) * (1 - qX ^ (2 * (k + 1))) := by
    intro k _
    unfold jacobiFactor
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, zX]
    have h1 : qX ^ (2 * (k + 1) + 1) * (-qX) = -qX ^ (2 * (k + 2)) := by
      have : qX ^ (2 * (k + 1) + 1) * qX = qX ^ (2 * (k + 2)) := by
        rw [← pow_succ]; congr 1
      rw [mul_neg, this]
    have h2 : (-qX) + qX ^ (2 * (k + 1) + 1) = (-qX) * (1 - qX ^ (2 * (k + 1))) := by
      have : qX * qX ^ (2 * (k + 1)) = qX ^ (2 * (k + 1) + 1) := by
        rw [← pow_succ']
      rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, this]
    rw [h1, h2]; ring
  rw [hfirst, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  have hp1 : (∏ k ∈ Finset.range m, (1 - qX ^ (2 * (k + 1)))) = qProd 1 m := by
    unfold qProd
    refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have hp2 : (1 - qX ^ 2) * (∏ k ∈ Finset.range m, (1 - qX ^ (2 * (k + 2)))) =
      (1 - qX ^ (2 * (m + 1))) * qProd 1 m := by
    have hsh : (∏ k ∈ Finset.range m, (1 - qX ^ (2 * (k + 2)))) =
        ∏ k ∈ Finset.Icc 2 (m + 1), (1 - qX ^ (2 * k)) := by
      refine Finset.prod_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨b - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hsh]
    have hl : (1 - qX ^ 2) * ∏ k ∈ Finset.Icc 2 (m + 1), (1 - qX ^ (2 * k)) =
        ∏ k ∈ Finset.Icc 1 (m + 1), (1 - qX ^ (2 * k)) := by
      have hs : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp)]
    have hr : ∏ k ∈ Finset.Icc 1 (m + 1), (1 - qX ^ (2 * k)) =
        (1 - qX ^ (2 * (m + 1))) * qProd 1 m := by
      unfold qProd
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp)]
    exact hl.trans hr
  rw [hp1]
  calc (1 - qX ^ 2) * ((-qX) ^ m * (∏ k ∈ Finset.range m, (1 - qX ^ (2 * (k + 2)))) * qProd 1 m)
      = (-qX) ^ m * ((1 - qX ^ 2) * ∏ k ∈ Finset.range m, (1 - qX ^ (2 * (k + 2)))) * qProd 1 m := by ring
    _ = (-qX) ^ m * ((1 - qX ^ (2 * (m + 1))) * qProd 1 m) * qProd 1 m := by rw [hp2]
    _ = _ := by ring

private lemma jacobi_cube_poly_identity (N : ℕ) (hN : 1 ≤ N) :
    (1 - qX ^ (2 * N)) ^ 2 * (qProd 1 (N - 1)) ^ 3 =
      ∑ m ∈ Finset.Icc 1 N,
        ((-1 : QPoly) ^ m * (m : QPoly)) *
          (qX ^ (m ^ 2 + m) - qX ^ (m ^ 2 - m)) *
          qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) := by
  have hlhs_eq : qProd 1 N * ((-qX) * (Polynomial.derivative (jacobiF N)).eval (-qX)) =
      (-qX) ^ N * ((1 - qX ^ (2 * N)) ^ 2 * (qProd 1 (N - 1)) ^ 3) := by
    rw [jacobiF_deriv_eval_neg_qX N hN]
    have hqN : qProd 1 N = (1 - qX ^ (2 * N)) * qProd 1 (N - 1) := by
      unfold qProd
      have hs : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp; omega)]
    have hpow : (-qX) * (-qX) ^ (N - 1) = (-qX) ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    rw [hqN]
    calc (1 - qX ^ (2 * N)) * qProd 1 (N - 1) *
          ((-qX) * ((-qX) ^ (N - 1) * (1 - qX ^ (2 * N)) * qProd 1 (N - 1) ^ 2))
        = ((-qX) * (-qX) ^ (N - 1)) * ((1 - qX ^ (2 * N)) ^ 2 * qProd 1 (N - 1) ^ 3) := by ring
      _ = _ := by rw [hpow]
  have hsum_deriv : (-qX) * (Polynomial.derivative (jacobiF N)).eval (-qX) =
      ∑ j ∈ Finset.range (2 * N + 1),
        (((j : ℤ) - (N : ℤ)) : QPoly) * (jacobiF N).coeff j * (-qX) ^ j := by
    have hdeg := jacobiF_natDegree_le N
    have hev0 := jacobiF_eval_neg_qX N hN
    have hev : (jacobiF N).eval (-qX) =
        ∑ j ∈ Finset.range (2 * N + 1), (jacobiF N).coeff j * (-qX) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    have hder : (Polynomial.derivative (jacobiF N)).eval (-qX) =
        ∑ j ∈ Finset.range (2 * N + 1),
          ((j : QPoly) * (jacobiF N).coeff j) * (-qX) ^ (j - 1) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * N + 1)
        (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hdeg)))]
      have h1 : ∑ j ∈ Finset.range (2 * N + 1),
          (Polynomial.derivative (jacobiF N)).coeff j * (-qX) ^ j =
          ∑ j ∈ Finset.range (2 * N),
          ((j + 1 : ℕ) : QPoly) * (jacobiF N).coeff (j + 1) * (-qX) ^ j := by
        rw [Finset.sum_range_succ]
        have htop : (Polynomial.derivative (jacobiF N)).coeff (2 * N) = 0 := by
          rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        rw [htop, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeff_derivative]; push_cast; ring
      rw [h1, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hmul : (-qX) * (Polynomial.derivative (jacobiF N)).eval (-qX) =
        ∑ j ∈ Finset.range (2 * N + 1), (j : QPoly) * (jacobiF N).coeff j * (-qX) ^ j := by
      rw [hder, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases j with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel, pow_succ']; ring
    have hsub0 : (N : QPoly) * (jacobiF N).eval (-qX) = 0 := by rw [hev0, mul_zero]
    calc (-qX) * (Polynomial.derivative (jacobiF N)).eval (-qX)
        = (-qX) * (Polynomial.derivative (jacobiF N)).eval (-qX) -
          (N : QPoly) * (jacobiF N).eval (-qX) := by rw [hsub0, sub_zero]
      _ = (∑ j ∈ Finset.range (2 * N + 1), (j : QPoly) * (jacobiF N).coeff j * (-qX) ^ j) -
          (∑ j ∈ Finset.range (2 * N + 1), (N : QPoly) * ((jacobiF N).coeff j * (-qX) ^ j)) := by
            rw [hmul, hev, Finset.mul_sum]
      _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast; ring
  have hpair : ∑ j ∈ Finset.range (2 * N + 1),
        (((j : ℤ) - (N : ℤ)) : QPoly) * (jacobiF N).coeff j * (-qX) ^ j =
      ∑ m ∈ Finset.Icc 1 N,
        (m : QPoly) * (jacobiF N).coeff (N + m) * ((-qX) ^ (N + m) - (-qX) ^ (N - m)) := by
    let f : ℕ → QPoly := fun j =>
      (((j : ℤ) - (N : ℤ)) : QPoly) * (jacobiF N).coeff j * (-qX) ^ j
    have hsplit : Finset.range (2 * N + 1) =
        (Finset.range N ∪ {N}) ∪ Finset.Icc (N + 1) (2 * N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hd1 : Disjoint (Finset.range N) {N} := by simp
    have hd2 : Disjoint (Finset.range N ∪ {N}) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
      omega
    change ∑ j ∈ Finset.range (2 * N + 1), f j = _
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hfN : f N = 0 := by simp [f]
    rw [hfN, add_zero]
    have hlo : ∑ j ∈ Finset.range N, f j =
        ∑ m ∈ Finset.Icc 1 N, (-(m : QPoly)) * (jacobiF N).coeff (N + m) * (-qX) ^ (N - m) := by
      refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨N - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        dsimp [f]
        have hj1 : N - (N - j) = j := by omega
        have hpal : (jacobiF N).coeff (N + (N - j)) = (jacobiF N).coeff j := by
          have := jacobiF_palindromic N j (by omega)
          rwa [show 2 * N - j = N + (N - j) by omega] at this
        have hcast : (((j : ℤ) - (N : ℤ)) : QPoly) = -((N - j : ℕ) : QPoly) := by
          have : (j : ℤ) - (N : ℤ) = -((N - j : ℕ) : ℤ) := by omega
          rw [← Int.cast_sub, this, Int.cast_neg, Int.cast_natCast]
        rw [hj1, hpal, hcast]
    have hhi : ∑ j ∈ Finset.Icc (N + 1) (2 * N), f j =
        ∑ m ∈ Finset.Icc 1 N, (m : QPoly) * (jacobiF N).coeff (N + m) * (-qX) ^ (N + m) := by
      refine Finset.sum_bij (fun j _ => j - N) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨N + m, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        dsimp [f]
        have hj1 : N + (j - N) = j := by omega
        have hcast : (((j : ℤ) - (N : ℤ)) : QPoly) = ((j - N : ℕ) : QPoly) := by
          have : (j : ℤ) - (N : ℤ) = ((j - N : ℕ) : ℤ) := by omega
          rw [← Int.cast_sub, this, Int.cast_natCast]
        rw [hj1, hcast]
    rw [hlo, hhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hne : (-qX : QPoly) ^ N ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Polynomial.X_ne_zero)
  apply mul_left_cancel₀ hne
  rw [← hlhs_eq, hsum_deriv, hpair, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have hform := jacobiF_coeff_formula N hN m hm.2
  have hneg_pow (k : ℕ) : (-qX : QPoly) ^ k = (-1 : QPoly) ^ k * qX ^ k := by
    rw [← neg_one_mul qX, mul_pow]
  have hsign : (-1 : QPoly) ^ (N - m) = (-1 : QPoly) ^ N * (-1 : QPoly) ^ m := by
    have h1 : (-1 : QPoly) ^ (N - m) * (-1 : QPoly) ^ m = (-1 : QPoly) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hm.2]
    have h2 : (-1 : QPoly) ^ m * (-1 : QPoly) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : QPoly) ^ (N - m)
        = (-1 : QPoly) ^ (N - m) * ((-1 : QPoly) ^ m * (-1 : QPoly) ^ m) := by rw [h2, mul_one]
      _ = ((-1 : QPoly) ^ (N - m) * (-1 : QPoly) ^ m) * (-1 : QPoly) ^ m := by ring
      _ = _ := by rw [h1]
  have hm_le_sq : m ≤ m ^ 2 := by nlinarith
  have hp_plus : qX ^ (m ^ 2) * (-qX : QPoly) ^ (N + m) =
      (-qX : QPoly) ^ N * ((-1 : QPoly) ^ m * qX ^ (m ^ 2 + m)) := by
    rw [hneg_pow (N + m), hneg_pow N, pow_add (-1 : QPoly), pow_add qX, pow_add qX]
    ring
  have hp_minus : qX ^ (m ^ 2) * (-qX : QPoly) ^ (N - m) =
      (-qX : QPoly) ^ N * ((-1 : QPoly) ^ m * qX ^ (m ^ 2 - m)) := by
    rw [hneg_pow (N - m), hneg_pow N, hsign]
    have hqpow : qX ^ (m ^ 2) * qX ^ (N - m) = qX ^ N * qX ^ (m ^ 2 - m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc qX ^ (m ^ 2) * ((-1 : QPoly) ^ N * (-1 : QPoly) ^ m * qX ^ (N - m))
        = (-1 : QPoly) ^ N * (-1 : QPoly) ^ m * (qX ^ (m ^ 2) * qX ^ (N - m)) := by ring
      _ = (-1 : QPoly) ^ N * (-1 : QPoly) ^ m * (qX ^ N * qX ^ (m ^ 2 - m)) := by rw [hqpow]
      _ = _ := by ring
  calc qProd 1 N * ((m : QPoly) * (jacobiF N).coeff (N + m) *
          ((-qX) ^ (N + m) - (-qX) ^ (N - m)))
      = (m : QPoly) * (qProd 1 N * (jacobiF N).coeff (N + m)) *
          ((-qX) ^ (N + m) - (-qX) ^ (N - m)) := by ring
    _ = (m : QPoly) * (qX ^ (m ^ 2) * qProd (N - m + 1) N * qProd (N + m + 1) (2 * N)) *
          ((-qX) ^ (N + m) - (-qX) ^ (N - m)) := by rw [hform]
    _ = (m : QPoly) * (qX ^ (m ^ 2) * (-qX) ^ (N + m) - qX ^ (m ^ 2) * (-qX) ^ (N - m)) *
          qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) := by ring
    _ = (m : QPoly) *
          ((-qX) ^ N * ((-1 : QPoly) ^ m * qX ^ (m ^ 2 + m)) -
           (-qX) ^ N * ((-1 : QPoly) ^ m * qX ^ (m ^ 2 - m))) *
          qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) := by rw [hp_plus, hp_minus]
    _ = _ := by ring

/- Extract coefficient of `qX ^ (2 * n)` mod 2 from `jacobi_cube_poly_identity`. -/

private lemma coeff_mul_one_sub_X_pow_eq (p : QPoly) {d k : ℕ} (h : k < d) :
    (p * (1 - qX ^ d)).coeff k = p.coeff k := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, qX, Polynomial.coeff_mul_X_pow',
    if_neg (not_le.mpr h), sub_zero]

private lemma coeff_qProd_eq_one_mod {a b : ℕ}
    (p : QPoly) {n : ℕ} (hn : ∀ k ∈ Finset.Icc a b, n < 2 * k) :
    (p * qProd a b).coeff n = p.coeff n := by
  unfold qProd
  revert p
  refine Finset.induction_on (Finset.Icc a b) (fun _ _ => by simp) ?_ hn
  intro k s hks ih hn p
  rw [Finset.prod_insert hks, ← mul_assoc]
  rw [ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))]
  exact coeff_mul_one_sub_X_pow_eq p (hn k (Finset.mem_insert_self k s))

private lemma jacobi_cube_fin_coeff (n : ℕ) :
    ((qProd 1 n) ^ 3).coeff (2 * n) =
      if h : ∃ t : ℕ, t * (t + 1) = 2 * n then
        (-1 : ℤ) ^ h.choose * (2 * (h.choose : ℤ) + 1)
      else 0 := by
  set N := 2 * n + 2 with hN_def
  have hN : 1 ≤ N := by omega
  have hid := congrArg (fun p : QPoly => p.coeff (2 * n)) (jacobi_cube_poly_identity N hN)
  have hlhs : ((1 - qX ^ (2 * N)) ^ 2 * (qProd 1 (N - 1)) ^ 3).coeff (2 * n) =
      ((qProd 1 n) ^ 3).coeff (2 * n) := by
    have hsplit : qProd 1 (N - 1) = qProd 1 n * qProd (n + 1) (N - 1) := by
      unfold qProd
      rw [← Finset.prod_union]
      · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, mul_pow]
    have h1 : ((1 - qX ^ (2 * N)) ^ 2 * ((qProd 1 n) ^ 3 * (qProd (n + 1) (N - 1)) ^ 3)) =
        (((qProd 1 n) ^ 3 * (1 - qX ^ (2 * N))) * (1 - qX ^ (2 * N))) *
          qProd (n + 1) (N - 1) * qProd (n + 1) (N - 1) * qProd (n + 1) (N - 1) := by ring
    rw [h1]
    have hgt : ∀ k ∈ Finset.Icc (n + 1) (N - 1), 2 * n < 2 * k := by
      intro k hk; simp only [Finset.mem_Icc] at hk; omega
    rw [coeff_qProd_eq_one_mod _ hgt, coeff_qProd_eq_one_mod _ hgt,
      coeff_qProd_eq_one_mod _ hgt,
      coeff_mul_one_sub_X_pow_eq _ (by omega),
      coeff_mul_one_sub_X_pow_eq _ (by omega)]
  rw [hlhs, Polynomial.finsetSum_coeff] at hid
  have hrhs_term : ∀ m ∈ Finset.Icc 1 N,
      (((-1 : QPoly) ^ m * (m : QPoly)) * (qX ^ (m ^ 2 + m) - qX ^ (m ^ 2 - m)) *
        qProd (N - m + 1) N * qProd (N + m + 1) (2 * N)).coeff (2 * n) =
      (-1 : ℤ) ^ m * (m : ℤ) * ((if m ^ 2 + m = 2 * n then 1 else 0) -
        (if m ^ 2 - m = 2 * n then 1 else 0)) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    by_cases hsmall : m ≤ n + 1
    · have hgt1 : ∀ k ∈ Finset.Icc (N - m + 1) N, 2 * n < 2 * k := by
        intro k hk; simp only [Finset.mem_Icc] at hk; omega
      have hgt2 : ∀ k ∈ Finset.Icc (N + m + 1) (2 * N), 2 * n < 2 * k := by
        intro k hk; simp only [Finset.mem_Icc] at hk; omega
      rw [coeff_qProd_eq_one_mod _ hgt2, coeff_qProd_eq_one_mod _ hgt1]
      have hc : (-1 : QPoly) ^ m * (m : QPoly) = Polynomial.C ((-1 : ℤ) ^ m * (m : ℤ)) := by
        simp [map_mul, map_pow]
      rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_sub, qX, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow]
      simp only [eq_comm]
    · have hbig : n + 2 ≤ m := by omega
      have hm_le_sq : m ≤ m ^ 2 := by nlinarith
      have hlb : 2 * n < m ^ 2 - m := by
        have hsq : m * (m - 1) = m ^ 2 - m := by
          zify [hm.1, hm_le_sq]; ring
        have hmul : (n + 2) * (n + 1) ≤ m * (m - 1) := Nat.mul_le_mul hbig (by omega)
        nlinarith
      have hlb2 : 2 * n < m ^ 2 + m := by omega
      have hfac : ((-1 : QPoly) ^ m * (m : QPoly)) * (qX ^ (m ^ 2 + m) - qX ^ (m ^ 2 - m)) *
          qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) =
          qX ^ (m ^ 2 - m) * (((-1 : QPoly) ^ m * (m : QPoly)) * (qX ^ (2 * m) - 1) *
          qProd (N - m + 1) N * qProd (N + m + 1) (2 * N)) := by
        have hpw : qX ^ (m ^ 2 - m) * qX ^ (2 * m) = qX ^ (m ^ 2 + m) := by
          rw [← pow_add]; congr 1; omega
        calc _ = ((-1 : QPoly) ^ m * (m : QPoly)) *
              (qX ^ (m ^ 2 - m) * qX ^ (2 * m) - qX ^ (m ^ 2 - m) * 1) *
              qProd (N - m + 1) N * qProd (N + m + 1) (2 * N) := by rw [hpw, mul_one]
          _ = _ := by ring
      rw [hfac, qX, Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hlb),
        if_neg (by omega), if_neg (by omega), sub_self, mul_zero]
  rw [Finset.sum_congr rfl hrhs_term] at hid
  rw [hid]
  have htri_inj : ∀ a b : ℕ, a * (a + 1) = b * (b + 1) → a = b := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  by_cases hex : ∃ t : ℕ, t * (t + 1) = 2 * n
  · rw [dif_pos hex]
    set t := hex.choose
    have ht : t * (t + 1) = 2 * n := hex.choose_spec
    have ht1 : t + 1 ≤ N := by
      rcases eq_or_ne t 0 with ht0 | ht0
      · omega
      · nlinarith
    have hm_eq1 : ∀ m ∈ Finset.Icc 1 N, m ^ 2 + m = 2 * n ↔ m = t := by
      intro m _
      constructor
      · intro h; exact htri_inj m t (by nlinarith)
      · rintro rfl; nlinarith
    have hm_eq2 : ∀ m ∈ Finset.Icc 1 N, m ^ 2 - m = 2 * n ↔ m = t + 1 := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm1 : 1 ≤ m := hm.1
      have hm_le_sq : m ≤ m ^ 2 := by nlinarith
      have hsq : m ^ 2 - m = (m - 1) * m := by zify [hm1, hm_le_sq]; ring
      constructor
      · intro h
        have := htri_inj (m - 1) t (by rw [Nat.sub_add_cancel hm1]; linarith)
        omega
      · rintro rfl; rw [hsq]; simp [ht]
    have hsplit : ∑ m ∈ Finset.Icc 1 N,
        (-1 : ℤ) ^ m * (m : ℤ) * ((if m ^ 2 + m = 2 * n then (1 : ℤ) else 0) -
          (if m ^ 2 - m = 2 * n then 1 else 0)) =
        (∑ m ∈ Finset.Icc 1 N, if m = t then (-1 : ℤ) ^ m * (m : ℤ) else 0) -
        (∑ m ∈ Finset.Icc 1 N, if m = t + 1 then (-1 : ℤ) ^ m * (m : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [if_congr (hm_eq1 m hm) rfl rfl, if_congr (hm_eq2 m hm) rfl rfl]
      split_ifs <;> ring
    rw [hsplit]
    have hs2 : (∑ m ∈ Finset.Icc 1 N, if m = t + 1 then (-1 : ℤ) ^ m * (m : ℤ) else 0) =
        (-1 : ℤ) ^ (t + 1) * ((t + 1 : ℕ) : ℤ) := by
      rw [Finset.sum_ite_eq' (Finset.Icc 1 N) (t + 1), if_pos (Finset.mem_Icc.mpr ⟨by omega, ht1⟩)]
    rcases eq_or_ne t 0 with ht0 | ht0
    · have hs1 : (∑ m ∈ Finset.Icc 1 N, if m = t then (-1 : ℤ) ^ m * (m : ℤ) else 0) = 0 := by
        rw [ht0, Finset.sum_ite_eq', if_neg (by simp)]
      rw [hs1, hs2, ht0]; norm_num
    · have hs1 : (∑ m ∈ Finset.Icc 1 N, if m = t then (-1 : ℤ) ^ m * (m : ℤ) else 0) =
          (-1 : ℤ) ^ t * (t : ℤ) := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      rw [hs1, hs2, pow_succ]
      push_cast; ring
  · rw [dif_neg hex]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have h1 : m ^ 2 + m ≠ 2 * n := fun h => hex ⟨m, by nlinarith⟩
    have h2 : m ^ 2 - m ≠ 2 * n := fun h => by
      have hm1 : 1 ≤ m := hm.1
      have hm_le_sq : m ≤ m ^ 2 := by nlinarith
      have hsq : m ^ 2 - m = (m - 1) * m := by zify [hm1, hm_le_sq]; ring
      exact hex ⟨m - 1, by rw [Nat.sub_add_cancel hm1]; linarith⟩
    simp [h1, h2]

/- Bridge from `qProd 1 n` to `pentagonalSeries (ZMod 2) ^ 3`. -/

private lemma pentagonalSeries_eq_tprod_zmod2 :
    pentagonalSeries (ZMod 2) = ∏' i : ℕ, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧) := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  exact (tprod_one_sub_X_pow (ZMod 2)).symm

private lemma coeff_pentagonal_eq_fin_prod (n : ℕ) :
    ∀ k ≤ n, PowerSeries.coeff k (pentagonalSeries (ZMod 2)) =
      PowerSeries.coeff k (∏ i ∈ Finset.range n, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  rw [pentagonalSeries_eq_tprod_zmod2]
  have hm := multipliable_one_sub_X_pow (ZMod 2)
  have hlim_all : Filter.Tendsto
      (fun m : ℕ => ∏ i ∈ Finset.range m, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧))
      Filter.atTop (nhds (∏' i : ℕ, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧))) :=
    hm.hasProd.tendsto_prod_nat
  intro k hk
  have hcont : Continuous (fun f : (ZMod 2)⟦X⟧ => PowerSeries.coeff k f) :=
    PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) k
  have hlim_k := (hcont.continuousAt.tendsto).comp hlim_all
  have hconst : ∀ m : ℕ, n ≤ m →
      PowerSeries.coeff k (∏ i ∈ Finset.range m, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) =
      PowerSeries.coeff k (∏ i ∈ Finset.range n, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) := by
    intro m hm_le
    induction m, hm_le using Nat.le_induction with
    | base => rfl
    | succ m hm_le ih =>
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub]
      have hzero : PowerSeries.coeff k ((∏ i ∈ Finset.range m,
          (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) * X ^ (m + 1)) = 0 := by
        rw [PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
      rw [hzero, sub_zero, ih]
  have hev : ∀ᶠ m in Filter.atTop,
      PowerSeries.coeff k (∏ i ∈ Finset.range m, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) =
      PowerSeries.coeff k (∏ i ∈ Finset.range n, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) :=
    Filter.eventually_atTop.mpr ⟨n, hconst⟩
  exact tendsto_nhds_unique hlim_k (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma coeff_pentagonal_cube_zmod2 (n : ℕ) :
    PowerSeries.coeff n (pentagonalSeries (ZMod 2) ^ 3) =
      if ∃ t : ℕ, t * (t + 1) = 2 * n then 1 else 0 := by
  let P_n : (ZMod 2)⟦X⟧ := ∏ i ∈ Finset.range n, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)
  have h3eq : PowerSeries.coeff n (pentagonalSeries (ZMod 2) ^ 3) =
      PowerSeries.coeff n (P_n ^ 3) := by
    have hmul_eq : ∀ (A B C D : (ZMod 2)⟦X⟧),
        (∀ k ≤ n, PowerSeries.coeff k A = PowerSeries.coeff k C) →
        (∀ k ≤ n, PowerSeries.coeff k B = PowerSeries.coeff k D) →
        ∀ k ≤ n, PowerSeries.coeff k (A * B) = PowerSeries.coeff k (C * D) := by
      intro A B C D hAC hBD k hk
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = k := by simpa using hx
      rw [hAC x.1 (by omega), hBD x.2 (by omega)]
    have h1 := coeff_pentagonal_eq_fin_prod n
    have h2 := hmul_eq _ _ _ _ h1 h1
    have h3 := hmul_eq _ _ _ _ h2 h1
    rw [show pentagonalSeries (ZMod 2) ^ 3 =
        pentagonalSeries (ZMod 2) * pentagonalSeries (ZMod 2) * pentagonalSeries (ZMod 2) by ring]
    rw [show P_n ^ 3 = P_n * P_n * P_n by ring]
    exact h3 n le_rfl
  rw [h3eq]
  -- Map `qProd 1 n` (in `q^2`) to `P_n` (in `X`) via Polynomial -> PowerSeries over `ZMod 2`
  let Q_n : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ k)
  have hcomp : qProd 1 n = Q_n.comp (Polynomial.X ^ 2) := by
    unfold qProd Q_n qX
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, mul_comm]
  have hQ_coeff : ((Q_n ^ 3).coeff n) = ((qProd 1 n) ^ 3).coeff (2 * n) := by
    rw [hcomp, ← Polynomial.pow_comp]
    have hce : ∀ (p : Polynomial ℤ) (m : ℕ), (p.comp (Polynomial.X ^ 2)).coeff (2 * m) = p.coeff m := by
      intro p m
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.coeff_monomial]
        by_cases h : k = m
        · subst h; simp
        · simp [h, show 2 * k ≠ 2 * m by omega]
    exact (hce (Q_n ^ 3) n).symm
  have hPn_eq : P_n = ((Q_n.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
    dsimp [P_n, Q_n]
    rw [Polynomial.map_prod]
    change ∏ i ∈ Finset.range n, (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧) =
      Polynomial.coeToPowerSeries.ringHom
        (∏ x ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ x : Polynomial ℤ).map (Int.castRingHom (ZMod 2)))
    rw [map_prod]
    refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
        map_sub, map_one, map_pow]
  rw [hPn_eq, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,
    Polynomial.coeff_map, hQ_coeff, jacobi_cube_fin_coeff]
  split_ifs with hex
  · simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_add, Int.cast_ofNat]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [hneg, one_pow, one_mul, htwo, zero_mul, zero_add]
  · simp

private lemma coeff_delta_zmod2 (n : ℕ) :
    PowerSeries.coeff n (X * pentagonalSeries (ZMod 2) ^ 24 : (ZMod 2)⟦X⟧) =
      if ∃ k : ℕ, (2 * k + 1) ^ 2 = n then 1 else 0 := by
  have h24 : pentagonalSeries (ZMod 2) ^ 24 =
      PowerSeries.expand 8 (by decide) (pentagonalSeries (ZMod 2) ^ 3) := by
    rw [show (24 : ℕ) = 3 * 2 ^ 3 by norm_num, pow_mul]
    exact OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.PartitionTransfer.char_two_expand
      (pentagonalSeries (ZMod 2) ^ 3) 3
  rw [h24]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    rw [if_neg]
    rintro ⟨k, hk⟩
    have : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    by_cases h8 : 8 ∣ m
    · rw [if_pos h8, coeff_pentagonal_cube_zmod2]
      by_cases hex : ∃ t : ℕ, t * (t + 1) = 2 * (m / 8)
      · rw [if_pos hex, if_pos]
        obtain ⟨t, ht⟩ := hex
        refine ⟨t, ?_⟩
        have hm8 : 8 * (m / 8) = m := Nat.mul_div_cancel' h8
        nlinarith
      · rw [if_neg hex, if_neg]
        rintro ⟨k, hk⟩
        apply hex
        refine ⟨k, ?_⟩
        have hm8 : 8 * (m / 8) = m := Nat.mul_div_cancel' h8
        nlinarith
    · rw [if_neg h8, if_neg]
      rintro ⟨k, hk⟩
      apply h8
      refine ⟨k * (k + 1) / 2, ?_⟩
      have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      obtain ⟨r, hr⟩ := hev
      have hdiv : k * (k + 1) / 2 = r := by omega
      rw [hdiv]
      nlinarith

private lemma coeff_delta_pow_five_ne_zero_iff (n : ℕ) :
    PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24 : (ZMod 2)⟦X⟧) ^ 5) ≠ 0 ↔
      Odd ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun ab => 4 * (2 * ab.1 + 1) ^ 2 + (2 * ab.2 + 1) ^ 2 = n).card := by
  set Δ : (ZMod 2)⟦X⟧ := X * pentagonalSeries (ZMod 2) ^ 24
  have h5 : Δ ^ 5 = PowerSeries.expand 4 (by decide) Δ * Δ := by
    have h4 : Δ ^ 4 = PowerSeries.expand 4 (by decide) Δ := by
      simpa using OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.PartitionTransfer.char_two_expand Δ 2
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, h4]
  rw [h5, PowerSeries.coeff_mul]
  let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun ab => 4 * (2 * ab.1 + 1) ^ 2 + (2 * ab.2 + 1) ^ 2 = n
  have hterm : ∀ x ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff x.1 (PowerSeries.expand 4 (by decide) Δ) * PowerSeries.coeff x.2 Δ =
      if ∃ a b : ℕ, 4 * (2 * a + 1) ^ 2 = x.1 ∧ (2 * b + 1) ^ 2 = x.2 then (1 : ZMod 2) else 0 := by
    intro x _
    rw [PowerSeries.coeff_expand, coeff_delta_zmod2]
    by_cases h4 : 4 ∣ x.1
    · rw [if_pos h4, coeff_delta_zmod2]
      by_cases ha : ∃ a : ℕ, (2 * a + 1) ^ 2 = x.1 / 4
      · by_cases hb : ∃ b : ℕ, (2 * b + 1) ^ 2 = x.2
        · rw [if_pos ha, if_pos hb, mul_one, if_pos]
          obtain ⟨a, ha'⟩ := ha
          obtain ⟨b, hb'⟩ := hb
          exact ⟨a, b, by rw [ha', Nat.mul_div_cancel' h4], hb'⟩
        · rw [if_pos ha, if_neg hb, mul_zero, if_neg]
          rintro ⟨_, b, _, hb'⟩
          exact hb ⟨b, hb'⟩
      · rw [if_neg ha, zero_mul, if_neg]
        rintro ⟨a, _, ha', _⟩
        apply ha
        exact ⟨a, by omega⟩
    · rw [if_neg h4, zero_mul, if_neg]
      rintro ⟨a, _, ha', _⟩
      exact h4 ⟨(2 * a + 1) ^ 2, ha'.symm⟩
  have hsum_eq : ∑ x ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff x.1 (PowerSeries.expand 4 (by decide) Δ) * PowerSeries.coeff x.2 Δ =
      (S.card : ZMod 2) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun ab _ => (4 * (2 * ab.1 + 1) ^ 2, (2 * ab.2 + 1) ^ 2)) ?_ ?_ ?_ |>.symm
    · intro ab hab
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_filter]
      refine ⟨by simpa using hab.2, ab.1, ab.2, rfl, rfl⟩
    · intro ab₁ _ ab₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      have ha : (2 * ab₁.1 + 1) ^ 2 = (2 * ab₂.1 + 1) ^ 2 := by omega
      have ha' : 2 * ab₁.1 + 1 = 2 * ab₂.1 + 1 := by nlinarith
      have hb' : 2 * ab₁.2 + 1 = 2 * ab₂.2 + 1 := by nlinarith
      ext <;> omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rcases hx with ⟨hsum, a, b, ha, hb⟩
      have hsum' : x.1 + x.2 = n := by simpa using hsum
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨?_, ?_⟩, by omega⟩
        · nlinarith
        · nlinarith
      · ext <;> [exact ha; exact hb]
  rw [hsum_eq, ne_eq, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]


/- Gaussian integer involution: `p * m^2` with `p = 5 mod 8` prime, `m` odd, `p not div m`
   has an odd number of representations `4*(2a+1)^2 + (2b+1)^2 = p * m^2`. -/

private lemma card_even_of_fixed_point_free_invol {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hemp : s = ∅
    · subst hemp; simp only [Finset.card_empty] at hn; subst hn; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ s := hf_mem x hx
      have hne : f x ≠ x := hf_ne x hx
      let s' := (s.erase x).erase (f x)
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have h2 := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one hx
        dsimp [s']; omega
      have hs'_even : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro y hy
          simp only [s', Finset.mem_erase] at hy ⊢
          refine ⟨fun h => hy.2.1 (by rw [← hf_inv x hx, ← h, hf_inv y hy.2.2]),
            fun h => hy.1 (by rw [← h, hf_inv y hy.2.2]), hf_mem y hy.2.2⟩
        · intro y hy
          exact hf_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hf_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨r, hr⟩ := hs'_even
      exact ⟨r + 1, by omega⟩

private lemma gauss_re_mul (a b : GaussianInt) :
    (a * b).re = a.re * b.re - a.im * b.im := by
  change a.re * b.re + (-1) * a.im * b.im = _
  ring

private lemma gauss_im_mul (a b : GaussianInt) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl

private lemma gauss_star_dvd {a b : GaussianInt} (h : a ∣ b) : star a ∣ star b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨star c, by simp⟩

private lemma gauss_norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp only [Zsqrtd.norm_def]; ring

private lemma gauss_norm_mul (a b : GaussianInt) :
    Zsqrtd.norm (a * b) = Zsqrtd.norm a * Zsqrtd.norm b := by
  simp only [gauss_norm_eq, gauss_re_mul, gauss_im_mul]; ring

private lemma gauss_norm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [gauss_norm_eq]; positivity

private lemma gauss_norm_star (z : GaussianInt) : Zsqrtd.norm (star z) = Zsqrtd.norm z := by
  rw [gauss_norm_eq, gauss_norm_eq]
  change z.re ^ 2 + (-z.im) ^ 2 = z.re ^ 2 + z.im ^ 2
  ring

private lemma gauss_mul_star (z : GaussianInt) :
    z * star z = ⟨Zsqrtd.norm z, 0⟩ := by
  ext
  · rw [gauss_re_mul, gauss_norm_eq]
    change z.re * z.re - z.im * (-z.im) = z.re ^ 2 + z.im ^ 2
    ring
  · rw [gauss_im_mul]
    change z.re * (-z.im) + z.im * z.re = 0
    ring

private lemma gauss_norm_eq_one_cases {u : GaussianInt} (hu : Zsqrtd.norm u = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  rw [gauss_norm_eq] at hu
  have h1 : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h2 : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hr : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have hi : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases hr with h1' | h1' | h1' <;> rcases hi with h2' | h2' | h2' <;>
    simp [h1', h2'] at hu ⊢

private lemma gauss_isUnit_iff (u : GaussianInt) : IsUnit u ↔ Zsqrtd.norm u = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    have hm : Zsqrtd.norm a * Zsqrtd.norm b = 1 := by
      rw [← gauss_norm_mul, hab, gauss_norm_eq]; norm_num
    have ha := gauss_norm_nonneg a
    exact Int.eq_one_of_mul_eq_one_right ha hm
  · intro hu
    have hinv : u * star u = 1 := by rw [gauss_mul_star, hu]; rfl
    exact isUnit_iff_exists_inv.mpr ⟨star u, hinv⟩

private lemma gauss_prime_of_norm_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hnorm : Zsqrtd.norm π = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (gauss_isUnit_iff π).mp hu
    have : p = 1 := by omega
    exact hp.ne_one this
  · intro a b hab
    have hm : Zsqrtd.norm a * Zsqrtd.norm b = (p : ℤ) := by
      rw [← gauss_norm_mul, ← hab, hnorm]
    have ha0 := gauss_norm_nonneg a
    have hb0 := gauss_norm_nonneg b
    have hmul : (Zsqrtd.norm a).toNat * (Zsqrtd.norm b).toNat = p := by
      zify; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]; exact hm
    rcases hp.eq_one_or_self_of_dvd (Zsqrtd.norm a).toNat ⟨(Zsqrtd.norm b).toNat, hmul.symm⟩ with h1 | h1
    · left
      exact (gauss_isUnit_iff a).mpr (by omega)
    · right
      have hb1 : (Zsqrtd.norm b).toNat = 1 := by
        have hp0 : 0 < p := hp.pos
        nlinarith
      exact (gauss_isUnit_iff b).mpr (by omega)

private def gaussRotQ1 (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 < z.im then z
  else if z.re < 0 ∧ 0 < z.im then ⟨0, -1⟩ * z
  else if z.re < 0 ∧ z.im < 0 then -z
  else ⟨0, 1⟩ * z

private lemma gaussRotQ1_spec (z : GaussianInt) (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    0 < (gaussRotQ1 z).re ∧ 0 < (gaussRotQ1 z).im ∧ Zsqrtd.norm (gaussRotQ1 z) = Zsqrtd.norm z ∧
    ∃ u : GaussianInt, Zsqrtd.norm u = 1 ∧ gaussRotQ1 z = u * z := by
  dsimp only [gaussRotQ1]
  split_ifs with h1 h2 h3
  · exact ⟨h1.1, h1.2, rfl, 1, by simp [gauss_norm_eq], (one_mul z).symm⟩
  · refine ⟨by simp; omega, by simp; omega, ?_,
      ⟨0, -1⟩, by simp [gauss_norm_eq], rfl⟩
    rw [gauss_norm_mul, gauss_norm_eq]; simp
  · refine ⟨by change 0 < -z.re; omega, by change 0 < -z.im; omega, ?_, -1,
      by simp [gauss_norm_eq], by ring⟩
    rw [gauss_norm_eq, gauss_norm_eq]; change (-z.re) ^ 2 + (-z.im) ^ 2 = _; ring
  · refine ⟨by simp; omega, by simp; omega, ?_,
      ⟨0, 1⟩, by simp [gauss_norm_eq], rfl⟩
    rw [gauss_norm_mul, gauss_norm_eq]; simp

private def gaussRotU (w : GaussianInt) : GaussianInt :=
  if 0 < w.re ∧ 0 ≤ w.im then w
  else if w.re ≤ 0 ∧ 0 < w.im then ⟨0, -1⟩ * w
  else if w.re < 0 ∧ w.im ≤ 0 then -w
  else ⟨0, 1⟩ * w

private lemma gaussRotU_spec (w : GaussianInt) (hw : w ≠ 0) :
    0 < (gaussRotU w).re ∧ 0 ≤ (gaussRotU w).im ∧ Zsqrtd.norm (gaussRotU w) = Zsqrtd.norm w ∧
    ∃ u : GaussianInt, Zsqrtd.norm u = 1 ∧ gaussRotU w = u * w := by
  have hne : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra h; push Not at h; exact hw (by ext <;> simp [h.1, h.2])
  dsimp only [gaussRotU]
  split_ifs with h1 h2 h3
  · exact ⟨h1.1, h1.2, rfl, 1, by simp [gauss_norm_eq], (one_mul w).symm⟩
  · refine ⟨by simp; omega, by simp; omega, ?_,
      ⟨0, -1⟩, by simp [gauss_norm_eq], rfl⟩
    rw [gauss_norm_mul, gauss_norm_eq]; simp
  · refine ⟨by change 0 < -w.re; omega, by change 0 ≤ -w.im; omega, ?_, -1,
      by simp [gauss_norm_eq], by ring⟩
    rw [gauss_norm_eq, gauss_norm_eq]; change (-w.re) ^ 2 + (-w.im) ^ 2 = _; ring
  · refine ⟨by simp; omega, by simp; omega, ?_,
      ⟨0, 1⟩, by simp [gauss_norm_eq], rfl⟩
    rw [gauss_norm_mul, gauss_norm_eq]; simp

private lemma gauss_unit_unique_U {w₁ w₂ u : GaussianInt}
    (h1r : 0 < w₁.re) (h1i : 0 ≤ w₁.im) (h2r : 0 < w₂.re) (h2i : 0 ≤ w₂.im)
    (hu : Zsqrtd.norm u = 1) (heq : w₁ = u * w₂) : w₁ = w₂ := by
  have hre := congrArg Zsqrtd.re heq
  have him := congrArg Zsqrtd.im heq
  simp only [gauss_re_mul, gauss_im_mul] at hre him
  rcases gauss_norm_eq_one_cases hu with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · rw [r1, r2] at hre him; ext <;> omega
  · rw [r1, r2] at hre him; omega
  · rw [r1, r2] at hre him; omega
  · rw [r1, r2] at hre him; omega

private lemma gauss_not_sq_of_prime_mul_sq {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (k : ℤ) : k ^ 2 ≠ ((p * m ^ 2 : ℕ) : ℤ) := by
  intro hk
  have hk' : k.natAbs ^ 2 = p * m ^ 2 := by
    zify; rw [sq_abs]; push_cast at hk ⊢; exact hk
  have hp_dvd_k : p ∣ k.natAbs := hp.dvd_of_dvd_pow ⟨m ^ 2, hk'⟩
  obtain ⟨r, hr⟩ := hp_dvd_k
  have hpm2 : p ∣ m ^ 2 := ⟨r ^ 2, mul_left_cancel₀ hp.ne_zero (by rw [← hk', hr]; ring)⟩
  exact hpm (hp.dvd_of_dvd_pow hpm2)

private lemma gauss_prime_not_dvd_star {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {π : GaussianInt} (hπ_norm : Zsqrtd.norm π = (p : ℤ)) : ¬ π ∣ star π := by
  rintro ⟨w, hw⟩
  have hπ_star_norm : Zsqrtd.norm (star π) = (p : ℤ) := (gauss_norm_star π).trans hπ_norm
  have hwn : Zsqrtd.norm w = 1 := by
    have h1 := congrArg Zsqrtd.norm hw
    rw [hπ_star_norm, gauss_norm_mul, hπ_norm] at h1
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
  have hre_eq := congrArg Zsqrtd.re hw
  have him_eq := congrArg Zsqrtd.im hw
  simp only [gauss_re_mul, gauss_im_mul] at hre_eq him_eq
  change π.re = _ at hre_eq
  change -π.im = _ at him_eq
  rw [gauss_norm_eq] at hπ_norm
  rcases gauss_norm_eq_one_cases hwn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hre_eq him_eq
    have him0 : π.im = 0 := by omega
    rw [him0] at hπ_norm
    exact hp.not_isSquare ⟨π.re.natAbs, by
      zify; rw [← sq, sq_abs]; linarith⟩
  · rw [h1, h2] at hre_eq him_eq
    have hre0 : π.re = 0 := by omega
    rw [hre0] at hπ_norm
    exact hp.not_isSquare ⟨π.im.natAbs, by
      zify; rw [← sq, sq_abs]; linarith⟩
  · rw [h1, h2] at hre_eq him_eq
    have hsum : π.re = -π.im := by omega
    rw [hsum] at hπ_norm
    have h2 : (p : ℤ) = 2 * π.im ^ 2 := by linarith
    omega
  · rw [h1, h2] at hre_eq him_eq
    have heq : π.re = π.im := by omega
    rw [heq] at hπ_norm
    have h2 : (p : ℤ) = 2 * π.im ^ 2 := by linarith
    omega

private lemma card_Tpi_eq_card_U {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm_pos : 0 < m)
    {π : GaussianInt} (hπ_norm : Zsqrtd.norm π = (p : ℤ)) :
    let n := p * m ^ 2
    (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun xy => 0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = n).filter
      fun xy => π ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)).card =
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun ab => 0 < ab.1 ∧ ab.1 ^ 2 + ab.2 ^ 2 = m ^ 2).card := by
  intro n
  let T := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun xy => 0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = n
  let Tπ := T.filter fun xy => π ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)
  let U := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun ab => 0 < ab.1 ∧ ab.1 ^ 2 + ab.2 ^ 2 = m ^ 2
  have hπ_ne : π ≠ 0 := by
    intro h0; rw [h0, gauss_norm_eq] at hπ_norm
    simp at hπ_norm
    exact hp.ne_zero (by exact_mod_cast hπ_norm.symm)
  have haxes : ∀ z : GaussianInt, Zsqrtd.norm z = (n : ℤ) → z.re ≠ 0 ∧ z.im ≠ 0 := by
    intro z hzn
    rw [gauss_norm_eq] at hzn
    constructor
    · intro hr; apply gauss_not_sq_of_prime_mul_sq hp hpm z.im; simpa [hr, n] using hzn
    · intro hi; apply gauss_not_sq_of_prime_mul_sq hp hpm z.re; simpa [hi, n] using hzn
  refine (Finset.card_bij
    (fun ab _ =>
      let z := gaussRotQ1 (π * ⟨(ab.1 : ℤ), (ab.2 : ℤ)⟩)
      (z.re.toNat, z.im.toNat)) ?_ ?_ ?_).symm
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    set w : GaussianInt := ⟨(ab.1 : ℤ), (ab.2 : ℤ)⟩
    have hwn : Zsqrtd.norm w = (m : ℤ) ^ 2 := by
      rw [gauss_norm_eq]; dsimp [w]; have := hab.2.2; zify at this; linarith
    set z0 := π * w
    have hz0n : Zsqrtd.norm z0 = (n : ℤ) := by
      rw [gauss_norm_mul, hπ_norm, hwn]; simp [n]
    have hax := haxes z0 hz0n
    obtain ⟨h1, h2, h3, u', _, hu'⟩ := gaussRotQ1_spec z0 hax.1 hax.2
    set z := gaussRotQ1 z0
    have hzn : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by
      have := h3.trans hz0n; rwa [gauss_norm_eq] at this
    have hsq_nat : z.re.toNat ^ 2 + z.im.toNat ^ 2 = n := by
      zify; rw [Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h2.le]; exact hzn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by omega, by omega, hsq_nat⟩, ?_⟩
    have hz_eq : (⟨(z.re.toNat : ℤ), (z.im.toNat : ℤ)⟩ : GaussianInt) = z := by
      ext <;> simp [Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h2.le]
    rw [hz_eq, hu']
    exact ⟨u' * w, by dsimp [z0]; ring⟩
  · intro ab₁ hab₁ ab₂ hab₂ heq
    simp only [Finset.mem_filter] at hab₁ hab₂
    set w₁ : GaussianInt := ⟨(ab₁.1 : ℤ), (ab₁.2 : ℤ)⟩
    set w₂ : GaussianInt := ⟨(ab₂.1 : ℤ), (ab₂.2 : ℤ)⟩
    have hn1 : Zsqrtd.norm (π * w₁) = (n : ℤ) := by
      rw [gauss_norm_mul, hπ_norm, gauss_norm_eq]; dsimp [w₁, n]
      have hsq := hab₁.2.2; zify at hsq; rw [hsq]
    have hn2 : Zsqrtd.norm (π * w₂) = (n : ℤ) := by
      rw [gauss_norm_mul, hπ_norm, gauss_norm_eq]; dsimp [w₂, n]
      have hsq := hab₂.2.2; zify at hsq; rw [hsq]
    have hax1 := haxes (π * w₁) hn1
    have hax2 := haxes (π * w₂) hn2
    obtain ⟨r1a, r1b, _, u₁, hu₁n, hu₁⟩ := gaussRotQ1_spec (π * w₁) hax1.1 hax1.2
    obtain ⟨r2a, r2b, _, u₂, hu₂n, hu₂⟩ := gaussRotQ1_spec (π * w₂) hax2.1 hax2.2
    have hzeq : gaussRotQ1 (π * w₁) = gaussRotQ1 (π * w₂) := by
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp at hf hs
      ext <;> omega
    have hmul_eq : π * (u₁ * w₁) = π * (u₂ * w₂) := by
      calc π * (u₁ * w₁) = u₁ * (π * w₁) := by ring
        _ = gaussRotQ1 (π * w₁) := hu₁.symm
        _ = gaussRotQ1 (π * w₂) := hzeq
        _ = u₂ * (π * w₂) := hu₂
        _ = π * (u₂ * w₂) := by ring
    have huw : u₁ * w₁ = u₂ * w₂ := mul_left_cancel₀ hπ_ne hmul_eq
    have hu₁_inv : star u₁ * u₁ = 1 := by
      rw [mul_comm, gauss_mul_star, hu₁n]; rfl
    have hw_rel : w₁ = (star u₁ * u₂) * w₂ := by
      calc w₁ = (star u₁ * u₁) * w₁ := by rw [hu₁_inv, one_mul]
        _ = star u₁ * (u₁ * w₁) := by ring
        _ = star u₁ * (u₂ * w₂) := by rw [huw]
        _ = _ := by ring
    have hprod_u : Zsqrtd.norm (star u₁ * u₂) = 1 := by
      rw [gauss_norm_mul, gauss_norm_star, hu₁n, hu₂n, mul_one]
    have hw_eq : w₁ = w₂ := gauss_unit_unique_U (by dsimp [w₁]; omega) (by dsimp [w₁]; omega)
      (by dsimp [w₂]; omega) (by dsimp [w₂]; omega) hprod_u hw_rel
    have hre := congrArg Zsqrtd.re hw_eq
    have him := congrArg Zsqrtd.im hw_eq
    dsimp [w₁, w₂] at hre him
    ext <;> omega
  · intro xy hxy
    simp only [Finset.mem_filter] at hxy
    set z : GaussianInt := ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩
    obtain ⟨w₀, hw₀⟩ := hxy.2
    have hzn : Zsqrtd.norm z = (n : ℤ) := by
      rw [gauss_norm_eq]; dsimp [z]; have := hxy.1.2.2.2; zify at this; linarith
    have hw₀n : Zsqrtd.norm w₀ = (m : ℤ) ^ 2 := by
      have := congrArg Zsqrtd.norm hw₀
      rw [hzn, gauss_norm_mul, hπ_norm] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : (p : ℤ) * Zsqrtd.norm w₀ = (p : ℤ) * (m : ℤ) ^ 2 := by
        dsimp [n] at this; linarith
      exact mul_left_cancel₀ hp0 this
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; rw [h0, gauss_norm_eq] at hw₀n; simp at hw₀n
      have : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
      linarith
    obtain ⟨hw_re, hw_im, hwn, u₀, hu₀n, hu₀⟩ := gaussRotU_spec w₀ hw₀_ne
    set w := gaussRotU w₀
    have hwn' : w.re ^ 2 + w.im ^ 2 = (m : ℤ) ^ 2 := by
      have := hwn.trans hw₀n; rwa [gauss_norm_eq] at this
    have hsq_nat : w.re.toNat ^ 2 + w.im.toNat ^ 2 = m ^ 2 := by
      zify; rw [Int.toNat_of_nonneg hw_re.le, Int.toNat_of_nonneg hw_im]; exact hwn'
    refine ⟨(w.re.toNat, w.im.toNat), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by omega, hsq_nat⟩
    · have hw_eq : (⟨(w.re.toNat : ℤ), (w.im.toNat : ℤ)⟩ : GaussianInt) = w := by
        ext <;> simp [Int.toNat_of_nonneg hw_re.le, Int.toNat_of_nonneg hw_im]
      rw [hw_eq]
      have hπw_eq : π * w = u₀ * z := by rw [hu₀, hw₀]; ring
      have hπw_n : Zsqrtd.norm (π * w) = (n : ℤ) := by
        rw [hπw_eq, gauss_norm_mul, hu₀n, one_mul, hzn]
      have hax := haxes (π * w) hπw_n
      obtain ⟨hr1, hr2, _, u₁, hu₁n, hu₁⟩ := gaussRotQ1_spec (π * w) hax.1 hax.2
      have hrel : gaussRotQ1 (π * w) = (u₁ * u₀) * z := by rw [hu₁, hπw_eq]; ring
      have hprod_u : Zsqrtd.norm (u₁ * u₀) = 1 := by rw [gauss_norm_mul, hu₁n, hu₀n, mul_one]
      have hfin : gaussRotQ1 (π * w) = z :=
        gauss_unit_unique_U hr1 hr2.le (by dsimp [z]; exact_mod_cast hxy.1.2.1)
          (by dsimp [z]; exact_mod_cast (Nat.zero_le xy.2)) hprod_u hrel
      rw [hfin]
      ext <;> simp [z]

private lemma card_U_odd {m : ℕ} (hm : Odd m) :
    Odd ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun ab => 0 < ab.1 ∧ ab.1 ^ 2 + ab.2 ^ 2 = m ^ 2).card := by
  have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
  let U := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun ab => 0 < ab.1 ∧ ab.1 ^ 2 + ab.2 ^ 2 = m ^ 2
  let Upos := U.filter fun ab => 0 < ab.2
  have hU_split : U = insert (m, 0) Upos := by
    ext ab
    simp only [U, Upos, Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ha, hsq⟩
      by_cases hb : ab.2 = 0
      · left
        have ha_eq : ab.1 = m := by nlinarith
        ext <;> assumption
      · right
        exact ⟨⟨⟨h1, h2⟩, ha, hsq⟩, by omega⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨⟨by omega, by omega⟩, hm_pos, by ring⟩
      · exact h
  have hnot_mem : (m, 0) ∉ Upos := by simp [Upos]
  change Odd U.card
  rw [hU_split, Finset.card_insert_of_notMem hnot_mem]
  have hUpos_even : Even Upos.card := by
    refine card_even_of_fixed_point_free_invol Upos (fun ab => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      simp only [Upos, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.2, by linarith⟩, hab.1.2.1⟩
    · intro ab _; ext <;> rfl
    · intro ab hab heq
      have h1 := congrArg Prod.fst heq
      dsimp at h1
      simp only [Upos, U, Finset.mem_filter] at hab
      have hsq : 2 * ab.1 ^ 2 = m ^ 2 := by nlinarith
      obtain ⟨r, rfl⟩ := hm
      have : (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + 2 * r) + 1 := by ring
      omega
  obtain ⟨r, hr⟩ := hUpos_even
  exact ⟨r, by omega⟩

lemma coeff_delta_pow_five_prime_mul_sq {p m : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 5) (hm : Odd m) (hpm : ¬ p ∣ m) :
    PowerSeries.coeff (p * m ^ 2) ((X * pentagonalSeries (ZMod 2) ^ 24 : (ZMod 2)⟦X⟧) ^ 5) ≠ 0 := by
  rw [coeff_delta_pow_five_ne_zero_iff]
  have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
  let n := p * m ^ 2
  have hn8 : n % 8 = 5 := by
    obtain ⟨r, rfl⟩ := hm
    have h1 : (2 * r + 1) ^ 2 % 8 = 1 := by
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r
      have : (2 * r + 1) ^ 2 = 8 * k + 1 := by linarith
      omega
    dsimp [n]
    rw [Nat.mul_mod, hp8, h1]
  let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun xy => 0 < xy.1 ∧ 0 < xy.2 ∧ Even xy.1 ∧ Odd xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = n
  let T := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun xy => 0 < xy.1 ∧ 0 < xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = n
  have hS_eq : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun ab => 4 * (2 * ab.1 + 1) ^ 2 + (2 * ab.2 + 1) ^ 2 = n).card = S.card := by
    refine Finset.card_bij (fun ab _ => (2 * (2 * ab.1 + 1), 2 * ab.2 + 1)) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by nlinarith, by nlinarith⟩, by omega, by omega, ⟨2 * ab.1 + 1, by ring⟩,
        ⟨ab.2, rfl⟩, by linarith⟩
    · intro ab₁ _ ab₂ _ heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp at h1 h2; ext <;> omega
    · intro xy hxy
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
      rcases hxy with ⟨_, hx0, hy0, ⟨u, hu⟩, ⟨b, hb⟩, hsq⟩
      have hu_odd : Odd u := by
        by_contra hnu
        rw [Nat.not_odd_iff_even] at hnu
        obtain ⟨v, rfl⟩ := hnu
        have hy8 : (2 * b + 1) ^ 2 % 8 = 1 := by
          obtain ⟨k, hk⟩ := Nat.even_mul_succ_self b
          have : (2 * b + 1) ^ 2 = 8 * k + 1 := by linarith
          omega
        have hx8 : (v + v + (v + v)) ^ 2 % 8 = 0 := by
          have : (v + v + (v + v)) ^ 2 = 8 * (2 * v ^ 2) := by ring
          omega
        rw [hu, hb] at hsq; omega
      obtain ⟨a, rfl⟩ := hu_odd
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
      · ext <;> dsimp <;> omega
  rw [hS_eq]
  have hT_eq : T.card = 2 * S.card := by
    let S' := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun xy => 0 < xy.1 ∧ 0 < xy.2 ∧ Odd xy.1 ∧ Even xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 = n
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]; intro xy h1 h2
      simp only [S, S', Finset.mem_filter] at h1 h2
      exact (Nat.not_even_iff_odd.mpr h2.2.2.2.1) h1.2.2.2.1
    have hunion : T = S ∪ S' := by
      ext xy; simp only [T, S, S', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hm1, hx, hy, hsq⟩
        rcases Nat.even_or_odd xy.1 with hx_e | hx_o
        · left; refine ⟨hm1, hx, hy, hx_e, ?_, hsq⟩
          obtain ⟨u, hu⟩ := hx_e; by_contra hny
          obtain ⟨v, hv⟩ := Nat.not_odd_iff_even.mp hny
          have : (u + u) ^ 2 + (v + v) ^ 2 = 4 * (u ^ 2 + v ^ 2) := by ring
          rw [hu, hv] at hsq; omega
        · right; refine ⟨hm1, hx, hy, hx_o, ?_, hsq⟩
          obtain ⟨u, hu⟩ := hx_o; by_contra hny
          obtain ⟨v, hv⟩ := Nat.not_even_iff_odd.mp hny
          have : (2 * u + 1) ^ 2 + (2 * v + 1) ^ 2 = 2 * (2 * u ^ 2 + 2 * u + 2 * v ^ 2 + 2 * v + 1) := by ring
          rw [hu, hv] at hsq; omega
      · rintro (⟨hm1, hx, hy, _, _, hsq⟩ | ⟨hm1, hx, hy, _, _, hsq⟩) <;> exact ⟨hm1, hx, hy, hsq⟩
    have hS'_eq : S'.card = S.card := by
      refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
      · intro xy hxy
        simp only [S, S', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy ⊢
        exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2.2.1, hxy.2.1, hxy.2.2.2.2.1, hxy.2.2.2.1, by linarith⟩
      · intro a _ b _ h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp at h1 h2; ext <;> assumption
      · intro xy hxy
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
        refine ⟨(xy.2, xy.1), ?_, by ext <;> rfl⟩
        simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2.2.1, hxy.2.1, hxy.2.2.2.2.1, hxy.2.2.2.1, by linarith⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS'_eq]; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨(u : ℤ), (v : ℤ)⟩
  have hπ_norm : Zsqrtd.norm π = (p : ℤ) := by
    rw [gauss_norm_eq]; dsimp [π]; zify at huv; linarith
  have hπ_prime : Prime π := gauss_prime_of_norm_prime hp hπ_norm
  have hπ_star_norm : Zsqrtd.norm (star π) = (p : ℤ) := (gauss_norm_star π).trans hπ_norm
  have hπ_mul_star : π * star π = (p : GaussianInt) := by
    rw [gauss_mul_star, hπ_norm]; ext <;> simp
  have hnot_dvd : ¬ π ∣ star π := gauss_prime_not_dvd_star hp hp8 hπ_norm
  let Tπ := T.filter fun xy => π ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)
  let Tπ' := T.filter fun xy => star π ∣ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt)
  have hT_disj : Disjoint Tπ Tπ' := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [Tπ, Tπ', Finset.mem_filter] at h1 h2
    set z : GaussianInt := ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩
    obtain ⟨a, ha⟩ := h1.2
    have hstar_dvd : star π ∣ a := by
      rcases (gauss_prime_of_norm_prime hp hπ_star_norm).dvd_or_dvd (ha ▸ h2.2) with h | h
      · exfalso; exact hnot_dvd (by simpa using gauss_star_dvd h)
      · exact h
    obtain ⟨b, rfl⟩ := hstar_dvd
    have hp_dvd_z : (p : GaussianInt) ∣ z := ⟨b, by rw [ha, ← hπ_mul_star]; ring⟩
    have hp2_dvd : (p : ℤ) ^ 2 ∣ Zsqrtd.norm z := by
      obtain ⟨c, hc⟩ := hp_dvd_z
      refine ⟨Zsqrtd.norm c, ?_⟩
      rw [hc, gauss_norm_mul, gauss_norm_eq]
      simp [pow_two]
    have hzn : Zsqrtd.norm z = (p : ℤ) * (m : ℤ) ^ 2 := by
      simp only [T, Finset.mem_filter] at h1
      rw [gauss_norm_eq]; dsimp [z]
      have hsq := h1.1.2.2.2; dsimp [n] at hsq; zify at hsq; linarith
    rw [hzn, pow_two] at hp2_dvd
    obtain ⟨k, hk⟩ := hp2_dvd
    have hpm2 : (p : ℤ) ∣ (m : ℤ) ^ 2 :=
      ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)⟩
    exact hpm (hp.dvd_of_dvd_pow (by exact_mod_cast hpm2))
  have hT_union : T = Tπ ∪ Tπ' := by
    ext xy; simp only [Tπ, Tπ', Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hxy
      have hxy' := hxy; simp only [T, Finset.mem_filter] at hxy'
      set z : GaussianInt := ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩
      have hzn : z * star z = (p : GaussianInt) * ((m : GaussianInt) ^ 2) := by
        rw [gauss_mul_star]
        have hn' : Zsqrtd.norm z = (p : ℤ) * (m : ℤ) ^ 2 := by
          rw [gauss_norm_eq]; dsimp [z]
          have hsq := hxy'.2.2.2; dsimp [n] at hsq; zify at hsq; linarith
        rw [hn']; ext <;> simp [pow_two]
      have hπ_dvd : π ∣ z * star z := by
        rw [hzn, ← hπ_mul_star]; exact ⟨star π * (m : GaussianInt) ^ 2, by ring⟩
      rcases hπ_prime.dvd_or_dvd hπ_dvd with h | h
      · exact Or.inl ⟨hxy, h⟩
      · exact Or.inr ⟨hxy, by simpa using gauss_star_dvd h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hTπ_eq : Tπ'.card = Tπ.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [Tπ, Tπ', T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy ⊢
      refine ⟨⟨⟨hxy.1.1.2, hxy.1.1.1⟩, hxy.1.2.2.1, hxy.1.2.1, by linarith⟩, ?_⟩
      obtain ⟨w, hw⟩ := hxy.2
      refine ⟨⟨0, 1⟩ * star w, ?_⟩
      have hstar := congrArg star hw; simp only [star_mul', star_star] at hstar
      have hiz : (⟨(xy.2 : ℤ), (xy.1 : ℤ)⟩ : GaussianInt) = ⟨0, 1⟩ * star ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
        ext <;> simp
      rw [hiz, hstar]; ring
    · intro a _ b _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp at h1 h2; ext <;> assumption
    · intro xy hxy
      simp only [Tπ, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
      refine ⟨(xy.2, xy.1), ?_, by ext <;> rfl⟩
      simp only [Tπ', T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨hxy.1.1.2, hxy.1.1.1⟩, hxy.1.2.2.1, hxy.1.2.1, by linarith⟩, ?_⟩
      obtain ⟨w, hw⟩ := hxy.2
      refine ⟨⟨0, 1⟩ * star w, ?_⟩
      have hstar := congrArg star hw; simp only [star_mul'] at hstar
      have hiz : (⟨(xy.2 : ℤ), (xy.1 : ℤ)⟩ : GaussianInt) = ⟨0, 1⟩ * star ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
        ext <;> simp
      rw [hiz, hstar]; ring
  have hS_eq_Tπ : S.card = Tπ.card := by
    have h2 : T.card = 2 * Tπ.card := by
      rw [hT_union, Finset.card_union_of_disjoint hT_disj, hTπ_eq]; omega
    omega
  rw [hS_eq_Tπ, card_Tpi_eq_card_U hp hpm hm_pos hπ_norm]
  exact card_U_odd hm

end B5Proof

end

end B5ProofSec

section B5Step4ASec

open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4A

-- ## 1. Elementary Chebyshev upper bound `psi N ≤ (2 * log 2) * N`

noncomputable def psi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

noncomputable def psi5 (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5), ArithmeticFunction.vonMangoldt n

noncomputable def theta5 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ)

private lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, ← hsymm] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  omega

private lemma minFac_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p ^ r).minFac = p := by
  have hge2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow hr.ne' p)
  have h1 : (p ^ r).minFac.Prime := Nat.minFac_prime (by omega)
  have h2 : (p ^ r).minFac ∣ p := h1.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ r))
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · exact absurd h h1.ne_one
  · exact h

private lemma psi_interval_le_log_choose {n k : ℕ} (hk : 2 * k ≤ n)
    (hpos : 0 < Nat.choose n k) :
    psi n - psi (n - k) ≤ Real.log (Nat.choose n k : ℝ) := by
  have hk_le : k ≤ n := by omega
  have hsub : Finset.Icc 1 (n - k) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hdiff : psi n - psi (n - k) =
      ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m := by
    unfold psi
    have hunion : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Ioc (n - k) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Ioc (n - k) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hdiff]
  have hlog_prod : Real.log (Nat.choose n k : ℝ) =
      ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hne : Nat.choose n k ≠ 0 := hpos.ne'
    have hfac := Nat.prod_factorization_pow_eq_self hne
    have hcast : ((Nat.choose n k : ℕ) : ℝ) =
        ∏ p ∈ (Nat.choose n k).primeFactors, ((p : ℝ) ^ ((Nat.choose n k).factorization p)) := by
      conv_lhs => rw [← hfac]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  rw [hlog_prod]
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hle_P : ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) ≥
      ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
        Real.log (p : ℝ) := by
    have hsub_pf : ∀ p ∈ P,
        (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
          Real.log (p : ℝ) ≤
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      gcongr
      have hnb : Nat.log p n < n + 1 := lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n)
      rw [Nat.factorization_choose hp_prime hk_le hnb]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hk_lt : k < p ^ i := by omega
      have hnk_lt : n - k < p ^ i := hi.2.1
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hnk_lt]
      omega
    calc ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
            Real.log (p : ℝ)
        = ∑ p ∈ P,
            (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
              Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum hsub_pf
      _ = ∑ p ∈ (Nat.choose n k).primeFactors,
            ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_Icc]
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hdvd : p ∣ Nat.choose n k := Nat.dvd_of_mem_primeFactors hp
            have hch_dvd : Nat.choose n k ∣ n.factorial :=
              ⟨k.factorial * (n - k).factorial, by
                rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk_le]⟩
            have hle_n : p ≤ n := by
              by_contra hgt
              have hnd : ¬ p ∣ n.factorial := by
                rw [hp_pr.dvd_factorial]; omega
              exact hnd (hdvd.trans hch_dvd)
            exact ⟨⟨hp_pr.one_lt.le, hle_n⟩, hp_pr⟩
          · intro p hp hpnot
            simp only [P, Finset.mem_filter] at hp
            have h0 : (Nat.choose n k).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hpos.ne'⟩)
            simp [h0]
  refine le_trans ?_ hle_P
  rw [Finset.sum_sigma']
  have hvm_sum : ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (Finset.Ioc (n - k) n).filter IsPrimePow, Real.log (m.minFac : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by rw [ArithmeticFunction.vonMangoldt_apply]
  rw [hvm_sum]
  refine le_of_eq (Finset.sum_nbij'
    (fun m => ⟨m.minFac, Nat.log m.minFac m⟩)
    (fun pi => pi.1 ^ pi.2)
    ?_ ?_ ?_ ?_ ?_)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm with ⟨⟨h1, h2⟩, hpp⟩
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    have hlog : Nat.log p (p ^ r) = r := Nat.log_pow hp_p.one_lt r
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    rw [hmf, hlog]
    have hp_le : p ≤ n := le_trans (Nat.le_self_pow hr_pos.ne' p) h2
    have hr_le : r < n + 1 := by
      have : r < p ^ r := Nat.lt_pow_self hp_p.one_lt
      omega
    exact ⟨⟨⟨hp_p.one_lt.le, hp_le⟩, hp_p⟩, ⟨⟨hr_pos, hr_le⟩, h1, h2⟩⟩
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, h1, h2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨h1, h2⟩, hp_p.isPrimePow.pow (by omega)⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hm.2
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    rw [hmf, Nat.log_pow hp_p.one_lt r]
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, _, _⟩⟩
    have hmf : (pi.1 ^ pi.2).minFac = pi.1 := minFac_prime_pow hp_p (by omega)
    ext
    · exact hmf
    · dsimp; rw [hmf, Nat.log_pow hp_p.one_lt pi.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rfl

theorem psi_le_cheb (N : ℕ) : psi N ≤ (2 * Real.log 2) * (N : ℝ) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [psi]
    by_cases h1 : n = 1
    · subst h1; simp [psi, ArithmeticFunction.vonMangoldt_apply_one]
      exact Real.log_nonneg (by norm_num)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : n = 2 * m := by omega
      have hm_lt : m < n := by omega
      have hih := ih m hm_lt
      have hcb : Nat.choose (2 * m) m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m) (k := m) (by omega) hpos
      have hsub_m : 2 * m - m = m := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast; linarith
    · have hm_eq : n = 2 * m + 1 := by omega
      have hm_lt : m + 1 < n := by omega
      have hih := ih (m + 1) hm_lt
      have hcb : Nat.choose (2 * m + 1) m ≤ 4 ^ m := choose_two_mul_add_one_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m + 1) (k := m) (by omega) hpos
      have hsub_m : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m + 1) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m + 1) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m + 1) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast at hih ⊢; linarith

-- ## 2. Prime-power difference `psi5 N - theta5 N ≤ N^(1/3) * log N`

theorem psi5_sub_theta5_le (N : ℕ) (hN : 1 ≤ N) :
    psi5 N - theta5 N ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
  have hdiff : psi5 N - theta5 N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    unfold psi5 theta5
    have h1 : (Finset.Icc 1 N).filter (fun n => n % 8 = 5) =
        (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5) ∪
        (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5))
        ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.1
    rw [h1, Finset.sum_union hdisj]
    have hpr : ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5),
        ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      exact ArithmeticFunction.vonMangoldt_apply_prime hp.2.1
    rw [hpr]; ring
  rw [hdiff]
  let S := (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime ∧ IsPrimePow n)
  have hsum_S : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    have hEq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)).filter IsPrimePow,
          Real.log (n.minFac : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => by rw [ArithmeticFunction.vonMangoldt_apply]
    rw [hEq]
    congr 1; ext x; simp only [S, Finset.mem_filter]; tauto
  rw [hsum_S]
  let M := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  let P3 := (Finset.Icc 2 M).filter Nat.Prime
  have hgroup : ∑ n ∈ S, Real.log (n.minFac : ℝ) ≤
      ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := P3)]
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n hn => ?_)
      simp only [Finset.mem_filter] at hn; rw [hn.2]
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnN⟩, hn8, hnp, hpp⟩
      obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
      rw [hmf]
      have hr_ne1 : r ≠ 1 := by intro h1; subst h1; simp at hnp; exact hnp hp_p
      have hp_odd : p % 2 = 1 := by
        by_contra he
        have hp2 : p = 2 := by
          have := hp_p.eq_two_or_odd; omega
        subst hp2
        have : 2 ^ r % 8 = 0 ∨ 2 ^ r % 8 = 4 := by
          rcases r with _ | _ | _ | r'
          · omega
          · omega
          · right; norm_num
          · left; rw [show r' + 3 = 3 + r' by omega, pow_add]; norm_num
        omega
      have hr_ne2 : r ≠ 2 := by
        intro h2; subst h2
        have hsq : p ^ 2 % 8 = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
          rw [hq]
          obtain ⟨k, hk⟩ := Nat.even_mul_succ_self q
          have : (2 * q + 1) ^ 2 = 8 * k + 1 := by linarith
          omega
        omega
      have hr_ge3 : 3 ≤ r := by omega
      have hp3_le : p ^ 3 ≤ N := le_trans (Nat.pow_le_pow_right hp_p.pos hr_ge3) hnN
      have hp_le_M : p ≤ M := by
        refine Nat.le_floor ?_
        have h1 : ((p : ℝ) ^ (3 : ℝ)) ≤ (N : ℝ) := by
          have : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hp3_le
          simpa [Real.rpow_natCast] using this
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_mul hp0, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      simp only [P3, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_p.two_le, hp_le_M⟩, hp_p⟩
  refine le_trans hgroup ?_
  have heach : ∀ p ∈ P3,
      ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    intro p hp
    simp only [P3, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p N := by
      have hinj : (S.filter (fun n => n.minFac = p)).card ≤ (Finset.Icc 1 (Nat.log p N)).card := by
        refine Finset.card_le_card_of_injOn (fun n => Nat.log p n) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨⟨_, hnN⟩, _, _, hpp⟩, hmf⟩
          obtain ⟨q, r, hq_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
          have hqp : q = p := by
            rw [minFac_prime_pow hq_p hr_pos] at hmf; exact hmf
          subst hqp
          rw [Nat.log_pow hp.2.one_lt r]
          exact ⟨hr_pos, Nat.le_log_of_pow_le hp.2.one_lt hnN⟩
        · intro n1 hn1 n2 hn2 hEq
          simp only [Finset.mem_coe, Finset.mem_filter, S] at hn1 hn2
          obtain ⟨q1, r1, hq1, hr1, rfl⟩ := (isPrimePow_nat_iff _).mp hn1.1.2.2.2
          obtain ⟨q2, r2, hq2, hr2, rfl⟩ := (isPrimePow_nat_iff _).mp hn2.1.2.2.2
          have h1 : q1 = p := by rw [minFac_prime_pow hq1 hr1] at hn1; exact hn1.2
          have h2 : q2 = p := by rw [minFac_prime_pow hq2 hr2] at hn2; exact hn2.2
          subst h1; subst h2
          dsimp at hEq
          rw [Nat.log_pow hp.2.one_lt r1, Nat.log_pow hp.2.one_lt r2] at hEq
          rw [hEq]
      simpa using hinj
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have hlog_le : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have h1 : ((p : ℝ) ^ Nat.log p N) ≤ (N : ℝ) := by exact_mod_cast hpow
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    calc ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by gcongr
      _ ≤ Real.log (N : ℝ) := hlog_le
  calc ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ)
      ≤ ∑ _p ∈ P3, Real.log (N : ℝ) := Finset.sum_le_sum heach
    _ = (P3.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hP3_le : P3.card ≤ M := by
          have : P3.card ≤ (Finset.Icc 2 M).card := Finset.card_filter_le _ _
          simp only [Nat.card_Icc] at this; omega
        have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
        have hcardR : (P3.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          le_trans (by exact_mod_cast hP3_le) hM_le
        gcongr

-- ## 3. Gaussian-Mellin inverse transform and elementary tail bound

noncomputable def wGauss (lam y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * lam))) *
    ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))

lemma wGauss_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ wGauss lam y := by
  unfold wGauss
  have h1 : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h2 : 0 ≤ ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_nonneg measurableSet_Iic fun v _ => (Real.exp_pos _).le
  exact mul_nonneg h1 h2

lemma wGauss_le_one {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : wGauss lam y ≤ 1 := by
  unfold wGauss
  have hint : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using integrable_exp_neg_mul_sq hb
  have hle : ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) ≤
      ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)
  have htot : ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) = 2 * Real.sqrt (Real.pi * lam) := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have hg := integral_gaussian (1 / (4 * lam))
    have heq : (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) =
        (fun v : ℝ => Real.exp (-(1 / (4 * lam)) * v ^ 2)) := by
      ext v; congr 1; ring
    rw [heq, hg]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show Real.pi / (1 / (4 * lam)) = 4 * (Real.pi * lam) by field_simp,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hpos : 0 < 2 * Real.sqrt (Real.pi * lam) := by positivity
  calc (1 / (2 * Real.sqrt (Real.pi * lam))) * ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))
      ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) * (2 * Real.sqrt (Real.pi * lam)) := by
        rw [← htot]; gcongr
    _ = 1 := by field_simp

lemma integral_exp_neg_sq_Ici_le {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) := by
  have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa using h.integrableOn
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
        ((y / z) * Real.exp (-(y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).fun_neg
    have h2 := ((h1.exp).fun_neg).div_const (2 * z)
    have heq : -(Real.exp (-(y ^ 2)) * -(2 * y)) / (2 * z) = (y / z) * Real.exp (-(y ^ 2)) := by
      field_simp [hz.ne']
    rwa [heq] at h2
  have htend : Filter.Tendsto (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      exact Filter.tendsto_pow_atTop (by norm_num)
    simpa using (h0.neg).div_const (2 * z)
  have hint2_oi : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ioi z) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv z).continuousAt.continuousWithinAt
      (fun y _ => hderiv y)
      (fun y hy => by
        have hy0 : 0 ≤ y := le_trans hz.le (Set.Ioi_subset_Ici_self hy)
        positivity)
      htend
  have hint2 : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hle : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤
      ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ici fun y hy => ?_
    have hyz : 1 ≤ y / z := (one_le_div hz).mpr hy
    have he : 0 ≤ Real.exp (-(y ^ 2)) := (Real.exp_pos _).le
    nlinarith
  have heval : ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) = Real.exp (-(z ^ 2)) / (2 * z) := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hderiv y) hint2_oi htend]
    ring
  linarith

lemma wGauss_mellin_eq {lam c a : ℝ} (hlam : 0 < lam) (hc : 0 < c) (ha : 0 < a) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      (wGauss lam (Real.log a) : ℂ) := by
  have hinv : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I)⁻¹ =
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s, hc]
    have hs_ne : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re
    have hd : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
          (Complex.exp (-(r : ℂ) * s)) r := by
      intro r
      have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ) * s) (-s) r := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).fun_neg.mul_const s)
      have h2 := ((h1.cexp).fun_neg).div_const s
      have heq : -(Complex.exp (-(r : ℂ) * s) * -s) / s = Complex.exp (-(r : ℂ) * s) := by
        field_simp [hs_ne]
      rwa [heq] at h2
    have hint : IntegrableOn (fun r : ℝ => Complex.exp (-(r : ℂ) * s)) (Set.Ioi (0 : ℝ)) volume := by
      have hnorm : ∀ r : ℝ, ‖Complex.exp (-(r : ℂ) * s)‖ = Real.exp (-c * r) := by
        intro r; rw [Complex.norm_exp]; congr 1; simp [s]; ring
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0) ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by continuity))
      · exact Filter.Eventually.of_forall fun r => le_of_eq (hnorm r)
    have htend : Filter.Tendsto (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun u : ℝ => Complex.exp (-(u : ℂ) * s)) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun u : ℝ => ‖Complex.exp (-(u : ℂ) * s)‖) = fun u => Real.exp (-c * u) := by
          ext u; rw [Complex.norm_exp]; congr 1; simp [s]; ring
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      simpa using (h0.neg).div_const s
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hint htend]
    simp [div_eq_mul_inv]
  -- Rewrite integrand as an integral over r ∈ Ioi 0 and swap via Fubini
  set F : ℝ → ℝ → ℂ := fun t r =>
    Complex.exp ((((Real.log a - r : ℝ) : ℂ)) * ((c : ℂ) + (t : ℂ) * I) +
      (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2)
  have hrewrite : ∀ t : ℝ,
      ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), F t r := by
    intro t
    have ha_cpow : (a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        Complex.exp ((Real.log a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
        mul_comm]
    rw [div_eq_mul_inv, hinv t, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [ha_cpow, ← Complex.exp_add, ← Complex.exp_add]
    dsimp [F]; congr 1; push_cast; ring
  simp_rw [hrewrite]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hnorm : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ =
        Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2) * Real.exp (-c * p.2) := by
      intro ⟨t, r⟩
      dsimp [Function.uncurry, F]
      rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      ring
    have hbound_int : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2)) *
          Real.exp (-c * p.2)) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      ((integrable_exp_neg_mul_sq hlam).const_mul _).mul_prod
        (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0)
    refine hbound_int.mono' (Continuous.aestronglyMeasurable (by
      change Continuous fun p : ℝ × ℝ => F p.1 p.2
      dsimp [F]; continuity)) ?_
    exact Filter.Eventually.of_forall fun p => le_of_eq (hnorm p)
  rw [MeasureTheory.integral_integral_swap hF_int]
  -- Evaluate inner t-integral via fourierIntegral_gaussian!
  have hinner : ∀ r : ℝ,
      ∫ t : ℝ, F t r =
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    intro r
    set v : ℝ := Real.log a - r
    have hsplit : ∀ t : ℝ, F t r =
        Complex.exp (((v * c + lam * c ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (I * ((v + 2 * lam * c : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      dsimp [F]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      change (v : ℂ) * ((c : ℂ) + (t : ℂ) * I) + (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2 = _
      push_cast; ring_nf; simp [I_sq]; ring
    simp_rw [hsplit]
    rw [integral_const_mul, fourierIntegral_gaussian (by simpa using hlam)]
    have hpi_sqrt : ((Real.pi : ℂ) / (lam : ℂ)) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt (Real.pi / lam) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hpi_sqrt, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have hexp_eq : -((v + 2 * lam * c : ℝ) : ℂ) ^ 2 / (4 * (lam : ℂ)) +
        ((v * c + lam * c ^ 2 : ℝ) : ℂ) = ((-(v ^ 2) / (4 * lam) : ℝ) : ℂ) := by
      push_cast; field_simp [hlam.ne']; ring
    rw [hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  simp_rw [hinner]
  have hofReal : ∫ r in Set.Ioi (0 : ℝ),
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) =
      ((∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hofReal]
  -- Substitute v = log a - r on r ∈ Ioi 0 → v ∈ Iio (log a)
  have hsub : ∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) =
      Real.sqrt (Real.pi / lam) * ∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) := by
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
    have hind : (fun r : ℝ => (Set.Ioi (0 : ℝ)).indicator
        (fun x => Real.exp (-((Real.log a - x) ^ 2) / (4 * lam))) r) =
      (fun r : ℝ => (Set.Iio (Real.log a)).indicator
        (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (Real.log a - r)) := by
      ext r
      by_cases hr : 0 < r
      · have h2 : Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr), Set.indicator_of_mem (Set.mem_Iio.mpr h2)]
      · have h2 : ¬ Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hr), Set.indicator_of_notMem (mt Set.mem_Iio.mp h2)]
    rw [hind, MeasureTheory.integral_sub_left_eq_self]
  rw [hsub]
  unfold wGauss
  push_cast
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / lam) / (2 * Real.pi) =
      1 / (2 * Real.sqrt (Real.pi * lam)) := by
    rw [Real.sqrt_div hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hpi_pos.ne', hs1, hs2]
    nlinarith [h1]
  have hsqrtC : ((Real.sqrt (Real.pi / lam) / (2 * Real.pi) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt (Real.pi * lam)) : ℝ) : ℂ) := by rw [hsqrt]
  push_cast at hsqrtC
  calc (1 / (2 * (Real.pi : ℂ))) *
        ((Real.sqrt (Real.pi / lam) : ℂ) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ))
      = ((Real.sqrt (Real.pi / lam) : ℂ) / (2 * (Real.pi : ℂ))) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hsqrtC]

lemma wGauss_eq_Ici {lam y : ℝ} :
    wGauss lam y = (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ∫ s in Set.Ici (-y), Real.exp (-(s ^ 2) / (4 * lam)) := by
  unfold wGauss
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Ici]
  have hind : (fun s : ℝ => (Set.Ici (-y)).indicator (fun u => Real.exp (-(u ^ 2) / (4 * lam))) s) =
      (fun s : ℝ => (Set.Iic y).indicator (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (0 - s)) := by
    ext s
    by_cases hs : -y ≤ s
    · have h2 : 0 - s ≤ y := by linarith
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), Set.indicator_of_mem (Set.mem_Iic.mpr h2)]
      ring_nf
    · have h2 : ¬ 0 - s ≤ y := by linarith
      rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), Set.indicator_of_notMem (mt Set.mem_Iic.mp h2)]
  rw [hind, MeasureTheory.integral_sub_left_eq_self]

lemma sum_vonMangoldt_wGauss_tail_le {lam α x : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x)
    (hz : 0 < (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)) :
    let u := α * x
    let z := (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)
    ∀ M : ℕ, ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) ≤
      (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) / z := by
  intro u z M
  have hu_pos : 0 < u := by positivity
  set s0 : ℝ := Real.log (1 / α)
  have hs0_eq : s0 = Real.log (x / u) := by
    dsimp [s0, u]; congr 1; field_simp [hx, hα0.ne']
  have hterm : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) =
      (1 / (2 * Real.sqrt (Real.pi * lam))) *
        ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by linarith) hn.2
    rw [wGauss_eq_Ici]
    have hneg_log : -Real.log (u / (n : ℝ)) = Real.log ((n : ℝ) / u) := by
      rw [Real.log_div hu_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hu_pos.ne']; ring
    rw [hneg_log]
    have hle_s0 : s0 ≤ Real.log ((n : ℝ) / u) := by
      rw [hs0_eq]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn.2.le hu_pos.le)
    have hsplit : ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) =
        ArithmeticFunction.vonMangoldt n *
          ∫ s in Set.Ici (Real.log ((n : ℝ) / u)), Real.exp (-(s ^ 2) / (4 * lam)) := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      congr 1; ext s
      by_cases hs : Real.log ((n : ℝ) / u) ≤ s
      · have hs1 : s0 ≤ s := le_trans hle_s0 hs
        have hns : (n : ℝ) ≤ u * Real.exp s := by
          have := Real.exp_le_exp.mpr hs
          rw [Real.exp_log (by positivity), div_le_iff₀ hu_pos] at this
          linarith
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1), Set.indicator_of_mem (Set.mem_Ici.mpr hs),
          if_pos hns]
      · by_cases hs1 : s0 ≤ s
        · have hns : ¬ (n : ℝ) ≤ u * Real.exp s := by
            intro hle
            apply hs
            rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hu_pos]
            linarith
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), if_neg hns, zero_mul]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs)]
    rw [hsplit]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h := integrable_exp_neg_mul_sq hb
    have heq : (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) =
        (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * s ^ 2)) := by ext s; congr 1; ring
    rw [heq]; exact h.integrableOn
  have hint_n : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      IntegrableOn (fun s : ℝ =>
        (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
          Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    intro n _
    refine (hint_g.const_mul (ArithmeticFunction.vonMangoldt n)).mono' ?_ ?_
    · have hm1 : Measurable fun s : ℝ => (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) :=
        Measurable.ite (measurableSet_le measurable_const (measurable_const.mul Real.measurable_exp))
          measurable_const measurable_const
      exact (hm1.mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
      split_ifs <;> simp [abs_of_nonneg, mul_nonneg, hvm, he]
  rw [← integral_finsetSum _ hint_n]
  have hint_rhs : IntegrableOn (fun s : ℝ =>
      (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hshift : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
      ext s
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hshift]
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h1 : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hb).comp_sub_right (2 * lam)
    exact (h1.const_mul _).integrableOn
  have hmono_int : ∫ s in Set.Ici s0,
        ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) ≤
      ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) := by
    refine setIntegral_mono_on (integrable_finsetSum _ hint_n) hint_rhs measurableSet_Ici fun s _ => ?_
    rw [← Finset.sum_mul]
    have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
    gcongr
    have hsum_le_psi : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) ≤
        psi ⌊u * Real.exp s⌋₊ := by
      rw [← Finset.sum_filter]
      unfold psi
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      simp only [Finset.mem_filter] at hn
      simp only [Finset.mem_Icc]
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hn.1.2
        exact_mod_cast this.le
      exact ⟨hn1, Nat.le_floor hn.2⟩
    have hcheb := psi_le_cheb ⌊u * Real.exp s⌋₊
    have hfl : (⌊u * Real.exp s⌋₊ : ℝ) ≤ u * Real.exp s := Nat.floor_le (by positivity)
    have hlog2_nn : 0 ≤ 2 * Real.log 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
    nlinarith
  have hconst_nn : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmono_int hconst_nn
  refine le_trans h1 ?_
  have hshift_eq : ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) =
      (2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam) *
        ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
    have hrew : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
      ext s
      have hs2 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
        rw [mul_pow, Real.sq_sqrt hlam.le]; ring
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        rw [div_pow, hs2]; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hrew, integral_const_mul]
    have hsc : ∫ s in Set.Ici s0, Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) =
        (2 * Real.sqrt lam) * ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
      set a : ℝ := (2 * Real.sqrt lam)⁻¹
      have ha_pos : 0 < a := by positivity
      rw [← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      have hind : (fun s : ℝ => (Set.Ici s0).indicator
            (fun r => Real.exp (-(((r - 2 * lam) / (2 * Real.sqrt lam)) ^ 2))) s) =
          (fun s : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2)))
            (a * (s - 2 * lam))) := by
        ext s
        have hlin : a * (s - 2 * lam) = (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [a]; ring
        rw [hlin]
        have hiff : s0 ≤ s ↔ z ≤ (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [z, s0]
          have hpos2 : 0 < 2 * Real.sqrt lam := by positivity
          rw [div_le_div_iff_of_pos_right hpos2]; constructor <;> intro h <;> linarith
        by_cases hs : s0 ≤ s
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs),
            Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.mp hs))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp (mt hiff.mpr hs))]
      rw [hind,
        MeasureTheory.integral_sub_right_eq_self
          (fun r : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) (a * r)) (2 * lam),
        Measure.integral_comp_mul_left (g := fun y => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) y) a]
      simp [a, smul_eq_mul]
    rw [hsc]; ring
  rw [hshift_eq, ← mul_assoc]
  have htail : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) :=
    integral_exp_neg_sq_Ici_le hz
  have hfac_nn : 0 ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ((2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam)) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have h2 := mul_le_mul_of_nonneg_left htail hfac_nn
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hs1, hs2, hz_ne]

end B5Step4A


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4C

-- ## 1. Rectangle boundary integrals and Cauchy pole formula

noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
  I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im] using hf)
  simpa [rectIntegral, Complex.add_re, Complex.add_im, smul_eq_mul] using h

lemma rectIntegral_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_split_x {f : ℂ → ℂ} {a m b c d : ℝ}
    (hfc : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a m)
    (hfc2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume m b)
    (hfd : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a m)
    (hfd2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume m b) :
    rectIntegral f a b c d = rectIntegral f a m c d + rectIntegral f m b c d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfc hfc2,
      ← intervalIntegral.integral_add_adjacent_intervals hfd hfd2]
  ring

lemma rectIntegral_split_y {f : ℂ → ℂ} {a b c m d : ℝ}
    (hfb : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c m)
    (hfb2 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume m d)
    (hfa : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c m)
    (hfa2 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume m d) :
    rectIntegral f a b c d = rectIntegral f a b c m + rectIntegral f a b m d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfb hfb2,
      ← intervalIntegral.integral_add_adjacent_intervals hfa hfa2]
  ring

lemma rectIntegral_shift_inv (z0 : ℂ) (ε : ℝ) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im - ε) (z0.im + ε) =
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε := by
  unfold rectIntegral
  have h1 : ∀ y : ℝ, ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.re
    rw [show -ε + z0.re = z0.re - ε by ring, show ε + z0.re = z0.re + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h2 : ∀ x : ℝ, ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, ((x : ℂ) + (v : ℂ) * I)⁻¹ := by
    intro x
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.im
    rw [show -ε + z0.im = z0.im - ε by ring, show ε + z0.im = z0.im + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h1b : ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im - ε : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h1 (-ε)
  have h2l : ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re - ε : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, (((-ε : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h2 (-ε)
  rw [h1b, h1 ε, h2 ε, h2l]

lemma rectIntegral_inv_square {ε : ℝ} (hε : 0 < ε) :
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  have hcont_h : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun x : ℝ => (((x : ℂ) + (s : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs x _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.im h0; simp at this; exact hs this
  have hcont_v : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun y : ℝ => (((s : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs y _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.re h0; simp at this; exact hs this
  have hhoriz : (∫ x in (-ε)..ε, (((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹)) -
      (∫ x in (-ε)..ε, (((x : ℂ) + (ε : ℂ) * I)⁻¹)) =
      2 * I * ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_h (-ε) (by linarith)).intervalIntegrable
      (hcont_h ε hε.ne').intervalIntegrable, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have h1 : (x : ℂ) - (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (x : ℂ) + (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h3 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : (x : ℂ) + ((-ε : ℝ) : ℂ) * I = (x : ℂ) - (ε : ℂ) * I := by push_cast; ring
    have hprod : ((x : ℂ) - (ε : ℂ) * I) * ((x : ℂ) + (ε : ℂ) * I) = (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      linear_combination -(ε : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have hvert : I * (∫ y in (-ε)..ε, (((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
      I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ∫ y in (-ε)..ε, ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_v ε hε.ne').intervalIntegrable
      (hcont_v (-ε) (by linarith)).intervalIntegrable, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hpos : 0 < y ^ 2 + ε ^ 2 := by positivity
    have h1 : (ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : -(ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h3 : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((y ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : ((-ε : ℝ) : ℂ) + (y : ℂ) * I = -(ε : ℂ) + (y : ℂ) * I := by push_cast; ring
    have hprod : ((ε : ℂ) + (y : ℂ) * I) * (-(ε : ℂ) + (y : ℂ) * I) = -((y : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
      linear_combination (y : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have harctan : ∫ x in (-ε)..ε, (ε / (x ^ 2 + ε ^ 2)) = Real.pi / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-ε) ε,
        HasDerivAt (fun u : ℝ => Real.arctan (u / ε)) (ε / (x ^ 2 + ε ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) x := by
        simpa using (hasDerivAt_id x).div_const ε
      have h2 := (Real.hasDerivAt_arctan (x / ε)).comp x h1
      have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
      have heq : 1 / (1 + (x / ε) ^ 2) * (1 / ε) = ε / (x ^ 2 + ε ^ 2) := by
        field_simp [hε.ne', hpos.ne']; ring
      rwa [heq] at h2
    have hc : ContinuousOn (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) (Set.uIcc (-ε) ε) := by
      intro x _
      exact (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    rw [div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hofReal : ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, harctan]
  calc (((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)
      = ((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          (I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)) := by ring
    _ = 2 * I * ((Real.pi / 2 : ℝ) : ℂ) + 2 * I * ((Real.pi / 2 : ℝ) : ℂ) := by
        rw [hhoriz, hvert, hofReal]
    _ = 2 * (Real.pi : ℂ) * I := by push_cast; ring

lemma rectIntegral_inv_sub {a b c d : ℝ} {z0 : ℂ}
    (hx1 : a < z0.re) (hx2 : z0.re < b) (hy1 : c < z0.im) (hy2 : z0.im < d) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨ε, hε, hxL, hxR, hyB, hyT⟩ :
      ∃ ε : ℝ, 0 < ε ∧ a < z0.re - ε ∧ z0.re + ε < b ∧ c < z0.im - ε ∧ z0.im + ε < d := by
    refine ⟨min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 0 < min (z0.re - a) (b - z0.re) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min (z0.im - c) (d - z0.im) := lt_min (by linarith) (by linarith)
      have h3 := lt_min h1 h2; linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.re - a :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ b - z0.re :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.im - c :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ d - z0.im :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  have hdiff_avoid : ∀ x1 x2 y1 y2 : ℝ, z0 ∉ Set.uIcc x1 x2 ×ℂ Set.uIcc y1 y2 →
      rectIntegral (fun z : ℂ => (z - z0)⁻¹) x1 x2 y1 y2 = 0 := by
    intro x1 x2 y1 y2 hnot
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    have hne : z - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hnot (h ▸ hz))
    exact ((differentiableAt_id.sub (differentiableAt_const z0)).inv hne).differentiableWithinAt
  have hint_h : ∀ y : ℝ, y ≠ z0.im → ∀ x1 x2 : ℝ,
      IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume x1 x2 := by
    intro y hy x1 x2
    refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.im h0; simp at this; exact hy (by linarith)
  have hint_v : ∀ x : ℝ, x ≠ z0.re → ∀ y1 y2 : ℝ,
      IntervalIntegrable (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume y1 y2 := by
    intro x hx y1 y2
    refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.re h0; simp at this; exact hx (by linarith)
  have hleft : rectIntegral (fun z : ℂ => (z - z0)⁻¹) a (z0.re - ε) c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxL.le] at hre; linarith [hre.2])
  have hright : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re + ε) b c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxR.le] at hre; linarith [hre.1])
  have hbot : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) c (z0.im - ε) = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyB.le] at him; linarith [him.2])
  have htop : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im + ε) d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyT.le] at him; linarith [him.1])
  have hs1 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := a) (m := z0.re - ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs2 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (m := z0.re + ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs3 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := c) (m := z0.im - ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  have hs4 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := z0.im - ε) (m := z0.im + ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  rw [hs1, hleft, zero_add, hs2, hright, add_zero, hs3, hbot, zero_add, hs4, htop, add_zero,
      rectIntegral_shift_inv z0 ε, rectIntegral_inv_square hε]

-- ## 2. Zero-factoring and Argument Principle for rectangles

lemma factor_zero_dslope {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z0 : ℂ} (hz0 : z0 ∈ U) (hnot : ¬ ∀ᶠ z in nhds z0, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g U ∧ g z0 ≠ 0 ∧
      ∀ z ∈ U, f z = (z - z0) ^ m * g z := by
  have hind : ∀ (k : ℕ) (F : ℂ → ℂ), DifferentiableOn ℂ F U →
      (∀ j < k, iteratedDeriv j F z0 = 0) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
        (∀ z ∈ U, F z = (z - z0) ^ k * G z) ∧
        iteratedDeriv k F z0 = (k.factorial : ℂ) * G z0 := by
    intro k
    induction k with
    | zero =>
      intro F hF _
      exact ⟨F, hF, fun z _ => by simp, by simp⟩
    | succ k ih =>
      intro F hF hzero
      have hFz0 : F z0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
      set F1 := dslope F z0
      have hF1_diff : DifferentiableOn ℂ F1 U := (differentiableOn_dslope (hU.mem_nhds hz0)).mpr hF
      have hF_eq : ∀ z, F z = (z - z0) * F1 z := fun z => by
        have := sub_smul_dslope F z0 z
        simp only [smul_eq_mul, hFz0, sub_zero] at this
        exact this.symm
      have hleib : ∀ j : ℕ, iteratedDeriv (j + 1) F z0 = ((j + 1 : ℕ) : ℂ) * iteratedDeriv j F1 z0 := by
        intro j
        have hF_fun : F = (fun z : ℂ => z - z0) * F1 := funext hF_eq
        rw [hF_fun]
        have han1 : AnalyticAt ℂ (fun z : ℂ => z - z0) z0 :=
          (differentiable_id.sub (differentiable_const z0)).analyticAt z0
        have han2 : AnalyticAt ℂ F1 z0 := (hF1_diff.analyticOnNhd hU) z0 hz0
        rw [iteratedDeriv_mul (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top)]
        have hlin_d : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => z - z0) z0 = if i = 1 then 1 else 0 := by
          intro i
          cases i with
          | zero => simp
          | succ i =>
            cases i with
            | zero =>
              simp only [iteratedDeriv_succ, iteratedDeriv_zero, ite_true]
              exact ((hasDerivAt_id z0).sub_const z0).deriv
            | succ i =>
              rw [if_neg (by omega)]
              have hd1 : deriv (fun z : ℂ => z - z0) = fun _ => (1 : ℂ) := by
                ext z; exact ((hasDerivAt_id z).sub_const z0).deriv
              rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
              exact iteratedDeriv_const_zero
        rw [Finset.sum_eq_single 1]
        · simp [hlin_d 1]
        · intro i _ hi; simp [hlin_d i, hi]
        · intro h1; exfalso; apply h1; simp
      have hF1_zero : ∀ j < k, iteratedDeriv j F1 z0 = 0 := by
        intro j hj
        have h1 := hzero (j + 1) (by omega)
        rw [hleib j] at h1
        exact mul_left_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℂ) ≠ 0)
          (by simpa using h1)
      obtain ⟨G, hG_diff, hG_eq, hG_id⟩ := ih F1 hF1_diff hF1_zero
      refine ⟨G, hG_diff, fun z hz => ?_, ?_⟩
      · rw [hF_eq z, hG_eq z hz, pow_succ']; ring
      · rw [hleib k, hG_id, Nat.factorial_succ]; push_cast; ring
  have hex_deriv : ∃ n : ℕ, iteratedDeriv n f z0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have han : AnalyticAt ℂ f z0 := (hf.analyticOnNhd hU) z0 hz0
    obtain ⟨p, r, hr⟩ := han
    have hcoeff : ∀ n : ℕ, p n (fun _ => 1) = 0 := by
      by_contra hne
      push Not at hne
      classical
      set m := Nat.find hne
      have hm_ne : p m (fun _ => 1) ≠ 0 := Nat.find_spec hne
      have hm_lt : ∀ j < m, p j (fun _ => 1) = 0 := fun j hj => by
        by_contra h; exact Nat.find_min hne hj h
      obtain ⟨G, hG_diff, hG_eq, _⟩ := hind (m + 1) f hf (fun j _ => hall j)
      -- Pick ρ > 0 with ρ < r and ball z0 ρ ⊆ U
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU z0 hz0
      obtain ⟨ρ, hρ_pos, hρ_lt_r, hρ_le_δ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (ENNReal.ofReal ρ) < r ∧ ρ ≤ δ := by
        rcases eq_or_ne r ⊤ with rfl | hrtop
        · exact ⟨δ / 2, by linarith, ENNReal.ofReal_lt_top, by linarith⟩
        · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.r_pos.ne' hrtop
          set ρ0 : ℝ := min (r.toReal / 2) (δ / 2)
          refine ⟨ρ0, lt_min (by linarith) (by linarith), ?_, le_trans (min_le_right _ _) (by linarith)⟩
          have h1 : ρ0 < r.toReal := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          rw [← ENNReal.ofReal_toReal hrtop]
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr h1
      -- Pick ρ2 = ρ/2 < ρ; since series converges at z0 + ρ, terms are bounded at ρ, hence summable at ρ/2!
      set ρ2 : ℝ := ρ / 2
      have hρ2_pos : 0 < ρ2 := by dsimp [ρ2]; linarith
      have hρ2_lt_ρ : ρ2 < ρ := by dsimp [ρ2]; linarith
      have hρ2_lt_r : ENNReal.ofReal ρ2 < r :=
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ2_lt_ρ) hρ_lt_r
      have hρ2_le_δ : ρ2 ≤ δ := by linarith
      have hsumm_ρ2 : Summable (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ2 ^ n) := by
        have hmem_ρ : z0 + (ρ : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simpa [abs_of_pos hρ_pos] using hρ_lt_r
        have hsum_ρ := (hr.hasSum_sub hmem_ρ).summable
        have ht0 : Filter.Tendsto (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ ^ n) Filter.atTop (nhds 0) := by
          have h := hsum_ρ.tendsto_cofinite_zero.norm
          rw [Nat.cofinite_eq_atTop, norm_zero] at h
          refine h.congr fun n => ?_
          have h1 : (fun _ : Fin n => z0 + (ρ : ℂ) - z0) = fun _ : Fin n => (ρ : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, abs_of_pos hρ_pos, mul_comm]
        obtain ⟨B, hB⟩ := (ht0.bddAbove_range)
        have hgeom : Summable (fun n : ℕ => max B 1 * ((1 / 2 : ℝ) ^ n)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine hgeom.of_nonneg_of_le (fun n => by positivity) fun n => ?_
        have hBn : ‖p n (fun _ => 1)‖ * ρ ^ n ≤ max B 1 :=
          le_trans (hB ⟨n, rfl⟩) (le_max_left B 1)
        have hpow : ρ2 ^ n = ρ ^ n * (1 / 2 : ℝ) ^ n := by
          dsimp [ρ2]; rw [div_eq_mul_inv, mul_pow]; norm_num
        rw [hpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hBn (by positivity)
      set C : ℝ := ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k
      have hG_cont : ContinuousAt G z0 := (hG_diff.continuousOn.continuousAt (hU.mem_nhds hz0))
      have hlim_G : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun t : ℝ => G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G z0)) := by
          have hc : Filter.Tendsto (fun t : ℝ => z0 + (t : ℂ)) (nhds 0) (nhds z0) := by
            have h := (show Continuous (fun t : ℝ => z0 + (t : ℂ)) by fun_prop).continuousAt (x := (0 : ℝ))
            simpa using h.tendsto
          exact (hG_cont.tendsto.comp hc).mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have hlim_P : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (p m (fun _ => 1))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hbound_small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < ρ2 ∧ t * C < ε := by
          have h1 : Set.Ioo (0 : ℝ) (min ρ2 (ε / (C + 1))) ∈ nhdsWithin 0 (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (lt_min hρ2_pos (by
              have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
              positivity))
          filter_upwards [h1] with t ht
          have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
          have htρ : t < ρ2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have htε : t < ε / (C + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
          have htC : t * C < ε := by
            have hlt : t * (C + 1) < ε := (lt_div_iff₀ (by linarith)).mp htε
            nlinarith [ht.1]
          exact ⟨ht.1, htρ, htC⟩
        filter_upwards [hbound_small] with t ⟨ht0, htρ, htC⟩
        have hzU : z0 + (t : ℂ) ∈ U := hδU (by
          rw [Metric.mem_ball, Complex.dist_eq]; simp [abs_of_pos ht0]; linarith)
        have hzeb : z0 + (t : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ2_pos).mpr htρ) hρ2_lt_r
        have hsum_f := hr.hasSum_sub hzeb
        have hterm_eq : ∀ n : ℕ, p n (fun _ => z0 + (t : ℂ) - z0) = p n (fun _ => 1) * (t : ℂ) ^ n := fun n => by
          have h1 : (fun _ : Fin n => z0 + (t : ℂ) - z0) = fun _ : Fin n => (t : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, mul_comm]
        simp_rw [hterm_eq] at hsum_f
        have hf_eq : f (z0 + (t : ℂ)) = (t : ℂ) ^ (m + 1) * G (z0 + (t : ℂ)) := by
          simpa using hG_eq (z0 + (t : ℂ)) hzU
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        have hdiv : (t : ℂ) * G (z0 + (t : ℂ)) =
            p m (fun _ => 1) + (t : ℂ) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
          have hshift := (hasSum_nat_add_iff' (m + 1)).mpr hsum_f
          have hfirst : ∑ i ∈ Finset.range (m + 1), p i (fun _ => 1) * (t : ℂ) ^ i =
              p m (fun _ => 1) * (t : ℂ) ^ m := by
            rw [Finset.sum_eq_single m]
            · intro i hi him
              have hlt : i < m := by simp only [Finset.mem_range] at hi; omega
              simp [hm_lt i hlt]
            · intro hm_not; exfalso; apply hm_not; simp
          rw [hfirst] at hshift
          have htsum_eq : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              f (z0 + (t : ℂ)) - p m (fun _ => 1) * (t : ℂ) ^ m := hshift.tsum_eq
          have hfac : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              (t : ℂ) ^ (m + 1) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [show k + (m + 1) = m + 1 + k by omega, pow_add]; ring
          rw [hfac, hf_eq] at htsum_eq
          have hm_ne_pow : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m ht_ne
          apply mul_right_cancel₀ hm_ne_pow
          rw [pow_succ] at htsum_eq
          linear_combination -htsum_eq
        rw [Complex.dist_eq, hdiv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have hsumm_k : Summable (fun k : ℕ => ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k) := by
          have h1 := (summable_nat_add_iff (m + 1)).mpr hsumm_ρ2
          have h2 : Summable (fun k : ℕ => ‖p (k + (m + 1)) (fun _ => 1)‖ * ρ2 ^ (k + (m + 1)) / ρ2 ^ (m + 1)) :=
            h1.div_const (ρ2 ^ (m + 1))
          refine h2.congr fun k => ?_
          rw [show k + (m + 1) = m + 1 + k by omega, pow_add]
          field_simp [(pow_pos hρ2_pos (m + 1)).ne']
        have htsum_le : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤ C := by
          have hle1 : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤
              ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ :=
            norm_tsum_le_tsum_norm (hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _))
          refine le_trans hle1 (Summable.tsum_le_tsum ?_ ?_ hsumm_k)
          · intro k
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
          · exact hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
        nlinarith [ht0]
      exact hm_ne (tendsto_nhds_unique hlim_P hlim_G)
    apply hnot
    filter_upwards [Metric.eball_mem_nhds z0 hr.r_pos] with z hz
    have hsum := hr.hasSum_sub hz
    have h0 : (fun n => p n (fun _ => z - z0)) = 0 := funext fun n => by
      have h1 : (fun _ : Fin n => (z - z0) • (1 : ℂ)) = (fun _ : Fin n => z - z0) := by ext _; simp
      rw [← h1, (p n).map_smul_univ]; simp [hcoeff n]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  classical
  set m := Nat.find hex_deriv
  have hzero_m : ∀ j < m, iteratedDeriv j f z0 = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex_deriv hj hne
  obtain ⟨g, hg_diff, hg_eq, hg_id⟩ := hind m f hf hzero_m
  have hgz0_ne : g z0 ≠ 0 := by
    intro hg0
    have hm_ne : iteratedDeriv m f z0 ≠ 0 := Nat.find_spec hex_deriv
    rw [hg_id, hg0, mul_zero] at hm_ne
    exact hm_ne rfl
  exact ⟨m, g, hg_diff, hgz0_ne, hg_eq⟩

theorem argument_principle_zero_free {U : Set ℂ} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbdry : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d,
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → f z ≠ 0)
    (hwind : (rectIntegral (fun z => deriv f z / f z) a b c d).im = 0) :
    ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, f z ≠ 0 := by
  set R : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hR_compact : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hnot_zero : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, f z = 0 := by
    intro z0 hz0 h0
    have heq := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      hU_conn hz0 h0
    have hcorner : ((a : ℂ) + (c : ℂ) * I) ∈ R := by
      simp [R, Complex.mem_reProdIm, hab.le, hcd.le]
    exact hbdry _ hcorner (Or.inl (by simp)) (heq (hsub hcorner))
  set Z : Set ℂ := {z ∈ R | f z = 0}
  have hZ_fin : Z.Finite := by
    by_contra hinf
    have hclosed : IsClosed Z :=
      (hf.continuousOn.mono hsub).preimage_isClosed_of_isClosed hR_compact.isClosed isClosed_singleton
    have hcomp : IsCompact Z := hR_compact.of_isClosed_subset hclosed (fun z hz => hz.1)
    obtain ⟨z0, hz0_mem, hz0_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hcomp Set.Subset.rfl
    rcases (han z0 (hsub hz0_mem.1)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact hnot_zero z0 (hsub hz0_mem.1) h0
    · rw [accPt_iff_frequently] at hz0_acc
      have hfreq : ∃ᶠ z in nhdsWithin z0 {z0}ᶜ, z ∈ Z :=
        frequently_nhdsWithin_iff.mpr (hz0_acc.mono fun y hy => ⟨hy.2, hy.1⟩)
      have hcontra := hfreq.and_eventually hne
      obtain ⟨z, hzZ, hzne⟩ := hcontra.exists
      exact hzne hzZ.2
  classical
  have hfactor : ∀ (S : Finset ℂ) (F : ℂ → ℂ),
      (∀ z ∈ S, z ∈ U) → DifferentiableOn ℂ F U →
      (∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F z = 0) →
      (∀ z ∈ S, F z = 0) →
      ∃ (m : ℂ → ℕ) (H : ℂ → ℂ),
        DifferentiableOn ℂ H U ∧
        (∀ z ∈ S, 1 ≤ m z) ∧
        (∀ z ∈ S, H z ≠ 0) ∧
        (∀ z ∈ U, F z = (∏ w ∈ S, (z - w) ^ m w) * H z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro F _ hF _ _
      exact ⟨fun _ => 0, F, hF, by simp, by simp, fun z _ => by simp⟩
    | @insert w S hw_not ih =>
      intro F hSU hF hF_nz hF_zero
      have hwU : w ∈ U := hSU w (Finset.mem_insert_self w S)
      obtain ⟨mw, F1, hF1_diff, hF1_w, hF_eq⟩ := factor_zero_dslope hU hF hwU (hF_nz w hwU)
      have hmw_ge1 : 1 ≤ mw := by
        by_contra h0
        have hmw0 : mw = 0 := by omega
        have := hF_eq w hwU
        rw [hmw0, pow_zero, one_mul, hF_zero w (Finset.mem_insert_self w S)] at this
        exact hF1_w this.symm
      have hF1_nz : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F1 z = 0 := by
        intro z0 hz0 h0
        apply hF_nz z0 hz0
        filter_upwards [h0, hU.mem_nhds hz0] with z hz hzU
        rw [hF_eq z hzU, hz, mul_zero]
      have hF1_zeroS : ∀ z ∈ S, F1 z = 0 := by
        intro z hz
        have hzw : z ≠ w := fun h => hw_not (h ▸ hz)
        have hzU : z ∈ U := hSU z (Finset.mem_insert_of_mem hz)
        have h1 := hF_eq z hzU
        rw [hF_zero z (Finset.mem_insert_of_mem hz)] at h1
        exact mul_left_cancel₀ (pow_ne_zero mw (sub_ne_zero.mpr hzw)) (by simpa using h1.symm)
      obtain ⟨mS, H, hH_diff, hmS_ge1, hH_neS, hF1_prod⟩ :=
        ih F1 (fun z hz => hSU z (Finset.mem_insert_of_mem hz)) hF1_diff hF1_nz hF1_zeroS
      have hH_w : H w ≠ 0 := by
        intro h0
        have := hF1_prod w hwU
        rw [h0, mul_zero] at this
        exact hF1_w this
      refine ⟨fun x => if x = w then mw else mS x, H, hH_diff, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [hmw_ge1]
        · have hzw : z ≠ w := fun h => hw_not (h ▸ hzS)
          simp [hzw, hmS_ge1 z hzS]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hH_w
        · exact hH_neS z hzS
      · intro z hzU
        rw [Finset.prod_insert hw_not]
        simp only [ite_true]
        have hprod : ∏ x ∈ S, (z - x) ^ (if x = w then mw else mS x) = ∏ x ∈ S, (z - x) ^ mS x := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxw : x ≠ w := fun h => hw_not (h ▸ hx)
          simp [hxw]
        rw [hprod, hF_eq z hzU, hF1_prod z hzU]; ring
  set ZS : Finset ℂ := hZ_fin.toFinset
  obtain ⟨m, H, hH_diff, hm_ge1, hH_neZ, hf_fac⟩ := hfactor ZS f
    (fun z hz => hsub (hZ_fin.mem_toFinset.mp hz).1) hf hnot_zero
    (fun z hz => (hZ_fin.mem_toFinset.mp hz).2)
  have hH_neR : ∀ z ∈ R, H z ≠ 0 := by
    intro z hzR hH0
    have hfz0 : f z = 0 := by rw [hf_fac z (hsub hzR), hH0, mul_zero]
    exact hH_neZ z (hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩) hH0
  have hlog_deriv : ∀ z ∈ R, (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) →
      deriv f z / f z = (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z := by
    intro z hzR hzb
    have hzU : z ∈ U := hsub hzR
    have hfz_ne : f z ≠ 0 := hbdry z hzR hzb
    have hHz_ne : H z ≠ 0 := hH_neR z hzR
    have hprod_ne : (∏ w ∈ ZS, (z - w) ^ m w) ≠ 0 := by
      intro h0; apply hfz_ne; rw [hf_fac z hzU, h0, zero_mul]
    have hzw_ne : ∀ w ∈ ZS, z - w ≠ 0 := fun w hw h0 => by
      have hzw : z = w := sub_eq_zero.mp h0
      rw [hzw] at hfz_ne
      exact hfz_ne (hZ_fin.mem_toFinset.mp hw).2
    have hderiv_prod : HasDerivAt (fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w)
        ((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) z := by
      have hd_each : ∀ w ∈ ZS, HasDerivAt (fun x : ℂ => (x - w) ^ m w)
          ((m w : ℂ) * (z - w) ^ (m w - 1)) z := fun w _ => by
        have h : HasDerivAt (fun x : ℂ => (x - w) ^ m w) ((m w : ℂ) * (z - w) ^ (m w - 1) * 1) z :=
          ((hasDerivAt_id z).sub_const w).fun_pow (m w)
        simpa only [mul_one] using h
      have hdp := HasDerivAt.finsetProd hd_each
      have hfun_eq : (∏ w ∈ ZS, fun x : ℂ => (x - w) ^ m w) = fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w := by
        ext x; simp [Finset.prod_apply]
      rw [hfun_eq] at hdp
      have hval : ∑ w ∈ ZS, (∏ u ∈ ZS.erase w, (z - u) ^ m u) • ((m w : ℂ) * (z - w) ^ (m w - 1)) =
          (∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hsplit : ∏ u ∈ ZS, (z - u) ^ m u = (z - w) ^ m w * ∏ u ∈ ZS.erase w, (z - u) ^ m u :=
          (Finset.mul_prod_erase ZS (fun u => (z - u) ^ m u) hw).symm
        rw [hsplit, smul_eq_mul]
        have hmw : 1 ≤ m w := hm_ge1 w hw
        have hne := hzw_ne w hw
        have hpow : (z - w) ^ m w * (z - w)⁻¹ = (z - w) ^ (m w - 1) := by
          conv_lhs => rw [show m w = (m w - 1) + 1 by omega, pow_succ]
          field_simp [hne]
        calc (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * (z - w) ^ (m w - 1))
            = (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * ((z - w) ^ m w * (z - w)⁻¹)) := by rw [hpow]
          _ = _ := by ring
      rwa [hval] at hdp
    have hHd : HasDerivAt H (deriv H z) z := (hH_diff.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
    have hfd : HasDerivAt f (((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) * H z +
        (∏ w ∈ ZS, (z - w) ^ m w) * deriv H z) z := by
      have hmul := hderiv_prod.mul hHd
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hzU] with x hx; exact hf_fac x hx)
    rw [hfd.deriv, hf_fac z hzU]
    field_simp [hprod_ne, hHz_ne]
  have hrect_eq : rectIntegral (fun z => deriv f z / f z) a b c d =
      rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d := by
    unfold rectIntegral
    have hcb : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inl (by simp))))
    have hct : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inr (by simp))))
    have hcr : ∀ y ∈ Set.uIcc c d,
        deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inr (Or.inl (by simp)))
    have hcl : ∀ y ∈ Set.uIcc c d,
        deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inl (by simp))
    rw [intervalIntegral.integral_congr hcb, intervalIntegral.integral_congr hct,
        intervalIntegral.integral_congr hcr, intervalIntegral.integral_congr hcl]
  have hH_zero : rectIntegral (fun z => deriv H z / H z) a b c d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz
    have hHd : DifferentiableOn ℂ (deriv H) U := hH_diff.deriv hU
    exact ((hHd.differentiableAt (hU.mem_nhds (hsub hz))).div
      (hH_diff.differentiableAt (hU.mem_nhds (hsub hz))) (hH_neR z hz)).differentiableWithinAt
  have hw_int : ∀ w ∈ ZS, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
    intro w hw
    have hwR := (hZ_fin.mem_toFinset.mp hw).1
    have hfw0 := (hZ_fin.mem_toFinset.mp hw).2
    have h1 := hwR.1; have h2 := hwR.2
    refine ⟨lt_of_le_of_ne h1.1 (fun h => hbdry w hwR (Or.inl h.symm) hfw0),
            lt_of_le_of_ne h1.2 (fun h => hbdry w hwR (Or.inr (Or.inl h)) hfw0),
            lt_of_le_of_ne h2.1 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inl h.symm))) hfw0),
            lt_of_le_of_ne h2.2 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inr h))) hfw0)⟩
  have hrect_sum : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
      2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ) := by
    have hH_cont : ContinuousOn (fun z => deriv H z / H z) (Set.uIcc a b ×ℂ Set.uIcc c d) := by
      refine ContinuousOn.div ?_ (hH_diff.continuousOn.mono ?_) ?_
      · exact ((hH_diff.deriv hU).continuousOn).mono (by rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le])
      · rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
      · intro z hz; rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz; exact hH_neR z hz
    have hhint : ∀ y : ℝ, (y = c ∨ y = d) →
        ∀ w ∈ ZS, IntervalIntegrable (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume a b := by
      intro y hy w hw
      obtain ⟨_, _, hc, hd⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    have hvint : ∀ x : ℝ, (x = a ∨ x = b) →
        ∀ w ∈ ZS, IntervalIntegrable (fun y : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
      intro x hx w hw
      obtain ⟨ha, hb, _, _⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.re h0; simp at this; rcases hx with rfl | rfl <;> linarith
    have hH_hb : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.left_mem_uIcc])).intervalIntegrable
    have hH_ht : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.right_mem_uIcc])).intervalIntegrable
    have hH_vr : IntervalIntegrable (fun y : ℝ => deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.right_mem_uIcc, hy])).intervalIntegrable
    have hH_vl : IntervalIntegrable (fun y : ℝ => deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.left_mem_uIcc, hy])).intervalIntegrable
    have hsplit_all : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
        (∑ w ∈ ZS, (m w : ℂ) * rectIntegral (fun z => (z - w)⁻¹) a b c d) +
          rectIntegral (fun z => deriv H z / H z) a b c d := by
      have hs_hb : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint c (Or.inl rfl) w hw)
      have hs_ht : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint d (Or.inr rfl) w hw)
      have hs_vr : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint b (Or.inr rfl) w hw)
      have hs_vl : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint a (Or.inl rfl) w hw)
      unfold rectIntegral
      rw [intervalIntegral.integral_add hs_hb hH_hb,
          intervalIntegral.integral_add hs_ht hH_ht,
          intervalIntegral.integral_add hs_vr hH_vr,
          intervalIntegral.integral_add hs_vl hH_vl,
          intervalIntegral.integral_finsetSum (fun w hw => hhint c (Or.inl rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hhint d (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint b (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint a (Or.inl rfl) w hw)]
      simp only [intervalIntegral.integral_const_mul]
      have hcomm : ∀ w ∈ ZS,
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          I * ((m w : ℂ) * ∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) -
          I * ((m w : ℂ) * ∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
          (m w : ℂ) * ((((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
            (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹)) +
            I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹)) -
            I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹)) := fun w _ => by ring
      rw [← Finset.sum_congr rfl hcomm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsplit_all, hH_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hw_int w hw
    rw [rectIntegral_inv_sub h1 h2 h3 h4]; ring
  rw [hrect_eq, hrect_sum] at hwind
  have him : (2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ)).im =
      2 * Real.pi * ((∑ w ∈ ZS, m w : ℕ) : ℝ) := by
    have hcast : (∑ w ∈ ZS, (m w : ℂ)) = (((∑ w ∈ ZS, m w : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    simp [Complex.mul_im, Complex.mul_re]
  rw [him] at hwind
  have hsum_zero : ∑ w ∈ ZS, m w = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hR0 : ((∑ w ∈ ZS, m w : ℕ) : ℝ) = 0 := by nlinarith
    exact_mod_cast hR0
  intro z hzR hfz0
  have hzZ : z ∈ ZS := hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩
  have hle : m z ≤ ∑ w ∈ ZS, m w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hzZ
  have hge := hm_ge1 z hzZ
  omega

-- ## 3. Eight-direction sector winding certification with conjugate symmetry
end B5Step4C




end B5Step4ASec

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H4]
  refine ⟨fun p m hp hp8 hm hpm => B5Proof.coeff_delta_pow_five_prime_mul_sq hp hp8 hm hpm,
    fun N => B5Step4A.psi_le_cheb N,
    fun N hN => B5Step4A.psi5_sub_theta5_le N hN,
    fun l c a hl hc ha => by simpa [B5Step4A.wGauss] using B5Step4A.wGauss_mellin_eq hl hc ha,
    fun l α x hl hα0 hα1 hx hz M => by
      simpa [B5Step4A.wGauss] using B5Step4A.sum_vonMangoldt_wGauss_tail_le hl hα0 hα1 hx hz M,
    fun a b c d z0 h1 h2 h3 h4 => by
      simpa [B5Step4C.rectIntegral] using B5Step4C.rectIntegral_inv_sub h1 h2 h3 h4⟩

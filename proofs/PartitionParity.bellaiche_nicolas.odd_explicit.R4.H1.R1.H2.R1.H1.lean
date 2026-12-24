import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H1`

Combines the mod-2 Jacobi triple product and Gaussian integer involution criterion
(`p * m ^ 2` lies in the support of `Δ^5` mod 2 whenever `p ≡ 5 (mod 8)` is prime, `m` is odd,
and `¬ p ∣ m`) with the finite certified checkpoint count `pi5(y) ≥ y / (5 log y)` on `[32, 200000]`.
-/


-- 
-- # Proof of PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2
-- 
-- Development file for `y / (5 * Real.log y) <= B_5(y)` on `32 <= y < 10^10`.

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


namespace B5Step3

private def P_small : ℕ :=
  46233484754766374300038180246820330303744283543533866322864401428061530345324711089724595078122199831458146520509196233667256289953263427975218730668258478978692633608205250393799

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

private lemma dvd_gcdFuel {fuel a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ gcdFuel fuel a b := by
  induction fuel generalizing a b with
  | zero => exact ha
  | succ f ih =>
    unfold gcdFuel
    split
    · exact ha
    · exact ih hb ((Nat.dvd_mod_iff hb).mpr ha)

private def isPrime5 (n : ℕ) : Bool :=
  if n < 449 then
    n == 5 || n == 13 || n == 17 || n == 19 ||
      (n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
       n % 13 != 0 && n % 17 != 0 && n % 19 != 0)
  else
    n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
      gcdFuel 28 P_small n == 1

private def checkPsmallDiv : ℕ → Bool
  | 0 => true
  | q + 1 =>
    let ok :=
      if q < 13 then true
      else if q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || q % 7 == 0 ||
              q % 11 == 0 || q % 13 == 0 || q % 17 == 0 || q % 19 == 0 then
        if q == 13 || q == 17 || q == 19 then P_small % q == 0 else true
      else P_small % q == 0
    ok && checkPsmallDiv q

private lemma checkPsmallDiv_ok : checkPsmallDiv 449 = true := by decide +kernel

private lemma checkPsmallDiv_sound {m q : ℕ} (hm : checkPsmallDiv m = true)
    (hq_lt : q < m) (hq_ge : 13 ≤ q) (hq : q.Prime) : q ∣ P_small := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold checkPsmallDiv at hm
    simp only [Bool.and_eq_true] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hlt | rfl
    · exact ih hm.2 hlt
    · have h1 := hm.1
      have hnot : ¬ q < 13 := by omega
      simp only [hnot, ite_false] at h1
      by_cases hsmall : q = 13 ∨ q = 17 ∨ q = 19
      · rcases hsmall with rfl | rfl | rfl <;>
          exact Nat.dvd_of_mod_eq_zero (by simpa using h1)
      · have hnd : ∀ d ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), q % d ≠ 0 := by
          intro d hd hmod
          have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
          have hd_gt : 1 < d := by fin_cases hd <;> omega
          rcases (Nat.dvd_prime hq).mp hdvd with h | h
          · omega
          · fin_cases hd <;> simp_all <;> omega
        have hcond : (q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || q % 7 == 0 ||
            q % 11 == 0 || q % 13 == 0 || q % 17 == 0 || q % 19 == 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨⟨⟨⟨⟨⟨⟨hnd 2 (by simp), hnd 3 (by simp)⟩, hnd 5 (by simp)⟩,
            hnd 7 (by simp)⟩, hnd 11 (by simp)⟩, hnd 13 (by simp)⟩,
            hnd 17 (by simp)⟩, hnd 19 (by simp)⟩
        rw [hcond] at h1
        exact Nat.dvd_of_mod_eq_zero (by simpa using h1)

private lemma isPrime5_sound {n : ℕ} (hn5 : n % 8 = 5) (hn_lt : n < 201601)
    (h : isPrime5 n = true) : n.Prime := by
  have hn_ge5 : 5 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  unfold isPrime5 at h
  by_cases hlt : n < 449
  · rw [if_pos hlt] at h
    by_cases hmem : n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 19
    · rcases hmem with rfl | rfl | rfl | rfl <;> decide
    · have hnd : n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0 ∧
          n % 13 ≠ 0 ∧ n % 17 ≠ 0 ∧ n % 19 ≠ 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
        rcases h with (((rfl | rfl) | rfl) | rfl) | h'
        · exact absurd (Or.inl rfl) hmem
        · exact absurd (Or.inr (Or.inl rfl)) hmem
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hmem
        · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hmem
        · exact ⟨h'.1.1.1.1.1.1, h'.1.1.1.1.1.2, h'.1.1.1.1.2, h'.1.1.1.2,
            h'.1.1.2, h'.1.2, h'.2⟩
      by_contra hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac ^ 2 ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_le : n.minFac ≤ 21 := by nlinarith
      have hmf_mod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
      have hmf_odd : n.minFac ≠ 2 := by
        intro h2; rw [h2] at hmf_mod; omega
      have hmf_cases : n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 ∨ n.minFac = 11 ∨
          n.minFac = 13 ∨ n.minFac = 17 ∨ n.minFac = 19 := by
        have h2 := hmf_p.two_le
        have : n.minFac < 22 := by omega
        interval_cases hq : n.minFac <;> omega
      rcases hmf_cases with hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hmf_mod <;> omega
  · rw [if_neg hlt] at h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h3, h5⟩, h7⟩, h11⟩, hgcd⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 449 := by nlinarith
    have hmf_mod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
    have hmf_ge13 : 13 ≤ n.minFac := by
      by_contra hlt13
      have : n.minFac < 13 := by omega
      interval_cases hq : n.minFac <;>
        first | omega | (revert hmf_p; decide)
    have hdvdP : n.minFac ∣ P_small := checkPsmallDiv_sound checkPsmallDiv_ok hmf_lt hmf_ge13 hmf_p
    have hdvd1 : n.minFac ∣ 1 := by
      rw [← hgcd]; exact dvd_gcdFuel hdvdP hmf_dvd
    have : n.minFac ≤ 1 := Nat.le_of_dvd (by omega) hdvd1
    have := hmf_p.two_le
    omega

private def pi5 (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card

private lemma card_isPrime5_le_pi5 {m N : ℕ} (hm : 8 * m ≤ N + 3) (hN : N < 201601) :
    ((Finset.range m).filter fun j => isPrime5 (8 * j + 5) = true).card ≤ pi5 N := by
  unfold pi5
  refine Finset.card_le_card_of_injOn (fun j => 8 * j + 5) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hlt : 8 * j + 5 < N + 1 := by omega
    refine ⟨hlt, isPrime5_sound (by omega) (by omega) hj.2, by omega⟩
  · intro a _ b _ h; dsimp at h; omega

private def checkCpsGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, cps => cps.isEmpty
  | fuel + 1, k, acc, cps =>
    let acc' := if isPrime5 (8 * k + 5) then acc + 1 else acc
    match cps with
    | [] => true
    | (k_lim, req) :: rest =>
      if k == k_lim then
        (req ≤ acc) && checkCpsGo fuel (k + 1) acc' rest
      else
        checkCpsGo fuel (k + 1) acc' cps

private lemma checkCpsGo_sound (fuel k acc : ℕ) (cps : List (ℕ × ℕ))
    (h : checkCpsGo fuel k acc cps = true)
    (hacc : acc = ((Finset.range k).filter fun j => isPrime5 (8 * j + 5) = true).card) :
    ∀ p ∈ cps, p.2 ≤ ((Finset.range p.1).filter fun j => isPrime5 (8 * j + 5) = true).card := by
  induction fuel generalizing k acc cps with
  | zero =>
    unfold checkCpsGo at h
    intro p hp
    cases cps with
    | nil => simp at hp
    | cons _ _ => simp at h
  | succ f ih =>
    unfold checkCpsGo at h
    have hacc' : (if isPrime5 (8 * k + 5) = true then acc + 1 else acc) =
        ((Finset.range (k + 1)).filter fun j => isPrime5 (8 * j + 5) = true).card := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (by simp), hacc]
      · exact hacc
    cases cps with
    | nil => intro p hp; simp at hp
    | cons hd tl =>
      rcases hd with ⟨k_lim, req⟩
      dsimp at h
      by_cases hk : k = k_lim
      · subst hk
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · dsimp; omega
        · exact ih (k + 1) _ tl h.2 hacc' p htl
      · have hne : (k == k_lim) = false := beq_false_of_ne hk
        simp only [hne, Bool.false_eq_true, ite_false] at h
        exact ih (k + 1) _ ((k_lim, req) :: tl) h hacc'

private def step3Cps : List (ℕ × ℕ) :=
  [ (4, 3), (8, 6), (19, 9), (31, 14), (53, 23), (95, 35), (155, 54), (257, 81),
    (409, 117), (621, 167), (930, 238), (1381, 343), (2080, 482), (3038, 680),
    (4448, 953), (6461, 1329), (9298, 1847), (13362, 2548), (18986, 3517) ]

private lemma step3Cps_ok : checkCpsGo 18987 0 0 step3Cps = true := by decide +kernel

private lemma step3Cps_le {k_lim req N : ℕ} (hmem : (k_lim, req) ∈ step3Cps)
    (hm : 8 * k_lim ≤ N + 3) (hN : N < 201601) : req ≤ pi5 N := by
  have h1 := checkCpsGo_sound 18987 0 0 step3Cps step3Cps_ok (by simp) (k_lim, req) hmem
  exact h1.trans (card_isPrime5_le_pi5 hm hN)

private lemma x_div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogy : 1 ≤ Real.log y := le_trans hlogx (Real.log_le_log hx0 hxy)
  have hd : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun u => u / Real.log u) ((Real.log t - 1) / (Real.log t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hlogt : 1 ≤ Real.log t := le_trans hlogx (Real.log_le_log hx0 ht.1)
    simpa [Pi.div_def, one_mul, mul_inv_cancel₀ ht0.ne'] using
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') (by linarith)
  have hmono : MonotoneOn (fun u => u / Real.log u) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have hlogt : 1 ≤ Real.log t := le_trans hlogx (Real.log_le_log hx0 ht'.1)
      positivity
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

private lemma step3_interval {a b k_lim req p : ℕ} (ha : 3 ≤ a) (hb : b < 201601)
    (hmem : (k_lim, req) ∈ step3Cps) (hk : 8 * k_lim ≤ a + 3)
    (hpow : 2 ^ p ≤ b ^ 20)
    (hnum : b * 20 * 10000000000 ≤ 5 * req * p * 6931471803)
    {y : ℝ} (hy1 : (a : ℝ) ≤ y) (hy2 : y ≤ (b : ℝ)) :
    y / (5 * Real.log y) ≤ (pi5 ⌊y⌋₊ : ℝ) := by
  have ha_ge_e : Real.exp 1 ≤ (a : ℝ) := by
    have he := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hy_ge_e : Real.exp 1 ≤ y := le_trans ha_ge_e hy1
  have hmono : y / Real.log y ≤ (b : ℝ) / Real.log (b : ℝ) := x_div_log_mono hy_ge_e hy2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := le_trans hy1 hy2
    linarith [Real.exp_pos 1]
  have hlogb : ((p : ℝ) / 20) * (6931471803 / 10000000000 : ℝ) ≤ Real.log (b : ℝ) := by
    have hpowR : (2 : ℝ) ^ p ≤ (b : ℝ) ^ 20 := by exact_mod_cast hpow
    have hlog1 : Real.log ((2 : ℝ) ^ p) ≤ Real.log ((b : ℝ) ^ 20) :=
      Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog1
    push_cast at hlog1
    have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    nlinarith
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0; simp at hnum; have : 0 < b := by exact_mod_cast hb_pos
    omega
  have hlogb_pos : 0 < Real.log (b : ℝ) := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    nlinarith
  have hpi_le : req ≤ pi5 ⌊y⌋₊ := by
    have hle : a ≤ ⌊y⌋₊ := Nat.le_floor hy1
    have hpi_a : req ≤ pi5 a := step3Cps_le hmem hk (by
      have : a ≤ b := by exact_mod_cast (le_trans hy1 hy2)
      omega)
    have hpi_mono : pi5 a ≤ pi5 ⌊y⌋₊ := by
      unfold pi5
      refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
      exact Finset.range_mono (by omega)
    exact hpi_a.trans hpi_mono
  have hpi_R : (req : ℝ) ≤ (pi5 ⌊y⌋₊ : ℝ) := by exact_mod_cast hpi_le
  have hnumR : (b : ℝ) ≤ 5 * (req : ℝ) * ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) := by
    have h1 : ((b * 20 * 10000000000 : ℕ) : ℝ) ≤ ((5 * req * p * 6931471803 : ℕ) : ℝ) := by
      exact_mod_cast hnum
    push_cast at h1
    linarith
  have hreq_nn : (0 : ℝ) ≤ (req : ℝ) := by positivity
  have hbound : (b : ℝ) / (5 * Real.log (b : ℝ)) ≤ (req : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc y / (5 * Real.log y) = (y / Real.log y) / 5 := by ring
    _ ≤ ((b : ℝ) / Real.log (b : ℝ)) / 5 := by linarith
    _ = (b : ℝ) / (5 * Real.log (b : ℝ)) := by ring
    _ ≤ (req : ℝ) := hbound
    _ ≤ (pi5 ⌊y⌋₊ : ℝ) := hpi_R

theorem pi5_small_range (y : ℝ) (hy1 : 32 ≤ y) (hy2 : y ≤ 200000) :
    y / (5 * Real.log y) ≤ (pi5 ⌊y⌋₊ : ℝ) := by
  by_cases h1 : y ≤ 61
  · exact step3_interval (a := 32) (b := 61) (k_lim := 4) (req := 3) (p := 118)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : y ≤ 149
  · exact step3_interval (a := 61) (b := 149) (k_lim := 8) (req := 6) (p := 144)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : y ≤ 246
  · exact step3_interval (a := 149) (b := 246) (k_lim := 19) (req := 9) (p := 158)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h4 : y ≤ 422
  · exact step3_interval (a := 246) (b := 422) (k_lim := 31) (req := 14) (p := 174)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h5 : y ≤ 761
  · exact step3_interval (a := 422) (b := 761) (k_lim := 53) (req := 23) (p := 191)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h6 : y ≤ 1243
  · exact step3_interval (a := 761) (b := 1243) (k_lim := 95) (req := 35) (p := 205)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h7 : y ≤ 2058
  · exact step3_interval (a := 1243) (b := 2058) (k_lim := 155) (req := 54) (p := 220)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h8 : y ≤ 3270
  · exact step3_interval (a := 2058) (b := 3270) (k_lim := 257) (req := 81) (p := 233)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h9 : y ≤ 4967
  · exact step3_interval (a := 3270) (b := 4967) (k_lim := 409) (req := 117) (p := 245)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h10 : y ≤ 7437
  · exact step3_interval (a := 4967) (b := 7437) (k_lim := 621) (req := 167) (p := 257)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h11 : y ≤ 11052
  · exact step3_interval (a := 7437) (b := 11052) (k_lim := 930) (req := 238) (p := 268)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h12 : y ≤ 16642
  · exact step3_interval (a := 11052) (b := 16642) (k_lim := 1381) (req := 343) (p := 280)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h13 : y ≤ 24305
  · exact step3_interval (a := 16642) (b := 24305) (k_lim := 2080) (req := 482) (p := 291)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h14 : y ≤ 35586
  · exact step3_interval (a := 24305) (b := 35586) (k_lim := 3038) (req := 680) (p := 302)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h15 : y ≤ 51689
  · exact step3_interval (a := 35586) (b := 51689) (k_lim := 4448) (req := 953) (p := 313)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h16 : y ≤ 74386
  · exact step3_interval (a := 51689) (b := 74386) (k_lim := 6461) (req := 1329) (p := 323)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h17 : y ≤ 106900
  · exact step3_interval (a := 74386) (b := 106900) (k_lim := 9298) (req := 1847) (p := 334)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h18 : y ≤ 151887
  · exact step3_interval (a := 106900) (b := 151887) (k_lim := 13362) (req := 2548) (p := 344)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  · exact step3_interval (a := 151887) (b := 200000) (k_lim := 18986) (req := 3517) (p := 352)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)

end B5Step3

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1.H1 := by
  refine ⟨fun p m hp hp8 hm hpm => B5Proof.coeff_delta_pow_five_prime_mul_sq hp hp8 hm hpm, ?_⟩
  intro y hy1 hy2
  exact B5Step3.pi5_small_range y hy1 hy2

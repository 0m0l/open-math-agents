import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R2
import Mathlib

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R2.H1
-- Credit: @chrisneeley
-- Reuses the mod-2 Jacobi cube identity section from proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H1.lean (github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com> (e5f0fd331caf)).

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


end B5Proof

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R2.H1 := by
  intro n
  rw [B5Proof.coeff_delta_zmod2 n]
  split_ifs with h
  · constructor
    · intro _
      obtain ⟨k, hk⟩ := h
      exact ⟨2 * k + 1, ⟨k, rfl⟩, hk⟩
    · intro _
      decide
  · constructor
    · intro hne
      exact (hne rfl).elim
    · rintro ⟨u, ⟨k, rfl⟩, hu⟩
      exact (h ⟨k, hu⟩).elim

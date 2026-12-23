import OMAStatements.S_arxiv_2210_00027
import Mathlib

/-!
Direct root reduction R2 of arxiv-2210.00027 (the l^p norm of the Riesz-Titchmarsh discrete
Hilbert transform for 1 < p < infty).

Credits:
- Formal statement: @faddat (OMAStatements.S_arxiv_2210_00027).
- Interlaced Fourier transfer, spectral dilation, compression, parity recursion, and sharp
  discrete Hilbert lower bound: local workspace team (@dzako / codex).
- Conjugate-exponent duality (inspired by the p <-> p/(p-1) split of PR #193340 by @dynamicwebpaige),
  exact l^2 isometry, 2d x 2d nilpotent elliptic dilation, and
  Weyl perturbation bridge: antigravity team, following Banuelos-Kwasnicki (arXiv:2210.00027),
  Heinavaara, Pichorides, and Zhouyu Long (arXiv:2610.10158).

Splits OMA.S_arxiv_2210_00027.main directly into:
- H1: Schatten-p trace integral representation of the logarithmic determinant defect Psi.
- H2: Superharmonic Pichorides transfer inequality on Psi for elliptic nilpotent Hermitian pairs.
-/

namespace OMA.R_arxiv_2210_00027_R2_Internals

section Duality
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped Topology

private lemma summable_R_rpow (a : ℤ →₀ ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => |R a n| ^ p) := by
  have hp0 : 0 < p := by linarith
  let M : ℕ := a.support.sup (fun j => j.natAbs) + 1
  have hM : ∀ j ∈ a.support, j.natAbs < M := fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k : ℤ => k.natAbs) hj)
  let C : ℝ := (2 / Real.pi) * ∑ j ∈ a.support, |a j|
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htail : ∀ n : ℤ, 2 * M ≤ n.natAbs → |R a n| ^ p ≤ C ^ p * ((n.natAbs : ℝ) ^ p)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by
      have h1 : 0 < M := Nat.succ_pos _
      have h2 : 0 < n.natAbs := by omega
      exact_mod_cast h2
    have hRle : |R a n| ≤ C / (n.natAbs : ℝ) := by
      unfold R
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.pi by positivity), Finsupp.sum]
      calc (1 / Real.pi) * |∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)|
          ≤ (1 / Real.pi) * ∑ j ∈ a.support, |a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / Real.pi) * ∑ j ∈ a.support, |a j| * (2 / (n.natAbs : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
            rw [abs_div, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hjM : j.natAbs < M := hM j hj
            have hjn : (j.natAbs : ℝ) + 1 / 2 ≤ (n.natAbs : ℝ) / 2 := by
              have : (2 * j.natAbs + 1 : ℕ) ≤ n.natAbs := by omega
              have hcast : ((2 * j.natAbs + 1 : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast this
              push_cast at hcast; linarith
            have hlow : (n.natAbs : ℝ) / 2 ≤ |((n : ℝ) - (j : ℝ)) + 1 / 2| := by
              have h1 : |(n : ℝ)| - |(j : ℝ) - 1 / 2| ≤ |(n : ℝ) - ((j : ℝ) - 1 / 2)| :=
                abs_sub_abs_le_abs_sub (n : ℝ) ((j : ℝ) - 1 / 2)
              have h2 : |(j : ℝ) - 1 / 2| ≤ |(j : ℝ)| + 1 / 2 := by
                have := abs_sub (j : ℝ) (1 / 2 : ℝ); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
              have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              have hj_abs : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [show ((n : ℝ) - (j : ℝ)) + 1 / 2 = (n : ℝ) - ((j : ℝ) - 1 / 2) by ring]
              linarith
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (n.natAbs : ℝ) / 2) hlow
            rwa [inv_div] at hinv
        _ = C / (n.natAbs : ℝ) := by rw [← Finset.sum_mul]; dsimp only [C]; ring
    calc |R a n| ^ p ≤ (C / (n.natAbs : ℝ)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hRle hp0.le
      _ = C ^ p * ((n.natAbs : ℝ) ^ p)⁻¹ := by
          rw [Real.div_rpow hC0 hn_pos.le, div_eq_mul_inv]
  have hdom : Summable (fun n : ℤ => C ^ p * ((n.natAbs : ℝ) ^ p)⁻¹) := by
    refine Summable.mul_left (C ^ p) ?_
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    refine ⟨by simpa using hnat, ?_⟩
    simpa [Int.natAbs_neg] using hnat
  have hfin : ({n : ℤ | ¬ (2 * M ≤ n.natAbs)} : Set ℤ).Finite := by
    refine Set.Finite.subset (Set.finite_Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))) fun n hn => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hn
    simp only [Set.mem_Icc]
    have h1 : (n.natAbs : ℤ) ≤ 2 * (M : ℤ) := by omega
    have h2 : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    have h3 := abs_le.mp (h2 ▸ h1)
    exact h3
  have hdom2 : Summable (fun n : ℤ => if 2 * M ≤ n.natAbs then C ^ p * ((n.natAbs : ℝ) ^ p)⁻¹ else |R a n| ^ p) := by
    refine hdom.congr_cofinite ?_
    filter_upwards [Filter.mem_cofinite.mpr hfin] with n hn
    rw [if_pos (show 2 * M ≤ n.natAbs from hn)]
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (abs_nonneg _) p) (fun n => ?_) hdom2
  split_ifs with hn
  · exact htail n hn
  · exact le_rfl

private lemma hilbertNorm_conj_eq {p : ℝ} (hp : 1 < p) :
    hilbertNorm p = hilbertNorm (p / (p - 1)) := by
  set q : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hang : Real.pi / (2 * q) = Real.pi / 2 - Real.pi / (2 * p) := by
    dsimp only [q]; field_simp
  have htan : Real.tan (Real.pi / (2 * q)) = (Real.tan (Real.pi / (2 * p)))⁻¹ := by
    rw [hang, Real.tan_pi_div_two_sub]
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · have hq2 : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ hp1]; linarith
    simp only [hilbertNorm, hlt.le, not_le.mpr hq2, ↓reduceIte, htan, one_div, inv_inv]
  · have hq2 : q = 2 := by dsimp only [q]; norm_num
    rw [hq2]
  · have hq2 : q ≤ 2 := by dsimp only [q]; rw [div_le_iff₀ hp1]; linarith
    simp only [hilbertNorm, not_le.mpr hgt, hq2, ↓reduceIte, htan, one_div]

private lemma R_rev_inner (a b : ℤ →₀ ℝ) :
    ∑ n ∈ b.support, b n * R a n =
      ∑ j ∈ a.support, a j * R (b.mapDomain Neg.neg) (-j) := by
  have hRmap : ∀ j : ℤ,
      R (b.mapDomain Neg.neg) (-j) =
        (1 / Real.pi) * ∑ n ∈ b.support, b n / (((n : ℝ) - (j : ℝ)) + 1 / 2) := fun j => by
    unfold R
    congr 1
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_div _ _ _), Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  calc ∑ n ∈ b.support, b n * R a n
      = ∑ n ∈ b.support, b n * ((1 / Real.pi) * ∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)) := rfl
    _ = (1 / Real.pi) * ∑ n ∈ b.support, ∑ j ∈ a.support, b n * (a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]; ring
    _ = (1 / Real.pi) * ∑ j ∈ a.support, ∑ n ∈ b.support, a j * (b n / (((n : ℝ) - (j : ℝ)) + 1 / 2)) := by
        rw [Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ j ∈ a.support, a j * R (b.mapDomain Neg.neg) (-j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hRmap j, ← Finset.mul_sum]; ring

private lemma boundConstants_dual {p C : ℝ} (hp : 1 < p) (hC : C ∈ boundConstants (p / (p - 1))) :
    C ∈ boundConstants p := by
  set q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by dsimp only [q]; field_simp; ring⟩
  refine ⟨hC.1, fun a => ?_⟩
  have hs := summable_R_rpow a hp
  refine ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall fun T => ?_)⟩
  let b : ℤ →₀ ℝ := Finsupp.onFinset T
    (fun n => if n ∈ T then (if 0 ≤ R a n then (1 : ℝ) else -1) * |R a n| ^ (p - 1) else 0)
    (fun n hn => by by_contra h; simp [h] at hn)
  have hb_eq : ∀ n ∈ T, b n = (if 0 ≤ R a n then (1 : ℝ) else -1) * |R a n| ^ (p - 1) := fun n hn => by
    simp [b, hn]
  have hb_supp : b.support ⊆ T := Finsupp.support_onFinset_subset
  let S : ℝ := ∑ n ∈ T, |R a n| ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  have hS_eq : S = ∑ n ∈ b.support, b n * R a n := by
    have h1 : ∑ n ∈ T, b n * R a n = ∑ n ∈ b.support, b n * R a n := by
      refine (Finset.sum_subset hb_supp fun n _ hn => ?_).symm
      rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
    rw [← h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hb_eq n hn]
    by_cases h0 : 0 ≤ R a n
    · rw [if_pos h0, one_mul, abs_of_nonneg h0,
        ← Real.rpow_add_one' h0 (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
    · push Not at h0
      rw [if_neg (not_le.mpr h0), abs_of_neg h0]
      have hneg : 0 ≤ -R a n := by linarith
      calc (-R a n) ^ p = (-R a n) ^ (p - 1 + 1) := by ring_nf
        _ = (-R a n) ^ (p - 1) * (-R a n) := Real.rpow_add_one' hneg (by linarith)
        _ = -1 * (-R a n) ^ (p - 1) * R a n := by ring
  have hb_norm : (b.mapDomain Neg.neg).sum (fun _ x => |x| ^ q) = S := by
    rw [Finsupp.sum_mapDomain_index_inj neg_injective, Finsupp.sum,
      Finset.sum_subset hb_supp (f := fun n => |b n| ^ q) (fun n _ hn => by
        rw [Finsupp.notMem_support_iff.mp hn, abs_zero, Real.zero_rpow hq0.ne'])]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hb_eq n hn, abs_mul]
    have hsgn : |if 0 ≤ R a n then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hsgn, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), show (p - 1) * q = p by dsimp only [q]; field_simp]
  have hholder : S ≤ (∑ j ∈ a.support, |a j| ^ p) ^ (1 / p) *
      (∑ j ∈ a.support, |R (b.mapDomain Neg.neg) (-j)| ^ q) ^ (1 / q) := by
    rw [hS_eq, R_rev_inner]
    calc ∑ j ∈ a.support, a j * R (b.mapDomain Neg.neg) (-j)
        ≤ ∑ j ∈ a.support, |a j * R (b.mapDomain Neg.neg) (-j)| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ = ∑ j ∈ a.support, |a j| * |R (b.mapDomain Neg.neg) (-j)| :=
          Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ (∑ j ∈ a.support, |a j| ^ p) ^ (1 / p) *
            (∑ j ∈ a.support, |R (b.mapDomain Neg.neg) (-j)| ^ q) ^ (1 / q) := by
          simpa only [abs_of_nonneg (abs_nonneg _)] using
            Real.inner_le_Lp_mul_Lq a.support (fun j => |a j|) (fun j => |R (b.mapDomain Neg.neg) (-j)|) hpq
  have hRb := hC.2 (b.mapDomain Neg.neg)
  have hsub_le : ∑ j ∈ a.support, |R (b.mapDomain Neg.neg) (-j)| ^ q ≤ C ^ q * S := by
    have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
    have himg : ∑ j ∈ a.support, |R (b.mapDomain Neg.neg) (-j)| ^ q =
        ∑ m ∈ a.support.image Neg.neg, |R (b.mapDomain Neg.neg) m| ^ q := by
      symm
      exact Finset.sum_image (f := fun m : ℤ => |R (b.mapDomain Neg.neg) m| ^ q) (fun _ _ _ _ h => hinj h)
    rw [himg, ← hb_norm]
    exact le_trans (hRb.1.sum_le_tsum (a.support.image Neg.neg) fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) hRb.2
  have hS_le : S ≤ (∑ j ∈ a.support, |a j| ^ p) ^ (1 / p) * (C * S ^ (1 / q)) := by
    refine le_trans hholder (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p) _))
    calc (∑ j ∈ a.support, |R (b.mapDomain Neg.neg) (-j)| ^ q) ^ (1 / q)
        ≤ (C ^ q * S) ^ (1 / q) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) hsub_le (by positivity)
      _ = (C ^ q) ^ (1 / q) * S ^ (1 / q) := Real.mul_rpow (Real.rpow_nonneg hC.1 q) hS_nn
      _ = C * S ^ (1 / q) := by rw [← Real.rpow_mul hC.1, mul_one_div_cancel hq0.ne', Real.rpow_one]
  change S ≤ C ^ p * a.sum (fun _ x => |x| ^ p)
  rw [Finsupp.sum]
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · rw [← hS0]
    exact mul_nonneg (Real.rpow_nonneg hC.1 p) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)
  · have hSq_pos : 0 < S ^ (1 / q) := Real.rpow_pos_of_pos hSpos _
    have hSp : S ^ (1 / p) ≤ C * (∑ j ∈ a.support, |a j| ^ p) ^ (1 / p) := by
      have hmul : S ^ (1 / p) * S ^ (1 / q) ≤ (C * (∑ j ∈ a.support, |a j| ^ p) ^ (1 / p)) * S ^ (1 / q) := by
        rw [← Real.rpow_add hSpos, show 1 / p + 1 / q = 1 by dsimp only [q]; field_simp; ring, Real.rpow_one]
        linarith
      exact le_of_mul_le_mul_right hmul hSq_pos
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hSp hp0.le
    rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow hC.1 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

private lemma isLeast_of_p_eq_two_and_gt_two
    (h2 : IsLeast (boundConstants 2) (hilbertNorm 2))
    (hgt : ∀ p : ℝ, 2 < p → IsLeast (boundConstants p) (hilbertNorm p)) :
    ∀ p : ℝ, 1 < p → IsLeast (boundConstants p) (hilbertNorm p) := by
  intro p hp
  rcases lt_trichotomy p 2 with hlt | rfl | hgt2
  · set q : ℝ := p / (p - 1)
    have hp1 : 0 < p - 1 := by linarith
    have hq2 : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ hp1]; linarith
    have hq1 : 1 < q := by linarith
    have hqq : q / (q - 1) = p := by dsimp only [q]; field_simp; ring
    have hq_least := hgt q hq2
    rw [hilbertNorm_conj_eq hp]
    refine ⟨boundConstants_dual hp hq_least.1, fun C hC => ?_⟩
    have hCq : C ∈ boundConstants q := by
      have hC' : C ∈ boundConstants (q / (q - 1)) := by rwa [hqq]
      exact boundConstants_dual hq1 hC'
    exact hq_least.2 hCq
  · exact h2
  · exact hgt p hgt2

end Duality

section P2Sec

namespace Arxiv2210Team
open Real Filter Finset
open scoped Topology

/-!
Module 5: Exact l^2 isometry of the Riesz-Titchmarsh discrete Hilbert transform
(closing OMA.R_arxiv_2210_00027_R1.H1, i.e. p = 2).
Uses only Mathlib's hasSum_zeta_two and elementary partial-fraction telescoping.
-/

private lemma summable_inv_add_half_sq (j : ℤ) :
    Summable (fun n : ℤ => ((n : ℝ) - (j : ℝ) + 1 / 2) ^ (-2 : ℤ)) := by
  have h0 : Summable (fun m : ℤ => (((m : ℝ) + 1 / 2) ^ 2)⁻¹) := by
    have hnat : Summable (fun k : ℕ => (((k : ℝ) + 1 / 2) ^ 2)⁻¹) := by
      have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr one_lt_two
      have h1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr hbase
      refine Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (sq_nonneg _)) (fun k => ?_)
        (h1.mul_left 4)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlow : ((k + 1 : ℕ) : ℝ) / 2 ≤ (k : ℝ) + 1 / 2 := by push_cast; linarith
      have hsq : (((k + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlow 2
      have hinv := inv_anti₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2)) hsq
      calc (((k : ℝ) + 1 / 2) ^ 2)⁻¹ ≤ ((((k + 1 : ℕ) : ℝ) / 2) ^ 2)⁻¹ := hinv
        _ = 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hk1.ne']; ring
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, ?_⟩
    rw [← summable_nat_add_iff 1]
    refine hnat.congr fun k => ?_
    have heq : -(((k + 1 : ℕ) : ℤ) : ℝ) + 1 / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
    rw [Int.cast_neg, heq, neg_sq]
  have hshift := (Equiv.subRight j).summable_iff.mpr h0
  refine hshift.congr fun n => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, Int.cast_sub, zpow_neg, zpow_two, sq]

private lemma summable_kernel_prod (j k : ℤ) :
    Summable (fun n : ℤ => 1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2))) := by
  have hj := summable_inv_add_half_sq j
  have hk := summable_inv_add_half_sq k
  have hdom : Summable (fun n : ℤ =>
      (((n : ℝ) - (j : ℝ) + 1 / 2) ^ (-2 : ℤ) + ((n : ℝ) - (k : ℝ) + 1 / 2) ^ (-2 : ℤ)) / 2) :=
    (hj.add hk).div_const 2
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, one_div, abs_inv, abs_mul]
  set a := |((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹
  set b := |((n : ℝ) - (k : ℝ) + 1 / 2)|⁻¹
  have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = ((n : ℝ) - (j : ℝ) + 1 / 2) ^ (-2 : ℤ) := by
    dsimp only [a]; rw [inv_pow, sq_abs, zpow_neg, zpow_two, sq]
  have hb2 : b ^ 2 = ((n : ℝ) - (k : ℝ) + 1 / 2) ^ (-2 : ℤ) := by
    dsimp only [b]; rw [inv_pow, sq_abs, zpow_neg, zpow_two, sq]
  rw [mul_inv, ← ha2, ← hb2]
  exact hab

private lemma tsum_odd_inv_sq :
    ∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 8 := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) ^ 2)
  have hzeta : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum_all : Summable f := hzeta.summable
  have hcomp1 : Summable (fun k : ℕ => f (2 * k)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hcomp2 : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd hcomp1 hcomp2
  have heven : ∑' k : ℕ, f (2 * k) = Real.pi ^ 2 / 24 := by
    have heq : (fun k : ℕ => f (2 * k)) = fun k : ℕ => (1 / 4 : ℝ) * f k := by
      ext k; dsimp only [f]; push_cast; ring
    rw [heq, tsum_mul_left, hzeta.tsum_eq]; ring
  have hodd_eq : (fun k : ℕ => f (2 * k + 1)) = fun k : ℕ => 1 / ((2 * (k : ℝ) + 1) ^ 2) := by
    ext k; dsimp only [f]; push_cast; rfl
  rw [heven, hodd_eq, hzeta.tsum_eq] at hsplit
  linarith

private lemma tsum_kernel_diag (j : ℤ) :
    ∑' n : ℤ, 1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)) = Real.pi ^ 2 := by
  have hshift : ∑' n : ℤ, 1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)) =
      ∑' m : ℤ, 1 / (((m : ℝ) + 1 / 2) ^ 2) := by
    rw [← (Equiv.addRight j).tsum_eq]
    congr 1; ext m; simp [Int.cast_add, sq]
  rw [hshift]
  have hsum : Summable (fun m : ℤ => 1 / (((m : ℝ) + 1 / 2) ^ 2)) := by
    simpa [sq] using summable_kernel_prod 0 0
  have hnat_sum : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1 / 2) ^ 2)) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum).1
  have hneg_sum : Summable (fun k : ℕ => 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
    have h2 := (summable_int_iff_summable_nat_and_neg.mp hsum).2
    rw [← summable_nat_add_iff 1] at h2
    simpa using h2
  have hIcc_top : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup Int.natAbs + 1, fun N hN n hn => ?_⟩
    have hle : n.natAbs + 1 ≤ N := le_trans (Nat.add_le_add_right (Finset.le_sup (f := Int.natAbs) hn) 1) hN
    simp only [Finset.mem_Icc]
    omega
  have hlim_L : Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), 1 / (((m : ℝ) + 1 / 2) ^ 2))
      atTop (𝓝 (∑' m : ℤ, 1 / (((m : ℝ) + 1 / 2) ^ 2))) :=
    hsum.hasSum.comp hIcc_top
  have hlim_R : Tendsto
      (fun N : ℕ => (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1 / 2) ^ 2)) +
        (∑ k ∈ Finset.range N, 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)))
      atTop (𝓝 ((∑' k : ℕ, 1 / (((k : ℝ) + 1 / 2) ^ 2)) +
        (∑' k : ℕ, 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)))) :=
    hnat_sum.hasSum.tendsto_sum_nat.add hneg_sum.hasSum.tendsto_sum_nat
  have hpeq : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), 1 / (((m : ℝ) + 1 / 2) ^ 2) =
      (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1 / 2) ^ 2)) +
        (∑ k ∈ Finset.range N, 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) := by
    intro N
    have hunion : Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) =
        Finset.Icc (0 : ℤ) ((N : ℤ) - 1) ∪ Finset.Icc (-(N : ℤ)) (-1 : ℤ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) ((N : ℤ) - 1)) (Finset.Icc (-(N : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun m _ => m.toNat) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨(k : ℤ), ?_, by simp⟩; simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.1
          exact_mod_cast this
        rw [hcast]
    · refine Finset.sum_bij (fun m _ => (-m - 1).toNat) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨-((k + 1 : ℕ) : ℤ), ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        have hcast : -(((((-m - 1).toNat + 1 : ℕ) : ℤ)) : ℝ) = (m : ℝ) := by
          have : -((((-m - 1).toNat + 1 : ℕ) : ℤ)) = m := by omega
          exact_mod_cast this
        rw [← hcast]; push_cast; rfl
  have hsplit : ∑' m : ℤ, 1 / (((m : ℝ) + 1 / 2) ^ 2) =
      (∑' k : ℕ, 1 / (((k : ℝ) + 1 / 2) ^ 2)) +
      (∑' k : ℕ, 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) :=
    tendsto_nhds_unique hlim_L (hlim_R.congr fun N => (hpeq N).symm)
  have hval : ∑' k : ℕ, 1 / (((k : ℝ) + 1 / 2) ^ 2) = Real.pi ^ 2 / 2 := by
    have heq : (fun k : ℕ => 1 / (((k : ℝ) + 1 / 2) ^ 2)) =
        fun k : ℕ => 4 * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
      ext k; field_simp; ring
    rw [heq, tsum_mul_left, tsum_odd_inv_sq]; ring
  have hval2 : ∑' k : ℕ, 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) = Real.pi ^ 2 / 2 := by
    have heq : (fun k : ℕ => 1 / ((-((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) =
        fun k : ℕ => 1 / (((k : ℝ) + 1 / 2) ^ 2) := by
      ext k; push_cast; congr 1; ring
    rw [heq, hval]
  rw [hsplit, hval, hval2]; ring

private lemma tsum_kernel_offdiag {j k : ℤ} (hjk : j ≠ k) :
    ∑' n : ℤ, 1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)) = 0 := by
  have hsum := summable_kernel_prod j k
  have hlim_tsum : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))
      atTop (𝓝 (∑' n : ℤ, 1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))) := by
    have hIcc_top : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro F
      refine ⟨F.sup Int.natAbs, fun N hN n hn => ?_⟩
      have hle : n.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hn) hN
      simp only [Finset.mem_Icc]
      omega
    exact hsum.hasSum.comp hIcc_top
  have hlim_zero : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))
      atTop (𝓝 0) := by
    set M : ℕ := max j.natAbs k.natAbs + 1
    have hdiff_ne : ((j : ℝ) - (k : ℝ)) ≠ 0 := by
      intro h; apply hjk; exact Int.cast_injective (sub_eq_zero.mp h)
    have hpf : ∀ n : ℤ,
        1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)) =
        (1 / ((j : ℝ) - (k : ℝ))) *
          (1 / ((n : ℝ) - (j : ℝ) + 1 / 2) - 1 / ((n : ℝ) - (k : ℝ) + 1 / 2)) := by
      intro n
      have hne1 : (n : ℝ) - (j : ℝ) + 1 / 2 ≠ 0 := by
        intro h
        have h2 : (2 * (n - j) + 1 : ℤ) = 0 := by
          have hr : ((2 * (n - j) + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective hr
        omega
      have hne2 : (n : ℝ) - (k : ℝ) + 1 / 2 ≠ 0 := by
        intro h
        have h2 : (2 * (n - k) + 1 : ℤ) = 0 := by
          have hr : ((2 * (n - k) + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective hr
        omega
      set u := (n : ℝ) - (j : ℝ) + 1 / 2
      set v := (n : ℝ) - (k : ℝ) + 1 / 2
      have huv : v - u = (j : ℝ) - (k : ℝ) := by dsimp only [u, v]; ring
      have hsub : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp [hne1, hne2]
      rw [hsub, huv]
      field_simp [hdiff_ne, hne1, hne2]
    have hbound : ∀ N : ℕ, M < N →
        |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2))| ≤
        (1 / |(j : ℝ) - (k : ℝ)|) * (4 * (M : ℝ) / ((N : ℝ) - (M : ℝ))) := by
      intro N hMN
      have hsum_eq : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)) =
          (1 / ((j : ℝ) - (k : ℝ))) *
            ((∑ m ∈ Finset.Icc (-(N : ℤ) - j) ((N : ℤ) - j), 1 / ((m : ℝ) + 1 / 2)) -
             (∑ m ∈ Finset.Icc (-(N : ℤ) - k) ((N : ℤ) - k), 1 / ((m : ℝ) + 1 / 2))) := by
        simp_rw [hpf, ← Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        congr 1
        · refine Finset.sum_bij (fun n _ => n - j) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro a _ b _ h; omega
          · intro m hm; refine ⟨m + j, ?_, by ring⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro n _; push_cast; ring
        · refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro a _ b _ h; omega
          · intro m hm; refine ⟨m + k, ?_, by ring⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro n _; push_cast; ring
      rw [hsum_eq, abs_mul, one_div, abs_inv, ← one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set A := Finset.Icc (-(N : ℤ) - j) ((N : ℤ) - j)
      set B := Finset.Icc (-(N : ℤ) - k) ((N : ℤ) - k)
      set C := Finset.Icc (-(N : ℤ) + M) ((N : ℤ) - M)
      have hCA : C ⊆ A := by
        intro m hm; simp only [C, A, Finset.mem_Icc] at hm ⊢
        have hjM : |j| < (M : ℤ) := by
          have : j.natAbs < M := by omega
          zify at this; exact this
        have := abs_lt.mp hjM
        omega
      have hCB : C ⊆ B := by
        intro m hm; simp only [C, B, Finset.mem_Icc] at hm ⊢
        have hkM : |k| < (M : ℤ) := by
          have : k.natAbs < M := by omega
          zify at this; exact this
        have := abs_lt.mp hkM
        omega
      have hdiff_eq : (∑ m ∈ A, 1 / ((m : ℝ) + 1 / 2)) - (∑ m ∈ B, 1 / ((m : ℝ) + 1 / 2)) =
          (∑ m ∈ A \ C, 1 / ((m : ℝ) + 1 / 2)) - (∑ m ∈ B \ C, 1 / ((m : ℝ) + 1 / 2)) := by
        rw [← Finset.sum_sdiff hCA, ← Finset.sum_sdiff hCB]; ring
      rw [hdiff_eq]
      have hterm_bd : ∀ m : ℤ, m ∉ C → m ∈ A ∪ B →
          |1 / ((m : ℝ) + 1 / 2)| ≤ 1 / ((N : ℝ) - (M : ℝ)) := by
        intro m hmC _
        simp only [C, Finset.mem_Icc, not_and_or, not_le] at hmC
        have hNM : (0 : ℝ) < (N : ℝ) - (M : ℝ) := by
          have : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hMN
          linarith
        have habs : (N : ℝ) - (M : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
          rcases hmC with hlt | hgt
          · have h1 : (m : ℝ) ≤ -(N : ℝ) + (M : ℝ) - 1 := by
              have : m ≤ -(N : ℤ) + (M : ℤ) - 1 := by omega
              exact_mod_cast this
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (N : ℝ) - (M : ℝ) + 1 ≤ (m : ℝ) := by
              have : (N : ℤ) - (M : ℤ) + 1 ≤ m := by omega
              exact_mod_cast this
            rw [abs_of_pos (by linarith)]; linarith
        rw [abs_div, abs_one]
        exact div_le_div_of_nonneg_left zero_le_one hNM habs
      have hcardA : ((A \ C).card : ℝ) ≤ 2 * (M : ℝ) := by
        have hle : (A \ C).card = A.card - C.card := Finset.card_sdiff_of_subset hCA
        have hAcard : A.card = 2 * N + 1 := by
          dsimp only [A]; rw [Int.card_Icc]; omega
        have hCcard : C.card = 2 * (N - M) + 1 := by
          dsimp only [C]; rw [Int.card_Icc]; omega
        have hnat : (A \ C).card ≤ 2 * M := by omega
        exact_mod_cast hnat
      have hcardB : ((B \ C).card : ℝ) ≤ 2 * (M : ℝ) := by
        have hle : (B \ C).card = B.card - C.card := Finset.card_sdiff_of_subset hCB
        have hBcard : B.card = 2 * N + 1 := by
          dsimp only [B]; rw [Int.card_Icc]; omega
        have hCcard : C.card = 2 * (N - M) + 1 := by
          dsimp only [C]; rw [Int.card_Icc]; omega
        have hnat : (B \ C).card ≤ 2 * M := by omega
        exact_mod_cast hnat
      have hNM_pos : (0 : ℝ) < (N : ℝ) - (M : ℝ) := by
        have : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hMN; linarith
      have hsumA : |∑ m ∈ A \ C, 1 / ((m : ℝ) + 1 / 2)| ≤
          2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) := by
        calc |∑ m ∈ A \ C, 1 / ((m : ℝ) + 1 / 2)|
            ≤ ∑ m ∈ A \ C, |1 / ((m : ℝ) + 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ A \ C, (1 / ((N : ℝ) - (M : ℝ))) :=
              Finset.sum_le_sum fun m hm => by
                rw [Finset.mem_sdiff] at hm
                exact hterm_bd m hm.2 (Finset.mem_union_left B hm.1)
          _ = ((A \ C).card : ℝ) * (1 / ((N : ℝ) - (M : ℝ))) := by simp
          _ ≤ (2 * (M : ℝ)) * (1 / ((N : ℝ) - (M : ℝ))) :=
              mul_le_mul_of_nonneg_right hcardA (by positivity)
          _ = 2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) := by ring
      have hsumB : |∑ m ∈ B \ C, 1 / ((m : ℝ) + 1 / 2)| ≤
          2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) := by
        calc |∑ m ∈ B \ C, 1 / ((m : ℝ) + 1 / 2)|
            ≤ ∑ m ∈ B \ C, |1 / ((m : ℝ) + 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ B \ C, (1 / ((N : ℝ) - (M : ℝ))) :=
              Finset.sum_le_sum fun m hm => by
                rw [Finset.mem_sdiff] at hm
                exact hterm_bd m hm.2 (Finset.mem_union_right A hm.1)
          _ = ((B \ C).card : ℝ) * (1 / ((N : ℝ) - (M : ℝ))) := by simp
          _ ≤ (2 * (M : ℝ)) * (1 / ((N : ℝ) - (M : ℝ))) :=
              mul_le_mul_of_nonneg_right hcardB (by positivity)
          _ = 2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) := by ring
      calc |(∑ m ∈ A \ C, 1 / ((m : ℝ) + 1 / 2)) - (∑ m ∈ B \ C, 1 / ((m : ℝ) + 1 / 2))|
          ≤ |∑ m ∈ A \ C, 1 / ((m : ℝ) + 1 / 2)| + |∑ m ∈ B \ C, 1 / ((m : ℝ) + 1 / 2)| := abs_sub _ _
        _ ≤ 2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) + 2 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) :=
            add_le_add hsumA hsumB
        _ = 4 * (M : ℝ) / ((N : ℝ) - (M : ℝ)) := by ring
    have hlim_bd : Tendsto
        (fun N : ℕ => (1 / |(j : ℝ) - (k : ℝ)|) * (4 * (M : ℝ) / ((N : ℝ) - (M : ℝ))))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ => (N : ℝ) - (M : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) - (M : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsub
      have hmul := (hinv.const_mul (4 * (M : ℝ))).const_mul (1 / |(j : ℝ) - (k : ℝ)|)
      simpa [div_eq_mul_inv] using hmul
    refine squeeze_zero_norm' ?_ hlim_bd
    filter_upwards [Filter.eventually_gt_atTop M] with N hMN
    simpa [Real.norm_eq_abs] using hbound N hMN
  exact tendsto_nhds_unique hlim_tsum hlim_zero

/-- Exact l^2 isometry for the Riesz-Titchmarsh discrete Hilbert transform on finitely supported sequences. -/
theorem riesz_titchmarsh_l2_isometry (a : ℤ →₀ ℝ) :
    let R : ℤ → ℝ := fun n => 1 / Real.pi * a.sum (fun j x => x / (((n : ℝ) - (j : ℝ)) + 1 / 2))
    Summable (fun n : ℤ => |R n| ^ (2 : ℝ)) ∧
    ∑' n : ℤ, |R n| ^ (2 : ℝ) = a.sum (fun _ x => |x| ^ (2 : ℝ)) := by
  intro R
  have hsq : ∀ n : ℤ, |R n| ^ (2 : ℝ) =
      (1 / Real.pi ^ 2) * ∑ j ∈ a.support, ∑ k ∈ a.support,
        (a j * a k) * (1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2))) := by
    intro n
    rw [Real.rpow_two, sq_abs]
    dsimp only [R]
    rw [mul_pow, Finsupp.sum, show (∑ j ∈ a.support, a j / ((n : ℝ) - (j : ℝ) + 1 / 2)) ^ 2 =
        (∑ j ∈ a.support, a j / ((n : ℝ) - (j : ℝ) + 1 / 2)) *
        (∑ k ∈ a.support, a k / ((n : ℝ) - (k : ℝ) + 1 / 2)) by ring, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [one_div, inv_pow, ← one_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm]
    ring
  have hterm_sum : ∀ j ∈ a.support, ∀ k ∈ a.support,
      Summable (fun n : ℤ => (a j * a k) *
        (1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))) :=
    fun j _ k _ => (summable_kernel_prod j k).mul_left (a j * a k)
  have hsum : Summable (fun n : ℤ => |R n| ^ (2 : ℝ)) := by
    simp_rw [hsq]
    exact (summable_sum fun j hj => summable_sum fun k hk => hterm_sum j hj k hk).mul_left _
  refine ⟨hsum, ?_⟩
  simp_rw [hsq]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun j hj => summable_sum fun k hk => hterm_sum j hj k hk)]
  have hinner : ∀ j ∈ a.support,
      (∑' n : ℤ, ∑ k ∈ a.support, (a j * a k) *
        (1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))) =
      Real.pi ^ 2 * |a j| ^ (2 : ℝ) := by
    intro j hj
    rw [Summable.tsum_finsetSum (fun k hk => hterm_sum j hj k hk)]
    have hcongr : ∑ k ∈ a.support,
        (∑' n : ℤ, (a j * a k) *
          (1 / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (k : ℝ) + 1 / 2)))) =
        ∑ k ∈ a.support, if k = j then Real.pi ^ 2 * |a j| ^ (2 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, tsum_kernel_diag, Real.rpow_two, sq_abs, sq]; ring
      · rw [if_neg hkj, tsum_kernel_offdiag (Ne.symm hkj), mul_zero]
    rw [hcongr, Finset.sum_ite_eq' a.support j, if_pos hj]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finsupp.sum]
  field_simp [Real.pi_pos.ne']

end Arxiv2210Team

private lemma p2_isLeast : IsLeast (OMA.S_arxiv_2210_00027.boundConstants 2) (OMA.S_arxiv_2210_00027.hilbertNorm 2) := by
  have hnorm : OMA.S_arxiv_2210_00027.hilbertNorm 2 = 1 := by
    unfold OMA.S_arxiv_2210_00027.hilbertNorm
    rw [if_pos le_rfl, show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  rw [hnorm]
  constructor
  · refine ⟨zero_le_one, fun a => ?_⟩
    have hiso := Arxiv2210Team.riesz_titchmarsh_l2_isometry a
    refine ⟨hiso.1, ?_⟩
    change (∑' n : ℤ, |1 / Real.pi * a.sum (fun j x => x / (((n : ℝ) - (j : ℝ)) + 1 / 2))| ^ (2 : ℝ)) ≤ _
    rw [hiso.2, Real.one_rpow, one_mul]
  · intro C hC
    have hC0 : 0 ≤ C := hC.1
    have he := (hC.2 (Finsupp.single (0 : ℤ) (1 : ℝ))).2
    have hiso := (Arxiv2210Team.riesz_titchmarsh_l2_isometry (Finsupp.single (0 : ℤ) (1 : ℝ))).2
    change (∑' n : ℤ, |1 / Real.pi * (Finsupp.single (0 : ℤ) (1 : ℝ)).sum (fun j x => x / (((n : ℝ) - (j : ℝ)) + 1 / 2))| ^ (2 : ℝ)) ≤ _ at he
    rw [hiso] at he
    have hsum1 : (Finsupp.single (0 : ℤ) (1 : ℝ)).sum (fun _ x => |x| ^ (2 : ℝ)) = 1 := by simp
    rw [hsum1, mul_one, Real.rpow_two] at he
    nlinarith [sq_nonneg (C - 1)]

end P2Sec

section R1H2R1Sec

/-!
Transfer the ordered Schur inequality to the half-shift transform by
testing on two orthogonal Fourier systems. The signed matrix sum has
a geometric-series formula. See Zhouyu Long, arXiv 2610.10158, §4.
-/

namespace StepR1H2R1
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

/-- Finite Fourier columns are eventually orthogonal for any fixed shift. -/
private def S1 : Prop := ∀ S : Finset ℤ, ∀ b : ℝ, ∀ᶠ N : ℕ in atTop,
    let u (j : ℤ) := Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N)
    ∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0

/-- Entrywise limit for interlaced frequency grids. -/
private def S2 : Prop := ∀ n j : ℤ, Tendsto (fun N : ℕ =>
    let z := Complex.exp (2 * Real.pi * Complex.I * ((n:ℂ) + ((1/2:ℝ):ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + ((0:ℝ):ℂ)) / N))
    ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im) atTop
    (𝓝 (1 / Real.pi * (1 / (((n:ℝ) - (j:ℝ)) + 1/2))))

/-- Finite ordered Hilbert Schur bound tested on two orthogonal systems.
The real weights are the nonzero diagonal entries in the first system.
Take signed Schur multiplication with diagonal +1 and read the imaginary
parts of the diagonal entries in the second system. -/
private def S3 : Prop := ∀ p : ℝ, 2 < p → ∀ N : ℕ, 0 < N → ∀ a : ℤ →₀ ℝ, ∀ T : Finset ℤ,
    ∀ u v : ℤ → ℂ, (∀ j ∈ a.support, ∀ k ∈ a.support, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∀ j ∈ T, ∀ k ∈ T, (∑ r ∈ range N, (v j * conj (v k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∑ n ∈ T, |∑ j ∈ a.support, a j *
      (let z := v n * conj (u j)
       ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im)| ^ p) ≤
      hilbertNorm p ^ p * a.sum (fun _ x => |x| ^ p)

/-- Sharpness of the half-shift constant. -/
private def S4 : Prop := ∀ p : ℝ, 2 < p → ∀ C ∈ boundConstants p, hilbertNorm p ≤ C

theorem main : S1 → S2 → S3 → S4 → ∀ p : ℝ, 2 < p → IsLeast (boundConstants p) (hilbertNorm p) := by
  intro ortho entry schur sharp p hp
  have hp0 : 0 < p := by linarith
  have hnn : 0 ≤ hilbertNorm p := by
    rw [hilbertNorm,if_neg (not_le.mpr hp)]
    have hi : Real.pi / (2*p) < Real.pi / 2 := by
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact (one_div_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hi)).le
  refine ⟨⟨hnn,?_⟩,fun C hc => sharp p hp C hc⟩
  intro a
  have hs := summable_R_rpow a (show 1 < p by linarith)
  refine ⟨hs,le_of_tendsto hs.hasSum (Eventually.of_forall fun T => ?_)⟩
  let f (N : ℕ) (b : ℝ) (j : ℤ) := Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N)
  let K (N : ℕ) (n j : ℤ) :=
    let z := f N (1/2) n * conj (f N 0 j)
    ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im
  have lim (n : ℤ) : Tendsto (fun N => ∑ j ∈ a.support, a j * K N n j) atTop (𝓝 (R a n)) := by
    rw [R,Finsupp.sum,mul_sum]
    apply tendsto_finsetSum
    intro j _
    have h := (entry n j).const_mul (a j)
    convert h using 2
    ring
  have ht : Tendsto (fun N => ∑ n ∈ T, |∑ j ∈ a.support, a j * K N n j| ^ p)
      atTop (𝓝 (∑ n ∈ T, |R a n| ^ p)) :=
    tendsto_finsetSum T fun n _ => (lim n).abs.rpow_const (Or.inr hp0.le)
  apply le_of_tendsto ht
  filter_upwards [ortho a.support 0,ortho T (1/2),eventually_gt_atTop 0] with N hu hv hn
  exact schur p hp N hn a T (f N 0) (f N (1/2)) hu hv

end StepR1H2R1

end R1H2R1Sec

section R1H2R1H1Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem step_R1H2R1_H1 : StepR1H2R1.S1 := by
  intro S b
  simp only [Finset.eventually_all]
  intro j _ k _
  filter_upwards [eventually_gt_atTop (j-k).natAbs] with N hN
  have hn : 0 < N := by omega
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have e : Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((k:ℂ) + (b:ℂ)) / N)) =
      Complex.exp (((j-k:ℤ):ℂ) * c / N) := by
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp only [map_ofNat,map_div₀,map_mul,map_add,map_natCast,map_intCast,Complex.conj_ofReal,
      Complex.conj_I,Int.cast_sub]
    unfold c
    congr 1
    ring
  rw [e]
  split_ifs with h
  · subst k
    simp
  let z := Complex.exp (((j-k:ℤ):ℂ) * c / N)
  have he : z ^ N = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0)]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hz : z ≠ 1 := by
    intro hz
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hz
    have d : ((j-k:ℤ):ℂ) = (m:ℂ) * N := by
      apply mul_right_cancel₀ hc
      rw [div_eq_iff (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0) |>.mp hm]
      unfold c
      ring
    have g : j-k = m * (N:ℤ) := by exact_mod_cast d
    have hm0 : m ≠ 0 := by intro h0; rw [h0,zero_mul] at g; omega
    rw [g,Int.natAbs_mul,Int.natAbs_natCast] at hN
    exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left N (Int.natAbs_pos.mpr hm0))) hN
  exact (mul_eq_zero.mp ((geom_sum_mul z N).trans (sub_eq_zero.mpr he))).resolve_right
    (sub_ne_zero.mpr hz)

end R1H2R1H1Sec

section R1H2R1H2Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem signed_sum (N : ℕ) (hN : 0 < N) (z : ℂ)
    (hu : z * conj z = 1) (hp : z^N = -1) :
    (∑ r ∈ range N, ∑ s ∈ range N,
      (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2 =
      -2 / ((N:ℂ) * (z - 1)) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,one_pow] at hp; norm_num at hp)
  have hc : (conj z)^N = -1 := by rw [← map_pow,hp,map_neg,map_one]
  have row (r : ℕ) (hr : r ∈ range N) :
      (∑ s ∈ range N, (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) * (z-1) = -2 := by
    have e : (∑ s ∈ range N, (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) =
        z^r * (2 * (∑ s ∈ range (r+1), (conj z)^s) - ∑ s ∈ range N, (conj z)^s) := by
      have g : (range N).filter (fun s => s ≤ r) = range (r+1) := by
        ext s
        simp only [mem_filter,mem_range]
        have := mem_range.mp hr
        omega
      rw [← g,sum_filter,mul_sum,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro s _
      split_ifs <;> ring
    rw [e,show z-1 = (1-conj z)*z by rw [sub_mul,one_mul,mul_comm (conj z),hu]]
    rw [← mul_assoc,mul_assoc (z^r),sub_mul,mul_assoc (2:ℂ),geom_sum_mul_neg,
      geom_sum_mul_neg,hc,pow_succ]
    have h : z^r * (conj z)^r = 1 := by rw [← mul_pow,hu,one_pow]
    calc
      _ = -2 * (z^r * (conj z)^r) * (z * conj z) := by ring
      _ = _ := by rw [h,hu]; norm_num
  rw [div_eq_div_iff (pow_ne_zero _ hn) (mul_ne_zero hn hz),mul_comm (N:ℂ),
    ← mul_assoc,sum_mul,sum_congr rfl row,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem lim_exp (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun N : ℕ => (N:ℂ) * (Complex.exp (c / N) - 1)) atTop (𝓝 c) := by
  have ht : Tendsto (fun N : ℕ => c / (N:ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [mul_zero,mul_one_div] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul c
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact div_ne_zero hc (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)
  have he := ((Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp ht).const_mul c
  simp only [Function.comp_def,zero_add,Complex.exp_zero,mul_one,smul_eq_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

private theorem step_R1H2R1_H2 : StepR1H2R1.S2 := by
  intro n j
  let d : ℝ := n - (j:ℝ) + 1/2
  have hd : d ≠ 0 := by
    intro h
    have e : (2:ℝ) * n - 2 * j + 1 = 0 := by unfold d at h; linarith
    have : 2 * n - 2 * j + 1 = 0 := by exact_mod_cast e
    omega
  let c : ℂ := 2 * Real.pi * d * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr hd)) Complex.I_ne_zero
  have h := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_const_nhds.div (lim_exp c hc) hc (a := (-2:ℂ)))
  have e : ((-2:ℂ) / c).im = 1 / Real.pi * (1 / d) := by
    have eq : (-2:ℂ)/c = Complex.I / ((Real.pi * d:ℝ):ℂ) := by
      rw [div_eq_div_iff hc (Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hd))]
      unfold c
      push_cast
      linear_combination -(2 * Real.pi * d : ℂ) * Complex.I_mul_I
    rw [eq,Complex.div_ofReal_im,Complex.I_im,div_mul_eq_div_div]
    ring
  change Tendsto _ _ (𝓝 (1 / Real.pi * (1 / d)))
  rw [← e]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [Function.comp_def]
  have ez : Complex.exp (2 * Real.pi * Complex.I * ((n:ℂ) + ((1/2:ℝ):ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + ((0:ℝ):ℂ)) / N)) =
      Complex.exp (c / N) := by
    rw [← Complex.exp_conj,← Complex.exp_add]
    unfold c d
    push_cast
    simp only [map_div₀,map_ofNat,map_mul,map_add,map_natCast,map_intCast,
      Complex.conj_ofReal,Complex.conj_I,map_zero]
    congr 1
    ring
  rw [ez,signed_sum N hN]
  · rfl
  · rw [← Complex.exp_conj,← Complex.exp_add]
    have cc : conj c = -c := by simp [c,map_ofNat]
    rw [map_div₀,map_natCast,cc,neg_div,add_neg_cancel,Complex.exp_zero]
  · rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hn]
    have ec : c = ((n-j:ℤ):ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      unfold c d
      push_cast
      ring
    rw [ec,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

end R1H2R1H2Sec

section H3R1Sec

/-!
Use a Hermitian dilation with interlaced rows. Its diagonal vanishes,
so its strict lower triangular part is nilpotent with this dilation
as real part after rescaling. H3 is the finite nilpotent inequality
from Zhouyu Long, arXiv 2610.10158, Corollary 1.6.
-/

namespace StepH3R1
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

/-- Interlace two copies of the Fourier systems and double the spectrum
with opposite signs. -/
private def S1 : Prop := ∀ p : ℝ, 2 < p → ∀ N : ℕ, 0 < N → ∀ a : ℤ →₀ ℝ, ∀ T : Finset ℤ,
    ∀ u v : ℤ → ℂ, (∀ j ∈ a.support, ∀ k ∈ a.support, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∀ j ∈ T, ∀ k ∈ T, (∑ r ∈ range N, (v j * conj (v k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    ∃ (I : Finset (ℕ × Bool)) (D : ℕ) (o : ℕ × Bool → ℕ)
      (S E : Finset (ℤ × Bool)) (c : ℤ × Bool → ℝ)
      (U V : ℤ × Bool → ℕ × Bool → ℂ),
    let A (r s) := (∑ j ∈ S, (c j:ℂ) * conj (U j r) * U j s)
    let B (r s) := (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s
    0 < D ∧ (∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ I, U j r * conj (U k r)) =
      if j = k then (D:ℂ) else 0) ∧ (∀ j ∈ E, ∀ k ∈ E, (∑ r ∈ I, V j r * conj (V k r)) =
      if j = k then (D:ℂ) else 0) ∧
    (∀ r ∈ I, ∀ s ∈ I, o r = o s → A r s = 0) ∧
    (∑ j ∈ S, |c j| ^ p) = 2 * a.sum (fun _ x => |x| ^ p) ∧
    (∑ n ∈ E, |((∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2).re| ^ p) =
      2 * (∑ n ∈ T, |∑ j ∈ a.support, a j *
      (let z := v n * conj (u j)
       ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im)| ^ p)

/-- Diagonal compression to an arbitrary orthogonal family contracts
the spectral p-sum. All vectors have squared length D. -/
private def S2 : Prop := ∀ p : ℝ, 2 < p → ∀ I : Finset (ℕ × Bool), ∀ D : ℕ, 0 < D →
    ∀ K E : Finset (ℤ × Bool), ∀ b : ℤ × Bool → ℝ,
    ∀ W V : ℤ × Bool → ℕ × Bool → ℂ, (∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0) →
    (∀ j ∈ E, ∀ k ∈ E, (∑ r ∈ I, V j r * conj (V k r)) =
      if j = k then (D:ℂ) else 0) →
    let B (r s) := (∑ j ∈ K, (b j:ℂ) * conj (W j r) * W j s)
    (∑ n ∈ E, |((∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2).re| ^ p) ≤ ∑ j ∈ K, |b j| ^ p

/-- Finite nilpotent comparison in spectral coordinates. The two
Hermitian matrices A and B give a strictly triangular A + iB. -/
private def S3 : Prop := ∀ p : ℝ, 2 < p → ∀ I : Finset (ℕ × Bool), ∀ D : ℕ, 0 < D →
    ∀ o : ℕ × Bool → ℕ, ∀ S : Finset (ℤ × Bool), ∀ c : ℤ × Bool → ℝ,
    ∀ U : ℤ × Bool → ℕ × Bool → ℂ, (∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ I, U j r * conj (U k r)) =
      if j = k then (D:ℂ) else 0) →
    let A (r s) := (∑ j ∈ S, (c j:ℂ) * conj (U j r) * U j s)
    (∀ r ∈ I, ∀ s ∈ I, o r = o s → A r s = 0) →
    ∃ (K : Finset (ℤ × Bool)) (b : ℤ × Bool → ℝ) (W : ℤ × Bool → ℕ × Bool → ℂ),
    (∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0) ∧
    (∀ r ∈ I, ∀ s ∈ I, (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s =
      (∑ j ∈ K, (b j:ℂ) * conj (W j r) * W j s)) ∧
    (∑ j ∈ K, |b j| ^ p) ≤ hilbertNorm p ^ p * ∑ j ∈ S, |c j| ^ p

theorem main : S1 → S2 → S3 → StepR1H2R1.S3 := by
  intro lift compress sharp p hp N hN a T u v hu hv
  obtain ⟨I,D,o,S,E,c,U,V,hd,hU,hV,hz,hin,hout⟩ := lift p hp N hN a T u v hu hv
  obtain ⟨K,b,W,hW,hB,hb⟩ := sharp p hp I D hd o S c U hU hz
  have cmp := compress p hp I D hd K E b W V hW hV
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← hout,mul_left_comm,← hin]
  refine le_trans (le_of_eq ?_) (cmp.trans hb)
  apply sum_congr rfl
  intro n _
  congr 4
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  exact congrArg (fun w => w * V n r * conj (V n s)) (hB r hr s hs)

end StepH3R1

end H3R1Sec

section H3R1H1Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private noncomputable def dup (u : ℤ → ℂ) (j : ℤ × Bool) (r : ℕ × Bool) :=
  if j.2 && r.2 then -(u j.1)^r.1 else (u j.1)^r.1

private noncomputable def coeff (a : ℤ →₀ ℝ) (j : ℤ × Bool) :=
  if j.2 then -a j.1 else a j.1

private def ord (r : ℕ × Bool) := 2*r.1 + r.2.toNat

private theorem dup_ortho (N : ℕ) (u : ℤ → ℂ) (S : Finset ℤ)
    (hu : ∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) :
    ∀ j ∈ S ×ˢ (univ : Finset Bool), ∀ k ∈ S ×ˢ (univ : Finset Bool),
      (∑ r ∈ range N ×ˢ (univ : Finset Bool), dup u j r * conj (dup u k r)) =
        if j = k then ((2*N:ℕ):ℂ) else 0 := by
  rintro ⟨j,b⟩ hj ⟨k,c⟩ hk
  have h := hu j (mem_product.mp hj).1 k (mem_product.mp hk).1
  simp only [mul_pow] at h
  simp only [sum_product,Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [dup,sum_add_distrib,h] <;> split_ifs <;> ring

private theorem cross_sum (N : ℕ) (f : ℕ × Bool → ℕ × Bool → ℂ)
    (h : ∀ i j b, f (i,b) (j,b) = 0) :
    (∑ r ∈ range N ×ˢ (univ : Finset Bool), ∑ s ∈ range N ×ˢ (univ : Finset Bool), f r s) =
      ∑ i ∈ range N, ∑ j ∈ range N, (f (i,true) (j,false) + f (j,false) (i,true)) := by
  simp only [sum_product,Fintype.sum_bool]
  simp [h,sum_add_distrib]
  rw [sum_comm]

private noncomputable def block (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  ∑ j ∈ a.support ×ˢ (univ : Finset Bool), (coeff a j:ℂ) * conj (dup u j r) * dup u j s

private theorem vanish (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ) (b : Bool) :
    block a u (r,b) (s,b) = 0 := by
  cases b <;> simp [block,sum_product,coeff,dup]

private noncomputable def skew (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  (if ord s < ord r then -Complex.I else if ord r < ord s then Complex.I else 0) * block a u r s

private theorem skew_symm (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :
    skew a u s r = conj (skew a u r s) := by
  have hb : block a u s r = conj (block a u r s) := by
    unfold block
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  unfold skew
  rw [map_mul,hb]
  split_ifs <;> first | omega | simp

private theorem skew_entry (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (v : ℂ) (r s : ℕ) :
    skew a u (r,true) (s,false) * v^r * conj (v^s) =
    -2 * Complex.I * ∑ j ∈ a.support, (a j:ℂ) *
      ((if s ≤ r then (1:ℂ) else -1) * (v * conj (u j))^r * (conj (v * conj (u j)))^s) := by
  unfold skew block
  rw [sum_product,mul_sum,sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  simp [coeff,dup,ord,mul_pow]
  split_ifs <;> first | omega | ring

private noncomputable def kernel (z : ℂ) (r s : ℕ) :=
  (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s

private theorem fold_dilation (N : ℕ) (a : ℤ →₀ ℝ) (u v : ℤ → ℂ) (n : ℤ) (b : Bool) :
    let I := range N ×ˢ (univ : Finset Bool)
    ((∑ r ∈ I, ∑ s ∈ I, skew a u r s * dup v (n,b) r * conj (dup v (n,b) s)) /
        (((2*N:ℕ):ℂ))^2).re =
      (if b then (-1:ℝ) else 1) * (∑ j ∈ a.support, a j *
        ((∑ r ∈ range N, ∑ s ∈ range N, kernel (v n * conj (u j)) r s) / (N:ℂ)^2).im) := by
  intro I
  let f (r s : ℕ × Bool) := skew a u r s * dup v (n,b) r * conj (dup v (n,b) s)
  let t : ℝ := if b then -1 else 1
  let g (j : ℤ) (r s : ℕ) := (a j:ℂ) * kernel (v n * conj (u j)) r s
  have hh (r s) : f s r = conj (f r s) := by
    unfold f
    rw [skew_symm,map_mul,map_mul,starRingEnd_self_apply]
    ring
  have h (r s) : (f (r,true) (s,false) + f (s,false) (r,true)).re =
      4 * t * (∑ j ∈ a.support, (g j r s).im) := by
    have hu : f (r,true) (s,false) = t * (-2 * Complex.I * ∑ j ∈ a.support, g j r s) := by
      unfold g kernel
      rw [← skew_entry]
      cases b <;> simp [f,t,dup]
    rw [hh (r,true),hu,Complex.add_re,Complex.conj_re,← Complex.im_sum]
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  have z (i j b) : f (i,b) (j,b) = 0 := by simp [f,skew,vanish]
  change ((∑ r ∈ I, ∑ s ∈ I, f r s) / _).re = _
  rw [cross_sum N f z,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
  simp_rw [Complex.re_sum,h,← mul_sum]
  have swap : (∑ i ∈ range N, ∑ k ∈ range N, ∑ j ∈ a.support, (g j i k).im) =
      ∑ j ∈ a.support, ∑ i ∈ range N, ∑ k ∈ range N, (g j i k).im := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [swap]
  simp only [g,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← mul_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.im_sum]
  push_cast
  rw [mul_div_assoc,sum_div]
  unfold t
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem step_H3R1_H1 : StepH3R1.S1 := by
  intro p hp N hN a T u v hu hv
  let I := range N ×ˢ (univ : Finset Bool)
  refine ⟨I,2*N,ord,a.support ×ˢ univ,T ×ˢ univ,coeff a,dup u,dup v,by positivity,
    dup_ortho N u _ hu,dup_ortho N v _ hv,?_,?_,?_⟩
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ h
    have e : b = c := by cases b <;> cases c <;> simp [ord] at h ⊢ <;> omega
    subst c
    exact vanish a u i j b
  · rw [sum_product,Finsupp.sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp [coeff,two_mul]
  · change (∑ n ∈ T ×ˢ univ, |((∑ r ∈ I, ∑ s ∈ I, skew a u r s * dup v n r *
        conj (dup v n s)) / (((2*N:ℕ):ℂ))^2).re| ^ p) = _
    rw [sum_product,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Fintype.sum_bool,fold_dilation,fold_dilation]
    simp [two_mul,kernel]

end H3R1H1Sec

section H3R1H2Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private noncomputable def weight {ι : Type} (I : Finset ι) (D : ℕ) (x y : ι → ℂ) : ℝ :=
  Complex.normSq ((∑ r ∈ I, x r * conj (y r)) / (D:ℂ))

private theorem weight_swap {ι : Type} (I : Finset ι) (D : ℕ) (x y : ι → ℂ) :
    weight I D x y = weight I D y x := by
  have e : (∑ r ∈ I, x r * conj (y r)) / (D:ℂ) =
      conj ((∑ r ∈ I, y r * conj (x r)) / (D:ℂ)) := by
    simp [map_sum,mul_comm]
  unfold weight
  rw [e,Complex.normSq_conj]

private theorem weights_sum {ι κ : Type} [DecidableEq κ] (I : Finset ι) (D : ℕ)
    (hd : 0 < D) (K : Finset κ) (W : κ → ι → ℂ)
    (hw : ∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0)
    (x : ι → ℂ) (hx : ∑ r ∈ I, x r * conj (x r) = D) :
    (∑ j ∈ K, weight I D x (W j)) ≤ 1 := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let c (j) := (∑ r ∈ I, x r * conj (W j r)) / (D:ℂ)
  let y (r) := x r - ∑ j ∈ K, c j * W j r
  have hy (j) (hj : j ∈ K) : ∑ r ∈ I, y r * conj (W j r) = 0 := by
    unfold y
    simp_rw [sub_mul,sum_mul,mul_assoc]
    rw [sum_sub_distrib,sum_comm (s := I) (t := K)]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem j hj]
    · rw [hw j hj j hj,if_pos rfl]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd').symm
    · intro k hk hkj
      rw [hw k hk j hj,if_neg hkj,mul_zero]
  have orth : (∑ r ∈ I, y r * conj (y r)) = ∑ r ∈ I, y r * conj (x r) := by
    conv_lhs =>
      arg 2
      ext r
      rhs
      unfold y
    simp only [map_sub,map_sum,map_mul,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := I) (t := K)]
    refine sub_eq_self.mpr (sum_eq_zero fun j hj => ?_)
    simp_rw [mul_left_comm (y _) (conj (c j)),← mul_sum,hy j hj,mul_zero]
  have e : (∑ r ∈ I, y r * conj (x r)) =
      (D:ℂ) - (∑ j ∈ K, (weight I D x (W j):ℂ)) * (D:ℂ) := by
    unfold y
    simp_rw [sub_mul,sum_mul,mul_assoc]
    rw [sum_sub_distrib,hx,sum_comm (s := I) (t := K)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,show (weight I D x (W j):ℂ) = c j * conj (c j) from (Complex.mul_conj _).symm,
      mul_assoc]
    congr 1
    unfold c
    rw [map_div₀,map_natCast,div_mul_cancel₀ _ hd',map_sum]
    simp [mul_comm]
  have pos : 0 ≤ (∑ r ∈ I, y r * conj (y r)).re := by
    simp only [Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [orth,e,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re] at pos
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using sub_nonneg.mp pos)
    (by exact_mod_cast hd : (0:ℝ) < D)

private theorem weighted {ι : Type} (S : Finset ι) (w b : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i ≤ 1) (p : ℝ) (hp : 2 < p) :
    |∑ i ∈ S, w i * b i|^p ≤ ∑ i ∈ S, w i * |b i|^p := by
  have ha : |∑ i ∈ S, w i * b i| ≤ ∑ i ∈ S, w i * |b i| := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact sum_congr rfl fun i h => by rw [abs_mul,abs_of_nonneg (hw i h)]
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)) ?_
  have h := (convexOn_rpow (show 1 ≤ p by linarith)).map_add_sum_le
    (p := fun i => |b i|) hw (sub_add_cancel 1 _) (fun i _ => abs_nonneg (b i))
    (sub_nonneg.mpr hs) (show (0:ℝ) ∈ Set.Ici 0 by simp)
  simpa only [smul_eq_mul,Real.zero_rpow (show p ≠ 0 by linarith),mul_zero,zero_add] using h

private theorem step_H3R1_H2 : StepH3R1.S2 := by
  intro p hp I D hd K E b W V hw hv B
  let w (n j) := weight I D (V n) (W j)
  have row (n) (hn : n ∈ E) : ∑ j ∈ K, w n j ≤ 1 :=
    weights_sum I D hd K W hw (V n) (by simpa using hv n hn n hn)
  have col (j) (hj : j ∈ K) : ∑ n ∈ E, w n j ≤ 1 := by
    unfold w
    simp_rw [weight_swap I D _ (W j)]
    exact weights_sum I D hd E V hv (W j) (by simpa using hw j hj j hj)
  have e (n) : (∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2 =
      ((∑ j ∈ K, w n j * b j:ℝ):ℂ) := by
    unfold B
    simp_rw [sum_mul]
    conv_lhs =>
      lhs
      arg 2
      ext r
      rw [sum_comm]
    rw [sum_comm,sum_div,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    unfold w weight
    rw [Complex.ofReal_mul,← Complex.mul_conj,map_div₀,map_natCast,map_sum,div_mul_div_comm,
      ← pow_two,div_mul_eq_mul_div,sum_mul_sum,sum_mul]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [map_mul,starRingEnd_self_apply]
    ring
  simp_rw [e,Complex.ofReal_re]
  refine le_trans (sum_le_sum (fun n hn => weighted K (w n) b
    (fun j _ => Complex.normSq_nonneg _) (row n hn) p hp)) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (col j hj)

end H3R1H2Sec

section H4R1Sec

/-!
An elementary parity comparison reduces sharpness to the ordinary
discrete Hilbert transform. In the equal-parity blocks the kernel
recurs at half scale. The opposite-parity blocks are half shifts.
-/

namespace StepH4R1
open OMA.S_arxiv_2210_00027 Finset

/-- Restrict the transform estimate to arbitrary finite intervals. -/
private def S1 : Prop := ∀ p : ℝ, 2 < p → ∀ C ∈ boundConstants p,
    ∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p

/-- Parity comparison in all dyadic dimensions, with the convention that
division by zero on the diagonal contributes zero. -/
private def S2 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p) →
    ∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p

/-- Classical sharp lower bound for the unshifted discrete Hilbert transform. -/
private def S3 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p) → hilbertNorm p ≤ C

theorem main : S1 → S2 → S3 → StepR1H2R1.S4 := by
  intro finite parity sharp p hp C hC
  exact sharp p hp C hC.1 (parity p hp C hC.1 (finite p hp C hC))

end StepH4R1

end H4R1Sec

section H4R1H1Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem step_H4R1_H1 : StepH4R1.S1 := by
  intro p hp C hC m x b
  let S := (range m).image (fun j : ℕ => (j:ℤ))
  let a : ℤ →₀ ℝ := Finsupp.onFinset S (fun j => if j ∈ S then x j.toNat else 0)
    (by intro j hj; by_contra h; simp [h] at hj)
  have ss : a.support ⊆ S := Finsupp.support_onFinset_subset
  have ha (j : ℕ) (hj : j ∈ range m) : a j = x j := by
    have mem : (j:ℤ) ∈ S := mem_image.mpr ⟨j,hj,rfl⟩
    simp [a,mem]
  have sum (g : ℤ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
      a.sum g = ∑ j ∈ range m, g j (x j) := by
    rw [Finsupp.sum_of_support_subset a ss g (fun i _ => hg i)]
    unfold S
    rw [sum_image (Nat.cast_injective (R := ℤ)).injOn]
    exact sum_congr rfl fun j hj => by rw [ha j hj]
  obtain ⟨hs,hu⟩ := hC.2 a
  have r := (hs.sum_le_tsum ((range m).image (fun i : ℕ => (i:ℤ) + b))
    (fun i _ => by positivity)).trans hu
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega),
    sum (fun _ x => |x| ^ p) (by intro; simp [Real.zero_rpow (by linarith : p ≠ 0)])] at r
  refine le_trans (le_of_eq ?_) r
  apply sum_congr rfl
  intro i _
  rw [R,sum _ (by intro; simp)]
  push_cast <;> rfl

end H4R1H1Sec

section H4R1H2Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem parity_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*2), f i =
    (∑ i ∈ range m, f (i*2)) + ∑ i ∈ range m, f (i*2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,show m*2+2 = m*2+1+1 from rfl,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    ring

private theorem avg_sum {p : ℝ} (hp : 2 < p) (m : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range m, |(f i + g i)/2| ^ p) ≤
      ((∑ i ∈ range m, |f i| ^ p) + ∑ i ∈ range m, |g i| ^ p)/2 := by
  rw [← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro i _
  have h := (convexOn_rpow (show 1 ≤ p by linarith)).2 (x := |f i|) (y := |g i|)
    (abs_nonneg (f i)) (abs_nonneg (g i)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (show 0 ≤ p by linarith))
    (h.trans_eq (by ring))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (f i) (g i)]

private theorem step_H4R1_H2 : StepH4R1.S2 := by
  intro p hp C hC hs r
  induction r with
  | zero =>
    intro x
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  | succ r ih =>
    intro x
    rw [pow_succ,parity_sum,parity_sum (2^r) (fun j => |x j| ^ p)]
    let m : ℕ := 2^r
    let a (j : ℕ) := x (j*2)
    let b (j : ℕ) := x (j*2+1)
    let H (y : ℕ → ℝ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / ((i:ℝ) - (j:ℝ))
    let P (y : ℕ → ℝ) (k : ℤ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / (((i:ℝ) + (k:ℝ) - (j:ℝ)) + 1/2)
    let L (i : ℕ) := 1 / Real.pi * ∑ j ∈ range (m*2), x j / ((i:ℝ) - (j:ℝ))
    have ev (i) : L (i*2) = (H a i + P b (-1) i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2 - j*2 = 2 * (i-j:ℝ) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2 - (j*2+1) = 2 * ((i:ℝ) + -1 - j + 1/2) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    have od (i) : L (i*2+1) = (H b i + P a 0 i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2+1 - j*2 = 2 * ((i:ℝ) + 0 - j + 1/2) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2+1 - (j*2+1) = 2 * (i-j:ℝ) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    let B (y : ℕ → ℝ) := C^p * ∑ j ∈ range m, |y j|^p
    change (∑ i ∈ range m, |L (i*2)| ^ p) + (∑ i ∈ range m, |L (i*2+1)| ^ p) ≤ _
    simp_rw [ev,od]
    rw [mul_add]
    refine le_trans (add_le_add (avg_sum hp m (H a) (P b (-1)))
      (avg_sum hp m (H b) (P a 0))) ?_
    have h₁ : (∑ i ∈ range m, |H a i| ^ p) ≤ B a := ih a
    have h₂ : (∑ i ∈ range m, |H b i| ^ p) ≤ B b := ih b
    have h₃ : (∑ i ∈ range m, |P b (-1) i| ^ p) ≤ B b := hs m b (-1)
    have h₄ : (∑ i ∈ range m, |P a 0 i| ^ p) ≤ B a := hs m a 0
    change _ ≤ B a + B b
    linarith

end H4R1H2Sec

section H4R1H3Sec

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped Topology

private theorem grow {D E : ℕ → ℝ} {a b : ℝ} (hd : Tendsto D atTop atTop)
    (hab : b < a) (h : ∀ᶠ n in atTop, a * (D (n+1) - D n) ≤ E (n+1) - E n) :
    ∀ᶠ n in atTop, b * D n < E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have aux (n) (hn : N ≤ n) : a * (D n - D N) ≤ E n - E N := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih => linarith [hN k hk]
  filter_upwards [eventually_ge_atTop N,hd.eventually
    (eventually_gt_atTop ((a * D N - E N) / (a-b)))] with n hn hm
  have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hm
  linarith [aux n hn]

private theorem power_sum (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ((i:ℝ)+1)^(t-1)) / ((n:ℝ)+1)^t)
      atTop (𝓝 (1/t)) := by
  let D (n : ℕ) := ((n:ℝ)+1)^t
  let E (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)^(t-1)
  have dn (n) : 0 < D n := by unfold D; positivity
  have dlim : Tendsto D atTop atTop :=
    (tendsto_rpow_atTop ht).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall fun n => ne_of_gt (by positivity : 0 < 1 / ((n:ℝ)+1))⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let A (n : ℕ) := (D (n+1)-D n) / (E (n+1)-E n)
  have de (n) : E (n+1)-E n = ((n:ℝ)+1)^(t-1) := by simp [E,sum_range_succ]
  have dp (n) : 0 < E (n+1) - E n := by rw [de]; positivity
  have lim : Tendsto A atTop (𝓝 t) := by
    have r := (Real.hasDerivAt_rpow_const (x := 1) (p := t)
      (Or.inl one_ne_zero)).tendsto_slope_zero.comp hlim
    simp only [Function.comp_def,smul_eq_mul,Real.one_rpow,mul_one] at r
    refine r.congr' (Eventually.of_forall fun n => ?_)
    unfold A
    rw [de]
    unfold D
    push_cast
    set u := (n:ℝ) + 1
    have hu : 0 < u := by unfold u; positivity
    rw [show 1 + 1/u = (u+1)/u by field_simp, Real.div_rpow (by positivity) hu.le,
      Real.rpow_sub_one hu.ne']
    field_simp
  change Tendsto (fun n => E n / D n) _ _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have aux : ∀ᶠ n in atTop, a * (D (n+1)-D n) ≤ E (n+1)-E n := by
      filter_upwards [(lim.const_mul a).eventually (gt_mem_nhds ((lt_div_iff₀ ht).mp ha'))] with n hn
      change a * ((D (n+1)-D n) / (E (n+1)-E n)) < 1 at hn
      rw [← mul_div_assoc,div_lt_iff₀ (dp n),one_mul] at hn
      exact hn.le
    exact (grow dlim ha aux).mono fun n hn => (lt_div_iff₀ (dn n)).mpr hn
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have aux : ∀ᶠ n in atTop, -a * (D (n+1)-D n) ≤ -E (n+1) - -E n := by
      filter_upwards [(lim.const_mul a).eventually (lt_mem_nhds ((div_lt_iff₀ ht).mp ha))] with n hn
      change 1 < a * ((D (n+1)-D n) / (E (n+1)-E n)) at hn
      rw [← mul_div_assoc,lt_div_iff₀ (dp n),one_mul] at hn
      linarith
    filter_upwards [grow (E := fun n => -E n) dlim (neg_lt_neg ha') aux] with n hn
    rw [div_lt_iff₀ (dn n)]
    linarith

private theorem partial_cot (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    Tendsto (fun m : ℕ => 2 * ∑ k ∈ range (m+1),
      (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s))) atTop
      (𝓝 (Real.pi * Real.cot (Real.pi * (s/2)))) := by
  let x := s / 2
  have hx : (x:ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n,hn⟩
    have e : (n:ℝ) = x := by exact_mod_cast hn
    unfold x at e
    have h : (0:ℝ) < n := by linarith
    have g : (n:ℝ) < 1 := by linarith
    have : (0:ℤ) < n := by exact_mod_cast h
    have : n < 1 := by exact_mod_cast g
    omega
  let A (k : ℕ) := 1 / (x + (k:ℝ))
  let B (k : ℕ) := 1 / ((k:ℝ) + 1 - x)
  have hc : Tendsto (fun m => ∑ k ∈ range m, (A (k+1) - B k)) atTop
      (𝓝 (Real.pi * Real.cot (Real.pi*x) - 1/x)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_logDeriv_euler_cot_sub hx)
    have tr (k) : cotTerm x k = ((A (k+1) - B k : ℝ):ℂ) := by
      unfold cotTerm A B
      push_cast
      rw [show (x:ℂ) - (k+1) = -(k+1-(x:ℂ)) by ring,div_neg]
      ring
    simp only [Function.comp_def,tr,← Complex.ofReal_sum,Complex.ofReal_re,← Complex.ofReal_mul,
      ← Complex.ofReal_cot,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub] at h
    exact h
  have hb : Tendsto B atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-x)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h := (hc.const_add (1/x)).sub hb
  rw [sub_zero,add_sub_cancel] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [sum_sub_distrib]
  conv_rhs =>
    rw [sum_sub_distrib,mul_sub,mul_sum,mul_sum,sum_range_succ',sum_range_succ]
  have aa (k : ℕ) : 2 * (1 / (2*(k:ℝ)+s)) = A k := by
    unfold A x
    rw [show 2*(k:ℝ)+s = 2*(s/2+k) by ring,← mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  have bb (k : ℕ) : 2 * (1 / (2*(k:ℝ)+2-s)) = B k := by
    unfold B x
    rw [show 2*(k:ℝ)+2-s = 2*((k:ℝ)+1-s/2) by ring,← mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simp_rw [aa,bb]
  rw [show A 0 = 1/x by simp [A]]
  ring

private noncomputable def pairTerm (s i j : ℝ) :=
  i^(s-1) * (j^(-s)/(j-i) + j^(-s)/(j+i))

private theorem pair_bound (s : ℝ) (hu : s < 1) (i n : ℝ) (hi : 0 < i)
    (hin : i < n) (m : ℕ) :
    2 * (∑ k ∈ range m, (i^(2*(k:ℝ)+s-1) / n^(2*(k:ℝ)+s) -
      i^(2*(k:ℝ)+2-s-1) / n^(2*(k:ℝ)+2-s))) ≤
      n * (pairTerm s i n + pairTerm s n i) := by
  have hn := hi.trans hin
  let r := i/n
  have hr : 0 < r := div_pos hi hn
  have h1 : r < 1 := (div_lt_one hn).mpr hin
  have h2 : 0 < 1-r^2 := by nlinarith
  have eq (a : ℝ) (k : ℕ) :
      i^(2*(k:ℝ)+a-1) / n^(2*(k:ℝ)+a) = (r^2)^k * (r^(a-1) / n) := by
    rw [add_sub_assoc,Real.rpow_add hi,Real.rpow_add hn,← pow_mul,
      ← Real.rpow_natCast]
    push_cast
    unfold r
    rw [Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,Real.rpow_sub_one hn.ne']
    field_simp
  have val : n * (pairTerm s i n + pairTerm s n i) =
      2 * (1/(1-r^2) * (r^(s-1)/n - r^(2-s-1)/n)) := by
    unfold pairTerm r
    rw [show 2-s-1 = 1-s by ring,Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,
      Real.rpow_sub_one hn.ne',Real.rpow_sub_one hi.ne',Real.rpow_sub hn,Real.rpow_sub hi,
      Real.rpow_one,Real.rpow_one,Real.rpow_neg hi.le,Real.rpow_neg hn.le]
    have hni := sub_pos.mpr hin
    have hij := sub_ne_zero.mpr hin.ne
    have hsq : 0 < n^2 - i^2 := by nlinarith
    field_simp
    ring
  simp_rw [eq s,show ∀ k : ℕ, 2*(k:ℝ)+2-s = 2*k+(2-s) from fun k => by ring,
    eq (2-s),← mul_sub]
  rw [← sum_mul,val]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right
  · rw [le_div_iff₀ h2,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  · apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr h1.le (by linarith)) hn.le

private noncomputable def testEnergy (s : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, pairTerm s (i+1) (j+1)

private theorem inc_bound (s : ℝ) (hu : s < 1) (n m : ℕ) :
    2 * (∑ k ∈ range m, ((∑ i ∈ range n, ((i:ℝ)+1)^(2*(k:ℝ)+s-1)) / ((n:ℝ)+1)^(2*(k:ℝ)+s) -
      (∑ i ∈ range n, ((i:ℝ)+1)^(2*(k:ℝ)+2-s-1)) / ((n:ℝ)+1)^(2*(k:ℝ)+2-s))) ≤
      ((n:ℝ)+1) * (testEnergy s (n+1) - testEnergy s n) := by
  let f (i j : ℕ) := pairTerm s (i+1) (j+1)
  have e : testEnergy s (n+1) - testEnergy s n =
      (∑ i ∈ range n, (f i n + f n i)) + f n n := by
    change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j) - _ = _
    rw [sum_range_succ]
    simp_rw [sum_range_succ,sum_add_distrib]
    unfold testEnergy f
    ring
  have pos : 0 ≤ f n n := by
    unfold f pairTerm
    rw [sub_self,div_zero,zero_add]
    positivity
  simp_rw [sum_div,← sum_sub_distrib]
  rw [sum_comm,mul_sum,e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pos) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact pair_bound s hu _ _ (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right (mem_range.mp hi) 1) m

private theorem energy_low (s : ℝ) (hs : 0 < s) (hu : s < 1) (C : ℝ)
    (bound : ∀ n : ℕ, testEnergy s n ≤ C * ∑ i ∈ range n, 1 / ((i:ℝ)+1)) :
    Real.pi * Real.cot (Real.pi * (s/2)) ≤ C := by
  apply le_of_tendsto (partial_cot s hs hu)
  apply Eventually.of_forall
  intro m
  let l := 2 * ∑ k ∈ range (m+1), (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s))
  let v (n : ℕ) (a : ℝ) := (∑ i ∈ range n, ((i:ℝ)+1)^(a-1)) / ((n:ℝ)+1)^a
  let f (n : ℕ) := 2 * ∑ k ∈ range (m+1), (v n (2*k+s) - v n (2*k+2-s))
  have hf : Tendsto f atTop (𝓝 l) := by
    unfold f l
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_)
    exact (power_sum (2*k+s) (by positivity)).sub
      (power_sum (2*k+2-s) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  change l ≤ C
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  let D (n : ℕ) := ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have he : ∀ᶠ n in atTop, a * (D (n+1)-D n) ≤ testEnergy s (n+1) - testEnergy s n := by
    filter_upwards [hf.eventually (lt_mem_nhds ha')] with n hn
    have low := (le_of_lt hn).trans (inc_bound s hu n (m+1))
    unfold D
    rw [sum_range_succ,add_sub_cancel_left,mul_one_div,div_le_iff₀ (by positivity)]
    exact low.trans_eq (mul_comm _ _)
  obtain ⟨n,hn⟩ := (grow Real.tendsto_sum_range_one_div_nat_succ_atTop ha he).exists
  exact (not_lt_of_ge (bound n)) hn

private noncomputable def mirror (n : ℕ) (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then u (n-1-i) else if n < i ∧ i ≤ 2*n then v (i-n-1) else 0

private theorem mirror_sum (n m : ℕ) (hm : 2*n < m) (u v : ℕ → ℝ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ range m, g i (mirror n u v i)) =
    (∑ i ∈ range n, g (n-1-i) (u i)) + ∑ i ∈ range n, g (n+1+i) (v i) := by
  let f (i) := g i (mirror n u v i)
  have he : (∑ i ∈ range (n+1+n), f i) = ∑ i ∈ range m, f i := by
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ h
    simp only [mem_range] at h
    simp [f,mirror,show ¬i < n by omega,show ¬i ≤ 2*n by omega,hg]
  have hn : f n = 0 := by simp [f,mirror,hg]
  rw [← he,sum_range_add f (n+1),sum_range_succ,hn,add_zero,← sum_range_reflect f n]
  congr 1
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    simp [f,mirror,show n-1-i < n by omega,show n-1-(n-1-i) = i by omega]
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    simp [f,mirror,show ¬n+1+i < n by omega,show n < n+1+i by omega,
      show n+1+i ≤ 2*n by omega,show n+1+i-n-1 = i by omega]

private theorem mirror_mass (n m : ℕ) (hm : 2*n < m)
    (u v : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hu : ∀ i, |u i| ^ p = 1 / ((i:ℝ)+1)) (hv : ∀ i, |v i| = |u i|) :
    (∑ i ∈ range m, |mirror n u v i| ^ p) = 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1) := by
  rw [mirror_sum n m hm u v (fun _ x => |x|^p) (by intro; simp [Real.zero_rpow hp.ne'])]
  simp_rw [hv,hu,two_mul]

private theorem mirror_form (n m : ℕ) (hm : 2*n < m) (s : ℝ) :
    let u (j : ℕ) := ((j:ℝ)+1)^(-s)
    let v (i : ℕ) := ((i:ℝ)+1)^(s-1)
    let x := mirror n u (fun j => -u j)
    let y := mirror n v v
    (∑ i ∈ range m, y i * (1 / Real.pi * ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ)))) =
      2 * (1 / Real.pi * testEnergy s n) := by
  intro u v x y
  let F (i : ℕ) := ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ))
  have split (i : ℕ) : F i =
      (∑ j ∈ range n, u j / ((i:ℝ) - ((n-1-j:ℕ):ℝ))) +
      ∑ j ∈ range n, -u j / ((i:ℝ) - ((n+1+j:ℕ):ℝ)) :=
    mirror_sum n m hm _ _ (fun j a => a / ((i:ℝ) - (j:ℝ))) (by simp)
  have he (i : ℕ) (hi : i ∈ range n) (k : ℕ) (h : k = n-1-i ∨ k = n+1+i) :
      v i * (1 / Real.pi * F k) =
        1 / Real.pi * ∑ j ∈ range n, pairTerm s (i+1) (j+1) := by
    rw [split,← sum_add_distrib,mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have ci (l : ℕ) (hl : l < n) :
        ((n-1-l:ℕ):ℝ) = n - ((l:ℝ)+1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [ci j (mem_range.mp hj)]
    unfold pairTerm v u
    rcases h with rfl | rfl
    · rw [ci i (mem_range.mp hi)]
      push_cast
      rw [show (n:ℝ) - (i+1) - (n - (j+1)) = (j+1:ℝ) - (i+1) by ring,
        show (n:ℝ) - (i+1) - (n+1+j) = -((j+1:ℝ) + (i+1)) by ring,neg_div_neg_eq]
      ring
    · push_cast
      rw [show (n:ℝ)+1+i - (n-(j+1)) = (j+1:ℝ) + (i+1) by ring,
        show (n:ℝ)+1+i - (n+1+j) = -((j+1:ℝ) - (i+1)) by ring,neg_div_neg_eq]
      ring
  rw [mirror_sum n m hm v v (fun i a => a * (1 / Real.pi * F i)) (by simp),two_mul]
  unfold testEnergy
  rw [mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i h => he i h _ (Or.inl rfl)))
    (sum_congr rfl (fun i h => he i h _ (Or.inr rfl)))

private theorem step_H4R1_H3 : StepH4R1.S3 := by
  intro p hp C hC h
  have hp0 : 0 < p := by linarith
  let s := 1/p
  let q := Real.conjExponent p
  have hs : 0 < s := by unfold s; positivity
  have hu : s < 1 := (div_lt_one hp0).mpr (by linarith)
  have hc : Real.HolderConjugate p q :=
    Real.HolderConjugate.conjExponent (by linarith)
  have he : s + 1/q = 1 := by simpa only [s,one_div] using hc.inv_add_inv_eq_one
  have hq : 0 < q := by
    have h' : 0 < 1/q := by linarith
    exact one_div_pos.mp h'
  rw [hilbertNorm,if_neg (not_le.mpr hp),one_div,Real.tan_eq_sin_div_cos,inv_div,
    ← Real.cot_eq_cos_div_sin,show Real.pi / (2*p) = Real.pi * (s/2) by unfold s; ring]
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply energy_low s hs hu
  intro n
  let m := 2^(2*n)
  have hm : 2*n < m := Nat.lt_two_pow_self
  let u (j : ℕ) := ((j:ℝ)+1)^(-s)
  let v (i : ℕ) := ((i:ℝ)+1)^(s-1)
  let x := mirror n u (fun j => -u j)
  let y := mirror n v v
  let F (i : ℕ) := 1 / Real.pi * ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ))
  let T := 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have ht : 0 ≤ T := by unfold T; positivity
  have hx : (∑ i ∈ range m, |x i|^p) = T := by
    refine mirror_mass n m hm _ _ _ hp0 ?_ (fun _ => abs_neg _)
    intro i
    unfold u
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show -s*p = -1 by unfold s; field_simp,Real.rpow_neg_one,one_div]
  have hy : (∑ i ∈ range m, |y i|^q) = T := by
    refine mirror_mass n m hm _ _ _ hq ?_ (fun _ => rfl)
    intro i
    unfold v
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show (s-1)*q = -1 by rw [show s-1 = -(1/q) by linarith]; field_simp,
      Real.rpow_neg_one,one_div]
  have hf : (∑ i ∈ range m, |F i| ^ p) ≤ C ^ p * T := by rw [← hx]; exact h (2*n) x
  have a : (∑ i ∈ range m, |F i|^p) ^ (1 / p) ≤ C * T^(1/p) := by
    apply (Real.rpow_le_rpow (by positivity) hf hs.le).trans_eq
    rw [Real.mul_rpow (by positivity) ht,← Real.rpow_mul hC,mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have b : 2 * (1 / Real.pi * testEnergy s n) ≤ C * T := by
    rw [← mirror_form n m hm s]
    refine le_trans (Real.inner_le_Lp_mul_Lq (range m) y F hc.symm) ?_
    rw [hy]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ T^(1/q))).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add_of_nonneg ht (by positivity) (by positivity),
      show 1/q+1/p=1 by unfold s at he; linarith,Real.rpow_one]
  unfold T at b
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ Real.pi_pos] at b
  linarith

end H4R1H3Sec


/-!
Reduction R1 of arxiv-2210.00027.R1.H2.R1.H3.R1.H3 (finite-dimensional nilpotent Schatten-p
inequality for p > 2).

Splits the finite nilpotent Schatten-p comparison into:
  H1: exact 2D Schatten-p trace integral representation of the logarithmic determinant defect Psi
      for Hermitian pairs (A, B) with A + i B nilpotent;
  H2: superharmonic Pichorides transfer inequality on Psi for elliptic nilpotent Hermitian pairs.

Proves main : H1 -> H2 -> H3 via the 2d x 2d elliptic nilpotent dilation
  A_eps = [[A, eps I], [eps I, -A]],  B_eps = [[B, i eps I], [-i eps I, -B]],
Weyl eigenvalue continuity as eps -> 0+, and spectral-coordinate transfer.
-/

namespace StepDilation
open Real Finset Filter
open scoped ComplexConjugate Matrix Topology

private lemma quadForm_le_frob {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤
      √(∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * ‖v‖ ^ 2 := by
  have h1 : ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤
      ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖) := by
    rw [Fintype.sum_prod_type]
    calc ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖
        ≤ ∑ i : Fin d, ‖∑ j : Fin d, conj (v i) * M i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖conj (v i) * M i j * v j‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]; ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖M p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
  have hv_sq : √(∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2) = ‖v‖ ^ 2 := by
    have hsum : ∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2 = (‖v‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hnorm : ∑ i : Fin d, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ∑ j : Fin d, (‖v i‖ * ‖v j‖) ^ 2
          = (∑ i : Fin d, ‖v i‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (‖v‖ ^ 2) ^ 2 := by rw [hnorm]; ring
    rw [hsum, Real.sqrt_sq (sq_nonneg _)]
  have hM_sq : √(∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) = √(∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
  rw [hM_sq, hv_sq] at hCS
  exact le_trans h1 hCS

private lemma hermitian_quadForm_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, conj (v i) * H i j * v j) =
      ∑ k : Fin d, ((hH.eigenvalues k : ℝ) : ℂ) *
        ((‖@inner ℂ _ _ (hH.eigenvectorBasis k) v‖ ^ 2 : ℝ) : ℂ) := by
  let b := hH.eigenvectorBasis
  have hv_inner : (∑ i : Fin d, ∑ j : Fin d, conj (v i) * H i j * v j) =
      @inner ℂ _ _ v (WithLp.toLp 2 (H.mulVec v.ofLp)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hv_inner]
  have hrep : v = ∑ k : Fin d, (@inner ℂ _ _ (b k) v) • b k := (b.sum_repr' v).symm
  have hHv : WithLp.toLp 2 (H.mulVec v.ofLp) =
      ∑ k : Fin d, ((@inner ℂ _ _ (b k) v) * (hH.eigenvalues k : ℂ)) • b k := by
    ext i
    conv_lhs => rw [hrep]
    have hmul : H.mulVec (∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k)).ofLp =
        ∑ k : Fin d, ((@inner ℂ _ _ (b k) v) * (hH.eigenvalues k : ℂ)) • (b k).ofLp := by
      have hof : (∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k)).ofLp =
          ∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k).ofLp := by ext r; simp
      rw [hof, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul]
      have heig : H.mulVec (b k).ofLp = (hH.eigenvalues k : ℂ) • (b k).ofLp :=
        hH.mulVec_eigenvectorBasis k
      rw [heig, smul_smul]
    simpa using congrFun hmul i
  rw [hHv, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconj : @inner ℂ _ _ v (b k) = conj (@inner ℂ _ _ (b k) v) := (inner_conj_symm _ _).symm
  rw [inner_smul_right, hconj]
  have hsq : conj (@inner ℂ _ _ (b k) v) * @inner ℂ _ _ (b k) v =
      ((‖@inner ℂ _ _ (b k) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination (hH.eigenvalues k : ℂ) * hsq

private lemma weyl_sortedEig_raw {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (k : Fin d) :
    |(hP.add hQ).eigenvalues (Tuple.sort (hP.add hQ).eigenvalues k) -
      hP.eigenvalues (Tuple.sort hP.eigenvalues k)| ≤
      √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
  have hone : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (hA.add hB).eigenvalues (Tuple.sort (hA.add hB).eigenvalues k) ≤
        hA.eigenvalues (Tuple.sort hA.eigenvalues k) + √(∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
    intro A B hA hB
    set hAB := hA.add hB
    let bA := hA.eigenvectorBasis
    let bAB := hAB.eigenvectorBasis
    let σ := Tuple.sort hA.eigenvalues
    let τ := Tuple.sort hAB.eigenvalues
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
      Submodule.span ℂ (Set.range fun j : {j : Fin d // j ≤ k} => bA (σ j.1))
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
      Submodule.span ℂ (Set.range fun j : {j : Fin d // k ≤ j} => bAB (τ j.1))
    have hliU : LinearIndependent ℂ (fun j : {j : Fin d // j ≤ k} => bA (σ j.1)) :=
      (bA.orthonormal.comp _ (σ.injective.comp Subtype.val_injective)).linearIndependent
    have hliW : LinearIndependent ℂ (fun j : {j : Fin d // k ≤ j} => bAB (τ j.1)) :=
      (bAB.orthonormal.comp _ (τ.injective.comp Subtype.val_injective)).linearIndependent
    have hdimU : Module.finrank ℂ U = Fintype.card {j : Fin d // j ≤ k} := finrank_span_eq_card hliU
    have hdimW : Module.finrank ℂ W = Fintype.card {j : Fin d // k ≤ j} := finrank_span_eq_card hliW
    have hcard_sum : Fintype.card {j : Fin d // j ≤ k} + Fintype.card {j : Fin d // k ≤ j} = d + 1 := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have hunion : Finset.univ.filter (fun j : Fin d => j ≤ k) ∪
          Finset.univ.filter (fun j : Fin d => k ≤ j) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_total j k
      have hinter : Finset.univ.filter (fun j : Fin d => j ≤ k) ∩
          Finset.univ.filter (fun j : Fin d => k ≤ j) = {k} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (le_antisymm_iff (a := j) (b := k)).symm
      have hcu := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun j : Fin d => j ≤ k))
        (Finset.univ.filter (fun j : Fin d => k ≤ j))
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcu
      exact hcu.symm
    have hdim_tot : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) := by
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hsup_le : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≤ d :=
        (Submodule.finrank_le _).trans_eq hdim_tot
      omega
    obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))), z ≠ 0 := by
      by_contra h; push Not at h
      have hbot : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) = ⊥ := by rw [Submodule.eq_bot_iff]; exact h
      rw [hbot, finrank_bot] at hinf_pos; exact lt_irrefl 0 hinf_pos
    have hzU : z ∈ U := hz_mem.1; have hzW : z ∈ W := hz_mem.2
    have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hU_orth : ∀ m : Fin d, k < m → @inner ℂ _ _ (bA (σ m)) z = 0 := fun m hm => by
      refine Submodule.span_induction (p := fun v _ => @inner ℂ _ _ (bA (σ m)) v = 0) ?_ ?_ ?_ ?_ hzU
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact bA.orthonormal.2 fun h => (lt_of_le_of_lt hj hm).ne (σ.injective h).symm
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hW_orth : ∀ m : Fin d, m < k → @inner ℂ _ _ (bAB (τ m)) z = 0 := fun m hm => by
      refine Submodule.span_induction (p := fun v _ => @inner ℂ _ _ (bAB (τ m)) v = 0) ?_ ?_ ?_ ?_ hzW
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact bAB.orthonormal.2 fun h => (lt_of_lt_of_le hm hj).ne (τ.injective h)
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hA_le : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * A i j * z j).re ≤
        hA.eigenvalues (σ k) * ‖z‖ ^ 2 := by
      rw [hermitian_quadForm_eq hA z, Complex.re_sum]
      simp_rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← Equiv.sum_comp σ (fun m => hA.eigenvalues m * ‖@inner ℂ _ _ (bA m) z‖ ^ 2)]
      have hparseval : ∑ m : Fin d, ‖@inner ℂ _ _ (bA (σ m)) z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Equiv.sum_comp σ (fun m => ‖@inner ℂ _ _ (bA m) z‖ ^ 2)]
        simpa using bA.sum_sq_norm_inner_right z
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hmk : m ≤ k
      · exact mul_le_mul_of_nonneg_right (Tuple.monotone_sort hA.eigenvalues hmk) (sq_nonneg _)
      · push Not at hmk; rw [hU_orth m hmk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hAB_ge : hAB.eigenvalues (τ k) * ‖z‖ ^ 2 ≤
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * (A + B) i j * z j).re := by
      rw [hermitian_quadForm_eq hAB z, Complex.re_sum]
      simp_rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← Equiv.sum_comp τ (fun m => hAB.eigenvalues m * ‖@inner ℂ _ _ (bAB m) z‖ ^ 2)]
      have hparseval : ∑ m : Fin d, ‖@inner ℂ _ _ (bAB (τ m)) z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Equiv.sum_comp τ (fun m => ‖@inner ℂ _ _ (bAB m) z‖ ^ 2)]
        simpa using bAB.sum_sq_norm_inner_right z
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hkm : k ≤ m
      · exact mul_le_mul_of_nonneg_right (Tuple.monotone_sort hAB.eigenvalues hkm) (sq_nonneg _)
      · push Not at hkm; rw [hW_orth m hkm, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hB_le : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * B i j * z j).re ≤
        √(∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) * ‖z‖ ^ 2 :=
      le_trans (Complex.re_le_norm _) (quadForm_le_frob B z)
    have hadd_re : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * (A + B) i j * z j).re =
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * A i j * z j).re +
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * B i j * z j).re := by
      rw [← Complex.add_re]; congr 1
      simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    exact le_of_mul_le_mul_right (by linarith) hnorm_pos
  have hcongr : ∀ {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      X = Y → hX.eigenvalues (Tuple.sort hX.eigenvalues k) = hY.eigenvalues (Tuple.sort hY.eigenvalues k) := by
    intro X Y hX hY h; subst h; rfl
  rw [abs_le]
  constructor
  · have h2 := hone (P + Q) (-Q) (hP.add hQ) hQ.neg
    have hPQ_eq := hcongr ((hP.add hQ).add hQ.neg) hP (add_neg_cancel_right P Q)
    have hneg : √(∑ i : Fin d, ∑ j : Fin d, ‖(-Q) i j‖ ^ 2) = √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hPQ_eq, hneg] at h2; linarith
  · linarith [hone P Q hP hQ]

private lemma charpoly_hermitian_eq_prod_raw {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    H.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
  let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
  have hQ_unit : Qᴴ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
    have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
        @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
  have hQ_isUnit : IsUnit Q.det := by
    have h1 := congrArg Matrix.det hQ_unit
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  have hHQ : H * Q = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
    rw [heig, Complex.real_smul]; ring
  have hQ_sim : Q⁻¹ * H * Q = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul]
  have hsim : (Q⁻¹ * H * Q).charpoly = H.charpoly := by
    rw [Matrix.charpoly_mul_comm (Q⁻¹ * H) Q, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q hQ_isUnit, Matrix.one_mul]
  rw [← hsim, hQ_sim, Matrix.charpoly, Matrix.charmatrix]
  have hdiag_eq : Matrix.scalar (Fin d) Polynomial.X -
      Polynomial.C.mapMatrix (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) =
      Matrix.diagonal (fun j => Polynomial.X - Polynomial.C (hH.eigenvalues j : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hdiag_eq, Matrix.det_diagonal]

private lemma vecNormSq_hermitian_mulVec_raw {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (u : Fin n → ℂ) :
    ((∑ i : Fin n, ‖(H *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin n, conj (u i) * ((H * H) *ᵥ u) i := by
  push_cast
  have hconj : ∀ k : Fin n, ((‖(H *ᵥ u) k‖ : ℂ) ^ 2) = conj ((H *ᵥ u) k) * (H *ᵥ u) k := fun k =>
    (Complex.conj_mul' ((H *ᵥ u) k)).symm
  simp_rw [hconj, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hik : conj (H k i) = H i k := by
    have := congrFun (congrFun hH.eq i) k
    simpa [Matrix.conjTranspose_apply] using this
  rw [hik]; ring


/-- Given the finite nilpotent Schatten-p bound for Hermitian matrices A, B with det(A + i B - w I) = (-w)^d,
derive the spectral-coordinate H3 statement. -/
private lemma h3_of_nilpotent_schatten_bound
    (hbound : ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
      (∑ i : Fin d, |hB.eigenvalues i| ^ p) ≤
        ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p * ∑ i : Fin d, |hA.eigenvalues i| ^ p) :
    ∀ p : ℝ, 2 < p → ∀ I : Finset (ℕ × Bool), ∀ D : ℕ, 0 < D →
      ∀ o : ℕ × Bool → ℕ, ∀ S : Finset (ℤ × Bool), ∀ c : ℤ × Bool → ℝ,
      ∀ U : ℤ × Bool → ℕ × Bool → ℂ,
      (∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ I, U j r * conj (U k r)) = if j = k then (D : ℂ) else 0) →
      let A (r s) := (∑ j ∈ S, (c j : ℂ) * conj (U j r) * U j s)
      (∀ r ∈ I, ∀ s ∈ I, o r = o s → A r s = 0) →
      ∃ (K : Finset (ℤ × Bool)) (b : ℤ × Bool → ℝ) (W : ℤ × Bool → ℕ × Bool → ℂ),
      (∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) = if j = k then (D : ℂ) else 0) ∧
      (∀ r ∈ I, ∀ s ∈ I,
        (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s =
          (∑ j ∈ K, (b j : ℂ) * conj (W j r) * W j s)) ∧
      (∑ j ∈ K, |b j| ^ p) ≤ ((1 / Real.tan (Real.pi / (2 * p))) ^ p) * ∑ j ∈ S, |c j| ^ p := by
  intro p hp I D hD o S c U hU A hdiag
  set d : ℕ := I.card
  let e : Fin d ≃ {r // r ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let Amat : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ((D : ℂ)⁻¹) * A (e i).1 (e j).1
  let Bmat : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
    (if o (e j).1 < o (e i).1 then -Complex.I else if o (e i).1 < o (e j).1 then Complex.I else 0) *
      Amat i j
  have hA_herm : Amat.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp only [Amat, Matrix.of_apply, A, RCLike.star_def, map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, Complex.conj_ofReal, Complex.conj_conj]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hB_herm : Bmat.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    have hAij : conj (Amat j i) = Amat i j := by
      have := congrFun (congrFun hA_herm.eq i) j
      rw [Matrix.conjTranspose_apply] at this
      exact this
    simp only [Bmat, Matrix.of_apply, RCLike.star_def, map_mul, hAij]
    congr 1
    rcases lt_trichotomy (o (e j).1) (o (e i).1) with h1 | h1 | h1
    · rw [if_pos h1, if_neg (not_lt.mpr h1.le), if_pos h1]; simp
    · simp [h1]
    · rw [if_neg (not_lt.mpr h1.le), if_pos h1, if_neg (not_lt.mpr h1.le), if_pos h1]; simp
  -- Prove det(Amat + I • Bmat - w • 1) = (-w)^d by sorting indices by o(e i)
  have hdet : ∀ w : ℂ, (Amat + Complex.I • Bmat - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d := by
    intro w
    set N := Amat + Complex.I • Bmat
    have hN_zero : ∀ i j : Fin d, o (e i).1 ≤ o (e j).1 → N i j = 0 := by
      intro i j hij
      dsimp only [N]
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Bmat, Matrix.of_apply]
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hA0 : A (e i).1 (e j).1 = 0 := hdiag (e i).1 (e i).2 (e j).1 (e j).2 heq
        simp [Amat, Matrix.of_apply, hA0]
      · rw [if_neg (not_lt.mpr hij), if_pos hlt]
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        linear_combination Amat i j * hI2
    let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i : Fin d => o (e i).1)
    have hσ_mono : Monotone (fun i : Fin d => o (e (σ i)).1) :=
      Tuple.monotone_sort (fun i : Fin d => o (e i).1)
    set M := (N - w • (1 : Matrix (Fin d) (Fin d) ℂ)).submatrix σ σ
    have hdet_eq : (N - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = M.det :=
      (Matrix.det_submatrix_equiv_self σ _).symm
    have htri : M.BlockTriangular (OrderDual.toDual : Fin d → (Fin d)ᵒᵈ) := by
      intro i j hij
      have hlt : i < j := hij
      have hle : o (e (σ i)).1 ≤ o (e (σ j)).1 := hσ_mono hlt.le
      dsimp only [M]
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rw [hN_zero (σ i) (σ j) hle, if_neg (σ.injective.ne hlt.ne), mul_zero, sub_zero]
    rw [hdet_eq, Matrix.det_of_lowerTriangular M htri]
    have hdiag_M : ∀ i : Fin d, M i i = -w := by
      intro i
      dsimp only [M]
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, mul_one]
      rw [hN_zero (σ i) (σ i) le_rfl, zero_sub]
    simp_rw [hdiag_M]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Compute ∑ i, |hA_herm.eigenvalues i|^p = ∑ j ∈ S, |c j|^p via charpoly roots
  have hA_schatten : ∑ i : Fin d, |hA_herm.eigenvalues i| ^ p = ∑ j ∈ S, |c j| ^ p := by
    let u : S → EuclideanSpace ℂ (Fin d) := fun k =>
      WithLp.toLp 2 (fun i : Fin d => ((Real.sqrt D : ℝ) : ℂ)⁻¹ * conj (U k.1 (e i).1))
    have hu_orth : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro j k
      rw [PiLp.inner_apply]
      have hsum : ∑ i : Fin d, @inner ℂ _ _ (u j i) (u k i) =
          ((D : ℂ)⁻¹) * ∑ r ∈ I, U j.1 r * conj (U k.1 r) := by
        have hstep : ∑ i : Fin d, @inner ℂ _ _ (u j i) (u k i) =
            ((D : ℂ)⁻¹) * ∑ i : Fin d, U j.1 (e i).1 * conj (U k.1 (e i).1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, RCLike.inner_apply, WithLp.ofLp_toLp, map_mul, map_inv₀,
            Complex.conj_ofReal, Complex.conj_conj]
          have hsq : ((Real.sqrt D : ℝ) : ℂ)⁻¹ * ((Real.sqrt D : ℝ) : ℂ)⁻¹ = ((D : ℂ)⁻¹) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le, Complex.ofReal_natCast]
          linear_combination U j.1 (e i).1 * conj (U k.1 (e i).1) * hsq
        rw [hstep]
        congr 1
        rw [← Finset.sum_attach I (fun r => U j.1 r * conj (U k.1 r))]
        exact Equiv.sum_comp e (fun r : {r // r ∈ I} => U j.1 r.1 * conj (U k.1 r.1))
      rw [hsum, hU j.1 j.2 k.1 k.2]
      by_cases hjk : j = k
      · subst hjk; simp [hD_ne]
      · have hval : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
        simp [hjk, hval]
    have hA_mul_u : ∀ k : S, WithLp.toLp 2 (Amat.mulVec (u k).ofLp) = (c k.1 : ℂ) • u k := by
      intro k
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Amat, Matrix.of_apply, A, u]
      have hswap : ∑ m : Fin d, ((D : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * U j (e m).1) *
            (((Real.sqrt D : ℝ) : ℂ)⁻¹ * conj (U k.1 (e m).1)) =
          ((Real.sqrt D : ℝ) : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) *
            ((D : ℂ)⁻¹ * ∑ m : Fin d, U j (e m).1 * conj (U k.1 (e m).1)) := by
        rw [Finset.mul_sum]
        have h1 : ∀ m : Fin d,
            ((D : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * U j (e m).1) *
              (((Real.sqrt D : ℝ) : ℂ)⁻¹ * conj (U k.1 (e m).1)) =
            ∑ j ∈ S, ((Real.sqrt D : ℝ) : ℂ)⁻¹ * ((c j : ℂ) * conj (U j (e i).1) *
              ((D : ℂ)⁻¹ * (U j (e m).1 * conj (U k.1 (e m).1)))) := by
          intro m; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hswap]
      have hinner : ∀ j ∈ S, (D : ℂ)⁻¹ * ∑ m : Fin d, U j (e m).1 * conj (U k.1 (e m).1) =
          if j = k.1 then 1 else 0 := by
        intro j hj
        have hsum_e : ∑ m : Fin d, U j (e m).1 * conj (U k.1 (e m).1) =
            ∑ r ∈ I, U j r * conj (U k.1 r) := by
          rw [← Finset.sum_attach I (fun r => U j r * conj (U k.1 r))]
          exact Equiv.sum_comp e (fun r : {r // r ∈ I} => U j r.1 * conj (U k.1 r.1))
        rw [hsum_e, hU j hj k.1 k.2]
        split_ifs <;> simp [hD_ne]
      have hcollapse : ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) *
            ((D : ℂ)⁻¹ * ∑ m : Fin d, U j (e m).1 * conj (U k.1 (e m).1)) =
          (c k.1 : ℂ) * conj (U k.1 (e i).1) := by
        have hcongr : ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) *
              ((D : ℂ)⁻¹ * ∑ m : Fin d, U j (e m).1 * conj (U k.1 (e m).1)) =
            ∑ j ∈ S, if j = k.1 then (c k.1 : ℂ) * conj (U k.1 (e i).1) else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hinner j hj]; split_ifs with h <;> simp [h]
        rw [hcongr, Finset.sum_ite_eq' S k.1, if_pos k.2]
      rw [hcollapse]; ring
    have hA_mul_orth : ∀ v : EuclideanSpace ℂ (Fin d),
        (∀ k : S, @inner ℂ _ _ (u k) v = 0) → Amat.mulVec v.ofLp = 0 := by
      intro v hv
      ext i
      simp only [Matrix.mulVec, dotProduct, Amat, Matrix.of_apply, A, Pi.zero_apply]
      have hswap : ∑ m : Fin d, ((D : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * U j (e m).1) * v m =
          (D : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * ∑ m : Fin d, U j (e m).1 * v m := by
        rw [Finset.mul_sum]
        have h1 : ∀ m : Fin d,
            ((D : ℂ)⁻¹ * ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * U j (e m).1) * v m =
            ∑ j ∈ S, (D : ℂ)⁻¹ * ((c j : ℂ) * conj (U j (e i).1) * (U j (e m).1 * v m)) := by
          intro m; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hswap]
      have hzero : ∀ j ∈ S, ∑ m : Fin d, U j (e m).1 * v m = 0 := by
        intro j hj
        have h0 := hv ⟨j, hj⟩
        rw [PiLp.inner_apply] at h0
        have hfact : ∑ m : Fin d, @inner ℂ _ _ (u ⟨j, hj⟩ m) (v m) =
            ((Real.sqrt D : ℝ) : ℂ)⁻¹ * ∑ m : Fin d, U j (e m).1 * v m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [u, RCLike.inner_apply, WithLp.ofLp_toLp, map_mul, map_inv₀,
            Complex.conj_ofReal, Complex.conj_conj]
          ring
        rw [hfact] at h0
        have hsqrt_ne : ((Real.sqrt D : ℝ) : ℂ)⁻¹ ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne')
        exact (mul_eq_zero.mp h0).resolve_left hsqrt_ne
      have hsum0 : ∑ j ∈ S, (c j : ℂ) * conj (U j (e i).1) * ∑ m : Fin d, U j (e m).1 * v m = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzero j hj, mul_zero]
      rw [hsum0, mul_zero]
    -- Extend {u_k | k ∈ S} to an orthonormal basis of EuclideanSpace ℂ (Fin d)
    let Usub : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range u)
    let bOrth := stdOrthonormalBasis ℂ (Usubᗮ)
    let ι := S ⊕ Fin (Module.finrank ℂ (Usubᗮ))
    let fB : ι → EuclideanSpace ℂ (Fin d) := Sum.elim u (fun j => (bOrth j).1)
    have hfB_orth : Orthonormal ℂ fB := by
      rw [orthonormal_iff_ite]
      rintro (j | j) (k | k)
      · simp only [fB, Sum.elim_inl]
        have hjk_eq := orthonormal_iff_ite.mp hu_orth j k
        by_cases hjk : j = k
        · subst hjk; simpa using hjk_eq
        · rw [if_neg (by intro h; injection h with h'; exact hjk h')]
          simpa [hjk] using hjk_eq
      · simp only [fB, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact (Submodule.mem_orthogonal Usub _).mp (bOrth k).2 (u j) (Submodule.subset_span ⟨j, rfl⟩)
      · simp only [fB, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm]
        have h0 := (Submodule.mem_orthogonal Usub _).mp (bOrth j).2 (u k) (Submodule.subset_span ⟨k, rfl⟩)
        rw [h0, map_zero]
      · simp only [fB, Sum.elim_inr]
        have hjk_eq : @inner ℂ _ _ (bOrth j).1 (bOrth k).1 = if j = k then 1 else 0 :=
          orthonormal_iff_ite.mp bOrth.orthonormal j k
        by_cases hjk : j = k
        · subst hjk; simpa using hjk_eq
        · rw [if_neg (by intro h; injection h with h'; exact hjk h')]
          simpa [hjk] using hjk_eq
    have hcard_ι : Fintype.card ι = d := by
      rw [Fintype.card_sum, Fintype.card_fin]
      have hdimU : Module.finrank ℂ Usub = Fintype.card S :=
        finrank_span_eq_card hu_orth.linearIndependent
      have hsum_dim := Submodule.finrank_add_finrank_orthogonal Usub
      rw [hdimU, finrank_euclideanSpace, Fintype.card_fin] at hsum_dim
      exact hsum_dim
    -- Build unitary transition matrix P whose columns are fB (via Fin d ≃ ι)
    let eι : Fin d ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
    let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => fB (eι j) i
    have hP_unit : Pᴴ * P = 1 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, RCLike.star_def]
      have hinner : ∑ i : Fin d, conj (fB (eι j) i) * fB (eι k) i =
          @inner ℂ _ _ (fB (eι j)) (fB (eι k)) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp hfB_orth (eι j) (eι k)]
      simp [eι.injective.eq_iff]
    let diagVal : Fin d → ℂ := fun j =>
      match eι j with
      | Sum.inl k => (c k.1 : ℂ)
      | Sum.inr _ => 0
    have hAP : Amat * P = P * Matrix.diagonal diagVal := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [P, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hmul : (∑ m : Fin d, Amat i m * fB (eι j) m) = (Amat.mulVec (fB (eι j)).ofLp) i := rfl
      rw [hmul]
      cases h : eι j with
      | inl k =>
        have hcol := congrFun (congrArg WithLp.ofLp (hA_mul_u k)) i
        simp only [fB, Sum.elim_inl, diagVal, h] at hcol ⊢
        rw [hcol]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      | inr k =>
        have horth : ∀ m : S, @inner ℂ _ _ (u m) (bOrth k).1 = 0 := fun m =>
          (Submodule.mem_orthogonal Usub _).mp (bOrth k).2 (u m) (Submodule.subset_span ⟨m, rfl⟩)
        have hcol := congrFun (hA_mul_orth (bOrth k).1 horth) i
        simp only [fB, Sum.elim_inr, diagVal, h, Pi.zero_apply] at hcol ⊢
        rw [hcol, mul_zero]
    -- Compare charpoly of Amat via P and via hA_herm.eigenvectorBasis!
    have hP_isUnit : IsUnit P.det := by
      have h1 := congrArg Matrix.det hP_unit
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
    have hP_sim : P⁻¹ * Amat * P = Matrix.diagonal diagVal := by
      rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_isUnit, Matrix.one_mul]
    have hchar_diag_fn : ∀ (v : Fin d → ℂ),
        (Matrix.diagonal v).charpoly = ∏ j : Fin d, (Polynomial.X - Polynomial.C (v j)) := by
      intro v
      rw [Matrix.charpoly, Matrix.charmatrix]
      have hdiag_eq : Matrix.scalar (Fin d) Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal v) =
          Matrix.diagonal (fun j => Polynomial.X - Polynomial.C (v j)) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [hdiag_eq, Matrix.det_diagonal]
    have hchar_diag : Amat.charpoly = ∏ j : Fin d, (Polynomial.X - Polynomial.C (diagVal j)) := by
      have hsim : (P⁻¹ * Amat * P).charpoly = Amat.charpoly := by
        rw [Matrix.charpoly_mul_comm (P⁻¹ * Amat) P, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv P hP_isUnit, Matrix.one_mul]
      rw [← hsim, hP_sim, hchar_diag_fn]
    have hchar_eig : Amat.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hA_herm.eigenvalues i : ℂ)) := by
      let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hA_herm.eigenvectorBasis j i
      have hQ_unit : Qᴴ * Q = 1 := by
        ext j k
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
        have hinner : ∑ i : Fin d, conj (hA_herm.eigenvectorBasis j i) * hA_herm.eigenvectorBasis k i =
            @inner ℂ _ _ (hA_herm.eigenvectorBasis j) (hA_herm.eigenvectorBasis k) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp hA_herm.eigenvectorBasis.orthonormal j k]
      have hQ_isUnit : IsUnit Q.det := by
        have h1 := congrArg Matrix.det hQ_unit
        rw [Matrix.det_mul, Matrix.det_one] at h1
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
      have hAQ : Amat * Q = Q * Matrix.diagonal (fun i => (hA_herm.eigenvalues i : ℂ)) := by
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have heig := congrFun (hA_herm.mulVec_eigenvectorBasis j) i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
        rw [heig, Complex.real_smul]; ring
      have hQ_sim : Q⁻¹ * Amat * Q = Matrix.diagonal (fun i => (hA_herm.eigenvalues i : ℂ)) := by
        rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul]
      have hsim : (Q⁻¹ * Amat * Q).charpoly = Amat.charpoly := by
        rw [Matrix.charpoly_mul_comm (Q⁻¹ * Amat) Q, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Q hQ_isUnit, Matrix.one_mul]
      rw [← hsim, hQ_sim, hchar_diag_fn]
    -- Compare roots multisets!
    have hroots : (Finset.univ.val.map fun i : Fin d => (hA_herm.eigenvalues i : ℂ)) =
        (Finset.univ.val.map diagVal) := by
      have hprod_roots : ∀ (f : Fin d → ℂ),
          (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
        intro f
        have hne : ∀ i : Fin d, Polynomial.X - Polynomial.C (f i) ≠ 0 := fun i =>
          Polynomial.X_sub_C_ne_zero (f i)
        rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ
          (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)]
        simp [Polynomial.roots_X_sub_C]
      rw [← hprod_roots (fun i => (hA_herm.eigenvalues i : ℂ)), ← hchar_eig, hchar_diag, hprod_roots]
    have hsum_norm : ∑ i : Fin d, ‖(hA_herm.eigenvalues i : ℂ)‖ ^ p = ∑ j : Fin d, ‖diagVal j‖ ^ p := by
      have hmap := congrArg (fun m : Multiset ℂ => (m.map fun z => ‖z‖ ^ p).sum) hroots
      simp only [Multiset.map_map, Function.comp_def] at hmap
      exact hmap
    have hLHS : ∑ i : Fin d, |hA_herm.eigenvalues i| ^ p = ∑ i : Fin d, ‖(hA_herm.eigenvalues i : ℂ)‖ ^ p := by
      refine Finset.sum_congr rfl fun i _ => by simp
    have hRHS : ∑ j : Fin d, ‖diagVal j‖ ^ p = ∑ k ∈ S, |c k| ^ p := by
      rw [← Equiv.sum_comp eι.symm (fun j => ‖diagVal j‖ ^ p)]
      have hsimp : ∑ x : ι, ‖diagVal (eι.symm x)‖ ^ p =
          (∑ k : S, |c k.1| ^ p) + ∑ _ : Fin (Module.finrank ℂ (Usubᗮ)), (0 : ℝ) := by
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [diagVal]
        · refine Finset.sum_congr rfl fun _ _ => ?_
          simp [diagVal, Real.zero_rpow (by linarith : p ≠ 0)]
      rw [hsimp, Finset.sum_const_zero, add_zero]
      exact Finset.sum_coe_sort S (fun k => |c k| ^ p)
    rw [hLHS, hsum_norm, hRHS]
  -- Now construct K, b, W from hB_herm
  let K : Finset (ℤ × Bool) := (Finset.range d).image (fun k : ℕ => ((k : ℤ), false))
  let b : ℤ × Bool → ℝ := fun z =>
    if h : 0 ≤ z.1 ∧ z.1.toNat < d then hB_herm.eigenvalues ⟨z.1.toNat, h.2⟩ else 0
  let W : ℤ × Bool → ℕ × Bool → ℂ := fun z r =>
    if h : (0 ≤ z.1 ∧ z.1.toNat < d) ∧ r ∈ I then
      ((Real.sqrt D : ℝ) : ℂ) * conj (hB_herm.eigenvectorBasis ⟨z.1.toNat, h.1.2⟩ (e.symm ⟨r, h.2⟩))
    else 0
  refine ⟨K, b, W, ?_, ?_, ?_⟩
  · -- Orthogonality of W
    intro j hj k hk
    simp only [K, Finset.mem_image, Finset.mem_range] at hj hk
    obtain ⟨m, hm, rfl⟩ := hj
    obtain ⟨n, hn, rfl⟩ := hk
    have hsum_e : ∑ r ∈ I, W ((m : ℤ), false) r * conj (W ((n : ℤ), false) r) =
        ∑ i : Fin d, W ((m : ℤ), false) (e i).1 * conj (W ((n : ℤ), false) (e i).1) := by
      rw [← Finset.sum_attach I (fun r => W ((m : ℤ), false) r * conj (W ((n : ℤ), false) r))]
      exact (Equiv.sum_comp e (fun r : {r // r ∈ I} =>
        W ((m : ℤ), false) r.1 * conj (W ((n : ℤ), false) r.1))).symm
    rw [hsum_e]
    have hstep : ∑ i : Fin d, W ((m : ℤ), false) (e i).1 * conj (W ((n : ℤ), false) (e i).1) =
        (D : ℂ) * @inner ℂ _ _ (hB_herm.eigenvectorBasis ⟨m, hm⟩) (hB_herm.eigenvectorBasis ⟨n, hn⟩) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm' : (0 ≤ ((m : ℤ), false).1 ∧ ((m : ℤ), false).1.toNat < d) ∧ (e i).1 ∈ I :=
        ⟨⟨Int.natCast_nonneg m, by simpa using hm⟩, (e i).2⟩
      have hn' : (0 ≤ ((n : ℤ), false).1 ∧ ((n : ℤ), false).1.toNat < d) ∧ (e i).1 ∈ I :=
        ⟨⟨Int.natCast_nonneg n, by simpa using hn⟩, (e i).2⟩
      dsimp only [W]
      rw [dif_pos hm', dif_pos hn', e.symm_apply_apply]
      have hsq : ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le, Complex.ofReal_natCast]
      have hfin_m : (⟨((m : ℤ), false).1.toNat, hm'.1.2⟩ : Fin d) = ⟨m, hm⟩ := by ext; simp
      have hfin_n : (⟨((n : ℤ), false).1.toNat, hn'.1.2⟩ : Fin d) = ⟨n, hn⟩ := by ext; simp
      rw [hfin_m, hfin_n]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, RCLike.inner_apply]
      linear_combination
        conj (hB_herm.eigenvectorBasis ⟨m, hm⟩ i) * hB_herm.eigenvectorBasis ⟨n, hn⟩ i * hsq
    rw [hstep, orthonormal_iff_ite.mp hB_herm.eigenvectorBasis.orthonormal]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne_pair : ((m : ℤ), false) ≠ ((n : ℤ), false) := by intro h; apply hmn; injection h with h1; exact_mod_cast h1
      have hne_fin : (⟨m, hm⟩ : Fin d) ≠ ⟨n, hn⟩ := fun h => hmn (congrArg Fin.val h)
      simp [hne_pair, hne_fin]
  · -- Spectral reconstruction of B
    intro r hr s hs
    set i : Fin d := e.symm ⟨r, hr⟩
    set j : Fin d := e.symm ⟨s, hs⟩
    have hei : (e i).1 = r := congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
    have hej : (e j).1 = s := congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)
    have hLHS : (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s =
        (D : ℂ) * Bmat i j := by
      simp only [Bmat, Amat, Matrix.of_apply]
      rw [hei, hej]
      field_simp [hD_ne]
    rw [hLHS]
    have hsum_K : ∑ z ∈ K, (b z : ℂ) * conj (W z r) * W z s =
        (D : ℂ) * ∑ k : Fin d, (hB_herm.eigenvalues k : ℂ) *
          hB_herm.eigenvectorBasis k i * conj (hB_herm.eigenvectorBasis k j) := by
      rw [Finset.sum_image (fun a _ b _ h => by injection h with h1; exact_mod_cast h1),
        Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : 0 ≤ ((k.1 : ℤ), false).1 ∧ ((k.1 : ℤ), false).1.toNat < d :=
        ⟨Int.natCast_nonneg k.1, by simpa using k.2⟩
      have hkr : (0 ≤ ((k.1 : ℤ), false).1 ∧ ((k.1 : ℤ), false).1.toNat < d) ∧ r ∈ I := ⟨hk1, hr⟩
      have hks : (0 ≤ ((k.1 : ℤ), false).1 ∧ ((k.1 : ℤ), false).1.toNat < d) ∧ s ∈ I := ⟨hk1, hs⟩
      have hfin : (⟨((k.1 : ℤ), false).1.toNat, hk1.2⟩ : Fin d) = k := by ext; simp
      dsimp only [b, W]
      rw [dif_pos hk1, dif_pos hkr, dif_pos hks, hfin]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      have hsq : ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le, Complex.ofReal_natCast]
      change (hB_herm.eigenvalues k : ℂ) *
          (((Real.sqrt D : ℝ) : ℂ) * hB_herm.eigenvectorBasis k i) *
          (((Real.sqrt D : ℝ) : ℂ) * conj (hB_herm.eigenvectorBasis k j)) =
        (D : ℂ) * ((hB_herm.eigenvalues k : ℂ) *
          hB_herm.eigenvectorBasis k i * conj (hB_herm.eigenvectorBasis k j))
      linear_combination (hB_herm.eigenvalues k : ℂ) *
        hB_herm.eigenvectorBasis k i * conj (hB_herm.eigenvectorBasis k j) * hsq
    rw [hsum_K]
    congr 1
    -- Exact spectral decomposition: Bmat i j = ∑ k, eig_k * v_k i * conj (v_k j)
    let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r k => hB_herm.eigenvectorBasis k r
    have hQ_unit : Qᴴ * Q = 1 := by
      ext m n
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
      have hinner : ∑ r : Fin d, conj (hB_herm.eigenvectorBasis m r) * hB_herm.eigenvectorBasis n r =
          @inner ℂ _ _ (hB_herm.eigenvectorBasis m) (hB_herm.eigenvectorBasis n) := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ => by simp [RCLike.inner_apply, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp hB_herm.eigenvectorBasis.orthonormal m n]
    have hQ_isUnit : IsUnit Q.det := by
      have h1 := congrArg Matrix.det hQ_unit
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
    have hQ_inv : Qᴴ = Q⁻¹ := by
      calc Qᴴ = Qᴴ * 1 := (Matrix.mul_one Qᴴ).symm
        _ = Qᴴ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQ_isUnit]
        _ = (Qᴴ * Q) * Q⁻¹ := (Matrix.mul_assoc Qᴴ Q Q⁻¹).symm
        _ = Q⁻¹ := by rw [hQ_unit, Matrix.one_mul]
    have hQQH : Q * Qᴴ = 1 := by rw [hQ_inv, Matrix.mul_nonsing_inv Q hQ_isUnit]
    have hBQ : Bmat * Q = Q * Matrix.diagonal (fun k => (hB_herm.eigenvalues k : ℂ)) := by
      ext r k
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have heig := congrFun (hB_herm.mulVec_eigenvectorBasis k) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
      rw [heig, Complex.real_smul]; ring
    have hB_eq : Bmat = Q * Matrix.diagonal (fun k => (hB_herm.eigenvalues k : ℂ)) * Qᴴ := by
      calc Bmat = Bmat * 1 := (Matrix.mul_one Bmat).symm
        _ = Bmat * (Q * Qᴴ) := by rw [hQQH]
        _ = (Bmat * Q) * Qᴴ := (Matrix.mul_assoc Bmat Q Qᴴ).symm
        _ = Q * Matrix.diagonal (fun k => (hB_herm.eigenvalues k : ℂ)) * Qᴴ := by rw [hBQ]
    conv_lhs => rw [hB_eq]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def]
    ring
  · -- Norm bound
    have hsum_b : ∑ z ∈ K, |b z| ^ p = ∑ k : Fin d, |hB_herm.eigenvalues k| ^ p := by
      rw [Finset.sum_image (fun a _ b _ h => by injection h with h1; exact_mod_cast h1),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : 0 ≤ ((k.1 : ℤ), false).1 ∧ ((k.1 : ℤ), false).1.toNat < d :=
        ⟨Int.natCast_nonneg k.1, by simpa using k.2⟩
      have hfin : (⟨((k.1 : ℤ), false).1.toNat, hk1.2⟩ : Fin d) = k := by ext; simp
      dsimp only [b]
      rw [dif_pos hk1, hfin]
    rw [hsum_b, ← hA_schatten, one_div]
    exact hbound p hp d Amat Bmat hA_herm hB_herm hdet


set_option maxHeartbeats 600000 in
private lemma nilpotent_schatten_bound_of_reps
    (h1 :
  ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
    let Psi : ℝ → ℝ → ℝ := fun x y =>
      if x = 0 ∧ y = 0 then 0
      else
        (d : ℝ) * Real.log 2 +
          (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖((Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B -
              ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
          ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2))) =
      ∑ k : Fin d, |hA.eigenvalues k| ^ p ∧
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))) =
      ∑ k : Fin d, |hB.eigenvalues k| ^ p)
    (h2 :
  ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℝ, ∀ u : Fin d → ℂ,
      ε ^ 2 * (a ^ 2 + b ^ 2) * (∑ i : Fin d, ‖u i‖ ^ 2) ≤
        ∑ i : Fin d, ‖(((b : ℂ) • A - (a : ℂ) • B) *ᵥ u) i‖ ^ 2) →
    let Psi : ℝ → ℝ → ℝ := fun x y =>
      if x = 0 ∧ y = 0 then 0
      else
        (d : ℝ) * Real.log 2 +
          (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖((Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B -
              ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
          ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))) ≤
      ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p *
        ((1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2))))) :
    ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
      (∑ i : Fin d, |hB.eigenvalues i| ^ p) ≤
        ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p * ∑ i : Fin d, |hA.eigenvalues i| ^ p := by
  intro p hp d A B hA hB hdet
  let block2 : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin (d + d)) (Fin (d + d)) ℂ := fun M₁₁ M₁₂ M₂₁ M₂₂ =>
    Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)
  have hblk_add : ∀ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂,
      block2 A₁ B₁ C₁ D₁ + block2 A₂ B₂ C₂ D₂ = block2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) :=
    fun _ _ _ _ _ _ _ _ => by dsimp only [block2]; rw [← map_add, Matrix.fromBlocks_add]
  have hblk_smul : ∀ (c : ℂ) A₁ B₁ C₁ D₁,
      c • block2 A₁ B₁ C₁ D₁ = block2 (c • A₁) (c • B₁) (c • C₁) (c • D₁) :=
    fun _ _ _ _ _ => by dsimp only [block2]; rw [← map_smul, Matrix.fromBlocks_smul]
  have hblk_mul : ∀ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂,
      block2 A₁ B₁ C₁ D₁ * block2 A₂ B₂ C₂ D₂ =
        block2 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) :=
    fun _ _ _ _ _ _ _ _ => by dsimp only [block2]; rw [← map_mul, Matrix.fromBlocks_multiply]
  have hblk_one : (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ) = block2 1 0 0 1 := by
    dsimp only [block2]; rw [Matrix.fromBlocks_one, map_one]
  have hblk_conj : ∀ A₁ B₁ C₁ D₁, (block2 A₁ B₁ C₁ D₁)ᴴ = block2 A₁ᴴ C₁ᴴ B₁ᴴ D₁ᴴ := fun A₁ B₁ C₁ D₁ => by
    dsimp only [block2]
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁ C₁ D₁))ᴴ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ᴴ C₁ᴴ B₁ᴴ D₁ᴴ)
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  have hblk_det : ∀ A₁ B₁ C₁ D₁, (block2 A₁ B₁ C₁ D₁).det = (Matrix.fromBlocks A₁ B₁ C₁ D₁).det :=
    fun _ _ _ _ => Matrix.det_reindex_self finSumFinEquiv _
  have hblk_cp : ∀ A₁ B₁ C₁ D₁, (block2 A₁ B₁ C₁ D₁).charpoly = (Matrix.fromBlocks A₁ B₁ C₁ D₁).charpoly :=
    fun _ _ _ _ => Matrix.charpoly_reindex finSumFinEquiv _
  let dilA : ℝ → Matrix (Fin (d + d)) (Fin (d + d)) ℂ := fun ε =>
    block2 A ((ε : ℂ) • 1) ((ε : ℂ) • 1) (-A)
  let dilB : ℝ → Matrix (Fin (d + d)) (Fin (d + d)) ℂ := fun ε =>
    block2 B ((Complex.I * (ε : ℂ)) • 1) ((-(Complex.I * (ε : ℂ))) • 1) (-B)
  have hdilA_herm : ∀ ε : ℝ, (dilA ε).IsHermitian := fun ε => by
    unfold Matrix.IsHermitian; dsimp only [dilA]
    rw [hblk_conj, hA.eq, Matrix.conjTranspose_neg, hA.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hdilB_herm : ∀ ε : ℝ, (dilB ε).IsHermitian := fun ε => by
    unfold Matrix.IsHermitian; dsimp only [dilB]
    rw [hblk_conj, hB.eq, Matrix.conjTranspose_neg, hB.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [RCLike.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
  have hdil_det : ∀ ε : ℝ, ∀ w : ℂ,
      (dilA ε + Complex.I • dilB ε - w • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℂ)).det = (-w) ^ (d + d) := fun ε w => by
    dsimp only [dilA, dilB]
    rw [hblk_smul, hblk_add, hblk_one, hblk_smul, sub_eq_add_neg,
      show -(block2 (w • (1 : Matrix (Fin d) (Fin d) ℂ)) (w • 0) (w • 0) (w • 1)) =
        block2 (-(w • 1)) 0 0 (-(w • 1)) by rw [← neg_one_smul ℂ, hblk_smul]; simp,
      hblk_add]
    have h12 : (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        Complex.I • (Complex.I * (ε : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) + 0 = 0 := by
      rw [add_zero, smul_smul, ← add_smul]
      have : (ε : ℂ) + Complex.I * (Complex.I * (ε : ℂ)) = 0 := by
        calc (ε : ℂ) + Complex.I * (Complex.I * (ε : ℂ))
            = (ε : ℂ) + (Complex.I * Complex.I) * (ε : ℂ) := by ring
          _ = (ε : ℂ) + (-1) * (ε : ℂ) := by rw [Complex.I_mul_I]
          _ = 0 := by ring
      rw [this, zero_smul]
    rw [h12, hblk_det, Matrix.det_fromBlocks_zero₁₂]
    have htop : A + Complex.I • B + -(w • (1 : Matrix (Fin d) (Fin d) ℂ)) = A + Complex.I • B - w • 1 := by
      rw [sub_eq_add_neg]
    have hbot : -A + Complex.I • (-B) + -(w • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        -(A + Complex.I • B - (-w) • 1) := by
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; ring
    rw [htop, hbot, hdet w, Matrix.det_neg, Fintype.card_fin, hdet (-w), neg_neg, ← mul_pow, pow_add]; ring
  have hdil_ellip : ∀ ε : ℝ, ∀ a b : ℝ, ∀ u : Fin (d + d) → ℂ,
      ε ^ 2 * (a ^ 2 + b ^ 2) * (∑ i : Fin (d + d), ‖u i‖ ^ 2) ≤
        ∑ i : Fin (d + d), ‖(((b : ℂ) • dilA ε - (a : ℂ) • dilB ε) *ᵥ u) i‖ ^ 2 := fun ε a b u => by
    let H : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := (b : ℂ) • dilA ε - (a : ℂ) • dilB ε
    have hH : H.IsHermitian := by
      unfold Matrix.IsHermitian; dsimp only [H]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        (hdilA_herm ε).eq, (hdilB_herm ε).eq]
      simp only [RCLike.star_def, Complex.conj_ofReal]
    let S : Matrix (Fin d) (Fin d) ℂ := (b : ℂ) • A - (a : ℂ) • B
    have hS : S.IsHermitian := by
      unfold Matrix.IsHermitian; dsimp only [S]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq, hB.eq]
      simp only [RCLike.star_def, Complex.conj_ofReal]
    let c : ℝ := ε ^ 2 * (a ^ 2 + b ^ 2)
    have hH_sq : H * H = block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1) := by
      have hH_eq : H = block2 S (((ε : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ))) • 1)
          (((ε : ℂ) * ((b : ℂ) + Complex.I * (a : ℂ))) • 1) (-S) := by
        have h11 : (b : ℂ) • A + -((a : ℂ) • B) = S := by dsimp only [S]; rw [sub_eq_add_neg]
        have h12 : (b : ℂ) • ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
            -((a : ℂ) • ((Complex.I * (ε : ℂ)) • 1)) = ((ε : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ))) • 1 := by
          rw [smul_smul, smul_smul, ← neg_smul, ← add_smul]; congr 1; ring
        have h21 : (b : ℂ) • ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
            -((a : ℂ) • ((-(Complex.I * (ε : ℂ))) • 1)) = ((ε : ℂ) * ((b : ℂ) + Complex.I * (a : ℂ))) • 1 := by
          rw [smul_smul, smul_smul, ← neg_smul, ← add_smul]; congr 1; ring
        have h22 : (b : ℂ) • (-A) + -((a : ℂ) • (-B)) = -S := by
          ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, S]; ring
        dsimp only [H, dilA, dilB]
        rw [hblk_smul, hblk_smul, sub_eq_add_neg,
          show -(block2 ((a : ℂ) • B) ((a : ℂ) • ((Complex.I * (ε : ℂ)) • 1))
              ((a : ℂ) • ((-(Complex.I * (ε : ℂ))) • 1)) ((a : ℂ) • (-B))) =
            block2 (-((a : ℂ) • B)) (-((a : ℂ) • ((Complex.I * (ε : ℂ)) • 1)))
              (-((a : ℂ) • ((-(Complex.I * (ε : ℂ))) • 1))) (-((a : ℂ) • (-B))) by
            rw [← neg_one_smul ℂ, hblk_smul]; simp,
          hblk_add, h11, h12, h21, h22]
      rw [hH_eq, hblk_mul]
      have hc_eq : ((ε : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ))) * ((ε : ℂ) * ((b : ℂ) + Complex.I * (a : ℂ))) = (c : ℂ) := by
        dsimp only [c]; push_cast
        calc (ε : ℂ) * ((b : ℂ) - Complex.I * (a : ℂ)) * ((ε : ℂ) * ((b : ℂ) + Complex.I * (a : ℂ)))
            = (ε : ℂ) ^ 2 * ((b : ℂ) ^ 2 - (Complex.I * Complex.I) * (a : ℂ) ^ 2) := by ring
          _ = (ε : ℂ) ^ 2 * ((b : ℂ) ^ 2 - (-1) * (a : ℂ) ^ 2) := by rw [Complex.I_mul_I]
          _ = (ε : ℂ) ^ 2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by ring
      congr 1
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hc_eq]
      · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_neg, add_neg_cancel]
      · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_neg, add_neg_cancel]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm, hc_eq, neg_mul_neg, add_comm]
    let u1 : Fin d → ℂ := fun i => u (finSumFinEquiv (Sum.inl i))
    let u2 : Fin d → ℂ := fun i => u (finSumFinEquiv (Sum.inr i))
    have hu_sum : ∑ i : Fin (d + d), ‖u i‖ ^ 2 = (∑ i : Fin d, ‖u1 i‖ ^ 2) + ∑ i : Fin d, ‖u2 i‖ ^ 2 := by
      rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => ‖u (finSumFinEquiv x)‖ ^ 2) (fun k => by simp),
        Fintype.sum_sum_type]
    have hmul : ∀ i : Fin d,
        ((block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)) *ᵥ u) (finSumFinEquiv (Sum.inl i)) =
          ((S * S) *ᵥ u1) i + (c : ℂ) * u1 i ∧
        ((block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)) *ᵥ u) (finSumFinEquiv (Sum.inr i)) =
          ((S * S) *ᵥ u2) i + (c : ℂ) * u2 i := fun i => by
      constructor
      · simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_equiv finSumFinEquiv.symm _
          (fun x => block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)
            (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv x) * u (finSumFinEquiv x)) (fun k => by simp),
          Fintype.sum_sum_type]
        simp only [block2, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, u1]
        congr 1
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_equiv finSumFinEquiv.symm _
          (fun x => block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)
            (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv x) * u (finSumFinEquiv x)) (fun k => by simp),
          Fintype.sum_sum_type]
        simp only [block2, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, u2]
        congr 1
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hC : ((∑ i : Fin (d + d), ‖(H *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin d, ‖(S *ᵥ u1) i‖ ^ 2 : ℝ) : ℂ) + ((∑ i : Fin d, ‖(S *ᵥ u2) i‖ ^ 2 : ℝ) : ℂ) +
          (c : ℂ) * ((∑ i : Fin (d + d), ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [vecNormSq_hermitian_mulVec_raw hH u, hH_sq]
      rw [Fintype.sum_equiv finSumFinEquiv.symm _
        (fun x => conj (u (finSumFinEquiv x)) *
          ((block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)) *ᵥ u) (finSumFinEquiv x))
        (fun k => by rw [Equiv.apply_symm_apply]), Fintype.sum_sum_type]
      have hL1 : ∑ i : Fin d, conj (u (finSumFinEquiv (Sum.inl i))) *
          ((block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)) *ᵥ u) (finSumFinEquiv (Sum.inl i)) =
          ((∑ i : Fin d, ‖(S *ᵥ u1) i‖ ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((∑ i : Fin d, ‖u1 i‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [(hmul _).1, mul_add, Finset.sum_add_distrib]
        rw [← vecNormSq_hermitian_mulVec_raw hS u1]
        congr 1; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm (conj (u1 i)) (c : ℂ), mul_assoc, Complex.conj_mul']
      have hL2 : ∑ i : Fin d, conj (u (finSumFinEquiv (Sum.inr i))) *
          ((block2 (S * S + (c : ℂ) • 1) 0 0 (S * S + (c : ℂ) • 1)) *ᵥ u) (finSumFinEquiv (Sum.inr i)) =
          ((∑ i : Fin d, ‖(S *ᵥ u2) i‖ ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((∑ i : Fin d, ‖u2 i‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [(hmul _).2, mul_add, Finset.sum_add_distrib]
        rw [← vecNormSq_hermitian_mulVec_raw hS u2]
        congr 1; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm (conj (u2 i)) (c : ℂ), mul_assoc, Complex.conj_mul']
      rw [hL1, hL2, hu_sum]; push_cast; ring
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin d => ‖(S *ᵥ u1) i‖ ^ 2) (fun _ _ => sq_nonneg _),
      Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin d => ‖(S *ᵥ u2) i‖ ^ 2) (fun _ _ => sq_nonneg _)]
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ∑ k : Fin (d + d), |(hdilB_herm ε).eigenvalues k| ^ p ≤
        ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p * ∑ k : Fin (d + d), |(hdilA_herm ε).eigenvalues k| ^ p := fun ε hε => by
    have hrep := h1 p hp (d + d) (dilA ε) (dilB ε) (hdilA_herm ε) (hdilB_herm ε) (hdil_det ε)
    have htr := h2 p hp (d + d) (dilA ε) (dilB ε) (hdilA_herm ε) (hdilB_herm ε) (hdil_det ε)
      ⟨ε, hε, hdil_ellip ε⟩
    dsimp only at hrep htr
    rw [hrep.1, hrep.2] at htr
    exact htr
  have hsum_blk : ∀ (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
      (hH0 : (block2 H 0 0 (-H)).IsHermitian),
      ∑ k : Fin (d + d), |hH0.eigenvalues k| ^ p = 2 * ∑ i : Fin d, |hH.eigenvalues i| ^ p := fun H hH hH0 => by
    have hneg_cp : (-H).charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (-(hH.eigenvalues i) : ℂ)) := by
      refine Polynomial.funext fun z => ?_
      rw [Matrix.eval_charpoly, Polynomial.eval_prod]
      have hmat : Matrix.scalar (Fin d) z - (-H) = -((Matrix.scalar (Fin d) (-z)) - H) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> ring
      rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, charpoly_hermitian_eq_prod_raw hH,
        Polynomial.eval_prod,
        show (-1 : ℂ) ^ d = ∏ _j : Fin d, (-1 : ℂ) by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
    have hH0_cp : (block2 H 0 0 (-H)).charpoly =
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))) *
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (-(hH.eigenvalues i) : ℂ))) := by
      rw [hblk_cp, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_hermitian_eq_prod_raw hH, hneg_cp]
    have hroots_prod : ∀ {m : ℕ} (f : Fin m → ℂ),
        (∏ i : Fin m, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := fun {m} f => by
      have haux : ∀ (s : Finset (Fin m)), (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Polynomial.roots_mul, Polynomial.roots_X_sub_C, ih,
            Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
          exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
      exact haux Finset.univ
    have hroots_eq : Finset.univ.val.map (fun k : Fin (d + d) => (hH0.eigenvalues k : ℂ)) =
        Finset.univ.val.map (fun i : Fin d => (hH.eigenvalues i : ℂ)) +
        Finset.univ.val.map (fun i : Fin d => (-(hH.eigenvalues i) : ℂ)) := by
      rw [← hroots_prod (fun k : Fin (d + d) => (hH0.eigenvalues k : ℂ)), ← charpoly_hermitian_eq_prod_raw hH0,
        hH0_cp, Polynomial.roots_mul, hroots_prod, hroots_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
    have hsum := congrArg (fun m : Multiset ℂ => (m.map (fun z => ‖z‖ ^ p)).sum) hroots_eq
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
      norm_neg, Complex.norm_real, Real.norm_eq_abs] at hsum
    change ∑ k : Fin (d + d), |hH0.eigenvalues k| ^ p =
      (∑ i : Fin d, |hH.eigenvalues i| ^ p) + (∑ i : Fin d, |hH.eigenvalues i| ^ p) at hsum
    linarith
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
  have hε_tend : Tendsto εn atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n => ?_
    dsimp only [εn, Function.comp_def]; rw [one_div]
  have hA0_eq : dilA 0 = block2 A 0 0 (-A) := by dsimp only [dilA]; simp
  have hB0_eq : dilB 0 = block2 B 0 0 (-B) := by dsimp only [dilB]; simp
  have hA0 := hdilA_herm 0; have hB0 := hdilB_herm 0
  have hfrob_off : ∀ (c1 c2 : ℂ), ‖c1‖ = ‖c2‖ →
      √(∑ i : Fin (d + d), ∑ j : Fin (d + d),
        ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 i j‖ ^ 2) ≤ ‖c1‖ * √((d + d : ℕ) : ℝ) := fun c1 c2 hc => by
    have hsum_le : ∑ i : Fin (d + d), ∑ j : Fin (d + d),
        ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 i j‖ ^ 2 ≤ ‖c1‖ ^ 2 * ((d + d : ℕ) : ℝ) := by
      rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => ∑ j : Fin (d + d),
        ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 (finSumFinEquiv x) j‖ ^ 2) (fun k => by rw [Equiv.apply_symm_apply]),
        Fintype.sum_sum_type]
      have hL : ∀ i : Fin d, ∑ j : Fin (d + d), ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 (finSumFinEquiv (Sum.inl i)) j‖ ^ 2 = ‖c1‖ ^ 2 := fun i => by
        rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun y => ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv y)‖ ^ 2)
          (fun k => by rw [Equiv.apply_symm_apply]), Fintype.sum_sum_type]
        simp only [block2, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, apply_ite]
      have hR : ∀ i : Fin d, ∑ j : Fin (d + d), ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 (finSumFinEquiv (Sum.inr i)) j‖ ^ 2 = ‖c1‖ ^ 2 := fun i => by
        rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun y => ‖block2 (0 : Matrix (Fin d) (Fin d) ℂ) (c1 • 1) (c2 • 1) 0 (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv y)‖ ^ 2)
          (fun k => by rw [Equiv.apply_symm_apply]), Fintype.sum_sum_type]
        simp only [block2, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, apply_ite, hc]
      simp_rw [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]; ring_nf; exact le_rfl
    calc _ ≤ √(‖c1‖ ^ 2 * ((d + d : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsum_le
      _ = ‖c1‖ * √((d + d : ℕ) : ℝ) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hcongr_eig : ∀ {X Y : Matrix (Fin (d + d)) (Fin (d + d)) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      X = Y → ∀ k : Fin (d + d), hX.eigenvalues (Tuple.sort hX.eigenvalues k) = hY.eigenvalues (Tuple.sort hY.eigenvalues k) := by
    intro X Y hX hY h k; subst h; rfl
  have hlimA : Tendsto (fun n => ∑ k : Fin (d + d), |(hdilA_herm (εn n)).eigenvalues k| ^ p) atTop
      (𝓝 (∑ k : Fin (d + d), |hA0.eigenvalues k| ^ p)) := by
    have hrewA : (fun n => ∑ k : Fin (d + d), |(hdilA_herm (εn n)).eigenvalues k| ^ p) =
        fun n => ∑ k : Fin (d + d), |(hdilA_herm (εn n)).eigenvalues (Tuple.sort (hdilA_herm (εn n)).eigenvalues k)| ^ p :=
      funext fun n => (Equiv.sum_comp (Tuple.sort (hdilA_herm (εn n)).eigenvalues) (fun j => |(hdilA_herm (εn n)).eigenvalues j| ^ p)).symm
    rw [hrewA, ← Equiv.sum_comp (Tuple.sort hA0.eigenvalues) (fun j => |hA0.eigenvalues j| ^ p)]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    have heig : Tendsto (fun n => (hdilA_herm (εn n)).eigenvalues (Tuple.sort (hdilA_herm (εn n)).eigenvalues k)) atTop
        (𝓝 (hA0.eigenvalues (Tuple.sort hA0.eigenvalues k))) := by
      refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => ?_)
        (by simpa only [zero_mul] using hε_tend.mul_const √((d + d : ℕ) : ℝ)))
      let Q := block2 (0 : Matrix (Fin d) (Fin d) ℂ) ((εn n : ℂ) • 1) ((εn n : ℂ) • 1) 0
      have hQ : Q.IsHermitian := by
        unfold Matrix.IsHermitian; dsimp only [Q]
        rw [hblk_conj, Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp only [RCLike.star_def, Complex.conj_ofReal]
      have hadd : dilA (εn n) = dilA 0 + Q := by dsimp only [dilA, Q]; rw [hblk_add]; simp
      rw [Real.norm_eq_abs, hcongr_eig (hdilA_herm (εn n)) (hA0.add hQ) hadd k]
      have h1' := weyl_sortedEig_raw hA0 hQ k
      have h2' := hfrob_off (εn n : ℂ) (εn n : ℂ) rfl
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε_pos n)] at h2'
      exact le_trans h1' h2'
    exact ((continuous_abs.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p)).continuousAt.tendsto).comp heig
  have hlimB : Tendsto (fun n => ∑ k : Fin (d + d), |(hdilB_herm (εn n)).eigenvalues k| ^ p) atTop
      (𝓝 (∑ k : Fin (d + d), |hB0.eigenvalues k| ^ p)) := by
    have hrewB : (fun n => ∑ k : Fin (d + d), |(hdilB_herm (εn n)).eigenvalues k| ^ p) =
        fun n => ∑ k : Fin (d + d), |(hdilB_herm (εn n)).eigenvalues (Tuple.sort (hdilB_herm (εn n)).eigenvalues k)| ^ p :=
      funext fun n => (Equiv.sum_comp (Tuple.sort (hdilB_herm (εn n)).eigenvalues) (fun j => |(hdilB_herm (εn n)).eigenvalues j| ^ p)).symm
    rw [hrewB, ← Equiv.sum_comp (Tuple.sort hB0.eigenvalues) (fun j => |hB0.eigenvalues j| ^ p)]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    have heig : Tendsto (fun n => (hdilB_herm (εn n)).eigenvalues (Tuple.sort (hdilB_herm (εn n)).eigenvalues k)) atTop
        (𝓝 (hB0.eigenvalues (Tuple.sort hB0.eigenvalues k))) := by
      refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => ?_)
        (by simpa only [zero_mul] using hε_tend.mul_const √((d + d : ℕ) : ℝ)))
      let Q := block2 (0 : Matrix (Fin d) (Fin d) ℂ) ((Complex.I * (εn n : ℂ)) • 1) ((-(Complex.I * (εn n : ℂ))) • 1) 0
      have hQ : Q.IsHermitian := by
        unfold Matrix.IsHermitian; dsimp only [Q]
        rw [hblk_conj, Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp only [RCLike.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
      have hadd : dilB (εn n) = dilB 0 + Q := by dsimp only [dilB, Q]; rw [hblk_add]; simp
      rw [Real.norm_eq_abs, hcongr_eig (hdilB_herm (εn n)) (hB0.add hQ) hadd k]
      have h1' := weyl_sortedEig_raw hB0 hQ k
      have h2' := hfrob_off (Complex.I * (εn n : ℂ)) (-(Complex.I * (εn n : ℂ))) (by rw [norm_neg])
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε_pos n)] at h2'
      exact le_trans h1' h2'
    exact ((continuous_abs.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p)).continuousAt.tendsto).comp heig
  have hle0 : ∑ k : Fin (d + d), |hB0.eigenvalues k| ^ p ≤
      ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p * ∑ k : Fin (d + d), |hA0.eigenvalues k| ^ p :=
    le_of_tendsto_of_tendsto hlimB (hlimA.const_mul (((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p))
      (Filter.Eventually.of_forall fun n => hbound_eps (εn n) (hε_pos n))
  have hA0_sum : ∑ k : Fin (d + d), |hA0.eigenvalues k| ^ p = 2 * ∑ i : Fin d, |hA.eigenvalues i| ^ p := by
    let hA0' : (block2 A 0 0 (-A)).IsHermitian := hA0_eq ▸ hA0
    calc ∑ k : Fin (d + d), |hA0.eigenvalues k| ^ p
        = ∑ k : Fin (d + d), |hA0.eigenvalues (Tuple.sort hA0.eigenvalues k)| ^ p :=
            (Equiv.sum_comp (Tuple.sort hA0.eigenvalues) (fun j => |hA0.eigenvalues j| ^ p)).symm
      _ = ∑ k : Fin (d + d), |hA0'.eigenvalues (Tuple.sort hA0'.eigenvalues k)| ^ p :=
            Finset.sum_congr rfl fun k _ => by rw [hcongr_eig hA0 hA0' hA0_eq k]
      _ = ∑ k : Fin (d + d), |hA0'.eigenvalues k| ^ p :=
            Equiv.sum_comp (Tuple.sort hA0'.eigenvalues) (fun j => |hA0'.eigenvalues j| ^ p)
      _ = 2 * ∑ i : Fin d, |hA.eigenvalues i| ^ p := hsum_blk A hA hA0'
  have hB0_sum : ∑ k : Fin (d + d), |hB0.eigenvalues k| ^ p = 2 * ∑ i : Fin d, |hB.eigenvalues i| ^ p := by
    let hB0' : (block2 B 0 0 (-B)).IsHermitian := hB0_eq ▸ hB0
    calc ∑ k : Fin (d + d), |hB0.eigenvalues k| ^ p
        = ∑ k : Fin (d + d), |hB0.eigenvalues (Tuple.sort hB0.eigenvalues k)| ^ p :=
            (Equiv.sum_comp (Tuple.sort hB0.eigenvalues) (fun j => |hB0.eigenvalues j| ^ p)).symm
      _ = ∑ k : Fin (d + d), |hB0'.eigenvalues (Tuple.sort hB0'.eigenvalues k)| ^ p :=
            Finset.sum_congr rfl fun k _ => by rw [hcongr_eig hB0 hB0' hB0_eq k]
      _ = ∑ k : Fin (d + d), |hB0'.eigenvalues k| ^ p :=
            Equiv.sum_comp (Tuple.sort hB0'.eigenvalues) (fun j => |hB0'.eigenvalues j| ^ p)
      _ = 2 * ∑ i : Fin d, |hB.eigenvalues i| ^ p := hsum_blk B hB hB0'
  rw [hA0_sum, hB0_sum] at hle0
  linarith


end StepDilation
end OMA.R_arxiv_2210_00027_R2_Internals

namespace OMA.R_arxiv_2210_00027_R2
open scoped Matrix

/-- Schatten-p trace integral representation of the logarithmic determinant defect Psi for nilpotent pairs. -/
def H1 : Prop :=
  ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
    let Psi : ℝ → ℝ → ℝ := fun x y =>
      if x = 0 ∧ y = 0 then 0
      else
        (d : ℝ) * Real.log 2 +
          (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖((Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B -
              ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
          ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2))) =
      ∑ k : Fin d, |hA.eigenvalues k| ^ p ∧
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))) =
      ∑ k : Fin d, |hB.eigenvalues k| ^ p

/-- Superharmonic Pichorides transfer inequality on Psi for elliptic nilpotent Hermitian pairs. -/
def H2 : Prop :=
  ∀ (p : ℝ), 2 < p → ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℝ, ∀ u : Fin d → ℂ,
      ε ^ 2 * (a ^ 2 + b ^ 2) * (∑ i : Fin d, ‖u i‖ ^ 2) ≤
        ∑ i : Fin d, ‖(((b : ℂ) • A - (a : ℂ) • B) *ᵥ u) i‖ ^ 2) →
    let Psi : ℝ → ℝ → ℝ := fun x y =>
      if x = 0 ∧ y = 0 then 0
      else
        (d : ℝ) * Real.log 2 +
          (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖((Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B -
              ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
          ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))) ≤
      ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p *
        ((1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2))))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_00027.main := by
  intro h1 h2
  have hH3 : OMA.R_arxiv_2210_00027_R2_Internals.StepH3R1.S3 := by
    intro p hp I D hD o S c U hU A hdiag
    rcases OMA.R_arxiv_2210_00027_R2_Internals.StepDilation.h3_of_nilpotent_schatten_bound
        (OMA.R_arxiv_2210_00027_R2_Internals.StepDilation.nilpotent_schatten_bound_of_reps h1 h2)
        p hp I D hD o S c U hU hdiag with ⟨K, b, W, hW, hB, hbd⟩
    refine ⟨K, b, W, hW, hB, ?_⟩
    have hhn : OMA.S_arxiv_2210_00027.hilbertNorm p = 1 / Real.tan (Real.pi / (2 * p)) := by
      unfold OMA.S_arxiv_2210_00027.hilbertNorm
      rw [if_neg (not_le.mpr hp)]
    rw [hhn]
    exact hbd
  have hgt : ∀ p : ℝ, 2 < p →
      IsLeast (OMA.S_arxiv_2210_00027.boundConstants p) (OMA.S_arxiv_2210_00027.hilbertNorm p) :=
    OMA.R_arxiv_2210_00027_R2_Internals.StepR1H2R1.main
      OMA.R_arxiv_2210_00027_R2_Internals.step_R1H2R1_H1
      OMA.R_arxiv_2210_00027_R2_Internals.step_R1H2R1_H2
      (OMA.R_arxiv_2210_00027_R2_Internals.StepH3R1.main
        OMA.R_arxiv_2210_00027_R2_Internals.step_H3R1_H1
        OMA.R_arxiv_2210_00027_R2_Internals.step_H3R1_H2
        hH3)
      (OMA.R_arxiv_2210_00027_R2_Internals.StepH4R1.main
        OMA.R_arxiv_2210_00027_R2_Internals.step_H4R1_H1
        OMA.R_arxiv_2210_00027_R2_Internals.step_H4R1_H2
        OMA.R_arxiv_2210_00027_R2_Internals.step_H4R1_H3)
  exact OMA.R_arxiv_2210_00027_R2_Internals.isLeast_of_p_eq_two_and_gt_two
    OMA.R_arxiv_2210_00027_R2_Internals.p2_isLeast hgt

end OMA.R_arxiv_2210_00027_R2

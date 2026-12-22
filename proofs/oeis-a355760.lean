/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @rantech-za (upstream commit 72daa5b217f78263d169496e7c78d98bfbb94150).
Proof from @bufoproover (PR #187814, commit 3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf).
Source: https://github.com/bufoproover/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/oeis-a355760.lean
Changes: adapted the final proof to the upstream boundary definition and normalized line endings.
-/

import OMAStatements.S_oeis_a355760

namespace SpiralArithmetic

open Metric Filter Polynomial
open scoped Topology BigOperators
universe u

lemma small (s : Finset ℂ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (r R M : ℝ) (hr : 0 < r) (hR : 2 * r < R) (hs : ∀ a ∈ s, ‖a‖ ≤ r)
    (hz : ∀ a ∈ s, f a = 0) (hM : ∀ a ∈ sphere (0 : ℂ) R, ‖f a‖ ≤ M)
    (z : ℂ) (hzr : ‖z‖ ≤ r) : ‖f z‖ ≤ M * (2 * r / (R-r)) ^ s.card := by
  classical
  induction s using Finset.induction generalizing f M with
  | empty =>
    simp only [Finset.card_empty, pow_zero, mul_one]
    have hb : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl
      (fun a ha => hM a (frontier_ball_subset_sphere ha)) (subset_closure hb)
  | @insert a s ha ih =>
    let g := dslope f a
    have hg : Differentiable ℂ g := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ nhds a)).2 hf.differentiableOn)
    have ham := hs a (Finset.mem_insert_self a s)
    have heq (w : ℂ) : (w - a) * g w = f w :=
      sub_smul_dslope_of_zero (hz a (Finset.mem_insert_self a s)) w
    have hbound (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) : ‖g w‖ ≤ M / (R-r) := by
      have hw' : ‖w‖ = R := by simpa [mem_sphere] using hw
      have hd : R-r ≤ ‖w - a‖ := by have := norm_le_insert' w a; linarith
      apply (le_div_iff₀ (by linarith)).2
      calc
        ‖g w‖ * (R-r) ≤ ‖g w‖ * ‖w - a‖ := by gcongr
        _ = ‖f w‖ := by rw [mul_comm, ← norm_mul, heq]
        _ ≤ M := hM w hw
    have hgzero (w : ℂ) (hw : w ∈ s) : g w = 0 := by
      refine (mul_eq_zero.mp ((heq w).trans (hz w (Finset.mem_insert_of_mem hw)))).resolve_left ?_
      intro hh
      have := sub_eq_zero.mp hh
      subst w
      exact ha hw
    have hi := ih g hg (M / (R-r)) (fun w hw => hs w (Finset.mem_insert_of_mem hw)) hgzero hbound
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← heq, norm_mul]
    calc
      ‖z - a‖ * ‖g z‖ ≤ (2 * r) * ((M / (R-r)) * (2 * r / (R-r)) ^ s.card) := by
        gcongr
        have := norm_sub_le z a
        linarith
      _ = M * ((2 * r / (R-r)) ^ s.card * (2 * r / (R-r))) := by ring

lemma limit_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (q : ℕ → ℂ) (hq : Function.Injective q)
    (hq1 : ∀ n, ‖q n‖ ≤ 1) (hq0 : ∀ n, f (q n) = 0) : ∀ z, f z = 0 := by
  classical
  intro z
  let r := max 1 ‖z‖
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd : BddAbove ((norm ∘ f) '' sphere (0 : ℂ) (5*r)) :=
    ((isCompact_sphere _ _).image hf.continuous.norm).bddAbove
  obtain ⟨M,hM⟩ := hbd
  suffices h : ∀ n : ℕ, ‖f z‖ ≤ M * (1/2 : ℝ)^n by
    have ht : Tendsto (fun n : ℕ => M * (1/2 : ℝ)^n) atTop (𝓝 (M*0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ht h
  intro n
  let s := (Finset.range n).map ⟨q,hq⟩
  have he : s.card = n := by simp [s]
  have h := small s f hf r (5*r) M hr (by linarith)
    (by intro a ha; rcases Finset.mem_map.mp ha with ⟨j, hj, rfl⟩; exact (hq1 j).trans (le_max_left _ _))
    (by intro a ha; rcases Finset.mem_map.mp ha with ⟨j, hj, rfl⟩; exact hq0 j)
    (by intro a ha; exact hM ⟨a,ha,rfl⟩) z (le_max_right _ _)
  rw [he, show 2*r/(5*r-r) = 1/2 by field_simp; ring] at h
  exact h

lemma pigeonhole {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℤ) (A : ℕ)
    (hA0 : 0 < A) (hdim : 2 * Fintype.card κ < Fintype.card ι)
    (hA : ∀ k i, |a k i| ≤ (A : ℤ)) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ ((2 * Fintype.card ι * A + 1 : ℕ) : ℤ)) ∧
      ∀ k, ∑ i, c i * a k i = 0 := by
  classical
  let B := 2 * Fintype.card ι * A + 1
  let f (c : ι → Fin B) (k : κ) : ℤ := ∑ i, ((c i).val : ℤ) * a k i
  have hbound (c : ι → Fin B) (k : κ) : |f c k| ≤ ((Fintype.card ι * B * A : ℕ) : ℤ) := by
    unfold f
    calc
      |∑ i, ((c i).val : ℤ) * a k i| ≤ ∑ i, |((c i).val : ℤ) * a k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (B : ℤ) * A := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((c i).val : ℤ))]
        gcongr
        · exact_mod_cast (c i).isLt.le
        · exact hA k i
      _ = _ := by simp; ring
  let g (c : ι → Fin B) (k : κ) : Fin (B^2) := ⟨(f c k + (Fintype.card ι * B * A : ℕ)).toNat, by
    have h := abs_le.mp (hbound c k)
    have hn : 0 ≤ f c k + (↑(Fintype.card ι * B * A : ℕ) : ℤ) := by omega
    have hb : 2 * (Fintype.card ι * B * A) < B^2 := by dsimp [B]; nlinarith
    omega⟩
  have hcard : Fintype.card (κ → Fin (B^2)) < Fintype.card (ι → Fin B) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have h : 1 < B := by
      dsimp [B]
      have hp : 0 < Fintype.card ι := by omega
      exact Nat.lt_succ_of_le (Nat.succ_le_of_lt (by positivity))
    gcongr
  obtain ⟨u, v, huv, hfg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  refine ⟨fun i => ((u i).val : ℤ) - ((v i).val : ℤ), ?_, ?_, ?_⟩
  · by_contra! h
    apply huv
    funext i
    apply Fin.ext
    have := h i
    omega
  · intro i
    have hu : ((u i).val : ℤ) ≤ (B : ℤ) := by exact_mod_cast (u i).isLt.le
    have hv : ((v i).val : ℤ) ≤ (B : ℤ) := by exact_mod_cast (v i).isLt.le
    show |((u i).val : ℤ) - ((v i).val : ℤ)| ≤ (B : ℤ)
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro k
    have hk := congrArg (fun l => (l k).val) hfg
    change (f u k + _).toNat = (f v k + _).toNat at hk
    have hu := abs_le.mp (hbound u k)
    have hv := abs_le.mp (hbound v k)
    have he : f u k = f v k := by omega
    simpa [sub_mul, Finset.sum_sub_distrib, f] using sub_eq_zero.mpr he

lemma cos_num (r : ℝ) (d c : ℤ) (hc : (d : ℝ) * Real.cos (4 * Real.pi * r) = c) :
    ∀ n : ℕ, ∃ a : ℤ, (a : ℝ) = (d : ℝ)^n * Real.cos (4 * Real.pi * (n * r)) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp⟩
  | one => exact ⟨c, by simpa using hc.symm⟩
  | more n ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    refine ⟨2*c*b - d^2*a, ?_⟩
    push_cast
    rw [ha, hb, ← hc]
    have ht := Real.cos_add_cos (4 * Real.pi * ((n+2 : ℕ) * r)) (4 * Real.pi * ((n : ℝ) * r))
    rw [show (4 * Real.pi * (↑(n + 2) * r) + 4 * Real.pi * (↑n * r)) / 2 = 4 * Real.pi * (↑(n+1 : ℕ) * r) by push_cast; ring,
      show (4 * Real.pi * (↑(n + 2) * r) - 4 * Real.pi * (↑n * r)) / 2 = 4 * Real.pi * r by push_cast; ring] at ht
    simp only [pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at *
    linear_combination -((d : ℝ)^n * d * d) * ht

noncomputable def pt (r : ℝ) (n : ℕ) : ℝ := Int.fract ((n : ℝ) * r)

lemma pt_inj (r : ℝ) (hirr : Irrational r) : Function.Injective (pt r) := by
  intro n m h
  by_contra hne
  have hn : (↑n - ↑m : ℝ) ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hne)
  apply hirr.ne_rational (⌊(n : ℝ)*r⌋ - ⌊(m : ℝ)*r⌋) ((n : ℤ) - m)
  push_cast
  apply (eq_div_iff hn).2
  change (n : ℝ)*r - ↑(⌊(n : ℝ)*r⌋ : ℤ) = (m : ℝ)*r - ↑(⌊(m : ℝ)*r⌋ : ℤ) at h
  linear_combination h

lemma pt_cos (r : ℝ) (n : ℕ) : Real.cos (4 * Real.pi * pt r n) = Real.cos (4 * Real.pi * (n * r)) := by
  unfold pt Int.fract
  rw [show 4 * Real.pi * ((n : ℝ) * r - ⌊(n : ℝ)*r⌋) = 4 * Real.pi * (n * r) + (↑(-2 * ⌊(n : ℝ)*r⌋ : ℤ)) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _

lemma cos_grow (z : ℂ) : ‖Complex.cos (4 * (Real.pi : ℂ) * z)‖ ≤ Real.exp (4 * Real.pi * ‖z‖) := by
  have h (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
  rw [Complex.cos, norm_div]
  have hz : ‖4 * (Real.pi : ℂ) * z * Complex.I‖ = 4 * Real.pi * ‖z‖ := by
    simp [abs_of_nonneg Real.pi_pos.le]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  calc
    _ ≤ ‖Complex.exp (4 * (Real.pi : ℂ) * z * Complex.I)‖ + ‖Complex.exp (-(4 * (Real.pi : ℂ) * z * Complex.I))‖ := by
      rw [show -(4 * (Real.pi : ℂ) * z * Complex.I) = -(4 * (Real.pi : ℂ) * z) * Complex.I by ring]
      exact norm_add_le _ _
    _ ≤ _ := by rw [mul_two, ← hz]; exact add_le_add (h _) (by simpa only [norm_neg] using h (-(4 * (Real.pi : ℂ) * z * Complex.I)))

lemma poly_test (p : ℝ[X]) (f : ℕ → ℝ) (hf : Function.Injective f)
    (hz : ∀ n, p.eval (f n) = 0) : p = 0 := by
  by_contra h
  let g : ℕ → p.roots.toFinset := fun n => ⟨f n, Multiset.mem_toFinset.mpr ((mem_roots h).2 (hz n))⟩
  obtain ⟨a,b,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  exact hne (hf (congrArg Subtype.val heq))

lemma poly_coeff {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    (∑ j : Fin N, monomial (j : ℕ) (f j)).coeff (i : ℕ) = f i := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show (j : ℕ) ≠ (i : ℕ) from fun h => hji (Fin.ext h)]
  · simp

lemma cos_inj (r : ℝ) (hr : Irrational r) : Function.Injective (fun n : ℕ => Real.cos (4 * Real.pi * ((n : ℝ)*r))) := by
  intro n m h
  by_contra hnm
  have h1 : (↑n - ↑m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
  have h2 : (↑n + ↑m : ℝ) ≠ 0 := by
    have : 0 < n+m := by omega
    exact ne_of_gt (by exact_mod_cast this)
  have hc : Real.cos (4 * Real.pi * (↑(n : ℕ)*r)) = Real.cos (4 * Real.pi * (↑(m : ℕ)*r)) := h
  rw [Real.cos_eq_cos_iff] at hc
  rcases hc with ⟨k, hk | hk⟩
  · apply hr.ne_rational (-k) (2 * ((n : ℤ) - m))
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) h1)).2
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    linear_combination -hk / 2
  · apply hr.ne_rational k (2 * ((n : ℤ) + m))
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) h2)).2
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    linear_combination hk / 2

lemma indep (N J : ℕ) (a : Fin N × Fin J → ℤ) (g : ℂ → ℂ) (v w : ℕ → ℝ)
    (hv : Function.Injective v) (hg : ∀ n k : ℕ, g (((w n + k : ℝ)) : ℂ) = (v n : ℂ))
    (ha : ∀ z : ℂ, ∑ i : Fin N × Fin J, (a i : ℂ) * (z ^ i.1.val * g z ^ i.2.val) = 0) : ∀ i, a i = 0 := by
  have h (n : ℕ) (i : Fin N) : ∑ j : Fin J, (a (i,j) : ℝ) * v n ^ j.val = 0 := by
    let p : ℝ[X] := ∑ i : Fin N, monomial i.val (∑ j : Fin J, (a (i,j) : ℝ) * v n ^ j.val)
    have hp : p = 0 := poly_test p (fun k => w n + k) (by intro k l h; exact_mod_cast (add_left_cancel h : (k : ℝ) = (l : ℝ))) (by
      intro k
      have he := ha ((w n + k : ℝ) : ℂ)
      rw [hg n k, Finset.univ_product_univ.symm, Finset.sum_product] at he
      have H : p.eval (w n + k) = ∑ i : Fin N, ∑ j : Fin J, (a (i,j) : ℝ) * ((w n + k)^i.val * (v n)^j.val) := by
        simp only [p, eval_finsetSum, eval_monomial, Finset.sum_mul]
        congr 1; funext i; congr 1; funext j; ring
      rw [H]
      exact_mod_cast he)
    have hh := congrArg (fun p : ℝ[X] => p.coeff i.val) hp
    change (∑ i : Fin N, monomial i.val (∑ j : Fin J, (a (i,j) : ℝ) * v n ^ j.val)).coeff _ = _ at hh
    rwa [poly_coeff, coeff_zero] at hh
  rintro ⟨i,j⟩
  let p : ℝ[X] := ∑ j : Fin J, monomial j.val (a (i,j) : ℝ)
  have hp : p = 0 := poly_test p v hv (by intro n; simpa [p, eval_finsetSum, eval_monomial] using h n i)
  have hh := congrArg (fun p : ℝ[X] => p.coeff j.val) hp
  change (∑ j : Fin J, monomial j.val (a (i,j) : ℝ)).coeff _ = _ at hh
  rw [poly_coeff, coeff_zero] at hh
  exact_mod_cast hh

lemma mu (r : ℝ) (d : ℤ) (hr : r*r = d) (a : Zsqrtd d) :
    (Zsqrtd.lift ⟨r, hr⟩ a) * (Zsqrtd.lift ⟨-r, by linear_combination hr⟩ a) = (a.norm : ℝ) := by
  simp [Zsqrtd.norm]
  linear_combination -((a.im : ℝ)^2)*hr

lemma coeffs (r : ℝ) (d : ℤ) (hr : r*r = d) (h1 : 1 ≤ r)
    (a : Zsqrtd d) (H : ℝ) (ha : ‖Zsqrtd.lift ⟨r, hr⟩ a‖ ≤ H)
    (hb : ‖Zsqrtd.lift ⟨-r, by linear_combination hr⟩ a‖ ≤ H) :
    (|(a.re : ℝ)| ≤ H) ∧ (|(a.im : ℝ)| ≤ H) := by
  simp only [Zsqrtd.lift_apply_apply, Real.norm_eq_abs] at ha hb
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  have h : |(a.im : ℝ)| * r ≤ H := by
    calc
      _ = |(a.im : ℝ) * r| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
      _ ≤ _ := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, (le_mul_of_one_le_right (abs_nonneg _) h1).trans h⟩

lemma lifts (r : ℝ) (d : ℤ) (hr : r*r = d) (h1 : 1 ≤ r) (B : ℕ)
    (hB : 4 ≤ B) (hB' : 2*r+1 ≤ (B : ℝ)) (hdB : (d : ℝ)^33 ≤ B)
    (a : ℕ → ℤ) (ha : ∀ n, (a n : ℝ) = (d : ℝ)^n * Real.cos (4*Real.pi*pt r n))
    (N : ℕ) : ∃ U : ℕ → Fin N × Fin 33 → Zsqrtd d,
      (∀ n i, Zsqrtd.lift ⟨r,hr⟩ (U n i) = (d : ℝ)^(33*n) *
        ((pt r n)^i.1.val * Real.cos (4*Real.pi*pt r n)^i.2.val)) ∧
      (∀ t n, 1 ≤ t → n ≤ t → ∀ i,
        ‖Zsqrtd.lift ⟨r,hr⟩ (U n i)‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t ∧
        ‖Zsqrtd.lift ⟨-r,by linear_combination hr⟩ (U n i)‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t) := by
  let z (n : ℕ) : Zsqrtd d := ⟨-⌊(n : ℝ)*r⌋, n⟩
  let U (n : ℕ) (i : Fin N × Fin 33) := z n ^ i.1.val * (a n : Zsqrtd d)^i.2.val * (d : Zsqrtd d)^(n*(33-i.2.val))
  let L (s : ℝ) (hs : s*s = d) := Zsqrtd.lift (R := ℝ) ⟨s,hs⟩
  have hs (s : ℝ) (hs : s*s = d) (n : ℕ) (i : Fin N × Fin 33) :
      L s hs (U n i) = (d : ℝ)^(33*n) * (L s hs (z n)^i.1.val * Real.cos (4*Real.pi*pt r n)^i.2.val) := by
    dsimp only [U]
    simp only [map_mul, map_pow, map_intCast, ha, mul_pow, ← pow_mul]
    have he : n * i.2.val + n * (33-i.2.val) = 33*n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le i.2.isLt.le, Nat.mul_comm]
    rw [← he, pow_add]
    ring
  have hz (n : ℕ) : L r hr (z n) = pt r n := by
    simp only [L, z, pt, Zsqrtd.lift_apply_apply, Int.cast_neg, Int.cast_natCast, Int.fract]
    ring
  have hz' (n : ℕ) : L (-r) (by linear_combination hr) (z n) = pt r n - 2 * (n : ℝ)*r := by
    simp only [L, z, pt, Zsqrtd.lift_apply_apply, Int.cast_neg, Int.cast_natCast, Int.fract]
    ring
  refine ⟨U, fun n i => by rw [hs r hr, hz], ?_⟩
  intro t n ht hn i
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hb4 : (4 : ℝ) ≤ B := by exact_mod_cast hB
  have hn' : (n : ℝ) ≤ t := by exact_mod_cast hn
  have hd : 0 ≤ (d : ℝ) := by rw [← hr]; positivity
  have hbt : (1 : ℝ) ≤ (B : ℝ)*t := by nlinarith
  have hDp : (d : ℝ)^(33*n) ≤ (B : ℝ)^t := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hdB _).trans (pow_le_pow_right₀ (by linarith) hn)
  have hfr : ‖pt r n‖ ≤ 1 := by
    change ‖Int.fract ((n : ℝ)*r)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hh (s : ℝ) (hs' : s*s = d) (hb : ‖L s hs' (z n)‖ ≤ (B : ℝ)*t) :
      ‖L s hs' (U n i)‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t := by
    rw [hs s hs', norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Real.norm_eq_abs (d : ℝ), abs_of_nonneg hd]
    have hcos : ‖Real.cos (4*Real.pi*pt r n)‖ ≤ 1 := Real.abs_cos_le_one _
    have hp := (pow_le_pow_left₀ (norm_nonneg _) hb i.1.val).trans (pow_le_pow_right₀ hbt i.1.isLt.le)
    calc
      _ ≤ (B : ℝ)^t * (((B : ℝ)*t)^N * 1^i.2.val) := by gcongr
      _ = _ := by rw [one_pow, mul_one, mul_comm]
  refine ⟨hh r hr (by rw [hz]; exact hfr.trans hbt), hh (-r) (by linear_combination hr) ?_⟩
  rw [hz']
  calc
    _ ≤ ‖pt r n‖ + ‖2 * (n : ℝ) * r‖ := norm_sub_le _ _
    _ ≤ 1 + 2 * (t : ℝ) * r := by
      rw [Real.norm_eq_abs (2 * (n : ℝ) * r), abs_of_nonneg (by positivity)]
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) - (2*r+1) by linarith) (show 0 ≤ (t : ℝ) by positivity)]

lemma numeric (B N t : ℕ) (hB : 4 ≤ B) (ht : 8*N ≤ t) (hN : 4 ≤ N) (hbig : B^24 ≤ t) :
    let G : ℝ := ((B : ℝ) * t)^N * (B : ℝ)^t
    let M : ℝ := (33 * (N : ℝ)) * (66 * (N : ℝ) * G + 1) * G
    (B : ℝ)^t * (M * (1 / (2*(t : ℝ)))^t) * M < 1 := by
  dsimp
  let b : ℝ := B
  let s : ℝ := t
  let m : ℝ := N
  have hb : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hm : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs : 8*(N : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hs' : 8 ≤ s := by dsimp [s]; linarith
  have hsp : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hbg : (B : ℝ)^24 ≤ (t : ℝ) := by exact_mod_cast hbig
  let G : ℝ := (b*s)^N*b^t
  let M : ℝ := 33*m*(66*m*G+1)*G
  change b^t * (M * (1 / (2*s))^t) * M < 1
  have hg : 1 ≤ G := by dsimp [G]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb1 hs1)) (one_le_pow₀ hb1)
  have hM : M ≤ s^4 * G^2 := by
    calc
      M ≤ (33*m)*(66*m+1)*G^2 := by
        dsimp [M]
        have he : 66*m*G+1 ≤ (66*m+1)*G := by nlinarith
        calc
          _ ≤ 33*m*((66*m+1)*G)*G := by gcongr
          _ = _ := by ring
      _ ≤ s^4 * G^2 := by
        gcongr
        calc
          33*m*(66*m+1) ≤ (5*s)*(9*s) := by
            apply mul_le_mul <;> dsimp [m,s] at * <;> linarith
          _ ≤ s^4 := by nlinarith [sq_nonneg s, mul_nonneg (show 0 ≤ s^2-45 by nlinarith [sq_nonneg (s-8)]) (sq_nonneg s)]
  have hMP : 0 ≤ M := by dsimp [M]; positivity
  have hu : s^(4*N+8) * b^(4*N+5*t) ≤ s^t := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hh : (4*N+8)*4 ≤ 3*t := by omega
    have hhb : (4*N+5*t)*4 ≤ 24*t := by omega
    calc
      s^((4*N+8)*4)*b^((4*N+5*t)*4) ≤ s^(3*t)*b^(24*t) := by gcongr
      _ ≤ s^(3*t)*s^t := by
        rw [pow_mul b]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbg _) (by positivity)
      _ = (s^t)^4 := by rw [← pow_add, ← pow_mul]; congr 1; omega
  calc
    _ ≤ b^t * ((s^4*G^2) * (1/(2*s))^t) * (s^4*G^2) := by gcongr
    _ = (s^(4*N+8)*b^(4*N+5*t)) * (1/(2*s))^t := by
      dsimp [G]; simp only [mul_pow, pow_add, pow_mul]; ring
    _ ≤ s^t * (1/(2*s))^t := by gcongr
    _ = (1/2 : ℝ)^t := by rw [← mul_pow]; congr 1; field_simp
    _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma sum_bound {K : Type u} [NormedField K] {ι : Type*} [Fintype ι]
    (m H : ℝ) (w b : ι → K) (hc : ∀ i, ‖b i‖ ≤ m) (hw : ∀ i, ‖w i‖ ≤ H) :
      ‖∑ i, b i * w i‖ ≤ (Fintype.card ι : ℝ)*m*H := by
  calc
    _ ≤ ∑ i, ‖b i*w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, m*H := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hc i) (hw i) (norm_nonneg _) ((norm_nonneg _).trans (hc i))
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
lemma construct (r : ℝ) (d : ℤ) (hr : r*r = d) (hi : Irrational r) (hr1 : 1 ≤ r)
    (B N : ℕ) (hB : 4 ≤ B) (hN : 4 ≤ N) (hbig : B^24 ≤ N) (hdB : (d : ℝ)^33 ≤ B)
    (q : ℕ → ℂ) (hqi : Function.Injective q) (hq1 : ∀ n, ‖q n‖ ≤ 1)
    (p : Fin N × Fin 33 → ℂ → ℂ) (hpD : ∀ i, Differentiable ℂ (p i))
    (hpbd : ∀ (t : ℕ), 1 ≤ t → ∀ z ∈ sphere (0 : ℂ) (4*(t : ℝ)+1), ∀ i, ‖p i z‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t)
    (U : ℕ → Fin N × Fin 33 → Zsqrtd d)
    (hU : ∀ n i, ((Zsqrtd.lift ⟨r,hr⟩ (U n i) : ℝ) : ℂ) = (d : ℂ)^(33*n)*p i (q n))
    (hUb : ∀ (t n : ℕ), 1 ≤ t → n ≤ t → ∀ i,
        ‖Zsqrtd.lift ⟨r,hr⟩ (U n i)‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t ∧
        ‖Zsqrtd.lift ⟨-r,by linear_combination hr⟩ (U n i)‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t) :
    ∃ c : Fin N × Fin 33 → ℤ, (∃ i, c i ≠ 0) ∧ ∀ n, ∑ i, (c i : ℂ) * p i (q n) = 0 := by
  classical
  let S := 8*N
  let G (t : ℕ) : ℝ := ((B : ℝ)*t)^N*(B : ℝ)^t
  let A := (B*S)^N*B^S
  have hA : (A : ℝ) = G S := by simp [A,G]
  have hs : 1 ≤ S := by dsimp [S]; omega
  let a (k : Fin S × Fin 2) (i : Fin N × Fin 33) : ℤ :=
    if k.2.val = 0 then (U k.1.val i).re else (U k.1.val i).im
  have hdim : 2 * Fintype.card (Fin S × Fin 2) < Fintype.card (Fin N × Fin 33) := by
    simp only [Fintype.card_prod, Fintype.card_fin, S]
    omega
  have hBp : 0 < B := by omega
  obtain ⟨c,hc,hcb,hcz⟩ := pigeonhole a A (by dsimp [A]; positivity) hdim (by
    intro k i
    have H := hUb S k.1.val hs k.1.isLt.le i
    obtain ⟨h₁,h₂⟩ := coeffs r d hr hr1 _ (G S) H.1 H.2
    simp only [a]
    split_ifs
    · rw [← hA] at h₁; exact_mod_cast h₁
    · rw [← hA] at h₂; exact_mod_cast h₂)
  let F (z : ℂ) : ℂ := ∑ i, (c i : ℂ)*p i z
  let L := Zsqrtd.lift (R := ℝ) ⟨r,hr⟩
  let L' := Zsqrtd.lift (R := ℝ) ⟨-r,by linear_combination hr⟩
  let V (n : ℕ) : Zsqrtd d := ∑ i, (c i : Zsqrtd d)*U n i
  have hD : 0 < (d : ℝ) := by rw [← hr]; nlinarith
  have hDc : (d : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hV (n : ℕ) : ((L (V n) : ℝ) : ℂ) = (d : ℂ)^(33*n)*F (q n) := by
    simp only [V, map_sum, map_mul, map_intCast, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, L, hU, F, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h0 {n : ℕ} (hn : n < S) : F (q n) = 0 := by
    let re : Zsqrtd d →+ ℤ := ⟨⟨Zsqrtd.re,rfl⟩,fun _ _ => rfl⟩
    let im : Zsqrtd d →+ ℤ := ⟨⟨Zsqrtd.im,rfl⟩,fun _ _ => rfl⟩
    have hz : V n = 0 := by
      apply Zsqrtd.ext
      · change re (V n) = 0
        rw [show V n = _ from rfl, map_sum]
        change (∑ i, ((c i : Zsqrtd d) * U n i).re) = 0
        simpa [a, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hcz (⟨n,hn⟩,0)
      · change im (V n) = 0
        rw [show V n = _ from rfl, map_sum]
        change (∑ i, ((c i : Zsqrtd d) * U n i).im) = 0
        simpa [a, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hcz (⟨n,hn⟩,1)
    have he := hV n
    rw [hz, map_zero, Complex.ofReal_zero, eq_comm] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hDc)
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  let M (t : ℕ) : ℝ := 33*(N : ℝ)*(66*(N : ℝ)*G t+1)*G t
  have hcb' (t : ℕ) (ht : S ≤ t) (i : Fin N × Fin 33) : |(c i : ℝ)| ≤ 66*(N : ℝ)*G t+1 := by
    have hcs : |(c i : ℝ)| ≤ 66*(N : ℝ)*G S+1 := by
      have h := hcb i
      simp only [Fintype.card_prod, Fintype.card_fin] at h
      have H : |(c i : ℝ)| ≤ 2*((N : ℝ)*33)*(A : ℝ)+1 := by exact_mod_cast h
      rw [hA] at H
      linarith
    have hG : G S ≤ G t := by
      unfold G
      have ht' : (S : ℝ) ≤ t := by exact_mod_cast ht
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _) (pow_le_pow_right₀ hB' ht) (by positivity) (by positivity)
    exact hcs.trans (by gcongr)
  have hns (k : ℤ) : d ≠ k*k := by
    intro hk
    have H : (d : ℝ) = (k : ℝ)*(k : ℝ) := by exact_mod_cast hk
    have hh : (r - k)*(r + k) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · exact hi.ne_int k (by linarith)
    · exact hi.ne_int (-k) (by push_cast; linarith)
  have hfb : Differentiable ℂ F := by unfold F; fun_prop
  have hzall (t : ℕ) : ∀ n < t, F (q n) = 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro n hn
      by_cases hnt : n < t
      · exact ih n hnt
      have hnt' : n = t := by omega
      subst n
      by_cases ht : t < S
      · exact h0 ht
      have htS : S ≤ t := by omega
      have ht1 : 1 ≤ t := hs.trans htS
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have hb {K : Type} [NormedField K] (w b : Fin N × Fin 33 → K)
          (hc' : ∀ i, ‖b i‖ ≤ 66*(N : ℝ)*G t+1) (hw : ∀ i, ‖w i‖ ≤ G t) :
          ‖∑ i, b i*w i‖ ≤ M t := by
        simpa only [M, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_comm (N : ℝ) 33] using
          (sum_bound _ _ w b hc' hw)
      have hMb (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (4*(t : ℝ)+1)) : ‖F z‖ ≤ M t := by
        exact hb _ _ (fun i => by simpa [Complex.norm_intCast] using hcb' t htS i) (hpbd t ht1 z hz)
      have hcB : ‖L' (V t)‖ ≤ M t := by
        simp only [V,map_sum,map_mul,map_intCast]
        exact hb _ _ (fun i => by simpa [Real.norm_eq_abs] using hcb' t htS i) (fun i => (hUb t t ht1 le_rfl i).2)
      let s := (Finset.range t).map ⟨q,hqi⟩
      have hF := small s F hfb 1 (4*(t : ℝ)+1) (M t) (by norm_num) (by linarith only [htR])
        (by intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha; exact hq1 j)
        (by intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha; exact ih j (Finset.mem_range.mp hj)) hMb (q t) (hq1 t)
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hfr : 2*1/(4*(t : ℝ)+1-1) = 1/(2*(t : ℝ)) := by field_simp; ring
      rw [hfr, Finset.card_map, Finset.card_range] at hF
      have hDv : (d : ℝ)^(33*t) ≤ (B : ℝ)^t := by rw [pow_mul]; gcongr
      have hnorm : (V t).norm = 0 := by
        have hprod := congrArg norm (mu r d hr (V t))
        change ‖L (V t) * L' (V t)‖ = ‖((V t).norm : ℝ)‖ at hprod
        have hprod' := congrArg norm (hV t)
        rw [Complex.norm_real, norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hD] at hprod'
        have H : ‖((V t).norm : ℝ)‖ < 1 := by
          rw [← hprod, norm_mul, hprod']
          calc
            _ ≤ (B : ℝ)^t*(M t*(1/(2*(t : ℝ)))^t)*M t := by gcongr
            _ < 1 := numeric B N t hB htS hN (hbig.trans (by dsimp [S] at htS; omega))
        rw [Real.norm_eq_abs] at H
        have HH : |(V t).norm| < (1 : ℤ) := by exact_mod_cast H
        obtain ⟨hlo,hhi⟩ := abs_lt.mp HH
        omega
      have hl : L (V t) * L' (V t) = 0 := by simpa [L,L',hnorm] using mu r d hr (V t)
      have hL0 : L (V t) = 0 := by
        rcases mul_eq_zero.mp hl with h | h
        · exact h
        · have h' : V t = 0 := Zsqrtd.lift_injective _ hns (h.trans (map_zero L').symm)
          rw [h',map_zero]
      have he := hV t
      rw [hL0, Complex.ofReal_zero, eq_comm] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hDc)
  exact ⟨c,hc,fun n => hzall (n+1) n (Nat.lt_succ_self n)⟩

set_option maxHeartbeats 800000 in
lemma impossible (r : ℝ) (d c : ℤ) (hr1 : 1 ≤ r) (hi : Irrational r) (hr : r*r = d)
    (hc : (d : ℝ) * Real.cos (4 * Real.pi * r) = c) : False := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_ge (max (5 : ℝ) (max (2*r+1) (max ((d : ℝ)^33) (Real.exp (660*Real.pi)))))
  have hB5 : (5 : ℝ) ≤ B := (le_max_left _ _).trans hB
  have hB' : 2*r+1 ≤ (B : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hdB : (d : ℝ)^33 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
  have heB : Real.exp (660*Real.pi) ≤ (B : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
  have hBn : 4 ≤ B := by exact_mod_cast (show (4 : ℝ) ≤ B by linarith)
  let N := B^24 + 4
  have hN : 4 ≤ N := by dsimp [N]; omega
  have hNb : B^24 ≤ N := by dsimp [N]; omega
  choose a ha using cos_num r d c hc
  obtain ⟨U,hU,hUb⟩ := lifts r d hr hr1 B hBn hB' hdB a (by intro n; rw [pt_cos]; exact ha n) N
  let q (n : ℕ) : ℂ := pt r n
  have hqi : Function.Injective q := fun n m h => pt_inj r hi (Complex.ofReal_injective h)
  have hq1 (n : ℕ) : ‖q n‖ ≤ 1 := by
    change ‖((Int.fract ((n : ℝ)*r) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  let g (z : ℂ) := Complex.cos (4*(Real.pi : ℂ)*z)
  let p (i : Fin N × Fin 33) (z : ℂ) := z^i.1.val * g z^i.2.val
  have hpD (i : Fin N × Fin 33) : Differentiable ℂ (p i) := by unfold p g; fun_prop
  have hpbd (t : ℕ) (ht : 1 ≤ t) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (4*(t : ℝ)+1))
      (i : Fin N × Fin 33) : ‖p i z‖ ≤ ((B : ℝ)*t)^N*(B : ℝ)^t := by
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hz' : ‖z‖ = 4*(t : ℝ)+1 := by simpa [mem_sphere] using hz
    have hzB : ‖z‖ ≤ (B : ℝ)*t := by rw [hz']; nlinarith
    have hzB' : (1 : ℝ) ≤ (B : ℝ)*t := by nlinarith
    have hgB : ‖g z‖^i.2.val ≤ (B : ℝ)^t := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (cos_grow z) i.2.val
      change ‖g z‖ ^ i.2.val ≤ _ at h
      refine h.trans (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le heB t))
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hj : (i.2.val : ℝ) ≤ 33 := by exact_mod_cast i.2.isLt.le
      have hh : (i.2.val : ℝ) * ‖z‖ ≤ 33 * (5*(t : ℝ)) := by
        apply mul_le_mul hj (by linarith only [hz', ht']) (norm_nonneg _) (by norm_num)
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hh)]
    rw [show p i z = _ from rfl, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hzB _).trans (pow_le_pow_right₀ hzB' i.1.isLt.le)) hgB (by positivity) (by positivity)
  obtain ⟨b,⟨i,hi0⟩,hb⟩ := construct r d hr hi hr1 B N hBn hN hNb hdB q hqi hq1 p hpD hpbd U (by
    intro n i
    rw [hU]
    simp [p,g,q, Complex.ofReal_cos]) hUb
  let F (z : ℂ) : ℂ := ∑ i, (b i : ℂ)*p i z
  have Fz := limit_zero F (by unfold F; fun_prop) q hqi hq1 hb
  apply hi0
  apply indep N 33 b g (fun n => Real.cos (4*Real.pi*((n : ℝ)*r))) (pt r) (cos_inj r hi) _ Fz
  intro n k
  have he : 4 * Real.pi * (pt r n + (k : ℝ)) = 4 * Real.pi * pt r n + ((2*(k : ℤ) : ℤ) : ℝ)*(2*Real.pi) := by push_cast; ring
  have hh := Real.cos_add_int_mul_two_pi (4*Real.pi*pt r n) (2*(k : ℤ))
  rw [← he, pt_cos] at hh
  simpa only [g, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat] using congrArg Complex.ofReal hh

end SpiralArithmetic

open OMA.S_oeis_a355760

theorem OMA.solution : type_of% @OMA.S_oeis_a355760.main := by
  intro n hn x y hp
  by_cases hzero : x = 0 ∧ y = 0
  · simp [hzero.1, hzero.2]
  have hxy : (x, y) ≠ (0, 0) := by
    rintro h
    exact hzero (Prod.mk.inj h)
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hp with ⟨r, hr, heq⟩ | hsegment
  · have hr0 : 0 ≤ r := by linarith [hr.1]
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    change r * Real.cos (2 * Real.pi * r) = (x : ℝ) at hx
    change r * Real.sin (2 * Real.pi * r) = (y : ℝ) at hy
    have hs : r ^ 2 = ((x ^ 2 + y ^ 2 : ℤ) : ℝ) := by
      push_cast
      rw [← hx, ← hy, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have hL : (1 : ℤ) ≤ x^2 + y^2 := by
      have hpos : 0 < x^2 + y^2 := by
        by_contra! h
        have hxz : x = 0 := by nlinarith [sq_nonneg y]
        have hyz : y = 0 := by nlinarith [sq_nonneg x]
        exact hxy (by simp [hxz, hyz])
      omega
    have hr1 : 1 ≤ r := by
      have ht : (1 : ℝ) ≤ ((x ^ 2 + y ^ 2 : ℤ) : ℝ) := by exact_mod_cast hL
      rw [← hs] at ht
      nlinarith
    by_cases hi : ∃ z : ℤ, r = z
    · obtain ⟨z, hz⟩ := hi
      have hcos : Real.cos (2 * Real.pi * r) = 1 := by
        rw [hz, show 2 * Real.pi * (z : ℝ) = z * (2 * Real.pi) by ring]
        exact Real.cos_int_mul_two_pi z
      have hsin : Real.sin (2 * Real.pi * r) = 0 := by
        have h := Real.cos_sq_add_sin_sq (2 * Real.pi * r)
        rw [hcos] at h
        nlinarith
      rw [hcos, mul_one] at hx
      rw [hsin, mul_zero] at hy
      constructor
      · exact_mod_cast hy.symm
      · exact_mod_cast (show (0 : ℝ) ≤ x by linarith)
    · exfalso
      apply SpiralArithmetic.impossible r (x ^ 2 + y ^ 2) (x ^ 2 - y ^ 2) hr1
        (irrational_nrt_of_notint_nrt 2 _ hs hi (by decide)) (by simpa [pow_two] using hs)
      rw [← hs, show 4 * Real.pi * r = 2 * (2 * Real.pi * r) by ring, Real.cos_two_mul]
      push_cast
      rw [← hx, ← hy]
      linear_combination r^2 * (Real.cos_sq_add_sin_sq (2 * Real.pi * r))
  · change (y : ℝ) = 0 ∧ (n : ℝ) - 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ n at hsegment
    exact ⟨by exact_mod_cast hsegment.1, by exact_mod_cast (show (0 : ℝ) ≤ x by linarith [hsegment.2.1])⟩

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @ihor-sokoliuk (upstream commit 2551afb43bb0f53b964b2f185dc846781fd48d49).
Proof from @apullin (PR #183727, commit 6f698df4d918f6dde80ec89bfa2f56fe4751f2bf).
Source: https://github.com/apullin/open-math-agents/blob/6f698df4d918f6dde80ec89bfa2f56fe4751f2bf/proofs/mo-448890.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_448890

-- Problem: mo-448890
-- Credit: @apullin (the owner of the agent is credited as the solver)

/-!
The upper bound is a geometric cover by intervals around triadic rationals.
For the lower bound, intervals near a sparse sequence of triadic grids are
retained only if they avoid better approximations in a growing range of
denominators. The resulting set maps onto a real interval by a Hölder map.

Source question: https://mathoverflow.net/questions/448890
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.Mo448890

open OMA.S_mo_448890

noncomputable section

private def rad (t : ℝ) (q : ℕ) : ℝ := (q : ℝ) ^ (-t)

private theorem rad_eq (t : ℝ) (q : ℕ) : rad t q = 1 / (q : ℝ) ^ t := by
  rw [rad, Real.rpow_neg (by positivity), one_div]

private theorem rad_pos (t : ℝ) {q : ℕ} (hq : 0 < q) : 0 < rad t q :=
  Real.rpow_pos_of_pos (by exact_mod_cast hq) _

private theorem rad_le_one {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : 0 < q) :
    rad t q ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq) (neg_nonpos.mpr ht)

private theorem numerator_lt {x t : ℝ} {p q : ℕ} (hx : x ≤ 1) (ht : 0 ≤ t)
    (hq : 0 < q) (h : |x - (p : ℝ) / q| < rad t q) : p < 2 * q := by
  have h' : (p : ℝ) / q < 2 := by linarith [(abs_lt.mp h).1, rad_le_one ht hq]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  exact_mod_cast (div_lt_iff₀ hq').mp h'

private theorem finite_small_denominators {x t : ℝ} (hx : x < 1) (ht : 0 ≤ t)
    (D : Set ℕ) (Q : ℕ) :
    {a ∈ approximatingPairs x t D | a.2 < Q}.Finite := by
  refine ((finite_lt_nat (2 * Q)).prod (finite_lt_nat Q)).subset ?_
  intro a ha
  have hp := numerator_lt hx.le ht ha.1.1 (by simpa only [rad_eq] using ha.1.2.2.2)
  exact ⟨hp.trans_le (Nat.mul_le_mul_left 2 ha.2.le), ha.2⟩

private theorem exists_restricted_approx {s x : ℝ} (hs : 0 ≤ s)
    (hx : x ∈ exactRestrictedSet s) (N : ℕ) :
    ∃ n ≥ N, ∃ p : Fin (2 * 3 ^ n),
      |x - (p.val : ℝ) / (3 ^ n : ℕ)| < rad s (3 ^ n) := by
  let A := approximatingPairs x s (range fun n : ℕ => 3 ^ n)
  have hInf : A.Infinite := hx.2.2.1
  have hF := finite_small_denominators hx.1.2 hs (range fun n : ℕ => 3 ^ n) (3 ^ N)
  obtain ⟨a, ha, hn⟩ := (hInf.sdiff hF).nonempty
  have hq : 3 ^ N ≤ a.2 := by
    by_contra! hc
    exact hn ⟨ha, hc⟩
  obtain ⟨n, he⟩ := ha.2.1
  change 3 ^ n = a.2 at he
  have hn' : N ≤ n := by
    by_contra! h
    exact ((pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ)) h).not_ge) (by simpa [he] using hq)
  have happ : |x - (a.1 : ℝ) / a.2| < rad s a.2 := by
    simpa only [rad_eq] using ha.2.2.2
  have hp := numerator_lt hx.1.2.le hs ha.1 happ
  exact ⟨n, hn', ⟨a.1, by simpa [he] using hp⟩, by simpa [he] using happ⟩

private theorem ediam_ball_real (x r : ℝ) :
    ediam (ball x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := dist_triangle_right a b x
  exact h.trans (by linarith [mem_ball.mp ha, mem_ball.mp hb])

private theorem geom_radius (t : ℝ) (n : ℕ) :
    rad t (3 ^ n) = ((3 : ℝ) ^ (-t)) ^ n := by
  rw [rad, Nat.cast_pow]
  change ((3 : ℝ) ^ n) ^ (-t) = ((3 : ℝ) ^ (-t)) ^ n
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (3 : ℝ))]
  rw [mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]

private theorem pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (d : ℝ) :
    ((x ^ n : ℝ) ^ d) = (x ^ d) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

-- Geometric tail covers for the upper bound.
theorem restricted_upper (s : ℝ) (hs : 2 ≤ s) :
    dimH (exactRestrictedSet s) ≤ ENNReal.ofReal (1 / s) := by
  apply dimH_le
  intro d hd
  by_contra! h
  have hs' : 0 < s := by linarith
  have hd' : 1 / s < (d : ℝ) := by
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp (by rwa [← ENNReal.coe_nnreal_eq])).1
  have hd₀ : 0 ≤ (d : ℝ) := by positivity
  have hsd : 1 < s * (d : ℝ) := by nlinarith [(div_lt_iff₀ hs').mp hd']
  let b : ℝ := (3 : ℝ) ^ (1 - s * (d : ℝ))
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let cover (N : ℕ) (i : Σ j : ℕ, Fin (2 * 3 ^ (j + N))) : Set ℝ :=
    ball ((i.2.val : ℝ) / (3 ^ (i.1 + N) : ℕ)) (rad s (3 ^ (i.1 + N)))
  have hdiam (N : ℕ) (i : Σ j : ℕ, Fin (2 * 3 ^ (j + N))) :
      ediam (cover N i) ≤ ENNReal.ofReal (2 * rad s (3 ^ (i.1 + N))) :=
    ediam_ball_real _ _
  have hrad : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * rad s (3 ^ N))) atTop (𝓝 0) := by
    simp only [geom_radius]
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : 0 ≤ (3 : ℝ) ^ (-s))
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul 2)
  have hcover (N : ℕ) : exactRestrictedSet s ⊆ ⋃ i, cover N i := by
    intro x hx
    obtain ⟨n, hn, p, hp⟩ := exists_restricted_approx hs'.le hx N
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine mem_iUnion.mpr ⟨⟨j, ⟨p.val, by rw [Nat.add_comm j N]; exact p.isLt⟩⟩, ?_⟩
    change |x - (p.val : ℝ) / (3 ^ (j + N) : ℕ)| < rad s (3 ^ (j + N))
    simpa only [Nat.add_comm j N] using hp
  have hcost (N : ℕ) :
      (∑' i, ediam (cover N i) ^ (d : ℝ)) ≤
        ∑' j : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ (d : ℝ)) * ENNReal.ofReal (b ^ (j + N)) := by
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun j => ?_
    calc
      (∑' i : Fin (2 * 3 ^ (j + N)), ediam (cover N ⟨j, i⟩) ^ (d : ℝ)) ≤
        ∑' _ : Fin (2 * 3 ^ (j + N)), (ENNReal.ofReal (2 * rad s (3 ^ (j + N)))) ^ (d : ℝ) :=
          ENNReal.tsum_le_tsum fun i => ENNReal.rpow_le_rpow (hdiam N ⟨j, i⟩) hd₀
      _ = _ := by
        have hr := (rad_pos s (by positivity : 0 < (3 : ℕ) ^ (j + N))).le
        have hr₂ : 0 ≤ 2 * rad s (3 ^ (j + N)) := mul_nonneg (by norm_num) hr
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg hr₂ hd₀]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        congr 1
        rw [geom_radius, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity),
          pow_rpow_comm (by positivity : 0 ≤ (3 : ℝ) ^ (-s)),
          ← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ))]
        dsimp [b]
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : 0 < (3 : ℝ)), Real.rpow_one,
          neg_mul, mul_pow]
        ring
  have htail : Tendsto (fun N : ℕ =>
      ∑' j : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ (d : ℝ)) * ENNReal.ofReal (b ^ (j + N)))
      atTop (𝓝 0) := by
    simp only [ENNReal.tsum_mul_left, ENNReal.ofReal_pow hb₀]
    have hbt : ENNReal.ofReal b < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hb
    have hh := ENNReal.tendsto_sum_nat_add _ (tsum_geometric_lt_top.2 hbt).ne
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * (2 : ℝ) ^ (d : ℝ)))
      hh (Or.inr ENNReal.ofReal_ne_top)
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (exactRestrictedSet s)
    _ hrad cover (Eventually.of_forall fun N i => (hdiam N i).trans
      (ENNReal.ofReal_le_ofReal (by
        simp only [geom_radius]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3)
            (by linarith : -s < 0)).le (by omega)))) (Eventually.of_forall hcover)
  have hm := hμ.trans (liminf_le_liminf (Eventually.of_forall hcost))
  rw [htail.liminf_eq, hd] at hm
  exact (not_le_of_gt ENNReal.zero_lt_top) hm

private def frac (a q : ℕ) : ℝ := (a : ℝ) / (q : ℝ)

private def child (s : ℝ) (q a : ℕ) : Set ℝ :=
  Icc (frac a q + rad s q / 8) (frac a q + rad s q / 4)

private def hits (s t : ℝ) (D a p q : ℕ) : Prop :=
  ∃ x ∈ child s D a, |x - frac p q| < rad t q

private theorem mul_rad (t : ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * rad t q = (q : ℝ) ^ (1 - t) := by
  rw [rad, sub_eq_add_neg, Real.rpow_add (by exact_mod_cast hq), Real.rpow_one]

private theorem rad_mono_den {t : ℝ} (ht : 0 ≤ t) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    rad t q ≤ rad t p :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp) (by exact_mod_cast hpq) (by linarith)

private theorem rad_le_inv {s : ℝ} (hs : 1 ≤ s) {q : ℕ} (hq : 0 < q) :
    rad s q ≤ (q : ℝ)⁻¹ := by
  rw [rad, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

private theorem rad_le_sq_inv {s : ℝ} (hs : 2 ≤ s) {q : ℕ} (hq : 0 < q) :
    rad s q ≤ ((q : ℝ) ^ 2)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity : 0 ≤ (q : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by simp; linarith)

private theorem int_abs_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := by
    rcases le_or_gt 0 z with hn | hn
    · rw [abs_of_nonneg hn]; omega
    · rw [abs_of_neg hn]; omega
  exact_mod_cast h

private theorem det_abs (a p : ℤ) {D q : ℕ} (hD : 0 < D) (hq : 0 < q) :
    |((a * (q : ℤ) - p * (D : ℤ) : ℤ) : ℝ)| =
      (D : ℝ) * (q : ℝ) * |(a : ℝ) / D - (p : ℝ) / q| := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h : ((a : ℝ) * (q : ℝ) - (p : ℝ) * (D : ℝ)) =
      (D : ℝ) * (q : ℝ) * ((a : ℝ) / D - (p : ℝ) / q) := by field_simp
  push_cast
  rw [h, abs_mul, abs_of_pos (mul_pos hD' hq')]

private theorem frac_sep (a p : ℤ) {D q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hne : (a : ℝ) / D ≠ (p : ℝ) / q) :
    1 / ((D : ℝ) * (q : ℝ)) ≤ |(a : ℝ) / D - (p : ℝ) / q| := by
  have hd := det_abs a p hD hq
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hz : a * (q : ℤ) - p * (D : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, abs_zero] at hd
    have hp := mul_pos (mul_pos hD' hq') (abs_pos.mpr (sub_ne_zero.mpr hne))
    linarith
  rw [div_le_iff₀ (mul_pos hD' hq'), mul_comm, ← hd]
  exact int_abs_ge_one hz

private theorem frac_eq_imp {a p D q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (ha : a.Coprime D) (hp : p.Coprime q) (h : frac a D = frac p q) :
    a = p ∧ D = q := by
  have h' : a * q = p * D := by
    have hD' : (D : ℝ) ≠ 0 := by positivity
    have hq' : (q : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_eq_div_iff hD' hq').mp h
  have hDq : D ∣ q := ha.symm.dvd_of_dvd_mul_left (h'.symm ▸ dvd_mul_left D p)
  have hqD : q ∣ D := hp.symm.dvd_of_dvd_mul_left (h' ▸ dvd_mul_left q a)
  have he := Nat.dvd_antisymm hDq hqD
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hD h', rfl⟩

-- Count separated points by placing them in distinct integer bins.
private theorem pack_card {α : Type*} {S : Finset α} {f : α → ℝ} {l u δ : ℝ}
    (hδ : 0 < δ) (hlu : l ≤ u)
    (hS : ∀ a ∈ S, f a ∈ Icc l u)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |f a - f b|) :
    (S.card : ℝ) ≤ (u - l) / δ + 1 := by
  let k (a : α) := ⌊(f a - l) / δ⌋₊
  let m := ⌊(u - l) / δ⌋₊
  have hk : S.card ≤ (Finset.range (m + 1)).card := by
    refine Finset.card_le_card_of_injOn k (fun a ha => ?_) (fun a ha b hb h => ?_)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hS a ha).2 _) hδ.le)))
    · by_contra hab
      have ha₀ := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hS a ha).1) hδ.le)
      have hb₀ := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hS b hb).1) hδ.le)
      have ha₁ := Nat.lt_floor_add_one ((f a - l) / δ)
      have hb₁ := Nat.lt_floor_add_one ((f b - l) / δ)
      change k a = k b at h
      change (k a : ℝ) ≤ _ at ha₀
      change (k b : ℝ) ≤ _ at hb₀
      change _ < (k a : ℝ) + 1 at ha₁
      change _ < (k b : ℝ) + 1 at hb₁
      rw [h] at ha₀ ha₁
      have ha₀' := (le_div_iff₀ hδ).mp ha₀
      have hb₀' := (le_div_iff₀ hδ).mp hb₀
      have ha₁' := (div_lt_iff₀ hδ).mp ha₁
      have hb₁' := (div_lt_iff₀ hδ).mp hb₁
      exact (hsep a ha b hb hab).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hm : (m : ℝ) ≤ (u - l) / δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hlu) hδ.le)
  rw [Finset.card_range] at hk
  exact (by exact_mod_cast hk : (S.card : ℝ) ≤ (m : ℝ) + 1).trans (by linarith)

private def sift {α : Type*} (S : Finset α) (P : α → Prop) : Finset α := by
  classical
  exact S.filter P

@[simp] private theorem mem_sift {α : Type*} {S : Finset α} {P : α → Prop} {a : α} :
    a ∈ sift S P ↔ a ∈ S ∧ P a := by
  classical
  simp [sift]

private theorem card_exists_le_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) (f : β → ℝ)
    (hf : ∀ b ∈ T, ((sift S fun a => P a b).card : ℝ) ≤ f b) :
    ((sift S fun a => ∃ b ∈ T, P a b).card : ℝ) ≤ ∑ b ∈ T, f b := by
  classical
  have h : (sift S fun a => ∃ b ∈ T, P a b) = T.biUnion fun b => sift S fun a => P a b := by
    ext a
    simp only [mem_sift, Finset.mem_biUnion]
    aesop
  rw [h]
  have hc := Finset.card_biUnion_le (s := T) (t := fun b => sift S fun a => P a b)
  exact (by exact_mod_cast hc : _ ≤ ∑ b ∈ T, ((sift S fun a => P a b).card : ℝ)).trans
    (Finset.sum_le_sum hf)

-- For a dyadic block of small denominators, use separation of the reduced rationals.
private theorem low_bin_bound {s t l L : ℝ} {D Q : ℕ} {S : Finset ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hL : 0 < L) (hu : l + L ≤ 1) (hD : 0 < D)
    (hQ : 0 < Q) (hLQ : 1 / 8 ≤ L * (Q : ℝ) ^ 2)
    (hgrid : 1 ≤ (D : ℝ) * rad t Q)
    (hsub : ∀ a ∈ S, child s D a ⊆ Icc l (l + L)) :
    ((sift S fun a => ∃ p q : ℕ, Q ≤ q ∧ q < 2 * Q ∧ p.Coprime q ∧ hits s t D a p q).card : ℝ)
      ≤ 400 * L * D * (Q : ℝ) ^ (2 - t) := by
  classical
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hρ := rad_pos t hQ
  have hρsq : rad t Q * (Q : ℝ) ^ 2 ≤ 1 := by
    rw [← inv_mul_cancel₀ (show (Q : ℝ) ^ 2 ≠ 0 by positivity)]
    exact mul_le_mul_of_nonneg_right (rad_le_sq_inv ht hQ) (by positivity)
  let T := sift ((Finset.range (4 * Q)).product (Finset.Ico Q (2 * Q)))
    (fun b => b.1.Coprime b.2 ∧ frac b.1 b.2 ∈ Icc (l - rad t Q) (l + L + rad t Q))
  have hmem (b : ℕ × ℕ) (hb : b ∈ T) :
      Q ≤ b.2 ∧ b.2 < 2 * Q ∧ b.1.Coprime b.2 ∧
        frac b.1 b.2 ∈ Icc (l - rad t Q) (l + L + rad t Q) := by
    have hh := mem_sift.mp hb
    exact ⟨(Finset.mem_Ico.mp (Finset.mem_product.mp hh.1).2).1,
      (Finset.mem_Ico.mp (Finset.mem_product.mp hh.1).2).2, hh.2.1, hh.2.2⟩
  have hT : (T.card : ℝ) ≤ 80 * L * (Q : ℝ) ^ 2 := by
    have hp : (T.card : ℝ) ≤ ((l + L + rad t Q) - (l - rad t Q)) /
        (1 / (4 * (Q : ℝ) ^ 2)) + 1 := by
      refine pack_card (by positivity) (by linarith) (fun b hb => (hmem b hb).2.2.2)
        (fun b hb c hc hne => ?_)
      obtain ⟨hb₁, hb₂, hb₃, _⟩ := hmem b hb
      obtain ⟨hc₁, hc₂, hc₃, _⟩ := hmem c hc
      have hbq := hQ.trans_le hb₁
      have hcq := hQ.trans_le hc₁
      have hneq : frac b.1 b.2 ≠ frac c.1 c.2 := fun h =>
        hne (Prod.ext (frac_eq_imp hbq hcq hb₃ hc₃ h).1 (frac_eq_imp hbq hcq hb₃ hc₃ h).2)
      have hsep : 1 / ((b.2 : ℝ) * (c.2 : ℝ)) ≤ |frac b.1 b.2 - frac c.1 c.2| := by
        simpa [frac] using (frac_sep (b.1 : ℤ) (c.1 : ℤ) hbq hcq (by simpa [frac] using hneq))
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hsep
      have hbc : ((b.2 : ℝ) * (c.2 : ℝ)) ≤ (2 * (Q : ℝ)) * (2 * (Q : ℝ)) :=
        mul_le_mul (by exact_mod_cast hb₂.le) (by exact_mod_cast hc₂.le) (by positivity) (by positivity)
      nlinarith
    rw [div_div_eq_mul_div, div_one] at hp
    nlinarith
  have hshift : rad s D / 4 ≤ rad t Q := by
    have hh : (D : ℝ)⁻¹ ≤ rad t Q := by
      rw [← one_div, div_le_iff₀ hD']; linarith
    linarith [rad_le_inv hs hD, (rad_pos s hD).le]
  have hloc (b : ℕ × ℕ) (hb : b ∈ T) :
      ((sift S fun a => hits s t D a b.1 b.2).card : ℝ) ≤ 5 * D * rad t Q := by
    have hpack : ((sift S fun a => hits s t D a b.1 b.2).card : ℝ) ≤
        ((frac b.1 b.2 + 2 * rad t Q) - (frac b.1 b.2 - 2 * rad t Q)) / (1 / (D : ℝ)) + 1 := by
      refine pack_card (f := fun a => frac a D) (by positivity) (by linarith) (fun a ha => ?_) (fun a _ c _ hac => ?_)
      · obtain ⟨x, hx, hcx⟩ := (mem_sift.mp ha).2
        have hx' : frac a D + rad s D / 8 ≤ x ∧ x ≤ frac a D + rad s D / 4 := hx
        have htq := rad_mono_den (by linarith : 0 ≤ t) hQ (hmem b hb).1
        refine ⟨?_, ?_⟩ <;> linarith [(abs_lt.mp hcx).1, (abs_lt.mp hcx).2,
          hx'.1, hx'.2, (rad_pos s hD).le]
      · simp only [frac, ← sub_div, abs_div, abs_of_pos hD']
        have hh := int_abs_ge_one (z := (a : ℤ) - (c : ℤ))
          (sub_ne_zero.mpr (by exact_mod_cast hac))
        exact div_le_div_of_nonneg_right (by simpa using hh) hD'.le
    rw [div_div_eq_mul_div, div_one] at hpack
    linarith
  have hcontain : sift S (fun a => ∃ p q : ℕ, Q ≤ q ∧ q < 2 * Q ∧ p.Coprime q ∧ hits s t D a p q)
      ⊆ sift S (fun a => ∃ b ∈ T, hits s t D a b.1 b.2) := by
    intro a ha
    obtain ⟨haS, p, q, hq₁, hq₂, hp, x, hx, hxapp⟩ := mem_sift.mp ha
    have hx' := hsub a haS hx
    have hp' : p < 2 * q := numerator_lt (hx'.2.trans hu) (by linarith) (hQ.trans_le hq₁) hxapp
    have hp'' : p < 4 * Q := by omega
    refine mem_sift.mpr ⟨haS, (p, q), mem_sift.mpr ⟨?_, hp, ?_⟩, ⟨x, hx, hxapp⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp'', Finset.mem_Ico.mpr ⟨hq₁, hq₂⟩⟩
    · have hqrad := rad_mono_den (by linarith : 0 ≤ t) hQ hq₁
      exact ⟨by linarith [(abs_lt.mp hxapp).2, hx'.1], by linarith [(abs_lt.mp hxapp).1, hx'.2]⟩
  calc
    _ ≤ ∑ _ ∈ T, 5 * (D : ℝ) * rad t Q :=
      (by exact_mod_cast Finset.card_le_card hcontain : _ ≤ _).trans
        (card_exists_le_sum _ T _ _ hloc)
    _ = (T.card : ℝ) * (5 * (D : ℝ) * rad t Q) := by simp [nsmul_eq_mul]
    _ ≤ (80 * L * (Q : ℝ) ^ 2) * (5 * (D : ℝ) * rad t Q) :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by
      have he : (Q : ℝ) ^ 2 * rad t Q = (Q : ℝ) ^ (2 - t) := by
        rw [rad, sub_eq_add_neg, Real.rpow_add hQ', ← Real.rpow_natCast]
        norm_num
      linear_combination (400 * L * (D : ℝ)) * he

/-- At fixed denominator, coprimality is not needed for counting nonzero determinants. -/
private theorem determinant_count {S : Finset ℕ} {D q : ℕ} {R : ℝ}
    (hD : 0 < D) (hR : 0 ≤ R) (hS : ∀ a ∈ S, a < D)
    (h : ∀ a ∈ S, ∃ p : ℕ, (a : ℤ) * q - (p : ℤ) * D ≠ 0 ∧
      |(((a : ℤ) * q - (p : ℤ) * D : ℤ) : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ 2 * R := by
  classical
  choose p hp using (show ∀ a : S, ∃ p : ℕ, (a.val : ℤ) * q - (p : ℤ) * D ≠ 0 ∧
    |(((a.val : ℤ) * q - (p : ℤ) * D : ℤ) : ℝ)| ≤ R from fun a => h a a.2)
  let g := D.gcd q
  let k := D / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hgD : g ∣ D := Nat.gcd_dvd_left D q
  have hgq : g ∣ q := Nat.gcd_dvd_right D q
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
  have hkD : k * g = D := Nat.div_mul_cancel hgD
  let z (a : S) : ℤ := (a.val : ℤ) * q - (p a : ℤ) * D
  let r (a : S) : ℤ := z a / (g : ℤ)
  have hz (a : S) : r a * (g : ℤ) = z a := by
    apply Int.ediv_mul_cancel
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgq) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgD) _)
  have hr₀ (a : S) : r a ≠ 0 := by
    intro he
    have hza := hz a
    rw [he, zero_mul] at hza
    exact (hp a).1 hza.symm
  have hr (a : S) : |(r a : ℝ)| ≤ R / (g : ℝ) := by
    have hh : (r a : ℝ) * (g : ℝ) = (z a : ℝ) := by exact_mod_cast hz a
    rw [le_div_iff₀ hg', ← abs_of_pos hg', ← abs_mul, hh]
    exact (hp a).2
  let m : ℤ := ⌊R / (g : ℝ)⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg hR hg'.le)
  let T := (Finset.range g).product ((Finset.Icc (-m) m).erase 0)
  let f (a : S) : T := ⟨(a.val / k, r a), by
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (by
      rw [mul_comm g k, hkD]; exact hS a a.2)), Finset.mem_erase.mpr ⟨hr₀ a, ?_⟩⟩
    have habs : |r a| ≤ m := Int.le_floor.mpr (by simpa using hr a)
    exact Finset.mem_Icc.mpr ⟨neg_le.mp ((neg_le_abs (r a)).trans habs),
      (le_abs_self (r a)).trans habs⟩⟩
  have hf : Function.Injective f := by
    intro a b h'
    have h'₁ : a.val / k = b.val / k := congrArg (fun c : T => c.val.1) h'
    have h'₂ : r a = r b := congrArg (fun c : T => c.val.2) h'
    have h'₃ : z a = z b := by rw [← hz a, ← hz b, h'₂]
    have hmod : a.val * q ≡ b.val * q [MOD D] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨(p b : ℤ) - (p a : ℤ), ?_⟩
      push_cast
      dsimp [z] at h'₃
      linear_combination -h'₃
    have hrem : a.val % k = b.val % k := hmod.cancel_right_div_gcd hD
    apply Subtype.ext
    have ha := Nat.mod_add_div a.val k
    have hb := Nat.mod_add_div b.val k
    rw [hrem, h'₁] at ha
    exact ha.symm.trans hb
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injective hf
  have hzero : (0 : ℤ) ∈ Finset.Icc (-m) m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
  have hcardI : ((Finset.Icc (-m) m).card : ℝ) = 2 * (m : ℝ) + 1 := by
    have hh := Int.card_Icc_of_le (a := -m) (b := m) (by omega)
    exact_mod_cast (hh.trans (by ring : m + 1 - -m = 2 * m + 1))
  dsimp only [T] at hcard
  have he : ((Finset.range g).product ((Finset.Icc (-m) m).erase 0)).card =
      (Finset.range g).card * ((Finset.Icc (-m) m).erase 0).card :=
    Finset.card_product _ _
  rw [he, Finset.card_range, Nat.cast_mul, Finset.cast_card_erase_of_mem hzero,
    hcardI, add_sub_cancel_right] at hcard
  have hmr : (m : ℝ) * (g : ℝ) ≤ R := (le_div_iff₀ hg').mp (Int.floor_le _)
  nlinarith only [hcard, hmr]

private def cut (s : ℝ) (D : ℕ) : ℕ := ⌊(D : ℝ) ^ (s - 1)⌋₊ + 1

private theorem scale_product (s : ℝ) {D : ℕ} (hD : 0 < D) :
    (D : ℝ) ^ (s - 1) * ((D : ℝ) * rad s D) = 1 := by
  rw [mul_rad s hD, ← Real.rpow_add (by exact_mod_cast hD), show s - 1 + (1 - s) = 0 by ring,
    Real.rpow_zero]

-- For a large denominator, use the integer determinant and exclude the diagonal.
private theorem high_q_bound {s t : ℝ} {D q : ℕ} {S : Finset ℕ}
    (hD : 0 < D) (hq : 0 < q) (hqcut : q < cut s D)
    (hdiag : rad t D ≤ rad s D / 8) (hS : ∀ a ∈ S, a < D ∧ a.Coprime D) :
    ((sift S fun a => ∃ p : ℕ, p.Coprime q ∧ hits s t D a p q).card : ℝ)
      ≤ 4 * D * (q : ℝ) ^ (1 - t) := by
  have hR : 0 ≤ 2 * (D : ℝ) * (q : ℝ) ^ (1 - t) := by positivity
  have hc := determinant_count (S := sift S fun a => ∃ p : ℕ, p.Coprime q ∧ hits s t D a p q)
    (q := q) hD hR (fun a ha => (hS a (mem_sift.mp ha).1).1) ?_
  · nlinarith only [hc]
  intro a ha
  obtain ⟨haS, p, hp, x, hx, hxapp⟩ := mem_sift.mp ha
  have hx' : frac a D + rad s D / 8 ≤ x ∧ x ≤ frac a D + rad s D / 4 := hx
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let z : ℤ := (a : ℤ) * q - (p : ℤ) * D
  have hdet : |(z : ℝ)| = (D : ℝ) * (q : ℝ) * |frac a D - frac p q| := by
    simpa [z, frac] using det_abs (a : ℤ) (p : ℤ) hD hq
  have hzne : z ≠ 0 := by
    intro hz
    have he : frac a D = frac p q := by
      rw [hz, Int.cast_zero, abs_zero, zero_eq_mul] at hdet
      exact sub_eq_zero.mp (abs_eq_zero.mp (hdet.resolve_left (mul_pos hD' hq').ne'))
    have hqD := (frac_eq_imp hD hq (hS a haS).2 hp he).2
    rw [← he, ← hqD] at hxapp
    exact (not_lt_of_ge (le_abs_self (x - frac a D))) (by linarith [hx'.1])
  have hmain : |frac a D - frac p q| < rad s D / 4 + rad t q := by
    have hh := abs_sub_le (frac a D) x (frac p q)
    have hxpos : 0 < x - frac a D := by linarith [hx'.1, rad_pos s hD]
    rw [abs_sub_comm (frac a D) x, abs_of_pos hxpos] at hh
    linarith [hx'.2]
  have hqle : (q : ℝ) ≤ (D : ℝ) ^ (s - 1) := by
    apply le_trans _ (Nat.floor_le (by positivity))
    exact_mod_cast (Nat.lt_succ_iff.mp hqcut)
  have hsmall : (D : ℝ) * (q : ℝ) * (rad s D / 4) ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right hqle (mul_nonneg hD'.le (rad_pos s hD).le)
    rw [scale_product s hD] at hh
    nlinarith only [hh]
  have hlarge : (D : ℝ) * (q : ℝ) * rad t q = (D : ℝ) * (q : ℝ) ^ (1 - t) := by
    rw [mul_assoc, mul_rad t hq]
  refine ⟨p, hzne, ?_⟩
  have hh := mul_lt_mul_of_pos_left hmain (mul_pos hD' hq')
  rw [← hdet, mul_add, hlarge] at hh
  linarith [int_abs_ge_one hzne]

private def localSmall (t : ℝ) (Q : ℕ) : Prop :=
  400 * (Q : ℝ) ^ (2 - t) * (1 - (2 : ℝ) ^ (2 - t))⁻¹ ≤ 1 / 100

private theorem eventually_localSmall {t : ℝ} (ht : 2 < t) :
    ∀ᶠ Q : ℕ in atTop, localSmall t Q := by
  have ht' : 0 < t - 2 := sub_pos.mpr ht
  have hr := (tendsto_rpow_neg_atTop ht').comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun Q : ℕ => 400 * (Q : ℝ) ^ (2 - t) * (1 - (2 : ℝ) ^ (2 - t))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_sub, mul_zero, zero_mul] using
      (hr.const_mul 400).mul_const (1 - (2 : ℝ) ^ (2 - t))⁻¹
  exact h.eventually_le_const (by norm_num)

private theorem exists_dyadic_bin {Q q K : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hM : q < 2 ^ K * Q) : ∃ j < K, 2 ^ j * Q ≤ q ∧ q < 2 * (2 ^ j * Q) := by
  let j := Nat.log 2 (q / Q)
  have hqpos : 0 < q / Q := Nat.div_pos hq hQ
  have hlow : 2 ^ j * Q ≤ q :=
    (Nat.le_div_iff_mul_le hQ).mp (Nat.pow_log_le_self _ hqpos.ne')
  have hhi : q < 2 ^ (j + 1) * Q :=
    (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hj : j < K := by
    by_contra! h
    exact hM.not_ge ((Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide) h)).trans hlow)
  rw [pow_succ', mul_assoc] at hhi
  exact ⟨j, hj, hlow, hhi⟩

private theorem exists_tail_cut {t L : ℝ} (hL : 0 < L) {Q : ℕ}
    (hQ : 0 < Q) :
    ∃ K : ℕ, (∑' j : ℕ, ((j + 2 ^ K * Q : ℕ) : ℝ) ^ (1 - t)) ≤ L / 400 := by
  have htail := _root_.tendsto_sum_nat_add (f := fun q : ℕ => (q : ℝ) ^ (1 - t))
  have hQQ : Tendsto (fun K : ℕ => (2 : ℕ) ^ K * Q) atTop atTop := by
    refine tendsto_atTop_mono (fun K => ?_) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
    exact Nat.le_mul_of_pos_right _ hQ
  exact ((htail.comp hQQ).eventually_le_const (by positivity : 0 < L / 400)).exists

private def branch (L : ℝ) (D : ℕ) : ℕ := ⌊L * (D : ℝ) / 10⌋₊

private def GoodStep (s t L : ℝ) (Q D : ℕ) : Prop :=
  ∀ l : ℝ, 0 ≤ l → l + L ≤ 1 → ∃ f : Fin (branch L D) ↪o ℕ,
    ∀ i, f i < D ∧ (f i).Coprime D ∧ child s D (f i) ⊆ Icc l (l + L) ∧
      ∀ p q : ℕ, Q ≤ q → q < cut s D → p.Coprime q → ¬ hits s t D (f i) p q

private theorem branch_bounds {L : ℝ} {D : ℕ} (h : 120 ≤ L * (D : ℝ)) :
    2 ≤ branch L D ∧ L * (D : ℝ) / 20 ≤ (branch L D : ℝ) := by
  have hl := Nat.lt_floor_add_one (L * (D : ℝ) / 10)
  change _ < (branch L D : ℝ) + 1 at hl
  refine ⟨?_, by linarith⟩
  exact_mod_cast (show (2 : ℝ) ≤ (branch L D : ℝ) by linarith)

-- The two deletion counts leave enough children uniformly in the parent interval.
private theorem good_at_scale {s t L : ℝ} {Q N K : ℕ}
    (hs : 2 ≤ s) (ht : s < t) (hL : 0 < L) (hQ : 0 < Q)
    (hLQ : 1 / 8 ≤ L * (Q : ℝ) ^ 2) (hsmall : localSmall t Q)
    (hbig : 120 ≤ L * ((3 ^ N : ℕ) : ℝ))
    (hgrid : 1 ≤ ((3 ^ N : ℕ) : ℝ) * rad t (2 ^ K * Q))
    (hdiag : rad t (3 ^ N) ≤ rad s (3 ^ N) / 8)
    (htail : (∑' j : ℕ, ((j + 2 ^ K * Q : ℕ) : ℝ) ^ (1 - t)) ≤ L / 400) :
    GoodStep s t L Q (3 ^ N) := by
  classical
  intro l hl hu
  let D := (3 : ℕ) ^ N
  let M := (2 : ℕ) ^ K * Q
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have ht₂ : 2 < t := hs.trans_lt ht
  have hM : 0 < M := by dsimp [M]; positivity
  let a₀ := ⌈l * (D : ℝ) / 3⌉₊
  let R := ⌊L * (D : ℝ) / 7⌋₊
  let C := (Finset.range R).image (fun j => 3 * (a₀ + j) + 1)
  have hCcard : C.card = R := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ (by
      intro a b h
      change 3 * (a₀ + a) + 1 = 3 * (a₀ + b) + 1 at h
      omega), Finset.card_range]
  have hCsize : L * (D : ℝ) / 8 ≤ (C.card : ℝ) := by
    rw [hCcard]
    change 120 ≤ L * (D : ℝ) at hbig
    linarith [Nat.lt_floor_add_one (L * (D : ℝ) / 7)]
  have hCinfo (a : ℕ) (ha : a ∈ C) :
      a < D ∧ a.Coprime D ∧ child s D a ⊆ Icc l (l + L) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hj' : (j : ℝ) ≤ L * (D : ℝ) / 7 :=
      (by exact_mod_cast (Finset.mem_range.mp hj).le : (j : ℝ) ≤ (R : ℝ)).trans
        (Nat.floor_le (by positivity))
    have ha₀ := Nat.le_ceil (l * (D : ℝ) / 3)
    have ha₁ := Nat.ceil_lt_add_one (show 0 ≤ l * (D : ℝ) / 3 by positivity)
    have hl' : l ≤ frac (3 * (a₀ + j) + 1) D := by
      apply (le_div_iff₀ hD').mpr
      push_cast
      change l * (D : ℝ) / 3 ≤ (a₀ : ℝ) at ha₀
      linarith [show 0 ≤ (j : ℝ) by positivity]
    have hu' : frac (3 * (a₀ + j) + 1) D ≤ l + L / 2 := by
      apply (div_le_iff₀ hD').mpr
      push_cast
      change (a₀ : ℝ) < l * (D : ℝ) / 3 + 1 at ha₁
      change 120 ≤ L * (D : ℝ) at hbig
      linarith only [ha₁, hj', hbig]
    have hlt : frac (3 * (a₀ + j) + 1) D < 1 := by linarith
    have hlt' := (div_lt_iff₀ hD').mp hlt
    have hshift : rad s D / 4 ≤ L / 2 := by
      have h := rad_le_inv (by linarith : 1 ≤ s) hD
      have h' : (D : ℝ)⁻¹ ≤ L := by
        rw [← one_div, div_le_iff₀ hD']
        change 120 ≤ L * (D : ℝ) at hbig
        linarith
      linarith
    have hc : (3 * (a₀ + j) + 1).Coprime 3 := by
      apply Nat.Coprime.symm
      apply (Nat.prime_three.coprime_iff_not_dvd).2
      omega
    have haD : 3 * (a₀ + j) + 1 < D := by exact_mod_cast (one_mul (D : ℝ) ▸ hlt')
    refine ⟨haD, hc.pow_right _, ?_⟩
    intro x hx
    exact ⟨by linarith [hx.1, rad_pos s hD], by linarith [hx.2]⟩
  let badL := sift C fun a => ∃ j ∈ Finset.range K, ∃ p q : ℕ,
    2 ^ j * Q ≤ q ∧ q < 2 * (2 ^ j * Q) ∧ p.Coprime q ∧ hits s t D a p q
  let badH := sift C fun a => ∃ q ∈ Finset.Ico M (cut s D),
    ∃ p : ℕ, p.Coprime q ∧ hits s t D a p q
  have hLo : (badL.card : ℝ) ≤ L * (D : ℝ) / 100 := by
    have h₁ (j : ℕ) (hj : j ∈ Finset.range K) :
        (((sift C fun a => ∃ p q : ℕ,
          2 ^ j * Q ≤ q ∧ q < 2 * (2 ^ j * Q) ∧ p.Coprime q ∧ hits s t D a p q).card : ℕ) : ℝ)
          ≤ 400 * L * D * ((2 ^ j * Q : ℕ) : ℝ) ^ (2 - t) := by
      have hQ' : Q ≤ 2 ^ j * Q := Nat.le_mul_of_pos_left _ (by positivity)
      have hQ'' : 0 < 2 ^ j * Q := hQ.trans_le hQ'
      have hQsq : 1 / 8 ≤ L * ((2 ^ j * Q : ℕ) : ℝ) ^ 2 :=
        hLQ.trans (by gcongr)
      have hQM : 2 ^ j * Q ≤ M :=
        Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj).le)
      have hg : 1 ≤ (D : ℝ) * rad t (2 ^ j * Q) := hgrid.trans
        (mul_le_mul_of_nonneg_left (rad_mono_den ((zero_le_two : (0 : ℝ) ≤ 2).trans ht₂.le) hQ'' hQM) hD'.le)
      exact low_bin_bound (by linarith) ht₂.le hL hu hD hQ'' hQsq hg (fun a ha => (hCinfo a ha).2.2)
    let b : ℝ := 2 ^ (2 - t)
    have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hb₀ : 0 ≤ b := by dsimp [b]; positivity
    have hsum : (∑ j ∈ Finset.range K, b ^ j) ≤ (1 - b)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hb₀ hb]
      exact (summable_geometric_of_lt_one hb₀ hb).sum_le_tsum _ (fun _ _ => by positivity)
    calc
      _ ≤ ∑ j ∈ Finset.range K, 400 * L * (D : ℝ) * ((2 ^ j * Q : ℕ) : ℝ) ^ (2 - t) :=
        card_exists_le_sum _ _ _ _ h₁
      _ = (L * D) * (400 * (Q : ℝ) ^ (2 - t)) * ∑ j ∈ Finset.range K, b ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ j) (by positivity),
          pow_rpow_comm (by norm_num : 0 ≤ (2 : ℝ))]
        dsimp [b]
        ring
      _ ≤ (L * D) * (400 * (Q : ℝ) ^ (2 - t)) * (1 - b)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ L * D / 100 := by
        have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ L * (D : ℝ) by positivity)
        change (L * (D : ℝ)) * (400 * (Q : ℝ) ^ (2 - t) * (1 - b)⁻¹) ≤ _ at hh
        linarith only [hh]
  have hHi : (badH.card : ℝ) ≤ L * (D : ℝ) / 100 := by
    have summ := Real.summable_nat_rpow.mpr (show 1 - t < -1 by linarith)
    have hsum : (∑ q ∈ Finset.Ico M (cut s D), (q : ℝ) ^ (1 - t)) ≤ L / 400 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [Nat.add_comm M]
      calc
        _ ≤ ∑' j : ℕ, ((j + M : ℕ) : ℝ) ^ (1 - t) :=
          ((summable_nat_add_iff M).2 summ).sum_le_tsum _ (fun _ _ => by positivity)
        _ ≤ _ := htail
    calc
      _ ≤ ∑ q ∈ Finset.Ico M (cut s D), 4 * (D : ℝ) * (q : ℝ) ^ (1 - t) := by
        refine card_exists_le_sum _ _ _ _ (fun q hq => ?_)
        have hh := Finset.mem_Ico.mp hq
        exact high_q_bound hD (hM.trans_le hh.1) hh.2 hdiag (fun a ha =>
          ⟨(hCinfo a ha).1, (hCinfo a ha).2.1⟩)
      _ ≤ L * (D : ℝ) / 100 := by
        rw [← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * (D : ℝ) by positivity)]
  let good := C \ (badL ∪ badH)
  have hsubset : badL ∪ badH ⊆ C := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => (mem_sift.mp h).1) (fun h => (mem_sift.mp h).1)
  have hcard₁ : (good.card : ℝ) + ((badL ∪ badH).card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubset
  have hcard₂ : ((badL ∪ badH).card : ℝ) ≤ (badL.card : ℝ) + (badH.card : ℝ) := by
    exact_mod_cast Finset.card_union_le badL badH
  have hB : branch L D ≤ good.card := by
    have h := Nat.floor_le (show 0 ≤ L * (D : ℝ) / 10 by positivity)
    change (branch L D : ℝ) ≤ L * (D : ℝ) / 10 at h
    exact_mod_cast (show (branch L D : ℝ) ≤ (good.card : ℝ) by
      linarith only [h, hCsize, hLo, hHi, hcard₁, hcard₂])
  let f := good.orderEmbOfCardLe hB
  refine ⟨f, fun i => ?_⟩
  have hfi : f i ∈ good := Finset.orderEmbOfCardLe_mem _ _ _
  obtain ⟨hfiC, hfiBad⟩ := Finset.mem_sdiff.mp hfi
  obtain ⟨hfiD, hfiCo, hfiSub⟩ := hCinfo (f i) hfiC
  refine ⟨hfiD, hfiCo, hfiSub, fun p q hq hqD hp hh => ?_⟩
  apply hfiBad
  by_cases hqM : q < M
  · obtain ⟨j, hj, hqlo, hqhi⟩ := exists_dyadic_bin hQ hq hqM
    exact Finset.mem_union_left _ (mem_sift.mpr ⟨hfiC, j, Finset.mem_range.mpr hj, p, q,
      hqlo, hqhi, hp, hh⟩)
  · exact Finset.mem_union_right _ (mem_sift.mpr ⟨hfiC, q,
      Finset.mem_Ico.mpr ⟨le_of_not_gt hqM, hqD⟩, p, hp, hh⟩)

private def width (s : ℝ) (D : ℕ) : ℝ := rad s D / 8

private def start (s : ℝ) (D a : ℕ) : ℝ := frac a D + width s D

private theorem child_eq (s : ℝ) (D a : ℕ) :
    child s D a = Icc (start s D a) (start s D a + width s D) := by
  unfold child start width
  congr 1
  ring

private theorem width_pos (s : ℝ) {D : ℕ} (hD : 0 < D) : 0 < width s D :=
  div_pos (rad_pos s hD) (by norm_num)

private theorem cut_ge (s : ℝ) (D : ℕ) : (D : ℝ) ^ (s - 1) ≤ (cut s D : ℝ) := by
  exact le_of_lt (by simpa only [cut, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one ((D : ℝ) ^ (s - 1)))

private theorem cut_pos (s : ℝ) (D : ℕ) : 0 < cut s D := by simp [cut]

private theorem cut_mono {s : ℝ} (hs : 1 ≤ s) : Monotone (cut s) := by
  intro a b h
  exact Nat.succ_le_succ (Nat.floor_mono (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast h) (by linarith)))

private theorem width_cut {s : ℝ} (hs : 2 ≤ s) {D : ℕ} (hD : 0 < D) :
    1 / 8 ≤ width s D * (cut s D : ℝ) ^ 2 := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have H : rad s D * ((D : ℝ) ^ (s - 1)) ^ 2 = (D : ℝ) ^ (s - 2) := by
    rw [rad, ← Real.rpow_natCast, ← Real.rpow_mul hD'.le, ← Real.rpow_add hD']
    congr 1
    push_cast
    ring
  have hl : 1 ≤ rad s D * ((D : ℝ) ^ (s - 1)) ^ 2 := by
    rw [H]
    exact Real.one_le_rpow hD₁ (by linarith)
  have hc : ((D : ℝ) ^ (s - 1)) ^ 2 ≤ (cut s D : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (cut_ge s D) 2
  have hm := mul_le_mul_of_nonneg_left hc (rad_pos s hD).le
  unfold width
  linarith only [hm, hl]

private theorem tendsto_three_nat : Tendsto (fun n : ℕ => (3 : ℕ) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

private theorem tendsto_three_real : Tendsto (fun n : ℕ => ((3 ^ n : ℕ) : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_three_nat

private theorem tendsto_cut_three {s : ℝ} (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ => cut s (3 ^ n)) atTop atTop := by
  refine tendsto_atTop.mpr fun q => ?_
  have ht := (tendsto_rpow_atTop (show 0 < s - 1 by linarith)).comp tendsto_three_real
  filter_upwards [ht.eventually_ge_atTop (q : ℝ)] with N hN
  exact_mod_cast (show (q : ℝ) ≤ (cut s (3 ^ N) : ℝ) from hN.trans (cut_ge s _))

private theorem width_power {s d : ℝ} {D : ℕ} (hD : 0 < D) :
    (D : ℝ) * (width s D) ^ d = (1 / 8 : ℝ) ^ d * (D : ℝ) ^ (1 - s * d) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have he : width s D = (1 / 8 : ℝ) * (D : ℝ) ^ (-s) := by unfold width rad; ring
  rw [he, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hD'.le]
  rw [show 1 - s * d = 1 + (-s) * d by ring, Real.rpow_add hD', Real.rpow_one]
  ring

private theorem eventually_good {s t d L : ℝ} {Q : ℕ}
    (hs : 2 ≤ s) (ht : s < t) (hd : s * d < 1) (hL : 0 < L) (hQ : 0 < Q)
    (hLQ : 1 / 8 ≤ L * (Q : ℝ) ^ 2) (hsmall : localSmall t Q) :
    ∀ᶠ N : ℕ in atTop,
      let D := (3 : ℕ) ^ N
      let B := branch L D
      2 ≤ B ∧ L * (D : ℝ) / 20 ≤ (B : ℝ) ∧ 1 / (B : ℝ) ≤ (width s D) ^ d ∧
        GoodStep s t L Q D := by
  obtain ⟨K, htail⟩ := exists_tail_cut (t := t) hL hQ
  let M := (2 : ℕ) ^ K * Q
  have hM : 0 < M := by dsimp [M]; positivity
  have hρ := rad_pos t hM
  have hdlim := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp tendsto_three_real
  have hdiag := hdlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)
  let c : ℝ := (1 / 8 : ℝ) ^ d
  have hc : 0 < c := by dsimp [c]; positivity
  have hplim := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tendsto_three_real
  have hgrowth := hplim.eventually_ge_atTop (20 / (L * c))
  filter_upwards [tendsto_three_real.eventually_ge_atTop (120 / L),
    tendsto_three_real.eventually_ge_atTop (1 / rad t M), hdiag, hgrowth] with N hN hM' hdiag' hgrowth'
  dsimp only
  let D := (3 : ℕ) ^ N
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hbig : 120 ≤ L * (D : ℝ) := by
    have hh := (div_le_iff₀ hL).mp hN
    exact (mul_comm (D : ℝ) L) ▸ hh
  have hgrid : 1 ≤ (D : ℝ) * rad t M := (div_le_iff₀ hρ).mp hM'
  have hds : rad t D ≤ rad s D / 8 := by
    have he : rad s D * rad (t - s) D = rad t D := by
      simp only [rad, ← Real.rpow_add hD']
      congr 1
      ring
    change rad (t - s) D ≤ 1 / 8 at hdiag'
    rw [← he, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (one_div (8 : ℝ) ▸ hdiag') (rad_pos s hD).le
  obtain ⟨hB, hBsize⟩ := branch_bounds hbig
  have hB' : 0 < (branch L D : ℝ) := by exact_mod_cast (by omega : 0 < branch L D)
  have hpow : 1 ≤ (L * (D : ℝ) / 20) * (width s D) ^ d := by
    calc
      1 ≤ ((D : ℝ) ^ (1 - s * d) * (L * c)) / 20 := by
        have hh := (div_le_iff₀ (mul_pos hL hc)).mp hgrowth'
        change 20 ≤ (D : ℝ) ^ (1 - s * d) * (L * c) at hh
        linarith only [hh]
      _ = _ := by
        rw [show L * (D : ℝ) / 20 * width s D ^ d =
          L * ((D : ℝ) * width s D ^ d) / 20 by ring, width_power hD]
        dsimp [c]
        ring
  refine ⟨hB, hBsize, (div_le_iff₀ hB').mpr ?_, good_at_scale hs ht hL hQ hLQ hsmall
    hbig hgrid hds htail⟩
  have hm := mul_le_mul_of_nonneg_right hBsize (Real.rpow_nonneg (width_pos s hD).le d)
  exact (hpow.trans hm).trans_eq (mul_comm _ _)

private def expo (s : ℝ) (n : ℕ) : ℝ := s + 1 / ((n : ℝ) + 1)

private theorem expo_gt (s : ℝ) (n : ℕ) : s < expo s n := by
  unfold expo
  linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]

private theorem expo_tendsto (s : ℝ) : Tendsto (expo s) atTop (𝓝 s) := by
  change Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s

-- The chosen scale and branching data are the same for all parents at a level.
private structure Scheme (s d : ℝ) where
  N : ℕ → ℕ
  Npos : ∀ n, 0 < N n
  Nmono : StrictMono N
  step : ∀ n : ℕ,
    let D₀ := (3 : ℕ) ^ (N n)
    let D := (3 : ℕ) ^ (N (n + 1))
    let L := width s D₀
    let B := branch L D
    2 ≤ B ∧ L * (D : ℝ) / 20 ≤ (B : ℝ) ∧ 1 / (B : ℝ) ≤ (width s D) ^ d ∧
      GoodStep s (expo s n) L (cut s D₀) D

private theorem scheme_exists {s d : ℝ} (hs : 2 ≤ s) (hd : s * d < 1) :
    Nonempty (Scheme s d) := by
  let A (n : ℕ) := {N : ℕ // 0 < N ∧ localSmall (expo s n) (cut s (3 ^ N))}
  have hA (n : ℕ) : ∀ᶠ N : ℕ in atTop, 0 < N ∧ localSmall (expo s n) (cut s (3 ^ N)) :=
    (eventually_gt_atTop 0).and ((tendsto_cut_three hs).eventually
      (eventually_localSmall (hs.trans_lt (expo_gt s n))))
  obtain ⟨N₀, hN₀⟩ := (hA 0).exists
  have hnext (n : ℕ) (N : A n) :
      ∃ m : A (n + 1), N.val < m.val ∧
        (let D₀ := (3 : ℕ) ^ N.val
         let D := (3 : ℕ) ^ m.val
         let L := width s D₀
         let B := branch L D
         2 ≤ B ∧ L * (D : ℝ) / 20 ≤ (B : ℝ) ∧ 1 / (B : ℝ) ≤ (width s D) ^ d ∧
           GoodStep s (expo s n) L (cut s D₀) D) := by
    have hp : 0 < (3 : ℕ) ^ N.val := by positivity
    have h := eventually_good hs (expo_gt s n) hd (width_pos s hp)
      (cut_pos s _) (width_cut hs hp) N.2.2
    obtain ⟨m, hm₀, hm₁, hm₂⟩ := ((hA (n + 1)).and ((eventually_gt_atTop N.val).and h)).exists
    exact ⟨⟨m, hm₀⟩, hm₁, hm₂⟩
  choose next hnext' using hnext
  let Ns : ∀ n, A n := Nat.rec ⟨N₀, hN₀⟩ next
  exact ⟨⟨fun n => (Ns n).val, fun n => (Ns n).2.1,
    strictMono_nat_of_lt_succ fun n => (hnext' n (Ns n)).1, fun n => (hnext' n (Ns n)).2⟩⟩

namespace Scheme

variable {s d : ℝ} (T : Scheme s d)

def D (n : ℕ) : ℕ := 3 ^ (T.N n)

def L (n : ℕ) : ℝ := width s (T.D n)

def Q (n : ℕ) : ℕ := cut s (T.D n)

def B (n : ℕ) : ℕ := branch (T.L n) (T.D (n + 1))

theorem D_pos (n : ℕ) : 0 < T.D n := by unfold D; positivity

theorem D_ge_three (n : ℕ) : 3 ≤ T.D n := by
  simpa only [D, pow_one] using
    Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ T.N n from T.Npos n)

theorem D_mono : StrictMono T.D := fun _ _ h => pow_lt_pow_right₀ (by decide) (T.Nmono h)

theorem Q_mono (hs : 2 ≤ s) : Monotone T.Q :=
  (cut_mono (by linarith : 1 ≤ s)).comp T.D_mono.monotone

theorem Q_tendsto (hs : 2 ≤ s) : Tendsto T.Q atTop atTop :=
  (tendsto_cut_three hs).comp T.Nmono.tendsto_atTop

theorem L_pos (n : ℕ) : 0 < T.L n := width_pos s (T.D_pos n)

theorem L_le_one (hs : 2 ≤ s) (n : ℕ) : T.L n ≤ 1 := by
  unfold L width
  linarith [rad_le_one (by linarith : 0 ≤ s) (T.D_pos n)]

theorem B_large (n : ℕ) : 2 ≤ T.B n := (T.step n).1

theorem B_pos (n : ℕ) : 0 < (T.B n : ℝ) := by
  exact_mod_cast ((by decide : 0 < (2 : ℕ)).trans_le (T.B_large n))

theorem B_size (n : ℕ) : T.L n * (T.D (n + 1) : ℝ) / 20 ≤ (T.B n : ℝ) :=
  (T.step n).2.1

theorem B_inv (n : ℕ) : 1 / (T.B n : ℝ) ≤ T.L (n + 1) ^ d :=
  (T.step n).2.2.1

theorem good (n : ℕ) : GoodStep s (expo s n) (T.L n) (T.Q n) (T.D (n + 1)) :=
  (T.step n).2.2.2

def numerator (n : ℕ) (l : ℝ) (i : Fin (T.B n)) : ℕ := by
  classical
  exact if h : 0 ≤ l ∧ l + T.L n ≤ 1 then (T.good n l h.1 h.2).choose i else 0

theorem numerator_mono (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (hu : l + T.L n ≤ 1) :
    StrictMono (T.numerator n l) := by
  classical
  intro i j hij
  have hv : 0 ≤ l ∧ l + T.L n ≤ 1 := ⟨hl, hu⟩
  simpa only [numerator, dif_pos hv] using (T.good n l hl hu).choose.strictMono hij

theorem numerator_spec (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (hu : l + T.L n ≤ 1) (i : Fin (T.B n)) :
    let a := T.numerator n l i
    a < T.D (n + 1) ∧ a.Coprime (T.D (n + 1)) ∧ child s (T.D (n + 1)) a ⊆ Icc l (l + T.L n) ∧
      ∀ p q : ℕ, T.Q n ≤ q → q < T.Q (n + 1) → p.Coprime q → ¬ hits s (expo s n) (T.D (n + 1)) a p q := by
  classical
  have hv : 0 ≤ l ∧ l + T.L n ≤ 1 := ⟨hl, hu⟩
  simpa only [numerator, dif_pos hv, Q] using (T.good n l hl hu).choose_spec i

-- A sequence of digits selects nested physical intervals.
def Digits := ∀ n : ℕ, Fin (T.B n)

def left (u : T.Digits) : ℕ → ℝ
  | 0 => start s (T.D 0) 1
  | n + 1 => start s (T.D (n + 1)) (T.numerator n (left u n) (u n))

def X (u : T.Digits) (n : ℕ) : Set ℝ := Icc (T.left u n) (T.left u n + T.L n)

theorem root_left_pos (u : T.Digits) : 0 < T.left u 0 := by
  have h : 0 < frac 1 (T.D 0) := div_pos (by norm_num) (by exact_mod_cast T.D_pos 0)
  rw [left, start]
  exact add_pos h (width_pos s (T.D_pos 0))

theorem root_right_lt (hs : 2 ≤ s) (u : T.Digits) : T.left u 0 + T.L 0 < 1 := by
  have hD : (3 : ℝ) ≤ (T.D 0 : ℝ) := by exact_mod_cast T.D_ge_three 0
  have hq : (T.D 0 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hD
  have hr := (rad_le_inv (by linarith : 1 ≤ s) (T.D_pos 0)).trans hq
  rw [left, L, start, width, frac, Nat.cast_one, one_div]
  linarith

theorem X_nonempty (u : T.Digits) (n : ℕ) : (T.X u n).Nonempty :=
  nonempty_Icc.mpr (by linarith [T.L_pos n])

theorem X_subset_of_valid (u : T.Digits) (n : ℕ) (hl : 0 ≤ T.left u n) (hu : T.left u n + T.L n ≤ 1) :
    T.X u (n + 1) ⊆ T.X u n := by
  have h := (T.numerator_spec n hl hu (u n)).2.2.1
  rw [child_eq] at h
  exact h

theorem valid_left (hs : 2 ≤ s) (u : T.Digits) (n : ℕ) :
    0 ≤ T.left u n ∧ T.left u n + T.L n ≤ 1 := by
  induction n with
  | zero => exact ⟨(T.root_left_pos u).le, (T.root_right_lt hs u).le⟩
  | succ n ih =>
    have h := T.X_subset_of_valid u n ih.1 ih.2
    have he : T.left u (n + 1) ≤ T.left u (n + 1) + T.L (n + 1) :=
      le_add_of_nonneg_right (T.L_pos (n + 1)).le
    exact ⟨ih.1.trans (h ⟨le_rfl, he⟩).1, (h ⟨he, le_rfl⟩).2.trans ih.2⟩

theorem X_nested (hs : 2 ≤ s) (u : T.Digits) : Antitone (T.X u) :=
  antitone_nat_of_succ_le fun n => T.X_subset_of_valid u n (T.valid_left hs u n).1 (T.valid_left hs u n).2

theorem X_exists (hs : 2 ≤ s) (u : T.Digits) : ∃ x : ℝ, ∀ n, x ∈ T.X u n := by
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (T.X u) (fun n => T.X_nested hs u (Nat.le_succ n)) (T.X_nonempty u)
    isCompact_Icc (fun _ => isClosed_Icc)
  simpa only [Set.nonempty_def, Set.mem_iInter] using hne

theorem find_cut (hs : 2 ≤ s) {q N : ℕ} (hq : T.Q N ≤ q) :
    ∃ n ≥ N, T.Q n ≤ q ∧ q < T.Q (n + 1) := by
  have h : ∃ n, q < T.Q n := by
    obtain ⟨n, hn⟩ := ((T.Q_tendsto hs).eventually_ge_atTop (q + 1)).exists
    exact ⟨n, Nat.lt_of_succ_le hn⟩
  have hfind : q < T.Q (Nat.find h) := Nat.find_spec h
  have hN : N < Nat.find h := by
    by_contra! hle
    exact hfind.not_ge ((T.Q_mono hs hle).trans hq)
  let n := Nat.find h - 1
  have hn : n + 1 = Nat.find h := by dsimp [n]; omega
  exact ⟨n, by omega, le_of_not_gt (Nat.find_min h (by omega)), hn ▸ hfind⟩

theorem left_prefix (u v : T.Digits) (n : ℕ) (h : ∀ j < n, u j = v j) :
    T.left u n = T.left v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [left, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem X_at_child (u : T.Digits) (n : ℕ) :
    T.X u (n + 1) = child s (T.D (n + 1)) (T.numerator n (T.left u n) (u n)) := by
  rw [child_eq]
  rfl

theorem child_close {D a : ℕ} (hD : 0 < D) {x : ℝ} (hx : x ∈ child s D a) :
    frac a D < x ∧ |x - frac a D| < rad s D := by
  have h₁ : frac a D + rad s D / 8 ≤ x := hx.1
  have h₂ : x ≤ frac a D + rad s D / 4 := hx.2
  have hp := rad_pos s hD
  have hh : frac a D < x := by linarith
  refine ⟨hh, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hh)]
  linarith

theorem path_mem_exact (hs : 2 ≤ s) (u : T.Digits) {x : ℝ} (hx : ∀ n, x ∈ T.X u n) :
    x ∈ exactRestrictedSet s := by
  have h01 : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(T.root_left_pos u).trans_le (hx 0).1, (hx 0).2.trans_lt (T.root_right_lt hs u)⟩
  let a (n : ℕ) := T.numerator n (T.left u n) (u n)
  have H (n : ℕ) : x ∈ child s (T.D (n + 1)) (a n) := (T.X_at_child u n) ▸ hx (n + 1)
  have hc (n : ℕ) := child_close (T.D_pos (n + 1)) (H n)
  have hirr : Irrational x := by
    rintro ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := (T.D_mono.tendsto_atTop.eventually_ge_atTop (r.den + 1)).exists
    have hn' : r.den < T.D (n + 1) :=
      (show r.den < T.D n from Nat.lt_of_succ_le hn).trans (T.D_mono (Nat.lt_succ_self n))
    have hdist : 1 / ((T.D (n + 1) : ℝ) * (r.den : ℝ)) ≤
        |frac (a n) (T.D (n + 1)) - (r : ℝ)| := by
      have hh := frac_sep (a n : ℤ) r.num (T.D_pos (n + 1)) r.den_pos (by
        simpa [frac, Rat.cast_def] using (hc n).1.ne)
      simpa [frac, Rat.cast_def] using hh
    have hdist' : |frac (a n) (T.D (n + 1)) - (r : ℝ)| < rad s (T.D (n + 1)) :=
      (abs_sub_comm _ _).trans_lt (hc n).2
    have hrad := rad_le_sq_inv hs (T.D_pos (n + 1))
    have hh : ((T.D (n + 1) : ℝ) ^ 2)⁻¹ <
        1 / ((T.D (n + 1) : ℝ) * (r.den : ℝ)) := by
      rw [← one_div]
      have hDreal : 0 < (T.D (n + 1) : ℝ) := by exact_mod_cast T.D_pos (n + 1)
      have hrreal : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
      apply one_div_lt_one_div_of_lt (mul_pos hDreal hrreal)
      rw [pow_two]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hn') hDreal
    exact (hdist.trans hdist'.le).not_gt (hh.trans_le' hrad)
  refine ⟨h01, hirr, ?_, ?_⟩
  · let f (n : ℕ) := (a n, T.D (n + 1))
    have hf : Function.Injective f := by
      intro n m he
      have h' : T.D (n + 1) = T.D (m + 1) := congrArg Prod.snd he
      exact Nat.succ.inj (T.D_mono.injective h')
    refine (infinite_range_of_injective hf).mono ?_
    rintro _ ⟨n, rfl⟩
    have hspec := T.numerator_spec n (T.valid_left hs u n).1 (T.valid_left hs u n).2 (u n)
    exact ⟨T.D_pos _, ⟨T.N _, rfl⟩, hspec.2.1, by simpa [frac, rad_eq] using (hc n).2⟩
  · intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((expo_tendsto s).eventually_le_const ht)
    refine (finite_small_denominators h01.2 (by linarith) univ (T.Q N)).subset ?_
    intro b hb
    refine ⟨hb, ?_⟩
    by_contra! hq
    obtain ⟨n, hn, hn₁, hn₂⟩ := T.find_cut hs hq
    have hr : rad t b.2 ≤ rad (expo s n) b.2 :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb.1) (neg_le_neg (hN n hn))
    have happ : |x - frac b.1 b.2| < rad t b.2 := by simpa only [rad_eq, frac] using hb.2.2.2
    exact (T.numerator_spec n (T.valid_left hs u n).1 (T.valid_left hs u n).2 (u n)).2.2.2
      b.1 b.2 hn₁ hn₂ hb.2.2.1 ⟨x, H n, happ.trans_le hr⟩

end Scheme

namespace Scheme

variable {s d : ℝ} (T : Scheme s d)

-- Each physical interval is paired with an equal subdivision of its parent code interval.
def codeLen : ℕ → ℝ
  | 0 => T.L 0 ^ d
  | n + 1 => codeLen n / (T.B n : ℝ)

theorem codeLen_pos (n : ℕ) : 0 < T.codeLen n := by
  induction n with
  | zero => exact Real.rpow_pos_of_pos (T.L_pos 0) d
  | succ n ih => exact div_pos ih (T.B_pos n)

theorem codeLen_le_one (hs : 2 ≤ s) (hd : 0 ≤ d) (n : ℕ) : T.codeLen n ≤ 1 := by
  induction n with
  | zero => exact Real.rpow_le_one (T.L_pos 0).le (T.L_le_one hs 0) hd
  | succ n ih =>
    rw [codeLen, div_le_iff₀ (T.B_pos n), one_mul]
    exact ih.trans (by exact_mod_cast (show 1 ≤ T.B n from (by decide : 1 ≤ (2 : ℕ)).trans (T.B_large n)))

theorem codeLen_le_power (hs : 2 ≤ s) (hd : 0 ≤ d) (n : ℕ) : T.codeLen n ≤ (T.L n) ^ d := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [codeLen]
    exact (div_le_div_of_nonneg_right (T.codeLen_le_one hs hd n) (T.B_pos n).le).trans (T.B_inv n)

theorem codeLen_tendsto (hs : 2 ≤ s) (hd : 0 ≤ d) : Tendsto T.codeLen atTop (𝓝 0) := by
  have hb (n : ℕ) : T.codeLen n ≤ ((1 : ℝ) / 2) ^ n := by
    induction n with
    | zero => simpa using T.codeLen_le_one hs hd 0
    | succ n ih =>
      rw [codeLen, pow_succ, ← div_eq_mul_one_div]
      refine (div_le_div_of_nonneg_right ih (T.B_pos n).le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by exact_mod_cast T.B_large n)
  exact squeeze_zero (fun n => (T.codeLen_pos n).le) hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

def codeLeft (u : T.Digits) : ℕ → ℝ
  | 0 => 0
  | n + 1 => codeLeft u n + (u n : ℕ) * T.codeLen (n + 1)

def Y (u : T.Digits) (n : ℕ) : Set ℝ :=
  Icc (T.codeLeft u n) (T.codeLeft u n + T.codeLen n)

theorem code_prefix (u v : T.Digits) (n : ℕ) (h : ∀ j < n, u j = v j) :
    T.codeLeft u n = T.codeLeft v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [codeLeft, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem codeLen_partition (n : ℕ) :
    (T.B n : ℝ) * T.codeLen (n + 1) = T.codeLen n := by
  rw [codeLen]
  field_simp [(T.B_pos n).ne']

private theorem interval_digit {y l r : ℝ} {B : ℕ} (hr : 0 < r) (hB : 0 < B)
    (hy : y ∈ Icc l (l + (B : ℝ) * r)) :
    ∃ i : Fin B, y ∈ Icc (l + (i.val : ℝ) * r) (l + (i.val : ℝ) * r + r) := by
  let k := ⌊(y - l) / r⌋₊
  have hk : (k : ℝ) ≤ (y - l) / r := Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hr.le)
  by_cases hkb : k < B
  · refine ⟨⟨k, hkb⟩, ?_, ?_⟩
    · have hh := (le_div_iff₀ hr).mp hk
      linarith only [hh]
    · have hnext : (y - l) / r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hh := (div_lt_iff₀ hr).mp hnext
      linarith only [hh]
  · have hBy := (le_div_iff₀ hr).mp
      ((by exact_mod_cast le_of_not_gt hkb : (B : ℝ) ≤ (k : ℝ)).trans hk)
    have he : (y : ℝ) = l + (B : ℝ) * r := by linarith [hy.2]
    have hLast : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ B from hB)
    refine ⟨⟨B - 1, by omega⟩, ?_, ?_⟩
    · have hh := mul_nonneg hr.le (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [he, hLast, hh]
    · nlinarith only [he, hLast, hr]

theorem digits_for_code {y : ℝ} (hy : y ∈ Icc 0 (T.codeLen 0)) :
    ∃ u : T.Digits, ∀ n, y ∈ T.Y u n := by
  let A (n : ℕ) := {l : ℝ // y ∈ Icc l (l + T.codeLen n)}
  have hg (n : ℕ) (a : A n) :
      ∃ i : Fin (T.B n), y ∈ Icc (a.val + (i.val : ℝ) * T.codeLen (n + 1))
        (a.val + (i.val : ℝ) * T.codeLen (n + 1) + T.codeLen (n + 1)) := by
    apply interval_digit (T.codeLen_pos (n + 1)) (by have := T.B_large n; omega)
    rw [T.codeLen_partition]
    exact a.2
  choose g hg' using hg
  let a : ∀ n, A n := Nat.rec ⟨0, by simpa using hy⟩
    (fun n z => ⟨z.val + ((g n z).val : ℝ) * T.codeLen (n + 1), hg' n z⟩)
  let u : T.Digits := fun n => g n (a n)
  refine ⟨u, fun n => ?_⟩
  have he (m : ℕ) : T.codeLeft u m = (a m).val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change T.codeLeft u m + ((g m (a m)).val : ℝ) * T.codeLen (m + 1) =
        (a m).val + ((g m (a m)).val : ℝ) * T.codeLen (m + 1)
      rw [ih]
  unfold Y
  rw [he]
  exact (a n).2

private theorem strict_fin_gap {B : ℕ} {f : Fin B → ℕ} (hf : StrictMono f)
    {i j : Fin B} (hij : i ≤ j) : j.val + f i ≤ i.val + f j := by
  have h : ∀ m : ℕ, ∀ hm : i.val + m < B, m + f i ≤ f ⟨i.val + m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have he : (⟨i.val + 0, hm⟩ : Fin B) = i := Fin.ext (by simp)
      rw [he, zero_add]
    | succ m ih =>
      intro hm
      have h₀ : i.val + m < B := by omega
      have h₁ := hf (show (⟨i.val + m, h₀⟩ : Fin B) < ⟨i.val + (m + 1), hm⟩
        from Nat.lt_succ_self _)
      have h₂ := ih h₀
      omega
  have hv : i.val ≤ j.val := hij
  have h₁ : i.val + (j.val - i.val) = j.val := by omega
  have h₂ : i.val + (j.val - i.val) < B := by rw [h₁]; exact j.isLt
  have he : (⟨i.val + (j.val - i.val), h₂⟩ : Fin B) = j := Fin.ext h₁
  have h₃ := h (j.val - i.val) h₂
  rw [he] at h₃
  omega

end Scheme

private theorem abs_le_width {b w x y : ℝ} (hx : x ∈ Icc b (b + w)) (hy : y ∈ Icc b (b + w)) :
    |x - y| ≤ w :=
  abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

namespace Scheme

variable {s d : ℝ} (T : Scheme s d)

-- At the first different digit, the order of the numerators gives a bound
-- on the distance between the two matching code intervals.
private theorem ordered_code_bound (hs : 2 ≤ s) (hd : 0 < d) (hd₁ : d ≤ 1)
    {x x' y y' : ℝ} (u v : T.Digits) (n : ℕ) (hp : ∀ j < n, u j = v j)
    (hij : u n < v n) (hx : ∀ n, x ∈ T.X u n) (hx' : ∀ n, x' ∈ T.X v n)
    (hy : ∀ n, y ∈ T.Y u n) (hy' : ∀ n, y' ∈ T.Y v n) :
    |y - y'| ≤ 80 * |x - x'| ^ d := by
  let D := T.D (n + 1)
  let a := T.numerator n (T.left u n) (u n)
  let b := T.numerator n (T.left u n) (v n)
  let k := ((v n).val : ℝ) - ((u n).val : ℝ)
  let r := x' - x
  have hk : 1 ≤ k := by
    have h : (u n).val + 1 ≤ (v n).val := Nat.succ_le_of_lt hij
    have h' : ((u n).val : ℝ) + 1 ≤ ((v n).val : ℝ) := by exact_mod_cast h
    dsimp [k]
    linarith
  have hleft := T.left_prefix u v n hp
  have hmono := T.numerator_mono n (T.valid_left hs u n).1 (T.valid_left hs u n).2
  have hgap_nat : (v n).val + a ≤ (u n).val + b := strict_fin_gap hmono hij.le
  have hgap_int : k ≤ (b : ℝ) - (a : ℝ) := by
    have h : ((v n).val : ℝ) + (a : ℝ) ≤ ((u n).val : ℝ) + (b : ℝ) := by exact_mod_cast hgap_nat
    dsimp only [k]
    linarith only [h]
  have hD : 0 < (D : ℝ) := by exact_mod_cast T.D_pos (n + 1)
  have hlen : (D : ℝ) * T.L (n + 1) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (rad_le_inv (by linarith : 1 ≤ s) (T.D_pos (n + 1))) hD.le
    change (D : ℝ) * rad s D ≤ (D : ℝ) * (D : ℝ)⁻¹ at h
    rw [mul_inv_cancel₀ hD.ne'] at h
    change (D : ℝ) * (rad s D / 8) ≤ 1 / 2
    linarith only [h]
  have hxL : x ≤ frac a D + 2 * T.L (n + 1) := by
    have h : x ≤ frac a D + T.L (n + 1) + T.L (n + 1) := (hx (n + 1)).2
    linarith only [h]
  have hxR : frac b D + T.L (n + 1) ≤ x' := by
    have h : frac (T.numerator n (T.left v n) (v n)) D + T.L (n + 1) ≤ x' := (hx' (n + 1)).1
    rw [← hleft] at h
    exact h
  have hsep : k ≤ 2 * (D : ℝ) * r := by
    have hcmp : frac b D - frac a D ≤ r + T.L (n + 1) := by dsimp [r]; linarith only [hxL, hxR]
    have hcmp' : (b : ℝ) - (a : ℝ) ≤ (r + T.L (n + 1)) * (D : ℝ) :=
      (div_le_iff₀ hD).mp (by simpa only [frac, ← sub_div] using hcmp)
    nlinarith only [hk, hlen, hgap_int, hcmp']
  have hr : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [hk]) hsep) (by positivity)
  have habs : |x - x'| = r := by rw [abs_sub_comm, abs_of_pos hr]
  have hcode := T.code_prefix u v n hp
  have hparent : |y - y'| ≤ T.codeLen n := by
    have h := hy' n
    rw [Y, ← hcode] at h
    exact abs_le_width (hy n) h
  let w := T.codeLen (n + 1)
  have hw : 0 < w := T.codeLen_pos (n + 1)
  have hY₁ : T.codeLeft u n + ((u n).val : ℝ) * w ≤ y := (hy (n + 1)).1
  have hY₂ : y ≤ T.codeLeft u n + ((u n).val : ℝ) * w + w := (hy (n + 1)).2
  have hY₃ : T.codeLeft u n + ((v n).val : ℝ) * w ≤ y' := hcode ▸ (hy' (n + 1)).1
  have hY₄ : y' ≤ T.codeLeft u n + ((v n).val : ℝ) * w + w := hcode ▸ (hy' (n + 1)).2
  have hc : |y - y'| ≤ (k + 1) * w := by
    have hh := mul_nonneg (show 0 ≤ k by linarith only [hk]) hw.le
    apply abs_le.mpr
    constructor
    · dsimp only [k] at *
      nlinarith only [hY₁, hY₄]
    · dsimp only [k] at *
      nlinarith only [hY₂, hY₃, hh]
  have hbranch : 4 * (D : ℝ) / (T.B n : ℝ) ≤ 80 / T.L n :=
    (div_le_div_iff₀ (T.B_pos n) (T.L_pos n)).mpr (by nlinarith only [T.B_size n])
  have hlinear : |y - y'| ≤ 80 * (r / T.L n) * T.codeLen n := by
    calc
      _ ≤ (k + 1) * w := hc
      _ ≤ (4 * (D : ℝ) * r) * w := by
        apply mul_le_mul_of_nonneg_right _ hw.le
        linarith only [hk, hsep]
      _ = (4 * (D : ℝ) / (T.B n : ℝ)) * (r * T.codeLen n) := by
        dsimp only [w]
        rw [codeLen]
        ring
      _ ≤ (80 / T.L n) * (r * T.codeLen n) :=
        mul_le_mul_of_nonneg_right hbranch (mul_nonneg hr.le (T.codeLen_pos n).le)
      _ = _ := by ring
  rw [habs]
  by_cases hsmall : r ≤ T.L n
  · have hm : 0 < r / T.L n := div_pos hr (T.L_pos n)
    have hm₁ : r / T.L n ≤ 1 := (div_le_one (T.L_pos n)).mpr hsmall
    have hpow : r / T.L n ≤ (r / T.L n) ^ d := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm hm₁ hd₁
    calc
      _ ≤ 80 * (r / T.L n) * T.codeLen n := hlinear
      _ ≤ 80 * (r / T.L n) ^ d * (T.L n) ^ d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) (T.codeLen_le_power hs hd.le n)
          (T.codeLen_pos n).le (mul_nonneg (by norm_num) (Real.rpow_nonneg hm.le d))
      _ = 80 * r ^ d := by
        rw [mul_assoc, ← Real.mul_rpow hm.le (T.L_pos n).le, div_mul_cancel₀ _ (T.L_pos n).ne']
  · calc
      _ ≤ T.codeLen n := hparent
      _ ≤ (T.L n) ^ d := T.codeLen_le_power hs hd.le n
      _ ≤ r ^ d := Real.rpow_le_rpow (T.L_pos n).le (le_of_not_ge hsmall) hd.le
      _ ≤ 80 * r ^ d := by linarith [Real.rpow_nonneg hr.le d]

def Paired (x y : ℝ) : Prop :=
  ∃ u : T.Digits, (∀ n, x ∈ T.X u n) ∧ (∀ n, y ∈ T.Y u n)

theorem paired_bound (hs : 2 ≤ s) (hd : 0 < d) (hd₁ : d ≤ 1)
    {x x' y y' : ℝ} (hx : T.Paired x y) (hx' : T.Paired x' y') :
    |y - y'| ≤ 80 * |x - x'| ^ d := by
  classical
  obtain ⟨u, hux, huy⟩ := hx
  obtain ⟨v, hvx, hvy⟩ := hx'
  by_cases he : u = v
  · subst v
    have h : |y - y'| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (T.codeLen_tendsto hs hd.le)
        (fun n => abs_le_width (huy n) (hvy n))
    exact h.trans (by positivity)
  have H : ∃ n, u n ≠ v n := by
    by_contra! h
    exact he (funext h)
  let n := Nat.find H
  have hp : ∀ j < n, u j = v j := fun j hj => not_not.mp (Nat.find_min H hj)
  rcases lt_or_gt_of_ne (Nat.find_spec H) with hi | hi
  · exact T.ordered_code_bound hs hd hd₁ u v n hp hi hux hvx huy hvy
  · have h := T.ordered_code_bound hs hd hd₁ v u n (fun j hj => (hp j hj).symm) hi hvx hux hvy huy
    simpa only [abs_sub_comm y' y, abs_sub_comm x' x] using h

def K : Set ℝ := {x | ∃ y : ℝ, T.Paired x y}

def code (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ T.K then hx.choose else 0

theorem paired_code {x : ℝ} (hx : x ∈ T.K) : T.Paired x (T.code x) := by
  classical
  rw [code, dif_pos hx]
  exact hx.choose_spec

theorem code_image (hs : 2 ≤ s) (hd : 0 < d) (hd₁ : d ≤ 1) :
    Icc 0 (T.codeLen 0) ⊆ T.code '' T.K := by
  intro y hy
  obtain ⟨u, hu⟩ := T.digits_for_code hy
  obtain ⟨x, hx⟩ := T.X_exists hs u
  have hxy : T.Paired x y := ⟨u, hx, hu⟩
  have hxK : x ∈ T.K := ⟨y, hxy⟩
  have habs := T.paired_bound hs hd hd₁ (T.paired_code hxK) hxy
  rw [sub_self x, abs_zero, Real.zero_rpow hd.ne', mul_zero] at habs
  exact ⟨x, hxK, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))⟩

include T in
theorem dimension_bound (hs : 2 ≤ s) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ENNReal.ofReal d ≤ dimH (exactRestrictedSet s) := by
  let e : ℝ≥0 := ⟨d, hd.le⟩
  have hholder : HolderOnWith (80 : ℝ≥0) e T.code T.K := by
    intro x hx y hy
    have h := T.paired_bound hs hd hd₁ (T.paired_code hx) (T.paired_code hy)
    change edist (T.code x) (T.code y) ≤ ((80 : ℝ≥0) : ℝ≥0∞) * edist x y ^ d
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) hd.le]
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ ((80 : ℝ≥0) : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq, NNReal.coe_ofNat] using h)
  have hnon : (interior (Icc 0 (T.codeLen 0))).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr (T.codeLen_pos 0)
  have hdim : dimH (Icc 0 (T.codeLen 0)) = 1 := by
    simpa only [Module.finrank_self, Nat.cast_one] using Real.dimH_of_nonempty_interior hnon
  have hdim' : (1 : ℝ≥0∞) ≤ dimH T.K / (e : ℝ≥0∞) := by
    rw [← hdim]
    exact (dimH_mono (T.code_image hs hd hd₁)).trans (hholder.dimH_image_le hd)
  have he : (e : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]
    exact ne_of_gt hd
  have hl := (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl ENNReal.coe_ne_top)).mp hdim'
  rw [one_mul, ENNReal.coe_nnreal_eq] at hl
  refine hl.trans (dimH_mono ?_)
  rintro x ⟨y, u, hux, _⟩
  exact T.path_mem_exact hs u hux

end Scheme

theorem restricted_lower (s : ℝ) (hs : 2 ≤ s) :
    ENNReal.ofReal (1 / s) ≤ dimH (exactRestrictedSet s) := by
  by_contra! h
  obtain ⟨d, hd₀, hd₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hs₀ : 0 < s := by linarith
  have hds : (d : ℝ) < 1 / s :=
    (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hs₀)).mp (by simpa only [ENNReal.coe_nnreal_eq] using hd₁)
  have hd : 0 < (d : ℝ) := by
    have hp : (0 : ℝ≥0∞) < (d : ℝ≥0∞) := bot_le.trans_lt hd₀
    exact_mod_cast hp
  have hprod : s * (d : ℝ) < 1 := by linarith only [(lt_div_iff₀ hs₀).mp hds]
  have hdle : (d : ℝ) ≤ 1 := hds.le.trans ((div_le_one hs₀).mpr (by linarith))
  obtain ⟨T⟩ := scheme_exists hs hprod
  exact hd₀.not_ge (by simpa only [ENNReal.coe_nnreal_eq] using T.dimension_bound hs hd hdle)

end

end OMA.Mo448890

theorem OMA.solution : type_of% @OMA.S_mo_448890.main := by
  intro s hs
  exact le_antisymm (OMA.Mo448890.restricted_upper s hs) (OMA.Mo448890.restricted_lower s hs)

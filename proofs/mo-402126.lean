import OMAStatements.S_mo_402126
import Mathlib

/-!
Reuniting a regular polygon of stars.

The sum of radial projections decreases at rate at most g - (n - 1).
For the converse put r = n - 1 and write z for the turn between successive stars.
Construct times D and rotating-frame positions L from a finite symmetric sequence q.
The two delayed terms in D force an exact return to each freely drifting star
after one cycle (pulse). On the increasing half, short windows of q approximate
geometric progressions with ratios from 0 to 1. The paired-sum inequality bounds
the displacement on each such progression. Compactness gives a uniform margin
for g > r, and reflection handles the decreasing half.

Scaling provides room for the initial positions and a short empty flight between
rides. Each leg consists of two constant-speed segments. The last r+1 pickup
positions and the intervening times vanish, giving simultaneous reunion.
-/

namespace StarLower

open OMA.S_mo_402126 MeasureTheory

noncomputable section

def proj (u : Plane) : Plane →L[ℝ] ℝ :=
  u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem proj_apply (u v : Plane) : proj u v = u.1 * v.1 + u.2 * v.2 := rfl

theorem unit {n : ℕ} (i : Fin n) :
    (outwardDirection i).1 ^ 2 + (outwardDirection i).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem proj_self {n : ℕ} (i : Fin n) :
    proj (outwardDirection i) (outwardDirection i) = 1 := by
  rw [proj_apply, ← pow_two, ← pow_two, unit]

theorem sum_dirs {n : ℕ} (hn : 2 ≤ n) : ∑ i : Fin n, outwardDirection i = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hpow (i : Fin n) : z ^ i.val =
      Complex.exp (((2 * Real.pi * (i.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold z
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hs : ∑ i : Fin n, z ^ i.val = 0 := by
    have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
    have h := hz.geom_sum_eq_zero (show 1 < n by omega)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h
  apply Prod.ext
  · have hr := congrArg Complex.re hs
    rw [Prod.fst_sum]
    simp only [Complex.re_sum, hpow, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
    exact hr
  · have hi := congrArg Complex.im hs
    rw [Prod.snd_sum]
    simp only [Complex.im_sum, hpow, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at hi
    exact hi

theorem proj_sum {n : ℕ} (hn : 2 ≤ n) (x : Plane) :
    (∑ i : Fin n, proj (outwardDirection i) x) = 0 := by
  have ha := congrArg Prod.fst (sum_dirs hn)
  have hb := congrArg Prod.snd (sum_dirs hn)
  simp only [Prod.fst_sum, Prod.fst_zero] at ha
  simp only [Prod.snd_sum, Prod.snd_zero] at hb
  simp only [proj_apply, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb, zero_mul, add_zero]

theorem proj_ge_neg {u v : Plane} {g : ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hv : v.1 ^ 2 + v.2 ^ 2 = g ^ 2) (hg : 0 ≤ g) : -g ≤ proj u v := by
  rw [proj_apply]
  have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ g ^ 2 := by
    calc
      _ ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
        nlinarith only [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
      _ = _ := by rw [hu, hv, one_mul]
  exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hg).mp (by rwa [sq_abs]))).1

/-- Even if one star is carried directly inward, all the others move outward at speed one. -/
theorem velocity_nonneg {n : ℕ} (v : ℝ → Plane) (c : ℝ → Option (Fin n)) (t : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (hle : g ≤ (n : ℝ) - 1)
    (hs : (v t).1 ^ 2 + (v t).2 ^ 2 = g ^ 2) :
    0 ≤ ∑ i : Fin n, proj (outwardDirection i) (starVelocity v c i t) := by
  cases hc : c t with
  | none => simp [starVelocity, hc, proj_self]
  | some j =>
    have heq (i : Fin n) : proj (outwardDirection i) (starVelocity v c i t) =
        1 + if i = j then proj (outwardDirection j) (v t) - 1 else 0 := by
      by_cases hij : i = j
      · subst i
        simp [starVelocity, hc]
      · simp [starVelocity, hc, hij, Ne.symm hij, proj_self]
    simp [heq, Finset.sum_add_distrib]
    linarith [proj_ge_neg (unit j) hs hg]

/-- A reunion makes the sum of the projected positions zero, strictly below its
initial value n. At speeds at most n − 1 the integral of its velocity is nonnegative. -/
theorem lower {n : ℕ} (hn : 2 ≤ n) {g : ℝ} (h : canReunite n g) : (n : ℝ) - 1 < g := by
  rcases h with ⟨hg, T, v, c, hT, _, hint, hspeed, _, p, hend⟩
  by_contra! hle
  let F (i : Fin n) (t : ℝ) : ℝ := proj (outwardDirection i) (starVelocity v c i t)
  have hi (i : Fin n) : IntervalIntegrable (F i) volume 0 T :=
    ⟨(proj (outwardDirection i)).integrable_comp (hint i).1,
      (proj (outwardDirection i)).integrable_comp (hint i).2⟩
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ∑ i : Fin n, F i t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hT.le
    filter_upwards [hspeed] with t ht
    exact velocity_nonneg v c t hg hle ht
  have he (i : Fin n) : (∫ t in (0 : ℝ)..T, F i t) = proj (outwardDirection i) p - 1 := by
    unfold F
    rw [(proj (outwardDirection i)).intervalIntegral_comp_comm (hint i)]
    have q := congrArg (proj (outwardDirection i)) (hend i)
    rw [starPosition, map_add, proj_self] at q
    linarith
  rw [intervalIntegral.integral_finsetSum (f := F) (fun i _ => hi i)] at hnonneg
  simp only [he, Finset.sum_sub_distrib, proj_sum hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hnonneg
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end
end StarLower

namespace StarWindow

noncomputable def D (r : ℕ) (z : ℂ) (q : ℤ → ℝ) (j : ℤ) : ℝ :=
  q j - 2*z.re*q (j-r) + q (j-2*r)

noncomputable def L (r : ℕ) (z : ℂ) (q : ℤ → ℝ) (j : ℤ) : ℂ :=
  ∑ i ∈ Finset.range r, ((q (j-1-i) : ℂ) - star z * (q (j-1-i-r) : ℂ))

end StarWindow

namespace StarWindow

/-- One pickup is related to the preceding release by the sum of the intervening durations. -/
theorem pulse (r : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (q : ℤ → ℝ) (j : ℤ) :
    L r z q j - z * L r z q (j-r) = ∑ i ∈ Finset.range r, (D r z q (j-1-i) : ℂ) := by
  have hz' : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hsum : z + star z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
  unfold L
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold D
  rw [show j-r-1-i = j-1-i-r by ring, show j-1-i-r-r = j-1-i-2*r by ring,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, ← hsum,
      mul_sub, ← mul_assoc, hz']
  ring

/-- In the initial round no earlier release has yet taken place. -/
theorem initpulse (r : ℕ) (z : ℂ) (q : ℤ → ℝ) (hneg : ∀ i : ℤ, i < 0 → q i = 0)
    (k : ℕ) (hk : k ≤ r) :
    L r z q k = ∑ i ∈ Finset.range k, (D r z q ((k:ℤ)-1-i) : ℂ) := by
  unfold L
  rw [← Finset.sum_subset (Finset.range_mono hk)]
  · apply Finset.sum_congr rfl
    intro i _
    unfold D
    rw [hneg ((k:ℤ)-1-i-r) (by omega), hneg ((k:ℤ)-1-i-2*r) (by omega)]
    simp
  · intro i _ hi
    rw [Finset.mem_range] at hi
    rw [hneg ((k:ℤ)-1-i) (by omega), hneg ((k:ℤ)-1-i-r) (by omega)]
    simp

end StarWindow

namespace StarWindow

open scoped ComplexConjugate

/-- Reversing the order of the weights conjugates each displacement. -/
theorem reverse (r M : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (q : ℤ → ℝ)
    (hs : ∀ i : ℤ, q (2 * (M:ℤ)-i) = q i) (j : ℤ) :
    let k := 2*(M:ℤ)+2*(r:ℤ)-j
    D r z q k = D r z q j ∧
    ‖z * L r z q (k+1) - L r z q k‖ = ‖z * L r z q (j+1) - L r z q j‖ := by
  intro k
  constructor
  · unfold D
    rw [show k = 2*(M:ℤ) - (j - 2*r) by dsimp [k]; ring,
        hs, show 2*(M:ℤ) - (j - 2*r) - r = 2*M - (j-r) by ring, hs,
        show 2*(M:ℤ) - (j - 2*r) - 2*r = 2*M - j by ring, hs]
    ring
  · have hz' : z * star z = 1 := by
      change z * conj z = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    rw [← Complex.norm_conj (z * L r z q (j+1) - L r z q j)]
    apply congrArg norm
    unfold L
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_range_reflect _ r]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    let t : ℤ := ↑(r-1-i : ℕ)
    have ht : t = (r:ℤ)-1-i := by dsimp [t]; omega
    have h1 : q (k+1-1-t) = q (j-1-i-r) := by
      rw [show k+1-1-t = 2*M - (j-1-i-r) by dsimp [k]; omega, hs]
    have h2 : q (k+1-1-t-r) = q (j-1-i) := by
      rw [show k+1-1-t-r = 2*M - (j-1-i) by dsimp [k]; omega, hs]
    have h3 : q (k-1-t) = q (j+1-1-i-r) := by
      rw [show k-1-t = 2*M - (j+1-1-i-r) by dsimp [k]; omega, hs]
    have h4 : q (k-1-t-r) = q (j+1-1-i) := by
      rw [show k-1-t-r = 2*M - (j+1-1-i) by dsimp [k]; omega, hs]
    rw [h1, h2, h3, h4]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    simp only [starRingEnd_apply, star_star, mul_sub, ← mul_assoc, mul_comm (star z) z, hz', one_mul]
    ring

end StarWindow

namespace StarProfile

/-- Consecutive ratios increase linearly from zero to one. -/
private noncomputable def slope (K t : ℕ) : ℝ := min ((t : ℝ) / K) 1

private lemma slope_mem (K t : ℕ) : slope K t ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma slope_error {K : ℕ} (hK : 0 < K) (j i : ℕ) :
    |slope K (j-i) - slope K j| ≤ (i : ℝ) / K := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hji : ((j-i : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j i
  have hij : (j : ℝ) ≤ ((j-i : ℕ) : ℝ) + i := by
    exact_mod_cast (show j ≤ j-i+i by omega)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show slope K (j-i) ≤ slope K j from
    min_le_min_right _ (div_le_div_of_nonneg_right hji hk.le)))]
  unfold slope
  rcases le_total (((j-i : ℕ) : ℝ) / K) 1 with h|h
  · rw [min_eq_left h, sub_le_iff_le_add', ← add_div]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right hij hk.le)
  · rw [min_eq_right h]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (by positivity)

private noncomputable def level (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => level K t / slope K (t+1)

private lemma slope_pos {K : ℕ} (hK : 0 < K) (t : ℕ) :
    0 < slope K (t+1) := by
  unfold slope
  positivity

private lemma level_one {K : ℕ} (hK : 0 < K) (t : ℕ) : 1 ≤ level K t := by
  induction t with
  | zero => simp [level]
  | succ t ih =>
    rw [level, le_div_iff₀ (slope_pos hK _), one_mul]
    exact (slope_mem K (t+1)).2.trans ih

private lemma level_flat {K : ℕ} (hK : 0 < K) {t : ℕ} (ht : K ≤ t) :
    level K t = level K K := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have hlt : 1 ≤ ((↑(t+1 : ℕ)) : ℝ) / K := by
      rw [le_div_iff₀ (by positivity : 0 < (K : ℝ)), one_mul]
      exact_mod_cast (show K ≤ t+1 by omega)
    rw [level, ih, slope, min_eq_right hlt, div_one]

private noncomputable def symmetric (K M : ℕ) (z : ℤ) : ℝ :=
  let v := min z (2 * (M : ℤ) - z)
  if v < 0 then 0 else level K v.toNat

private lemma symmetric_left {K M r : ℕ} (hK : 0 < K) (hM : M = K+2*r)
    (z : ℤ) (hz : z ≤ (M:ℤ)+r) :
    symmetric K M z = if z < 0 then 0 else level K z.toNat := by
  unfold symmetric
  dsimp only
  by_cases h : z ≤ (M : ℤ)
  · rw [min_eq_left (by omega : z ≤ 2 * (M:ℤ) - z)]
  · rw [min_eq_right (by omega : 2 * (M:ℤ) - z ≤ z),
        if_neg (by omega : ¬2 * (M:ℤ) - z < 0), if_neg (by omega : ¬z < 0)]
    exact (level_flat hK (by omega)).trans (level_flat hK (by omega)).symm

private lemma symmetric_step {K M r : ℕ} (hK : 0 < K) (hM : M = K+2*r)
    (z : ℤ) (hz : z ≤ (M:ℤ)+r) :
    symmetric K M (z-1) = slope K z.toNat * symmetric K M z := by
  rw [symmetric_left hK hM z hz, symmetric_left hK hM (z-1) (by omega)]
  by_cases h : z ≤ 0
  · rw [if_pos (by omega : z-1 < 0), show z.toNat = 0 by omega]
    simp [slope]
  · rw [if_neg (by omega : ¬z-1 < 0), if_neg (by omega : ¬z < 0),
      show z.toNat = (z-1).toNat + 1 by omega, level, mul_comm,
      div_mul_cancel₀ _ (slope_pos hK _).ne']

private lemma prod_error {a b u v : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |a * u - b * v| ≤ |u - v| + |a - b| := by
  calc
    _ = |a * (u-v) + (a-b) * v| := by ring_nf
    _ ≤ |a * (u-v)| + |(a-b) * v| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hv.1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2)
        (mul_le_of_le_one_right (abs_nonneg _) hv.2)

/-- The error is bounded by a sum of at most i terms, each bounded by i/K. -/
private lemma symmetric_error {K M r : ℕ} (hK : 0 < K) (hM : M = K+2*r)
    (j : ℕ) (hj : j ≤ M+r) (i : ℕ) :
    |symmetric K M ((j:ℤ)-i) / symmetric K M j - slope K j ^ i| ≤
      (i:ℝ)^2 / K := by
  have hj' : (j:ℤ) ≤ (M:ℤ) + r := by exact_mod_cast hj
  induction i with
  | zero =>
    have h : 0 < symmetric K M j := by
      rw [symmetric_left hK hM j hj', if_neg (by omega : ¬(j:ℤ) < 0)]
      exact zero_lt_one.trans_le (level_one hK _)
    simp [div_self h.ne']
  | succ i ih =>
    have hs : (j:ℤ)-↑(i+1 : ℕ) = (j:ℤ)-i-1 := by omega
    have hp : slope K j ^ i ∈ Set.Icc (0:ℝ) 1 :=
      ⟨pow_nonneg (slope_mem K j).1 _, pow_le_one₀ (slope_mem K j).1 (slope_mem K j).2⟩
    rw [hs, symmetric_step hK hM ((j:ℤ)-i) (by omega), mul_div_assoc,
      show ((j:ℤ)-i).toNat = j-i by omega, pow_succ']
    refine (prod_error (slope_mem _ _) hp).trans ((add_le_add ih (slope_error hK j i)).trans ?_)
    rw [← add_div, Nat.cast_succ]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) i]) (by positivity)

theorem profile (r : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (M : ℕ) (q : ℤ → ℝ), 2*r ≤ M ∧ (∀ i : ℤ, i < 0 → q i = 0) ∧
      (∀ i : ℤ, q (2 * (M:ℤ) - i) = q i) ∧
      ∀ j : ℕ, j ≤ M+r → 1 ≤ q j ∧ ∃ x : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧
        ∀ i : ℕ, i ≤ 2*r → |q ((j:ℤ)-i) / q j - x^i| ≤ δ := by
  obtain ⟨K,h⟩ := exists_nat_gt (((↑(2*r : ℕ) : ℝ)^2) / δ)
  have hk : 0 < (K:ℝ) := lt_of_le_of_lt (by positivity) h
  have hK : 0 < K := by exact_mod_cast hk
  let M := K + 2*r
  have hM : M = K + 2*r := rfl
  refine ⟨M, symmetric K M, by omega, ?_, ?_, ?_⟩
  · intro i hi
    rw [symmetric_left hK hM i (by omega), if_pos hi]
  · intro i
    unfold symmetric
    rw [show 2 * (M:ℤ) - (2 * M - i) = i by ring, min_comm]
  · intro j hj
    refine ⟨?_, slope K j, slope_mem _ _, ?_⟩
    · rw [symmetric_left hK hM j (by omega), if_neg (by omega : ¬(j:ℤ) < 0)]
      exact level_one hK _
    · intro i hi
      refine (symmetric_error hK hM j hj i).trans ((div_le_iff₀ hk).mpr ?_)
      have hi' : (i:ℝ) ≤ (↑(2*r:ℕ) : ℝ) := by exact_mod_cast hi
      rw [mul_comm]
      exact (pow_le_pow_left₀ (by positivity) hi' 2).trans ((div_lt_iff₀ hd).mp h).le

end StarProfile

namespace StarTransfer

/-- The reversed geometric sum pairs two complementary powers to the constant x^r.
The diagonal pairs contribute zero, so there are r*(r-1) nontrivial terms. -/
theorem paired (r : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    2 * (x * (∑ i ∈ Finset.range r, x^i)^2 - (r:ℝ)^2*x^r) ≤
    (r:ℝ)*((r:ℝ)-1)*(1-x^r)^2 := by
  have hrev : ∑ i ∈ Finset.range r, x^(r-i) = x * ∑ i ∈ Finset.range r, x^i := by
    conv_rhs => rw [← Finset.sum_range_reflect (fun j => x^j) r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir := Finset.mem_range.mp hi
    rw [show r-i = r-1-i+1 by omega, pow_succ']
  have diff (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) : |x^i-x^j| ≤ 1-x^r := by
    have ti : x^i ≤ 1 := pow_le_one₀ hx.1 hx.2
    have tj : x^j ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact abs_sub_le_iff.mpr ⟨sub_le_sub ti (pow_le_pow_of_le_one hx.1 hx.2 hj),
      sub_le_sub tj (pow_le_pow_of_le_one hx.1 hx.2 hi)⟩
  have row (i : ℕ) (hi : i ∈ Finset.range r) :
      (∑ j ∈ Finset.range r, (x^i*x^(r-j) + x^(r-i)*x^j - 2*x^r)) ≤
      (r:ℝ)*(1-x^r)^2 - (1-x^r)^2 := by
    have hir := (Finset.mem_range.mp hi).le
    calc
      _ ≤ ∑ j ∈ Finset.range r, ((1-x^r)^2 - if i = j then (1-x^r)^2 else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr := (Finset.mem_range.mp hj).le
        rw [show x^i*x^(r-j) + x^(r-i)*x^j - 2*x^r =
            (x^i-x^j)*(x^(r-j)-x^(r-i)) by
          have pi : x^i*x^(r-i) = x^r := by rw [← pow_add, Nat.add_sub_of_le hir]
          have pj : x^j*x^(r-j) = x^r := by rw [← pow_add, Nat.add_sub_of_le hjr]
          linarith only [pi,pj]]
        by_cases h : i = j
        · simp [h]
        rw [if_neg h, sub_zero, sq]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (diff i j hir hjr) (diff _ _ (Nat.sub_le ..) (Nat.sub_le ..))
          (abs_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq, hi]
  have s := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  linarith only [s]

theorem normsq (z : ℂ) (hz : ‖z‖ = 1) (y : ℝ) :
    ‖1 - star z * (y : ℂ)‖ ^ 2 = 1 - 2 * z.re * y + y^2 := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linarith only [congrArg (fun t : ℝ => t*y^2) hz']

theorem bound (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : ‖z‖ = 1)
    (hc : -1 ≤ (r:ℝ)*z.re) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖(z - x) * (∑ i ∈ Finset.range r, (x : ℂ)^i) * (1 - star z * (x : ℂ)^r)‖ ≤
      (r:ℝ) * (1 - 2*z.re*x^r + x^(2*r)) := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hdiff : ‖z - (x : ℂ)‖^2 = (1-x)^2 + 2*(1-z.re)*x := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith only [hz']
  have hden : ‖1 - star z * (x : ℂ)^r‖ ^ 2 = 1 - 2*z.re*x^r + x^(2*r) := by
    rw [← Complex.ofReal_pow, normsq z hz, pow_mul']
  have hge : 0 ≤ 1-z.re :=
    sub_nonneg.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.le))
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hpair := mul_le_mul_of_nonneg_left (paired r x hx) hge
  have hcoeff := mul_nonneg (show 0 ≤ 1+(r:ℝ)*z.re by linarith only [hc])
    (mul_nonneg (show 0 ≤ (r:ℝ)-1 by linarith only [hr']) (sq_nonneg (1-x^r)))
  have hsum : (∑ i ∈ Finset.range r, (x : ℂ)^i) = ((∑ i ∈ Finset.range r, x^i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
  have hsmall : ‖(z - x) * (∑ i ∈ Finset.range r, (x : ℂ)^i)‖ ≤
      (r:ℝ) * ‖1 - star z * (x : ℂ)^r‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_mul, mul_pow, hdiff, hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, hden, pow_mul']
    have hgeom := congrArg (fun t : ℝ => t^2) (mul_neg_geom_sum x r)
    linarith only [hpair,hcoeff,hgeom]
  rw [norm_mul, ← hden, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

end StarTransfer

namespace StarWindow

private abbrev Samples (r : ℕ) := Fin (2*r+1) → ℝ

private def idx (r i : ℕ) : Fin (2*r+1) := ⟨min i (2*r), by omega⟩

private noncomputable def denom (r : ℕ) (z : ℂ) (w : Samples r) : ℝ :=
  w (idx r 0) - 2*z.re*w (idx r r) + w (idx r (2*r))

private noncomputable def jump (r : ℕ) (z : ℂ) (w : Samples r) : ℂ :=
  ∑ i ∈ Finset.range r,
    (z * ((w (idx r i) : ℂ) - star z * (w (idx r (i+r)) : ℂ)) -
       ((w (idx r (i+1)) : ℂ) - star z * (w (idx r (i+1+r)) : ℂ)))

private noncomputable def geo (r : ℕ) (x : ℝ) : Samples r := fun i => x^i.val

private theorem geo_idx (r : ℕ) (x : ℝ) (i : ℕ) (hi : i ≤ 2*r) :
    geo r x (idx r i) = x^i := by
  simp only [geo, idx, min_eq_left hi]

private theorem jump_geo (r : ℕ) (z : ℂ) (x : ℝ) :
    jump r z (geo r x) =
    (z - x) * (∑ i ∈ Finset.range r, (x : ℂ)^i) * (1 - star z * (x : ℂ)^r) := by
  rw [jump, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir := Finset.mem_range.mp hi
  rw [geo_idx r x i (by omega), geo_idx r x (i+r) (by omega),
      geo_idx r x (i+1) (by omega), geo_idx r x (i+1+r) (by omega)]
  push_cast
  rw [pow_add _ i r, pow_add _ (i+1) r, pow_succ]
  ring

private theorem denom_geo (r : ℕ) (z : ℂ) (x : ℝ) :
    denom r z (geo r x) = 1 - 2*z.re*x^r + x^(2*r) := by
  rw [denom, geo_idx r x 0 (by omega), geo_idx r x r (by omega),
    geo_idx r x (2*r) (by omega), pow_zero]

/-- The two strict margins on geometric progressions persist in a single
neighbourhood of their compact image, including both endpoints. -/
private theorem margin (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : ‖z‖ = 1)
    (hc : -1 ≤ (r:ℝ)*z.re) (hz2 : z.re^2 < 1) (g : ℝ) (hg : (r:ℝ) < g) :
    ∃ B C δ : ℝ, 0 < B ∧ 0 < C ∧ 0 < δ ∧ ∀ (w : Samples r) (x : ℝ),
      x ∈ Set.Icc (0:ℝ) 1 → (∀ i, |w i - x^i.val| ≤ δ) →
      B ≤ denom r z w ∧ ‖jump r z w‖ + C ≤ g * denom r z w := by
  let B := (1 - z.re^2)/2
  let C := (g-r)*B
  have hB : 0 < B := by unfold B; linarith
  have hC : 0 < C := mul_pos (sub_pos.mpr hg) hB
  let V : Set (Samples r) :=
    {w | B < denom r z w} ∩ {w | ‖jump r z w‖ + C < g * denom r z w}
  have hV : IsOpen V := by
    have hd : Continuous (denom r z) := by unfold denom; fun_prop
    have hj : Continuous (jump r z) := by
      unfold jump
      apply continuous_finsetSum
      intro i hi
      fun_prop
    exact (isOpen_lt continuous_const hd).inter
      (isOpen_lt (hj.norm.add continuous_const) (continuous_const.mul hd))
  have hgeo : Continuous (geo r) := by
    apply continuous_pi
    intro i
    exact continuous_id.pow _
  have hsub : (geo r '' Set.Icc (0:ℝ) 1) ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    have hm : B < denom r z (geo r x) := by
      rw [denom_geo, pow_mul']
      unfold B
      linarith only [hz2, sq_nonneg (x^r - z.re)]
    refine ⟨hm, ?_⟩
    change ‖jump r z (geo r x)‖ + C < g * denom r z (geo r x)
    have hbound := StarTransfer.bound r hr z hz hc x hx
    rw [← jump_geo, ← denom_geo] at hbound
    unfold C
    linarith only [hbound, mul_lt_mul_of_pos_left hm (sub_pos.mpr hg)]
  obtain ⟨ε, he, hth⟩ := (isCompact_Icc.image hgeo).exists_thickening_subset_open hV hsub
  refine ⟨B,C,ε/2,hB,hC,by positivity,?_⟩
  intro w x hx hw
  have hw' : w ∈ V := by
    apply hth
    refine Metric.mem_thickening_iff.mpr ⟨geo r x, ⟨x,hx,rfl⟩, (dist_pi_lt_iff he).mpr ?_⟩
    intro i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hw i) (by linarith)
  exact ⟨le_of_lt hw'.1, le_of_lt hw'.2⟩

private theorem scaled (r : ℕ) (z : ℂ) (q : ℤ → ℝ) (j : ℤ)
    (w : Samples r) (s : ℝ) (hv : ∀ i : ℕ, i ≤ 2*r → q (j-i) = s*w (idx r i)) :
    D r z q j = s * denom r z w ∧
      z * L r z q (j+1) - L r z q j = (s : ℂ) * jump r z w := by
  constructor
  · have h₀ := hv 0 (by omega)
    have h₂ := hv (2*r) (by omega)
    simp only [Nat.cast_zero, sub_zero] at h₀
    push_cast at h₂
    rw [D, denom, h₀, hv r (by omega), h₂]
    ring
  · unfold L jump
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir := Finset.mem_range.mp hi
    rw [add_sub_cancel_right, show j-i-r = j-↑(i+r:ℕ) by omega,
      show j-1-i-r = j-↑(i+1+r:ℕ) by omega, show j-1-i = j-↑(i+1:ℕ) by omega,
      hv i (by omega), hv (i+r) (by omega), hv (i+1) (by omega), hv (i+1+r) (by omega)]
    push_cast
    ring

private theorem vanish (r M : ℕ) (z : ℂ) (q : ℤ → ℝ)
    (hl : ∀ i : ℤ, i < 0 → q i = 0) (hs : ∀ i : ℤ, q (2*(M:ℤ)-i) = q i)
    (j : ℤ) (hj : 2*(M:ℤ)+2*r < j) : D r z q j = 0 ∧ L r z q j = 0 := by
  have he (i : ℤ) (hi : 2*(M:ℤ) < i) : q i = 0 := (hs i).symm.trans (hl _ (by omega))
  constructor
  · rw [D, he j (by omega), he (j-r) (by omega), he (j-2*r) (by omega)]
    ring
  · unfold L
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [he (j-1-i) (by omega), he (j-1-i-r) (by omega)]

theorem window (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : ‖z‖ = 1)
    (hc : -1 ≤ (r:ℝ)*z.re) (hz2 : z.re^2 < 1) (g : ℝ) (hg : (r:ℝ) < g) :
    ∃ (m : ℕ) (q : ℤ → ℝ), r+1 ≤ m ∧ (∀ i : ℤ, i < 0 → q i = 0) ∧
    (∀ j : ℕ, j < m → 1 ≤ D r z q j ∧
      ‖z*L r z q ((j:ℤ)+1) - L r z q j‖ + 2*g+4 ≤ g*D r z q j) ∧
    ∀ j : ℤ, (m:ℤ) ≤ j → D r z q j = 0 ∧ L r z q j = 0 := by
  obtain ⟨B,C,δ,hB,hC,hδ,hmar⟩ := margin r hr z hz hc hz2 g hg
  obtain ⟨M,q,_,hl,hs,hgood⟩ := StarProfile.profile r δ hδ
  let a := max (1/B) ((2*g+4)/C)
  have ha : 0 < a := lt_of_lt_of_le (by positivity : 0 < 1/B) (le_max_left _ _)
  let p := fun j => a * q j
  have hp (i : ℤ) (hi : i < 0) : p i = 0 := by simp [p,hl i hi]
  have hps (i : ℤ) : p (2*(M:ℤ) - i) = p i := by simp only [p,hs]
  have first (j : ℕ) (hj : j ≤ M+r) :
      1 ≤ D r z p j ∧ ‖z*L r z p ((j:ℤ)+1) - L r z p j‖ + 2*g+4 ≤ g*D r z p j := by
    obtain ⟨hq,x,hx,he⟩ := hgood j hj
    let w : Samples r := fun i => q ((j:ℤ)-i.val) / q j
    obtain ⟨hd,hj'⟩ := hmar w x hx (fun i => he i.val (by omega))
    have hq' : 0 < q j := zero_lt_one.trans_le hq
    have hs' : a ≤ a * q j := le_mul_of_one_le_right ha.le hq
    have hpos : 0 ≤ a * q j := ha.le.trans hs'
    have hv (i : ℕ) (hi : i ≤ 2*r) : p ((j:ℤ)-i) = (a*q j)*w (idx r i) := by
      simp only [p,w,idx,min_eq_left hi,mul_assoc,mul_div_cancel₀ _ hq'.ne']
    obtain ⟨ds,js⟩ := scaled r z p j w (a*q j) hv
    rw [ds,js,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
    constructor
    · have h1 : 1/B ≤ a*q j := le_trans (le_max_left _ _) hs'
      exact ((div_le_iff₀ hB).mp h1).trans (mul_le_mul_of_nonneg_left hd hpos)
    · have h2 : (2*g+4)/C ≤ a*q j := le_trans (le_max_right _ _) hs'
      linarith only [(div_le_iff₀ hC).mp h2, mul_le_mul_of_nonneg_left hj' hpos]
  refine ⟨2*M+2*r+1,p,by omega,hp,?_,fun j hj => vanish r M z p hp hps j (by omega)⟩
  intro j hj
  by_cases h : j ≤ M+r
  · exact first j h
  let k := 2*M+2*r-j
  have hk := first k (by dsimp [k]; omega)
  obtain ⟨hd,hw⟩ := reverse r M z hz p hps j
  rw [← hd, ← hw, show 2*(M:ℤ)+2*(r:ℤ)-j = (k:ℤ) by dsimp [k]; omega]
  exact hk

end StarWindow

open MeasureTheory OMA.S_mo_402126

namespace StarRide
noncomputable section

def xy (z : ℂ) : Plane := (z.re, z.im)
def wind {n : ℕ} (i : Fin n) : ℂ := ⟨(outwardDirection i).1, (outwardDirection i).2⟩

theorem xy_add (z v : ℂ) (s : ℝ) : xy (z + s*v) = xy z + s • xy v := by
  ext <;> simp [xy]

def Flying {n : ℕ} (g T : ℝ) (p : ℂ) (x : Fin n → ℂ) : Prop :=
  0 ≤ T ∧ ∃ (v : ℝ → Plane) (c : ℝ → Option (Fin n)),
    IntervalIntegrable v volume 0 T ∧
    (∀ i, IntervalIntegrable (starVelocity v c i) volume 0 T) ∧
    (∀ t, (v t).1^2 + (v t).2^2 = g^2) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i, c t = some i → starPosition v c i t = guardianPosition v t) ∧
    guardianPosition v T = xy p ∧ ∀ i, starPosition v c i T = xy (x i)

theorem start (n : ℕ) (g : ℝ) : Flying g 0 0 (@wind n) := by
  refine ⟨le_rfl, fun _ => (g, 0), fun _ => none, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact intervalIntegrable_const
  · intro i
    simp
  · simp
  · simp
  · simp [guardianPosition, xy]; rfl
  · intro i
    simp [starPosition, xy, wind]

theorem past {u v : ℝ → Plane} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (old : ∀ s, s ≤ T → u s = v s) : guardianPosition u t = guardianPosition v t := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht.1]
  exact fun s hs => old s (hs.2.trans ht.2)

theorem line {u v : ℝ → Plane} {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t)
    (hv : IntervalIntegrable v volume 0 T) (old : ∀ s, s ≤ T → u s = v s)
    (w : Plane) (new : ∀ s, T < s → u s = w) :
    IntervalIntegrable u volume 0 t ∧
    guardianPosition u t = guardianPosition v T + (t-T) • w := by
  have h₀ : IntervalIntegrable u volume 0 T := by
    apply hv.congr_ae
    rw [Set.uIoc_of_le hT]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (old s hs.2).symm
  have h₁ : u =ᵐ[volume.restrict (Set.uIoc T t)] (fun _ => w) := by
    rw [Set.uIoc_of_le ht]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => new s hs.1
  have h₂ : IntervalIntegrable u volume T t := intervalIntegrable_const.congr_ae h₁.symm
  refine ⟨h₀.trans h₂, ?_⟩
  unfold guardianPosition
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₂,
    intervalIntegral.integral_congr_ae_restrict h₁, intervalIntegral.integral_const]
  exact congrArg (· + (t-T) • w) (past ⟨hT,le_rfl⟩ old)

variable {n : ℕ} {g T t : ℝ} {p : ℂ} {x : Fin n → ℂ}

theorem Flying.append (h : Flying g T p x) (ht : 0 ≤ t) (k : Option (Fin n))
    (pick : ∀ i, k = some i → x i = p) (v : ℂ) (speed : ‖v‖ = g) :
    Flying g (T+t) (p+t*v) (fun i => if k = some i then p+t*v else x i + t*wind i) := by
  obtain ⟨hT,u,c,hu,hc,hs,contact,hp,hx⟩ := h
  let u' := fun s => if s ≤ T then u s else xy v
  let c' := fun s => if s ≤ T then c s else k
  have ho : ∀ s, s ≤ T → u' s = u s := fun s h => if_pos h
  have hn : ∀ s, T < s → u' s = xy v := fun s h => if_neg h.not_ge
  have so (i : Fin n) (s : ℝ) (h : s ≤ T) :
      starVelocity u' c' i s = starVelocity u c i s := by simp [starVelocity, c', u', h]
  let a := fun i => if k = some i then xy v else outwardDirection i
  have sn (i : Fin n) (s : ℝ) (h : T < s) : starVelocity u' c' i s = a i := by
    simp [starVelocity, c', u', a, h.not_ge]
  have walk := line hT (show T ≤ T+t by linarith) hu ho _ hn
  have fly (i : Fin n) := line hT (show T ≤ T+t by linarith) (hc i) (so i) _ (sn i)
  have later (i : Fin n) (s : ℝ) (h : T ≤ s) :
      starPosition u' c' i s = xy (x i) + (s-T) • a i := by
    rw [← hx i]
    unfold starPosition
    rw [add_assoc]
    exact congrArg (outwardDirection i + ·) (line hT h (hc i) (so i) _ (sn i)).2
  refine ⟨add_nonneg hT ht, u', c', walk.1, fun i => (fly i).1, ?_, ?_, ?_, ?_⟩
  · intro s
    by_cases h : s ≤ T
    · rw [ho s h]; exact hs s
    · rw [hn s (lt_of_not_ge h), ← speed, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
      simp [xy, pow_two]
  · intro s h i hi
    by_cases he : s ≤ T
    · have hst : s ∈ Set.Icc 0 T := ⟨h.1,he⟩
      have hc' : c s = some i := by simpa [c',he] using hi
      rw [past hst ho, ← contact s hst i hc']
      exact congrArg (outwardDirection i + ·) (past hst (so i))
    · have hk : k = some i := by simpa [c',he] using hi
      have h' := (lt_of_not_ge he).le
      rw [later i s h', (line hT h' hu ho _ hn).2, hp, pick i hk]
      simp [a,hk]
  · rw [walk.2, hp, add_sub_cancel_left, xy_add]
  · intro i
    rw [later i _ (by linarith), add_sub_cancel_left]
    by_cases hk : k = some i
    · simp [hk, a, pick i hk, xy_add]
    · simp only [hk, ↓reduceIte, a, xy_add]
      rfl
theorem bend (g t : ℝ) (p z : ℂ) (hg : 0 < g) (ht : 0 ≤ t) (hz : ‖z-p‖ ≤ g*t) :
    ∃ (u : ℝ) (w : ℂ), 0 ≤ u ∧ u ≤ t ∧ ‖w-p‖ = g*u ∧ ‖z-w‖ = g*(t-u) := by
  let W : ℝ → ℂ := fun u => p + ((g * u : ℝ) : ℂ)
  let F : ℝ → ℝ := fun u => g * u + ‖z - W u‖
  have hc : Continuous F := by unfold F W; fun_prop
  have h0 : F 0 ≤ g * t := by simpa [F, W] using hz
  have h1 : g * t ≤ F t := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show g * t ∈ Set.Icc (F 0) (F t) from ⟨h0, h1⟩)
  refine ⟨u, W u, hu.1, hu.2, ?_, ?_⟩
  · simp [W, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg.le, abs_of_nonneg hu.1]
  · unfold F at he
    rw [mul_sub]
    linarith

theorem Flying.straight (h : Flying g T p x) (hg : 0 < g) (ht : 0 ≤ t) (k : Option (Fin n))
    (pick : ∀ i, k = some i → x i = p) (z : ℂ) (speed : ‖z-p‖ = g*t) :
    Flying g (T+t) z (fun i => if k = some i then z else x i + t*wind i) := by
  obtain ⟨v,hv,he⟩ : ∃ v : ℂ, ‖v‖ = g ∧ p + t*v = z := by
    rcases ht.eq_or_lt with e|e
    · subst t
      have hz : z = p := sub_eq_zero.mp (norm_eq_zero.mp (by simpa using speed))
      exact ⟨g, by simp [abs_of_pos hg], by simp [hz]⟩
    · refine ⟨(z-p)/t, ?_, ?_⟩
      · rw [norm_div,speed,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e]
        exact mul_div_cancel_right₀ _ e.ne'
      · have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast e.ne'
        field_simp
        ring
  simpa only [he] using h.append ht k pick v hv

theorem Flying.leg (h : Flying g T p x) (hg : 0 < g) (ht : 0 ≤ t) (k : Option (Fin n))
    (pick : ∀ i, k = some i → x i = p) (z : ℂ) (speed : ‖z-p‖ ≤ g*t) :
    Flying g (T+t) z (fun i => if k = some i then z else x i + t*wind i) := by
  obtain ⟨s,w,hs,hst,h₁,h₂⟩ := bend g t p z hg ht speed
  have h' := (h.straight hg hs k pick w h₁).straight hg (sub_nonneg.mpr hst) k
    (fun i hi => if_pos hi) z h₂
  rw [show T + s + (t - s) = T + t by ring] at h'
  convert h' using 1
  funext i
  by_cases hi : k = some i
  · simp [hi]
  · simp only [hi, ↓reduceIte, Complex.ofReal_sub]
    ring

def Reach (g : ℝ) (p : ℂ) (x : Fin n → ℂ) : Prop := ∃ T : ℝ, 0 < T ∧ Flying g T p x

theorem Reach.finish (hg : 0 < g) {z : ℂ} (h : Reach g p (fun _ : Fin n => z)) :
    canReunite n g := by
  obtain ⟨T,hT,_,v,c,hv,hc,hs,hp,_,hx⟩ := h
  exact ⟨hg.le,T,v,c,hT,hv,hc,Filter.Eventually.of_forall hs,hp,xy z,hx⟩

theorem Reach.empty (h : Reach g p x) (hg : 0 < g) (ht : 0 ≤ t)
    (z : ℂ) (speed : ‖z-p‖ ≤ g*t) : Reach g z (fun i => x i + t*wind i) := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T+t,by linarith,?_⟩
  simpa using h.leg hg ht none (by simp) z speed

theorem Reach.carry (h : Reach g p x) (hg : 0 < g) (i : Fin n) (pick : x i = p)
    (ht : 0 ≤ t) (z : ℂ) (speed : ‖z-p‖ ≤ g*t) :
    Reach g z (fun k => if k = i then z else x k + t*wind k) := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T+t,by linarith,?_⟩
  simpa [eq_comm] using h.leg hg ht (some i) (by simpa using pick) z speed

theorem launch (n : ℕ) (hg : 0 < g) (ht : 0 < t) (z : ℂ) (hz : ‖z‖ ≤ g*t) :
    Reach g z (fun i : Fin n => (1+(t:ℂ))*wind i) := by
  refine ⟨t,ht,?_⟩
  simpa [add_mul] using (start n g).leg hg ht.le none (by simp) z (by simpa using hz)
end
end StarRide

namespace StarRide

open OMA.S_mo_402126

/-- The first turn of a regular polygon. The triangle gives the only negative cosine. -/
theorem angles (r : ℕ) (hr : 2 ≤ r) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ (r + 1) = 1 ∧ -1 ≤ (r : ℝ) * z.re ∧
      z.re ^ 2 < 1 ∧ ∀ i : Fin (r + 1), wind i = z ^ i.val := by
  let θ := 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z = Complex.exp (2 * Real.pi * Complex.I / ((r + 1 : ℕ) : ℂ)) := by
    unfold z θ
    push_cast
    congr 1
    ring
  have hθ : 0 < θ := by unfold θ; positivity
  have hπ := Real.pi_pos
  have hlt : θ < Real.pi := by
    unfold θ
    rw [div_lt_iff₀ (by positivity)]
    have h3 : (3 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ r + 1 by omega)
    nlinarith
  have hre : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re _
  refine ⟨z, Complex.norm_exp_ofReal_mul_I θ, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    exact (Complex.isPrimitiveRoot_exp (r + 1) (by omega)).pow_eq_one
  · rw [hre]
    by_cases ht : r = 2
    · subst r
      have ha : θ = Real.pi - Real.pi / 3 := by
        unfold θ
        push_cast
        ring
      rw [ha, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · have ha : θ ≤ Real.pi / 2 := by
        unfold θ
        rw [div_le_iff₀ (by positivity)]
        have h4 : (4 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ r + 1 by omega)
        nlinarith
      have hc := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith, ha⟩
      exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (mul_nonneg (Nat.cast_nonneg _) hc)
  · rw [hre]
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ hlt
    nlinarith only [Real.cos_sq_add_sin_sq θ, sq_pos_of_pos hs]
  · intro i
    have hp : z ^ i.val =
        Complex.exp (((2 * Real.pi * (i.val : ℝ) / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hz, ← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [hp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      rfl
    · rw [Complex.exp_ofReal_mul_I_im]
      rfl

end StarRide

namespace StarRide

open OMA.S_mo_402126

/-- Catch the first star, then carry it directly to the second. -/
theorem pair (g : ℝ) (hg : 1 < g) : canReunite 2 g := by
  have hw₀ : wind (0 : Fin 2) = 1 := by
    apply Complex.ext <;> simp [wind, outwardDirection]
  have hw₁ : wind (1 : Fin 2) = -1 := by
    have ha : 2 * Real.pi * (((1 : Fin 2).val) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by
      simp
    apply Complex.ext <;> simp only [wind, outwardDirection, ha] <;> simp
  have hg₀ : 0 < g := by linarith
  have hg₁ : 0 < g - 1 := by linarith
  let t := 1 / (g - 1)
  let d := 2 * (1 + t) / (g - 1)
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < d := by unfold d; positivity
  let p : ℂ := ((1 + t : ℝ) : ℂ)
  let q : ℂ := ((-(1 + t + d) : ℝ) : ℂ)
  have hp : ‖p‖ ≤ g * t := by
    unfold p
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he : t * (g - 1) = 1 := div_mul_cancel₀ _ hg₁.ne'
    linarith
  have hq : ‖q - p‖ ≤ g * d := by
    unfold q p
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have he : d * (g - 1) = 2 * (1 + t) := div_mul_cancel₀ _ hg₁.ne'
    linarith
  have h := (launch 2 hg₀ ht p hp).carry hg₀ (0 : Fin 2) (by simp [hw₀, p]) hd.le q hq
  have hfinal : (fun k : Fin 2 => if k = 0 then q else (1 + (t : ℂ)) * wind k + d * wind k) =
      fun _ => q := by
    funext k
    fin_cases k
    · rfl
    · change (1 + (t : ℂ)) * wind (1 : Fin 2) + d * wind (1 : Fin 2) = q
      rw [hw₁]
      unfold q
      push_cast
      ring
  rw [hfinal] at h
  exact Reach.finish hg₀ h

end StarRide

open OMA.S_mo_402126
namespace StarRide
open scoped Fin.NatCast
noncomputable section

variable {n : ℕ} [NeZero n] {g : ℝ}

def air (n : ℕ) [NeZero n] (j : ℕ) : ℂ := wind (j : Fin n)

theorem air_norm (j : ℕ) : ‖air n j‖ = 1 := by
  have hh : ‖air n j‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [air,wind,outwardDirection,← pow_two,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (air n j)]

def offset (n : ℕ) [NeZero n] (j : ℕ) : ℂ := if j < n then 2 * air n j else 0

theorem offset_bound (j : ℕ) : ‖offset n j‖ ≤ 2 := by
  unfold offset
  split <;> simp [air_norm]

def spanT (d : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, d (j+k-1-i)

theorem span_succ (d : ℕ → ℝ) (j k : ℕ) :
    spanT d j (k+1) = d j + spanT d (j+1) k := by
  unfold spanT
  rw [Finset.sum_range_succ, add_comm]
  congr 1
  · congr 1; omega
  · apply Finset.sum_congr rfl
    intro i _
    congr 1; omega

def Ready (n : ℕ) [NeZero n] (g : ℝ) (p : ℕ → ℂ) (d : ℕ → ℝ) (j : ℕ) : Prop :=
  ∃ x : Fin n → ℂ, Reach g (p j + offset n j) x ∧
    ∀ k : ℕ, k < n → x (j+k : ℕ) + (spanT d j k : ℂ) * air n (j+k) =
      p (j+k) + offset n (j+k)

variable {p : ℕ → ℂ} {d : ℕ → ℝ}

theorem first (hg : 2 < g) (hinit : ∀ k, k < n → p k = (spanT d 0 k : ℂ) * air n k) :
    Ready n g p d 0 := by
  have hp : p 0 = 0 := by simpa [spanT] using hinit 0 (NeZero.pos n)
  have hbound : ‖p 0 + offset n 0‖ ≤ g * 1 := by
    rw [hp,zero_add,mul_one]
    exact (offset_bound 0).trans hg.le
  refine ⟨_,launch n (by linarith) zero_lt_one _ hbound,?_⟩
  intro k hk
  rw [zero_add,hinit k hk,offset,if_pos hk]
  unfold air
  push_cast
  ring

theorem advance {r : ℕ} (hg : 2 < g) (j : ℕ) (h : Ready (r+1) g p d j)
    (_hd : 1 ≤ d j)
    (hs : ‖p (j+1)-p j‖ + 2*g+4 ≤ g*d j)
    (hr : p (j+(r+1)) = p (j+1) + (spanT d (j+1) r : ℂ) * air (r+1) j) :
    Ready (r+1) g p d (j+1) := by
  have ng : 0 < g := by linarith
  obtain ⟨x,hx,hp⟩ := h
  have pick : x j = p j + offset (r+1) j := by simpa [spanT] using hp 0 (by omega)
  let z := p (j+1) - 2 * air (r+1) j
  have carryBound : ‖z - (p j + offset (r+1) j)‖ ≤ g * (d j - 2) := by
    rw [show z - (p j + offset (r+1) j) =
        p (j+1) - p j - (2 * air (r+1) j + offset (r+1) j) by unfold z; ring]
    apply (norm_sub_le ..).trans
    have ha := norm_add_le (2 * air (r+1) j) (offset (r+1) j)
    rw [norm_mul,air_norm] at ha
    norm_num at ha
    linarith [offset_bound (n:=r+1) j]
  have gapBound : ‖p (j+1) + offset (r+1) (j+1) - z‖ ≤ g*2 := by
    rw [show p (j+1) + offset (r+1) (j+1) - z =
        offset (r+1) (j+1) + 2 * air (r+1) j by unfold z; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul, air_norm]
    norm_num
    linarith [offset_bound (n:=r+1) (j+1)]
  have dt : 0 ≤ d j - 2 := by
    apply nonneg_of_mul_nonneg_right _ ng
    exact (norm_nonneg _).trans carryBound
  have hnext := (hx.carry ng j pick dt z carryBound).empty ng (by norm_num) _ gapBound
  refine ⟨_,hnext,?_⟩
  intro k hk
  rw [Nat.add_assoc]
  by_cases he : k = r
  · subst k
    rw [Nat.add_comm 1 r]
    have eqj : ((j+(r+1) : ℕ) : Fin (r+1)) = j := by rw [Nat.cast_add,Fin.natCast_self,add_zero]
    have airj : air (r+1) (j+(r+1)) = air (r+1) j := congrArg wind eqj
    rw [if_pos eqj,eqj,airj,hr,offset,if_neg (by omega : ¬ j+(r+1) < r+1)]
    unfold z air
    push_cast
    ring
  · have ne : ((j+(1+k) : ℕ) : Fin (r+1)) ≠ j := by
      rw [Nat.cast_add]
      intro e
      have h' := add_left_cancel (e.trans (add_zero (j : Fin (r+1))).symm)
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 1+k < r+1)) (Fin.natCast_eq_zero.mp h')
    have eq := hp (k+1) (by omega)
    rw [span_succ,Nat.add_comm k 1] at eq
    rw [if_neg ne,←eq]
    unfold air
    push_cast
    ring

theorem final {m : ℕ} (h : Ready n g p d m) (hg : 2 < g) (hm : n ≤ m)
    (hend : ∀ j : ℕ, m ≤ j → d j = 0 ∧ p j = 0) : canReunite n g := by
  obtain ⟨x,hx,hp⟩ := h
  have e : x = fun _ => 0 := by
    funext i
    let k : ℕ := (i - (m : Fin n)).val
    have hi : ((m+k : ℕ) : Fin n) = i := by
      rw [Nat.cast_add, show (k : Fin n) = i - m from Fin.cast_val_eq_self _, add_sub_cancel]
    have hz : spanT d m k = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact (hend _ (by have := Finset.mem_range.mp hl; omega)).1
    have h' := hp k (i - (m : Fin n)).isLt
    rw [hi,hz,(hend (m+k) (by omega)).2,offset,if_neg (by omega : ¬ m+k < n)] at h'
    simpa using h'
  rw [e] at hx
  exact hx.finish (by linarith)
end
end StarRide

open OMA.S_mo_402126
namespace StarRide
open StarWindow
open scoped Fin.NatCast

theorem many (r : ℕ) (hr : 2 ≤ r) (g : ℝ) (hg : (r : ℝ) < g) : canReunite (r+1) g := by
  have hg2 : 2 < g := lt_of_le_of_lt (by exact_mod_cast hr) hg
  obtain ⟨z,hz,hper,hc,hz2,hw⟩ := angles r hr
  obtain ⟨m,q,hm,hneg,hb,hend⟩ := window r hr z hz hc hz2 g hg
  let d := fun j : ℕ => D r z q j
  let p := fun j : ℕ => z^j * L r z q j
  have ha (j : ℕ) : air (r+1) j = z^j := by
    rw [air, hw, Fin.val_natCast]
    calc
      _ = z^(j % (r+1)) * (z^(r+1))^(j/(r+1)) := by simp [hper]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have sumD (j k : ℕ) : (spanT d j k : ℂ) =
      ∑ i ∈ Finset.range k, (D r z q ((↑j:ℤ)+k-1-i) : ℂ) := by
    rw [spanT,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    exact congrArg (fun a : ℤ => (D r z q a : ℂ)) (by omega :
      ((j+k-1-i : ℕ) : ℤ) = (↑j:ℤ)+k-1-i)
  have startPath : Ready (r+1) g p d 0 := by
    apply first hg2
    intro k hk
    rw [ha, sumD, Nat.cast_zero, zero_add, mul_comm]
    exact congrArg (z^k * ·) (initpulse r z q hneg k (by omega))
  have allPath (j : ℕ) (hj : j ≤ m) : Ready (r+1) g p d j := by
    induction j with
    | zero => exact startPath
    | succ j ih =>
      obtain ⟨hd,hs⟩ := hb j hj
      apply advance hg2 j (ih (by omega)) hd
      · have step : p (j+1) - p j =
            z^j * (z * L r z q ((j:ℤ)+1) - L r z q j) := by
          unfold p
          rw [pow_succ,Nat.cast_add,Nat.cast_one]
          ring
        rw [step,norm_mul,norm_pow,hz,one_pow,one_mul]
        exact hs
      · rw [sumD,ha]
        have eq := pulse r z hz q ((↑(j+1:ℕ):ℤ)+r)
        rw [add_sub_cancel_right] at eq
        rw [← eq]
        unfold p
        rw [pow_add,hper,mul_one,pow_succ,
          show (↑(j+(r+1):ℕ):ℤ) = (↑(j+1:ℕ):ℤ)+r by omega]
        ring
  apply final (allPath m le_rfl) hg2 hm
  intro j hj
  obtain ⟨hd,hl⟩ := hend j (by omega)
  exact ⟨hd,by simp [p,hl]⟩

theorem upper (n : ℕ) (hn : 2 ≤ n) (g : ℝ) (hg : (n:ℝ)-1 < g) : canReunite n g := by
  by_cases he : n = 2
  · subst n
    apply pair
    norm_num at hg
    linarith
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply many r (by omega)
  push_cast at hg
  linarith

end StarRide

theorem OMA.solution : type_of% @OMA.S_mo_402126.main := by
  intro n hn
  constructor
  · intro g h
    exact (StarLower.lower hn h).le
  · intro b hb
    by_contra! h
    obtain ⟨g,hl,hu⟩ := exists_between h
    exact (not_le.mpr hu) (hb (StarRide.upper n hn g hl))

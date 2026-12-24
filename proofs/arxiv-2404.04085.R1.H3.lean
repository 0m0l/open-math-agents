import OMAReductions.R_arxiv_2404_04085_R1
import Mathlib

namespace OMA.A2404H3

open OMA.S_arxiv_2404_04085
open Finset


noncomputable def theta (f : QSeries) : QSeries :=
  PowerSeries.X * PowerSeries.derivative ℚ f

lemma coeff_theta (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    simp [theta]
  | succ n =>
    rw [theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

@[simp] lemma constantCoeff_theta (f : QSeries) :
    PowerSeries.constantCoeff (theta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_theta]
  simp

lemma theta_zero : theta 0 = 0 := by
  simp [theta]

lemma theta_one : theta 1 = 0 := by
  simp [theta]

lemma theta_C (c : ℚ) : theta (PowerSeries.C c) = 0 := by
  simp [theta, PowerSeries.derivative_C]

lemma theta_X : theta (PowerSeries.X : QSeries) = PowerSeries.X := by
  simp [theta, PowerSeries.derivative_X]

lemma theta_add (f g : QSeries) : theta (f + g) = theta f + theta g := by
  simp [theta, map_add, mul_add]

lemma theta_sub (f g : QSeries) : theta (f - g) = theta f - theta g := by
  simp [theta, map_sub, mul_sub]

lemma theta_neg (f : QSeries) : theta (-f) = -theta f := by
  simp [theta, map_neg]

lemma theta_smul (c : ℚ) (f : QSeries) : theta (c • f) = c • theta f := by
  simp [theta]

lemma ofNat_eq_C (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : QSeries) = PowerSeries.C (OfNat.ofNat k : ℚ) :=
  (map_ofNat (PowerSeries.C : ℚ →+* QSeries) k).symm

lemma theta_ofNat (k : ℕ) [k.AtLeastTwo] : theta (OfNat.ofNat k : QSeries) = 0 := by
  rw [ofNat_eq_C k, theta_C]

lemma theta_natCast_mul (k : ℕ) (f : QSeries) : theta ((k : QSeries) * f) = (k : QSeries) * theta f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_natCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : QSeries) :
    theta (OfNat.ofNat k * f) = OfNat.ofNat k * theta f := by
  rw [ofNat_eq_C k, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_intCast_mul (k : ℤ) (f : QSeries) : theta ((k : QSeries) * f) = (k : QSeries) * theta f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_intCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, theta, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, theta]
  ring

lemma theta_mul (f g : QSeries) : theta (f * g) = theta f * g + f * theta g := by
  rw [theta, Derivation.leibniz, smul_eq_mul, smul_eq_mul, theta, theta]
  ring

lemma theta_pow (f : QSeries) (k : ℕ) :
    theta (f ^ k) = (k : QSeries) * f ^ (k - 1) * theta f := by
  rw [theta, PowerSeries.derivative_pow, theta]
  ring

lemma theta_inv (f : QSeries) : theta f⁻¹ = -(f⁻¹) ^ 2 * theta f := by
  rw [theta, PowerSeries.derivative_inv', theta]
  ring

lemma theta_subst {f g : QSeries} (hg : PowerSeries.HasSubst g) :
    theta (f.subst g) = (PowerSeries.derivative ℚ f).subst g * theta g := by
  rw [theta, PowerSeries.derivative_subst hg, theta]
  ring

noncomputable def exp2 (f : QSeries) : QSeries :=
  PowerSeries.expand 2 (by decide) f

lemma coeff_exp2 (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (exp2 f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 :=
  PowerSeries.coeff_expand 2 (by decide) f

lemma constantCoeff_exp2 (f : QSeries) :
    PowerSeries.constantCoeff (exp2 f) = PowerSeries.constantCoeff f :=
  PowerSeries.constantCoeff_expand 2 (by decide) f

lemma exp2_add (f g : QSeries) : exp2 (f + g) = exp2 f + exp2 g := map_add _ _ _
lemma exp2_sub (f g : QSeries) : exp2 (f - g) = exp2 f - exp2 g := map_sub _ _ _
lemma exp2_mul (f g : QSeries) : exp2 (f * g) = exp2 f * exp2 g := map_mul _ _ _
lemma exp2_pow (f : QSeries) (k : ℕ) : exp2 (f ^ k) = (exp2 f) ^ k := map_pow _ _ _
lemma exp2_natCast_mul (k : ℕ) (f : QSeries) : exp2 ((k : QSeries) * f) = (k : QSeries) * exp2 f := by
  simp [exp2]

lemma exp2_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : QSeries) :
    exp2 (OfNat.ofNat k * f) = OfNat.ofNat k * exp2 f := by
  rw [exp2, map_mul, map_ofNat]
  rfl

lemma theta_exp2 (f : QSeries) : theta (exp2 f) = 2 * exp2 (theta f) := by
  ext n
  rw [coeff_theta, coeff_exp2]
  have h2 : PowerSeries.coeff n (2 * exp2 (theta f)) = 2 * PowerSeries.coeff n (exp2 (theta f)) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_exp2]
  split_ifs with hd
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast
    ring
  · ring

lemma coeff_mul_of_lt_zero (f g : QSeries) (n : ℕ)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j < n := by
      rcases eq_or_ne j n with rfl | hjn
      · exfalso; apply hne; ext <;> omega
      · omega
    rw [hg j hj, mul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))

lemma coeff_mul_eq_zero_of_lt_zero (f g : QSeries) (n : ℕ) (hn : 0 < n)
    (hf : ∀ k < n, PowerSeries.coeff k f = 0)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [coeff_mul_of_lt_zero f g n hg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hf 0 hn, zero_mul]

lemma coeff_theta_mul_of_lt_zero (f g : QSeries) (n : ℕ)
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff n (f * theta g) =
      PowerSeries.constantCoeff f * (n : ℚ) * PowerSeries.coeff n g := by
  rw [coeff_mul_of_lt_zero f (theta g) n (fun k hk => by rw [coeff_theta, hg k hk, mul_zero]),
    coeff_theta]
  ring


lemma sum_range_pow_1 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_2 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 2 = (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) / 6 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_3 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 3 = (d : ℚ) ^ 2 * ((d : ℚ) - 1) ^ 2 / 4 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_4 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 4 =
      (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) * (3 * (d : ℚ) ^ 2 - 3 * (d : ℚ) - 1) / 30 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_5 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 5 =
      (d : ℚ) ^ 2 * ((d : ℚ) - 1) ^ 2 * (2 * (d : ℚ) ^ 2 - 2 * (d : ℚ) - 1) / 12 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow_6 (d : ℕ) :
    ∑ x ∈ Finset.range d, (x : ℚ) ^ 6 =
      (d : ℚ) * ((d : ℚ) - 1) * (2 * (d : ℚ) - 1) *
        (3 * (d : ℚ) ^ 4 - 6 * (d : ℚ) ^ 3 + 3 * (d : ℚ) + 1) / 42 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma range_eq_insert_Ioo (d : ℕ) (hd : 0 < d) :
    Finset.range d = insert 0 (Finset.Ioo 0 d) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
  omega

lemma sum_Ioo_pow_eq_range (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ k = ∑ x ∈ Finset.range d, (x : ℚ) ^ k := by
  rw [range_eq_insert_Ioo d hd, Finset.sum_insert (by simp)]
  simp [Nat.ne_of_gt hk]

lemma sum_Ioo_const (d : ℕ) (hd : 0 < d) (c : ℚ) :
    ∑ _x ∈ Finset.Ioo 0 d, c = ((d : ℚ) - 1) * c := by
  rw [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
  have : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [this]

lemma sum_Ioo_f2 (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
      (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2 =
        (d : ℚ) ^ 2 - (d : ℚ) * (x : ℚ) + (x : ℚ) ^ 2 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2]
  ring

lemma sum_Ioo_f4 (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
      (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
        (d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 * (x : ℚ) + 3 * (d : ℚ) ^ 2 * (x : ℚ) ^ 2 -
          2 * (d : ℚ) * (x : ℚ) ^ 3 + (x : ℚ) ^ 4 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2, sum_range_pow_3, sum_range_pow_4]
  ring

lemma sum_Ioo_f6a (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
      ((d : ℚ) ^ 7 - (d : ℚ) ^ 3) / 30 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
        (d : ℚ) ^ 4 * (x : ℚ) ^ 2 - 2 * (d : ℚ) ^ 3 * (x : ℚ) ^ 3 +
          (d : ℚ) ^ 2 * (x : ℚ) ^ 4 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide),
    sum_range_pow_2, sum_range_pow_3, sum_range_pow_4]
  ring

lemma sum_Ioo_f6b (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
      (249 * (d : ℚ) ^ 7 - 420 * (d : ℚ) ^ 6 + 210 * (d : ℚ) ^ 5 -
        49 * (d : ℚ) ^ 3 + 10 * (d : ℚ)) / 420 := by
  have hrew : ∀ x ∈ Finset.Ioo 0 d,
      ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
        (d : ℚ) ^ 6 - 3 * (d : ℚ) ^ 5 * (x : ℚ) + 6 * (d : ℚ) ^ 4 * (x : ℚ) ^ 2 -
          7 * (d : ℚ) ^ 3 * (x : ℚ) ^ 3 + 6 * (d : ℚ) ^ 2 * (x : ℚ) ^ 4 -
          3 * (d : ℚ) * (x : ℚ) ^ 5 + (x : ℚ) ^ 6 := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    rw [Nat.cast_sub (le_of_lt hx.2)]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Ioo_const d hd,
    show ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) = ∑ x ∈ Finset.Ioo 0 d, (x : ℚ) ^ 1 by simp,
    sum_Ioo_pow_eq_range d 1 hd one_pos,
    sum_Ioo_pow_eq_range d 2 hd (by decide),
    sum_Ioo_pow_eq_range d 3 hd (by decide),
    sum_Ioo_pow_eq_range d 4 hd (by decide),
    sum_Ioo_pow_eq_range d 5 hd (by decide),
    sum_Ioo_pow_eq_range d 6 hd (by decide)]
  simp only [pow_one]
  rw [sum_range_pow_1, sum_range_pow_2, sum_range_pow_3, sum_range_pow_4,
    sum_range_pow_5, sum_range_pow_6]
  ring

def quadSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)))).filter
    (fun p => p.1 * p.2.2.1 + p.2.1 * p.2.2.2 = n)

lemma mem_quadSet {n a b x y : ℕ} :
    (a, b, x, y) ∈ quadSet n ↔
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ x ∧ 1 ≤ y ∧ a * x + b * y = n := by
  simp only [quadSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hx1, _⟩, ⟨hy1, _⟩⟩, h⟩
    exact ⟨ha1, hb1, hx1, hy1, h⟩
  · rintro ⟨ha1, hb1, hx1, hy1, h⟩
    have hax : a * x ≤ n := by omega
    have hby : b * y ≤ n := by omega
    have ha : a ≤ n := le_trans (Nat.le_mul_of_pos_right a (by omega)) hax
    have hx : x ≤ n := le_trans (Nat.le_mul_of_pos_left x (by omega)) hax
    have hb : b ≤ n := le_trans (Nat.le_mul_of_pos_right b (by omega)) hby
    have hy : y ≤ n := le_trans (Nat.le_mul_of_pos_left y (by omega)) hby
    exact ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩, ⟨hx1, hx⟩, ⟨hy1, hy⟩⟩, h⟩

lemma sum_quadSet_mul_pow (n r s : ℕ) :
    ∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ r * (p.2.2.2 : ℚ) ^ s =
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) := by
  have hsigma :
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) =
        ∑ q ∈ (Finset.Ioo 0 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors),
          (q.2.1 : ℚ) ^ r * (q.2.2 : ℚ) ^ s := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [divisorPowerSum, divisorPowerSum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hsigma]
  refine Finset.sum_bij
    (fun p _ => ⟨p.1 * p.2.2.1, (p.2.2.1, p.2.2.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    rw [mem_quadSet] at hp
    rcases hp with ⟨ha, hb, hx, hy, heq⟩
    simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_product, Nat.mem_divisors]
    have hax : 0 < a * x := Nat.mul_pos (by omega) (by omega)
    have hby : 0 < b * y := Nat.mul_pos (by omega) (by omega)
    have hsub : n - a * x = b * y := by omega
    refine ⟨⟨hax, by omega⟩, ⟨⟨⟨a, mul_comm a x⟩, Nat.ne_of_gt hax⟩, ?_⟩⟩
    rw [hsub]
    exact ⟨⟨b, mul_comm b y⟩, Nat.ne_of_gt hby⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    rw [mem_quadSet] at hp1 hp2
    have h1 : a1 * x1 = a2 * x2 := congrArg Sigma.fst h
    have h2 : (x1, y1) = (x2, y2) := by
      have := eq_of_heq (Sigma.mk.inj h).2
      exact this
    have hx : x1 = x2 := congrArg Prod.fst h2
    have hy : y1 = y2 := congrArg Prod.snd h2
    subst hx; subst hy
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega) h1
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_right (by omega) (by linarith : b1 * y1 = b2 * y1)
    subst ha; subst hb; rfl
  · rintro ⟨k, ⟨x, y⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_product, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hk0, hkn⟩, ⟨⟨hxd, _⟩, ⟨hyd, _⟩⟩⟩
    obtain ⟨a, ha⟩ := hxd
    obtain ⟨b, hb⟩ := hyd
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have hax : a * x = k := by rw [mul_comm]; exact ha.symm
    have hby : b * y = n - k := by rw [mul_comm]; exact hb.symm
    refine ⟨(a, b, x, y), mem_quadSet.mpr ⟨ha0, hb0, hx0, hy0, by omega⟩, ?_⟩
    simp only [Sigma.mk.inj_iff]
    exact ⟨hax, heq_of_eq rfl⟩
  · rintro ⟨a, b, x, y⟩ _
    rfl

lemma hosw_bijection (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
        f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) := by
  refine Finset.sum_bij
    (fun p _ => (p.1 - p.2.1, p.2.1, p.2.2.1, p.2.2.1 + p.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hba⟩
    refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
    have hmul : (a - b) * x + b * (x + y) = a * x + b * y := by
      have : (a - b) * x + b * x = a * x := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hba)]
      linarith
    omega
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hab, hb, hx, hxy⟩
    subst hb; subst hx
    have hy : y1 = y2 := by omega
    have ha : a1 = a2 := by omega
    subst ha; subst hy; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hxy⟩
    refine ⟨(a + b, b, x, y - x), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_quadSet]
      refine ⟨⟨by omega, hb, hx, by omega, ?_⟩, by omega⟩
      have hmul : (a + b) * x + b * (y - x) = a * x + b * y := by
        have : b * x + b * (y - x) = b * y := by
          rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hxy)]
        linarith
      omega
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, trivial, by omega⟩
  · rintro ⟨a, b, x, y⟩ _
    push_cast
    ring_nf

lemma sum_quadSet_symm (n : ℕ) (g : ℕ × ℕ × ℕ × ℕ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.1 < p.2.1), g p =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), g (p.2.1, p.1, p.2.2.2, p.2.2.1) := by
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a1, b1, x1, y1⟩ _ ⟨a2, b2, x2, y2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    refine ⟨(b, a, y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_quadSet_symm_xy (n : ℕ) (g : ℕ × ℕ × ℕ × ℕ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.2.2 < p.2.2.1), g p =
      ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2), g (p.2.1, p.1, p.2.2.2, p.2.2.1) := by
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp ⊢
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a1, b1, x1, y1⟩ _ ⟨a2, b2, x2, y2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, hlt⟩
    refine ⟨(b, a, y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    exact ⟨⟨hb, ha, hy, hx, by linarith⟩, hlt⟩
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_quadSet_eq_ab (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.1 = p.2.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d, f (x : ℤ) ((d - x : ℕ) : ℤ) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2.2.1 + p.2.2.2, p.2.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, rfl⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo]
    have hn0 : n ≠ 0 := by nlinarith
    refine ⟨⟨⟨a, by linarith⟩, hn0⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    rcases hp1 with ⟨⟨ha1, _, hx1, hy1, heq1⟩, rfl⟩
    rcases hp2 with ⟨⟨ha2, _, hx2, hy2, heq2⟩, rfl⟩
    have hd : x1 + y1 = x2 + y2 := congrArg Sigma.fst h
    have hx : x1 = x2 := eq_of_heq (Sigma.mk.inj h).2
    subst hx
    have hy : y1 = y2 := by omega
    subst hy
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x1 + y1) (by linarith)
    subst ha; rfl
  · rintro ⟨d, x⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo] at hq
    rcases hq with ⟨⟨⟨a, ha⟩, hn0⟩, ⟨hx0, hxd⟩⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    refine ⟨(a, a, x, d - x), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_quadSet]
      refine ⟨⟨ha0, ha0, hx0, by omega, ?_⟩, trivial⟩
      have : a * x + a * (d - x) = a * d := by
        rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hxd)]
      linarith
    · simp only [Sigma.mk.inj_iff]
      exact ⟨by omega, heq_of_eq rfl⟩
  · rintro ⟨a, b, x, y⟩ _
    simp only [Nat.add_sub_cancel_left]

lemma sum_quadSet_eq_xy (n : ℕ) (f : ℤ → ℤ → ℚ) :
    ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0 =
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0 := by
  have hrhs :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0 =
        ∑ q ∈ n.divisors.sigma (fun e => Finset.Ioo 0 (n / e)), f (q.1 : ℤ) 0 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
  rw [hrhs]
  refine Finset.sum_bij (fun p _ => ⟨p.2.2.1, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, x, y⟩ hp
    simp only [Finset.mem_filter, mem_quadSet] at hp
    rcases hp with ⟨⟨ha, hb, hx, hy, heq⟩, rfl⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo]
    have hn0 : n ≠ 0 := by nlinarith
    have hdiv : n / x = a + b := by
      have : (a + b) * x = n := by linarith
      rw [← this, Nat.mul_div_cancel _ (by omega)]
    exact ⟨⟨⟨a + b, by linarith⟩, hn0⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨a1, b1, x1, y1⟩ hp1 ⟨a2, b2, x2, y2⟩ hp2 h
    simp only [Finset.mem_filter, mem_quadSet] at hp1 hp2
    rcases hp1 with ⟨⟨ha1, hb1, hx1, hy1, heq1⟩, rfl⟩
    rcases hp2 with ⟨⟨ha2, hb2, hx2, hy2, heq2⟩, rfl⟩
    have hx : x1 = x2 := congrArg Sigma.fst h
    have ha : a1 = a2 := eq_of_heq (Sigma.mk.inj h).2
    subst hx; subst ha
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x1) (by linarith)
    subst hb; rfl
  · rintro ⟨e, a⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Ioo] at hq
    rcases hq with ⟨⟨hdvd, hn0⟩, ⟨ha0, hae⟩⟩
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hdvd; omega)
    have hne : (n / e) * e = n := Nat.div_mul_cancel hdvd
    refine ⟨(a, n / e - a, e, e), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_quadSet]
    refine ⟨⟨ha0, by omega, he0, he0, ?_⟩, trivial⟩
    have : a * e + (n / e - a) * e = (n / e) * e := by
      rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hae)]
    linarith
  · rintro ⟨a, b, x, y⟩ _; rfl

lemma sum_filter_trichotomy {α : Type*} (s : Finset α) (u v : α → ℕ) (h : α → ℚ) :
    ∑ p ∈ s, h p =
      (∑ p ∈ s.filter (fun p => v p < u p), h p) +
      (∑ p ∈ s.filter (fun p => u p = v p), h p) +
      (∑ p ∈ s.filter (fun p => u p < v p), h p) := by
  have h1 : ∑ p ∈ s, h p =
      (∑ p ∈ s.filter (fun p => u p < v p), h p) +
      (∑ p ∈ s.filter (fun p => ¬ u p < v p), h p) :=
    (Finset.sum_filter_add_sum_filter_not s (fun p => u p < v p) h).symm
  have h2 : ∑ p ∈ s.filter (fun p => ¬ u p < v p), h p =
      (∑ p ∈ (s.filter (fun p => ¬ u p < v p)).filter (fun p => u p = v p), h p) +
      (∑ p ∈ (s.filter (fun p => ¬ u p < v p)).filter (fun p => ¬ u p = v p), h p) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun p => u p = v p) h).symm
  have hf1 : (s.filter (fun p => ¬ u p < v p)).filter (fun p => u p = v p) =
      s.filter (fun p => u p = v p) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have hf2 : (s.filter (fun p => ¬ u p < v p)).filter (fun p => ¬ u p = v p) =
      s.filter (fun p => v p < u p) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  rw [h1, h2, hf1, hf2]
  ring

lemma hosw_master (n : ℕ) (f : ℤ → ℤ → ℚ)
    (hsym : ∀ x y : ℤ, f y x = f x y)
    (hdiff : ∀ x y : ℤ, f x (y - x) = f y (x - y)) :
    ∑ p ∈ quadSet n, (f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) -
        f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ))) =
      (∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d, f (x : ℤ) ((d - x : ℕ) : ℤ)) -
      (∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * f (e : ℤ) 0) := by
  rw [Finset.sum_sub_distrib]
  have hL : ∑ p ∈ quadSet n, f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) =
      2 * (∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ)) +
      (∑ p ∈ (quadSet n).filter (fun p => p.1 = p.2.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ)) := by
    rw [sum_filter_trichotomy (quadSet n) (fun p => p.1) (fun p => p.2.1)]
    have hlt := sum_quadSet_symm n (fun p => f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ))
    have hcongr :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.2 : ℤ) (p.2.2.1 : ℤ) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.1 < p.1), f (p.2.2.1 : ℤ) (p.2.2.2 : ℤ) :=
      Finset.sum_congr rfl fun p _ => hsym _ _
    rw [hlt, hcongr]
    ring
  have hR : ∑ p ∈ quadSet n, f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) =
      2 * (∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ))) +
      (∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0) := by
    rw [sum_filter_trichotomy (quadSet n) (fun p => p.2.2.2) (fun p => p.2.2.1)]
    have hgt := sum_quadSet_symm_xy n (fun p => f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)))
    have hcongr :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.2 : ℤ) ((p.2.2.1 : ℤ) - (p.2.2.2 : ℤ)) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 < p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) :=
      Finset.sum_congr rfl fun p _ => (hdiff _ _).symm
    have heq_f :
        (quadSet n).filter (fun p => p.2.2.2 = p.2.2.1) =
          (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2) := by
      ext p; simp only [Finset.mem_filter, eq_comm]
    have heq_s :
        ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2),
            f (p.2.2.1 : ℤ) ((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ)) =
          ∑ p ∈ (quadSet n).filter (fun p => p.2.2.1 = p.2.2.2), f (p.2.2.1 : ℤ) 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [hp.2, sub_self]
    rw [hgt, hcongr, heq_f, heq_s]
    ring
  rw [hL, hR, hosw_bijection n f, sum_quadSet_eq_ab n f, sum_quadSet_eq_xy n f]
  ring

lemma sum_divisors_quot_sub_one (n k : ℕ) (hk : 1 ≤ k) :
    ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * (e : ℚ) ^ k =
      (n : ℚ) * divisorPowerSum (k - 1) n - divisorPowerSum k n := by
  rw [divisorPowerSum, divisorPowerSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Nat.mem_divisors] at he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hne_pos : 1 ≤ n / e := by
    have : 0 < n := Nat.pos_of_ne_zero he.2
    exact Nat.div_pos (Nat.le_of_dvd this he.1) he0
  have hmul : ((n / e : ℕ) : ℚ) * (e : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel he.1
  rw [Nat.cast_sub hne_pos, Nat.cast_one]
  have hpow : (e : ℚ) ^ k = (e : ℚ) * (e : ℚ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add, pow_one]
  rw [sub_mul, one_mul, hpow, ← mul_assoc, hmul]

lemma conv_1_1 (n : ℕ) :
    12 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) =
      5 * divisorPowerSum 3 n + (1 - 6 * (n : ℚ)) * divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2))
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2)) =
      2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 1 (n - k) := by
    rw [← sum_quadSet_mul_pow n 1 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
      (5 * divisorPowerSum 3 n - 6 * divisorPowerSum 2 n + divisorPowerSum 1 n) / 6 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) =
        ∑ d ∈ n.divisors, (5 * (d : ℚ) ^ 3 - 6 * (d : ℚ) ^ 2 + (d : ℚ)) / 6 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f2 d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) =
        (n : ℚ) * divisorPowerSum 1 n - divisorPowerSum 2 n := by
    have h := sum_divisors_quot_sub_one n 2 (by decide)
    simpa [add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using h
  have hcast : ∀ p : ℕ × ℕ × ℕ × ℕ,
      (((p.2.2.1 : ℤ) : ℚ) ^ 2 + ((p.2.2.1 : ℤ) : ℚ) * ((p.2.2.2 : ℤ) : ℚ) + ((p.2.2.2 : ℤ) : ℚ) ^ 2) =
        ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) := fun _ => by simp
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_symm (n r s : ℕ) :
    ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r k * divisorPowerSum s (n - k) =
      ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum s k * divisorPowerSum r (n - k) := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ioo] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ioo] at hk1 hk2; omega
  · intro k hk; rw [Finset.mem_Ioo] at hk; exact ⟨n - k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; rw [Finset.mem_Ioo] at hk; rw [Nat.sub_sub_self (le_of_lt hk.2), mul_comm]

lemma conv_1_3 (n : ℕ) :
    240 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) =
      21 * divisorPowerSum 5 n + 10 * (1 - 3 * (n : ℚ)) * divisorPowerSum 3 n -
        divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2) ^ 2)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 2 -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 2) =
      8 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 3 (n - k) := by
    have hsplit :
        ∑ p ∈ quadSet n,
          (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 2 -
           ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
            (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 2) =
        4 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 3 * (p.2.2.2 : ℚ) ^ 1) +
        4 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 1 * (p.2.2.2 : ℚ) ^ 3) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hsplit, sum_quadSet_mul_pow n 3 1, sum_quadSet_mul_pow n 1 3, conv_symm n 3 1]
    ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
      (21 * divisorPowerSum 5 n - 30 * divisorPowerSum 4 n +
        10 * divisorPowerSum 3 n - divisorPowerSum 1 n) / 30 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 2 =
        ∑ d ∈ n.divisors,
          (21 * (d : ℚ) ^ 5 - 30 * (d : ℚ) ^ 4 + 10 * (d : ℚ) ^ 3 - (d : ℚ)) / 30 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f4 d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) ^ 2 =
        (n : ℚ) * divisorPowerSum 3 n - divisorPowerSum 4 n := by
    have h := sum_divisors_quot_sub_one n 4 (by decide)
    convert h using 2
    ring
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_3_3 (n : ℕ) :
    120 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) =
      divisorPowerSum 7 n - divisorPowerSum 3 n := by
  have hm := hosw_master n
    (fun x y : ℤ => (x : ℚ) ^ 2 * (y : ℚ) ^ 2 * ((x : ℚ) + (y : ℚ)) ^ 2)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        ((p.2.2.1 : ℚ) ^ 2 * (p.2.2.2 : ℚ) ^ 2 * ((p.2.2.1 : ℚ) + (p.2.2.2 : ℚ)) ^ 2 -
         (p.2.2.1 : ℚ) ^ 2 * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2 *
          ((p.2.2.1 : ℚ) + (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ)) ^ 2) =
      4 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k) := by
    rw [← sum_quadSet_mul_pow n 3 3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
      (divisorPowerSum 7 n - divisorPowerSum 3 n) / 30 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          (x : ℚ) ^ 2 * ((d - x : ℕ) : ℚ) ^ 2 * ((x : ℚ) + ((d - x : ℕ) : ℚ)) ^ 2 =
        ∑ d ∈ n.divisors, ((d : ℚ) ^ 7 - (d : ℚ) ^ 3) / 30 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f6a d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 * 0 ^ 2 * ((e : ℚ) + 0) ^ 2) = 0 := by
    simp
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  linarith

lemma conv_1_5_comb (n : ℕ) :
    12096 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k)) -
      57600 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) =
      (504 - 1008 * (n : ℚ)) * divisorPowerSum 5 n +
        480 * divisorPowerSum 3 n + 24 * divisorPowerSum 1 n := by
  have hm := hosw_master n (fun x y : ℤ => ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2) ^ 3)
    (fun x y => by ring) (fun x y => by push_cast; ring)
  have hL :
      ∑ p ∈ quadSet n,
        (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 3 -
         ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
          (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 3) =
      12 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 1 k * divisorPowerSum 5 (n - k)) +
        14 * (∑ k ∈ Finset.Ioo 0 n, divisorPowerSum 3 k * divisorPowerSum 3 (n - k)) := by
    have hsplit :
        ∑ p ∈ quadSet n,
          (((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (p.2.2.2 : ℚ) + (p.2.2.2 : ℚ) ^ 2) ^ 3 -
           ((p.2.2.1 : ℚ) ^ 2 + (p.2.2.1 : ℚ) * (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) +
            (((p.2.2.2 : ℤ) - (p.2.2.1 : ℤ) : ℤ) : ℚ) ^ 2) ^ 3) =
        6 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 5 * (p.2.2.2 : ℚ) ^ 1) +
        6 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 1 * (p.2.2.2 : ℚ) ^ 5) +
        14 * (∑ p ∈ quadSet n, (p.2.2.1 : ℚ) ^ 3 * (p.2.2.2 : ℚ) ^ 3) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hsplit, sum_quadSet_mul_pow n 5 1, sum_quadSet_mul_pow n 1 5,
      sum_quadSet_mul_pow n 3 3, conv_symm n 5 1]
    ring
  have hR1 :
      ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
        ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
      (249 * divisorPowerSum 7 n - 420 * divisorPowerSum 6 n + 210 * divisorPowerSum 5 n -
        49 * divisorPowerSum 3 n + 10 * divisorPowerSum 1 n) / 420 := by
    have hcongr :
        ∑ d ∈ n.divisors, ∑ x ∈ Finset.Ioo 0 d,
          ((x : ℚ) ^ 2 + (x : ℚ) * ((d - x : ℕ) : ℚ) + ((d - x : ℕ) : ℚ) ^ 2) ^ 3 =
        ∑ d ∈ n.divisors,
          (249 * (d : ℚ) ^ 7 - 420 * (d : ℚ) ^ 6 + 210 * (d : ℚ) ^ 5 -
            49 * (d : ℚ) ^ 3 + 10 * (d : ℚ)) / 420 :=
      Finset.sum_congr rfl fun d hd =>
        sum_Ioo_f6b d (Nat.pos_of_mem_divisors hd)
    rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [divisorPowerSum]
  have hR2 :
      ∑ e ∈ n.divisors, ((n / e - 1 : ℕ) : ℚ) * ((e : ℚ) ^ 2 + (e : ℚ) * 0 + 0 ^ 2) ^ 3 =
        (n : ℚ) * divisorPowerSum 5 n - divisorPowerSum 6 n := by
    have h := sum_divisors_quot_sub_one n 6 (by decide)
    convert h using 2
    ring
  simp only [Int.cast_natCast, Int.cast_zero] at hm
  rw [hL, hR1, hR2] at hm
  have h33 := conv_3_3 n
  linarith

noncomputable def eisensteinTwo : QSeries :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * divisorPowerSum 1 n

lemma coeff_mul_eisenstein (c1 c2 : ℚ) (r1 r2 n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n
      ((PowerSeries.mk fun k => if k = 0 then 1 else c1 * divisorPowerSum r1 k) *
       (PowerSeries.mk fun k => if k = 0 then 1 else c2 * divisorPowerSum r2 k)) =
      c1 * divisorPowerSum r1 n + c2 * divisorPowerSum r2 n +
        c1 * c2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r1 k * divisorPowerSum r2 (n - k) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
      PowerSeries.coeff r (PowerSeries.mk fun k => if k = 0 then 1 else c1 * divisorPowerSum r1 k) *
      PowerSeries.coeff s (PowerSeries.mk fun k => if k = 0 then 1 else c2 * divisorPowerSum r2 k))]
  simp only [PowerSeries.coeff_mk]
  have hsplit :
      Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  simp only [Nat.ne_of_gt hn, ↓reduceIte, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  have hmid :
      ∑ k ∈ Finset.Ioo 0 n,
        (if k = 0 then (1 : ℚ) else c1 * divisorPowerSum r1 k) *
        (if n - k = 0 then (1 : ℚ) else c2 * divisorPowerSum r2 (n - k)) =
      c1 * c2 * ∑ k ∈ Finset.Ioo 0 n, divisorPowerSum r1 k * divisorPowerSum r2 (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioo] at hk
    have hk0 : k ≠ 0 := by omega
    have hnk0 : n - k ≠ 0 := by omega
    simp only [hk0, hnk0, ↓reduceIte]
    ring
  rw [hmid]
  ring

lemma ode_E2 :
    12 * theta eisensteinTwo = eisensteinTwo ^ 2 - eisensteinFour := by
  ext n
  have h12 : PowerSeries.coeff n (12 * theta eisensteinTwo) =
      12 * PowerSeries.coeff n (theta eisensteinTwo) := by
    rw [ofNat_eq_C 12, PowerSeries.coeff_C_mul]
  rw [h12, coeff_theta, map_sub, sq]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, coeff_mul_eisenstein (-24) (-24) 1 1 (m + 1) hn]
    simp only [eisensteinFour, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_1 (m + 1)
    linarith

lemma ode_E4 :
    3 * theta eisensteinFour = eisensteinTwo * eisensteinFour - eisensteinSix := by
  ext n
  have h3 : PowerSeries.coeff n (3 * theta eisensteinFour) =
      3 * PowerSeries.coeff n (theta eisensteinFour) := by
    rw [ofNat_eq_C 3, PowerSeries.coeff_C_mul]
  rw [h3, coeff_theta, map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour, eisensteinSix]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, eisensteinFour, coeff_mul_eisenstein (-24) 240 1 3 (m + 1) hn]
    simp only [eisensteinSix, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_3 (m + 1)
    linarith

lemma ode_E6 :
    2 * theta eisensteinSix = eisensteinTwo * eisensteinSix - eisensteinFour ^ 2 := by
  ext n
  have h2 : PowerSeries.coeff n (2 * theta eisensteinSix) =
      2 * PowerSeries.coeff n (theta eisensteinSix) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_theta, map_sub, sq]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp [eisensteinTwo, eisensteinFour, eisensteinSix]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [eisensteinTwo, eisensteinSix, eisensteinFour,
      coeff_mul_eisenstein (-24) (-504) 1 5 (m + 1) hn,
      coeff_mul_eisenstein 240 240 3 3 (m + 1) hn]
    simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h := conv_1_5_comb (m + 1)
    linarith

lemma phiZero_eq : phiZero = 2 * exp2 eisensteinTwo - eisensteinTwo := by
  ext n
  rw [map_sub]
  have h2 : PowerSeries.coeff n (2 * exp2 eisensteinTwo) =
      2 * PowerSeries.coeff n (exp2 eisensteinTwo) := by
    rw [ofNat_eq_C 2, PowerSeries.coeff_C_mul]
  rw [h2, coeff_exp2]
  cases n with
  | zero =>
    simp [phiZero, eisensteinTwo]
    norm_num
  | succ m =>
    simp only [phiZero, eisensteinTwo, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hev : (m + 1) % 2 = 0
    · have hd : 2 ∣ m + 1 := Nat.dvd_of_mod_eq_zero hev
      have hdiv0 : (m + 1) / 2 ≠ 0 := by omega
      simp only [hev, hd, hdiv0, ↓reduceIte]
      ring
    · have hd : ¬ 2 ∣ m + 1 := fun h => hev (Nat.mod_eq_zero_of_dvd h)
      simp only [hev, hd, ↓reduceIte]
      ring

lemma ode_E2_2 :
    6 * theta (exp2 eisensteinTwo) = (exp2 eisensteinTwo) ^ 2 - exp2 eisensteinFour := by
  have h := congrArg exp2 ode_E2
  rw [exp2_ofNat_mul, exp2_sub, exp2_pow] at h
  have ht := theta_exp2 eisensteinTwo
  linear_combination h + 6 * ht

lemma ode_E4_2 :
    3 * theta (exp2 eisensteinFour) =
      2 * (exp2 eisensteinTwo * exp2 eisensteinFour - exp2 eisensteinSix) := by
  have h := congrArg exp2 ode_E4
  rw [exp2_ofNat_mul, exp2_sub, exp2_mul] at h
  have ht := theta_exp2 eisensteinFour
  linear_combination 2 * h + 3 * ht

lemma ode_E6_2 :
    theta (exp2 eisensteinSix) =
      exp2 eisensteinTwo * exp2 eisensteinSix - (exp2 eisensteinFour) ^ 2 := by
  have h := congrArg exp2 ode_E6
  rw [exp2_ofNat_mul, exp2_sub, exp2_mul, exp2_pow] at h
  have ht := theta_exp2 eisensteinSix
  linear_combination h + ht

lemma ode_phiZero :
    12 * theta phiZero =
      phiZero ^ 2 + 2 * phiZero * eisensteinTwo + eisensteinFour - 4 * exp2 eisensteinFour := by
  have h1 := ode_E2
  have h2 := ode_E2_2
  have hp := phiZero_eq
  have htp : theta phiZero = 2 * theta (exp2 eisensteinTwo) - theta eisensteinTwo := by
    rw [hp, theta_sub, theta_ofNat_mul]
  linear_combination 12 * htp + 4 * h2 - h1 -
    (2 * exp2 eisensteinTwo + phiZero + eisensteinTwo) * hp


noncomputable def partialProd (N : ℕ) : QSeries :=
  (PowerSeries.X : QSeries) *
    ∏ m ∈ Finset.range N, (1 + (PowerSeries.X : QSeries) ^ (m + 1)) ^ 24

lemma coeff_mul_one_add_X_pow_of_lt (f : QSeries) (k n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ k)) = PowerSeries.coeff n f := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr hn), add_zero]

lemma coeff_mul_one_add_X_pow_pow_of_lt (f : QSeries) (k r n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (f * (1 + (PowerSeries.X : QSeries) ^ k) ^ r) = PowerSeries.coeff n f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_pow_of_lt _ k n hn, ih]

lemma coeff_partialProd_eq_hauptmodul (N n : ℕ) (hle : n ≤ N) :
    PowerSeries.coeff n (partialProd N) = PowerSeries.coeff n hauptmodul := by
  induction N with
  | zero =>
    have hn0 : n = 0 := Nat.le_zero.mp hle
    subst hn0
    simp [partialProd, hauptmodul]
  | succ N ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [partialProd, hauptmodul]
    · have hle' : n ≤ N := Nat.lt_succ_iff.mp hlt
      have hprod : partialProd (N + 1) =
          partialProd N * (1 + (PowerSeries.X : QSeries) ^ (N + 1)) ^ 24 := by
        simp only [partialProd, Finset.prod_range_succ, mul_assoc]
      rw [hprod, coeff_mul_one_add_X_pow_pow_of_lt _ (N + 1) 24 n hlt, ih hle']

noncomputable def altGeom (k : ℕ) : QSeries :=
  PowerSeries.mk fun n => if k ∣ n then (-1 : ℚ) ^ (n / k) else 0

lemma one_add_X_pow_mul_altGeom (k : ℕ) (hk : 0 < k) :
    (1 + (PowerSeries.X : QSeries) ^ k) * altGeom k = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [altGeom, PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · have hn0 : n ≠ 0 := by omega
    rw [if_pos hkn, if_neg hn0]
    have hdvd : k ∣ n ↔ k ∣ n - k := by
      constructor
      · intro h; exact (Nat.dvd_add_left (dvd_refl k)).mp (by rwa [Nat.sub_add_cancel hkn])
      · intro h; rw [← Nat.sub_add_cancel hkn]; exact dvd_add h (dvd_refl k)
    by_cases h : k ∣ n
    · have h' : k ∣ n - k := hdvd.mp h
      rw [if_pos h, if_pos h']
      have hq : n / k = (n - k) / k + 1 := by
        obtain ⟨q, hq⟩ := h'
        have hn_eq : n = k * (q + 1) := by
          have : k * (q + 1) = k * q + k := by ring
          omega
        rw [hq, hn_eq, Nat.mul_div_cancel_left (q + 1) hk, Nat.mul_div_cancel_left q hk]
      rw [hq, pow_succ]
      ring
    · have h' : ¬ k ∣ n - k := fun hc => h (hdvd.mpr hc)
      rw [if_neg h, if_neg h', add_zero]
  · rw [if_neg hkn, add_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      have hndvd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      rw [if_neg hndvd]

lemma inv_one_add_X_pow (k : ℕ) (hk : 0 < k) :
    (1 + (PowerSeries.X : QSeries) ^ k)⁻¹ = altGeom k := by
  have hcc : PowerSeries.constantCoeff (1 + (PowerSeries.X : QSeries) ^ k) ≠ 0 := by
    rw [map_add, PowerSeries.constantCoeff_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.ne_of_gt hk), add_zero]
    norm_num
  rw [PowerSeries.inv_eq_iff_mul_eq_one hcc, mul_comm]
  exact one_add_X_pow_mul_altGeom k hk

lemma coeff_X_pow_mul_inv_one_add (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ k * (1 + (PowerSeries.X : QSeries) ^ k)⁻¹) =
      if k ∣ n then (-1 : ℚ) ^ (n / k - 1) else 0 := by
  rw [inv_one_add_X_pow k hk, PowerSeries.coeff_X_pow_mul']
  simp only [altGeom, PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have hdvd : k ∣ n - k ↔ k ∣ n := by
      constructor
      · intro h; rw [← Nat.sub_add_cancel hkn]; exact dvd_add h (dvd_refl k)
      · intro h; exact (Nat.dvd_add_left (dvd_refl k)).mp (by rwa [Nat.sub_add_cancel hkn])
    by_cases h : k ∣ n
    · have h' : k ∣ n - k := hdvd.mpr h
      rw [if_pos h', if_pos h]
      have hq : (n - k) / k = n / k - 1 := by
        obtain ⟨q, hq⟩ := h'
        have hn_eq : n = k * (q + 1) := by
          have : k * (q + 1) = k * q + k := by ring
          omega
        rw [hq, hn_eq, Nat.mul_div_cancel_left q hk, Nat.mul_div_cancel_left (q + 1) hk]
        omega
      rw [hq]
    · have h' : ¬ k ∣ n - k := fun hc => h (hdvd.mp hc)
      rw [if_neg h', if_neg h]
  · rw [if_neg hkn]
    have hndvd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd hn h)
    rw [if_neg hndvd]

noncomputable def logDeriv (N : ℕ) : QSeries :=
  1 + 24 * ∑ m ∈ Finset.range N,
    ((m + 1 : QSeries) * ((PowerSeries.X : QSeries) ^ (m + 1) *
      (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹))

lemma theta_partialProd (N : ℕ) :
    theta (partialProd N) = partialProd N * logDeriv N := by
  induction N with
  | zero =>
    simp [partialProd, logDeriv, theta_X]
  | succ N ih =>
    set k := N + 1 with hk_def
    have hk : 0 < k := Nat.succ_pos N
    set g : QSeries := 1 + (PowerSeries.X : QSeries) ^ k
    have hcc : PowerSeries.constantCoeff g ≠ 0 := by
      simp only [g, map_add, PowerSeries.constantCoeff_one, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.ne_of_gt hk), add_zero]
      norm_num
    have hgg : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hcc
    have htg : theta g = (k : QSeries) * (PowerSeries.X : QSeries) ^ k := by
      simp only [g, theta_add, theta_one, theta_pow, theta_X, zero_add]
      have : (PowerSeries.X : QSeries) ^ (k - 1) * PowerSeries.X = (PowerSeries.X : QSeries) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [mul_assoc, this]
    have htg24 : theta (g ^ 24) =
        g ^ 24 * (24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹))) := by
      rw [theta_pow, htg]
      have h24 : g ^ 24 * g⁻¹ = g ^ 23 := by
        calc g ^ 24 * g⁻¹ = g ^ 23 * (g * g⁻¹) := by ring
          _ = g ^ 23 := by rw [hgg, mul_one]
      calc (24 : QSeries) * g ^ (24 - 1) * ((k : QSeries) * (PowerSeries.X : QSeries) ^ k)
          = (24 : QSeries) * (g ^ 24 * g⁻¹) * ((k : QSeries) * (PowerSeries.X : QSeries) ^ k) := by
            rw [show 24 - 1 = 23 by decide, h24]
        _ = g ^ 24 * (24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹))) := by ring
    have hpp : partialProd (N + 1) = partialProd N * g ^ 24 := by
      simp only [partialProd, Finset.prod_range_succ, mul_assoc, g, hk_def]
    have hld : logDeriv (N + 1) =
        logDeriv N + 24 * ((k : QSeries) * ((PowerSeries.X : QSeries) ^ k * g⁻¹)) := by
      simp only [logDeriv, Finset.sum_range_succ, g, hk_def]
      push_cast
      ring
    rw [hpp, theta_mul, ih, htg24, hld]
    ring

lemma coeff_logDeriv_eq_phiZero (N n : ℕ) (hle : n ≤ N) :
    PowerSeries.coeff n (logDeriv N) = PowerSeries.coeff n phiZero := by
  have h24 : PowerSeries.coeff n (logDeriv N) =
      PowerSeries.coeff n (1 : QSeries) +
        24 * ∑ m ∈ Finset.range N,
          ((m + 1 : ℚ) * PowerSeries.coeff n
            ((PowerSeries.X : QSeries) ^ (m + 1) *
              (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹)) := by
    simp only [logDeriv, map_add]
    have h24c : (24 : QSeries) = PowerSeries.C (24 : ℚ) := ofNat_eq_C 24
    rw [h24c, PowerSeries.coeff_C_mul, map_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmc' : ((m : QSeries) + 1) = PowerSeries.C ((m : ℚ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hmc', PowerSeries.coeff_C_mul]
  rw [h24]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_one, phiZero, PowerSeries.coeff_mk, ↓reduceIte]
    have hzero : ∀ m ∈ Finset.range N,
        PowerSeries.coeff 0
          ((PowerSeries.X : QSeries) ^ (m + 1) *
            (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) = 0 := by
      intro m _
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [Finset.sum_eq_zero (fun m hm => by rw [hzero m hm, mul_zero])]
    ring
  | succ r =>
    set n := r + 1 with hn_def
    have hn : 0 < n := Nat.succ_pos r
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [PowerSeries.coeff_one, hn0, ↓reduceIte, zero_add,
      phiZero, PowerSeries.coeff_mk]
    have hsum1 :
        ∑ m ∈ Finset.range N,
          ((m : ℚ) + 1) * PowerSeries.coeff n
            ((PowerSeries.X : QSeries) ^ (m + 1) *
              (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) =
        ∑ d ∈ n.divisors, (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) := by
      have hstep :
          ∑ m ∈ Finset.range N,
            ((m : ℚ) + 1) * PowerSeries.coeff n
              ((PowerSeries.X : QSeries) ^ (m + 1) *
                (1 + (PowerSeries.X : QSeries) ^ (m + 1))⁻¹) =
          ∑ m ∈ (Finset.range N).filter (fun m => (m + 1) ∣ n),
            ((m + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ (n / (m + 1) - 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coeff_X_pow_mul_inv_one_add (m + 1) n (Nat.succ_pos m) hn]
        split_ifs <;> simp
      rw [hstep]
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        exact Nat.mem_divisors.mpr ⟨hm.2, Nat.ne_of_gt hn⟩
      · intro m1 _ m2 _ h; omega
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
        have hdn : d ≤ n := Nat.le_of_dvd hn hd.1
        refine ⟨d - 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa [Nat.sub_add_cancel hd1] using hd.1⟩
      · intro m _; rfl
    rw [hsum1]
    have hsplit_par :
        ∑ d ∈ n.divisors, (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) =
          divisorPowerSum 1 n -
            2 * ∑ d ∈ n.divisors.filter (fun d => 2 ∣ n / d), (d : ℚ) := by
      have hterm : ∀ d ∈ n.divisors,
          (d : ℚ) * (-1 : ℚ) ^ (n / d - 1) =
            (d : ℚ) - (if 2 ∣ n / d then 2 * (d : ℚ) else 0) := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
        have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1) hd0
        by_cases hev : 2 ∣ n / d
        · rw [if_pos hev]
          obtain ⟨t, ht⟩ := hev
          have ht1 : 1 ≤ t := by omega
          have hpow : (-1 : ℚ) ^ (n / d - 1) = -1 := by
            rw [ht, show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_add, pow_mul]
            norm_num
          rw [hpow]; ring
        · rw [if_neg hev]
          have hmod : (n / d) % 2 = 1 := by omega
          have hpow : (-1 : ℚ) ^ (n / d - 1) = 1 := by
            have : n / d - 1 = 2 * ((n / d) / 2) := by omega
            rw [this, pow_mul]
            norm_num
          rw [hpow]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.mul_sum]
      simp [divisorPowerSum]
    rw [hsplit_par]
    have hfilt :
        (∑ d ∈ n.divisors.filter (fun d => 2 ∣ n / d), (d : ℚ)) =
          if n % 2 = 0 then divisorPowerSum 1 (n / 2) else 0 := by
      by_cases hev : n % 2 = 0
      · rw [if_pos hev, divisorPowerSum]
        have hset : n.divisors.filter (fun d => 2 ∣ n / d) = (n / 2).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          have hn2 : n / 2 ≠ 0 := by omega
          constructor
          · rintro ⟨⟨hdn, _⟩, ⟨t, ht⟩⟩
            refine ⟨⟨t, ?_⟩, hn2⟩
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
            have hn2t : n = 2 * (d * t) := by rw [← hmul, ht]; ring
            omega
          · rintro ⟨⟨t, ht⟩, _⟩
            have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
            have hdn : n = d * (2 * t) := by
              have : d * (2 * t) = 2 * (d * t) := by ring
              omega
            refine ⟨⟨⟨2 * t, hdn⟩, Nat.ne_of_gt hn⟩, ⟨t, ?_⟩⟩
            rw [hdn, Nat.mul_div_cancel_left _ hd0]
        rw [hset]
        simp
      · rw [if_neg hev]
        refine Finset.sum_eq_zero fun d hd => ?_
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        exfalso
        obtain ⟨t, ht⟩ := hd.2
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
        have hn2t : n = 2 * (d * t) := by rw [← hmul, ht]; ring
        omega
    rw [hfilt]
    split_ifs <;> first | omega | contradiction | ring_nf

lemma theta_hauptmodul : theta hauptmodul = hauptmodul * phiZero := by
  ext n
  have h1 : PowerSeries.coeff n (theta hauptmodul) =
      PowerSeries.coeff n (theta (partialProd n)) := by
    rw [coeff_theta, coeff_theta, coeff_partialProd_eq_hauptmodul n n le_rfl]
  rw [h1, theta_partialProd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_partialProd_eq_hauptmodul n p.1 (by omega),
    coeff_logDeriv_eq_phiZero n p.2 (by omega)]


lemma coeff_E2_0 : PowerSeries.coeff 0 eisensteinTwo = 1 := by simp [eisensteinTwo]
lemma coeff_E2_1 : PowerSeries.coeff 1 eisensteinTwo = -24 := by
  simp [eisensteinTwo, divisorPowerSum]
lemma coeff_E2_2 : PowerSeries.coeff 2 eisensteinTwo = -72 := by
  simp only [eisensteinTwo, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E4_0 : PowerSeries.coeff 0 eisensteinFour = 1 := by simp [eisensteinFour]
lemma coeff_E4_1 : PowerSeries.coeff 1 eisensteinFour = 240 := by
  simp [eisensteinFour, divisorPowerSum]
lemma coeff_E4_2 : PowerSeries.coeff 2 eisensteinFour = 2160 := by
  simp only [eisensteinFour, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E6_0 : PowerSeries.coeff 0 eisensteinSix = 1 := by simp [eisensteinSix]
lemma coeff_E6_1 : PowerSeries.coeff 1 eisensteinSix = -504 := by
  simp [eisensteinSix, divisorPowerSum]
lemma coeff_E6_2 : PowerSeries.coeff 2 eisensteinSix = -16632 := by
  simp only [eisensteinSix, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_E4_2_0 : PowerSeries.coeff 0 (exp2 eisensteinFour) = 1 := by
  rw [coeff_exp2]; simp [coeff_E4_0]
lemma coeff_E4_2_1 : PowerSeries.coeff 1 (exp2 eisensteinFour) = 0 := by
  rw [coeff_exp2]; simp
lemma coeff_E4_2_2 : PowerSeries.coeff 2 (exp2 eisensteinFour) = 240 := by
  rw [coeff_exp2]; simp [coeff_E4_1]

lemma coeff_E6_2_0 : PowerSeries.coeff 0 (exp2 eisensteinSix) = 1 := by
  rw [coeff_exp2]; simp [coeff_E6_0]
lemma coeff_E6_2_1 : PowerSeries.coeff 1 (exp2 eisensteinSix) = 0 := by
  rw [coeff_exp2]; simp
lemma coeff_E6_2_2 : PowerSeries.coeff 2 (exp2 eisensteinSix) = -504 := by
  rw [coeff_exp2]; simp [coeff_E6_1]

lemma coeff_phiZero_0 : PowerSeries.coeff 0 phiZero = 1 := by simp [phiZero]
lemma coeff_phiZero_1 : PowerSeries.coeff 1 phiZero = 24 := by
  simp [phiZero, divisorPowerSum]
lemma coeff_phiZero_2 : PowerSeries.coeff 2 phiZero = 24 := by
  simp only [phiZero, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte,
    divisorPowerSum]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  rw [hd]; norm_num

lemma coeff_hauptmodul_0 : PowerSeries.coeff 0 hauptmodul = 0 := by
  simp [hauptmodul]

lemma coeff_hauptmodul_1 : PowerSeries.coeff 1 hauptmodul = 1 := by
  simp only [hauptmodul, PowerSeries.coeff_mk, Finset.prod_range_one,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X]
  norm_num

lemma coeff_hauptmodul_2 : PowerSeries.coeff 2 hauptmodul = 24 := by
  have hp : PowerSeries.coeff 2 hauptmodul =
      PowerSeries.coeff 1 ((1 + (PowerSeries.X : QSeries)) ^ 24 *
        (1 + (PowerSeries.X : QSeries) ^ 2) ^ 24) := by
    simp only [hauptmodul, PowerSeries.coeff_mk, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, zero_add, show (1 + 1 : ℕ) = 2 from rfl, pow_one, PowerSeries.coeff_succ_X_mul]
  rw [hp, coeff_mul_one_add_X_pow_pow_of_lt _ 2 24 1 (by decide), PowerSeries.coeff_one_pow]
  simp only [map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
    PowerSeries.coeff_one, PowerSeries.coeff_one_X]
  norm_num

lemma constantCoeff_E2 : PowerSeries.constantCoeff eisensteinTwo = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_E2_0
lemma constantCoeff_phiZero : PowerSeries.constantCoeff phiZero = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_phiZero_0
lemma constantCoeff_hauptmodul : PowerSeries.constantCoeff hauptmodul = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_hauptmodul_0

noncomputable def Hser : QSeries := 1 + 64 * hauptmodul
noncomputable def errA : QSeries := Hser * eisensteinFour - phiZero ^ 2 * (1 + 256 * hauptmodul)
noncomputable def errB : QSeries := Hser * exp2 eisensteinFour - phiZero ^ 2 * (1 + 16 * hauptmodul)
noncomputable def errC : QSeries := Hser * eisensteinSix - phiZero ^ 3 * (1 - 512 * hauptmodul)
noncomputable def errG : QSeries := Hser * exp2 eisensteinSix - phiZero ^ 3 * (1 - 8 * hauptmodul)

lemma constantCoeff_Hser : PowerSeries.constantCoeff Hser = 1 := by
  simp [Hser, constantCoeff_hauptmodul]

lemma theta_Hser : theta Hser = 64 * hauptmodul * phiZero := by
  rw [Hser, theta_add, theta_one, zero_add, theta_ofNat_mul, theta_hauptmodul]
  ring

lemma ode_errA' :
    12 * Hser * theta errA =
      ((-2) * phiZero + 256 * phiZero * hauptmodul +
        4 * eisensteinTwo + 256 * eisensteinTwo * hauptmodul) * errA +
      (8 * phiZero + 2048 * phiZero * hauptmodul) * errB +
      (-4 - 256 * hauptmodul) * errC := by
  have hthA : theta errA =
      theta Hser * eisensteinFour + Hser * theta eisensteinFour -
        (2 * phiZero * theta phiZero * (1 + 256 * hauptmodul) +
          phiZero ^ 2 * (256 * theta hauptmodul)) := by
    rw [errA, theta_sub, theta_mul, theta_mul, theta_pow, theta_add, theta_one,
      theta_ofNat_mul]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have h1 := ode_E4
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hC : Hser * eisensteinSix = phiZero ^ 3 * (1 - 512 * hauptmodul) + errC := by simp [errC]
  have step1 : 12 * Hser * theta errA =
      12 * theta Hser * (Hser * eisensteinFour) +
      4 * Hser * (eisensteinTwo * (Hser * eisensteinFour) - Hser * eisensteinSix) -
      2 * phiZero * (1 + 256 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) -
      3072 * Hser * phiZero ^ 2 * theta hauptmodul := by
    linear_combination 12 * Hser * hthA + 4 * Hser ^ 2 * h1 -
      2 * Hser * phiZero * (1 + 256 * hauptmodul) * h2
  rw [step1, h4, h3, hA, hB, hC, Hser]
  ring

lemma ode_errB :
    12 * Hser * theta errB =
      (-2 * phiZero - 32 * phiZero * hauptmodul) * errA +
      (12 * phiZero + 1152 * phiZero * hauptmodul +
        4 * eisensteinTwo + 256 * eisensteinTwo * hauptmodul) * errB +
      (-8 - 512 * hauptmodul) * errG := by
  have hthB : theta errB =
      theta Hser * exp2 eisensteinFour + Hser * theta (exp2 eisensteinFour) -
        (2 * phiZero * theta phiZero * (1 + 16 * hauptmodul) +
          phiZero ^ 2 * (16 * theta hauptmodul)) := by
    rw [errB, theta_sub, theta_mul, theta_mul, theta_pow, theta_add, theta_one,
      theta_ofNat_mul]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have h1 := ode_E4_2
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hp : 2 * exp2 eisensteinTwo = phiZero + eisensteinTwo := by
    linear_combination -phiZero_eq
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hG : Hser * exp2 eisensteinSix = phiZero ^ 3 * (1 - 8 * hauptmodul) + errG := by simp [errG]
  have step1 : 12 * Hser * theta errB =
      12 * theta Hser * (Hser * exp2 eisensteinFour) +
      4 * Hser * ((2 * exp2 eisensteinTwo) * (Hser * exp2 eisensteinFour) -
        2 * (Hser * exp2 eisensteinSix)) -
      2 * phiZero * (1 + 16 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) -
      192 * Hser * phiZero ^ 2 * theta hauptmodul := by
    linear_combination 12 * Hser * hthB + 4 * Hser ^ 2 * h1 -
      2 * Hser * phiZero * (1 + 16 * hauptmodul) * h2
  rw [step1, h4, h3, hp, hA, hB, hG, Hser]
  ring

lemma ode_errC :
    12 * Hser * theta errC =
      (-15 * phiZero ^ 2 - 1536 * phiZero ^ 2 * hauptmodul) * errA +
      (12 * phiZero ^ 2 - 6144 * phiZero ^ 2 * hauptmodul) * errB +
      (768 * phiZero * hauptmodul + 6 * eisensteinTwo + 384 * eisensteinTwo * hauptmodul) * errC -
      6 * errA ^ 2 := by
  have hthC : theta errC =
      theta Hser * eisensteinSix + Hser * theta eisensteinSix -
        (3 * phiZero ^ 2 * theta phiZero * (1 - 512 * hauptmodul) -
          phiZero ^ 3 * (512 * theta hauptmodul)) := by
    rw [errC, theta_sub, theta_mul, theta_mul, theta_pow, theta_sub, theta_one,
      theta_ofNat_mul]
    simp only [show (3 : ℕ) - 1 = 2 by decide, Nat.cast_ofNat]
    ring
  have h1 := ode_E6
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hC : Hser * eisensteinSix = phiZero ^ 3 * (1 - 512 * hauptmodul) + errC := by simp [errC]
  have step1 : 12 * Hser * theta errC =
      12 * theta Hser * (Hser * eisensteinSix) +
      6 * (Hser * eisensteinTwo * (Hser * eisensteinSix) - (Hser * eisensteinFour) ^ 2) -
      3 * phiZero ^ 2 * (1 - 512 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) +
      6144 * Hser * phiZero ^ 3 * theta hauptmodul := by
    linear_combination 12 * Hser * hthC + 6 * Hser ^ 2 * h1 -
      3 * Hser * phiZero ^ 2 * (1 - 512 * hauptmodul) * h2
  rw [step1, h4, h3, hA, hB, hC, Hser]
  ring

lemma ode_errG :
    12 * Hser * theta errG =
      (-3 * phiZero ^ 2 + 24 * phiZero ^ 2 * hauptmodul) * errA +
      (-12 * phiZero ^ 2 - 480 * phiZero ^ 2 * hauptmodul) * errB +
      (6 * phiZero + 1152 * phiZero * hauptmodul +
        6 * eisensteinTwo + 384 * eisensteinTwo * hauptmodul) * errG -
      12 * errB ^ 2 := by
  have hthG : theta errG =
      theta Hser * exp2 eisensteinSix + Hser * theta (exp2 eisensteinSix) -
        (3 * phiZero ^ 2 * theta phiZero * (1 - 8 * hauptmodul) -
          phiZero ^ 3 * (8 * theta hauptmodul)) := by
    rw [errG, theta_sub, theta_mul, theta_mul, theta_pow, theta_sub, theta_one,
      theta_ofNat_mul]
    simp only [show (3 : ℕ) - 1 = 2 by decide, Nat.cast_ofNat]
    ring
  have h1 := ode_E6_2
  have h2 := ode_phiZero
  have h3 := theta_hauptmodul
  have h4 := theta_Hser
  have hp : 2 * exp2 eisensteinTwo = phiZero + eisensteinTwo := by
    linear_combination -phiZero_eq
  have hA : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) + errA := by simp [errA]
  have hB : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) + errB := by simp [errB]
  have hG : Hser * exp2 eisensteinSix = phiZero ^ 3 * (1 - 8 * hauptmodul) + errG := by simp [errG]
  have step1 : 12 * Hser * theta errG =
      12 * theta Hser * (Hser * exp2 eisensteinSix) +
      6 * (Hser * (2 * exp2 eisensteinTwo) * (Hser * exp2 eisensteinSix) -
        2 * (Hser * exp2 eisensteinFour) ^ 2) -
      3 * phiZero ^ 2 * (1 - 8 * hauptmodul) *
        (Hser * (phiZero ^ 2 + 2 * phiZero * eisensteinTwo) +
          Hser * eisensteinFour - 4 * (Hser * exp2 eisensteinFour)) +
      96 * Hser * phiZero ^ 3 * theta hauptmodul := by
    linear_combination 12 * Hser * hthG + 12 * Hser ^ 2 * h1 -
      3 * Hser * phiZero ^ 2 * (1 - 8 * hauptmodul) * h2
  rw [step1, h4, h3, hp, hA, hB, hG, Hser]
  ring

lemma coeff_mul_0 (f g : QSeries) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma coeff_mul_1 (f g : QSeries) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    Finset.sum_range_succ, Finset.sum_range_one]

lemma coeff_mul_2 (f g : QSeries) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma coeff_natCast_mul (k n : ℕ) (f : QSeries) :
    PowerSeries.coeff n ((k : QSeries) * f) = (k : ℚ) * PowerSeries.coeff n f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_natCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, PowerSeries.coeff_C_mul]

lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : QSeries) :
    PowerSeries.coeff n (OfNat.ofNat k * f) = OfNat.ofNat k * PowerSeries.coeff n f := by
  rw [ofNat_eq_C k, PowerSeries.coeff_C_mul]

lemma coeff_intCast_mul (k : ℤ) (n : ℕ) (f : QSeries) :
    PowerSeries.coeff n ((k : QSeries) * f) = (k : ℚ) * PowerSeries.coeff n f := by
  have hk : (k : QSeries) = PowerSeries.C (k : ℚ) := (map_intCast (PowerSeries.C : ℚ →+* QSeries) k).symm
  rw [hk, PowerSeries.coeff_C_mul]

lemma coeff_err_012 :
    (PowerSeries.coeff 0 errA = 0 ∧ PowerSeries.coeff 0 errB = 0 ∧
     PowerSeries.coeff 0 errC = 0 ∧ PowerSeries.coeff 0 errG = 0) ∧
    (PowerSeries.coeff 1 errA = 0 ∧ PowerSeries.coeff 1 errB = 0 ∧
     PowerSeries.coeff 1 errC = 0 ∧ PowerSeries.coeff 1 errG = 0) ∧
    (PowerSeries.coeff 2 errA = 0 ∧ PowerSeries.coeff 2 errB = 0 ∧
     PowerSeries.coeff 2 errC = 0 ∧ PowerSeries.coeff 2 errG = 0) := by
  have hH0 : PowerSeries.coeff 0 Hser = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_Hser
  have hH1 : PowerSeries.coeff 1 Hser = 64 := by
    simp [Hser, coeff_ofNat_mul 64, coeff_hauptmodul_1]
  have hH2 : PowerSeries.coeff 2 Hser = 1536 := by
    simp [Hser, coeff_ofNat_mul 64, coeff_hauptmodul_2]; norm_num
  have hp2_0 : PowerSeries.coeff 0 (phiZero ^ 2) = 1 := by
    rw [sq, coeff_mul_0, coeff_phiZero_0]; norm_num
  have hp2_1 : PowerSeries.coeff 1 (phiZero ^ 2) = 48 := by
    rw [sq, coeff_mul_1, coeff_phiZero_0, coeff_phiZero_1]; norm_num
  have hp2_2 : PowerSeries.coeff 2 (phiZero ^ 2) = 624 := by
    rw [sq, coeff_mul_2, coeff_phiZero_0, coeff_phiZero_1, coeff_phiZero_2]; norm_num
  have hp3_0 : PowerSeries.coeff 0 (phiZero ^ 3) = 1 := by
    rw [pow_succ, coeff_mul_0, hp2_0, coeff_phiZero_0]; norm_num
  have hp3_1 : PowerSeries.coeff 1 (phiZero ^ 3) = 72 := by
    rw [pow_succ, coeff_mul_1, hp2_0, hp2_1, coeff_phiZero_0, coeff_phiZero_1]; norm_num
  have hp3_2 : PowerSeries.coeff 2 (phiZero ^ 3) = 1800 := by
    rw [pow_succ, coeff_mul_2, hp2_0, hp2_1, hp2_2, coeff_phiZero_0, coeff_phiZero_1,
      coeff_phiZero_2]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [errA, errB, errC, errG, map_sub, map_add, coeff_mul_0, coeff_mul_1, coeff_mul_2,
      coeff_ofNat_mul 256, coeff_ofNat_mul 16, coeff_ofNat_mul 512,
      coeff_ofNat_mul 8, PowerSeries.coeff_one, hH0, hH1, hH2, hp2_0, hp2_1, hp2_2,
      hp3_0, hp3_1, hp3_2, coeff_E4_0, coeff_E4_1, coeff_E4_2,
      coeff_E4_2_0, coeff_E4_2_1, coeff_E4_2_2,
      coeff_E6_0, coeff_E6_1, coeff_E6_2,
      coeff_E6_2_0, coeff_E6_2_1, coeff_E6_2_2,
      coeff_hauptmodul_0, coeff_hauptmodul_1, coeff_hauptmodul_2]
    norm_num

lemma coeff_err_zero_all :
    ∀ n : ℕ,
      PowerSeries.coeff n errA = 0 ∧
      PowerSeries.coeff n errB = 0 ∧
      PowerSeries.coeff n errC = 0 ∧
      PowerSeries.coeff n errG = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | m
    · exact coeff_err_012.1
    · exact coeff_err_012.2.1
    · exact coeff_err_012.2.2
    · set n := m + 3 with hn_def
      have hn3 : (3 : ℚ) ≤ (n : ℚ) := by
        rw [hn_def]; push_cast; linarith
      have hn0 : 0 < n := by omega
      have hA_lt : ∀ k < n, PowerSeries.coeff k errA = 0 := fun k hk => (ih k hk).1
      have hB_lt : ∀ k < n, PowerSeries.coeff k errB = 0 := fun k hk => (ih k hk).2.1
      have hC_lt : ∀ k < n, PowerSeries.coeff k errC = 0 := fun k hk => (ih k hk).2.2.1
      have hG_lt : ∀ k < n, PowerSeries.coeff k errG = 0 := fun k hk => (ih k hk).2.2.2
      set a := PowerSeries.coeff n errA
      set b := PowerSeries.coeff n errB
      set c := PowerSeries.coeff n errC
      set g := PowerSeries.coeff n errG
      have hcc_common :
          PowerSeries.constantCoeff phiZero = 1 ∧
          PowerSeries.constantCoeff eisensteinTwo = 1 ∧
          PowerSeries.constantCoeff hauptmodul = 0 ∧
          PowerSeries.constantCoeff Hser = 1 :=
        ⟨constantCoeff_phiZero, constantCoeff_E2, constantCoeff_hauptmodul, constantCoeff_Hser⟩
      have eqA : 12 * (n : ℚ) * a = 2 * a + 8 * b - 4 * c := by
        have h := congrArg (PowerSeries.coeff n) ode_errA'
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul, coeff_theta_mul_of_lt_zero _ _ n hA_lt,
          map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hC_lt] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqB : 12 * (n : ℚ) * b = -2 * a + 16 * b - 8 * g := by
        have h := congrArg (PowerSeries.coeff n) ode_errB
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul, coeff_theta_mul_of_lt_zero _ _ n hB_lt,
          map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hG_lt] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqC : 12 * (n : ℚ) * c = -15 * a + 12 * b + 6 * c := by
        have herrA2 : PowerSeries.coeff n (errA ^ 2) = 0 := by
          rw [sq]; exact coeff_mul_eq_zero_of_lt_zero _ _ n hn0 hA_lt hA_lt
        have h := congrArg (PowerSeries.coeff n) ode_errC
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul 12, coeff_theta_mul_of_lt_zero _ _ n hC_lt,
          map_sub, map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hC_lt,
          coeff_ofNat_mul 6, herrA2] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have eqG : 12 * (n : ℚ) * g = -3 * a - 12 * b + 12 * g := by
        have herrB2 : PowerSeries.coeff n (errB ^ 2) = 0 := by
          rw [sq]; exact coeff_mul_eq_zero_of_lt_zero _ _ n hn0 hB_lt hB_lt
        have h := congrArg (PowerSeries.coeff n) ode_errG
        rw [mul_assoc (12 : QSeries), coeff_ofNat_mul 12, coeff_theta_mul_of_lt_zero _ _ n hG_lt,
          map_sub, map_add, map_add,
          coeff_mul_of_lt_zero _ _ n hA_lt,
          coeff_mul_of_lt_zero _ _ n hB_lt,
          coeff_mul_of_lt_zero _ _ n hG_lt,
          coeff_ofNat_mul 12, herrB2] at h
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
          hcc_common.1, hcc_common.2.1, hcc_common.2.2.1, hcc_common.2.2.2] at h
        linarith
      have hrel1 : ((n : ℚ) - 2) * (a + (6 * (n : ℚ) - 2) * b) = 0 := by
        linear_combination ((n : ℚ) - 1) * (eqB / 2) - eqG / 3
      have ha_eq : a = -(6 * (n : ℚ) - 2) * b := by
        have hn2 : (n : ℚ) - 2 ≠ 0 := by linarith
        have h0 := (mul_eq_zero.mp hrel1).resolve_left hn2
        linarith
      have hrel2 : 72 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) * b = 0 := by
        linear_combination -(2 * (n : ℚ) - 1) * (eqA / 2) + eqC / 3 +
          (12 * (n : ℚ) ^ 2 - 8 * (n : ℚ) - 4) * ha_eq
      have hnz : 72 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) ≠ 0 := by
        have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
        positivity
      have hb0 : b = 0 := (mul_eq_zero.mp hrel2).resolve_left hnz
      have ha0 : a = 0 := by rw [ha_eq, hb0, mul_zero]
      have hc0 : c = 0 := by rw [ha0, hb0] at eqA; linarith
      have hg0 : g = 0 := by rw [ha0, hb0] at eqB; linarith
      exact ⟨ha0, hb0, hc0, hg0⟩

lemma E4_alg : Hser * eisensteinFour = phiZero ^ 2 * (1 + 256 * hauptmodul) := by
  have h : errA = 0 := by ext n; exact (coeff_err_zero_all n).1
  exact sub_eq_zero.mp h

lemma E4_2_alg : Hser * exp2 eisensteinFour = phiZero ^ 2 * (1 + 16 * hauptmodul) := by
  have h : errB = 0 := by ext n; exact (coeff_err_zero_all n).2.1
  exact sub_eq_zero.mp h

noncomputable def wSer : QSeries := hauptmodul * Hser⁻¹

lemma Hser_mul_inv : Hser * Hser⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel Hser (by rw [constantCoeff_Hser]; norm_num)

lemma Hser_mul_wSer : Hser * wSer = hauptmodul := by
  rw [wSer]
  calc Hser * (hauptmodul * Hser⁻¹) = hauptmodul * (Hser * Hser⁻¹) := by ring
    _ = hauptmodul := by rw [Hser_mul_inv, mul_one]

lemma one_sub_64_wSer : 1 - 64 * wSer = Hser⁻¹ := by
  have hcc : PowerSeries.constantCoeff Hser ≠ 0 := by rw [constantCoeff_Hser]; norm_num
  rw [PowerSeries.eq_inv_iff_mul_eq_one hcc]
  calc (1 - 64 * wSer) * Hser = Hser - 64 * (Hser * wSer) := by ring
    _ = (1 + 64 * hauptmodul) - 64 * hauptmodul := by rw [Hser_mul_wSer, Hser]
    _ = 1 := by ring

lemma constantCoeff_wSer : PowerSeries.constantCoeff wSer = 0 := by
  rw [wSer, map_mul, constantCoeff_hauptmodul, zero_mul]

lemma hasSubst_wSer : PowerSeries.HasSubst wSer :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_wSer

lemma E4_in_wSer : eisensteinFour = phiZero ^ 2 * (1 + 192 * wSer) := by
  have h1 := E4_alg
  have h2 : Hser * eisensteinFour * Hser⁻¹ = phiZero ^ 2 * (1 + 256 * hauptmodul) * Hser⁻¹ :=
    congrArg (· * Hser⁻¹) h1
  have hL : Hser * eisensteinFour * Hser⁻¹ = eisensteinFour := by
    calc Hser * eisensteinFour * Hser⁻¹ = eisensteinFour * (Hser * Hser⁻¹) := by ring
      _ = eisensteinFour := by rw [Hser_mul_inv, mul_one]
  have hR : (1 + 256 * hauptmodul) * Hser⁻¹ = 1 + 192 * wSer := by
    have hsplit : (1 + 256 * hauptmodul) * Hser⁻¹ = Hser⁻¹ + 256 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  rw [hL, mul_assoc, hR] at h2
  exact h2

lemma E4_2_in_wSer : exp2 eisensteinFour = phiZero ^ 2 * (1 - 48 * wSer) := by
  have h1 := E4_2_alg
  have h2 : Hser * exp2 eisensteinFour * Hser⁻¹ = phiZero ^ 2 * (1 + 16 * hauptmodul) * Hser⁻¹ :=
    congrArg (· * Hser⁻¹) h1
  have hL : Hser * exp2 eisensteinFour * Hser⁻¹ = exp2 eisensteinFour := by
    calc Hser * exp2 eisensteinFour * Hser⁻¹ = exp2 eisensteinFour * (Hser * Hser⁻¹) := by ring
      _ = exp2 eisensteinFour := by rw [Hser_mul_inv, mul_one]
  have hR : (1 + 16 * hauptmodul) * Hser⁻¹ = 1 - 48 * wSer := by
    have hsplit : (1 + 16 * hauptmodul) * Hser⁻¹ = Hser⁻¹ + 16 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  rw [hL, mul_assoc, hR] at h2
  exact h2

lemma theta_wSer : theta wSer = wSer * (1 - 64 * wSer) * phiZero := by
  rw [wSer, theta_mul, theta_inv, theta_hauptmodul, theta_Hser]
  calc hauptmodul * phiZero * Hser⁻¹ +
      hauptmodul * (-(Hser⁻¹) ^ 2 * (64 * hauptmodul * phiZero))
      = (hauptmodul * Hser⁻¹) * (1 - 64 * (hauptmodul * Hser⁻¹)) * phiZero := by ring
    _ = wSer * (1 - 64 * wSer) * phiZero := rfl

lemma eq_of_C_mul_eq (c : ℚ) (hc : c ≠ 0) {f g : QSeries}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

lemma candidateFour_eq : candidateFour = theta wSer * phiZero := by
  rw [candidateFour, theta_wSer]
  have h3H : PowerSeries.constantCoeff (3 * Hser) ≠ 0 := by
    rw [map_mul, map_ofNat, constantCoeff_Hser]; norm_num
  have h3H_inv : (3 * Hser)⁻¹ = PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one h3H]
    have h3c : (3 : QSeries) = PowerSeries.C (3 : ℚ) := ofNat_eq_C 3
    calc PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹ * (3 * Hser)
        = PowerSeries.C ((3 : ℚ)⁻¹ * 3) * (Hser * Hser⁻¹) := by rw [h3c, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), map_one, Hser_mul_inv, mul_one]
  have h4 : 4 * phiZero ^ 2 - eisensteinFour = 3 * phiZero ^ 2 * (1 - 64 * wSer) := by
    rw [E4_in_wSer]; ring
  change hauptmodul * (4 * phiZero ^ 2 - eisensteinFour) * (3 * Hser)⁻¹ =
    wSer * (1 - 64 * wSer) * phiZero * phiZero
  rw [h4, h3H_inv]
  have h3c : (3 : QSeries) = PowerSeries.C (3 : ℚ) := ofNat_eq_C 3
  calc hauptmodul * (3 * phiZero ^ 2 * (1 - 64 * wSer)) * (PowerSeries.C (3 : ℚ)⁻¹ * Hser⁻¹)
      = (PowerSeries.C ((3 : ℚ) * (3 : ℚ)⁻¹)) * (hauptmodul * Hser⁻¹) * (1 - 64 * wSer) *
          phiZero * phiZero := by rw [map_mul, ← h3c]; ring
    _ = wSer * (1 - 64 * wSer) * phiZero * phiZero := by
          rw [mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), map_one, one_mul]; rfl

lemma six_theta_phiZero :
    6 * theta phiZero = phiZero * (eisensteinTwo - phiZero * (1 - 192 * wSer)) := by
  have h1 := ode_phiZero
  rw [E4_2_in_wSer, E4_in_wSer] at h1
  apply eq_of_C_mul_eq 2 (by norm_num)
  rw [← ofNat_eq_C 2]
  linear_combination h1

lemma phiZero_second_ode :
    2 * phiZero * theta (theta phiZero) - 3 * (theta phiZero) ^ 2 =
      48 * wSer * (1 - 64 * wSer) * phiZero ^ 4 := by
  have h1 := six_theta_phiZero
  have hth : theta (6 * theta phiZero) =
      theta (phiZero * (eisensteinTwo - phiZero * (1 - 192 * wSer))) :=
    congrArg theta h1
  rw [theta_ofNat_mul, theta_mul, theta_sub, theta_mul, theta_sub, theta_one,
    theta_ofNat_mul] at hth
  have hE2 := ode_E2
  rw [E4_in_wSer] at hE2
  have hw := theta_wSer
  have h72 : 72 * phiZero * theta (theta phiZero) =
      108 * (theta phiZero) ^ 2 + 1728 * wSer * (1 - 64 * wSer) * phiZero ^ 4 := by
    linear_combination 12 * phiZero * hth + phiZero ^ 2 * hE2 +
      2304 * phiZero ^ 3 * hw +
      (18 * theta phiZero + phiZero * eisensteinTwo + phiZero ^ 2 * (1 - 192 * wSer)) * (-h1)
  apply eq_of_C_mul_eq 36 (by norm_num)
  rw [← ofNat_eq_C 36]
  linear_combination h72


def uCoeff (m : ℕ) : ℕ :=
  (4 * m).choose (2 * m) * (2 * m).choose m

lemma uCoeff_zero : uCoeff 0 = 1 := by simp [uCoeff]

lemma uCoeff_succ (m : ℕ) :
    (m + 1) ^ 2 * uCoeff (m + 1) = 4 * (4 * m + 1) * (4 * m + 3) * uCoeff m := by
  have h1 : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ m
  have h2 : (2 * m + 1) * (2 * (2 * m + 1)).choose (2 * m + 1) =
      2 * (4 * m + 1) * (4 * m).choose (2 * m) := by
    have := Nat.succ_mul_centralBinom_succ (2 * m)
    simp only [Nat.centralBinom_eq_two_mul_choose] at this
    rw [show 2 * (2 * m) = 4 * m by ring] at this
    exact this
  have h3 : (2 * m + 2) * (2 * (2 * m + 2)).choose (2 * m + 2) =
      2 * (4 * m + 3) * (2 * (2 * m + 1)).choose (2 * m + 1) := by
    have := Nat.succ_mul_centralBinom_succ (2 * m + 1)
    simp only [Nat.centralBinom_eq_two_mul_choose] at this
    convert this using 2; ring
  have h23 : (2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1)) =
      4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m) := by
    have h4m : 2 * (2 * m + 2) = 4 * (m + 1) := by ring
    have h2m : 2 * m + 2 = 2 * (m + 1) := by ring
    calc (2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1))
        = (2 * m + 1) * ((2 * m + 2) * (2 * (2 * m + 2)).choose (2 * m + 2)) := by
          rw [h4m, ← h2m]; ring
      _ = (2 * m + 1) * (2 * (4 * m + 3) * (2 * (2 * m + 1)).choose (2 * m + 1)) := by rw [h3]
      _ = 2 * (4 * m + 3) * ((2 * m + 1) * (2 * (2 * m + 1)).choose (2 * m + 1)) := by ring
      _ = 2 * (4 * m + 3) * (2 * (4 * m + 1) * (4 * m).choose (2 * m)) := by rw [h2]
      _ = 4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m) := by ring
  have hmul : 2 * (2 * m + 1) * ((m + 1) ^ 2 * uCoeff (m + 1)) =
      2 * (2 * m + 1) * (4 * (4 * m + 1) * (4 * m + 3) * uCoeff m) := by
    calc 2 * (2 * m + 1) * ((m + 1) ^ 2 * uCoeff (m + 1))
        = ((2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1))) *
            ((m + 1) * (2 * (m + 1)).choose (m + 1)) := by
          simp only [uCoeff]; ring
      _ = (4 * (4 * m + 1) * (4 * m + 3) * (4 * m).choose (2 * m)) *
            (2 * (2 * m + 1) * (2 * m).choose m) := by rw [h23, h1]
      _ = 2 * (2 * m + 1) * (4 * (4 * m + 1) * (4 * m + 3) * uCoeff m) := by
          simp only [uCoeff]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (2 * m + 1)) hmul

noncomputable def Fser : QSeries :=
  PowerSeries.mk fun m => (uCoeff m : ℚ)

lemma constantCoeff_Fser : PowerSeries.constantCoeff Fser = 1 := by
  simp [Fser, uCoeff_zero]

lemma Fser_ode :
    (PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) *
        PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) +
      (1 - 128 * (PowerSeries.X : QSeries)) * PowerSeries.derivative ℚ Fser -
      12 * Fser = 0 := by
  ext m
  have hexp :
      (PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) *
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) +
        (1 - 128 * (PowerSeries.X : QSeries)) * PowerSeries.derivative ℚ Fser -
        12 * Fser =
      (PowerSeries.X : QSeries) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser) -
        64 * ((PowerSeries.X : QSeries) ^ 2 *
          PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) +
        PowerSeries.derivative ℚ Fser -
        128 * ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ Fser) -
        12 * Fser := by ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_ofNat_mul 64, coeff_ofNat_mul 128, coeff_ofNat_mul 12, map_zero]
  have hcF : PowerSeries.coeff m Fser = (uCoeff m : ℚ) := by simp [Fser]
  have hcF1 : PowerSeries.coeff m (PowerSeries.derivative ℚ Fser) =
      (uCoeff (m + 1) : ℚ) * ((m : ℚ) + 1) := by
    rw [PowerSeries.coeff_derivative]; simp [Fser]
  have hcXF1 : PowerSeries.coeff m ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ Fser) =
      (m : ℚ) * (uCoeff m : ℚ) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  have hcXF2 :
      PowerSeries.coeff m
        ((PowerSeries.X : QSeries) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) =
      (m : ℚ) * ((m : ℚ) + 1) * (uCoeff (m + 1) : ℚ) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  have hcX2F2 :
      PowerSeries.coeff m
        ((PowerSeries.X : QSeries) ^ 2 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ Fser)) =
      (m : ℚ) * ((m : ℚ) - 1) * (uCoeff m : ℚ) := by
    rcases m with _ | _ | r
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
    · rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
        show r + 2 - 2 = r by omega,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [Fser, PowerSeries.coeff_mk]
      push_cast; ring
  rw [hcF, hcF1, hcXF1, hcXF2, hcX2F2]
  have hrec : (((m + 1 : ℕ) : ℚ) ^ 2) * (uCoeff (m + 1) : ℚ) =
      4 * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * (uCoeff m : ℚ) := by
    exact_mod_cast uCoeff_succ m
  push_cast at hrec
  linarith

noncomputable def Gser : QSeries := Fser.subst wSer

lemma constantCoeff_Gser : PowerSeries.constantCoeff Gser = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gser,
    PowerSeries.coeff_subst' hasSubst_wSer, finsum_eq_single _ 0]
  · simp [Fser, uCoeff_zero]
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_wSer,
      zero_pow hd, smul_zero]

lemma Gser_second_ode :
    phiZero * theta (theta Gser) - theta phiZero * theta Gser =
      12 * wSer * (1 - 64 * wSer) * phiZero ^ 3 * Gser := by
  set F1 : QSeries := PowerSeries.derivative ℚ Fser
  set F2 : QSeries := PowerSeries.derivative ℚ F1
  have hG1 : theta Gser = F1.subst wSer * (wSer * (1 - 64 * wSer) * phiZero) := by
    rw [Gser, theta_subst hasSubst_wSer, theta_wSer]
  have hG2 : theta (theta Gser) =
      (F2.subst wSer * (wSer * (1 - 64 * wSer) * phiZero)) *
        (wSer * (1 - 64 * wSer) * phiZero) +
      F1.subst wSer *
        ((1 - 128 * wSer) * (wSer * (1 - 64 * wSer) * phiZero) * phiZero +
          wSer * (1 - 64 * wSer) * theta phiZero) := by
    rw [hG1, theta_mul, theta_subst hasSubst_wSer, theta_wSer]
    have hmid : theta (wSer * (1 - 64 * wSer) * phiZero) =
        (1 - 128 * wSer) * (wSer * (1 - 64 * wSer) * phiZero) * phiZero +
          wSer * (1 - 64 * wSer) * theta phiZero := by
      rw [theta_mul, theta_mul, theta_sub, theta_one, theta_ofNat_mul, theta_wSer]
      ring
    rw [hmid]
  have hFode :
      wSer * (1 - 64 * wSer) * F2.subst wSer + (1 - 128 * wSer) * F1.subst wSer =
        12 * Gser := by
    have h0 := congrArg (PowerSeries.subst wSer) Fser_ode
    have hhs := hasSubst_wSer
    have hsub : PowerSeries.subst wSer
        ((PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries)) * F2 +
          (1 - 128 * (PowerSeries.X : QSeries)) * F1 - 12 * Fser) =
        wSer * (1 - 64 * wSer) * F2.subst wSer + (1 - 128 * wSer) * F1.subst wSer -
          12 * Gser := by
      have h12 : (12 : QSeries) = PowerSeries.C (12 : ℚ) := ofNat_eq_C 12
      have h64 : (64 : QSeries) = PowerSeries.C (64 : ℚ) := ofNat_eq_C 64
      have h128 : (128 : QSeries) = PowerSeries.C (128 : ℚ) := ofNat_eq_C 128
      have h1 : (1 : QSeries) = PowerSeries.C (1 : ℚ) := (map_one (PowerSeries.C : ℚ →+* QSeries)).symm
      rw [PowerSeries.subst_sub hhs, PowerSeries.subst_add hhs,
        PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
        PowerSeries.subst_sub hhs, PowerSeries.subst_sub hhs,
        PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
        PowerSeries.subst_X hhs, h1, h64, h128, h12,
        PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_C]
      rfl
    have hzero : PowerSeries.subst wSer (0 : QSeries) = 0 := by
      rw [← map_zero PowerSeries.C, PowerSeries.subst_C]
      simp
    rw [hsub, hzero] at h0
    exact sub_eq_zero.mp h0
  linear_combination phiZero * hG2 - theta phiZero * hG1 +
    wSer * (1 - 64 * wSer) * phiZero ^ 3 * hFode

lemma zero_of_first_order_ode (Y : QSeries) (a b : ℕ) (ha : 0 < a)
    (h0 : PowerSeries.coeff 0 Y = 0)
    (hode : (a : QSeries) * phiZero * theta Y = (b : QSeries) * theta phiZero * Y) : Y = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hlt : ∀ k < m + 1, PowerSeries.coeff k Y = 0 := ih
      have h := congrArg (PowerSeries.coeff (m + 1)) hode
      rw [mul_assoc (a : QSeries), mul_assoc (b : QSeries), coeff_natCast_mul, coeff_natCast_mul,
        coeff_theta_mul_of_lt_zero phiZero Y (m + 1) hlt,
        constantCoeff_phiZero,
        coeff_mul_of_lt_zero (theta phiZero) Y (m + 1) hlt, constantCoeff_theta] at h
      have hnz : (a : ℚ) * ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hprod : (a : ℚ) * ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) Y = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod).resolve_left hnz

lemma wronskian_eq_zero : 2 * phiZero * theta Gser - Gser * theta phiZero = 0 := by
  set W : QSeries := 2 * phiZero * theta Gser - Gser * theta phiZero
  have hW0 : PowerSeries.coeff 0 W = 0 := by
    dsimp only [W]
    rw [map_sub, mul_assoc (2 : QSeries), coeff_ofNat_mul 2, coeff_mul_0, coeff_mul_0,
      coeff_theta, coeff_theta]
    ring
  have hthW : theta W =
      2 * (phiZero * theta (theta Gser) - theta phiZero * theta Gser) +
        3 * theta phiZero * theta Gser - Gser * theta (theta phiZero) := by
    dsimp only [W]
    rw [theta_sub, mul_assoc (2 : QSeries), theta_ofNat_mul 2, theta_mul, theta_mul]
    ring
  have hW_ode : (2 : QSeries) * phiZero * theta W = (3 : QSeries) * theta phiZero * W := by
    have h1 := Gser_second_ode
    have h2 := phiZero_second_ode
    change (2 : QSeries) * phiZero * theta W =
      (3 : QSeries) * theta phiZero * (2 * phiZero * theta Gser - Gser * theta phiZero)
    linear_combination 2 * phiZero * hthW + 4 * phiZero * h1 - Gser * h2
  exact zero_of_first_order_ode W 2 3 (by decide) hW0 hW_ode

lemma Gser_sq_eq_phiZero : Gser ^ 2 = phiZero := by
  set Y : QSeries := Gser ^ 2 - phiZero
  have hY0 : PowerSeries.coeff 0 Y = 0 := by
    dsimp only [Y]
    rw [map_sub, sq, coeff_mul_0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Gser, constantCoeff_phiZero]
    norm_num
  have hthY : theta Y = 2 * Gser * theta Gser - theta phiZero := by
    simp only [Y, theta_sub, theta_pow]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
  have hY_ode : (1 : QSeries) * phiZero * theta Y = (1 : QSeries) * theta phiZero * Y := by
    have hW := wronskian_eq_zero
    change (1 : QSeries) * phiZero * theta Y = (1 : QSeries) * theta phiZero * (Gser ^ 2 - phiZero)
    linear_combination phiZero * hthY + Gser * hW
  exact sub_eq_zero.mp (zero_of_first_order_ode Y 1 1 one_pos hY0 hY_ode)


noncomputable def hauptmodulInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    ((PowerSeries.X : PowerSeries ℤ) *
      ∏ m ∈ Finset.range n, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ 24)

lemma map_hauptmodulInt :
    hauptmodulInt.map (Int.castRingHom ℚ) = hauptmodul := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [hauptmodulInt, hauptmodul, PowerSeries.coeff_mk]
  rw [← PowerSeries.coeff_map (Int.castRingHom ℚ)]
  congr 1
  simp only [map_mul, PowerSeries.map_X, map_prod, map_pow, map_add, map_one]

lemma constantCoeff_hauptmodulInt : PowerSeries.constantCoeff hauptmodulInt = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [hauptmodulInt]

noncomputable def HserInt : PowerSeries ℤ := 1 + 64 * hauptmodulInt

lemma constantCoeff_HserInt : PowerSeries.constantCoeff HserInt = (1 : ℤˣ) := by
  simp [HserInt, constantCoeff_hauptmodulInt]

lemma map_HserInt : HserInt.map (Int.castRingHom ℚ) = Hser := by
  simp only [HserInt, Hser, map_add, map_one, map_mul, map_ofNat, map_hauptmodulInt]

noncomputable def wSerInt : PowerSeries ℤ :=
  hauptmodulInt * PowerSeries.invOfUnit HserInt (1 : ℤˣ)

lemma map_wSerInt : wSerInt.map (Int.castRingHom ℚ) = wSer := by
  have hmul : HserInt * PowerSeries.invOfUnit HserInt (1 : ℤˣ) = 1 :=
    PowerSeries.mul_invOfUnit HserInt (1 : ℤˣ) constantCoeff_HserInt
  have hmap_mul := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hmul
  rw [map_mul, map_one, map_HserInt] at hmap_mul
  have hinv : (PowerSeries.invOfUnit HserInt (1 : ℤˣ)).map (Int.castRingHom ℚ) = Hser⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_Hser]; norm_num), mul_comm]
    exact hmap_mul
  rw [wSerInt, map_mul, map_hauptmodulInt, hinv, wSer]

lemma constantCoeff_wSerInt : PowerSeries.constantCoeff wSerInt = 0 := by
  rw [wSerInt, map_mul, constantCoeff_hauptmodulInt, zero_mul]

lemma hasSubst_wSerInt : PowerSeries.HasSubst wSerInt :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_wSerInt



lemma E6_alg : Hser * eisensteinSix = phiZero ^ 3 * (1 - 512 * hauptmodul) := by
  have h : errC = 0 := by ext n; exact (coeff_err_zero_all n).2.2.1
  exact sub_eq_zero.mp h

lemma E6_in_wSer : eisensteinSix = phiZero ^ 3 * (1 - 576 * wSer) := by
  have h1 := E6_alg
  have h2 : Hser * eisensteinSix * Hser⁻¹ = phiZero ^ 3 * (1 - 512 * hauptmodul) * Hser⁻¹ :=
    congrArg (· * Hser⁻¹) h1
  have hL : Hser * eisensteinSix * Hser⁻¹ = eisensteinSix := by
    calc Hser * eisensteinSix * Hser⁻¹ = eisensteinSix * (Hser * Hser⁻¹) := by ring
      _ = eisensteinSix := by rw [Hser_mul_inv, mul_one]
  have hR : (1 - 512 * hauptmodul) * Hser⁻¹ = 1 - 576 * wSer := by
    have hsplit : (1 - 512 * hauptmodul) * Hser⁻¹ = Hser⁻¹ - 512 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  rw [hL, mul_assoc, hR] at h2
  exact h2

lemma candidateSixB_eq :
    candidateSixB = wSer * (1 - 64 * wSer) * (1 - 128 * wSer) * phiZero ^ 3 := by
  rw [candidateSixB]
  have h9H2 : PowerSeries.constantCoeff (9 * Hser ^ 2) ≠ 0 := by
    rw [map_mul, map_ofNat, map_pow, constantCoeff_Hser]; norm_num
  have h9H2_inv : (9 * Hser ^ 2)⁻¹ = PowerSeries.C (9 : ℚ)⁻¹ * (Hser⁻¹) ^ 2 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one h9H2]
    have h9c : (9 : QSeries) = PowerSeries.C (9 : ℚ) := ofNat_eq_C 9
    calc PowerSeries.C (9 : ℚ)⁻¹ * (Hser⁻¹) ^ 2 * (9 * Hser ^ 2)
        = PowerSeries.C ((9 : ℚ)⁻¹ * 9) * (Hser * Hser⁻¹) ^ 2 := by rw [h9c, map_mul]; ring
      _ = 1 := by
          rw [inv_mul_cancel₀ (by norm_num : (9 : ℚ) ≠ 0), map_one, Hser_mul_inv, one_pow, mul_one]
  have h8 : 8 * phiZero ^ 3 + eisensteinSix = 9 * phiZero ^ 3 * (1 - 64 * wSer) := by
    rw [E6_in_wSer]; ring
  have h1m : (1 - 64 * hauptmodul) * Hser⁻¹ = 1 - 128 * wSer := by
    have hsplit : (1 - 64 * hauptmodul) * Hser⁻¹ = Hser⁻¹ - 64 * wSer := by
      rw [wSer]; ring
    rw [hsplit, ← one_sub_64_wSer]; ring
  change hauptmodul * (1 - 64 * hauptmodul) * (8 * phiZero ^ 3 + eisensteinSix) * (9 * Hser ^ 2)⁻¹ =
    wSer * (1 - 64 * wSer) * (1 - 128 * wSer) * phiZero ^ 3
  rw [h8, h9H2_inv]
  have h9c : (9 : QSeries) = PowerSeries.C (9 : ℚ) := ofNat_eq_C 9
  calc hauptmodul * (1 - 64 * hauptmodul) * (9 * phiZero ^ 3 * (1 - 64 * wSer)) *
        (PowerSeries.C (9 : ℚ)⁻¹ * (Hser⁻¹) ^ 2)
      = PowerSeries.C ((9 : ℚ) * (9 : ℚ)⁻¹) * (hauptmodul * Hser⁻¹) *
          ((1 - 64 * hauptmodul) * Hser⁻¹) * (1 - 64 * wSer) * phiZero ^ 3 := by
        rw [map_mul, ← h9c]; ring
    _ = wSer * (1 - 64 * wSer) * (1 - 128 * wSer) * phiZero ^ 3 := by
        rw [mul_inv_cancel₀ (by norm_num : (9 : ℚ) ≠ 0), map_one, one_mul, h1m]
        change wSer * (1 - 128 * wSer) * (1 - 64 * wSer) * phiZero ^ 3 = _
        ring

noncomputable abbrev Dser (f : QSeries) : QSeries := PowerSeries.derivative ℚ f

lemma Dser_add (f g : QSeries) : Dser (f + g) = Dser f + Dser g := map_add _ _ _
lemma Dser_sub (f g : QSeries) : Dser (f - g) = Dser f - Dser g := map_sub _ _ _
lemma Dser_neg (f : QSeries) : Dser (-f) = -Dser f := map_neg _ _
lemma Dser_one : Dser 1 = 0 := PowerSeries.derivative_one
lemma Dser_X : Dser (PowerSeries.X : QSeries) = 1 := PowerSeries.derivative_X
lemma Dser_C (c : ℚ) : Dser (PowerSeries.C c) = 0 := PowerSeries.derivative_C
lemma Dser_C_mul (c : ℚ) (f : QSeries) : Dser (PowerSeries.C c * f) = PowerSeries.C c * Dser f := by
  rw [Dser, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul]; ring
lemma Dser_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : QSeries) :
    Dser (OfNat.ofNat k * f) = OfNat.ofNat k * Dser f := by
  rw [ofNat_eq_C k, Dser_C_mul]
lemma Dser_mul (f g : QSeries) : Dser (f * g) = Dser f * g + f * Dser g := by
  rw [Dser, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
lemma Dser_pow (f : QSeries) (k : ℕ) : Dser (f ^ k) = (k : QSeries) * f ^ (k - 1) * Dser f :=
  PowerSeries.derivative_pow f k
lemma Dser_subst {f g : QSeries} (hg : PowerSeries.HasSubst g) :
    Dser (f.subst g) = (Dser f).subst g * Dser g :=
  PowerSeries.derivative_subst hg

lemma subst_C_eq {g : QSeries} (c : ℚ) :
    (PowerSeries.C c : QSeries).subst g = PowerSeries.C c :=
  PowerSeries.subst_C c

lemma subst_ofNat {g : QSeries} (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : QSeries).subst g = OfNat.ofNat k := by
  rw [ofNat_eq_C k, subst_C_eq]

lemma subst_one_eq {g : QSeries} : (1 : QSeries).subst g = 1 := by
  rw [show (1 : QSeries) = PowerSeries.C (1 : ℚ) from (map_one (PowerSeries.C : ℚ →+* QSeries)).symm,
    subst_C_eq, map_one]

lemma subst_zero_eq {g : QSeries} : (0 : QSeries).subst g = 0 := by
  rw [show (0 : QSeries) = PowerSeries.C (0 : ℚ) from (map_zero (PowerSeries.C : ℚ →+* QSeries)).symm,
    subst_C_eq, map_zero]

noncomputable def Zpoly : QSeries :=
  (PowerSeries.X : QSeries) * (1 - 64 * (PowerSeries.X : QSeries))

noncomputable def ZpPoly : QSeries :=
  1 - 128 * (PowerSeries.X : QSeries)

lemma constantCoeff_Zpoly : PowerSeries.constantCoeff Zpoly = 0 := by
  simp [Zpoly]

lemma hasSubst_Zpoly : PowerSeries.HasSubst Zpoly :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_Zpoly

lemma Dser_Zpoly : Dser Zpoly = ZpPoly := by
  rw [Zpoly, Dser_mul, Dser_X, Dser_sub, Dser_one, Dser_ofNat_mul 64, Dser_X, ZpPoly]
  ring

lemma Dser_ZpPoly : Dser ZpPoly = -128 := by
  rw [ZpPoly, Dser_sub, Dser_one, Dser_ofNat_mul 128, Dser_X]
  ring

lemma ZpPoly_sq : ZpPoly ^ 2 = 1 - 256 * Zpoly := by
  rw [ZpPoly, Zpoly]; ring

lemma Zpoly_mul_Dser_subst (f : QSeries) :
    Zpoly * Dser (f.subst Zpoly) = ZpPoly * (theta f).subst Zpoly := by
  rw [Dser_subst hasSubst_Zpoly, Dser_Zpoly, theta,
    PowerSeries.subst_mul hasSubst_Zpoly, PowerSeries.subst_X hasSubst_Zpoly]
  ring

lemma Dser_Zpoly_mul_Dser_Fser : Dser (Zpoly * Dser Fser) = 12 * Fser := by
  rw [Dser_mul, Dser_Zpoly]
  have h := Fser_ode
  change Zpoly * Dser (Dser Fser) + ZpPoly * Dser Fser - 12 * Fser = 0 at h
  linear_combination h

def cCoeff (k : ℕ) : ℕ :=
  (4 * k).choose (2 * k) * ((2 * k).choose k) ^ 2

lemma cCoeff_zero : cCoeff 0 = 1 := by simp [cCoeff]

lemma cCoeff_succ (k : ℕ) :
    (k + 1) ^ 3 * cCoeff (k + 1) = 8 * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) * cCoeff k := by
  have hu := uCoeff_succ k
  have hc : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
  have hmul :
      ((k + 1) ^ 2 * uCoeff (k + 1)) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
        (4 * (4 * k + 1) * (4 * k + 3) * uCoeff k) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    rw [hu, hc]
  have hL : ((k + 1) ^ 2 * uCoeff (k + 1)) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) ^ 3 * cCoeff (k + 1) := by
    simp only [cCoeff, uCoeff]; ring
  have hR : (4 * (4 * k + 1) * (4 * k + 3) * uCoeff k) * (2 * (2 * k + 1) * (2 * k).choose k) =
      8 * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) * cCoeff k := by
    simp only [cCoeff, uCoeff]; ring
  rw [hL, hR] at hmul
  exact hmul

noncomputable def PhiSer : QSeries :=
  PowerSeries.mk fun k => (cCoeff k : ℚ)

lemma constantCoeff_PhiSer : PowerSeries.constantCoeff PhiSer = 1 := by
  simp [PhiSer, cCoeff_zero]

noncomputable def PhiSerInt : PowerSeries ℤ :=
  PowerSeries.mk fun k => (cCoeff k : ℤ)

lemma constantCoeff_PhiSerInt : PowerSeries.constantCoeff PhiSerInt = (1 : ℤˣ) := by
  simp [PhiSerInt, cCoeff_zero]

lemma map_PhiSerInt : PhiSerInt.map (Int.castRingHom ℚ) = PhiSer := by
  ext k
  rw [PowerSeries.coeff_map]
  simp [PhiSerInt, PhiSer]

noncomputable def L3op (g : QSeries) : QSeries :=
  theta (theta (theta g)) -
    8 * (PowerSeries.X : QSeries) *
      (32 * theta (theta (theta g)) + 48 * theta (theta g) + 22 * theta g + 3 * g)

lemma coeff_L3op (g : QSeries) (k : ℕ) :
    PowerSeries.coeff k (L3op g) =
      match k with
      | 0 => 0
      | m + 1 =>
        ((m + 1 : ℚ) ^ 3) * PowerSeries.coeff (m + 1) g -
          8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * PowerSeries.coeff m g := by
  rw [L3op, map_sub, mul_assoc (8 : QSeries), coeff_ofNat_mul 8]
  cases k with
  | zero =>
    rw [coeff_theta, PowerSeries.coeff_zero_X_mul]; ring
  | succ m =>
    rw [coeff_theta, coeff_theta, coeff_theta, PowerSeries.coeff_succ_X_mul]
    simp only [map_add, coeff_ofNat_mul 32, coeff_ofNat_mul 48, coeff_ofNat_mul 22,
      coeff_ofNat_mul 3, coeff_theta]
    push_cast
    ring

lemma L3op_PhiSer : L3op PhiSer = 0 := by
  ext k
  rw [coeff_L3op, map_zero]
  cases k with
  | zero => rfl
  | succ m =>
    simp only [PhiSer, PowerSeries.coeff_mk]
    have h : (((m + 1 : ℕ) : ℚ) ^ 3) * (cCoeff (m + 1) : ℚ) =
        8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * (cCoeff m : ℚ) := by
      exact_mod_cast cCoeff_succ m
    push_cast at h
    linarith

lemma symSq_ode_Fser_sq :
    Zpoly ^ 2 * Dser (Dser (Dser (Fser ^ 2))) +
      3 * Zpoly * ZpPoly * Dser (Dser (Fser ^ 2)) +
      (1 - 432 * Zpoly) * Dser (Fser ^ 2) -
      24 * ZpPoly * Fser ^ 2 = 0 := by
  set P := Fser ^ 2 with hP_def
  set F1 := Dser Fser
  set F2 := Dser F1
  have hF : Zpoly * F2 + ZpPoly * F1 - 12 * Fser = 0 := Fser_ode
  have hP1 : Dser P = 2 * Fser * F1 := by
    rw [hP_def, Dser_pow]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]; rfl
  have hP2 : Dser (Dser P) = 2 * F1 ^ 2 + 2 * Fser * F2 := by
    rw [hP1, mul_assoc (2 : QSeries), Dser_ofNat_mul 2, Dser_mul]; ring
  have hrel1 : Zpoly * Dser (Dser P) + ZpPoly * Dser P - 24 * P = 2 * Zpoly * F1 ^ 2 := by
    have hP0 : P = Fser ^ 2 := hP_def
    linear_combination Zpoly * hP2 + ZpPoly * hP1 + 2 * Fser * hF - 24 * hP0
  have hrel1' :
      ZpPoly * Dser (Dser P) + Zpoly * Dser (Dser (Dser P)) +
        (-128 * Dser P + ZpPoly * Dser (Dser P)) - 24 * Dser P =
      2 * ZpPoly * F1 ^ 2 + 4 * Zpoly * F1 * F2 := by
    have h0 := congrArg Dser hrel1
    have hL : Dser (Zpoly * Dser (Dser P) + ZpPoly * Dser P - 24 * P) =
        ZpPoly * Dser (Dser P) + Zpoly * Dser (Dser (Dser P)) +
          (-128 * Dser P + ZpPoly * Dser (Dser P)) - 24 * Dser P := by
      rw [Dser_sub, Dser_add, Dser_mul, Dser_mul, Dser_ofNat_mul 24, Dser_Zpoly, Dser_ZpPoly]
    have hR : Dser (2 * Zpoly * F1 ^ 2) = 2 * ZpPoly * F1 ^ 2 + 4 * Zpoly * F1 * F2 := by
      rw [mul_assoc (2 : QSeries), Dser_ofNat_mul 2, Dser_mul, Dser_Zpoly, Dser_pow]
      simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
      ring
    rw [hL, hR] at h0
    exact h0
  have hZp2 := ZpPoly_sq
  linear_combination Zpoly * hrel1' + ZpPoly * hrel1 + 4 * Zpoly * F1 * hF -
    Dser P * hZp2 - 24 * Zpoly * hP1

lemma symSq_ode_of_L3op (g : QSeries) (hg : L3op g = 0) :
    Zpoly ^ 2 * Dser (Dser (Dser (g.subst Zpoly))) +
      3 * Zpoly * ZpPoly * Dser (Dser (g.subst Zpoly)) +
      (1 - 432 * Zpoly) * Dser (g.subst Zpoly) -
      24 * ZpPoly * g.subst Zpoly = 0 := by
  set G := g.subst Zpoly with hG_def
  set g1 := (Dser g).subst Zpoly
  set g2 := (Dser (Dser g)).subst Zpoly
  set g3 := (Dser (Dser (Dser g))).subst Zpoly
  have hG1 : Dser G = g1 * ZpPoly := by
    rw [hG_def, Dser_subst hasSubst_Zpoly, Dser_Zpoly]
  have hG2 : Dser (Dser G) = g2 * ZpPoly ^ 2 - 128 * g1 := by
    rw [hG1, Dser_mul, Dser_subst hasSubst_Zpoly, Dser_Zpoly, Dser_ZpPoly]; ring
  have hG3 : Dser (Dser (Dser G)) = g3 * ZpPoly ^ 3 - 384 * g2 * ZpPoly := by
    rw [hG2, Dser_sub, Dser_mul, Dser_pow, Dser_subst hasSubst_Zpoly, Dser_Zpoly, Dser_ZpPoly,
      Dser_ofNat_mul 128, Dser_subst hasSubst_Zpoly, Dser_Zpoly]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have hth1 : theta g = (PowerSeries.X : QSeries) * Dser g := rfl
  have hth2 : theta (theta g) =
      (PowerSeries.X : QSeries) ^ 2 * Dser (Dser g) + (PowerSeries.X : QSeries) * Dser g := by
    change (PowerSeries.X : QSeries) * Dser (theta g) = _
    rw [hth1, Dser_mul, Dser_X]; ring
  have hth3 : theta (theta (theta g)) =
      (PowerSeries.X : QSeries) ^ 3 * Dser (Dser (Dser g)) +
        3 * (PowerSeries.X : QSeries) ^ 2 * Dser (Dser g) +
        (PowerSeries.X : QSeries) * Dser g := by
    change (PowerSeries.X : QSeries) * Dser (theta (theta g)) = _
    rw [hth2, Dser_add, Dser_mul, Dser_pow, Dser_X, Dser_mul, Dser_X]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have hL3 : L3op g = (PowerSeries.X : QSeries) *
      ((PowerSeries.X : QSeries) ^ 2 * (1 - 256 * (PowerSeries.X : QSeries)) *
          Dser (Dser (Dser g)) +
        (3 * (PowerSeries.X : QSeries) - 1152 * (PowerSeries.X : QSeries) ^ 2) * Dser (Dser g) +
        (1 - 816 * (PowerSeries.X : QSeries)) * Dser g - 24 * g) := by
    rw [L3op, hth3, hth2, hth1]; ring
  have hXcancel :
      (PowerSeries.X : QSeries) ^ 2 * (1 - 256 * (PowerSeries.X : QSeries)) *
          Dser (Dser (Dser g)) +
        (3 * (PowerSeries.X : QSeries) - 1152 * (PowerSeries.X : QSeries) ^ 2) * Dser (Dser g) +
        (1 - 816 * (PowerSeries.X : QSeries)) * Dser g - 24 * g = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff (n + 1)) (hL3.symm.trans hg)
    rw [PowerSeries.coeff_succ_X_mul, map_zero] at hn
    simpa using hn
  have hsub := congrArg (PowerSeries.subst Zpoly) hXcancel
  have hhs := hasSubst_Zpoly
  rw [PowerSeries.subst_sub hhs, PowerSeries.subst_add hhs, PowerSeries.subst_add hhs,
    PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
    PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
    PowerSeries.subst_pow hhs, PowerSeries.subst_sub hhs, PowerSeries.subst_sub hhs,
    PowerSeries.subst_sub hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
    PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs,
    PowerSeries.subst_X hhs, subst_one_eq, subst_ofNat 3, subst_ofNat 24,
    subst_ofNat 256, subst_ofNat 816, subst_ofNat 1152, subst_zero_eq] at hsub
  have hZp2 := ZpPoly_sq
  change Zpoly ^ 2 * Dser (Dser (Dser G)) + 3 * Zpoly * ZpPoly * Dser (Dser G) +
    (1 - 432 * Zpoly) * Dser G - 24 * ZpPoly * G = 0
  rw [hG3, hG2, hG1]
  linear_combination ZpPoly * hsub + (Zpoly ^ 2 * ZpPoly * g3 + 3 * Zpoly * ZpPoly * g2) * hZp2

lemma symSq_ode_unique (Y : QSeries)
    (h0 : PowerSeries.coeff 0 Y = 0)
    (hode : Zpoly ^ 2 * Dser (Dser (Dser Y)) +
      3 * Zpoly * ZpPoly * Dser (Dser Y) +
      (1 - 432 * Zpoly) * Dser Y - 24 * ZpPoly * Y = 0) : Y = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hlt : ∀ k < m + 1, PowerSeries.coeff k Y = 0 := ih
      have hY_m : PowerSeries.coeff m Y = 0 := hlt m (Nat.lt_succ_self m)
      have hD1_lt : ∀ k < m, PowerSeries.coeff k (Dser Y) = 0 := by
        intro k hk
        rw [Dser, PowerSeries.coeff_derivative, hlt (k + 1) (by omega), zero_mul]
      have hD2_lt : ∀ k < m - 1, PowerSeries.coeff k (Dser (Dser Y)) = 0 := by
        intro k hk
        rw [Dser, PowerSeries.coeff_derivative, hD1_lt (k + 1) (by omega), zero_mul]
      have hD3_lt : ∀ k < m - 2, PowerSeries.coeff k (Dser (Dser (Dser Y))) = 0 := by
        intro k hk
        rw [Dser, PowerSeries.coeff_derivative, hD2_lt (k + 1) (by omega), zero_mul]
      have hterm0 : PowerSeries.coeff m (24 * ZpPoly * Y) = 0 := by
        rw [mul_assoc (24 : QSeries), coeff_ofNat_mul 24,
          coeff_mul_of_lt_zero ZpPoly Y m (fun k hk => hlt k (by omega)), hY_m, mul_zero, mul_zero]
      have hterm1 : PowerSeries.coeff m ((1 - 432 * Zpoly) * Dser Y) =
          ((m : ℚ) + 1) * PowerSeries.coeff (m + 1) Y := by
        rw [coeff_mul_of_lt_zero (1 - 432 * Zpoly) (Dser Y) m hD1_lt]
        have hcc : PowerSeries.constantCoeff (1 - 432 * Zpoly) = 1 := by
          simp [constantCoeff_Zpoly]
        rw [hcc, one_mul, Dser, PowerSeries.coeff_derivative]
        ring
      have hterm2 : PowerSeries.coeff m (3 * Zpoly * ZpPoly * Dser (Dser Y)) =
          3 * (m : ℚ) * ((m : ℚ) + 1) * PowerSeries.coeff (m + 1) Y := by
        have hrew : 3 * Zpoly * ZpPoly * Dser (Dser Y) =
            (PowerSeries.X : QSeries) * ((3 * (1 - 64 * (PowerSeries.X : QSeries)) * ZpPoly) *
              Dser (Dser Y)) := by
          rw [Zpoly]; ring
        rw [hrew]
        cases m with
        | zero => simp
        | succ r =>
          rw [PowerSeries.coeff_succ_X_mul,
            coeff_mul_of_lt_zero _ (Dser (Dser Y)) r (fun k hk => hD2_lt k (by omega))]
          have hcc : PowerSeries.constantCoeff
              (3 * (1 - 64 * (PowerSeries.X : QSeries)) * ZpPoly) = 3 := by
            simp [ZpPoly, map_ofNat]
          rw [hcc, Dser, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
          push_cast
          ring
      have hterm3 : PowerSeries.coeff m (Zpoly ^ 2 * Dser (Dser (Dser Y))) =
          (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) + 1) * PowerSeries.coeff (m + 1) Y := by
        have hrew : Zpoly ^ 2 * Dser (Dser (Dser Y)) =
            (PowerSeries.X : QSeries) ^ 2 * ((1 - 64 * (PowerSeries.X : QSeries)) ^ 2 *
              Dser (Dser (Dser Y))) := by
          rw [Zpoly]; ring
        rw [hrew]
        rcases m with _ | _ | r
        · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
        · rw [PowerSeries.coeff_X_pow_mul', if_neg (by decide)]; simp
        · rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), show r + 2 - 2 = r by omega,
            coeff_mul_of_lt_zero _ (Dser (Dser (Dser Y))) r (fun k hk => hD3_lt k (by omega))]
          have hcc : PowerSeries.constantCoeff ((1 - 64 * (PowerSeries.X : QSeries)) ^ 2) = 1 := by
            simp
          rw [hcc, one_mul, Dser, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
            PowerSeries.coeff_derivative]
          push_cast
          ring
      have hm := congrArg (PowerSeries.coeff m) hode
      rw [map_sub, map_add, map_add, map_zero, hterm3, hterm2, hterm1, hterm0] at hm
      have hfac : ((m : ℚ) + 1) ^ 3 * PowerSeries.coeff (m + 1) Y = 0 := by linarith
      have hnz : ((m : ℚ) + 1) ^ 3 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hfac).resolve_left hnz

lemma PhiSer_subst_Zpoly_eq_Fser_sq : PhiSer.subst Zpoly = Fser ^ 2 := by
  apply sub_eq_zero.mp
  apply symSq_ode_unique (PhiSer.subst Zpoly - Fser ^ 2)
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_Fser,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst' hasSubst_Zpoly, finsum_eq_single _ 0]
    · simp [PhiSer, cCoeff_zero]
    · intro d hd
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_Zpoly,
        zero_pow hd, smul_zero]
  · have h1 := symSq_ode_of_L3op PhiSer L3op_PhiSer
    have h2 := symSq_ode_Fser_sq
    simp only [Dser_sub]
    linear_combination h1 - h2

def hHarm (k : ℕ) : ℚ :=
  - ∑ j ∈ Finset.range k,
      (1 : ℚ) / (4 * (2 * (j : ℚ) + 1) * (4 * (j : ℚ) + 1) * (4 * (j : ℚ) + 3))

lemma hHarm_zero : hHarm 0 = 0 := by simp [hHarm]

lemma hHarm_succ (k : ℕ) :
    hHarm (k + 1) = hHarm k -
      (1 : ℚ) / (4 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) := by
  simp only [hHarm, Finset.sum_range_succ]
  ring

noncomputable def HcalSer : QSeries :=
  PowerSeries.mk fun k => hHarm k * (cCoeff k : ℚ)

lemma constantCoeff_HcalSer : PowerSeries.constantCoeff HcalSer = 0 := by
  simp [HcalSer, hHarm_zero]

lemma L3op_HcalSer : L3op HcalSer = -2 * (PowerSeries.X : QSeries) * PhiSer := by
  ext k
  rw [coeff_L3op]
  have hR : PowerSeries.coeff k (-2 * (PowerSeries.X : QSeries) * PhiSer) =
      -2 * PowerSeries.coeff k ((PowerSeries.X : QSeries) * PhiSer) := by
    rw [show (-2 : QSeries) * (PowerSeries.X : QSeries) * PhiSer =
      PowerSeries.C (-2 : ℚ) * ((PowerSeries.X : QSeries) * PhiSer) by
        rw [map_neg, ← ofNat_eq_C 2]; ring, PowerSeries.coeff_C_mul]
  rw [hR]
  cases k with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [HcalSer, PhiSer, PowerSeries.coeff_mk, hHarm_succ]
    have hc : (((m + 1 : ℕ) : ℚ) ^ 3) * (cCoeff (m + 1) : ℚ) =
        8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * (cCoeff m : ℚ) := by
      exact_mod_cast cCoeff_succ m
    push_cast at hc
    have hnz : 4 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) ≠ 0 := by positivity
    calc ((m : ℚ) + 1) ^ 3 *
          ((hHarm m - 1 / (4 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3))) *
            (cCoeff (m + 1) : ℚ)) -
          8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) *
            (hHarm m * (cCoeff m : ℚ))
        = (hHarm m - 1 / (4 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3))) *
            (((m : ℚ) + 1) ^ 3 * (cCoeff (m + 1) : ℚ)) -
          8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) *
            (hHarm m * (cCoeff m : ℚ)) := by ring
      _ = (hHarm m - 1 / (4 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3))) *
            (8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) * (cCoeff m : ℚ)) -
          8 * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) + 1) * (4 * (m : ℚ) + 3) *
            (hHarm m * (cCoeff m : ℚ)) := by rw [hc]
      _ = -2 * (cCoeff m : ℚ) := by field_simp [hnz]; ring

noncomputable def QSer : QSeries := HcalSer * PhiSer⁻¹

lemma PhiSer_mul_inv : PhiSer * PhiSer⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel PhiSer (by rw [constantCoeff_PhiSer]; norm_num)

noncomputable def TSer : QSeries := PowerSeries.C (-(1 / 2 : ℚ)) * theta QSer

noncomputable def RSer : QSeries := PhiSer * TSer

noncomputable def SBSer : QSeries := ZpPoly * RSer.subst Zpoly

lemma Fser_mul_SBSer_eq :
    Fser * SBSer =
      HcalSer.subst Zpoly * Zpoly * Dser Fser -
        PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly := by
  have hthetaQ : PhiSer ^ 2 * theta QSer = PhiSer * theta HcalSer - HcalSer * theta PhiSer := by
    rw [QSer, theta_mul, theta_inv]
    calc PhiSer ^ 2 * (theta HcalSer * PhiSer⁻¹ + HcalSer * (-(PhiSer⁻¹) ^ 2 * theta PhiSer))
        = (PhiSer * PhiSer⁻¹) * PhiSer * theta HcalSer -
            (PhiSer * PhiSer⁻¹) ^ 2 * HcalSer * theta PhiSer := by ring
      _ = PhiSer * theta HcalSer - HcalSer * theta PhiSer := by rw [PhiSer_mul_inv]; ring
  have hPhiT : PhiSer * RSer =
      PowerSeries.C (1 / 2 : ℚ) * (HcalSer * theta PhiSer - PhiSer * theta HcalSer) := by
    rw [RSer, TSer]
    have h1 : PhiSer * (PhiSer * (PowerSeries.C (-(1 / 2 : ℚ)) * theta QSer)) =
        PowerSeries.C (-(1 / 2 : ℚ)) * (PhiSer ^ 2 * theta QSer) := by ring
    rw [h1, hthetaQ]
    have hneg : PowerSeries.C (-(1 / 2 : ℚ)) = -PowerSeries.C (1 / 2 : ℚ) := map_neg _ _
    rw [hneg]; ring
  have hsub := congrArg (PowerSeries.subst Zpoly) hPhiT
  have hhs := hasSubst_Zpoly
  rw [PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, subst_C_eq,
    PowerSeries.subst_sub hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
    PhiSer_subst_Zpoly_eq_Fser_sq] at hsub
  have hthPhi : ZpPoly * (theta PhiSer).subst Zpoly = 2 * Zpoly * Fser * Dser Fser := by
    rw [← Zpoly_mul_Dser_subst PhiSer, PhiSer_subst_Zpoly_eq_Fser_sq, Dser_pow]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have hmul : Fser * (Fser * SBSer) =
      Fser * (HcalSer.subst Zpoly * Zpoly * Dser Fser -
        PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly) := by
    have h2 : PowerSeries.C (1 / 2 : ℚ) * (2 : QSeries) = 1 := by
      rw [ofNat_eq_C 2, ← map_mul]; norm_num
    calc Fser * (Fser * SBSer)
        = ZpPoly * (Fser ^ 2 * RSer.subst Zpoly) := by rw [SBSer]; ring
      _ = PowerSeries.C (1 / 2 : ℚ) *
            (HcalSer.subst Zpoly * (ZpPoly * (theta PhiSer).subst Zpoly) -
              Fser ^ 2 * ZpPoly * (theta HcalSer).subst Zpoly) := by rw [hsub]; ring
      _ = PowerSeries.C (1 / 2 : ℚ) * (2 : QSeries) *
            (Fser * (HcalSer.subst Zpoly * Zpoly * Dser Fser)) -
            PowerSeries.C (1 / 2 : ℚ) * Fser ^ 2 * ZpPoly * (theta HcalSer).subst Zpoly := by
          rw [hthPhi]; ring
      _ = Fser * (HcalSer.subst Zpoly * Zpoly * Dser Fser -
            PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly) := by
          rw [h2]; ring
  have hF_inv : Fser * Fser⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel Fser (by rw [constantCoeff_Fser]; norm_num)
  calc Fser * SBSer = (Fser * Fser⁻¹) * (Fser * SBSer) := by rw [hF_inv, one_mul]
    _ = Fser⁻¹ * (Fser * (Fser * SBSer)) := by ring
    _ = Fser⁻¹ * (Fser * (HcalSer.subst Zpoly * Zpoly * Dser Fser -
          PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly)) := by rw [hmul]
    _ = (Fser * Fser⁻¹) * (HcalSer.subst Zpoly * Zpoly * Dser Fser -
          PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly) := by ring
    _ = HcalSer.subst Zpoly * Zpoly * Dser Fser -
          PowerSeries.C (1 / 2 : ℚ) * ZpPoly * Fser * (theta HcalSer).subst Zpoly := by
        rw [hF_inv, one_mul]

lemma two_Zpoly_L2_Y :
    2 * Zpoly * (Dser (Zpoly * Dser (Fser * SBSer)) - 12 * (Fser * SBSer)) =
      -ZpPoly * Fser * (L3op HcalSer).subst Zpoly := by
  set h := HcalSer.subst Zpoly
  set h1 := (theta HcalSer).subst Zpoly
  set h2 := (theta (theta HcalSer)).subst Zpoly
  set h3 := (theta (theta (theta HcalSer))).subst Zpoly
  set Y := Fser * SBSer with hY_def
  have hh0 : Zpoly * Dser h = ZpPoly * h1 := Zpoly_mul_Dser_subst HcalSer
  have hh1 : Zpoly * Dser h1 = ZpPoly * h2 := Zpoly_mul_Dser_subst (theta HcalSer)
  have hh2 : Zpoly * Dser h2 = ZpPoly * h3 := Zpoly_mul_Dser_subst (theta (theta HcalSer))
  have hF := Dser_Zpoly_mul_Dser_Fser
  have hZp2 := ZpPoly_sq
  have hY : 2 * Y = 2 * h * (Zpoly * Dser Fser) - ZpPoly * Fser * h1 := by
    have h2c : (2 : QSeries) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
      rw [ofNat_eq_C 2, ← map_mul]; norm_num
    have hY0 := Fser_mul_SBSer_eq
    calc 2 * Y = 2 * h * (Zpoly * Dser Fser) -
          ((2 : QSeries) * PowerSeries.C (1 / 2 : ℚ)) * (ZpPoly * Fser * h1) := by
          rw [hY_def, hY0]; ring
      _ = 2 * h * (Zpoly * Dser Fser) - ZpPoly * Fser * h1 := by rw [h2c, one_mul]
  have hY' : 2 * Dser Y =
      2 * Dser h * (Zpoly * Dser Fser) + 2 * h * (12 * Fser) -
        ((-128 * Fser + ZpPoly * Dser Fser) * h1 + ZpPoly * Fser * Dser h1) := by
    have h0 := congrArg Dser hY
    have hL : Dser (2 * Y) = 2 * Dser Y := Dser_ofNat_mul 2 Y
    have hR : Dser (2 * h * (Zpoly * Dser Fser) - ZpPoly * Fser * h1) =
        2 * Dser h * (Zpoly * Dser Fser) + 2 * h * (12 * Fser) -
          ((-128 * Fser + ZpPoly * Dser Fser) * h1 + ZpPoly * Fser * Dser h1) := by
      rw [Dser_sub, show 2 * h * (Zpoly * Dser Fser) = 2 * (h * (Zpoly * Dser Fser)) by ring,
        Dser_ofNat_mul 2, Dser_mul, hF, Dser_mul, Dser_mul, Dser_ZpPoly]
      ring
    rw [hL, hR] at h0
    exact h0
  have hZY' : 2 * Zpoly * Dser Y =
      24 * Zpoly * Fser * h + ZpPoly * (Zpoly * Dser Fser) * h1 +
        128 * Zpoly * Fser * h1 - (1 - 256 * Zpoly) * Fser * h2 := by
    linear_combination Zpoly * hY' + 2 * (Zpoly * Dser Fser) * hh0 - ZpPoly * Fser * hh1 -
      Fser * h2 * hZp2
  have hZY'' : 2 * Dser (Zpoly * Dser Y) =
      24 * (ZpPoly * Fser * h + Zpoly * Dser Fser * h + Zpoly * Fser * Dser h) +
      (-128 * (Zpoly * Dser Fser) * h1 + ZpPoly * (12 * Fser) * h1 +
        ZpPoly * (Zpoly * Dser Fser) * Dser h1) +
      128 * (ZpPoly * Fser * h1 + Zpoly * Dser Fser * h1 + Zpoly * Fser * Dser h1) -
      ((-256 * ZpPoly) * Fser * h2 + (1 - 256 * Zpoly) * Dser Fser * h2 +
        (1 - 256 * Zpoly) * Fser * Dser h2) := by
    have h0 := congrArg Dser hZY'
    rw [mul_assoc (2 : QSeries), Dser_ofNat_mul 2, Dser_sub, Dser_add, Dser_add] at h0
    have ha : Dser (24 * Zpoly * Fser * h) =
        24 * (ZpPoly * Fser * h + Zpoly * Dser Fser * h + Zpoly * Fser * Dser h) := by
      rw [show (24 : QSeries) * Zpoly * Fser * h = 24 * (Zpoly * Fser * h) by ring,
        Dser_ofNat_mul 24, Dser_mul, Dser_mul, Dser_Zpoly]; ring
    have hb : Dser (ZpPoly * (Zpoly * Dser Fser) * h1) =
        -128 * (Zpoly * Dser Fser) * h1 + ZpPoly * (12 * Fser) * h1 +
          ZpPoly * (Zpoly * Dser Fser) * Dser h1 := by
      rw [Dser_mul, Dser_mul, Dser_ZpPoly, hF]; ring
    have hc : Dser (128 * Zpoly * Fser * h1) =
        128 * (ZpPoly * Fser * h1 + Zpoly * Dser Fser * h1 + Zpoly * Fser * Dser h1) := by
      rw [show (128 : QSeries) * Zpoly * Fser * h1 = 128 * (Zpoly * Fser * h1) by ring,
        Dser_ofNat_mul 128, Dser_mul, Dser_mul, Dser_Zpoly]; ring
    have hd : Dser ((1 - 256 * Zpoly) * Fser * h2) =
        (-256 * ZpPoly) * Fser * h2 + (1 - 256 * Zpoly) * Dser Fser * h2 +
          (1 - 256 * Zpoly) * Fser * Dser h2 := by
      rw [Dser_mul, Dser_mul, Dser_sub, Dser_one, Dser_ofNat_mul 256, Dser_Zpoly]; ring
    rw [ha, hb, hc, hd] at h0
    exact h0
  have hL3sub : (L3op HcalSer).subst Zpoly =
      h3 - 8 * Zpoly * (32 * h3 + 48 * h2 + 22 * h1 + 3 * h) := by
    have hhs := hasSubst_Zpoly
    rw [L3op, PowerSeries.subst_sub hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
      PowerSeries.subst_X hhs, PowerSeries.subst_add hhs, PowerSeries.subst_add hhs,
      PowerSeries.subst_add hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
      PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs,
      subst_ofNat 3, subst_ofNat 8, subst_ofNat 22, subst_ofNat 32, subst_ofNat 48]
  rw [hL3sub]
  linear_combination Zpoly * hZY'' - 12 * Zpoly * hY +
    24 * Zpoly * Fser * hh0 +
    (ZpPoly * (Zpoly * Dser Fser) + 128 * Zpoly * Fser) * hh1 -
    (1 - 256 * Zpoly) * Fser * hh2 +
    (Zpoly * Dser Fser * h2) * hZp2

lemma cancel_Zpoly {f g : QSeries} (h : Zpoly * f = Zpoly * g) : f = g := by
  have h1 : (1 - 64 * (PowerSeries.X : QSeries)) * (PowerSeries.X * f) =
      (1 - 64 * (PowerSeries.X : QSeries)) * (PowerSeries.X * g) := by
    have : Zpoly = (1 - 64 * (PowerSeries.X : QSeries)) * PowerSeries.X := by rw [Zpoly]; ring
    rw [this] at h
    linear_combination h
  have hu : PowerSeries.constantCoeff (1 - 64 * (PowerSeries.X : QSeries)) ≠ 0 := by simp
  have hinv := PowerSeries.mul_inv_cancel (1 - 64 * (PowerSeries.X : QSeries)) hu
  have h2 : PowerSeries.X * f = PowerSeries.X * g := by
    calc PowerSeries.X * f = ((1 - 64 * PowerSeries.X) * (1 - 64 * PowerSeries.X)⁻¹) * (PowerSeries.X * f) := by
          rw [hinv, one_mul]
      _ = (1 - 64 * PowerSeries.X)⁻¹ * ((1 - 64 * PowerSeries.X) * (PowerSeries.X * f)) := by ring
      _ = (1 - 64 * PowerSeries.X)⁻¹ * ((1 - 64 * PowerSeries.X) * (PowerSeries.X * g)) := by rw [h1]
      _ = ((1 - 64 * PowerSeries.X) * (1 - 64 * PowerSeries.X)⁻¹) * (PowerSeries.X * g) := by ring
      _ = PowerSeries.X * g := by rw [hinv, one_mul]
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h2
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hn
  exact hn

lemma L2_Y_eq : Dser (Zpoly * Dser (Fser * SBSer)) - 12 * (Fser * SBSer) = ZpPoly * Fser ^ 3 := by
  apply eq_of_C_mul_eq 2 (by norm_num)
  rw [← ofNat_eq_C 2]
  apply cancel_Zpoly
  have h1 := two_Zpoly_L2_Y
  have h2 : (L3op HcalSer).subst Zpoly = -2 * Zpoly * Fser ^ 2 := by
    rw [L3op_HcalSer]
    have hhs := hasSubst_Zpoly
    have hm2 : (-2 : QSeries) = PowerSeries.C (-2 : ℚ) := by rw [map_neg, ← ofNat_eq_C 2]
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, hm2, subst_C_eq,
      PowerSeries.subst_X hhs, PhiSer_subst_Zpoly_eq_Fser_sq, ← hm2]
  linear_combination h1 - ZpPoly * Fser * h2

lemma deriv_SBSer_eq : Dser (Zpoly * Fser ^ 2 * Dser SBSer) = ZpPoly * Fser ^ 4 := by
  have hY := L2_Y_eq
  have hF := Dser_Zpoly_mul_Dser_Fser
  have hid : Dser (Zpoly * Fser ^ 2 * Dser SBSer) =
      Fser * (Dser (Zpoly * Dser (Fser * SBSer)) - 12 * (Fser * SBSer)) := by
    have h1 : Dser (Zpoly * Dser (Fser * SBSer)) =
        Dser (Zpoly * Dser Fser) * SBSer + Zpoly * Dser Fser * Dser SBSer +
          Dser (Zpoly * Fser * Dser SBSer) := by
      have hrew : Zpoly * Dser (Fser * SBSer) =
          (Zpoly * Dser Fser) * SBSer + Zpoly * Fser * Dser SBSer := by
        rw [Dser_mul]; ring
      rw [hrew, Dser_add, Dser_mul]
    have h2 : Dser (Zpoly * Fser ^ 2 * Dser SBSer) =
        Dser Fser * (Zpoly * Fser * Dser SBSer) + Fser * Dser (Zpoly * Fser * Dser SBSer) := by
      have hrew : Zpoly * Fser ^ 2 * Dser SBSer = Fser * (Zpoly * Fser * Dser SBSer) := by ring
      rw [hrew, Dser_mul]
    linear_combination h2 - Fser * h1 - Fser * SBSer * hF
  rw [hid, hY]; ring

lemma theta_theta_SBSer_subst_wSer :
    theta (theta (SBSer.subst wSer)) = candidateSixB := by
  have h1 : theta (SBSer.subst wSer) = (Zpoly * Fser ^ 2 * Dser SBSer).subst wSer := by
    rw [theta_subst hasSubst_wSer, theta_wSer]
    have hhs := hasSubst_wSer
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs,
      Zpoly, PowerSeries.subst_mul hhs, PowerSeries.subst_sub hhs, PowerSeries.subst_mul hhs,
      PowerSeries.subst_X hhs, subst_one_eq, subst_ofNat 64, ← Gser, Gser_sq_eq_phiZero]
    change (Dser SBSer).subst wSer * (wSer * (1 - 64 * wSer) * phiZero) =
      wSer * (1 - 64 * wSer) * phiZero * (Dser SBSer).subst wSer
    ring
  rw [h1, theta_subst hasSubst_wSer]
  change (Dser (Zpoly * Fser ^ 2 * Dser SBSer)).subst wSer * theta wSer = candidateSixB
  rw [deriv_SBSer_eq, theta_wSer]
  have hhs := hasSubst_wSer
  rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, ZpPoly, PowerSeries.subst_sub hhs,
    PowerSeries.subst_mul hhs, PowerSeries.subst_X hhs, subst_one_eq, subst_ofNat 128, ← Gser]
  have hG4 : Gser ^ 4 = phiZero ^ 2 := by
    calc Gser ^ 4 = (Gser ^ 2) ^ 2 := by ring
      _ = phiZero ^ 2 := by rw [Gser_sq_eq_phiZero]
  rw [hG4, candidateSixB_eq]
  ring


def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

lemma isPInt_iff_exists {p : ℕ} (_hp : p.Prime) (q : ℚ) :
    IsPInt p q ↔ ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    exact ⟨q.num, q.den, h, q.num_div_den.symm⟩
  · rintro ⟨a, b, hb, hq⟩
    have hb0 : b ≠ 0 := by intro h0; subst h0; exact hb (dvd_zero p)
    have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, hq]
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      field_simp [hden0, hb0'] at h1
      linarith
    have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul
    have hdvdZ : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hdvdN : q.den ∣ q.num.natAbs * b := by
      have h1 : q.den ∣ (q.num * (b : ℤ)).natAbs := Int.natCast_dvd.mp hdvdZ
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hdvd_b : q.den ∣ b := (q.reduced.symm).dvd_of_dvd_mul_left hdvdN
    intro hpd
    exact hb (dvd_trans hpd hdvd_b)

lemma isPInt_intCast {p : ℕ} (hp : p.Prime) (a : ℤ) : IsPInt p (a : ℚ) := by
  rw [isPInt_iff_exists hp]
  exact ⟨a, 1, hp.not_dvd_one, by simp⟩

lemma isPInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  simpa using isPInt_intCast hp (n : ℤ)

lemma isPInt_zero {p : ℕ} (hp : p.Prime) : IsPInt p (0 : ℚ) := by
  simpa using isPInt_intCast hp 0

lemma isPInt_one {p : ℕ} (hp : p.Prime) : IsPInt p (1 : ℚ) := by
  simpa using isPInt_intCast hp 1

lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x + y) := by
  rw [isPInt_iff_exists hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  have hb10 : (b1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb1 (by rw [h]; exact dvd_zero p))
  have hb20 : (b2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb2 (by rw [h]; exact dvd_zero p))
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, fun h => (hp.dvd_mul.mp h).elim hb1 hb2, ?_⟩
  push_cast
  field_simp [hb10, hb20]

lemma isPInt_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) : IsPInt p (-x) := by
  rw [isPInt_iff_exists hp] at hx ⊢
  rcases hx with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp hx (isPInt_neg hp hy)

lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x * y) := by
  rw [isPInt_iff_exists hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, fun h => (hp.dvd_mul.mp h).elim hb1 hb2, ?_⟩
  push_cast
  ring

lemma isPInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) (k : ℕ) :
    IsPInt p (x ^ k) := by
  induction k with
  | zero => simpa using isPInt_one hp
  | succ k ih => rw [pow_succ]; exact isPInt_mul hp ih hx

lemma isPInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) {b : ℕ} (hb : ¬ p ∣ b) :
    IsPInt p (x / (b : ℚ)) := by
  rw [isPInt_iff_exists hp] at hx ⊢
  rcases hx with ⟨a, c, hc, rfl⟩
  refine ⟨a, c * b, fun h => (hp.dvd_mul.mp h).elim hc hb, ?_⟩
  push_cast
  ring

lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPInt_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_one hp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPInt_mul hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPInt_of_all_prime (q : ℚ) (h : ∀ p : ℕ, p.Prime → IsPInt p q) :
    ∃ z : ℤ, q = (z : ℚ) := by
  by_cases hd : q.den = 1
  · refine ⟨q.num, ?_⟩
    rw [← Rat.num_div_den q, hd]
    simp
  · exfalso
    have hp : q.den.minFac.Prime := Nat.minFac_prime hd
    exact h q.den.minFac hp (Nat.minFac_dvd q.den)

lemma isPInt_coeff_mul {p : ℕ} (hp : p.Prime) {f g : QSeries}
    (hf : ∀ n, IsPInt p (PowerSeries.coeff n f))
    (hg : ∀ n, IsPInt p (PowerSeries.coeff n g)) (n : ℕ) :
    IsPInt p (PowerSeries.coeff n (f * g)) := by
  rw [PowerSeries.coeff_mul]
  exact isPInt_sum hp _ _ fun x _ => isPInt_mul hp (hf x.1) (hg x.2)

lemma isPInt_coeff_inv {p : ℕ} (hp : p.Prime) {f : QSeries}
    (hf : ∀ n, IsPInt p (PowerSeries.coeff n f))
    (h0 : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    IsPInt p (PowerSeries.coeff n f⁻¹) := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [h0]; norm_num)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hc0 := congrArg (PowerSeries.coeff 0) hmul
      rw [coeff_mul_0, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul,
        PowerSeries.coeff_zero_one] at hc0
      rw [hc0]; exact isPInt_one hp
    | succ m =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s f⁻¹),
        Finset.sum_range_succ'] at hc
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul] at hc
      have heq : PowerSeries.coeff (m + 1) f⁻¹ =
          - ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) f⁻¹ := by
        linarith
      rw [heq]
      refine isPInt_neg hp (isPInt_sum hp _ _ fun k hk => ?_)
      rw [Finset.mem_range] at hk
      exact isPInt_mul hp (hf (k + 1)) (ih (m + 1 - (k + 1)) (by omega))

lemma isPInt_coeff_theta {p : ℕ} (hp : p.Prime) {f : QSeries}
    (hf : ∀ n, IsPInt p (PowerSeries.coeff n f)) (n : ℕ) :
    IsPInt p (PowerSeries.coeff n (theta f)) := by
  rw [coeff_theta]
  exact isPInt_mul hp (isPInt_natCast hp n) (hf n)

lemma isPInt_two_four_hHarm (k : ℕ) : IsPInt 2 (4 * hHarm k) := by
  have hrew : 4 * hHarm k =
      - ∑ j ∈ Finset.range k,
          (1 : ℚ) / (((2 * j + 1) * (4 * j + 1) * (4 * j + 3) : ℕ) : ℚ) := by
    rw [hHarm, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    have hnz : (2 * (j : ℚ) + 1) * (4 * (j : ℚ) + 1) * (4 * (j : ℚ) + 3) ≠ 0 := by positivity
    field_simp [hnz]
  rw [hrew]
  refine isPInt_neg Nat.prime_two (isPInt_sum Nat.prime_two _ _ fun j _ => ?_)
  apply isPInt_div_nat Nat.prime_two (isPInt_one Nat.prime_two)
  intro h2
  rcases Nat.prime_two.dvd_mul.mp h2 with h12 | h3
  · rcases Nat.prime_two.dvd_mul.mp h12 with h1 | h2'
    · omega
    · omega
  · omega

lemma isPInt_two_eight_TSer (n : ℕ) : IsPInt 2 (PowerSeries.coeff n (8 * TSer)) := by
  have h4H : ∀ k, IsPInt 2 (PowerSeries.coeff k (4 * HcalSer)) := by
    intro k
    rw [coeff_ofNat_mul 4]
    simp only [HcalSer, PowerSeries.coeff_mk]
    rw [show (4 : ℚ) * (hHarm k * (cCoeff k : ℚ)) = (4 * hHarm k) * (cCoeff k : ℚ) by ring]
    exact isPInt_mul Nat.prime_two (isPInt_two_four_hHarm k) (isPInt_natCast Nat.prime_two _)
  have hPhi : ∀ k, IsPInt 2 (PowerSeries.coeff k PhiSer) := fun k => by
    simp only [PhiSer, PowerSeries.coeff_mk]; exact isPInt_natCast Nat.prime_two _
  have hPhiInv : ∀ k, IsPInt 2 (PowerSeries.coeff k PhiSer⁻¹) :=
    isPInt_coeff_inv Nat.prime_two hPhi constantCoeff_PhiSer
  have h4Q : ∀ k, IsPInt 2 (PowerSeries.coeff k (4 * QSer)) := by
    intro k
    rw [show (4 : QSeries) * QSer = (4 * HcalSer) * PhiSer⁻¹ by rw [QSer]; ring]
    exact isPInt_coeff_mul Nat.prime_two h4H hPhiInv k
  have h8T : 8 * TSer = - theta (4 * QSer) := by
    rw [TSer, theta_ofNat_mul 4, ofNat_eq_C 8, ofNat_eq_C 4, ← mul_assoc, ← map_mul]
    have h1 : (8 : ℚ) * -(1 / 2 : ℚ) = -(4 : ℚ) := by norm_num
    rw [h1, map_neg]; ring
  rw [h8T, map_neg]
  exact isPInt_neg Nat.prime_two (isPInt_coeff_theta Nat.prime_two h4Q n)

def pCongr (p K : ℕ) (x y : ℚ) : Prop :=
  IsPInt p ((x - y) / (p : ℚ) ^ K)

lemma pCongr_refl {p : ℕ} (hp : p.Prime) (K : ℕ) (x : ℚ) : pCongr p K x x := by
  simp only [pCongr, sub_self, zero_div]
  exact isPInt_zero hp

lemma pCongr_symm {p : ℕ} (hp : p.Prime) {K : ℕ} {x y : ℚ} (h : pCongr p K x y) :
    pCongr p K y x := by
  rw [pCongr, show (y - x) / (p : ℚ) ^ K = -((x - y) / (p : ℚ) ^ K) by ring]
  exact isPInt_neg hp h

lemma pCongr_trans {p : ℕ} (hp : p.Prime) {K : ℕ} {x y z : ℚ}
    (h1 : pCongr p K x y) (h2 : pCongr p K y z) : pCongr p K x z := by
  rw [pCongr, show (x - z) / (p : ℚ) ^ K = (x - y) / (p : ℚ) ^ K + (y - z) / (p : ℚ) ^ K by ring]
  exact isPInt_add hp h1 h2

lemma pCongr_add {p : ℕ} (hp : p.Prime) {K : ℕ} {x1 y1 x2 y2 : ℚ}
    (h1 : pCongr p K x1 y1) (h2 : pCongr p K x2 y2) : pCongr p K (x1 + x2) (y1 + y2) := by
  rw [pCongr, show (x1 + x2 - (y1 + y2)) / (p : ℚ) ^ K =
    (x1 - y1) / (p : ℚ) ^ K + (x2 - y2) / (p : ℚ) ^ K by ring]
  exact isPInt_add hp h1 h2

lemma pCongr_sub {p : ℕ} (hp : p.Prime) {K : ℕ} {x1 y1 x2 y2 : ℚ}
    (h1 : pCongr p K x1 y1) (h2 : pCongr p K x2 y2) : pCongr p K (x1 - x2) (y1 - y2) := by
  rw [pCongr, show (x1 - x2 - (y1 - y2)) / (p : ℚ) ^ K =
    (x1 - y1) / (p : ℚ) ^ K - (x2 - y2) / (p : ℚ) ^ K by ring]
  exact isPInt_sub hp h1 h2

lemma pCongr_mul {p : ℕ} (hp : p.Prime) {K : ℕ} {x1 y1 x2 y2 : ℚ}
    (hx1 : IsPInt p x1) (hy2 : IsPInt p y2)
    (h1 : pCongr p K x1 y1) (h2 : pCongr p K x2 y2) : pCongr p K (x1 * x2) (y1 * y2) := by
  rw [pCongr, show (x1 * x2 - y1 * y2) / (p : ℚ) ^ K =
    x1 * ((x2 - y2) / (p : ℚ) ^ K) + ((x1 - y1) / (p : ℚ) ^ K) * y2 by ring]
  exact isPInt_add hp (isPInt_mul hp hx1 h2) (isPInt_mul hp h1 hy2)

lemma pCongr_mul_pow {p : ℕ} (hp : p.Prime) {s t : ℕ} {x y : ℚ}
    (hx : pCongr p s x 0) (hy : pCongr p t y 0) : pCongr p (s + t) (x * y) 0 := by
  rw [pCongr, sub_zero] at hx hy ⊢
  rw [pow_add, show x * y / ((p : ℚ) ^ s * (p : ℚ) ^ t) = (x / (p : ℚ) ^ s) * (y / (p : ℚ) ^ t) by ring]
  exact isPInt_mul hp hx hy

lemma pCongr_of_le {p : ℕ} (hp : p.Prime) {K L : ℕ} (hKL : K ≤ L) {x y : ℚ}
    (h : pCongr p L x y) : pCongr p K x y := by
  rw [pCongr] at h ⊢
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : (x - y) / (p : ℚ) ^ K = ((x - y) / (p : ℚ) ^ L) * (p : ℚ) ^ (L - K) := by
    have hL : (p : ℚ) ^ L = (p : ℚ) ^ K * (p : ℚ) ^ (L - K) := by
      rw [← pow_add, Nat.add_sub_cancel' hKL]
    rw [hL]
    field_simp [hp0]
  rw [hpow]
  exact isPInt_mul hp h (isPInt_pow hp (isPInt_natCast hp p) _)

lemma pCongr_div_unit_int {p : ℕ} (hp : p.Prime) {K : ℕ} {x1 y1 : ℚ} {d1 d2 : ℤ}
    (hy1 : IsPInt p y1)
    (hd1 : ¬ p ∣ d1.natAbs) (hd2 : ¬ p ∣ d2.natAbs)
    (h1 : pCongr p K x1 y1) (h2 : pCongr p K (d1 : ℚ) (d2 : ℚ)) :
    pCongr p K (x1 / (d1 : ℚ)) (y1 / (d2 : ℚ)) := by
  have hd10 : (d1 : ℚ) ≠ 0 := by
    intro h0
    have : d1 = 0 := by exact_mod_cast h0
    subst this; exact hd1 (dvd_zero p)
  have hd20 : (d2 : ℚ) ≠ 0 := by
    intro h0
    have : d2 = 0 := by exact_mod_cast h0
    subst this; exact hd2 (dvd_zero p)
  have hinv : ∀ d : ℤ, ¬ p ∣ d.natAbs → IsPInt p ((d : ℚ)⁻¹) := by
    intro d hd
    rw [isPInt_iff_exists hp]
    by_cases hpos : 0 ≤ d
    · refine ⟨1, d.natAbs, hd, ?_⟩
      have h1 : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos
      have hdq : (d.natAbs : ℚ) = (d : ℚ) := by rw [← Int.cast_natCast, h1]
      rw [hdq]; norm_num
    · refine ⟨-1, d.natAbs, hd, ?_⟩
      have h1 : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
      have hdq : (d.natAbs : ℚ) = -(d : ℚ) := by rw [← Int.cast_natCast, h1, Int.cast_neg]
      rw [hdq]; push_cast; ring
  rw [pCongr] at h1 h2 ⊢
  have hrew : (x1 / (d1 : ℚ) - y1 / (d2 : ℚ)) / (p : ℚ) ^ K =
      (d1 : ℚ)⁻¹ * (d2 : ℚ)⁻¹ *
        ((d2 : ℚ) * ((x1 - y1) / (p : ℚ) ^ K) - y1 * (((d1 : ℚ) - (d2 : ℚ)) / (p : ℚ) ^ K)) := by
    field_simp [hd10, hd20]
    ring
  rw [hrew]
  exact isPInt_mul hp (isPInt_mul hp (hinv d1 hd1) (hinv d2 hd2))
    (isPInt_sub hp (isPInt_mul hp (isPInt_intCast hp d2) h1) (isPInt_mul hp hy1 h2))

lemma pCongr_of_zmod {p : ℕ} (hp : p.Prime) {K : ℕ} {a b : ℤ}
    (h : (a : ZMod (p ^ K)) = (b : ZMod (p ^ K))) : pCongr p K (a : ℚ) (b : ℚ) := by
  have hdvd : ((p ^ K : ℕ) : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  rw [pCongr]
  have hp0 : (p : ℚ) ^ K ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq : ((a : ℚ) - (b : ℚ)) / (p : ℚ) ^ K = (t : ℚ) := by
    have hqt : (a : ℚ) - (b : ℚ) = (p : ℚ) ^ K * (t : ℚ) := by exact_mod_cast ht
    rw [hqt, mul_div_cancel_left₀ _ hp0]
  rw [hq]
  exact isPInt_intCast hp t

lemma pCongr_sum {ι : Type*} {p : ℕ} (hp : p.Prime) {K : ℕ} (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i ∈ s, pCongr p K (f i) (g i)) : pCongr p K (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact pCongr_refl hp K 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact pCongr_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma pCongr_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {K : ℕ} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) (hg : ∀ i ∈ s, IsPInt p (g i))
    (h : ∀ i ∈ s, pCongr p K (f i) (g i)) : pCongr p K (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact pCongr_refl hp K 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact pCongr_mul hp (hf a (Finset.mem_insert_self a s))
      (isPInt_prod hp s g fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def gammaStar (p n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ p ∣ i), i

lemma gammaStar_zero (p : ℕ) : gammaStar p 0 = 1 := by
  simp [gammaStar]

lemma not_dvd_gammaStar {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ gammaStar p n := by
  rw [gammaStar, hp.prime.dvd_finsetProd_iff]
  rintro ⟨i, hi, hpi⟩
  exact (Finset.mem_filter.mp hi).2 hpi

lemma gammaStar_succ {p : ℕ} (n : ℕ) :
    gammaStar p (n + 1) = if p ∣ n + 1 then gammaStar p n else gammaStar p n * (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  simp only [gammaStar, hIcc, Finset.filter_insert]
  split_ifs with h
  · rfl
  · rw [Finset.prod_insert (fun hm => hnotmem (Finset.mem_filter.mp hm).1), mul_comm]

lemma fact_split {p : ℕ} (hp : 0 < p) (n : ℕ) :
    n.factorial = p ^ (n / p) * (n / p).factorial * gammaStar p n := by
  induction n with
  | zero => simp [gammaStar_zero]
  | succ n ih =>
    rw [Nat.factorial_succ, ih, gammaStar_succ]
    by_cases hd : p ∣ n + 1
    · rw [if_pos hd]
      have hdiv : (n + 1) / p = n / p + 1 := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
        have h1 : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
        have h2 : n / p = q - 1 := by
          have hsub : p * (q - 1) + (p - 1) = n := by
            have hdist := Nat.mul_sub_left_distrib p q 1
            have : 1 ≤ p := hp
            have : p ≤ p * q := Nat.le_mul_of_pos_right p hq0
            omega
          rw [← hsub, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      have hmul : p * ((n + 1) / p) = n + 1 := Nat.mul_div_cancel' hd
      rw [hdiv, pow_succ, Nat.factorial_succ]
      calc (n + 1) * (p ^ (n / p) * (n / p).factorial * gammaStar p n)
          = (p * ((n + 1) / p)) * (p ^ (n / p) * (n / p).factorial * gammaStar p n) := by rw [hmul]
        _ = p ^ (n / p) * p * ((n / p + 1) * (n / p).factorial) * gammaStar p n := by
            rw [hdiv]; ring
    · rw [if_neg hd]
      have hdiv : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hlt : n % p + 1 < p := by
          have hmlt := Nat.mod_lt n hp
          by_contra hge
          have heq : n % p + 1 = p := by omega
          have h1 : (n + 1) % p = (n % p + 1) % p := by
            rw [Nat.add_mod, Nat.add_mod (n % p) 1 p, Nat.mod_mod]
          rw [heq, Nat.mod_self] at h1
          exact hmod h1
        have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        calc (n + 1) / p = (p * (n / p) + (n % p + 1)) / p := by congr 1; omega
          _ = n / p + (n % p + 1) / p := Nat.mul_add_div hp _ _
          _ = n / p := by rw [Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]; ring

lemma gammaStar_shift_zmod {p : ℕ} (hp : p.Prime) (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    (gammaStar p (n + p ^ s) : ZMod (p ^ s)) =
      (gammaStar p n : ZMod (p ^ s)) * (gammaStar p (p ^ s) : ZMod (p ^ s)) := by
  set M := p ^ s with hM_def
  have hM : 0 < M := pow_pos hp.pos s
  have hpdvd : p ∣ M := dvd_pow_self p (by omega)
  have hsplit : (Finset.Icc 1 (n + M)).filter (fun i => ¬ p ∣ i) =
      (Finset.Icc 1 n).filter (fun i => ¬ p ∣ i) ∪
      (Finset.Icc (n + 1) (n + M)).filter (fun i => ¬ p ∣ i) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint ((Finset.Icc 1 n).filter (fun i => ¬ p ∣ i))
      ((Finset.Icc (n + 1) (n + M)).filter (fun i => ¬ p ∣ i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    omega
  rw [gammaStar, hsplit, Finset.prod_union hdisj, Nat.cast_mul]
  congr 1
  simp only [gammaStar, Nat.cast_prod]
  refine Finset.prod_bij (fun i _ => (i - 1) % M + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    have hmlt : (i - 1) % M < M := Nat.mod_lt (i - 1) hM
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hpd
    have hi_eq : i = M * ((i - 1) / M) + ((i - 1) % M + 1) := by
      have := Nat.div_add_mod (i - 1) M; omega
    have hpi : p ∣ i := by
      rw [hi_eq]
      exact dvd_add (dvd_mul_of_dvd_left hpdvd _) hpd
    exact hi.2 hpi
  · intro i1 hi1 i2 hi2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
    have hmod : (i1 - 1) % M = (i2 - 1) % M := by omega
    have h1 := Nat.div_add_mod (i1 - 1) M
    have h2 := Nat.div_add_mod (i2 - 1) M
    have hq_eq : (i1 - 1) / M = (i2 - 1) / M := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (i1 - 1) / M + 1 ≤ (i2 - 1) / M := hlt
        have : M * ((i1 - 1) / M) + M ≤ M * ((i2 - 1) / M) := by nlinarith
        omega
      · have hle : (i2 - 1) / M + 1 ≤ (i1 - 1) / M := hgt
        have : M * ((i2 - 1) / M) + M ≤ M * ((i1 - 1) / M) := by nlinarith
        omega
    rw [hq_eq] at h1
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    let r := (j - 1 + M - n % M) % M
    have hr : r < M := Nat.mod_lt _ hM
    have hnM : n % M < M := Nat.mod_lt n hM
    have hnr : (n % M + r) % M = j - 1 := by
      dsimp [r]
      rw [Nat.add_mod_mod, show n % M + (j - 1 + M - n % M) = j - 1 + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod1 : (n + r) % M = j - 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr, hnr]
    refine ⟨n + 1 + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcongr : (n + 1 + r) % M = j % M := by
        rw [show n + 1 + r = (n + r) + 1 by omega, Nat.add_mod, hmod1,
          ← Nat.mod_eq_of_lt (by omega : j - 1 < M), ← Nat.add_mod,
          Nat.sub_add_cancel hj.1.1]
      intro hpd
      have h1 : p ∣ n + 1 + r ↔ p ∣ j :=
        Nat.ModEq.dvd_iff (Nat.ModEq.of_dvd hpdvd hcongr) (dvd_refl p)
      exact hj.2 (h1.mp hpd)
    · rw [show n + 1 + r - 1 = n + r by omega, hmod1]
      omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    rw [ZMod.natCast_eq_natCast_iff]
    have h1 : (i - 1) % M + 1 ≡ (i - 1) + 1 [MOD M] :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq (i - 1) M)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h1
    exact h1.symm

lemma gammaStar_mul_shift_zmod {p : ℕ} (hp : p.Prime) (s : ℕ) (hs : 1 ≤ s) (n k : ℕ) :
    (gammaStar p (n + k * p ^ s) : ZMod (p ^ s)) =
      (gammaStar p n : ZMod (p ^ s)) * (gammaStar p (p ^ s) : ZMod (p ^ s)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * p ^ s = (n + k * p ^ s) + p ^ s by ring,
      gammaStar_shift_zmod hp s hs, ih, pow_succ]
    ring

def gamma0 (p a m : ℕ) : ℚ :=
  (cCoeff (a + p * m) : ℚ) / (cCoeff m : ℚ)

lemma cCoeff_eq_fact (k : ℕ) :
    (cCoeff k : ℚ) = ((4 * k).factorial : ℚ) / ((k.factorial : ℚ) ^ 4) := by
  have h1 : (4 * k).choose (2 * k) * ((2 * k).factorial * (2 * k).factorial) = (4 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 4 * k)
    rw [show 4 * k - 2 * k = 2 * k by omega] at h
    linarith
  have h2 : (2 * k).choose k * (k.factorial * k.factorial) = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at h
    linarith
  have hmul : cCoeff k * (k.factorial) ^ 4 = (4 * k).factorial := by
    calc cCoeff k * (k.factorial) ^ 4
        = (4 * k).choose (2 * k) * (((2 * k).choose k * (k.factorial * k.factorial)) *
            ((2 * k).choose k * (k.factorial * k.factorial))) := by simp only [cCoeff]; ring
      _ = (4 * k).choose (2 * k) * ((2 * k).factorial * (2 * k).factorial) := by rw [h2]
      _ = (4 * k).factorial := h1
  have hnz : (k.factorial : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hmulQ : (cCoeff k : ℚ) * (k.factorial : ℚ) ^ 4 = ((4 * k).factorial : ℚ) := by
    exact_mod_cast hmul
  rw [eq_div_iff hnz]
  exact hmulQ

lemma gamma0_formula {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < p) (m : ℕ) :
    gamma0 p a m =
      (p : ℚ) ^ ((4 * a) / p) *
        (∏ j ∈ Finset.Icc 1 ((4 * a) / p), (4 * (m : ℚ) + (j : ℚ))) *
        (gammaStar p (4 * a + 4 * p * m) : ℚ) /
        ((gammaStar p (a + p * m) : ℚ) ^ 4) := by
  set q := (4 * a) / p
  have hdiv1 : (a + p * m) / p = m := by
    rw [show a + p * m = p * m + a by ring, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt ha, add_zero]
  have hdiv4 : (4 * a + 4 * p * m) / p = 4 * m + q := by
    rw [show 4 * a + 4 * p * m = p * (4 * m) + 4 * a by ring, Nat.mul_add_div hp.pos]
  have hf1 : (a + p * m).factorial = p ^ m * m.factorial * gammaStar p (a + p * m) := by
    simpa [hdiv1] using fact_split hp.pos (a + p * m)
  have hf4 : (4 * (a + p * m)).factorial =
      p ^ (4 * m + q) * (4 * m + q).factorial * gammaStar p (4 * a + 4 * p * m) := by
    have hrew : 4 * (a + p * m) = 4 * a + 4 * p * m := by ring
    rw [hrew]
    simpa [hdiv4] using fact_split hp.pos (4 * a + 4 * p * m)
  have hprod_fact : ((4 * m + q).factorial : ℚ) =
      ((4 * m).factorial : ℚ) * ∏ j ∈ Finset.Icc 1 q, (4 * (m : ℚ) + (j : ℚ)) := by
    clear hdiv4 hf4
    induction q with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show 4 * m + (r + 1) = (4 * m + r) + 1 by ring, Nat.factorial_succ, Nat.cast_mul, ih,
        hIcc, Finset.prod_insert (by simp)]
      push_cast; ring
  rw [gamma0, cCoeff_eq_fact, cCoeff_eq_fact]
  have h4m0 : ((4 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgs0 : (gammaStar p (a + p * m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => not_dvd_gammaStar hp (a + p * m) (by rw [h]; exact dvd_zero p))
  have hf1Q : ((a + p * m).factorial : ℚ) =
      (p : ℚ) ^ m * (m.factorial : ℚ) * (gammaStar p (a + p * m) : ℚ) := by exact_mod_cast hf1
  have hf4Q : ((4 * (a + p * m)).factorial : ℚ) =
      (p : ℚ) ^ (4 * m + q) * ((4 * m + q).factorial : ℚ) * (gammaStar p (4 * a + 4 * p * m) : ℚ) := by
    exact_mod_cast hf4
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hf4Q, hf1Q, hprod_fact, pow_add]
  field_simp [h4m0, hm0, hgs0, hp0]
  ring

lemma gamma0_isPInt {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < p) (m : ℕ) :
    IsPInt p (gamma0 p a m) := by
  rw [gamma0_formula hp ha m]
  apply isPInt_div_nat hp
  · refine isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _) ?_)
      (isPInt_natCast hp _)
    exact isPInt_prod hp _ _ fun j _ =>
      isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp m)) (isPInt_natCast hp j)
  · intro h
    exact not_dvd_gammaStar hp (a + p * m) (hp.dvd_of_dvd_pow h)

lemma gamma0_shift {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < p) (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    pCongr p s (gamma0 p a (m + p ^ (s - 1))) (gamma0 p a m) := by
  set q := (4 * a) / p
  rw [gamma0_formula hp ha (m + p ^ (s - 1)), gamma0_formula hp ha m]
  set N1 : ℚ := (p : ℚ) ^ q *
    (∏ j ∈ Finset.Icc 1 q, (4 * ((m + p ^ (s - 1) : ℕ) : ℚ) + (j : ℚ)))
  set N2 : ℚ := (p : ℚ) ^ q *
    (∏ j ∈ Finset.Icc 1 q, (4 * (m : ℚ) + (j : ℚ)))
  have hN : pCongr p s N1 N2 := by
    rcases eq_or_ne q 0 with hq0 | hqpos
    · simp only [N1, N2, hq0]
      exact pCongr_refl hp s _
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hqpos
      have hprod : pCongr p (s - 1)
          (∏ j ∈ Finset.Icc 1 q, (4 * ((m + p ^ (s - 1) : ℕ) : ℚ) + (j : ℚ)))
          (∏ j ∈ Finset.Icc 1 q, (4 * (m : ℚ) + (j : ℚ))) := by
        apply pCongr_prod hp
        · intro j _; exact isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _)) (isPInt_natCast hp j)
        · intro j _; exact isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp m)) (isPInt_natCast hp j)
        · intro j _
          rw [pCongr]
          have hp0 : (p : ℚ) ^ (s - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hsimp : (4 * ((m + p ^ (s - 1) : ℕ) : ℚ) + (j : ℚ) - (4 * (m : ℚ) + (j : ℚ))) /
              (p : ℚ) ^ (s - 1) = 4 := by
            push_cast
            field_simp [hp0]; ring
          rw [hsimp]; exact isPInt_natCast hp 4
      have hmul := pCongr_mul_pow hp (s := q) (t := s - 1)
        (x := (p : ℚ) ^ q)
        (y := (∏ j ∈ Finset.Icc 1 q, (4 * ((m + p ^ (s - 1) : ℕ) : ℚ) + (j : ℚ))) -
              (∏ j ∈ Finset.Icc 1 q, (4 * (m : ℚ) + (j : ℚ))))
        (by
          rw [pCongr, sub_zero, div_self (pow_ne_zero q (Nat.cast_ne_zero.mpr hp.ne_zero))]
          exact isPInt_one hp)
        (by simpa [pCongr, sub_zero] using hprod)
      have hle : s ≤ q + (s - 1) := by omega
      have h0 := pCongr_of_le hp hle hmul
      simpa [pCongr, N1, N2, mul_sub] using h0
  set U : ℕ := gammaStar p (p ^ s)
  have hU_ndvd : ¬ p ∣ U := not_dvd_gammaStar hp (p ^ s)
  have hU4_ndvd : ¬ p ∣ U ^ 4 := fun h => hU_ndvd (hp.dvd_of_dvd_pow h)
  have hU0 : (U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hU_ndvd (by rw [h]; exact dvd_zero p))
  have hgs_num :
      pCongr p s (gammaStar p (4 * a + 4 * p * (m + p ^ (s - 1))) : ℚ)
        ((gammaStar p (4 * a + 4 * p * m) : ℚ) * (U : ℚ) ^ 4) := by
    have harg : 4 * a + 4 * p * (m + p ^ (s - 1)) = (4 * a + 4 * p * m) + 4 * p ^ s := by
      have hp1 : p * p ^ (s - 1) = p ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel hs]
      linarith
    rw [harg]
    have hz := gammaStar_mul_shift_zmod hp s hs (4 * a + 4 * p * m) 4
    have hzZ : ((gammaStar p ((4 * a + 4 * p * m) + 4 * p ^ s) : ℤ) : ZMod (p ^ s)) =
        (((gammaStar p (4 * a + 4 * p * m) * U ^ 4 : ℕ) : ℤ) : ZMod (p ^ s)) := by
      push_cast; exact hz
    simpa using pCongr_of_zmod hp hzZ
  have hgs_den :
      pCongr p s (((gammaStar p (a + p * (m + p ^ (s - 1))) ^ 4 : ℕ) : ℤ) : ℚ)
        ((((gammaStar p (a + p * m) ^ 4 * U ^ 4 : ℕ) : ℤ) : ℚ)) := by
    have harg : a + p * (m + p ^ (s - 1)) = (a + p * m) + p ^ s := by
      have hp1 : p * p ^ (s - 1) = p ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel hs]
      linarith
    rw [harg]
    have hz := gammaStar_shift_zmod hp s hs (a + p * m)
    have hz4 : ((gammaStar p ((a + p * m) + p ^ s) ^ 4 : ℤ) : ZMod (p ^ s)) =
        (((gammaStar p (a + p * m) ^ 4 * U ^ 4 : ℕ) : ℤ) : ZMod (p ^ s)) := by
      push_cast; rw [hz]; ring
    exact pCongr_of_zmod hp hz4
  have hN1_int : IsPInt p N1 := isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
    (isPInt_prod hp _ _ fun j _ =>
      isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _)) (isPInt_natCast hp j))
  have hN2_int : IsPInt p N2 := isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
    (isPInt_prod hp _ _ fun j _ =>
      isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp m)) (isPInt_natCast hp j))
  have hnum_congr : pCongr p s
      (N1 * (gammaStar p (4 * a + 4 * p * (m + p ^ (s - 1))) : ℚ))
      (N2 * ((gammaStar p (4 * a + 4 * p * m) : ℚ) * (U : ℚ) ^ 4)) :=
    pCongr_mul hp hN1_int (isPInt_mul hp (isPInt_natCast hp _) (isPInt_pow hp (isPInt_natCast hp U) 4))
      hN hgs_num
  have hdiv := pCongr_div_unit_int hp
    (isPInt_mul hp hN2_int (isPInt_mul hp (isPInt_natCast hp _) (isPInt_pow hp (isPInt_natCast hp U) 4)))
    (d1 := ((gammaStar p (a + p * (m + p ^ (s - 1))) ^ 4 : ℕ) : ℤ))
    (d2 := ((gammaStar p (a + p * m) ^ 4 * U ^ 4 : ℕ) : ℤ))
    (by
      rw [Int.natAbs_natCast]
      intro h; exact not_dvd_gammaStar hp _ (hp.dvd_of_dvd_pow h))
    (by
      rw [Int.natAbs_natCast]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact not_dvd_gammaStar hp _ (hp.dvd_of_dvd_pow h1)
      · exact hU4_ndvd h2)
    hnum_congr hgs_den
  have hR_eq : N2 * ((gammaStar p (4 * a + 4 * p * m) : ℚ) * (U : ℚ) ^ 4) /
      (((gammaStar p (a + p * m) ^ 4 * U ^ 4 : ℕ) : ℤ) : ℚ) =
      N2 * (gammaStar p (4 * a + 4 * p * m) : ℚ) / (gammaStar p (a + p * m) : ℚ) ^ 4 := by
    push_cast
    have hgs0 : (gammaStar p (a + p * m) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => not_dvd_gammaStar hp _ (by rw [h]; exact dvd_zero p))
    field_simp [hU0, hgs0]
  have hL_eq : N1 * (gammaStar p (4 * a + 4 * p * (m + p ^ (s - 1))) : ℚ) /
      (((gammaStar p (a + p * (m + p ^ (s - 1))) ^ 4 : ℕ) : ℤ) : ℚ) =
      N1 * (gammaStar p (4 * a + 4 * p * (m + p ^ (s - 1))) : ℚ) /
        (gammaStar p (a + p * (m + p ^ (s - 1))) : ℚ) ^ 4 := by
    push_cast; rfl
  rw [hL_eq, hR_eq] at hdiv
  exact hdiv

lemma gamma0_congr_mod {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < p) (s : ℕ) (hs : 1 ≤ s)
    (m t : ℕ) :
    pCongr p s (gamma0 p a (m + t * p ^ (s - 1))) (gamma0 p a m) := by
  induction t with
  | zero => simpa using pCongr_refl hp s (gamma0 p a m)
  | succ t ih =>
    rw [show m + (t + 1) * p ^ (s - 1) = (m + t * p ^ (s - 1)) + p ^ (s - 1) by ring]
    exact pCongr_trans hp (gamma0_shift hp ha s hs (m + t * p ^ (s - 1))) ih

lemma gamma0_congr_mod_rem {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < p) (s : ℕ) (hs : 1 ≤ s)
    (b : ℕ) :
    pCongr p s (gamma0 p a b) (gamma0 p a (b % p ^ (s - 1))) := by
  have hb : b = b % p ^ (s - 1) + (b / p ^ (s - 1)) * p ^ (s - 1) := by
    have := Nat.div_add_mod b (p ^ (s - 1)); linarith
  conv_lhs => rw [hb]
  exact gamma0_congr_mod hp ha s hs (b % p ^ (s - 1)) (b / p ^ (s - 1))

def cDelta (k : ℕ) (d : ℚ) : ℚ :=
  (4 : ℚ) ^ k *
    (∏ r ∈ Finset.range (2 * k), (2 * (r : ℚ) + 1 + 4 * d)) *
    (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 2 - 8 * d)) /
    ((k.factorial : ℚ) ^ 3)

lemma cDelta_zero_k (d : ℚ) : cDelta 0 d = 1 := by simp [cDelta]

lemma cDelta_zero_d (k : ℕ) : cDelta k 0 = (cCoeff k : ℚ) := by
  induction k with
  | zero => simp [cDelta, cCoeff_zero]
  | succ k ih =>
    have hnum :
        (4 : ℚ) ^ (k + 1) *
          (∏ r ∈ Finset.range (2 * (k + 1)), (2 * (r : ℚ) + 1 + 4 * 0)) *
          (∏ j ∈ Finset.range (k + 1), (4 * (j : ℚ) + 2 - 8 * 0)) =
        8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) *
          ((4 : ℚ) ^ k *
            (∏ r ∈ Finset.range (2 * k), (2 * (r : ℚ) + 1 + 4 * 0)) *
            (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 2 - 8 * 0))) := by
      rw [pow_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast; ring
    have hc : (((k + 1 : ℕ) : ℚ) ^ 3) * (cCoeff (k + 1) : ℚ) =
        8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * (cCoeff k : ℚ) := by
      exact_mod_cast cCoeff_succ k
    push_cast at hc
    have hfk : ((k.factorial : ℚ) ^ 3) ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hk1 : (((k : ℚ) + 1) ^ 3) ≠ 0 := by positivity
    rw [cDelta, hnum, Nat.factorial_succ, Nat.cast_mul, mul_pow]
    rw [show 8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) *
        ((4 : ℚ) ^ k * (∏ r ∈ Finset.range (2 * k), (2 * (r : ℚ) + 1 + 4 * 0)) *
          (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 2 - 8 * 0))) /
        (((k + 1 : ℕ) : ℚ) ^ 3 * (k.factorial : ℚ) ^ 3) =
      8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * cDelta k 0 /
        (((k : ℚ) + 1) ^ 3) by
      rw [cDelta]; push_cast; field_simp [hfk, hk1]]
    rw [ih, ← hc, mul_div_cancel_left₀ _ hk1]

lemma cDelta_ne_zero_of_nat (k d : ℕ) : cDelta k (d : ℚ) ≠ 0 := by
  rw [cDelta]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) ?_) ?_)
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  · rw [Finset.prod_ne_zero_iff]
    intro r _; positivity
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have hZ : (4 * (j : ℤ) + 2 - 8 * (d : ℤ)) = 0 := by exact_mod_cast h0
    omega

lemma isPInt_arith_prod_div_fact {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ p ∣ b.natAbs) (k : ℕ) :
    IsPInt p ((∏ j ∈ Finset.range k, ((a : ℚ) + (b : ℚ) * (j : ℚ))) / (k.factorial : ℚ)) := by
  set e := k.factorial.factorization p + 1
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have hcop : Nat.Coprime b.natAbs (p ^ e) := ((hp.coprime_iff_not_dvd.mpr hb).symm).pow_right e
  have hunit : IsUnit (b : ZMod (p ^ e)) := by
    rcases Int.natAbs_eq b with hpos | hneg
    · rw [hpos, Int.cast_natCast, ZMod.isUnit_iff_coprime]
      exact hcop
    · have : (b : ZMod (p ^ e)) = -((b.natAbs : ℕ) : ZMod (p ^ e)) := by
        have h1 : b = -(b.natAbs : ℤ) := by omega
        conv_lhs => rw [h1]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [this]
      exact IsUnit.neg ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
  obtain ⟨u, hu⟩ := hunit
  let M : ℕ := ((a : ZMod (p ^ e)) * (u⁻¹ : (ZMod (p ^ e))ˣ)).val
  have hM : (b : ZMod (p ^ e)) * (M : ZMod (p ^ e)) = (a : ZMod (p ^ e)) := by
    dsimp [M]
    have : NeZero (p ^ e) := ⟨Nat.ne_of_gt hpe⟩
    rw [ZMod.natCast_zmod_val, ← hu]
    calc (u : ZMod (p ^ e)) * ((a : ZMod (p ^ e)) * (u⁻¹ : (ZMod (p ^ e))ˣ))
        = (a : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) * (u⁻¹ : (ZMod (p ^ e))ˣ)) := by ring
      _ = (a : ZMod (p ^ e)) * 1 := by rw [Units.mul_inv]
      _ = (a : ZMod (p ^ e)) := mul_one _
  have hprod_zmod :
      (((∏ j ∈ Finset.range k, (a + b * (j : ℤ))) : ℤ) : ZMod (p ^ e)) =
      (((b ^ k * (∏ j ∈ Finset.range k, ((M + j : ℕ) : ℤ))) : ℤ) : ZMod (p ^ e)) := by
    push_cast
    rw [show (b : ZMod (p ^ e)) ^ k = ∏ _j ∈ Finset.range k, (b : ZMod (p ^ e)) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hM]; ring
  have hchoose : (k.factorial : ℤ) ∣ ∏ j ∈ Finset.range k, ((M + j : ℕ) : ℤ) := by
    have hnat : k.factorial ∣ ∏ j ∈ Finset.range k, (M + j) := by
      have hdesc : ∏ j ∈ Finset.range k, (M + j) = (M + k - 1).descFactorial k := by
        cases k with
        | zero => simp
        | succ r =>
          rw [Nat.descFactorial_eq_prod_range]
          refine Finset.prod_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj; rw [Finset.mem_range] at hj; omega
      rw [hdesc]
      exact Nat.factorial_dvd_descFactorial (M + k - 1) k
    exact_mod_cast hnat
  set v := k.factorial.factorization p
  have hpv_dvd_fact : p ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial p
  have hpv_dvd_rhs : ((p ^ v : ℕ) : ℤ) ∣ b ^ k * ∏ j ∈ Finset.range k, ((M + j : ℕ) : ℤ) :=
    dvd_mul_of_dvd_right (dvd_trans (by exact_mod_cast hpv_dvd_fact) hchoose) _
  have hpe_dvd_diff : ((p ^ e : ℕ) : ℤ) ∣
      (∏ j ∈ Finset.range k, (a + b * (j : ℤ))) -
        (b ^ k * ∏ j ∈ Finset.range k, ((M + j : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hprod_zmod, sub_self]
  have hpv_dvd_pe : ((p ^ v : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p (by omega : v ≤ e)
  have hpv_dvd_lhs : ((p ^ v : ℕ) : ℤ) ∣ ∏ j ∈ Finset.range k, (a + b * (j : ℤ)) := by
    have h1 := dvd_add (dvd_trans hpv_dvd_pe hpe_dvd_diff) hpv_dvd_rhs
    simpa using h1
  obtain ⟨qZ, hqZ⟩ := hpv_dvd_lhs
  obtain ⟨cN, hcN⟩ := hpv_dvd_fact
  have hcN_ndvd : ¬ p ∣ cN := by
    intro hpc
    have hpow1 : p ^ (v + 1) ∣ k.factorial := by
      obtain ⟨t, ht⟩ := hpc
      exact ⟨t, by rw [hcN, ht, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mp hpow1
    omega
  rw [isPInt_iff_exists hp]
  refine ⟨qZ, cN, hcN_ndvd, ?_⟩
  have hpv0 : ((p ^ v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero v hp.ne_zero)
  have hcN0 : (cN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hcN_ndvd (by rw [h]; exact dvd_zero p))
  have hnumQ : (∏ j ∈ Finset.range k, ((a : ℚ) + (b : ℚ) * (j : ℚ))) =
      ((p ^ v : ℕ) : ℚ) * (qZ : ℚ) := by
    have : (∏ j ∈ Finset.range k, (a + b * (j : ℤ)) : ℚ) = ((p ^ v : ℕ) : ℚ) * (qZ : ℚ) := by
      exact_mod_cast hqZ
    simpa using this
  have hdenQ : (k.factorial : ℚ) = ((p ^ v : ℕ) : ℚ) * (cN : ℚ) := by exact_mod_cast hcN
  rw [hnumQ, hdenQ]
  field_simp [hpv0, hcN0]

lemma cDelta_isPInt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (d : ℤ) :
    IsPInt p (cDelta k (d : ℚ)) := by
  have hp4 : ¬ p ∣ (4 : ℤ).natAbs := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
  have h1 := isPInt_arith_prod_div_fact hp (1 + 4 * d) 4 hp4 k
  have h2 := isPInt_arith_prod_div_fact hp (2 - 8 * d) 4 hp4 k
  have h3 := isPInt_arith_prod_div_fact hp (3 + 4 * d) 4 hp4 k
  have hprod_split :
      ∏ r ∈ Finset.range (2 * k), (2 * (r : ℚ) + 1 + 4 * (d : ℚ)) =
      (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 1 + 4 * (d : ℚ))) *
      (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 3 + 4 * (d : ℚ))) := by
    clear h1 h2 h3
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
        ih, Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast; ring
  have heq : cDelta k (d : ℚ) = (4 : ℚ) ^ k *
      ((∏ j ∈ Finset.range k, (((1 + 4 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ))) / (k.factorial : ℚ)) *
      ((∏ j ∈ Finset.range k, (((2 - 8 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ))) / (k.factorial : ℚ)) *
      ((∏ j ∈ Finset.range k, (((3 + 4 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ))) / (k.factorial : ℚ)) := by
    rw [cDelta, hprod_split]
    have hcongr1 : (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 1 + 4 * (d : ℚ))) =
        ∏ j ∈ Finset.range k, (((1 + 4 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ)) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    have hcongr2 : (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 2 - 8 * (d : ℚ))) =
        ∏ j ∈ Finset.range k, (((2 - 8 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ)) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    have hcongr3 : (∏ j ∈ Finset.range k, (4 * (j : ℚ) + 3 + 4 * (d : ℚ))) =
        ∏ j ∈ Finset.range k, (((3 + 4 * d : ℤ) : ℚ) + (4 : ℤ) * (j : ℚ)) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hcongr1, hcongr2, hcongr3]
    ring
  rw [heq]
  exact isPInt_mul hp (isPInt_mul hp (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp 4) k) h1) h2) h3

lemma prod_odd_split_gen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (e e' : ℚ)
    (he : e = (p : ℚ) * e') :
    let m0 := (2 * n + p - 1) / (2 * p)
    ∏ r ∈ Finset.range n, (2 * (r : ℚ) + 1 + e) =
      (p : ℚ) ^ m0 *
        (∏ s ∈ Finset.range m0, (2 * (s : ℚ) + 1 + e')) *
        (∏ r ∈ (Finset.range n).filter (fun r => ¬ p ∣ 2 * r + 1),
          (2 * (r : ℚ) + 1 + e)) := by
  intro m0
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun r => p ∣ 2 * r + 1) (fun r => (2 * (r : ℚ) + 1 + e))).symm
  rw [hpart]
  congr 1
  rw [show (p : ℚ) ^ m0 = ∏ _s ∈ Finset.range m0, (p : ℚ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun r _ => (2 * r + 1) / (2 * p)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨t, ht⟩ := hr.2
    have ht_odd : t % 2 = 1 := by
      have : (2 * r + 1) % 2 = 1 := by omega
      rw [ht, Nat.mul_mod, hp_odd] at this
      omega
    have hs : (2 * r + 1) / (2 * p) = t / 2 := by
      have h1 : 2 * r + 1 = (2 * p) * (t / 2) + p := by
        have : t = 2 * (t / 2) + 1 := by omega
        nlinarith
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega : p < 2 * p), add_zero]
    rw [hs]
    have hlt : (2 * p) * (t / 2) + p < 2 * n := by
      have : t = 2 * (t / 2) + 1 := by omega
      nlinarith
    have hle : (2 * p) * (t / 2) + (2 * p) ≤ 2 * n + p - 1 := by omega
    have hdiv_le : t / 2 + 1 ≤ m0 := by
      dsimp [m0]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * p)).mpr (by linarith)
    omega
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    obtain ⟨t1, ht1⟩ := hr1.2
    obtain ⟨t2, ht2⟩ := hr2.2
    have ht1_odd : t1 % 2 = 1 := by
      have : (2 * r1 + 1) % 2 = 1 := by omega
      rw [ht1, Nat.mul_mod, hp_odd] at this; omega
    have ht2_odd : t2 % 2 = 1 := by
      have : (2 * r2 + 1) % 2 = 1 := by omega
      rw [ht2, Nat.mul_mod, hp_odd] at this; omega
    have hs1 : (2 * r1 + 1) / (2 * p) = t1 / 2 := by
      have h1 : 2 * r1 + 1 = (2 * p) * (t1 / 2) + p := by
        have : t1 = 2 * (t1 / 2) + 1 := by omega
        nlinarith
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega : p < 2 * p), add_zero]
    have hs2 : (2 * r2 + 1) / (2 * p) = t2 / 2 := by
      have h1 : 2 * r2 + 1 = (2 * p) * (t2 / 2) + p := by
        have : t2 = 2 * (t2 / 2) + 1 := by omega
        nlinarith
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega : p < 2 * p), add_zero]
    have ht_eq : t1 = t2 := by omega
    nlinarith
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨p * s + (p - 1) / 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have h2r : 2 * (p * s + (p - 1) / 2) + 1 = p * (2 * s + 1) := by
        have hdiv2 : 2 * ((p - 1) / 2) = p - 1 := by omega
        have hp1 : 1 ≤ p := hp.one_le
        calc 2 * (p * s + (p - 1) / 2) + 1 = 2 * (p * s) + (2 * ((p - 1) / 2) + 1) := by ring
          _ = 2 * (p * s) + p := by rw [hdiv2, Nat.sub_add_cancel hp1]
          _ = p * (2 * s + 1) := by ring
      have hmul_le : (2 * p) * (s + 1) ≤ 2 * n + p - 1 := by
        have h1 : s + 1 ≤ m0 := hs
        have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * p)).mp h1
        linarith
      have hlt_n : p * s + (p - 1) / 2 < n := by
        have hp1 : 1 ≤ p := hp.one_le
        have h2lt : 2 * (p * s + (p - 1) / 2) + 1 < 2 * n := by
          have : 2 * (p * s + (p - 1) / 2) + 1 + p = (2 * p) * (s + 1) := by linarith
          omega
        omega
      exact ⟨hlt_n, ⟨2 * s + 1, h2r⟩⟩
    · have h2r : 2 * (p * s + (p - 1) / 2) + 1 = (2 * p) * s + p := by
        have hdiv2 : 2 * ((p - 1) / 2) = p - 1 := by omega
        have hp1 : 1 ≤ p := hp.one_le
        calc 2 * (p * s + (p - 1) / 2) + 1 = 2 * (p * s) + (2 * ((p - 1) / 2) + 1) := by ring
          _ = (2 * p) * s + p := by rw [hdiv2, Nat.sub_add_cancel hp1]; ring
      rw [h2r, Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega : p < 2 * p), add_zero]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨t, ht⟩ := hr.2
    have ht_odd : t % 2 = 1 := by
      have : (2 * r + 1) % 2 = 1 := by omega
      rw [ht, Nat.mul_mod, hp_odd] at this; omega
    have hs : (2 * r + 1) / (2 * p) = t / 2 := by
      have h1 : 2 * r + 1 = (2 * p) * (t / 2) + p := by
        have : t = 2 * (t / 2) + 1 := by omega
        nlinarith
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega : p < 2 * p), add_zero]
    rw [hs, he]
    have h2r : (2 * (r : ℚ) + 1) = (p : ℚ) * (2 * ((t / 2 : ℕ) : ℚ) + 1) := by
      have hnat : 2 * r + 1 = p * (2 * (t / 2) + 1) := by
        have : t = 2 * (t / 2) + 1 := by omega
        nlinarith
      exact_mod_cast hnat
    rw [h2r]; ring

lemma cDelta_ratio_formula {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℕ} (ha : a < p) (m : ℕ)
    (d d' : ℚ) (hd : d = (p : ℚ) * d')
    (hne1 : ∀ s ∈ Finset.range (2 * m), (2 * (s : ℚ) + 1 + 4 * d') ≠ 0)
    (hne2 : ∀ j ∈ Finset.range m, (2 * (j : ℚ) + 1 - 4 * d') ≠ 0) :
    let n := a + p * m
    let q1 := (4 * a + p - 1) / (2 * p)
    let q2 := (2 * a + p - 1) / (2 * p)
    cDelta n d / cDelta m d' =
      (8 : ℚ) ^ (n - m) *
        ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (s : ℚ) + 1 + 4 * d')) *
        ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * d')) *
        (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1),
          (2 * (r : ℚ) + 1 + 4 * d)) *
        (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1),
          (2 * (j : ℚ) + 1 - 4 * d)) /
        ((gammaStar p n : ℚ) ^ 3) := by
  intro n q1 q2
  have hp1 : 1 ≤ p := hp.one_le
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm_le_n : m ≤ n := by dsimp [n]; nlinarith
  have hdiv_n : n / p = m := by
    dsimp [n]
    rw [show a + p * m = p * m + a by ring, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt ha, add_zero]
  have hf_n : n.factorial = p ^ m * m.factorial * gammaStar p n := by
    simpa [hdiv_n] using fact_split hp.pos n
  have h2n_m0 : (2 * (2 * n) + p - 1) / (2 * p) = 2 * m + q1 := by
    have h1 : 2 * (2 * n) + p - 1 = (2 * p) * (2 * m) + (4 * a + p - 1) := by
      dsimp [n]
      rw [show 2 * (2 * (a + p * m)) + p = (2 * p) * (2 * m) + (4 * a + p) by ring,
        Nat.add_sub_assoc (by omega : 1 ≤ 4 * a + p)]
    rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p)]
  have hn_m0 : (2 * n + p - 1) / (2 * p) = m + q2 := by
    have h1 : 2 * n + p - 1 = (2 * p) * m + (2 * a + p - 1) := by
      dsimp [n]
      rw [show 2 * (a + p * m) + p = (2 * p) * m + (2 * a + p) by ring,
        Nat.add_sub_assoc (by omega : 1 ≤ 2 * a + p)]
    rw [h1, Nat.mul_add_div (by omega : 0 < 2 * p)]
  have hprod2_eq : ∀ (k : ℕ) (x : ℚ),
      ∏ j ∈ Finset.range k, (4 * (j : ℚ) + 2 - 8 * x) =
        (2 : ℚ) ^ k * ∏ j ∈ Finset.range k, (2 * (j : ℚ) + 1 - 4 * x) := by
    intro k x
    rw [show (2 : ℚ) ^ k = ∏ _j ∈ Finset.range k, (2 : ℚ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  have hs1 := prod_odd_split_gen hp hp2 (2 * n) (4 * d) (4 * d') (by rw [hd]; ring)
  dsimp only at hs1
  rw [h2n_m0] at hs1
  have hs2 := prod_odd_split_gen hp hp2 n (-4 * d) (-4 * d') (by rw [hd]; ring)
  dsimp only at hs2
  rw [hn_m0] at hs2
  have hsplit_range : ∀ (a0 b0 : ℕ) (f : ℕ → ℚ),
      ∏ i ∈ Finset.range (a0 + b0), f i =
        (∏ i ∈ Finset.range a0, f i) * (∏ i ∈ Finset.Ico a0 (a0 + b0), f i) := by
    intro a0 b0 f
    have hu : Finset.range (a0 + b0) = Finset.range a0 ∪ Finset.Ico a0 (a0 + b0) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range a0) (Finset.Ico a0 (a0 + b0)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hu, Finset.prod_union hdj]
  rw [hsplit_range (2 * m) q1] at hs1
  rw [hsplit_range m q2] at hs2
  have hne1_p : (∏ s ∈ Finset.range (2 * m), (2 * (s : ℚ) + 1 + 4 * d')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne1
  have hne2_p : (∏ j ∈ Finset.range m, (2 * (j : ℚ) + 1 - 4 * d')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne2
  have hmf0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hgs0 : (gammaStar p n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => not_dvd_gammaStar hp n (by rw [h]; exact dvd_zero p))
  have hf_nQ : (n.factorial : ℚ) = (p : ℚ) ^ m * (m.factorial : ℚ) * (gammaStar p n : ℚ) := by
    exact_mod_cast hf_n
  have h8 : (8 : ℚ) ^ n = (8 : ℚ) ^ m * (8 : ℚ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm_le_n]
  have h42 : ∀ k : ℕ, (4 : ℚ) ^ k * (2 : ℚ) ^ k = (8 : ℚ) ^ k := fun k => by
    rw [← mul_pow]; norm_num
  have hsub2' : ∀ (S : Finset ℕ) (x : ℚ),
      ∏ j ∈ S, (2 * (j : ℚ) + 1 + -4 * x) = ∏ j ∈ S, (2 * (j : ℚ) + 1 - 4 * x) :=
    fun S x => Finset.prod_congr rfl fun j _ => by ring
  rw [hsub2', hsub2', hsub2', hsub2'] at hs2
  rw [cDelta, cDelta, hprod2_eq n d, hprod2_eq m d']
  rw [show (4 : ℚ) ^ n * (∏ r ∈ Finset.range (2 * n), (2 * (r : ℚ) + 1 + 4 * d)) *
        ((2 : ℚ) ^ n * ∏ j ∈ Finset.range n, (2 * (j : ℚ) + 1 - 4 * d)) =
      (8 : ℚ) ^ n * (∏ r ∈ Finset.range (2 * n), (2 * (r : ℚ) + 1 + 4 * d)) *
        (∏ j ∈ Finset.range n, (2 * (j : ℚ) + 1 - 4 * d)) by rw [← h42 n]; ring]
  rw [show (4 : ℚ) ^ m * (∏ r ∈ Finset.range (2 * m), (2 * (r : ℚ) + 1 + 4 * d')) *
        ((2 : ℚ) ^ m * ∏ j ∈ Finset.range m, (2 * (j : ℚ) + 1 - 4 * d')) =
      (8 : ℚ) ^ m * (∏ r ∈ Finset.range (2 * m), (2 * (r : ℚ) + 1 + 4 * d')) *
        (∏ j ∈ Finset.range m, (2 * (j : ℚ) + 1 - 4 * d')) by rw [← h42 m]; ring]
  rw [hs1, hs2, hf_nQ, h8, pow_add, pow_add]
  have h8m0 : (8 : ℚ) ^ m ≠ 0 := by positivity
  set P1 := ∏ i ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (i : ℚ) + 1 + 4 * d')
  set P2 := ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * d')
  set P3 := ∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1), (2 * (r : ℚ) + 1 + 4 * d)
  set P4 := ∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1), (2 * (j : ℚ) + 1 - 4 * d)
  set Q1 := ∏ s ∈ Finset.range (2 * m), (2 * (s : ℚ) + 1 + 4 * d')
  set Q2 := ∏ j ∈ Finset.range m, (2 * (j : ℚ) + 1 - 4 * d')
  have hp2m : (p : ℚ) ^ (2 * m) = ((p : ℚ) ^ m) ^ 2 := by rw [pow_mul']
  rw [hp2m]
  field_simp [hne1_p, hne2_p, hmf0, hgs0, hp0, h8m0]

lemma gammaK_congr_gamma0 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℕ} (ha : a < p)
    (K : ℕ) (hK : 1 ≤ K) (m : ℕ) :
    pCongr p K (cDelta (a + p * m) ((p ^ K : ℕ) : ℚ) / cDelta m ((p ^ (K - 1) : ℕ) : ℚ))
      (gamma0 p a m) := by
  have hpow : ((p ^ K : ℕ) : ℚ) = (p : ℚ) * ((p ^ (K - 1) : ℕ) : ℚ) := by
    have : p ^ K = p * p ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK]
    exact_mod_cast this
  have hne_nat : ∀ (e : ℕ) (s : ℕ), (2 * (s : ℚ) + 1 + 4 * (e : ℚ)) ≠ 0 ∧
      (2 * (s : ℚ) + 1 - 4 * (e : ℚ)) ≠ 0 := by
    intro e s
    refine ⟨by positivity, ?_⟩
    intro h0
    have hZ : (2 * (s : ℤ) + 1 - 4 * (e : ℤ)) = 0 := by exact_mod_cast h0
    omega
  have hK_eq := cDelta_ratio_formula hp hp2 ha m ((p ^ K : ℕ) : ℚ) ((p ^ (K - 1) : ℕ) : ℚ) hpow
    (fun s _ => (hne_nat (p ^ (K - 1)) s).1) (fun j _ => (hne_nat (p ^ (K - 1)) j).2)
  have h0_eq := cDelta_ratio_formula hp hp2 ha m 0 0 (by ring)
    (fun s _ => by simpa using (hne_nat 0 s).1) (fun j _ => by simpa using (hne_nat 0 j).2)
  dsimp only at hK_eq h0_eq
  rw [gamma0, ← cDelta_zero_d (a + p * m), ← cDelta_zero_d m, hK_eq, h0_eq]
  set n := a + p * m
  set q1 := (4 * a + p - 1) / (2 * p)
  set q2 := (2 * a + p - 1) / (2 * p)
  have hfac_p : ∀ (q : ℕ) (S : Finset ℕ) (f g : ℕ → ℚ),
      (q = 0 → S = ∅) →
      (∀ i ∈ S, IsPInt p (f i)) → (∀ i ∈ S, IsPInt p (g i)) →
      (∀ i ∈ S, pCongr p (K - 1) (f i) (g i)) →
      pCongr p K ((p : ℚ) ^ q * ∏ i ∈ S, f i) ((p : ℚ) ^ q * ∏ i ∈ S, g i) := by
    intro q S f g hq0 hf hg hfg
    rcases eq_or_ne q 0 with rfl | hqpos
    · rw [hq0 rfl]; exact pCongr_refl hp K _
    · have hprod := pCongr_prod hp S f g hf hg hfg
      have hmul := pCongr_mul_pow hp (s := q) (t := K - 1)
        (x := (p : ℚ) ^ q) (y := (∏ i ∈ S, f i) - (∏ i ∈ S, g i))
        (by rw [pCongr, sub_zero, div_self (pow_ne_zero q (Nat.cast_ne_zero.mpr hp.ne_zero))]; exact isPInt_one hp)
        (by simpa [pCongr, sub_zero] using hprod)
      have hle : K ≤ q + (K - 1) := by omega
      simpa [pCongr, mul_sub] using pCongr_of_le hp hle hmul
  have hp1_congr : pCongr p K
      ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (s : ℚ) + 1 + 4 * ((p ^ (K - 1) : ℕ) : ℚ)))
      ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (s : ℚ) + 1 + 4 * 0)) := by
    apply hfac_p
    · intro hq0; rw [hq0, add_zero, Finset.Ico_self]
    · intro s _; exact isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp s)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _))
    · intro s _; exact isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp s)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
    · intro s _
      rw [pCongr]
      have hsimp : (2 * (s : ℚ) + 1 + 4 * ((p ^ (K - 1) : ℕ) : ℚ) - (2 * (s : ℚ) + 1 + 4 * 0)) /
          (p : ℚ) ^ (K - 1) = 4 := by
        push_cast; have hp0 : ((p : ℚ) ^ (K - 1)) ≠ 0 := pow_ne_zero (K - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
        field_simp [hp0]; ring
      rw [hsimp]; exact isPInt_natCast hp 4
  have hp2_congr : pCongr p K
      ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * ((p ^ (K - 1) : ℕ) : ℚ)))
      ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * 0)) := by
    apply hfac_p
    · intro hq0; rw [hq0, add_zero, Finset.Ico_self]
    · intro j _; exact isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _))
    · intro j _; exact isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
    · intro j _
      rw [pCongr]
      have hsimp : (2 * (j : ℚ) + 1 - 4 * ((p ^ (K - 1) : ℕ) : ℚ) - (2 * (j : ℚ) + 1 - 4 * 0)) /
          (p : ℚ) ^ (K - 1) = -4 := by
        push_cast; have hp0 : ((p : ℚ) ^ (K - 1)) ≠ 0 := pow_ne_zero (K - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
        field_simp [hp0]; ring
      rw [hsimp]; exact isPInt_intCast hp (-4)
  have hf1_congr : pCongr p K
      (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1),
        (2 * (r : ℚ) + 1 + 4 * ((p ^ K : ℕ) : ℚ)))
      (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1),
        (2 * (r : ℚ) + 1 + 4 * 0)) := by
    apply pCongr_prod hp
    · intro r _; exact isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp r)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _))
    · intro r _; exact isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp r)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
    · intro r _
      rw [pCongr]
      have hsimp : (2 * (r : ℚ) + 1 + 4 * ((p ^ K : ℕ) : ℚ) - (2 * (r : ℚ) + 1 + 4 * 0)) /
          (p : ℚ) ^ K = 4 := by
        push_cast; have hp0 : ((p : ℚ) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
        field_simp [hp0]; ring
      rw [hsimp]; exact isPInt_natCast hp 4
  have hf2_congr : pCongr p K
      (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1),
        (2 * (j : ℚ) + 1 - 4 * ((p ^ K : ℕ) : ℚ)))
      (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1),
        (2 * (j : ℚ) + 1 - 4 * 0)) := by
    apply pCongr_prod hp
    · intro j _; exact isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _))
    · intro j _; exact isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
    · intro j _
      rw [pCongr]
      have hsimp : (2 * (j : ℚ) + 1 - 4 * ((p ^ K : ℕ) : ℚ) - (2 * (j : ℚ) + 1 - 4 * 0)) /
          (p : ℚ) ^ K = -4 := by
        push_cast; have hp0 : ((p : ℚ) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
        field_simp [hp0]; ring
      rw [hsimp]; exact isPInt_intCast hp (-4)
  have hA1 : IsPInt p ((8 : ℚ) ^ (n - m)) := isPInt_pow hp (isPInt_natCast hp 8) _
  have hB1 : IsPInt p ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1),
      (2 * (s : ℚ) + 1 + 4 * ((p ^ (K - 1) : ℕ) : ℚ))) :=
    isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
      (isPInt_prod hp _ _ fun s _ => isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp s)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _)))
  have hB2 : IsPInt p ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1),
      (2 * (s : ℚ) + 1 + 4 * 0)) :=
    isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
      (isPInt_prod hp _ _ fun s _ => isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp s)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp)))
  have hC1 : IsPInt p ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2),
      (2 * (j : ℚ) + 1 - 4 * ((p ^ (K - 1) : ℕ) : ℚ))) :=
    isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
      (isPInt_prod hp _ _ fun j _ => isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _)))
  have hC2 : IsPInt p ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2),
      (2 * (j : ℚ) + 1 - 4 * 0)) :=
    isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _)
      (isPInt_prod hp _ _ fun j _ => isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
        (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp)))
  have hD1 : IsPInt p (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1),
      (2 * (r : ℚ) + 1 + 4 * ((p ^ K : ℕ) : ℚ))) :=
    isPInt_prod hp _ _ fun r _ => isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp r)) (isPInt_one hp))
      (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_natCast hp _))
  have hD2 : IsPInt p (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1),
      (2 * (r : ℚ) + 1 + 4 * 0)) :=
    isPInt_prod hp _ _ fun r _ => isPInt_add hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp r)) (isPInt_one hp))
      (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
  have hE2 : IsPInt p (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1),
      (2 * (j : ℚ) + 1 - 4 * 0)) :=
    isPInt_prod hp _ _ fun j _ => isPInt_sub hp (isPInt_add hp (isPInt_mul hp (isPInt_natCast hp 2) (isPInt_natCast hp j)) (isPInt_one hp))
      (isPInt_mul hp (isPInt_natCast hp 4) (isPInt_zero hp))
  have h12 := pCongr_mul hp hA1 hB2 (pCongr_refl hp K _) hp1_congr
  have h123 := pCongr_mul hp (isPInt_mul hp hA1 hB1) hC2 h12 hp2_congr
  have h1234 := pCongr_mul hp (isPInt_mul hp (isPInt_mul hp hA1 hB1) hC1) hD2 h123 hf1_congr
  have hnum := pCongr_mul hp (isPInt_mul hp (isPInt_mul hp (isPInt_mul hp hA1 hB1) hC1) hD1) hE2 h1234 hf2_congr
  have hden_ndvd : ¬ p ∣ (gammaStar p n) ^ 3 := fun h => not_dvd_gammaStar hp n (hp.dvd_of_dvd_pow h)
  have hdiv : pCongr p K
      ((8 : ℚ) ^ (n - m) *
        ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (s : ℚ) + 1 + 4 * ((p ^ (K - 1) : ℕ) : ℚ))) *
        ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * ((p ^ (K - 1) : ℕ) : ℚ))) *
        (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1), (2 * (r : ℚ) + 1 + 4 * ((p ^ K : ℕ) : ℚ))) *
        (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1), (2 * (j : ℚ) + 1 - 4 * ((p ^ K : ℕ) : ℚ))) /
        ((gammaStar p n : ℚ) ^ 3))
      ((8 : ℚ) ^ (n - m) *
        ((p : ℚ) ^ q1 * ∏ s ∈ Finset.Ico (2 * m) (2 * m + q1), (2 * (s : ℚ) + 1 + 4 * 0)) *
        ((p : ℚ) ^ q2 * ∏ j ∈ Finset.Ico m (m + q2), (2 * (j : ℚ) + 1 - 4 * 0)) *
        (∏ r ∈ (Finset.range (2 * n)).filter (fun r => ¬ p ∣ 2 * r + 1), (2 * (r : ℚ) + 1 + 4 * 0)) *
        (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ 2 * j + 1), (2 * (j : ℚ) + 1 - 4 * 0)) /
        ((gammaStar p n : ℚ) ^ 3)) := by
    rw [pCongr, ← sub_div, div_right_comm]
    exact isPInt_div_nat hp hnum (by simpa using hden_ndvd)
  exact hdiv


noncomputable def FDelta (d : ℚ) : QSeries :=
  PowerSeries.mk fun k => cDelta k d

lemma FDelta_zero : FDelta 0 = PhiSer := by
  ext k; simp [FDelta, PhiSer, cDelta_zero_d]

lemma constantCoeff_FDelta (d : ℚ) : PowerSeries.constantCoeff (FDelta d) = 1 := by
  simp [FDelta, cDelta_zero_k]

noncomputable def expP (p : ℕ) (hp : p ≠ 0) (f : QSeries) : QSeries :=
  PowerSeries.expand p hp f

lemma coeff_expP (p : ℕ) (hp : p ≠ 0) (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (expP p hp f) = if p ∣ n then PowerSeries.coeff (n / p) f else 0 :=
  PowerSeries.coeff_expand p hp f

lemma constantCoeff_expP (p : ℕ) (hp : p ≠ 0) (f : QSeries) :
    PowerSeries.constantCoeff (expP p hp f) = PowerSeries.constantCoeff f :=
  PowerSeries.constantCoeff_expand p hp f

lemma expP_one (f : QSeries) : expP 1 one_ne_zero f = f := by
  ext n; rw [coeff_expP]; simp

lemma expP_mul (q : ℕ) (hq : q ≠ 0) (f g : QSeries) :
    expP q hq (f * g) = expP q hq f * expP q hq g :=
  map_mul (PowerSeries.expand q hq) f g

lemma expP_comp (p1 p2 : ℕ) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (f : QSeries) :
    expP p1 h1 (expP p2 h2 f) = expP (p1 * p2) (mul_ne_zero h1 h2) f := by
  ext n
  simp only [coeff_expP]
  by_cases hd1 : p1 ∣ n
  · rw [if_pos hd1]
    have hiff : p2 ∣ n / p1 ↔ p1 * p2 ∣ n := by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hm := Nat.mul_div_cancel' hd1
        rw [hq] at hm; linarith
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpos : 0 < p1 := Nat.pos_of_ne_zero h1
        rw [hq, show p1 * p2 * q = p1 * (p2 * q) by ring, Nat.mul_div_cancel_left _ hpos]
    by_cases hd2 : p2 ∣ n / p1
    · rw [if_pos hd2, if_pos (hiff.mp hd2), Nat.div_div_eq_div_mul]
    · rw [if_neg hd2, if_neg (fun h => hd2 (hiff.mpr h))]
  · rw [if_neg hd1, if_neg (fun h => hd1 (dvd_trans (dvd_mul_right p1 p2) h))]

lemma theta_expP (p : ℕ) (hp : p ≠ 0) (f : QSeries) :
    theta (expP p hp f) = PowerSeries.C (p : ℚ) * expP p hp (theta f) := by
  ext n
  rw [coeff_theta, coeff_expP, PowerSeries.coeff_C_mul, coeff_expP]
  split_ifs with hd
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    push_cast; ring
  · ring

def SeriesPInt (p : ℕ) (f : QSeries) : Prop :=
  ∀ n : ℕ, IsPInt p (PowerSeries.coeff n f)

def SeriesPCongr (p K : ℕ) (f g : QSeries) : Prop :=
  ∀ n : ℕ, pCongr p K (PowerSeries.coeff n f) (PowerSeries.coeff n g)

lemma seriesPInt_PhiSer {p : ℕ} (hp : p.Prime) : SeriesPInt p PhiSer := fun _ => by
  simp only [PhiSer, PowerSeries.coeff_mk]; exact isPInt_natCast hp _

lemma seriesPInt_FDelta {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (d : ℤ) :
    SeriesPInt p (FDelta (d : ℚ)) := fun n => by
  simp only [FDelta, PowerSeries.coeff_mk]; exact cDelta_isPInt hp hp2 n d

lemma seriesPInt_expP {p : ℕ} (hp : p.Prime) (q : ℕ) (hq : q ≠ 0) {f : QSeries}
    (hf : SeriesPInt p f) : SeriesPInt p (expP q hq f) := fun n => by
  rw [coeff_expP]
  split_ifs
  · exact hf _
  · exact isPInt_zero hp

lemma seriesPInt_mul {p : ℕ} (hp : p.Prime) {f g : QSeries}
    (hf : SeriesPInt p f) (hg : SeriesPInt p g) : SeriesPInt p (f * g) :=
  fun n => isPInt_coeff_mul hp hf hg n

lemma seriesPInt_inv {p : ℕ} (hp : p.Prime) {f : QSeries}
    (hf : SeriesPInt p f) (h0 : PowerSeries.constantCoeff f = 1) : SeriesPInt p f⁻¹ :=
  fun n => isPInt_coeff_inv hp hf h0 n

lemma seriesPCongr_refl {p : ℕ} (hp : p.Prime) (K : ℕ) (f : QSeries) :
    SeriesPCongr p K f f := fun _ => pCongr_refl hp K _

lemma seriesPCongr_symm {p : ℕ} (hp : p.Prime) {K : ℕ} {f g : QSeries}
    (h : SeriesPCongr p K f g) : SeriesPCongr p K g f := fun n => pCongr_symm hp (h n)

lemma seriesPCongr_trans {p : ℕ} (hp : p.Prime) {K : ℕ} {f g h : QSeries}
    (h1 : SeriesPCongr p K f g) (h2 : SeriesPCongr p K g h) : SeriesPCongr p K f h :=
  fun n => pCongr_trans hp (h1 n) (h2 n)

lemma seriesPCongr_of_le {p : ℕ} (hp : p.Prime) {K L : ℕ} (hKL : K ≤ L) {f g : QSeries}
    (h : SeriesPCongr p L f g) : SeriesPCongr p K f g := fun n => pCongr_of_le hp hKL (h n)

lemma seriesPCongr_mul {p : ℕ} (hp : p.Prime) {K : ℕ} {f1 g1 f2 g2 : QSeries}
    (hf1 : SeriesPInt p f1) (hg2 : SeriesPInt p g2)
    (h1 : SeriesPCongr p K f1 g1) (h2 : SeriesPCongr p K f2 g2) :
    SeriesPCongr p K (f1 * f2) (g1 * g2) := fun n => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact pCongr_sum hp _ _ _ fun x _ => pCongr_mul hp (hf1 x.1) (hg2 x.2) (h1 x.1) (h2 x.2)

lemma seriesPCongr_expP {p : ℕ} (hp : p.Prime) (q : ℕ) (hq : q ≠ 0) {K : ℕ} {f g : QSeries}
    (h : SeriesPCongr p K f g) : SeriesPCongr p K (expP q hq f) (expP q hq g) := fun n => by
  rw [coeff_expP, coeff_expP]
  split_ifs
  · exact h _
  · exact pCongr_refl hp K 0

lemma seriesPCongr_cancel_unit {p : ℕ} (hp : p.Prime) {K : ℕ} {u f g : QSeries}
    (hu : SeriesPInt p u) (hu0 : PowerSeries.constantCoeff u = 1)
    (h : SeriesPCongr p K (u * f) (u * g)) : SeriesPCongr p K f g := by
  have huinv : SeriesPInt p u⁻¹ := seriesPInt_inv hp hu hu0
  have hcancel : u⁻¹ * (u * f) = f := by
    rw [← mul_assoc, mul_comm u⁻¹ u, PowerSeries.mul_inv_cancel u (by rw [hu0]; norm_num), one_mul]
  have hcancel2 : u⁻¹ * (u * g) = g := by
    rw [← mul_assoc, mul_comm u⁻¹ u, PowerSeries.mul_inv_cancel u (by rw [hu0]; norm_num), one_mul]
  intro n
  have hm := congrArg (PowerSeries.coeff n) hcancel
  have hm2 := congrArg (PowerSeries.coeff n) hcancel2
  rw [← hm, ← hm2, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine pCongr_sum hp _ _ _ fun x _ => ?_
  rw [pCongr, ← mul_sub, mul_div_assoc]
  exact isPInt_mul hp (huinv x.1) (h x.2)

noncomputable def projMod (M r : ℕ) (f : QSeries) : QSeries :=
  PowerSeries.mk fun n => if n % M = r then PowerSeries.coeff n f else 0

lemma coeff_projMod (M r : ℕ) (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (projMod M r f) = if n % M = r then PowerSeries.coeff n f else 0 := by
  simp [projMod]

lemma seriesPInt_projMod {p : ℕ} (hp : p.Prime) (M r : ℕ) {f : QSeries} (hf : SeriesPInt p f) :
    SeriesPInt p (projMod M r f) := fun n => by
  rw [coeff_projMod]
  split_ifs
  · exact hf n
  · exact isPInt_zero hp

lemma seriesPCongr_projMod {p : ℕ} (hp : p.Prime) (M r : ℕ) {K : ℕ} {f g : QSeries}
    (h : SeriesPCongr p K f g) : SeriesPCongr p K (projMod M r f) (projMod M r g) := fun n => by
  rw [coeff_projMod, coeff_projMod]
  split_ifs
  · exact h n
  · exact pCongr_refl hp K 0

lemma projMod_mul_expP (M r : ℕ) (hM : M ≠ 0) (f g : QSeries) :
    projMod M r (f * expP M hM g) = projMod M r f * expP M hM g := by
  ext n
  rw [coeff_projMod, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  by_cases hnr : n % M = r
  · rw [if_pos hnr]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_projMod, coeff_expP]
    split_ifs with hd hxr
    · rfl
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have hmod : x.1 % M = n % M := by
        rw [← hx, hq, Nat.add_mul_mod_self_left]
      exact hxr (hmod.trans hnr)
    · ring
    · ring
  · rw [if_neg hnr]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_projMod, coeff_expP]
    split_ifs with hxr hd
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have hmod : n % M = x.1 % M := by
        rw [← hx, hq, Nat.add_mul_mod_self_left]
      exact hnr (hmod.trans hxr)
    · ring
    · ring
    · ring

lemma dwork_telescope {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (K : ℕ) (_hK : 1 ≤ K)
    (ih : ∀ j, 1 ≤ j → j < K →
      SeriesPCongr p j (FDelta ((p ^ j : ℕ) : ℚ) * expP p hp.ne_zero PhiSer)
        (PhiSer * expP p hp.ne_zero (FDelta ((p ^ (j - 1) : ℕ) : ℚ))))
    (s : ℕ) (hs : s < K) (r : ℕ) :
    SeriesPCongr p (K - s)
      (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) * PhiSer)
      (projMod (p ^ s) r PhiSer * FDelta ((p ^ (K - 1) : ℕ) : ℚ)) := by
  have hps_ne : ∀ t : ℕ, p ^ t ≠ 0 := fun t => pow_ne_zero t hp.ne_zero
  have hstep : ∀ t : ℕ, t < K →
      SeriesPCongr p (K - t)
        (FDelta ((p ^ (K - 1) : ℕ) : ℚ) * expP (p ^ t) (hps_ne t) PhiSer)
        (PhiSer * expP (p ^ t) (hps_ne t) (FDelta ((p ^ (K - 1 - t) : ℕ) : ℚ))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hexp0 : ∀ f : QSeries, expP (p ^ 0) (hps_ne 0) f = f := fun f => by
        ext k; rw [coeff_expP]; simp
      simp only [Nat.sub_zero, hexp0]
      rw [mul_comm]
      exact seriesPCongr_refl hp K _
    | succ t iht =>
      intro ht
      have ht_lt : t < K := by omega
      have hprev := seriesPCongr_of_le hp (by omega : K - (t + 1) ≤ K - t) (iht ht_lt)
      set j := K - 1 - t
      have hj1 : 1 ≤ j := by omega
      have hjK : j < K := by omega
      have hj_eq : j = K - (t + 1) := by omega
      have hbase := ih j hj1 hjK
      have hexp := seriesPCongr_expP hp (p ^ t) (hps_ne t) hbase
      rw [expP_mul, expP_mul] at hexp
      have hcomp1 : expP (p ^ t) (hps_ne t) (expP p hp.ne_zero PhiSer) =
          expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer := by
        rw [expP_comp]; congr 1
      have hcomp2 : expP (p ^ t) (hps_ne t) (expP p hp.ne_zero (FDelta ((p ^ (j - 1) : ℕ) : ℚ))) =
          expP (p ^ (t + 1)) (hps_ne (t + 1)) (FDelta ((p ^ (K - 1 - (t + 1)) : ℕ) : ℚ)) := by
        rw [expP_comp, show j - 1 = K - 1 - (t + 1) by omega]; congr 1
      rw [hcomp1, hcomp2] at hexp
      have hexp' := seriesPCongr_of_le hp (by omega : K - (t + 1) ≤ j) hexp
      have hPhi_int := seriesPInt_PhiSer hp
      have hFt_int : SeriesPInt p (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) := by
        simpa using seriesPInt_FDelta hp hp2 (p ^ (K - 1) : ℕ)
      have hFjm1_int : SeriesPInt p (FDelta ((p ^ (K - 1 - (t + 1)) : ℕ) : ℚ)) := by
        simpa using seriesPInt_FDelta hp hp2 (p ^ (K - 1 - (t + 1)) : ℕ)
      have h1 := seriesPCongr_mul hp
        (seriesPInt_mul hp hFt_int (seriesPInt_expP hp _ _ hPhi_int))
        (seriesPInt_expP hp _ _ hPhi_int)
        hprev (seriesPCongr_refl hp (K - (t + 1)) (expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer))
      have h2 := seriesPCongr_mul hp hPhi_int
        (seriesPInt_mul hp (seriesPInt_expP hp _ _ hPhi_int) (seriesPInt_expP hp _ _ hFjm1_int))
        (seriesPCongr_refl hp (K - (t + 1)) PhiSer) hexp'
      have htr : SeriesPCongr p (K - (t + 1))
          (expP (p ^ t) (hps_ne t) PhiSer *
            (FDelta ((p ^ (K - 1) : ℕ) : ℚ) * expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer))
          (expP (p ^ t) (hps_ne t) PhiSer *
            (PhiSer * expP (p ^ (t + 1)) (hps_ne (t + 1)) (FDelta ((p ^ (K - 1 - (t + 1)) : ℕ) : ℚ)))) := by
        have hrew1 : expP (p ^ t) (hps_ne t) PhiSer *
            (FDelta ((p ^ (K - 1) : ℕ) : ℚ) * expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer) =
            (FDelta ((p ^ (K - 1) : ℕ) : ℚ) * expP (p ^ t) (hps_ne t) PhiSer) *
              expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer := by ring
        have hrew2 : (PhiSer * expP (p ^ t) (hps_ne t) (FDelta ((p ^ j : ℕ) : ℚ))) *
            expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer =
            PhiSer * (expP (p ^ t) (hps_ne t) (FDelta ((p ^ j : ℕ) : ℚ)) *
              expP (p ^ (t + 1)) (hps_ne (t + 1)) PhiSer) := by ring
        have hrew3 : PhiSer * (expP (p ^ t) (hps_ne t) PhiSer *
            expP (p ^ (t + 1)) (hps_ne (t + 1)) (FDelta ((p ^ (K - 1 - (t + 1)) : ℕ) : ℚ))) =
            expP (p ^ t) (hps_ne t) PhiSer *
            (PhiSer * expP (p ^ (t + 1)) (hps_ne (t + 1)) (FDelta ((p ^ (K - 1 - (t + 1)) : ℕ) : ℚ))) := by
          ring
        rw [hrew1]
        refine seriesPCongr_trans hp h1 ?_
        rw [hrew2, ← hrew3]
        exact h2
      exact seriesPCongr_cancel_unit hp (seriesPInt_expP hp _ _ hPhi_int)
        (by rw [constantCoeff_expP, constantCoeff_PhiSer]) htr
  have hs_rel := hstep s hs
  have hs_proj := seriesPCongr_projMod hp (p ^ s) r hs_rel
  rw [projMod_mul_expP (p ^ s) r (hps_ne s), projMod_mul_expP (p ^ s) r (hps_ne s)] at hs_proj
  have hPhi_int := seriesPInt_PhiSer hp
  have hFK_int : SeriesPInt p (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) := by
    simpa using seriesPInt_FDelta hp hp2 (p ^ (K - 1) : ℕ)
  have hFs_int : SeriesPInt p (FDelta ((p ^ (K - 1 - s) : ℕ) : ℚ)) := by
    simpa using seriesPInt_FDelta hp hp2 (p ^ (K - 1 - s) : ℕ)
  have hA := seriesPCongr_mul hp
    (seriesPInt_mul hp (seriesPInt_projMod hp _ _ hFK_int) (seriesPInt_expP hp _ _ hPhi_int))
    hPhi_int
    hs_proj (seriesPCongr_refl hp (K - s) PhiSer)
  have hB := seriesPCongr_mul hp
    (seriesPInt_projMod hp _ _ hPhi_int)
    (seriesPInt_mul hp hFK_int (seriesPInt_expP hp _ _ hPhi_int))
    (seriesPCongr_refl hp (K - s) (projMod (p ^ s) r PhiSer))
    (seriesPCongr_symm hp hs_rel)
  have hcomb : SeriesPCongr p (K - s)
      (expP (p ^ s) (hps_ne s) PhiSer * (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) * PhiSer))
      (expP (p ^ s) (hps_ne s) PhiSer * (projMod (p ^ s) r PhiSer * FDelta ((p ^ (K - 1) : ℕ) : ℚ))) := by
    have h1 : expP (p ^ s) (hps_ne s) PhiSer * (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) * PhiSer) =
        (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) * expP (p ^ s) (hps_ne s) PhiSer) * PhiSer := by ring
    have h2 : (projMod (p ^ s) r PhiSer * expP (p ^ s) (hps_ne s) (FDelta ((p ^ (K - 1 - s) : ℕ) : ℚ))) * PhiSer =
        projMod (p ^ s) r PhiSer * (PhiSer * expP (p ^ s) (hps_ne s) (FDelta ((p ^ (K - 1 - s) : ℕ) : ℚ))) := by ring
    have h3 : projMod (p ^ s) r PhiSer * (FDelta ((p ^ (K - 1) : ℕ) : ℚ) * expP (p ^ s) (hps_ne s) PhiSer) =
        expP (p ^ s) (hps_ne s) PhiSer * (projMod (p ^ s) r PhiSer * FDelta ((p ^ (K - 1) : ℕ) : ℚ)) := by ring
    rw [h1]
    refine seriesPCongr_trans hp hA ?_
    rw [h2, ← h3]
    exact hB
  exact seriesPCongr_cancel_unit hp (seriesPInt_expP hp _ _ hPhi_int)
    (by rw [constantCoeff_expP, constantCoeff_PhiSer]) hcomb

lemma dwork_main {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ K : ℕ, 1 ≤ K →
      SeriesPCongr p K (FDelta ((p ^ K : ℕ) : ℚ) * expP p hp.ne_zero PhiSer)
        (PhiSer * expP p hp.ne_zero (FDelta ((p ^ (K - 1) : ℕ) : ℚ))) := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro hK n
    set a := n % p
    set N := n / p
    have ha : a < p := Nat.mod_lt n hp.pos
    have hn_eq : n = a + p * N := by
      dsimp [a, N]; have := Nat.div_add_mod n p; linarith
    have hcoeff_mul_expP : ∀ (f g : QSeries),
        PowerSeries.coeff n (f * expP p hp.ne_zero g) =
          ∑ b ∈ Finset.range (N + 1),
            PowerSeries.coeff (a + p * b) f * PowerSeries.coeff (N - b) g := by
      intro f g
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (expP p hp.ne_zero g))]
      have hfilt :
          ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) (expP p hp.ne_zero g) =
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => p ∣ n - i),
            PowerSeries.coeff i f * PowerSeries.coeff ((n - i) / p) g := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_expP]; split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        have : i / p ≤ n / p := Nat.div_le_div_right (by omega)
        dsimp [N]; omega
      · intro i1 hi1 i2 hi2 hdiv
        simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
        have hmod1 : i1 % p = a := by
          obtain ⟨q, hq⟩ := hi1.2
          have : n = p * q + i1 := by omega
          dsimp [a]; rw [this, Nat.mul_add_mod]
        have hmod2 : i2 % p = a := by
          obtain ⟨q, hq⟩ := hi2.2
          have : n = p * q + i2 := by omega
          dsimp [a]; rw [this, Nat.mul_add_mod]
        rw [← Nat.div_add_mod i1 p, ← Nat.div_add_mod i2 p, hdiv, hmod1, hmod2]
      · intro b hb
        rw [Finset.mem_range] at hb
        refine ⟨a + p * b, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          have hle : a + p * b ≤ n := by
            rw [hn_eq]; have : p * b ≤ p * N := Nat.mul_le_mul_left p (by omega); omega
          refine ⟨by omega, ⟨N - b, ?_⟩⟩
          rw [hn_eq, Nat.mul_sub_left_distrib]
          have : p * b ≤ p * N := Nat.mul_le_mul_left p (by omega)
          omega
        · rw [show a + p * b = p * b + a by ring, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt ha, add_zero]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨q, hq⟩ := hi.2
        have hmod : i % p = a := by
          have : n = p * q + i := by omega
          dsimp [a]; rw [this, Nat.mul_add_mod]
        have hi_eq : i = a + p * (i / p) := by
          have := Nat.div_add_mod i p; linarith
        have hq_eq : q = N - i / p := by
          have hni : n = i + p * q := by omega
          have h1 : p * (i / p) + p * q = p * N := by linarith
          have h2 : i / p + q = N := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
          omega
        have hdiv : (n - i) / p = N - i / p := by
          rw [hq, Nat.mul_div_cancel_left q hp.pos, hq_eq]
        rw [hdiv, ← hi_eq]
    rw [hcoeff_mul_expP, hcoeff_mul_expP]
    set D : ℕ → ℚ := fun b =>
      cDelta b ((p ^ (K - 1) : ℕ) : ℚ) * (cCoeff (N - b) : ℚ) -
      (cCoeff b : ℚ) * cDelta (N - b) ((p ^ (K - 1) : ℕ) : ℚ)
    have hstep1 : pCongr p K
        (∑ b ∈ Finset.range (N + 1),
          PowerSeries.coeff (a + p * b) (FDelta ((p ^ K : ℕ) : ℚ)) * PowerSeries.coeff (N - b) PhiSer)
        (∑ b ∈ Finset.range (N + 1),
          gamma0 p a b * cDelta b ((p ^ (K - 1) : ℕ) : ℚ) * (cCoeff (N - b) : ℚ)) := by
      refine pCongr_sum hp _ _ _ fun b _ => ?_
      simp only [FDelta, PhiSer, PowerSeries.coeff_mk]
      have hne : cDelta b ((p ^ (K - 1) : ℕ) : ℚ) ≠ 0 := cDelta_ne_zero_of_nat b (p ^ (K - 1))
      have hrew : cDelta (a + p * b) ((p ^ K : ℕ) : ℚ) * (cCoeff (N - b) : ℚ) =
          (cDelta (a + p * b) ((p ^ K : ℕ) : ℚ) / cDelta b ((p ^ (K - 1) : ℕ) : ℚ)) *
            (cDelta b ((p ^ (K - 1) : ℕ) : ℚ) * (cCoeff (N - b) : ℚ)) := by
        field_simp [hne]
      rw [hrew, mul_assoc (gamma0 p a b)]
      have hprod_int : IsPInt p (cDelta b ((p ^ (K - 1) : ℕ) : ℚ) * (cCoeff (N - b) : ℚ)) :=
        isPInt_mul hp (by simpa using cDelta_isPInt hp hp2 b (p ^ (K - 1) : ℕ)) (isPInt_natCast hp _)
      have hgam_int : IsPInt p (cDelta (a + p * b) ((p ^ K : ℕ) : ℚ) / cDelta b ((p ^ (K - 1) : ℕ) : ℚ)) := by
        have hcg := gammaK_congr_gamma0 hp hp2 ha K hK b
        rw [pCongr] at hcg
        have hsub : cDelta (a + p * b) ((p ^ K : ℕ) : ℚ) / cDelta b ((p ^ (K - 1) : ℕ) : ℚ) =
            gamma0 p a b +
              ((cDelta (a + p * b) ((p ^ K : ℕ) : ℚ) / cDelta b ((p ^ (K - 1) : ℕ) : ℚ) -
                gamma0 p a b) / (p : ℚ) ^ K) * (p : ℚ) ^ K := by
          have hp0 : (p : ℚ) ^ K ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
          field_simp [hp0]; ring
        rw [hsub]
        exact isPInt_add hp (gamma0_isPInt hp ha b)
          (isPInt_mul hp hcg (isPInt_pow hp (isPInt_natCast hp p) K))
      exact pCongr_mul hp hgam_int hprod_int (gammaK_congr_gamma0 hp hp2 ha K hK b) (pCongr_refl hp K _)
    have hRHS_eq :
        ∑ b ∈ Finset.range (N + 1),
          PowerSeries.coeff (a + p * b) PhiSer * PowerSeries.coeff (N - b) (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) =
        ∑ b ∈ Finset.range (N + 1),
          gamma0 p a b * (cCoeff b : ℚ) * cDelta (N - b) ((p ^ (K - 1) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [PhiSer, FDelta, PowerSeries.coeff_mk, gamma0]
      have hcb0 : (cCoeff b : ℚ) ≠ 0 := by
        have hpos : 0 < cCoeff b := by
          simp only [cCoeff]
          exact Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (Nat.choose_pos (by omega)) 2)
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      field_simp [hcb0]
    rw [hRHS_eq]
    refine pCongr_trans hp hstep1 ?_
    rw [pCongr, ← Finset.sum_sub_distrib]
    have hD_rew :
        ∑ b ∈ Finset.range (N + 1),
          (gamma0 p a b * cDelta b ((p ^ (K - 1) : ℕ) : ℚ) * (cCoeff (N - b) : ℚ) -
           gamma0 p a b * (cCoeff b : ℚ) * cDelta (N - b) ((p ^ (K - 1) : ℕ) : ℚ)) =
        ∑ b ∈ Finset.range (N + 1), gamma0 p a b * D b := by
      refine Finset.sum_congr rfl fun b _ => by dsimp [D]; ring
    rw [hD_rew, ← sub_zero (∑ b ∈ Finset.range (N + 1), gamma0 p a b * D b)]
    change pCongr p K (∑ b ∈ Finset.range (N + 1), gamma0 p a b * D b) 0
    have hD_int : ∀ b, IsPInt p (D b) := fun b =>
      isPInt_sub hp
        (isPInt_mul hp (by simpa using cDelta_isPInt hp hp2 b (p ^ (K - 1) : ℕ)) (isPInt_natCast hp _))
        (isPInt_mul hp (isPInt_natCast hp _) (by simpa using cDelta_isPInt hp hp2 (N - b) (p ^ (K - 1) : ℕ)))
    have hstep2 : pCongr p K
        (∑ b ∈ Finset.range (N + 1), gamma0 p a b * D b)
        (∑ b ∈ Finset.range (N + 1), gamma0 p a (b % p ^ (K - 1)) * D b) := by
      refine pCongr_sum hp _ _ _ fun b _ => ?_
      exact pCongr_mul hp (gamma0_isPInt hp ha b) (hD_int b)
        (gamma0_congr_mod_rem hp ha K hK b) (pCongr_refl hp K _)
    refine pCongr_trans hp hstep2 ?_
    have htele : ∀ b, gamma0 p a (b % p ^ (K - 1)) =
        gamma0 p a 0 + ∑ s ∈ Finset.Ico 1 K,
          (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) := by
      intro b
      have h0 : b % p ^ 0 = 0 := by rw [pow_zero, Nat.mod_one]
      have hind : ∀ t : ℕ, 1 ≤ t →
          gamma0 p a 0 + ∑ s ∈ Finset.Ico 1 t,
            (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) =
          gamma0 p a (b % p ^ (t - 1)) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t iht =>
          rcases eq_or_ne t 0 with rfl | ht0
          · simp [Nat.mod_one]
          · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
            have hIco : Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have hprev := iht ht1
            simp only [Nat.add_sub_cancel] at hprev ⊢
            linarith
      exact (hind K hK).symm
    have hsumD0 : ∑ b ∈ Finset.range (N + 1), D b = 0 := by
      have hsym : ∑ b ∈ Finset.range (N + 1), D b = ∑ b ∈ Finset.range (N + 1), D (N - b) := by
        refine Finset.sum_bij (fun b _ => N - b) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        · intro b1 hb1 b2 hb2 h; rw [Finset.mem_range] at hb1 hb2; omega
        · intro b hb; rw [Finset.mem_range] at hb; exact ⟨N - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro b hb; rw [Finset.mem_range] at hb; rw [Nat.sub_sub_self (by omega : b ≤ N)]
      have hneg : ∀ b ∈ Finset.range (N + 1), D (N - b) = -D b := by
        intro b hb; rw [Finset.mem_range] at hb
        dsimp [D]; rw [Nat.sub_sub_self (by omega : b ≤ N)]; ring
      have h2 : ∑ b ∈ Finset.range (N + 1), D b = - ∑ b ∈ Finset.range (N + 1), D b := by
        calc ∑ b ∈ Finset.range (N + 1), D b
            = ∑ b ∈ Finset.range (N + 1), D (N - b) := hsym
          _ = ∑ b ∈ Finset.range (N + 1), -D b := Finset.sum_congr rfl hneg
          _ = - ∑ b ∈ Finset.range (N + 1), D b := by rw [Finset.sum_neg_distrib]
      linarith
    have hswap :
        ∑ b ∈ Finset.range (N + 1), gamma0 p a (b % p ^ (K - 1)) * D b =
        ∑ s ∈ Finset.Ico 1 K,
          ∑ b ∈ Finset.range (N + 1),
            (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) * D b := by
      have h1 : ∑ b ∈ Finset.range (N + 1), gamma0 p a (b % p ^ (K - 1)) * D b =
          gamma0 p a 0 * (∑ b ∈ Finset.range (N + 1), D b) +
          ∑ b ∈ Finset.range (N + 1), ∑ s ∈ Finset.Ico 1 K,
            (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) * D b := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [htele b, add_mul, Finset.sum_mul]
      rw [h1, hsumD0, mul_zero, zero_add, Finset.sum_comm]
    rw [hswap]
    have hzero_sum : (0 : ℚ) = ∑ _s ∈ Finset.Ico 1 K, (0 : ℚ) := by simp
    rw [hzero_sum]
    refine pCongr_sum hp _ _ _ fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hgroup :
        ∑ b ∈ Finset.range (N + 1),
          (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) * D b =
        ∑ r ∈ Finset.range (p ^ s),
          (gamma0 p a r - gamma0 p a (r % p ^ (s - 1))) *
            ∑ b ∈ (Finset.range (N + 1)).filter (fun b => b % p ^ s = r), D b := by
      have hpart := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.range (N + 1)) (t := Finset.range (p ^ s))
        (g := fun b => b % p ^ s)
        (f := fun b => (gamma0 p a (b % p ^ s) - gamma0 p a (b % p ^ (s - 1))) * D b)
        (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hps_pos))).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_filter] at hb
      have hmod_sub : b % p ^ (s - 1) = r % p ^ (s - 1) := by
        rw [← hb.2, Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow p (by omega : s - 1 ≤ s))]
      rw [hb.2, hmod_sub]
    rw [hgroup]
    have hzero_r : (0 : ℚ) = ∑ _r ∈ Finset.range (p ^ s), (0 : ℚ) := by simp
    rw [hzero_r]
    refine pCongr_sum hp _ _ _ fun r _ => ?_
    have hfac1 : pCongr p s (gamma0 p a r - gamma0 p a (r % p ^ (s - 1))) 0 := by
      simpa [pCongr, sub_zero] using gamma0_congr_mod_rem hp ha s hs.1 r
    have hfac2 : pCongr p (K - s)
        (∑ b ∈ (Finset.range (N + 1)).filter (fun b => b % p ^ s = r), D b) 0 := by
      have htele_s := dwork_telescope hp hp2 K hK (fun j hj1 hjK => ih j hjK hj1) s hs.2 r N
      have heq_D :
          ∑ b ∈ (Finset.range (N + 1)).filter (fun b => b % p ^ s = r), D b =
          PowerSeries.coeff N (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ)) * PhiSer) -
          PowerSeries.coeff N (projMod (p ^ s) r PhiSer * FDelta ((p ^ (K - 1) : ℕ) : ℚ)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (projMod (p ^ s) r (FDelta ((p ^ (K - 1) : ℕ) : ℚ))) *
              PowerSeries.coeff j PhiSer),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (projMod (p ^ s) r PhiSer) *
              PowerSeries.coeff j (FDelta ((p ^ (K - 1) : ℕ) : ℚ))),
          ← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [coeff_projMod, FDelta, PhiSer, PowerSeries.coeff_mk, D]
        split_ifs <;> ring
      rw [heq_D]
      simpa [pCongr, sub_zero] using htele_s
    have hprod := pCongr_mul_pow hp hfac1 hfac2
    rwa [Nat.add_sub_cancel' (le_of_lt hs.2)] at hprod

noncomputable def cDeltaPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((4 : ℚ) ^ k / (k.factorial : ℚ) ^ 3) *
    (∏ r ∈ Finset.range (2 * k), (Polynomial.C (2 * (r : ℚ) + 1) + Polynomial.C 4 * Polynomial.X)) *
    (∏ j ∈ Finset.range k, (Polynomial.C (4 * (j : ℚ) + 2) - Polynomial.C 8 * Polynomial.X))

lemma eval_cDeltaPoly (k : ℕ) (d : ℚ) : (cDeltaPoly k).eval d = cDelta k d := by
  simp only [cDeltaPoly, cDelta, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
  ring

lemma coeff_zero_cDeltaPoly (k : ℕ) : (cDeltaPoly k).coeff 0 = (cCoeff k : ℚ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_cDeltaPoly, cDelta_zero_d]

lemma coeff_one_cDeltaPoly (k : ℕ) : (cDeltaPoly k).coeff 1 = -16 * hHarm k * (cCoeff k : ℚ) := by
  induction k with
  | zero => simp [cDeltaPoly, hHarm_zero, Polynomial.coeff_one]
  | succ k ih =>
    set Qk : Polynomial ℚ :=
      (Polynomial.C (4 * (k : ℚ) + 1) + Polynomial.C 4 * Polynomial.X) *
      (Polynomial.C (4 * (k : ℚ) + 3) + Polynomial.C 4 * Polynomial.X) *
      (Polynomial.C (4 * (k : ℚ) + 2) - Polynomial.C 8 * Polynomial.X)
    have hQk_eq : Qk =
        Polynomial.C (2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) +
        Polynomial.C 8 * Polynomial.X +
        Polynomial.C (-192 * (k : ℚ) - 96) * Polynomial.X ^ 2 +
        Polynomial.C (-128) * Polynomial.X ^ 3 := by
      dsimp [Qk]
      simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
      ring
    have hQk0 : Qk.coeff 0 = 2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) := by
      rw [hQk_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, Polynomial.coeff_X_pow]
      norm_num
    have hQk1 : Qk.coeff 1 = 8 := by
      rw [hQk_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_one, Polynomial.coeff_X_pow]
      norm_num
    have hstep : cDeltaPoly (k + 1) =
        Polynomial.C (4 / (((k : ℚ) + 1) ^ 3)) * (cDeltaPoly k * Qk) := by
      have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hc : (4 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) ^ 3 =
          (4 / (((k : ℚ) + 1) ^ 3)) * ((4 : ℚ) ^ k / (k.factorial : ℚ) ^ 3) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_pow]
        push_cast
        field_simp [hfk, hk1]
      rw [cDeltaPoly, cDeltaPoly, hc, map_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast
      have h1 : (2 * (2 * (k : ℚ)) + 1) = 4 * (k : ℚ) + 1 := by ring
      have h2 : (2 * (2 * (k : ℚ) + 1) + 1) = 4 * (k : ℚ) + 3 := by ring
      rw [h1, h2]
      dsimp [Qk]; ring
    rw [hstep, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (cDeltaPoly k).coeff i * Qk.coeff j),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_cDeltaPoly, ih, hQk0, hQk1, hHarm_succ]
    have hc : (((k + 1 : ℕ) : ℚ) ^ 3) * (cCoeff (k + 1) : ℚ) =
        8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * (cCoeff k : ℚ) := by
      exact_mod_cast cCoeff_succ k
    push_cast at hc
    have hk1 : ((k : ℚ) + 1) ^ 3 ≠ 0 := by positivity
    have hnz : 4 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) ≠ 0 := by positivity
    have hck : (cCoeff k : ℚ) =
        (((k : ℚ) + 1) ^ 3 * (cCoeff (k + 1) : ℚ)) /
          (8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) := by
      field_simp [hnz]; linarith
    rw [hck]
    field_simp [hk1, hnz]
    ring

lemma QSer_dwork_diff_isPInt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    SeriesPInt p (QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) := by
  have hnum : SeriesPInt p
      (HcalSer * expP p hp.ne_zero PhiSer -
        PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer)) := by
    intro n
    let Pn : Polynomial ℚ :=
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (cDeltaPoly x.1 * Polynomial.C (if p ∣ x.2 then (cCoeff (x.2 / p) : ℚ) else 0) -
          Polynomial.C (cCoeff x.1 : ℚ) *
            if p ∣ x.2 then (cDeltaPoly (x.2 / p)).comp (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X) else 0)
    have hPn_eval : ∀ d : ℚ,
        Pn.eval d =
          PowerSeries.coeff n (FDelta d * expP p hp.ne_zero PhiSer) -
          PowerSeries.coeff n (PhiSer * expP p hp.ne_zero (FDelta (d / (p : ℚ)))) := by
      intro d
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
      dsimp [Pn]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_cDeltaPoly,
        FDelta, PhiSer, PowerSeries.coeff_mk, coeff_expP]
      split_ifs
      · rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          eval_cDeltaPoly, inv_mul_eq_div]
      · simp
    have hPn0 : Pn.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hPn_eval 0, zero_div, FDelta_zero, sub_self]
    have hPn1 : Pn.coeff 1 =
        -16 * PowerSeries.coeff n
          (HcalSer * expP p hp.ne_zero PhiSer -
            PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer)) := by
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      dsimp [Pn]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
        coeff_one_cDeltaPoly, HcalSer, PhiSer, PowerSeries.coeff_mk, coeff_expP]
      split_ifs with hd
      · have hcomp1 : ((cDeltaPoly (x.2 / p)).comp (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X)).coeff 1 =
            (p : ℚ)⁻¹ * (cDeltaPoly (x.2 / p)).coeff 1 := by
          rw [Polynomial.comp_C_mul_X_coeff]
          simp [mul_comm]
        rw [hcomp1, coeff_one_cDeltaPoly]
        ring
      · simp
    let D : ℕ := ∏ i ∈ Finset.range (Pn.natDegree + 1), (Pn.coeff i).den
    have hD0 : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (Pn.coeff i).den_nz
    let K : ℕ := D.factorization p + 1
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hPK_int : IsPInt p (Pn.eval ((p ^ K : ℕ) : ℚ) / (p : ℚ) ^ K) := by
      have hdm := dwork_main hp hp2 K hK1 n
      rw [pCongr] at hdm
      have hdiv_p : ((p ^ K : ℕ) : ℚ) / (p : ℚ) = ((p ^ (K - 1) : ℕ) : ℚ) := by
        have h1 : p ^ K = p * p ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have h1Q : ((p ^ K : ℕ) : ℚ) = (p : ℚ) * ((p ^ (K - 1) : ℕ) : ℚ) := by exact_mod_cast h1
        rw [h1Q, mul_div_cancel_left₀ _ hp0]
      rw [hPn_eval, hdiv_p]
      exact hdm
    have hhp0 : (p : ℚ) ^ K ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hexpand : Pn.eval ((p ^ K : ℕ) : ℚ) / (p : ℚ) ^ K =
        Pn.coeff 1 + ∑ i ∈ Finset.Ico 2 (Pn.natDegree + 1),
          Pn.coeff i * ((p : ℚ) ^ K) ^ (i - 1) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      rcases Nat.eq_zero_or_pos Pn.natDegree with hd0 | hdpos
      · rw [hd0]
        have h1 : Pn.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hPn0, h1]
      · have hsplit : Finset.range (Pn.natDegree + 1) =
            insert 0 (insert 1 (Finset.Ico 2 (Pn.natDegree + 1))) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [hPn0, zero_mul, zero_div, zero_add, pow_one, Nat.cast_pow,
          mul_div_cancel_right₀ _ hhp0]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hpow : ((p : ℚ) ^ K) ^ i = ((p : ℚ) ^ K) ^ (i - 1) * (p : ℚ) ^ K := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
        rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hhp0]
    have htail_int : IsPInt p
        (∑ i ∈ Finset.Ico 2 (Pn.natDegree + 1), Pn.coeff i * ((p : ℚ) ^ K) ^ (i - 1)) := by
      refine isPInt_sum hp _ _ fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hden_dvd : (Pn.coeff i).den ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi.2)
      have hv_le : (Pn.coeff i).den.factorization p ≤ D.factorization p :=
        (Nat.factorization_le_iff_dvd (Pn.coeff i).den_nz hD0).mpr hden_dvd p
      have hK_ge : (Pn.coeff i).den.factorization p ≤ K * (i - 1) := by
        have : 1 ≤ i - 1 := by omega
        have : K ≤ K * (i - 1) := Nat.le_mul_of_pos_right K (by omega)
        dsimp [K] at this ⊢; omega
      set v := (Pn.coeff i).den.factorization p
      obtain ⟨c, hc⟩ := Nat.ordProj_dvd (Pn.coeff i).den p
      have hc_ndvd : ¬ p ∣ c := by
        intro hpc
        obtain ⟨t, ht⟩ := hpc
        have hpow1 : p ^ (v + 1) ∣ (Pn.coeff i).den := ⟨t, by rw [hc, ht, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (Pn.coeff i).den_nz).mp hpow1
        omega
      rw [isPInt_iff_exists hp]
      refine ⟨(Pn.coeff i).num * ((p ^ (K * (i - 1) - v) : ℕ) : ℤ), c, hc_ndvd, ?_⟩
      have hdenQ : ((Pn.coeff i).den : ℚ) = (p : ℚ) ^ v * (c : ℚ) := by exact_mod_cast hc
      have hpowQ : ((p : ℚ) ^ K) ^ (i - 1) = (p : ℚ) ^ v * ((p ^ (K * (i - 1) - v) : ℕ) : ℚ) := by
        rw [← pow_mul, Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hK_ge]
      have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hc_ndvd (by rw [h]; exact dvd_zero p))
      nth_rw 1 [← Rat.num_div_den (Pn.coeff i)]
      rw [hdenQ, hpowQ]
      push_cast
      field_simp [hpv0, hc0]
    have hPn1_int : IsPInt p (Pn.coeff 1) := by
      have hsub : Pn.coeff 1 = Pn.eval ((p ^ K : ℕ) : ℚ) / (p : ℚ) ^ K -
          ∑ i ∈ Finset.Ico 2 (Pn.natDegree + 1), Pn.coeff i * ((p : ℚ) ^ K) ^ (i - 1) := by
        linarith
      rw [hsub]
      exact isPInt_sub hp hPK_int htail_int
    rw [hPn1] at hPn1_int
    have hp16 : ¬ p ∣ 16 := by
      intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h)))
    have hdiv := isPInt_neg hp (isPInt_div_nat hp hPn1_int hp16)
    have hsimp : -(-16 * PowerSeries.coeff n
        (HcalSer * expP p hp.ne_zero PhiSer -
          PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer)) / (16 : ℕ)) =
        PowerSeries.coeff n
          (HcalSer * expP p hp.ne_zero PhiSer -
            PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer)) := by
      push_cast; ring
    rwa [hsimp] at hdiv
  have hPhi := seriesPInt_PhiSer hp
  have hunit : SeriesPInt p (PhiSer * expP p hp.ne_zero PhiSer) :=
    seriesPInt_mul hp hPhi (seriesPInt_expP hp p hp.ne_zero hPhi)
  have hu0 : PowerSeries.constantCoeff (PhiSer * expP p hp.ne_zero PhiSer) = 1 := by
    rw [map_mul, constantCoeff_PhiSer, constantCoeff_expP, constantCoeff_PhiSer, one_mul]
  have huinv : SeriesPInt p (PhiSer * expP p hp.ne_zero PhiSer)⁻¹ := seriesPInt_inv hp hunit hu0
  have hrel :
      QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer =
      (HcalSer * expP p hp.ne_zero PhiSer -
        PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer)) *
      (PhiSer * expP p hp.ne_zero PhiSer)⁻¹ := by
    have hinv_cancel := PowerSeries.mul_inv_cancel (PhiSer * expP p hp.ne_zero PhiSer)
      (by rw [hu0]; norm_num)
    have hexpQ : expP p hp.ne_zero QSer * expP p hp.ne_zero PhiSer = expP p hp.ne_zero HcalSer := by
      rw [← expP_mul, QSer, mul_assoc, mul_comm PhiSer⁻¹ PhiSer, PhiSer_mul_inv, mul_one]
    have hQP : QSer * PhiSer = HcalSer := by
      rw [QSer, mul_assoc, mul_comm PhiSer⁻¹ PhiSer, PhiSer_mul_inv, mul_one]
    have hmul : (QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) *
        (PhiSer * expP p hp.ne_zero PhiSer) =
        HcalSer * expP p hp.ne_zero PhiSer -
          PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer) := by
      calc (QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) *
            (PhiSer * expP p hp.ne_zero PhiSer)
          = (QSer * PhiSer) * expP p hp.ne_zero PhiSer -
              PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * (expP p hp.ne_zero QSer * expP p hp.ne_zero PhiSer)) := by ring
        _ = HcalSer * expP p hp.ne_zero PhiSer -
              PowerSeries.C ((p : ℚ)⁻¹) * (PhiSer * expP p hp.ne_zero HcalSer) := by rw [hQP, hexpQ]
    calc QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer
        = (QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) *
            ((PhiSer * expP p hp.ne_zero PhiSer) * (PhiSer * expP p hp.ne_zero PhiSer)⁻¹) := by
          rw [hinv_cancel, mul_one]
      _ = ((QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) *
            (PhiSer * expP p hp.ne_zero PhiSer)) * (PhiSer * expP p hp.ne_zero PhiSer)⁻¹ := by ring
      _ = _ := by rw [hmul]
  rw [hrel]
  exact seriesPInt_mul hp hnum huinv

noncomputable def expQCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (1 / ((n + 1 : ℕ) : ℚ)) *
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) QSer * expQCoeff (n - k)

noncomputable def expQ : QSeries :=
  PowerSeries.mk expQCoeff

lemma constantCoeff_expQ : PowerSeries.constantCoeff expQ = 1 := by
  simp [expQ, expQCoeff]

lemma constantCoeff_QSer : PowerSeries.constantCoeff QSer = 0 := by
  rw [QSer, map_mul, constantCoeff_HcalSer, zero_mul]

lemma theta_expQ : theta expQ = expQ * theta QSer := by
  ext n
  rw [coeff_theta, PowerSeries.coeff_mul]
  cases n with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_theta]; simp
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i expQ * PowerSeries.coeff j (theta QSer)),
      Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_theta, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    simp only [expQ, PowerSeries.coeff_mk, expQCoeff]
    have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [← mul_assoc, mul_one_div_cancel hm0, one_mul]
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [show m + 1 - (m - k) = k + 1 by omega]
      ring

lemma factorization_factorial_lt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ k : ℕ, 1 ≤ k → k.factorial.factorization p + 1 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hsplit := fact_split hp.pos k
    have hv : k.factorial.factorization p = k / p + (k / p).factorial.factorization p := by
      rw [hsplit, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _))
            (fun h => not_dvd_gammaStar hp k (by rw [h]; exact dvd_zero p)),
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
      have hg0 : (gammaStar p k).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_gammaStar hp k)
      omega
    rcases eq_or_ne (k / p) 0 with h0 | hpos
    · rw [hv, h0]; simp; omega
    · have hlt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
      have hih := ih (k / p) hlt (Nat.pos_of_ne_zero hpos)
      have h3 : 3 * (k / p) ≤ k := by
        have hmul : p * (k / p) ≤ k := Nat.mul_div_le k p
        nlinarith
      omega

lemma coeff_pow_zero_of_lt (f : QSeries) (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (f ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

lemma freshman_dream_finset {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (a : ℕ → ℚ)
    (ha : ∀ k ∈ s, IsPInt p (a k)) :
    SeriesPCongr p 1
      ((∑ k ∈ s, PowerSeries.C (a k) * (PowerSeries.X : QSeries) ^ k) ^ p)
      (∑ k ∈ s, PowerSeries.C (a k) * (PowerSeries.X : QSeries) ^ (p * k)) := by
  classical
  have hfermat : ∀ x : ℚ, IsPInt p x → pCongr p 1 (x ^ p) x := by
    intro x hx
    rw [isPInt_iff_exists hp] at hx
    rcases hx with ⟨num, den, hden, rfl⟩
    have hnum_p : pCongr p 1 ((num : ℚ) ^ p) (num : ℚ) := by
      have hz : ((num ^ p : ℤ) : ZMod (p ^ 1)) = (num : ZMod (p ^ 1)) := by
        rw [pow_one]
        have : Fact p.Prime := ⟨hp⟩
        push_cast
        exact ZMod.pow_card (num : ZMod p)
      simpa using pCongr_of_zmod hp hz
    have hden_p : pCongr p 1 (((den ^ p : ℕ) : ℤ) : ℚ) (((den : ℕ) : ℤ) : ℚ) := by
      have hz : (((den ^ p : ℕ) : ℤ) : ZMod (p ^ 1)) = (((den : ℕ) : ℤ) : ZMod (p ^ 1)) := by
        rw [pow_one]
        have : Fact p.Prime := ⟨hp⟩
        push_cast
        exact ZMod.pow_card (den : ZMod p)
      exact pCongr_of_zmod hp hz
    have hdiv := pCongr_div_unit_int hp (isPInt_intCast hp num)
      (d1 := ((den ^ p : ℕ) : ℤ)) (d2 := ((den : ℕ) : ℤ))
      (by rw [Int.natAbs_natCast]; intro h; exact hden (hp.dvd_of_dvd_pow h))
      (by rw [Int.natAbs_natCast]; exact hden)
      hnum_p hden_p
    simpa [div_pow] using hdiv
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_pow hp.ne_zero]
    exact seriesPCongr_refl hp 1 0
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    set A : QSeries := PowerSeries.C (a m) * (PowerSeries.X : QSeries) ^ m
    set B : QSeries := ∑ k ∈ s, PowerSeries.C (a k) * (PowerSeries.X : QSeries) ^ k
    have hA_int : SeriesPInt p A := fun n => by
      dsimp [A]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using ha m (Finset.mem_insert_self m s)
      · rw [mul_zero]; exact isPInt_zero hp
    have hB_int : SeriesPInt p B := fun n => by
      dsimp [B]
      rw [map_sum]
      refine isPInt_sum hp s _ fun k hk => ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using ha k (Finset.mem_insert_of_mem hk)
      · rw [mul_zero]; exact isPInt_zero hp
    have hbinom : (A + B) ^ p = A ^ p + B ^ p +
        ∑ j ∈ Finset.Ioo 0 p, A ^ j * B ^ (p - j) * (p.choose j : QSeries) := by
      rw [add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        have := hp.pos; omega
      rw [hsplit, Finset.sum_insert (by simp [hp.ne_zero.symm]), Finset.sum_insert (by simp)]
      simp [Nat.choose_zero_right, Nat.choose_self]
      ring
    have hmid : SeriesPCongr p 1
        (∑ j ∈ Finset.Ioo 0 p, A ^ j * B ^ (p - j) * (p.choose j : QSeries)) 0 := by
      intro n
      rw [map_sum, map_zero]
      have h0 : (0 : ℚ) = ∑ _j ∈ Finset.Ioo 0 p, (0 : ℚ) := by simp
      rw [h0]
      refine pCongr_sum hp _ _ _ fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      have hch_dvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hj.2
      obtain ⟨q, hq⟩ := hch_dvd
      have hAB_int : SeriesPInt p (A ^ j * B ^ (p - j)) := by
        have hpow_int : ∀ (f : QSeries) (k : ℕ), SeriesPInt p f → SeriesPInt p (f ^ k) := by
          intro f k hf
          induction k with
          | zero => intro t; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> [exact isPInt_one hp; exact isPInt_zero hp]
          | succ k ihk => rw [pow_succ]; exact seriesPInt_mul hp ihk hf
        exact seriesPInt_mul hp (hpow_int A j hA_int) (hpow_int B (p - j) hB_int)
      rw [mul_comm _ (p.choose j : QSeries), coeff_natCast_mul, hq, Nat.cast_mul, pCongr, sub_zero,
        pow_one]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [show (p : ℚ) * (q : ℚ) * PowerSeries.coeff n (A ^ j * B ^ (p - j)) / (p : ℚ) =
        (q : ℚ) * PowerSeries.coeff n (A ^ j * B ^ (p - j)) by field_simp [hp0]]
      exact isPInt_mul hp (isPInt_natCast hp q) (hAB_int n)
    have hAp : SeriesPCongr p 1 (A ^ p) (PowerSeries.C (a m) * (PowerSeries.X : QSeries) ^ (p * m)) := by
      intro n
      dsimp [A]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm m p, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using hfermat (a m) (ha m (Finset.mem_insert_self m s))
      · simp only [mul_zero]; exact pCongr_refl hp 1 0
    have hBp := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    intro n
    rw [hbinom, map_add, map_add, map_add]
    have h1 := pCongr_add hp (pCongr_add hp (hAp n) (hBp n)) (hmid n)
    simpa [add_zero] using h1

lemma isPInt_odd_expQ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : SeriesPInt p expQ := by
  set HserP : QSeries := PowerSeries.C (p : ℚ) * QSer - expP p hp.ne_zero QSer
  have hHserP_cc : PowerSeries.constantCoeff HserP = 0 := by
    simp [HserP, constantCoeff_QSer, constantCoeff_expP]
  have hGp_int : SeriesPInt p (QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer) :=
    QSer_dwork_diff_isPInt hp hp2
  set Gp : QSeries := QSer - PowerSeries.C ((p : ℚ)⁻¹) * expP p hp.ne_zero QSer
  have hH_eq_pG : HserP = PowerSeries.C (p : ℚ) * Gp := by
    dsimp [HserP, Gp]
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
      map_one, one_mul]
  let expHp : QSeries :=
    PowerSeries.mk fun n =>
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (HserP ^ k) / (k.factorial : ℚ)
  have hexpHp_cc : PowerSeries.constantCoeff expHp = 1 := by
    simp [expHp]
  have hexpHp_pCongr : ∀ n, 1 ≤ n → pCongr p 1 (PowerSeries.coeff n expHp) 0 := by
    intro n hn
    simp only [expHp, PowerSeries.coeff_mk]
    have h0 : (0 : ℚ) = ∑ _k ∈ Finset.range (n + 1), (0 : ℚ) := by simp
    rw [h0]
    refine pCongr_sum hp _ _ _ fun k _ => ?_
    cases k with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), zero_div]
      exact pCongr_refl hp 1 0
    | succ k =>
      have hGp_pow_int : SeriesPInt p (Gp ^ (k + 1)) := by
        clear hn
        induction (k + 1) with
        | zero => intro t; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> [exact isPInt_one hp; exact isPInt_zero hp]
        | succ m ihm => rw [pow_succ]; exact seriesPInt_mul hp ihm hGp_int
      rw [hH_eq_pG, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, pCongr, sub_zero, pow_one]
      have hvf := factorization_factorial_lt hp hp2 (k + 1) (Nat.succ_pos k)
      set v := (k + 1).factorial.factorization p
      obtain ⟨c, hc⟩ := Nat.ordProj_dvd (k + 1).factorial p
      have hc_ndvd : ¬ p ∣ c := by
        intro hpc
        obtain ⟨t, ht⟩ := hpc
        have hpow1 : p ^ (v + 1) ∣ (k + 1).factorial := ⟨t, by rw [hc, ht, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hpow1
        omega
      have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hc_ndvd (by rw [h]; exact dvd_zero p))
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfactQ : ((k + 1).factorial : ℚ) = (p : ℚ) ^ v * (c : ℚ) := by exact_mod_cast hc
      have hpowQ : (p : ℚ) ^ (k + 1) = (p : ℚ) ^ v * (p : ℚ) * (p : ℚ) ^ (k - v) := by
        rw [← pow_succ, ← pow_add, show v + 1 + (k - v) = k + 1 by omega]
      rw [hfactQ, hpowQ]
      have hsimp : (p : ℚ) ^ v * (p : ℚ) * (p : ℚ) ^ (k - v) * PowerSeries.coeff n (Gp ^ (k + 1)) /
          ((p : ℚ) ^ v * (c : ℚ)) / (p : ℚ) =
          ((p : ℚ) ^ (k - v) * PowerSeries.coeff n (Gp ^ (k + 1))) / (c : ℚ) := by
        field_simp [hp0, hc0]
      rw [hsimp]
      exact isPInt_div_nat hp (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _) (hGp_pow_int n)) hc_ndvd
  have htheta_expHp : theta expHp = expHp * theta HserP := by
    ext n
    let trunc : ℕ → QSeries := fun N =>
      ∑ k ∈ Finset.range (N + 1), PowerSeries.C ((k.factorial : ℚ)⁻¹) * HserP ^ k
    have hcoeff_trunc : ∀ N m, m ≤ N → PowerSeries.coeff m (trunc N) = PowerSeries.coeff m expHp := by
      intro N m hm
      dsimp [trunc, expHp]
      rw [PowerSeries.coeff_mk, map_sum]
      have hsplit : Finset.range (N + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (N + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (N + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdj]
      have htail : ∑ k ∈ Finset.Ico (m + 1) (N + 1),
          PowerSeries.coeff m (PowerSeries.C ((k.factorial : ℚ)⁻¹) * HserP ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [PowerSeries.coeff_C_mul, coeff_pow_zero_of_lt HserP hHserP_cc k m (by omega), mul_zero]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_C_mul, inv_mul_eq_div]
    have htheta_trunc : ∀ N, theta (trunc (N + 1)) = trunc N * theta HserP := by
      intro N
      dsimp [trunc]
      have hth_sum : ∀ (S : Finset ℕ) (f : ℕ → QSeries),
          theta (∑ k ∈ S, f k) = ∑ k ∈ S, theta (f k) := by
        intro S f
        classical
        induction S using Finset.induction_on with
        | empty => simp [theta_zero]
        | insert a S ha ih => rw [Finset.sum_insert ha, theta_add, ih, Finset.sum_insert ha]
      rw [hth_sum, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, theta_C, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [theta_mul, theta_C, zero_mul, zero_add, theta_pow, Nat.add_sub_cancel]
      have hk1 : ((k + 1 : ℕ) : QSeries) = PowerSeries.C ((k + 1 : ℕ) : ℚ) :=
        (map_natCast (PowerSeries.C : ℚ →+* QSeries) (k + 1)).symm
      rw [hk1]
      have hfac : ((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) = (k.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [h1, h2]
      calc PowerSeries.C ((k + 1).factorial : ℚ)⁻¹ *
            (PowerSeries.C ((k + 1 : ℕ) : ℚ) * HserP ^ k * theta HserP)
          = PowerSeries.C (((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ)) * HserP ^ k * theta HserP := by
            rw [map_mul]; ring
        _ = PowerSeries.C (k.factorial : ℚ)⁻¹ * HserP ^ k * theta HserP := by rw [hfac]
    have hL : PowerSeries.coeff n (theta expHp) = PowerSeries.coeff n (theta (trunc (n + 1))) := by
      rw [coeff_theta, coeff_theta, hcoeff_trunc (n + 1) n (by omega)]
    rw [hL, htheta_trunc n, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hcoeff_trunc n x.1 (by omega)]
  have hexpQ_pow_p : expQ ^ p = expP p hp.ne_zero expQ * expHp := by
    set R : QSeries := expP p hp.ne_zero expQ * expHp
    have hRcc : PowerSeries.constantCoeff R = 1 := by
      simp [R, constantCoeff_expP, constantCoeff_expQ, hexpHp_cc]
    have hRinv : R * R⁻¹ = 1 := PowerSeries.mul_inv_cancel R (by rw [hRcc]; norm_num)
    have hthR : theta R = R * (PowerSeries.C (p : ℚ) * theta QSer) := by
      dsimp [R]
      rw [theta_mul, theta_expP, theta_expQ, htheta_expHp]
      have hthH : theta HserP = PowerSeries.C (p : ℚ) * theta QSer -
          PowerSeries.C (p : ℚ) * expP p hp.ne_zero (theta QSer) := by
        dsimp [HserP]
        rw [theta_sub, theta_mul, theta_C, zero_mul, zero_add, theta_expP]
      rw [hthH, expP, map_mul]
      change PowerSeries.C (p : ℚ) * (expP p hp.ne_zero expQ * expP p hp.ne_zero (theta QSer)) * expHp +
        expP p hp.ne_zero expQ * (expHp * (PowerSeries.C (p : ℚ) * theta QSer -
          PowerSeries.C (p : ℚ) * expP p hp.ne_zero (theta QSer))) = _
      ring
    have hthL : theta (expQ ^ p) = expQ ^ p * (PowerSeries.C (p : ℚ) * theta QSer) := by
      rw [theta_pow, theta_expQ]
      have hpC : (p : QSeries) = PowerSeries.C (p : ℚ) :=
        (map_natCast (PowerSeries.C : ℚ →+* QSeries) p).symm
      rw [hpC]
      have hpow : expQ ^ (p - 1) * expQ = expQ ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      calc PowerSeries.C (p : ℚ) * expQ ^ (p - 1) * (expQ * theta QSer)
          = (expQ ^ (p - 1) * expQ) * (PowerSeries.C (p : ℚ) * theta QSer) := by ring
        _ = expQ ^ p * (PowerSeries.C (p : ℚ) * theta QSer) := by rw [hpow]
    set W : QSeries := expQ ^ p * R⁻¹
    have hthW : theta W = 0 := by
      dsimp [W]
      rw [theta_mul, theta_inv, hthL, hthR]
      calc expQ ^ p * (PowerSeries.C (p : ℚ) * theta QSer) * R⁻¹ +
            expQ ^ p * (-(R⁻¹) ^ 2 * (R * (PowerSeries.C (p : ℚ) * theta QSer)))
          = expQ ^ p * (PowerSeries.C (p : ℚ) * theta QSer) * R⁻¹ * (1 - R * R⁻¹) := by ring
        _ = 0 := by rw [hRinv, sub_self, mul_zero]
    have hW1 : W = 1 := by
      ext k
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        dsimp [W]
        have hRinv0 : PowerSeries.constantCoeff R⁻¹ = 1 := by
          have := congrArg PowerSeries.constantCoeff hRinv
          rw [map_mul, hRcc, one_mul, map_one] at this; exact this
        rw [map_mul, map_pow, constantCoeff_expQ, one_pow, hRinv0, mul_one]
      | succ m =>
        rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
        have hk := congrArg (PowerSeries.coeff (m + 1)) hthW
        rw [coeff_theta, map_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    calc expQ ^ p = (expQ ^ p * R⁻¹) * R := by rw [mul_assoc, mul_comm R⁻¹ R, hRinv, mul_one]
      _ = 1 * R := by rw [show expQ ^ p * R⁻¹ = W from rfl, hW1]
      _ = R := one_mul R
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expQ]
      exact isPInt_one hp
    | succ m =>
      set n := m + 1
      let E_lt : QSeries := ∑ k ∈ Finset.range n,
        PowerSeries.C (PowerSeries.coeff k expQ) * (PowerSeries.X : QSeries) ^ k
      have hE_lt_coeff : ∀ k, PowerSeries.coeff k E_lt =
          if k < n then PowerSeries.coeff k expQ else 0 := by
        intro k
        dsimp [E_lt]
        rw [map_sum]
        by_cases hkn : k < n
        · rw [if_pos hkn, Finset.sum_eq_single k]
          · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
          · intro j _ hjk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hjk.symm, mul_zero]
          · intro hk; exfalso; exact hk (Finset.mem_range.mpr hkn)
        · rw [if_neg hkn]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
      have hE_lt_cc : PowerSeries.constantCoeff E_lt = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hE_lt_coeff 0,
          if_pos (Nat.succ_pos m), PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expQ]
      have hE_lt_int : SeriesPInt p E_lt := fun k => by
        rw [hE_lt_coeff]
        split_ifs with hk
        · exact ih k hk
        · exact isPInt_zero hp
      have hdiff_lt : ∀ k < n, PowerSeries.coeff k (expQ - E_lt) = 0 := by
        intro k hk
        rw [map_sub, hE_lt_coeff, if_pos hk, sub_self]
      have hdiff_sq_le : ∀ k ≤ n, PowerSeries.coeff k ((expQ - E_lt) ^ 2) = 0 := by
        intro k hk
        rw [sq, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hx1 : x.1 < n
        · rw [hdiff_lt x.1 hx1, zero_mul]
        · have hx2 : x.2 < n := by omega
          rw [hdiff_lt x.2 hx2, mul_zero]
      have hdiff_pow_le : ∀ j, 2 ≤ j → ∀ k ≤ n, PowerSeries.coeff k ((expQ - E_lt) ^ j) = 0 := by
        intro j hj k hk
        have hpow : (expQ - E_lt) ^ j = (expQ - E_lt) ^ 2 * (expQ - E_lt) ^ (j - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hj]
        rw [hpow, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [hdiff_sq_le x.1 (by omega), zero_mul]
      have hexpQ_pow_n : PowerSeries.coeff n (expQ ^ p) =
          PowerSeries.coeff n (E_lt ^ p) + (p : ℚ) * PowerSeries.coeff n expQ := by
        have hdecomp : expQ = (expQ - E_lt) + E_lt := by ring
        nth_rw 1 [hdecomp]
        rw [add_pow, map_sum]
        have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have := hp.two_le; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hterm0 :
            PowerSeries.coeff n ((expQ - E_lt) ^ 0 * E_lt ^ (p - 0) * (p.choose 0 : QSeries)) =
            PowerSeries.coeff n (E_lt ^ p) := by
          simp [Nat.choose_zero_right]
        have hterm1 :
            PowerSeries.coeff n ((expQ - E_lt) ^ 1 * E_lt ^ (p - 1) * (p.choose 1 : QSeries)) =
            (p : ℚ) * PowerSeries.coeff n expQ := by
          rw [pow_one, Nat.choose_one_right, mul_comm _ (p : QSeries), coeff_natCast_mul,
            PowerSeries.coeff_mul]
          congr 1
          rw [Finset.sum_eq_single (n, 0)]
          · rw [map_sub, hE_lt_coeff n, if_neg (lt_irrefl n), sub_zero,
              PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hE_lt_cc, one_pow, mul_one]
          · intro x hx hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            have hx1 : x.1 < n := by
              rcases x with ⟨a, b⟩
              dsimp at hx hne ⊢
              by_contra hge
              have ha : a = n := by omega
              have hb : b = 0 := by omega
              exact hne (Prod.ext ha hb)
            rw [hdiff_lt x.1 hx1, zero_mul]
          · intro hmem
            exfalso
            exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n))
        have htail :
            ∑ j ∈ Finset.Ico 2 (p + 1),
              PowerSeries.coeff n ((expQ - E_lt) ^ j * E_lt ^ (p - j) * (p.choose j : QSeries)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          rw [mul_assoc, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [hdiff_pow_le j hj.1 x.1 (by omega), zero_mul]
        rw [hterm0, hterm1, htail, add_zero]
      have hexpP_eq : ∀ k ≤ n,
          PowerSeries.coeff k (expP p hp.ne_zero expQ) =
          PowerSeries.coeff k (expP p hp.ne_zero E_lt) := by
        intro k hk
        rw [coeff_expP, coeff_expP]
        split_ifs with hd
        · have hlt : k / p < n := lt_of_le_of_lt (Nat.div_le_div_right hk)
            (Nat.div_lt_self (Nat.succ_pos m) hp.one_lt)
          rw [hE_lt_coeff (k / p), if_pos hlt]
        · rfl
      have hRHS_eq :
          PowerSeries.coeff n (expP p hp.ne_zero expQ * expHp) =
          PowerSeries.coeff n (expP p hp.ne_zero E_lt) +
            PowerSeries.coeff n (expP p hp.ne_zero E_lt * (expHp - 1)) := by
        have h1 : expP p hp.ne_zero expQ * expHp =
            expP p hp.ne_zero expQ + expP p hp.ne_zero expQ * (expHp - 1) := by ring
        rw [h1, map_add, hexpP_eq n le_rfl]
        congr 1
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [hexpP_eq x.1 (by omega)]
      have hexpP_Elt_eq :
          expP p hp.ne_zero E_lt =
          ∑ k ∈ Finset.range n,
            PowerSeries.C (PowerSeries.coeff k expQ) * (PowerSeries.X : QSeries) ^ (p * k) := by
        ext r
        rw [coeff_expP]
        by_cases hd : p ∣ r
        · rw [if_pos hd, hE_lt_coeff (r / p)]
          obtain ⟨q, rfl⟩ := hd
          rw [Nat.mul_div_cancel_left q hp.pos]
          by_cases hqn : q < n
          · rw [if_pos hqn]
            symm
            rw [map_sum, Finset.sum_eq_single q]
            · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
            · intro k _ hkq
              rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                if_neg (fun h => hkq (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)), mul_zero]
            · intro hq; exfalso; exact hq (Finset.mem_range.mpr hqn)
          · rw [if_neg hqn]
            symm
            rw [map_sum]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              if_neg (fun h => hqn (by have := Nat.eq_of_mul_eq_mul_left hp.pos h; omega)), mul_zero]
        · rw [if_neg hd]
          symm
          rw [map_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            if_neg (fun h => hd ⟨k, h⟩), mul_zero]
      have hfd : pCongr p 1
          (PowerSeries.coeff n (E_lt ^ p))
          (PowerSeries.coeff n (expP p hp.ne_zero E_lt)) := by
        rw [hexpP_Elt_eq]
        exact freshman_dream_finset hp (Finset.range n) (fun k => PowerSeries.coeff k expQ)
          (fun k hk => ih k (Finset.mem_range.mp hk)) n
      have hrem : pCongr p 1 (PowerSeries.coeff n (expP p hp.ne_zero E_lt * (expHp - 1))) 0 := by
        rw [PowerSeries.coeff_mul]
        have h0 : (0 : ℚ) = ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (0 : ℚ) := by simp
        rw [h0]
        refine pCongr_sum hp _ _ _ fun x _ => ?_
        cases hx2 : x.2 with
        | zero =>
          rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, hexpHp_cc,
            PowerSeries.coeff_zero_one, sub_self, mul_zero]
          exact pCongr_refl hp 1 0
        | succ t =>
          have hsub : PowerSeries.coeff (t + 1) (expHp - 1) = PowerSeries.coeff (t + 1) expHp := by
            rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero t), sub_zero]
          rw [hsub, pCongr, sub_zero, mul_div_assoc]
          have h1 := seriesPInt_expP hp p hp.ne_zero hE_lt_int x.1
          have h2 := hexpHp_pCongr (t + 1) (Nat.succ_pos t)
          rw [pCongr, sub_zero] at h2
          exact isPInt_mul hp h1 h2
      have hmain := congrArg (PowerSeries.coeff n) hexpQ_pow_p
      rw [hexpQ_pow_n, hRHS_eq] at hmain
      have hsolve :
          (p : ℚ) * PowerSeries.coeff n expQ =
          (PowerSeries.coeff n (expP p hp.ne_zero E_lt) - PowerSeries.coeff n (E_lt ^ p)) +
            PowerSeries.coeff n (expP p hp.ne_zero E_lt * (expHp - 1)) := by
        linarith
      have hcong : pCongr p 1 ((p : ℚ) * PowerSeries.coeff n expQ) 0 := by
        rw [hsolve, show (0 : ℚ) = 0 + 0 by ring]
        refine pCongr_add hp ?_ hrem
        have hsym := pCongr_symm hp hfd
        simpa [pCongr, sub_zero] using hsym
      rw [pCongr, sub_zero, pow_one,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hcong
      exact hcong

lemma isPInt_odd_eight_TSer {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    IsPInt p (PowerSeries.coeff n (8 * TSer)) := by
  have hexpQ_int : SeriesPInt p expQ := isPInt_odd_expQ hp hp2
  have hexpQ_inv : SeriesPInt p expQ⁻¹ := seriesPInt_inv hp hexpQ_int constantCoeff_expQ
  have htheta_expQ_int : SeriesPInt p (theta expQ) := fun k => by
    rw [coeff_theta]
    exact isPInt_mul hp (isPInt_natCast hp k) (hexpQ_int k)
  have hthetaQ_eq : theta QSer = expQ⁻¹ * theta expQ := by
    have hinv : expQ * expQ⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel expQ (by rw [constantCoeff_expQ]; norm_num)
    rw [theta_expQ, ← mul_assoc, mul_comm expQ⁻¹ expQ, hinv, one_mul]
  have hthetaQ_int : SeriesPInt p (theta QSer) := by
    rw [hthetaQ_eq]
    exact seriesPInt_mul hp hexpQ_inv htheta_expQ_int
  have h8T : 8 * TSer = PowerSeries.C (-4 : ℚ) * theta QSer := by
    rw [TSer]
    have h8C : (8 : QSeries) = PowerSeries.C (8 : ℚ) := by
      simpa using (map_ofNat (PowerSeries.C : ℚ →+* QSeries) 8).symm
    rw [h8C, ← mul_assoc, ← map_mul]
    congr 1; norm_num
  rw [h8T, PowerSeries.coeff_C_mul]
  exact isPInt_mul hp (isPInt_intCast hp (-4)) (hthetaQ_int n)

lemma exists_int_eight_TSer (n : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff n (8 * TSer) = (z : ℚ) := by
  apply isPInt_of_all_prime
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2; exact isPInt_two_eight_TSer n
  · exact isPInt_odd_eight_TSer hp hp2 n

noncomputable def eightTSerInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => Classical.choose (exists_int_eight_TSer n)

lemma map_eightTSerInt : eightTSerInt.map (Int.castRingHom ℚ) = 8 * TSer := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [eightTSerInt, PowerSeries.coeff_mk, Int.coe_castRingHom]
  exact (Classical.choose_spec (exists_int_eight_TSer n)).symm

noncomputable def ZpolyInt : PowerSeries ℤ :=
  PowerSeries.X * (1 - 64 * PowerSeries.X)

lemma constantCoeff_ZpolyInt : PowerSeries.constantCoeff ZpolyInt = 0 := by
  simp [ZpolyInt]

lemma hasSubst_ZpolyInt : PowerSeries.HasSubst ZpolyInt :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_ZpolyInt

lemma map_ZpolyInt : ZpolyInt.map (Int.castRingHom ℚ) = Zpoly := by
  simp only [ZpolyInt, Zpoly, map_mul, map_sub, map_one, map_ofNat, PowerSeries.map_X]

noncomputable def eightSBInt : PowerSeries ℤ :=
  (1 - 128 * PowerSeries.X) * (PhiSerInt * eightTSerInt).subst ZpolyInt

lemma map_eightSBInt : eightSBInt.map (Int.castRingHom ℚ) = 8 * SBSer := by
  have hmap_sub : PowerSeries.map (Int.castRingHom ℚ) ((PhiSerInt * eightTSerInt).subst ZpolyInt) =
      (PowerSeries.map (Int.castRingHom ℚ) (PhiSerInt * eightTSerInt)).subst
        (PowerSeries.map (Int.castRingHom ℚ) ZpolyInt) :=
    PowerSeries.map_subst hasSubst_ZpolyInt (PhiSerInt * eightTSerInt)
  rw [eightSBInt, map_mul, hmap_sub, map_mul, map_PhiSerInt, map_eightTSerInt, map_ZpolyInt]
  have hZp : ((1 - 128 * (PowerSeries.X : PowerSeries ℤ)).map (Int.castRingHom ℚ)) = ZpPoly := by
    simp only [ZpPoly, map_sub, map_one, map_mul, map_ofNat, PowerSeries.map_X]
  rw [hZp]
  have h8C : (8 : QSeries) = PowerSeries.C (8 : ℚ) := by
    simpa using (map_ofNat (PowerSeries.C : ℚ →+* QSeries) 8).symm
  have hPhi8 : PhiSer * (8 * TSer) = PowerSeries.C (8 : ℚ) * RSer := by
    rw [RSer, h8C]; ring
  rw [hPhi8, PowerSeries.subst_mul hasSubst_Zpoly, subst_C_eq, ← h8C, SBSer]
  ring

noncomputable def QInt : PowerSeries ℤ :=
  eightSBInt.subst wSerInt

lemma map_QInt : QInt.map (Int.castRingHom ℚ) = 8 * SBSer.subst wSer := by
  have hmap_sub : PowerSeries.map (Int.castRingHom ℚ) (eightSBInt.subst wSerInt) =
      (PowerSeries.map (Int.castRingHom ℚ) eightSBInt).subst
        (PowerSeries.map (Int.castRingHom ℚ) wSerInt) :=
    PowerSeries.map_subst hasSubst_wSerInt eightSBInt
  rw [QInt, hmap_sub, map_eightSBInt, map_wSerInt]
  have h8C : (8 : QSeries) = PowerSeries.C (8 : ℚ) := by
    simpa using (map_ofNat (PowerSeries.C : ℚ →+* QSeries) 8).symm
  rw [h8C, PowerSeries.subst_mul hasSubst_wSer, subst_C_eq]

lemma magnetic_depth_two_candidateSixB : HasMagneticDepth 2 candidateSixB := by
  refine ⟨?_, 8, by norm_num, fun n _ => ?_⟩
  · rw [← theta_theta_SBSer_subst_wSer, coeff_theta]
    simp
  · refine ⟨PowerSeries.coeff n QInt, ?_⟩
    have h8C : (8 : QSeries) = PowerSeries.C (8 : ℚ) := by
      simpa using (map_ofNat (PowerSeries.C : ℚ →+* QSeries) 8).symm
    have hth2 : theta (theta (QInt.map (Int.castRingHom ℚ))) =
        PowerSeries.C (8 : ℚ) * candidateSixB := by
      rw [map_QInt, h8C, theta_mul, theta_C, zero_mul, zero_add,
        theta_mul, theta_C, zero_mul, zero_add, theta_theta_SBSer_subst_wSer]
    have hc := congrArg (PowerSeries.coeff n) hth2
    rw [coeff_theta, coeff_theta, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hc
    simp only [Int.coe_castRingHom] at hc
    push_cast
    rw [← hc]
    ring

end OMA.A2404H3

theorem OMA.solution : OMA.R_arxiv_2404_04085_R1.H3 :=
  OMA.A2404H3.magnetic_depth_two_candidateSixB

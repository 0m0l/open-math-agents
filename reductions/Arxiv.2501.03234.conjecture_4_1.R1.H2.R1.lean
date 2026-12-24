import OMAReductions.R_Arxiv_2501_03234_conjecture_4_1_R1
import Mathlib

/-!
# A one-sixth error bound on odd inverse pairs
Credit: @connoranderson
-/
open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7719b52a0416e027e2cf85419c2bbb28e067aada/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R3.lean (via LTS Wiki)
-- Credit: @thehalvo, with the Euclid step credited there to @sebastianbachmaier, PR 6138.
lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

lemma alt_lin (a : ℕ) :
    2 * ((a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m) = 1 - (-1) ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp only [pow_succ] at ih ⊢
    push_cast
    linear_combination ih

/-- One Euclid step. -/
lemma F_step (a b : ℕ) (ha : 0 < a) (hb : 1 ≤ b % a) :
    ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) =
      (if Odd a then ((b / a : ℕ) : ℤ) else 0) + ∑ j ∈ Ico 1 (b % a), (-1 : ℤ) ^ (a * j / (b % a)) := by
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hb
    · exact h
  rw [inner_eq b a hb0 ha, inner_eq (b % a) a (by omega) ha]
  have hsplit : ∀ m ∈ Ico 1 a, (((m * b - 1) / a : ℕ) : ℤ) = m * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ) := by
    intro m hm
    simp only [mem_Ico] at hm
    have hbd := Nat.div_add_mod b a
    have hmr : 0 < m * (b % a) := Nat.mul_pos (by omega) (by omega)
    have h1 : m * b = a * (m * (b / a)) + m * (b % a) := by
      conv_lhs => rw [← hbd]
      ring
    have h2 : m * b - 1 = (m * (b % a) - 1) + a * (m * (b / a)) := by omega
    rw [h2, Nat.add_mul_div_left _ _ ha]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun m hm => by rw [hsplit m hm])]
  have hsum : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m : ℤ) * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ)) =
      ((b / a : ℕ) : ℤ) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m +
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * (b % a) - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hsum]
  have hal := alt_lin a
  have hbd : (b : ℤ) = a * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod b a).symm
  have hpow : (-1 : ℤ) ^ (a - 1) = (-1) ^ (a + 1) := by
    rw [show a + 1 = (a - 1) + 2 by omega, pow_add]; simp
  rw [hpow]
  split_ifs with hodd
  · have : (-1 : ℤ) ^ a = -1 := hodd.neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 1 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'
  · have : (-1 : ℤ) ^ a = 1 := (Nat.not_odd_iff_even.mp hodd).neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 0 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'

lemma F_one (p : ℕ) (hp : 0 < p) : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = (p : ℤ) - 1 := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun j hj => by
    simp only [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero])]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  simp

lemma coprime_mod (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hap : a < p) :
    Nat.Coprime a (p % a) ∧ 1 ≤ p % a := by
  have hcop : Nat.Coprime a p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  refine ⟨?_, ?_⟩
  · show Nat.gcd a (p % a) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  · by_contra h
    have h0 : p % a = 0 := by omega
    have hd : a ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd a hd with h1 | h1 <;> omega

lemma adjacent_quotients (a r t : ℕ) (hr : 0 < r) (hra : r ≤ a) :
    ((t + 2) * r - 1) / a ≤ ((t + 1) * r - 1) / a + 1 := by
  have ha : 0 < a := by omega
  have hpos : 0 < (t + 1) * r := by positivity
  have hnum : (t + 2) * r - 1 ≤ ((t + 1) * r - 1) + a := by
    rw [show (t + 2) * r = (t + 1) * r + r by ring]
    omega
  exact (Nat.div_le_div_right hnum).trans_eq (Nat.add_div_right _ ha)

lemma paired_quotients (a r k : ℕ) (hr : 0 < r) (hra : r ≤ a) :
    (∑ t ∈ Ico 1 (2 * k + 1),
      (-1 : ℤ) ^ t * (((t * r - 1) / a : ℕ) : ℤ)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      show (-1 : ℤ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num]
    have h := adjacent_quotients a r (2 * k) hr hra
    rw [show 2 * k + 2 = 2 * (k + 1) by ring] at h
    simp only [one_mul, neg_one_mul, Nat.cast_succ]
    omega


/-- Pair each interior odd summand with the preceding even one. -/
lemma reverse_pairs (a r k : ℕ) (hr : 0 < r) (hra : r < a) (hk : 1 ≤ k) :
    (((2*k*r-1)/a : ℕ) : ℤ) + 1 - k ≤
    ∑ t ∈ Ico 1 (2*k+1), (-1 : ℤ)^t * (((t*r-1)/a : ℕ) : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 2*1+1 = 1+1+1 by decide, sum_Ico_succ_top (by decide), sum_Ico_succ_top (by decide)]
    simp [Nat.div_eq_of_lt (show r-1 < a by omega)]
  | succ k hk ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      show 2*k+1+1 = 2*(k+1) by ring,
      show (-1 : ℤ)^(2*k+1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℤ)^(2*(k+1)) = 1 by rw [pow_mul]; norm_num]
    have h := adjacent_quotients a r (2*k-1) hr hra.le
    rw [show 2*k-1+2 = 2*k+1 by omega, show 2*k-1+1=2*k by omega] at h
    simp only [one_mul, neg_one_mul, Nat.cast_succ]
    omega

lemma remainder_window (k r : ℕ) (hk : 1 ≤ k) (hr : 0 < r) (hlt : r < 2*k+1) :
    let f := ∑ j ∈ Ico 1 r, (-1 : ℤ)^((2*k+1)*j/r)
    1 - (r : ℤ) ≤ f ∧ (r : ℤ) - 1 - 2*k ≤ f ∧
    f ≤ (r : ℤ) - 1 ∧ f ≤ 2*(k : ℤ)-1-r := by
  have low := sum_le_sum (s := Ico 1 r) (fun j _ =>
    show (-1 : ℤ) ≤ (-1 : ℤ)^((2*k+1)*j/r) from
      (neg_one_pow_eq_or ℤ _).elim (fun h => by rw [h]; decide) (fun h => by rw [h]))
  have high := sum_le_sum (s := Ico 1 r) (fun j _ =>
    show (-1 : ℤ)^((2*k+1)*j/r) ≤ 1 from
      (neg_one_pow_eq_or ℤ _).elim (fun h => by rw [h]) (fun h => by rw [h]; decide))
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one, mul_one] at low high
  have h := inner_eq r (2*k+1) hr (by omega)
  rw [Nat.add_sub_cancel, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow, mul_one] at h
  have h₁ := paired_quotients (2*k+1) r k hr hlt.le
  have h₂ := reverse_pairs (2*k+1) r k hr hlt hk
  have e : (2*k*r-1)/(2*k+1) = r-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, mul_comm r (2*k)]
      omega
    · rw [Nat.sub_add_cancel hr, Nat.mul_add, mul_one, mul_comm r (2*k)]
      omega
  rw [e] at h₂
  dsimp only
  omega


lemma gcd_remainder {a b : ℕ} (hc : a.Coprime b) : a.Coprime (b%a) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
  exact hc

lemma proper_remainder {a b : ℕ} (hc : a.Coprime b) (ha : 1 < a) : 0 < b%a := by
  by_contra! hh
  have := hc.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))
  omega

section RowBounds

variable (F : ℕ → ℕ → ℤ)
variable (hF : ∀ d r, F d r = ∑ j ∈ Ico 1 r, (-1 : ℤ)^(d*j/r))
include hF

lemma ordinary_bound {d r : ℕ} (hc : d.Coprime r) (hd : Odd d)
    (hmin : 3 ≤ d) (hlt : d < r) :
    1 - (r : ℤ) ≤ 3 * F d r ∧ 3 * F d r ≤ (r : ℤ) - 1 := by
  have hv := proper_remainder hc (by omega)
  have hs := F_step d r (by omega) hv
  rw [if_pos hd, ← hF, ← hF] at hs
  have hq : 1 ≤ r/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr : 3*(r/d) + (d-3) + r%d ≤ r := by
    have hm := Nat.mul_le_mul_left (d-3) hq
    rw [Nat.mul_one, Nat.sub_mul] at hm
    have hm' := Nat.mul_le_mul_right (r/d) hmin
    have := Nat.div_add_mod r d
    omega
  obtain ⟨k,rfl⟩ := hd
  have hw := remainder_window k (r%(2*k+1)) (by omega) hv (Nat.mod_lt _ (by omega))
  dsimp only at hw
  rw [← hF] at hw
  omega

lemma row_period {a b r q : ℕ} (hr : 0 < r) (ha : a = b + 2*r*q) :
    F a r = F b r := by
  rw [hF,hF]
  refine sum_congr rfl fun j _ => ?_
  rw [show a*j = b*j + 2*(q*j)*r by rw [ha]; ring,
    Nat.add_mul_div_right _ _ hr, pow_add, pow_mul]
  norm_num

lemma row_complement {c d r : ℕ} (hr : 0 < r) (hc : c.Coprime r) (he : c+d=2*r) :
    F c r = - F d r := by
  rw [hF,hF, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  have hn : ¬ r ∣ c*j :=
    fun h => (not_le_of_gt hj₁) (Nat.le_of_dvd hj₀ (hc.symm.dvd_of_dvd_mul_left h))
  have hn' : 0 < c*j%r :=
    Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have hk : c*j/r + d*j/r + 1 = 2*j := by
    have h₁ := Nat.div_add_mod (c*j) r
    have h₂ := Nat.div_add_mod (d*j) r
    have h₃ := Nat.mod_lt (c*j) hr
    have h₄ := Nat.mod_lt (d*j) hr
    have hu : r*(c*j/r+d*j/r)+(c*j%r+d*j%r) = r*(2*j) := by
      rw [mul_add, add_add_add_comm, h₁, h₂, ← add_mul, he]
      ring
    have hu₁ : c*j/r+d*j/r < 2*j := (Nat.mul_lt_mul_left hr).mp (by omega)
    have hu₂ : 2*j < c*j/r+d*j/r+2 := (Nat.mul_lt_mul_left hr).mp (by rw [mul_add r _ 2]; omega)
    omega
  have hpow : (-1 : ℤ)^(c*j/r)*(-1)^(d*j/r)*(-1) = 1 := by
    rw [← pow_add, ← pow_succ, hk, pow_mul]; norm_num
  rcases neg_one_pow_eq_or ℤ (d*j/r) with h | h <;> rw [h] at hpow ⊢ <;> linarith

/-- Correlations beyond one third require a residue ±1 modulo twice
the denominator. The bound is uniform in the numerator. -/
lemma one_third {a r : ℕ} (hr : 0 < r) (hc : a.Coprime r) (ho : Odd a) :
    ((r : ℤ)-1 < 3*F a r → ∃ q : ℕ, a = 2*r*q+1) ∧
    (3*F a r < 1-(r : ℤ) → ∃ q : ℕ, a+1 = 2*r*q) := by
  by_cases h₁ : r=1
  · simp [h₁, hF]
  let c := a%(2*r)
  let q := a/(2*r)
  have he : a = c + 2*r*q := (Nat.mod_add_div _ _).symm
  have hl : c < 2*r := Nat.mod_lt _ (by omega)
  have hoc : Odd c := by
    rw [Nat.odd_iff] at ho ⊢
    have hf : 2*r*q = 2*(r*q) := by ring
    omega
  have hcc : c.Coprime r := by
    rw [he, show 2*r*q = r*(2*q) by ring, Nat.coprime_add_mul_left_left] at hc
    exact hc
  have eq := row_period F hF hr he
  have hne : c ≠ r := fun h => h₁ (h.symm.trans (hcc.eq_one_of_dvd (by rw [h])))
  by_cases hs : c=1
  · rw [eq,hs,hF,F_one r hr]
    exact ⟨fun _ => ⟨q, by omega⟩, by omega⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := ordinary_bound F hF hcc hoc (by rw [Nat.odd_iff] at hoc; omega) hlt
    exact ⟨by omega, by omega⟩
  let d := 2*r-c
  have hed : c+d=2*r := by dsimp [d]; omega
  have hd : Odd d := by rw [Nat.odd_iff] at hoc ⊢; omega
  have heq := row_complement F hF hr hcc hed
  by_cases hd₁ : d=1
  · rw [eq, heq, hd₁,hF,F_one r hr]
    exact ⟨by omega, fun _ => ⟨q+1,by rw [mul_add, mul_one]; omega⟩⟩
  have hcd : d.Coprime r := by
    let g := d.gcd r
    have gg : g ∣ r := Nat.gcd_dvd_right _ _
    have gc : g ∣ c := by
      have hg : g ∣ c+d := by rw [hed]; exact dvd_mul_of_dvd_right gg 2
      exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left d r)).mpr hg
    exact (Nat.Coprime.of_dvd_left gc hcc).eq_one_of_dvd gg
  have h := ordinary_bound F hF hcd hd (by rw [Nat.odd_iff] at hd; omega) (by omega)
  exact ⟨by omega, by omega⟩

/-- When d=2r−a, an upper outlier one step later would
give a small even inverse of r modulo a. -/
lemma next_bound {a d r : ℕ} (hd : Odd d) (hpos : 3 ≤ d) (hl : d < r)
    (hc : d.Coprime r) (he : a+d=2*r)
    (hb : ∀ b : ℕ, b < a → Even b → ∀ z : ℕ, b*r ≠ 1 + z*a) :
    6*F d r ≤ (a : ℤ) - 1 := by
  let u := r/d
  let v := r%d
  have hu : 1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hv : 0 < v := proper_remainder hc (by omega)
  have hvl : v < d := Nat.mod_lt _ (by omega)
  have hr : d*u + v = r := Nat.div_add_mod _ _
  have hs : F d r = (u : ℤ) + F d v := by
    rw [hF,hF,F_step d r (by omega) hv,if_pos hd]
  have ex : ∀ q : ℕ, d ≠ 2*v*q+1 := by
    intro q eq
    let z := 2*q*u+1
    let b := 2+2*((2*u-1)*q)
    have heven : Even b := ⟨1+(2*u-1)*q, by dsimp [b]; ring⟩
    have hq : 2*q < d := by nlinarith
    have hbl : b < a := by
      have hh := Nat.mul_lt_mul_of_pos_left hq (show 0 < 2*u-1 by omega)
      have ha : a = (2*u-1)*d+2*v := by
        rw [Nat.sub_mul,one_mul,mul_assoc 2 u d, mul_comm u d]
        have := Nat.le_mul_of_pos_right d hu
        omega
      dsimp [b]
      rw [show 2*((2*u-1)*q)=(2*u-1)*(2*q) by ring]
      omega
    apply hb b hbl heven z
    have hz : b + 2*q = 2*z := by
      have hq' : (2*u-1)*q+q=2*q*u := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        ring
      dsimp [b,z]
      omega
    have hz' : z*d = 1+2*q*r := by
      dsimp [z]
      rw [← hr]
      nlinarith
    have hz'' := congrArg (fun x => z*x) he
    have hh := congrArg (fun x => x*r) hz
    nlinarith
  have hv' := gcd_remainder hc
  have h₁ : 3 * F d v ≤ (v : ℤ)-1 := by
    by_contra! h
    obtain ⟨q,hq⟩ := (one_third F hF hv hv' hd).1 h
    exact ex q hq
  by_cases hd3 : d=3
  · have hv₂ : v=2 := by have := ex 1; omega
    have hh : F d v = -1 := by rw [hd3, hv₂, hF]; decide
    subst d
    omega
  have hd5 : 5 ≤ d := by rw [Nat.odd_iff] at hd; omega
  have hmul : 6*u + d ≤ 2*(d*u)+1 := by
    nlinarith [Nat.mul_le_mul_right u hd5]
  omega

lemma sixth_remainder {a r : ℕ} (ho : Odd a) (hh : 3 ≤ a) (hr : 0 < r)
    (hl : r < a) (hc : a.Coprime r)
    (hb : ∀ b : ℕ, b < a → Even b → ∀ z : ℕ, b*r ≠ 1 + z*a) :
    1 - (a : ℤ) ≤ 6*F a r := by
  by_cases h₁ : r=1
  · rw [h₁,hF]; simp; omega
  have h₂ : 1-(r : ℤ) ≤ 3*F a r := by
    by_contra! h
    obtain ⟨q,hq⟩ := (one_third F hF hr hc ho).2 h
    have hn : 2*q < a := by nlinarith [Nat.mul_le_mul_right (2*q) (show 2 ≤ r by omega)]
    exact hb (2*q) hn (even_two_mul _) 1 (by nlinarith)
  by_cases h₃ : 2*r ≤ a
  · omega
  let d := 2*r-a
  have he : a+d=2*r := by dsimp [d]; omega
  have hd : Odd d := by rw [Nat.odd_iff] at ho ⊢; omega
  have hmin : 3 ≤ d := by
    have ex := hb 2 (by omega) (by decide) 1
    rw [Nat.odd_iff] at hd
    omega
  have hcd : d.Coprime r := by
    let g := d.gcd r
    have gg : g ∣ r := Nat.gcd_dvd_right _ _
    have gc : g ∣ a := by
      have hg : g ∣ a+d := by rw [he]; exact dvd_mul_of_dvd_right gg 2
      exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left d r)).mpr hg
    exact (Nat.Coprime.of_dvd_left gc hc).eq_one_of_dvd gg
  have hex := row_complement F hF hr hc he
  have h := next_bound F hF hd hmin (by omega) hcd he hb
  omega

end RowBounds

lemma no_even_inverse {p a w : ℕ} (hp : Odd p) (ha : Odd a) (hw : Odd w)
    (hp' : 1 < p) (hlt : w < p) (hc : a.Coprime p)
    (hinv : a*w % p = 1) :
    ∀ b : ℕ, b < a → Even b → ∀ z : ℕ, b*(p%a) ≠ 1+z*a := by
  intro b hbl hb z hz
  let k := a*w/p
  have hk : a*w = p*k+1 := by
    have h := Nat.div_add_mod (a*w) p
    rw [hinv] at h
    exact h.symm
  have hklt : k < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hlt (by rw [Nat.odd_iff] at ha; omega))
  have hke : Even k := by
    have ho := ha.mul hw
    rw [hk, Nat.odd_iff, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hp] at ho
    rw [Nat.even_iff]
    omega
  have hdiv : a ∣ p*(k+b) := by
    refine ⟨w + z + b*(p/a), ?_⟩
    have h := congrArg (fun x => b*x) (Nat.div_add_mod p a)
    nlinarith
  have hd := hc.dvd_of_dvd_mul_left hdiv
  obtain ⟨l,hl⟩ := hd
  have hb₀ : b ≠ 0 := by intro he; rw [he,zero_mul] at hz; omega
  have h₁ : l = 1 := by
    by_contra hn
    rcases Nat.eq_zero_or_pos l with h0 | he
    · rw [h0,mul_zero, Nat.add_eq_zero_iff] at hl; exact (hb₀ hl.2).elim
    · have := Nat.mul_le_mul_left a (show 2 ≤ l by omega)
      omega
  rw [h₁,mul_one] at hl
  exact (Nat.not_even_iff_odd.mpr ha) (hl ▸ hke.add hb)

/-- All surviving inverse pairs have a one-sided error of at most
(a−1)/6 relative to the integer quotient, uniformly in p. -/
theorem sixth {p a w : ℕ} (hp : p.Prime) (ho : Odd p) (ha : Odd a)
    (hw : Odd w) (hl : 3 ≤ a) (hlt : a < p) (hw' : w < p)
    (hinv : a*w % p = 1) :
    6*((p/a : ℕ) : ℤ) + 1 - a ≤ 6*∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p) := by
  have hf := (coprime_mod p a hp (by omega) hlt).2
  have hc : a.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hd)
  have hu := sixth_remainder (fun d r => ∑ j ∈ Ico 1 r, (-1 : ℤ)^(d*j/r))
    (fun _ _ => rfl) ha hl hf (Nat.mod_lt p (by omega)) (gcd_remainder hc)
      (no_even_inverse ho ha hw hp.one_lt hw' hc hinv)
  rw [F_step a p (by omega) hf, if_pos ha]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/146410 (via LTS Wiki)
-- Credit: @ordinarybob for the sign correlation, inverse pairing and orbit identity.
section Assembly

variable {p : ℕ} [Fact p.Prime]

private theorem nonzero_cast {a : ℕ} (ha : a ∈ Ico 1 p) : (a : ZMod p) ≠ 0 := by
  intro equal
  obtain ⟨pos, lt⟩ := mem_Ico.mp ha
  have value := congrArg ZMod.val equal
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at value
  omega

private theorem interval_sum (f : ZMod p → ℤ) (zero : f 0 = 0) :
    ∑ a ∈ Ico 1 p, f (a : ZMod p) = ∑ x : ZMod p, f x := by
  have covered : (Ico 1 p).image (fun a : ℕ => (a : ZMod p)) = univ.erase 0 := by
    ext x
    simp only [mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact nonzero_cast ha
    · intro hx; exact ⟨x.val, mem_Ico.mpr ⟨ZMod.val_pos.mpr hx, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
  have injective : ∀ ⦃a : ℕ⦄, a ∈ Ico 1 p → ∀ ⦃b : ℕ⦄, b ∈ Ico 1 p →
      (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a ha b hb equal
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2, ZMod.val_natCast_of_lt (mem_Ico.mp hb).2] using congrArg ZMod.val equal
  rw [← sum_erase_add univ f (mem_univ 0), zero, add_zero, ← covered, sum_image injective]

private theorem odd_neg (odd : Odd p) {x : ZMod p} (hx : x ≠ 0) : Odd (-x).val ↔ ¬ Odd x.val := by
  have : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have bound := x.val_lt
  simp only [Nat.odd_iff] at odd ⊢
  omega

private theorem weight_neg (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (x : ZMod p) : w (-x) = - w x := by
  by_cases hx : x = 0
  · simp [hx, coeff]
  have : NeZero x := ⟨hx⟩
  rw [coeff, coeff, if_neg (neg_ne_zero.mpr hx), if_neg hx, ZMod.val_neg_of_ne_zero]
  have powers : (-1 : ℤ)^(p-x.val) * (-1)^x.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel x.val_lt.le, odd.neg_one_pow]
  rcases neg_one_pow_eq_or ℤ x.val with h | h <;> rw [h] at powers ⊢ <;> linarith

private theorem floor_sign {modulus : ℕ} (odd : Odd modulus) (a j : ℕ) :
    (-1 : ℤ)^(a*j/modulus) = (-1)^(a*j) * (-1)^(a*j%modulus) := by
  have product : (-1 : ℤ)^(a*j%modulus) * (-1)^(a*j/modulus) = (-1)^(a*j) := calc
    _ = (-1 : ℤ)^(a*j%modulus) * ((-1 : ℤ)^modulus)^(a*j/modulus) := by rw [odd.neg_one_pow]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← product]
  rcases neg_one_pow_eq_or ℤ (a*j%modulus) with h | h <;> rw [h] <;> ring

private theorem summand (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    {a j : ℕ} (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (-1 : ℤ)^(j+1+⌊(a*j : ℚ)/p⌋₊) =
      if Odd a then -w ((a : ZMod p)*j) else -(w j * w ((a : ZMod p)*j)) := by
  have nz := mul_ne_zero (nonzero_cast ha) (nonzero_cast hj)
  have floorEq : ⌊(a*j : ℚ)/p⌋₊ = a*j/p := by rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [floorEq, pow_add, pow_succ, floor_sign odd, pow_mul, coeff, coeff,
    if_neg nz, if_neg (nonzero_cast hj), ZMod.val_natCast_of_lt (mem_Ico.mp hj).2, ← Nat.cast_mul, ZMod.val_natCast]
  by_cases parity : Odd a
  · rw [if_pos parity, parity.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> ring
  · rw [if_neg parity, (Nat.not_odd_iff_even.mp parity).neg_one_pow, one_pow]; ring

private theorem corr_neg (w row : ZMod p → ℤ) (neg : ∀ x, w (-x) = -w x)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row (-a) = -row a := by
  rw [corr, corr]
  simp_rw [neg_mul, neg, mul_neg, sum_neg_distrib]

private theorem corr_inv (w row : ZMod p → ℤ)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row a⁻¹ = row a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [corr, corr]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  change w x * w (a*x) = w (a*x) * w (a⁻¹*(a*x))
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm]

private theorem theta_bridge (odd : Odd p) (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) :
    Arxiv.«2501.03234».S p = ∑ a : ZMod p, if Odd a.val then row a else 0 := by
  classical
  have zero : w 0 = 0 := by simp [coeff]
  have neg := weight_neg odd w coeff
  have total : ∑ x : ZMod p, w x = 0 := by
    have reindex := (neg_involutive : Function.Involutive (fun x : ZMod p => -x)).bijective.sum_comp w
    simp_rw [neg, sum_neg_distrib] at reindex
    omega
  let contribution (a : ZMod p) : ℤ := if Odd a.val ∨ a = 0 then 0 else -row a
  unfold Arxiv.«2501.03234».S
  calc
    _ = ∑ a ∈ Ico 1 p, contribution (a : ZMod p) := by
      apply sum_congr rfl
      intro a ha
      have nza := nonzero_cast ha
      have av := ZMod.val_natCast_of_lt (mem_Ico.mp ha).2
      unfold Arxiv.«2501.03234».S'
      by_cases parity : Odd a
      · calc
          _ = ∑ j ∈ Ico 1 p, -w ((a : ZMod p)*j) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_pos parity]
          _ = ∑ x : ZMod p, -w ((a : ZMod p)*x) := interval_sum (fun x => -w ((a : ZMod p)*x)) (by simp [zero])
          _ = contribution a := by
            have perm := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) nza) w
            change ∑ x : ZMod p, w ((a : ZMod p)*x) = ∑ x : ZMod p, w x at perm
            simp [contribution, av, parity, sum_neg_distrib, perm, total]
      · calc
          _ = ∑ j ∈ Ico 1 p, -(w j * w ((a : ZMod p)*j)) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_neg parity]
          _ = ∑ x : ZMod p, -(w x * w ((a : ZMod p)*x)) := interval_sum (fun x => -(w x * w ((a : ZMod p)*x))) (by simp [zero])
          _ = contribution a := by simp [contribution, av, parity, nza, corr, sum_neg_distrib]
    _ = ∑ a : ZMod p, contribution a := interval_sum _ (by simp [contribution])
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.neg (ZMod p))
      intro a
      change contribution a = if Odd (-a).val then row (-a) else 0
      by_cases ha : a = 0
      · simp [ha, contribution]
      simp only [odd_neg odd ha, corr_neg w row neg corr]
      by_cases parity : Odd a.val <;> simp [contribution, parity, ha]

private theorem corr_one (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) : row 1 = (p : ℤ)-1 := by
  rw [corr, ← interval_sum (fun x : ZMod p => w x * w (1*x)) (by simp [coeff])]
  calc
    _ = ∑ _a ∈ Ico 1 p, (1 : ℤ) := by
      apply sum_congr rfl
      intro a ha
      simp only [one_mul, coeff, if_neg (nonzero_cast ha)]
      rcases neg_one_pow_eq_or ℤ (a : ZMod p).val with h | h <;> rw [h] <;> norm_num
    _ = _ := by simp [Nat.cast_sub (show 1 ≤ p from (NeZero.pos p))]

private theorem orbit_identity (odd : Odd p) (row : ZMod p → ℤ)
    (neg : ∀ a, row (-a) = -row a) (inv : ∀ a, row a⁻¹ = row a) :
    (∑ a : ZMod p, if Odd a.val then row a else 0) = row 1 +
    2 * ∑ a : ZMod p, if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0 := by
  classical
  let bad (a : ZMod p) := if Odd a.val ∧ ¬Odd (a⁻¹).val then row a else 0
  let rep (a : ZMod p) := if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0
  have oneVal : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have badneg (a : ZMod p) : bad (-a⁻¹) = -bad a := by
    by_cases ha : a = 0
    · simp [ha, bad]
    simp only [bad, inv_neg, inv_inv, odd_neg odd (inv_ne_zero ha), odd_neg odd ha, not_not, neg, inv]
    by_cases oa : Odd a.val <;> by_cases oi : Odd (a⁻¹).val <;> simp [oa, oi]
  have badzero : ∑ a : ZMod p, bad a = 0 := by
    have bij : Function.Involutive (fun a : ZMod p => -a⁻¹) := by intro a; simp
    have replace := bij.bijective.sum_comp bad
    simp_rw [badneg, sum_neg_distrib] at replace
    omega
  have same : ∑ a : ZMod p, rep a⁻¹ = ∑ a : ZMod p, rep a :=
    (inv_involutive : Function.Involutive (fun a : ZMod p => a⁻¹)).bijective.sum_comp _
  have separate (a : ZMod p) : (if Odd a.val then row a else 0) =
      bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0) := by
    by_cases first : a = 1
    · simp [first, oneVal, bad, rep]
    by_cases oa : Odd a.val
    · by_cases oi : Odd (a⁻¹).val
      · have different : a.val ≠ (a⁻¹).val := by
          intro equal
          have hz : a ≠ 0 := fun h => by simp [h] at oa
          have eq := ZMod.val_injective p equal
          have square : a*a = 1 := by nth_rw 2 [eq]; exact mul_inv_cancel₀ hz
          rcases mul_self_eq_one_iff.mp square with h | h
          · exact first h
          · have contrary := (odd_neg odd (one_ne_zero : (1 : ZMod p) ≠ 0)).mp (h ▸ oa)
            exact contrary (by simp [oneVal])
        rcases lt_or_gt_of_ne different with lt | gt
        · simp [first, oa, oi, lt, not_lt_of_ge lt.le, bad, rep]
        · simp [first, oa, oi, gt, not_lt_of_ge gt.le, bad, rep, inv]
      · simp [first, oa, oi, bad, rep]
    · simp [first, oa, bad, rep]
  calc
    _ = ∑ a : ZMod p, (bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0)) := sum_congr rfl fun a _ => separate a
    _ = row 1 + 2 * ∑ a : ZMod p, rep a := by
      simp only [sum_add_distrib, badzero, same, sum_ite_eq', mem_univ, if_true]; ring

lemma floor_correlation (odd : Odd p) (a : ZMod p) (ha : Odd a.val)
    (w : ZMod p → ℤ) (hw : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) :
    (∑ x : ZMod p, w x * w (a*x)) =
    ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p) := by
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  rw [← interval_sum (fun x => w x * w (a*x)) (by simp [hw])]
  apply sum_congr rfl
  intro j hj
  have hz := nonzero_cast hj
  rw [hw,hw,if_neg hz,if_neg (mul_ne_zero hn hz),
    floor_sign odd, pow_mul, ha.neg_one_pow, ZMod.val_mul,
    ZMod.val_natCast_of_lt (mem_Ico.mp hj).2]

theorem inverse_rows (odd : Odd p) :
    Arxiv.«2501.03234».S p = (p : ℤ) - 1 +
      2 * ∑ a ∈ (univ : Finset (ZMod p)).filter
        (fun a => Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val),
          ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p) := by
  let w (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
  let row (a : ZMod p) := ∑ x : ZMod p, w x * w (a*x)
  have coeff (x : ZMod p) : w x = if x = 0 then 0 else (-1)^x.val := rfl
  have corr (a : ZMod p) : row a = ∑ x : ZMod p, w x * w (a*x) := rfl
  rw [theta_bridge odd w row coeff corr,
    orbit_identity odd row (corr_neg w row (weight_neg odd w coeff) corr) (corr_inv w row corr),
    corr_one w row coeff corr, ← sum_filter]
  congr 2
  exact sum_congr rfl fun a h => floor_correlation odd a (mem_filter.mp h).2.1 w coeff

lemma representative {a : ZMod p} (ha : Odd a.val) (h : a.val < (a⁻¹).val) :
    3 ≤ a.val ∧ a.val * (a⁻¹).val % p = 1 := by
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  have hv : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have h₁ : a.val ≠ 1 := by
    intro h₀
    have e := ZMod.val_injective p (h₀.trans hv.symm)
    rw [e, inv_one] at h
    omega
  rw [Nat.odd_iff] at ha
  refine ⟨by omega, ?_⟩
  rw [← ZMod.val_mul, mul_inv_cancel₀ hn, hv]

lemma short_bounds (hp : p.Prime) (ho : Odd p) (a : ZMod p)
    (ha : Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val)
    (hb : a.val^2 ≤ 6*p) :
    let f := ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p)
    0 ≤ f ∧ (a.val^2 ≤ 2*p+1 → 0 < f) := by
  obtain ⟨hl, he⟩ := representative ha.1 ha.2.2
  have hs := sixth hp ho ha.1 ha.2.1 hl a.val_lt (a⁻¹).val_lt he
  have div : p < (p/a.val+1)*a.val :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  dsimp only
  constructor
  · by_contra! h
    have h' : 6*(p/a.val+1) < a.val := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right h' (show 0 < a.val by omega)]
  · intro he'
    by_contra! h
    have h' : 6*(p/a.val)+1 ≤ a.val := by omega
    nlinarith [Nat.mul_le_mul_right a.val h', Nat.mul_le_mul_left a.val hl]

end Assembly

/-- A composite 2p+1 gives a pair at once, using its least factor. -/
theorem automatic_pair {p : ℕ} (ho : Odd p) (hl : 5 ≤ p) (hc : ¬ (2*p+1).Prime) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1 := by
  let a := (2*p+1).minFac
  have hq : a.Prime := Nat.minFac_prime (by omega)
  have hh : a^2 ≤ 2*p+1 := Nat.minFac_sq_le_self (by omega) hc
  obtain ⟨b,hb⟩ := Nat.minFac_dvd (2*p+1)
  change 2*p+1=a*b at hb
  have hab : Odd (a*b) := hb ▸ (show Odd (2*p+1) from ⟨p,rfl⟩)
  obtain ⟨ha,hb'⟩ := Nat.odd_mul.mp hab
  have h₁ : 3 ≤ a := by have := hq.two_le; rw [Nat.odd_iff] at ha; omega
  have h₂ : b < p := by nlinarith [Nat.mul_le_mul_right b h₁]
  have h₃ : a < b := by
    have h₄ : a ≤ b := by nlinarith
    by_contra! h₅
    have := le_antisymm h₄ h₅
    subst b
    obtain ⟨k,hk⟩ := ha
    have h₆ : p=2*(k*k+k) := by nlinarith
    exact (Nat.not_even_iff_odd.mpr ho) (h₆.symm ▸ even_two_mul _)
  refine ⟨a,b,ha,hb',h₃,h₂,hh,?_⟩
  rw [← hb, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Only the Sophie Germain prime case needs a short inverse pair. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 100000 ≤ p → (2*p+1).Prime →
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1

/-- Nonnegativity is enough on the long representatives. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 100000 ≤ p →
    let long := (univ : Finset (ZMod p)).filter (fun a =>
      (Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val) ∧ 6*p < a.val^2)
    0 ≤ ∑ a ∈ long, ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p)

theorem short_sum {p : ℕ} [Fact p.Prime] (ho : Odd p)
    (pair : ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1) :
    0 < ∑ a ∈ ((univ : Finset (ZMod p)).filter
      (fun a => Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val)).filter
      (fun a => a.val^2 ≤ 6*p), ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p) := by
  have hp : p.Prime := Fact.out
  refine sum_pos' (fun a h => ?_) ?_
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (short_bounds hp ho a (mem_filter.mp h₁).2 h₂).1
  obtain ⟨u,v,hu,hv,hlt,hvp,hb,he⟩ := pair
  have hval := ZMod.val_natCast_of_lt (hlt.trans hvp)
  have hmul : (u : ZMod p)*(v : ZMod p) = 1 := by
    apply ZMod.val_injective
    rw [← Nat.cast_mul,ZMod.val_natCast,he,ZMod.val_one'' hp.ne_one]
  have hinv : ((u : ZMod p)⁻¹).val = v := by
    rw [inv_eq_of_mul_eq_one_right hmul, ZMod.val_natCast_of_lt hvp]
  have ha : Odd (u : ZMod p).val ∧ Odd ((u : ZMod p)⁻¹).val ∧
      (u : ZMod p).val < ((u : ZMod p)⁻¹).val := by
    rw [hval,hinv]
    exact ⟨hu,hv,hlt⟩
  have ht : (u : ZMod p).val^2 ≤ 6*p := by rw [hval]; have := hp.two_le; omega
  exact ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, ht⟩,
    (short_bounds hp ho u ha ht).2 (by rw [hval]; exact hb)⟩

theorem all_primes (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime) (hl : 100000 ≤ p) :
    (p : ℤ) < Arxiv.«2501.03234».S p := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have pair : ∃ a b : ℕ, Odd a ∧ Odd b ∧ a < b ∧ b < p ∧ a^2 ≤ 2*p+1 ∧ a*b%p=1 := by
    by_cases hc : (2*p+1).Prime
    · exact h₁ p hp hl hc
    · exact automatic_pair ho (by omega) hc
  have hs := short_sum ho pair
  have ht := h₂ p hl
  rw [inverse_rows ho, ← sum_filter_add_sum_filter_not _ (fun a : ZMod p => a.val^2 ≤ 6*p)]
  rw [filter_filter _ (fun a : ZMod p => ¬ a.val^2 ≤ 6*p)]
  simp only [not_le]
  dsimp only at ht
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_1_R1.H2 := by
  intro h₁ h₂ p hp hl _
  exact all_primes h₁ h₂ p hp hl

end OMA.R_Arxiv_2501_03234_conjecture_4_1_R1_H2_R1

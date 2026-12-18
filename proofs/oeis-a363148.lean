import OMAStatements.S_oeis_a363148
import Mathlib

namespace A363148Binary
open OMA.S_oeis_a363148
theorem classNumber_le (D : ℕ) : classNumber D ≤ 3*D := by
  classical
  unfold classNumber
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hs := Nat.sqrt_le' D
  have h := Nat.sqrt_le_self D
  nlinarith only [hs,h]

theorem bounds_of_reduced {D a : ℕ} {b : ℤ} (hf : isReduced D a b) :
    1 ≤ a ∧ a ≤ Nat.sqrt D ∧ b.natAbs ≤ Nat.sqrt D := by
  obtain ⟨c,ha,hb,hac,heq,-,-⟩ := hf
  have hb' : ((b.natAbs:ℕ):ℤ)^2 ≤ (a:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hb 2
  have hab : (b:ℤ)^2 ≤ (a:ℤ)^2 := by simpa [Int.natCast_natAbs, sq_abs] using hb'
  have hc : (a:ℤ) ≤ (c:ℤ) := by exact_mod_cast hac
  have hs : (a:ℤ)^2 ≤ D := by nlinarith [mul_nonneg (show 0 ≤ (a:ℤ) by positivity) (sub_nonneg.mpr hc), sq_nonneg (a:ℤ)]
  have hfin : a ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by simpa [← pow_two] using (show a^2 ≤ D by exact_mod_cast hs))
  exact ⟨ha,hfin,hb.trans hfin⟩

end A363148Binary

namespace A363148Aux

open Finset Filter

noncomputable def term (χ : ℕ → ℝ) (i : ℕ) : ℝ := χ (i+1) / (i+1:ℝ)^2
noncomputable def series (χ : ℕ → ℝ) : ℝ := ∑' i, term χ i

theorem term_summable {χ : ℕ → ℝ} (h : ∀ n, |χ n| ≤ 1) : Summable (term χ) := by
  have base := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  have shifted := (summable_nat_add_iff 1).2 base
  apply shifted.of_norm_bounded
  intro i
  simpa [term, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (i+1:ℝ)), Nat.cast_add_one]
    using (div_le_div_of_nonneg_right (h (i+1)) (sq_nonneg (i+1:ℝ)))

theorem abs_tail {χ : ℕ → ℝ} (h : ∀ n, |χ n| ≤ 1) {k : ℕ} (hk : 0 < k) :
    |∑' i, term χ (i+k)| ≤ 1/(k:ℝ) := by
  have hs := (summable_nat_add_iff k).2 (term_summable h)
  have point (i : ℕ) : |term χ (i+k)| ≤ 1/((i:ℝ)+k) - 1/((i:ℝ)+k+1) := by
    have hx : 0 < (i:ℝ)+k := by positivity
    calc
      _ ≤ 1/((i:ℝ)+k+1)^2 := by
        simpa [term, abs_div, Nat.cast_add, abs_of_nonneg (sq_nonneg ((i:ℝ)+k+1))] using
          (div_le_div_of_nonneg_right (h (i+k+1)) (sq_nonneg ((i:ℝ)+k+1)))
      _ ≤ _ := by
        have hx' : 0 < (i:ℝ)+k+1 := by positivity
        field_simp
        nlinarith [sq_nonneg ((i:ℝ)+k)]
  have finite (m : ℕ) :
      |∑ i ∈ range m, term χ (i+k)| ≤ 1/(k:ℝ) - 1/((m:ℝ)+k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hp := point m
      rw [Nat.cast_succ, add_right_comm (m:ℝ) 1 (k:ℝ)]
      linarith [abs_add_le (∑ i ∈ range m, term χ (i+k)) (term χ (m+k))]
  apply le_of_tendsto' (hs.hasSum.tendsto_sum_nat.abs)
  intro m
  exact (finite m).trans (sub_le_self _ (by positivity))

theorem series_pos_lower {χ : ℕ → ℝ} (h : ∀ n, |χ n| ≤ 1) (one : χ 1 = 1) :
    (1:ℝ)/4 ≤ series χ := by
  have split := (term_summable h).sum_add_tsum_nat_add 2
  have ht := (abs_le.mp (abs_tail h (k:=2) (by decide))).1
  have htwo := (abs_le.mp (h 2)).1
  norm_num [Finset.sum_range_succ, term, one] at split ⊢
  unfold series
  change _ ≤ ∑' i, χ (i+1) / (i+1:ℝ)^2
  norm_num [term] at ht
  linarith

theorem series_upper {χ : ℕ → ℝ} (h : ∀ n, |χ n| ≤ 1) : series χ ≤ 2 := by
  have split := (term_summable h).sum_add_tsum_nat_add 1
  have ht := (abs_le.mp (abs_tail h (k:=1) (by decide))).2
  have hone := (abs_le.mp (h 1)).2
  simp only [Finset.sum_range_one] at split
  have first : term χ 0 = χ 1 := by simp [term]
  rw [first] at split
  norm_num at ht
  unfold series
  linarith

theorem series_separation {χ ψ : ℕ → ℝ} (hc : ∀ n, |χ n| ≤ 1) (hp : ∀ n, |ψ n| ≤ 1)
    (positive : ∀ n, 1 ≤ n → n ≤ 100 → χ n = 1) (negative : ψ 5 = -1) :
    (3:ℝ)/50 ≤ series χ - series ψ := by
  have sc := (term_summable hc).sum_add_tsum_nat_add 100
  have sp := (term_summable hp).sum_add_tsum_nat_add 100
  have tc := (abs_le.mp (abs_tail hc (k:=100) (by decide))).1
  have tp := (abs_le.mp (abs_tail hp (k:=100) (by decide))).2
  have initialSum : (2:ℝ)/25 ≤ ∑ i ∈ range 100, (term χ i - term ψ i) := by
    have oneTerm : term χ 4 - term ψ 4 = (2:ℝ)/25 := by
      norm_num [term, positive 5 (by decide) (by decide), negative]
    rw [← oneTerm]
    apply Finset.single_le_sum (f:=fun i => term χ i - term ψ i) _ (by decide : 4 ∈ range 100)
    intro i hi
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [positive (i+1) (by omega) (by have := Finset.mem_range.mp hi; omega)]
    exact (abs_le.mp (hp _)).2
  rw [Finset.sum_sub_distrib] at initialSum
  unfold series
  norm_num at tc tp
  linarith

end A363148Aux

open Filter Set
open scoped Topology

namespace A363148Limits

private theorem bounded_exponent {F : Filter ℕ} [NeBot F] (hF : F ≤ atTop)
    {f : ℕ → ℝ} {a b l u v w : ℝ} (hl : 0 < l) (hv : 0 < v)
    (ha : ∀ᶠ n in F, l ≤ f n / (n : ℝ) ^ a ∧ f n / (n : ℝ) ^ a ≤ u)
    (hb : ∀ᶠ n in F, v ≤ f n / (n : ℝ) ^ b ∧ f n / (n : ℝ) ^ b ≤ w) :
    a = b := by
  have compare (x y lower upper : ℝ) (hxy : x < y) (hpos : 0 < lower)
      (hx : ∀ᶠ n in F, f n / (n : ℝ) ^ x ≤ upper)
      (hy : ∀ᶠ n in F, lower ≤ f n / (n : ℝ) ^ y) : False := by
    have hp : ∀ᶠ n : ℕ in F, 0 < n := hF (eventually_gt_atTop 0)
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (y - x)) F atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hxy)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).mono_left hF
    have hbig : ∀ᶠ n : ℕ in F, upper / lower < (n : ℝ) ^ (y - x) :=
      ht (eventually_gt_atTop (upper / lower))
    have impossible : ∀ᶠ n in F, False := by
      filter_upwards [hp, hx, hy, hbig] with n hn hnx hny hnl
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hpx := Real.rpow_pos_of_pos hn' x
      have hpy := Real.rpow_pos_of_pos hn' y
      have hratio : (n : ℝ) ^ (y - x) * (n : ℝ) ^ x = (n : ℝ) ^ y := by
        rw [← Real.rpow_add hn']
        congr 1
        ring
      have hlo := (le_div_iff₀ hpy).mp hny
      have hhi := (div_le_iff₀ hpx).mp hnx
      have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp hnl) hpx
      apply (not_lt_of_ge (hlo.trans hhi))
      calc
        upper * (n : ℝ) ^ x < ((n : ℝ) ^ (y - x) * lower) * (n : ℝ) ^ x := hlt
        _ = lower * (n : ℝ) ^ y := by rw [← hratio]; ring
    exact NeBot.ne inferInstance (eventually_false_iff_eq_bot.mp impossible)
  rcases lt_trichotomy a b with h | h | h
  · exact (compare a b v u h hv (ha.mono fun _ h => h.2) (hb.mono fun _ h => h.1)).elim
  · exact h
  · exact (compare b a l w h hl (hb.mono fun _ h => h.2) (ha.mono fun _ h => h.1)).elim

/-- Two cofinal sets with separated normalized values rule out a positive power-law asymptotic. -/
theorem no_power_asymptotic {F : Filter ℕ} [NeBot F] (hF : F ≤ atTop)
    (f : ℕ → ℝ) (a l u : ℝ) (hl : 0 < l)
    (hbound : ∀ᶠ n in F, l ≤ f n / (n : ℝ) ^ a ∧ f n / (n : ℝ) ^ a ≤ u)
    {A B : Set ℕ} (hA : ∃ᶠ n in F, n ∈ A) (hB : ∃ᶠ n in F, n ∈ B)
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ i ∈ A, ∀ j ∈ B, f j / (j : ℝ) ^ a + ε ≤ f i / (i : ℝ) ^ a) :
    ¬ ∃ d c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => f n / (c * (n : ℝ) ^ d)) F (𝓝 1) := by
  rintro ⟨d, c, hc, hd⟩
  have hd' : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ d) F (𝓝 c) := by
    convert tendsto_const_nhds.mul hd using 1
    · ext n
      have hpow : (n : ℝ) ^ d = 0 ∨ (n : ℝ) ^ d ≠ 0 := em _
      rcases hpow with h | h
      · simp [h]
      · field_simp
    · simp
  have interval : ∀ᶠ n in F, f n / (n : ℝ) ^ d ∈ Ioo (c / 2) (2 * c) :=
    hd' (Ioo_mem_nhds (by linarith) (by linarith))
  have had := bounded_exponent hF hl (show 0 < c / 2 by positivity) hbound
    (interval.mono fun _ h => ⟨h.1.le, h.2.le⟩)
  subst d
  have closed : ∀ᶠ n in F, f n / (n : ℝ) ^ a ∈ Ioo (c - ε / 2) (c + ε / 2) :=
    hd' (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨i, hi, hAi⟩ := (hA.and_eventually closed).exists
  obtain ⟨j, hj, hBj⟩ := (hB.and_eventually closed).exists
  have hij := hgap i hi j hj
  linarith [hAi.2, hBj.1]

/-- Vanishing additive errors preserve lower and upper bounds and a fixed gap. -/
theorem no_power_asymptotic_of_error_of_gap {S A B : Set ℕ} (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.Infinite) (hB : B.Infinite) (f g : ℕ → ℝ)
    (a l u gap : ℝ) (hl : 0 < l) (hsep : 0 < gap)
    (hbound : ∀ᶠ n in atTop ⊓ 𝓟 S, l ≤ g n ∧ g n ≤ u)
    (hgap : ∀ i ∈ A, ∀ j ∈ B, g j + gap ≤ g i)
    (herror : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ a - g n) (atTop ⊓ 𝓟 S) (𝓝 0)) :
    ¬ ∃ d c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => f n / (c * (n : ℝ) ^ d)) (atTop ⊓ 𝓟 S) (𝓝 1) := by
  let δ := min (l / 2) (gap / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδl : δ ≤ l / 2 := min_le_left _ _
  have hδg : δ ≤ gap / 4 := min_le_right _ _
  have hsmall : ∀ᶠ n in atTop ⊓ 𝓟 S, f n / (n : ℝ) ^ a - g n ∈ Ioo (-δ) δ :=
    herror (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
  have ha : ∃ᶠ n in atTop ⊓ 𝓟 S, n ∈ A := by
    apply frequently_inf_principal.mpr
    exact (Nat.frequently_atTop_iff_infinite.mpr hA).mono fun _ h => ⟨hAS h, h⟩
  have hb : ∃ᶠ n in atTop ⊓ 𝓟 S, n ∈ B := by
    apply frequently_inf_principal.mpr
    exact (Nat.frequently_atTop_iff_infinite.mpr hB).mono fun _ h => ⟨hBS h, h⟩
  have hnonempty : NeBot (atTop ⊓ 𝓟 S) := by
    constructor
    intro heq
    rw [heq] at ha
    simp at ha
  refine no_power_asymptotic (F := atTop ⊓ 𝓟 S) inf_le_left f a (l / 2) (u + δ)
    (by positivity) ?_ (ha.and_eventually hsmall) (hb.and_eventually hsmall)
    (ε := gap / 2) (by linarith) ?_
  · filter_upwards [hbound, hsmall] with n hn hs
    exact ⟨by linarith [hn.1, hs.1], by linarith [hn.2, hs.2]⟩
  · intro i hi j hj
    linarith [hgap i hi.1 j hj.1, hi.2.1, hj.2.2]

/-- Vanishing additive errors preserve lower and upper bounds and a fixed gap. -/
theorem no_power_asymptotic_of_error {S A B : Set ℕ} (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.Infinite) (hB : B.Infinite) (f g : ℕ → ℝ)
    (a l u low high : ℝ) (hl : 0 < l) (hsep : low < high)
    (hbound : ∀ᶠ n in atTop ⊓ 𝓟 S, l ≤ g n ∧ g n ≤ u)
    (hhigh : ∀ i ∈ A, high ≤ g i) (hlow : ∀ j ∈ B, g j ≤ low)
    (herror : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ a - g n) (atTop ⊓ 𝓟 S) (𝓝 0)) :
    ¬ ∃ d c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => f n / (c * (n : ℝ) ^ d)) (atTop ⊓ 𝓟 S) (𝓝 1) := by
  refine no_power_asymptotic_of_error_of_gap hAS hBS hA hB f g a l u (high - low)
    hl (sub_pos.mpr hsep) hbound ?_ herror
  intro i hi j hj
  linarith [hhigh i hi, hlow j hj]


end A363148Limits

namespace A363148Correction

/-- The two lower-order class numbers and the integer quotient contribute at most 20p. -/
theorem abs_correction_le (p h₂ h₃ : ℕ)
    (h₂bound : h₂ ≤ 12 * p) (h₃bound : h₃ ≤ 9 * p) :
    |(h₂ : ℝ) / 16 + (h₃ : ℝ) / 12 - (((p + 19) / 24 : ℕ) : ℝ) / 2| ≤ 20 * p := by
  have h₂' : (h₂ : ℝ) ≤ 12 * (p : ℝ) := by exact_mod_cast h₂bound
  have h₃' : (h₃ : ℝ) ≤ 9 * (p : ℝ) := by exact_mod_cast h₃bound
  have hq_nat : (p + 19) / 24 ≤ p := by omega
  have hq : (((p + 19) / 24 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq_nat
  apply abs_le.mpr
  constructor
  · linarith only [hq, Nat.cast_nonneg (α := ℝ) h₂, Nat.cast_nonneg (α := ℝ) h₃,
      Nat.cast_nonneg (α := ℝ) p]
  · linarith only [h₂', h₃', Nat.cast_nonneg (α := ℝ) ((p + 19) / 24),
      Nat.cast_nonneg (α := ℝ) p]


end A363148Correction

open Filter

namespace A363148Progression

open OMA.S_oeis_a363148 (chi)

theorem chi_abs (p n : ℕ) : |chi p n| ≤ 1 := by
  rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;>
    simp [chi, h]

@[simp] theorem chi_one (p : ℕ) : chi p 1 = 1 := by simp [chi]

def plusModulus : ℕ := 4 * Nat.factorial 100

def Plus (p : ℕ) : Prop := p.Prime ∧ p ≡ 1 [MOD plusModulus]

def Minus (p : ℕ) : Prop := p.Prime ∧ p ≡ 73 [MOD 120]

theorem plus_frequently : ∃ᶠ p in atTop, Plus p :=
  Nat.frequently_atTop_prime_and_modEq (Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 4) (Nat.factorial_pos 100))) (Nat.coprime_one_left _)

theorem minus_frequently : ∃ᶠ p in atTop, Minus p :=
  Nat.frequently_atTop_prime_and_modEq (by decide) (by decide)

theorem plus_factors (n : ℕ) (hn : 0 < n) (hN : n ≤ 100) : 4 * n ∣ plusModulus :=
  Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial hn hN)

theorem plus_mod24 {p : ℕ} (hp : Plus p) : p.Prime ∧ p % 24 = 1 := by
  refine ⟨hp.1, ?_⟩
  exact (hp.2.of_dvd (plus_factors 6 (by decide) (by decide)) :
    p ≡ 1 [MOD 24])

theorem minus_mod24 {p : ℕ} (hp : Minus p) : p.Prime ∧ p % 24 = 1 := by
  refine ⟨hp.1, ?_⟩
  exact (hp.2.of_dvd (by decide : 24 ∣ 120) : p ≡ 73 [MOD 24])

private theorem odd_of_mod24 {p : ℕ} (hp : p % 24 = 1) : Odd p := by
  rw [Nat.odd_iff]
  omega

theorem chi_plus {p n : ℕ} (hp : Plus p) (hn : 0 < n) (hN : n ≤ 100) :
    chi p n = 1 := by
  have hm : p ≡ 1 [MOD (4 * n)] := hp.2.of_dvd (plus_factors n hn hN)
  change p % (4 * n) = 1 % (4 * n) at hm
  rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * n)] at hm
  simp [chi, jacobiSym.mod_right' n (odd_of_mod24 (plus_mod24 hp).2), hm]

theorem chi_minus {p : ℕ} (hp : Minus p) : chi p 5 = -1 := by
  have hm : p % 20 = 13 := (hp.2.of_dvd (by decide : 20 ∣ 120) : p ≡ 73 [MOD 20])
  have h5 : jacobiSym 5 13 = -1 := by norm_num
  change (jacobiSym (5 : ℤ) p : ℝ) = -1
  have h := jacobiSym.mod_right' (5 : ℕ) (odd_of_mod24 (minus_mod24 hp).2)
  have hz : jacobiSym (5 : ℤ) p = -1 := h.trans (by rw [hm]; exact h5)
  rw [hz]
  norm_num

end A363148Progression

open Filter Topology

namespace A363148Error

theorem normalized {g e : ℕ → ℝ} (he : ∀ p : ℕ, 1 ≤ p → |e p| ≤ 20 * p) :
    Tendsto (fun p : ℕ => ((p:ℝ) ^ (3/2:ℝ) * g p + e p) / (p:ℝ) ^ (3/2:ℝ) - g p)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun p : ℕ => 20 * (p : ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (20 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hz : (p : ℝ) ^ (3/2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hs : ((p:ℝ) ^ (3/2:ℝ) * g p + e p) / (p:ℝ) ^ (3/2:ℝ) - g p =
      e p / (p:ℝ) ^ (3/2:ℝ) := by field_simp; ring
  rw [hs, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  calc
    _ ≤ 20 * p / (p:ℝ) ^ (3/2:ℝ) := div_le_div_of_nonneg_right (he p hp) (by positivity)
    _ = 20 * (p:ℝ) ^ (-(1/2):ℝ) := by
      rw [mul_div_assoc]
      congr 1
      calc
        (p:ℝ) / (p:ℝ) ^ (3/2:ℝ) = (p:ℝ) ^ (1:ℝ) / (p:ℝ) ^ (3/2:ℝ) := by simp
        _ = (p:ℝ) ^ (-(1/2):ℝ) := by rw [← Real.rpow_sub hpos]; congr 1; norm_num

end A363148Error
open Filter Topology
open OMA.S_oeis_a363148

namespace A363148Solution

private theorem denom_pos : 0 < 96 * Real.pi^2 := by positivity

private theorem term_eq (p : ℕ) :
    mainTerm p = A363148Aux.series (chi p) / (96 * Real.pi^2) := rfl

private theorem mainTerm_bounds (p : ℕ) :
    (1/4) / (96 * Real.pi^2) ≤ mainTerm p ∧ mainTerm p ≤ 2 / (96 * Real.pi^2) := by
  rw [term_eq]
  exact ⟨div_le_div_of_nonneg_right
    (A363148Aux.series_pos_lower (A363148Progression.chi_abs p)
      (A363148Progression.chi_one p)) denom_pos.le,
    div_le_div_of_nonneg_right
      (A363148Aux.series_upper (A363148Progression.chi_abs p)) denom_pos.le⟩

private theorem error :
    Tendsto (fun p : ℕ => count p / (p : ℝ) ^ (3/2 : ℝ) - mainTerm p) atTop (𝓝 0) := by
  apply A363148Error.normalized
  intro p _
  exact A363148Correction.abs_correction_le p _ _
    (by simpa only [← Nat.mul_assoc] using A363148Binary.classNumber_le (4*p))
    (by simpa only [← Nat.mul_assoc] using A363148Binary.classNumber_le (3*p))

private theorem count_pos : ∀ᶠ p in atTop, 0 < count p := by
  let l : ℝ := (1/4) / (96 * Real.pi^2)
  have hl : 0 < l := by dsimp [l]; positivity
  have hsmall : ∀ᶠ p in atTop, -l < count p / (p:ℝ)^(3/2:ℝ) - mainTerm p :=
    error (Ioi_mem_nhds (neg_lt_zero.mpr hl))
  filter_upwards [hsmall, eventually_gt_atTop (0:ℕ)] with p hp hn
  have hpos : (0:ℝ) < p := by exact_mod_cast hn
  have := (mainTerm_bounds p).1
  have hq : 0 < count p / (p:ℝ)^(3/2:ℝ) := by dsimp [l] at hp; linarith
  simpa only [zero_mul] using (lt_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mp hq

private def residue : Set ℕ := {p | p.Prime ∧ p % 24 = 1}

private theorem no_asymptotic :
    ¬ ∃ d c : ℝ, 0 < c ∧ Tendsto (fun p : ℕ => count p / (c * (p:ℝ)^d))
      (atTop ⊓ 𝓟 residue) (𝓝 1) := by
  apply A363148Limits.no_power_asymptotic_of_error_of_gap
    (A := {p | A363148Progression.Plus p}) (B := {p | A363148Progression.Minus p})
    (fun _ => A363148Progression.plus_mod24)
    (fun _ => A363148Progression.minus_mod24)
    (Nat.frequently_atTop_iff_infinite.mp A363148Progression.plus_frequently)
    (Nat.frequently_atTop_iff_infinite.mp A363148Progression.minus_frequently)
    count mainTerm (3/2) ((1/4) / (96*Real.pi^2)) (2 / (96*Real.pi^2))
    ((3/50) / (96*Real.pi^2)) (by positivity) (by positivity)
    (Eventually.of_forall mainTerm_bounds) ?_ (error.mono_left inf_le_left)
  intro i hi j hj
  have h := A363148Aux.series_separation (A363148Progression.chi_abs i)
    (A363148Progression.chi_abs j) (fun n hn hN => A363148Progression.chi_plus hi hn hN)
    (A363148Progression.chi_minus hj)
  rw [term_eq, term_eq, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) denom_pos.le

theorem result :
    ¬ ∃ (d : ℝ) (c : ℕ → ℝ),
      (∀ r ∈ ({1, 5, 13, 17} : Finset ℕ), 0 < c r) ∧
      Tendsto (fun p : ℕ => count p / (c (p % 24) * (p : ℝ) ^ d))
        (atTop ⊓ 𝓟 eligible) (𝓝 1) := by
  rintro ⟨d, c, hc, h⟩
  have hr : ∀ᶠ p in atTop ⊓ 𝓟 residue, p ∈ residue :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hp : ∀ᶠ p in atTop ⊓ 𝓟 residue, p ∈ eligible := by
    filter_upwards [hr, (eventually_gt_atTop (5:ℕ)).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 residue ≤ atTop), count_pos.filter_mono
      (inf_le_left : atTop ⊓ 𝓟 residue ≤ atTop)] with p hp h5 hpos
    rcases hp with ⟨hprime, hmod⟩
    exact ⟨hprime, h5, by omega, hpos⟩
  have hm : atTop ⊓ 𝓟 residue ≤ atTop ⊓ 𝓟 eligible :=
    le_inf inf_le_left (le_principal_iff.mpr hp)
  apply no_asymptotic
  refine ⟨d, c 1, hc 1 (by decide), ?_⟩
  apply (tendsto_congr' ?_).mp (h.mono_left hm)
  filter_upwards [hr] with p hp
  rw [hp.2]

end A363148Solution

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363148.main) := A363148Solution.result

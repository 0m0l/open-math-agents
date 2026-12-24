import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Outer-range density by disjoint prime intervals and a low-digit sieve.
The medium-prime-divisor strategy is credited in the merged reduction to
PianothShaveck, note 366061; reduction by gdinsdale, Apache-2.0.
-/

open Finset
open scoped Classical

namespace Outer396

private def primesIn (l h : ℕ) : Finset ℕ := (Ioc l h).filter Nat.Prime

private theorem mem_primesIn {l h p : ℕ} :
    p ∈ primesIn l h ↔ l < p ∧ p ≤ h ∧ p.Prime := by
  simp [primesIn, and_assoc]

private theorem splitSum (f : ℕ → ℝ) {l b h : ℕ} (hl : l ≤ b) (hh : b ≤ h) :
    (∑ p ∈ primesIn l h, f p) =
      (∑ p ∈ primesIn l b, f p) + ∑ p ∈ primesIn b h, f p := by
  have he : primesIn l h = primesIn l b ∪ primesIn b h := by
    ext p
    simp only [mem_union, mem_primesIn]
    constructor
    · rintro ⟨hlp, hph, hp⟩
      by_cases hpb : p ≤ b
      · exact Or.inl ⟨hlp, hpb, hp⟩
      · exact Or.inr ⟨by omega, hph, hp⟩
    · rintro (⟨hlp, hpb, hp⟩ | ⟨hbp, hph, hp⟩)
      · exact ⟨hlp, hpb.trans hh, hp⟩
      · exact ⟨hl.trans_lt hbp, hph, hp⟩
  have hd : Disjoint (primesIn l b) (primesIn b h) := disjoint_left.mpr (fun p hp hq => by
    have := mem_primesIn.mp hp
    have := mem_primesIn.mp hq
    omega)
  rw [he, sum_union hd]

private theorem logTwo : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  constructor
  · linarith
  · have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h₂]

private theorem logSixteen : Real.log 16 ≤ 4 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num <;> linarith [logTwo.2]

private theorem growth (j : ℕ) (hj : 4 ≤ j) : (32 : ℝ) * (j + 1) ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    push_cast
    rw [pow_succ]
    have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

set_option maxHeartbeats 0 in
private theorem thetaLower (j : ℕ) (hj : 4 ≤ j) :
    (16 : ℝ) ^ j / 4 ≤ Chebyshev.theta ((16 : ℝ) ^ j) := by
  have h := Chebyshev.theta_ge (16 ^ j)
  push_cast at h
  have hx : (0 : ℝ) < 16 ^ j := by positivity
  have hy : (0 : ℝ) < 4 ^ j := by positivity
  have hsq : (16 : ℝ) ^ j = (4 ^ j) ^ 2 := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hsqrt : Real.sqrt ((16 : ℝ) ^ j) = 4 ^ j := by
    rw [hsq, Real.sqrt_sq hy.le]
  have hlog : Real.log ((16 : ℝ) ^ j) ≤ 4 * j := by
    rw [Real.log_pow]
    nlinarith [logSixteen, show (0 : ℝ) ≤ j by positivity]
  have hlog' : Real.log ((16 : ℝ) ^ j + 1) ≤ 4 * (j + 1) := by
    calc
      _ ≤ Real.log ((16 : ℝ) ^ (j + 1)) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ]
        have : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
        linarith
      _ = (j + 1 : ℕ) * Real.log 16 := Real.log_pow _ _
      _ ≤ _ := by push_cast; nlinarith [logSixteen, show (0 : ℝ) ≤ j by positivity]
  have hg := growth j hj
  have hj' : (0 : ℝ) ≤ j := by positivity
  have hy1 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have herr : 4 * (j + 1 : ℝ) + 8 * j * (4 : ℝ) ^ j ≤ (16 : ℝ) ^ j / 4 := by
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) hy.le]
  rw [hsqrt] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr logTwo.1) hx.le,
    mul_nonneg (sub_nonneg.mpr hlog) hy.le]

set_option maxHeartbeats 0 in
private theorem bandOne (j : ℕ) (hj : 4 ≤ j) :
    1 / (32 * (j + 1 : ℝ)) ≤
      ∑ p ∈ primesIn (16 ^ j) (16 ^ (j + 1)), (p : ℝ)⁻¹ := by
  let l : ℕ := 16 ^ j
  let h : ℕ := 16 ^ (j + 1)
  have hl : 0 < l := by positivity
  have hh : h = 16 * l := by simp [h, l, pow_succ, mul_comm]
  have hlh : l ≤ h := by omega
  have hth := thetaLower (j + 1) (by omega)
  have htl := Chebyshev.theta_le_log4_mul_x (x := (l : ℝ)) (by positivity)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num <;> linarith [logTwo.2]
  have hs := splitSum (fun p => Real.log (p : ℝ)) (Nat.zero_le l) hlh
  have he (n : ℕ) : (∑ p ∈ primesIn 0 n, Real.log (p : ℝ)) = Chebyshev.theta n := by
    simp [primesIn, Chebyshev.theta]
  simp only [he] at hs
  have hhR : (h : ℝ) = 16 * l := by exact_mod_cast hh
  have hth' : (h : ℝ) / 4 ≤ Chebyshev.theta h := by simpa [h] using hth
  have hsum : (h : ℝ) / 8 ≤ ∑ p ∈ primesIn l h, Real.log (p : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog4) (show (0 : ℝ) ≤ l by positivity)]
  have hlogh : Real.log (h : ℝ) ≤ 4 * (j + 1 : ℝ) := by
    simp only [h, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
    nlinarith [logSixteen, show (0 : ℝ) ≤ j by positivity]
  have hbound : (∑ p ∈ primesIn l h, Real.log (p : ℝ)) ≤
      (4 * (j + 1 : ℝ) * h) * ∑ p ∈ primesIn l h, (p : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨_, hph, hprime⟩ := mem_primesIn.mp hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hphR : (p : ℝ) ≤ h := by exact_mod_cast hph
    have hlogp := (Real.log_le_log hpR hphR).trans hlogh
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hpR).2
    exact mul_le_mul hlogp hphR hpR.le (by positivity)
  change 1 / (32 * (j + 1 : ℝ)) ≤ ∑ p ∈ primesIn l h, (p : ℝ)⁻¹
  apply (div_le_iff₀ (by positivity)).2
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by positivity)
  apply (mul_le_mul_iff_of_pos_left hhpos).mp
  calc
    (h : ℝ) * 1 = 8 * ((h : ℝ) / 8) := by ring
    _ ≤ 8 * (∑ p ∈ primesIn l h, Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 8 * ((4 * (j + 1 : ℝ) * h) * ∑ p ∈ primesIn l h, (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

private theorem bandMass (j a L : ℕ) (hj : 4 ≤ j) (hL : j + a ≤ L) :
    (a : ℝ) / (32 * L) ≤ ∑ p ∈ primesIn (16 ^ j) (16 ^ (j + a)), (p : ℝ)⁻¹ := by
  induction a with
  | zero => simp [primesIn]
  | succ a ih =>
    have hsplit := splitSum (fun p => (p : ℝ)⁻¹)
      (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : j ≤ j + a))
      (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : j + a ≤ j + (a + 1)))
    rw [hsplit]
    have h₁ := ih (by omega)
    have h₂ := bandOne (j + a) (by omega)
    have h₃ : 1 / (32 * (L : ℝ)) ≤ 1 / (32 * ((j + a : ℕ) + 1 : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (j : ℝ) + a + 1 ≤ L := by exact_mod_cast hL
      push_cast
      linarith
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    push_cast at h₁ h₂ h₃ ⊢
    rw [add_div]
    exact add_le_add h₁ (h₃.trans h₂)

private theorem floorHalf {N P : ℕ} (hp : 0 < P) (hPN : P ≤ N) :
    (N : ℝ) / (2 * P) ≤ (N / P : ℕ) := by
  have hq : 1 ≤ N / P := Nat.div_pos hPN hp
  have hdiv := Nat.mod_add_div N P
  have hmod := Nat.mod_lt N hp
  have hn : N ≤ 2 * P * (N / P) := by
    have hPq := Nat.mul_le_mul_left P hq
    nlinarith
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast (by simpa [mul_comm, mul_left_comm, mul_assoc] using hn : N ≤ N / P * (2 * P))

private theorem primeProdLe (s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) : ∏ p ∈ s, p ≤ n := by
  have hsub : s ⊆ n.primeFactors := by
    intro p hp
    have h := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨h.1, h.2, hn.ne'⟩
  have hle : (∏ p ∈ s, p) ≤ ∏ p ∈ n.primeFactors, p := by
    apply prod_le_prod_of_subset_of_one_le hsub
    · intro p hp
      exact Nat.zero_le p
    · intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  exact hle.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

set_option maxHeartbeats 0 in
private theorem logMass (N : ℕ) (hN : 1 < N) :
    ∑ p ∈ primesIn 0 N, Real.log (p : ℝ) / p ≤ 2 * Real.log N := by
  let P := primesIn 0 N
  have h₁ : (N : ℝ) / 2 * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      ∑ p ∈ P, (N / p : ℕ) * Real.log (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpos, hle, hprime⟩ := mem_primesIn.mp hp
    have hf := floorHalf hpos hle
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    calc
      _ = ((N : ℝ) / (2 * p)) * Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf hlog
  have h₂ : (∑ p ∈ P, (N / p : ℕ) * Real.log (p : ℝ)) ≤
      ∑ n ∈ Ioc 0 N, ∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0 := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp0, _, hpprime⟩ := mem_primesIn.mp hp
    let Z := (Ioc 0 N).filter (fun n => p ∣ n)
    let f := fun t : ℕ => p * (t + 1)
    have hmap : Set.MapsTo f (range (N / p) : Set ℕ) (Z : Set ℕ) := by
      intro t ht
      have htr := mem_range.mp ht
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [f]; positivity, ?_⟩, ⟨t + 1, rfl⟩⟩
      exact (Nat.mul_le_mul_left p (by omega : t + 1 ≤ N / p)).trans
        (by simpa [mul_comm] using Nat.div_mul_le_self N p)
    have hinj : Set.InjOn f (range (N / p) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp [f] at hxy
      have h := Nat.eq_of_mul_eq_mul_left hp0 hxy
      omega
    have hcount : N / p ≤ Z.card := by
      simpa using card_le_card_of_injOn f hmap hinj
    rw [← sum_filter]
    change (N / p : ℕ) * Real.log (p : ℝ) ≤ ∑ _n ∈ Z, Real.log (p : ℝ)
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
      (Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le))
  have h₃ : (∑ n ∈ Ioc 0 N, ∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, Real.log (N : ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
        rw [← sum_filter]
        let S := P.filter (fun p => p ∣ n)
        have hs : ∀ p ∈ S, p.Prime ∧ p ∣ n := by
          intro p hp
          obtain ⟨hpP, hd⟩ := mem_filter.mp hp
          exact ⟨(mem_primesIn.mp hpP).2.2, hd⟩
        have hprod := primeProdLe S n hn0 hs
        have hp0 : ∀ p ∈ S, (p : ℝ) ≠ 0 := by
          intro p hp
          exact_mod_cast (hs p hp).1.ne_zero
        have hprod0 : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := by
          exact prod_pos (fun p hp => by exact_mod_cast (hs p hp).1.pos)
        change (∑ p ∈ S, Real.log (p : ℝ)) ≤ _
        rw [← Real.log_prod hp0]
        apply Real.log_le_log hprod0
        rw [← Nat.cast_prod]
        exact_mod_cast hprod.trans hnN
      _ = _ := by simp [nsmul_eq_mul]
  have h := h₁.trans (h₂.trans h₃)
  apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < (N : ℝ) / 2 by positivity)).mp
  calc
    _ ≤ (N : ℝ) * Real.log N := h
    _ = _ := by ring

private def shift (M t i : ℕ) : ℕ := M * (t + 1) - 1 - i

private theorem shiftAdd {M t i : ℕ} (hi : i + 1 < M) :
    shift M t i + (i + 1) = M * (t + 1) := by
  have hm := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1)
  unfold shift
  omega

private theorem shiftPos {M t i : ℕ} (hi : i + 1 < M) : 0 < shift M t i := by
  have hm := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1)
  have := shiftAdd (t := t) hi
  omega

private theorem shiftLe {M T t i : ℕ} (ht : t < T) : shift M t i ≤ M * T :=
  (by unfold shift; omega : shift M t i ≤ M * (t + 1)).trans
    (Nat.mul_le_mul_left _ (by omega))

private noncomputable def low (p j : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => ∀ l : ℕ, 1 ≤ l → l ≤ j → 2 * (x % p ^ l) < p ^ l)
    (fun _ => Classical.propDecidable _) (range (p ^ j))

private theorem mem_low {p j x : ℕ} :
    x ∈ low p j ↔ x < p ^ j ∧ ∀ l : ℕ, 1 ≤ l → l ≤ j → 2 * (x % p ^ l) < p ^ l := by
  unfold low
  exact (@Finset.mem_filter ℕ
    (fun z => ∀ l : ℕ, 1 ≤ l → l ≤ j → 2 * (z % p ^ l) < p ^ l)
    (fun _ => Classical.propDecidable _) (range (p ^ j)) x).trans
      (and_congr mem_range Iff.rfl)

private theorem lowCard {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (low p j).card ≤ ((p + 1) / 2) ^ j := by
  induction j with
  | zero =>
    have hs : low p 0 ⊆ range (p ^ 0) := by
      intro x hx
      exact mem_range.mpr (mem_low.mp hx).1
    simpa using card_le_card hs
  | succ j ih =>
    let f := fun x : ℕ => (x / p ^ j, x % p ^ j)
    have hmap : Set.MapsTo f (low p (j + 1) : Set ℕ)
        ((range ((p + 1) / 2) ×ˢ low p j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx
      obtain ⟨hxl, hxgood⟩ := mem_low.mp (show x ∈ low p (j + 1) from hx)
      have htop := hxgood (j + 1) (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hxl, pow_succ] at htop
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        dsimp [f]
        by_contra! hb
        have hceil : p ≤ 2 * (x / p ^ j) := by omega
        have hd := Nat.div_mul_le_self x (p ^ j)
        nlinarith [Nat.mul_le_mul_right (p ^ j) hceil]
      · apply mem_low.mpr
        refine ⟨Nat.mod_lt _ (pow_pos hp _), ?_⟩
        intro l hl hlj
        dsimp [f]
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hlj)]
        exact hxgood l hl (by omega)
    have hinj : Set.InjOn f (low p (j + 1) : Set ℕ) := by
      intro x hx y hy he
      exact Nat.ext_div_modEq (congrArg Prod.fst he) (congrArg Prod.snd he)
    have hc := card_le_card_of_injOn f hmap hinj
    rw [card_product, card_range] at hc
    exact hc.trans (by simpa [pow_succ, mul_comm] using
      Nat.mul_le_mul_left ((p + 1) / 2) ih)

private noncomputable def badAt (M T p i : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun t => p ∣ shift M t i ∧
    ∀ l : ℕ, 1 ≤ l → 2 * ((shift M t i / p) % p ^ l) < p ^ l)
    (fun _ => Classical.propDecidable _) (range T)

private theorem mem_badAt {M T p i t : ℕ} :
    t ∈ badAt M T p i ↔ t ∈ range T ∧ p ∣ shift M t i ∧
      ∀ l : ℕ, 1 ≤ l → 2 * ((shift M t i / p) % p ^ l) < p ^ l := by
  unfold badAt
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

set_option maxHeartbeats 0 in
private theorem badAtCard {M T p i j : ℕ} (hp : p.Prime) (hpi : i + 1 < p)
    (hiM : i + 1 < M) :
    (badAt M T p i).card ≤ (T / p ^ (j + 1) + 1) * ((p + 1) / 2) ^ j := by
  by_cases hdM : p ∣ M
  · have he : badAt M T p i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hd := (mem_badAt.mp ht).2.1
      have hdm := dvd_mul_of_dvd_left hdM (t + 1)
      have hd' := Nat.dvd_sub hdm hd
      rw [show M * (t + 1) - shift M t i = i + 1 by
        have := shiftAdd (t := t) hiM; omega] at hd'
      exact (not_le_of_gt hpi) (Nat.le_of_dvd (by omega) hd')
    simp [he]
  let Q := p ^ (j + 1)
  have hc : Q.Coprime M := (hp.coprime_pow_of_not_dvd hdM).symm
  let f := fun t : ℕ => (t / Q, (shift M t i / p) % p ^ j)
  have hm : Set.MapsTo f (badAt M T p i : Set ℕ)
      ((range (T / Q + 1) ×ˢ low p j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro t ht
    obtain ⟨htr, htd, htgood⟩ := mem_badAt.mp (show t ∈ badAt M T p i from ht)
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      dsimp [f]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp htr).le)
    · refine mem_low.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      intro l hl hlj
      dsimp [f]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hlj)]
      exact htgood l hl
  have hinj : Set.InjOn f (badAt M T p i : Set ℕ) := by
    intro x hx y hy he
    have hxd := (mem_badAt.mp (show x ∈ badAt M T p i from hx)).2.1
    have hyd := (mem_badAt.mp (show y ∈ badAt M T p i from hy)).2.1
    have hmod : Nat.ModEq (p ^ j) (shift M x i / p) (shift M y i / p) := congrArg Prod.snd he
    have hmod' := hmod.mul_left' p
    have hxq : p * (shift M x i / p) = shift M x i := by
      simpa [mul_comm] using Nat.div_mul_cancel hxd
    have hyq : p * (shift M y i / p) = shift M y i := by
      simpa [mul_comm] using Nat.div_mul_cancel hyd
    rw [hxq, hyq, ← pow_succ'] at hmod'
    have hh := hmod'.add_right (i + 1)
    rw [shiftAdd (t := x) hiM, shiftAdd (t := y) hiM] at hh
    have hxy := Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hc hh)
    exact Nat.ext_div_modEq (congrArg Prod.fst he) hxy
  have h := card_le_card_of_injOn f hm hinj
  rw [card_product, card_range] at h
  exact h.trans (Nat.mul_le_mul_left _ (lowCard hp.pos j))

private theorem pow45Anti {a b : ℕ} (hab : a ≤ b) :
    (4 / 5 : ℝ) ^ b ≤ (4 / 5 : ℝ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    calc
      (4 / 5 : ℝ) ^ (b + 1) = (4 / 5 : ℝ) ^ b * (4 / 5) := pow_succ _ _
      _ ≤ (4 / 5 : ℝ) ^ b * 1 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (4 / 5 : ℝ) ^ b := mul_one _
      _ ≤ _ := ih

private theorem decay (j : ℕ) :
    ((j : ℝ) + 2) * (3 / 5 : ℝ) ^ j ≤ 4 * (4 / 5 : ℝ) ^ j := by
  have h : (j : ℝ) + 2 ≤ 4 * (4 / 3 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      push_cast
      rw [pow_succ]
      have hh : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      linarith
  have hh := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (3 / 5 : ℝ) ^ j by positivity)
  calc
    _ ≤ (4 * (4 / 3 : ℝ) ^ j) * (3 / 5 : ℝ) ^ j := hh
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

set_option maxHeartbeats 0 in
private theorem badAtEstimate {M T p i u : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpi : i + 1 < p) (hiM : i + 1 < M)
    (hsmall : p ^ (u + 2) ≤ T) :
    ((badAt M T p i).card : ℝ) ≤
      (8 * T * (4 / 5 : ℝ) ^ u / Real.log T) * (Real.log p / p) := by
  let j := Nat.log p T - 1
  have hj0 := Nat.le_log_of_pow_le hp.one_lt hsmall
  have hj : u ≤ j := by dsimp [j]; omega
  have he : j + 1 = Nat.log p T := by dsimp [j]; omega
  have hpow : p ^ (j + 1) ≤ T := by rw [he]; exact Nat.pow_log_le_self p (by omega)
  have hupper : T < p ^ (j + 2) := by
    rw [show j + 2 = (Nat.log p T).succ by omega]
    exact Nat.lt_pow_succ_log_self hp.one_lt T
  have hTreal : (1 : ℝ) < T := by exact_mod_cast hT
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogT : 0 < Real.log T := Real.log_pos hTreal
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hdiv : ((T / p ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) ^ (j + 1) := by
    have h₁ : ((T / p ^ (j + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (j + 1) := by
      simpa only [Nat.cast_pow] using (Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ (j + 1)))
    have h₂ : 1 ≤ (T : ℝ) / (p : ℝ) ^ (j + 1) := (le_div_iff₀ (by positivity)).2
      (by simpa using (show (p : ℝ) ^ (j + 1) ≤ T by exact_mod_cast hpow))
    push_cast
    calc
      _ ≤ (T : ℝ) / (p : ℝ) ^ (j + 1) + (T : ℝ) / (p : ℝ) ^ (j + 1) :=
        add_le_add h₁ h₂
      _ = _ := by ring
  have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * p := by
    have h₁ : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := p + 1) (n := 2))
    have h₂ : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hpowhalf := pow_le_pow_left₀ (show (0 : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) by positivity) hhalf j
  have hc : ((badAt M T p i).card : ℝ) ≤ (2 * (T : ℝ) / p) * (3 / 5 : ℝ) ^ j := by
    calc
      _ ≤ ((T / p ^ (j + 1) + 1 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ j := by
        exact_mod_cast (badAtCard (j := j) hp hpi hiM)
      _ ≤ (2 * (T : ℝ) / (p : ℝ) ^ (j + 1)) * ((3 / 5 : ℝ) * p) ^ j :=
        mul_le_mul hdiv hpowhalf (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow, pow_succ]
        field_simp
        <;> ring
  have hlog := Real.log_lt_log (show (0 : ℝ) < T by positivity)
    (show (T : ℝ) < (p : ℝ) ^ (j + 2) by exact_mod_cast hupper)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hdec : ((j : ℝ) + 2) * (3 / 5 : ℝ) ^ j ≤ 4 * (4 / 5 : ℝ) ^ u :=
    (decay j).trans (mul_le_mul_of_nonneg_left
      (pow45Anti hj) (by norm_num))
  have hr : (3 / 5 : ℝ) ^ j ≤ 4 * (4 / 5 : ℝ) ^ u * Real.log p / Real.log T := by
    apply (le_div_iff₀ hlogT).2
    calc
      _ = Real.log T * (3 / 5 : ℝ) ^ j := by ring
      _ ≤ (((j : ℝ) + 2) * Real.log p) * (3 / 5 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right hlog.le (by positivity)
      _ = (((j : ℝ) + 2) * (3 / 5 : ℝ) ^ j) * Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdec hlogp.le
  exact hc.trans (calc
    _ ≤ (2 * (T : ℝ) / p) * (4 * (4 / 5 : ℝ) ^ u * Real.log p / Real.log T) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring)

private noncomputable def smallPrimes (T B u : ℕ) : Finset ℕ :=
  (primesIn 0 T).filter (fun p => B < p ∧ p ^ (u + 2) ≤ T)

private noncomputable def badSet (r M T B u : ℕ) : Finset ℕ :=
  (smallPrimes T B u).biUnion (fun p => (univ : Finset (Fin r)).biUnion
    (fun i => badAt M T p i.val))

set_option maxHeartbeats 0 in
private theorem badSetBound {r M T B u : ℕ} (hT : 1 < T) (hB : 3 ≤ B)
    (hrB : r ≤ B) (hrM : r < M) :
    ((badSet r M T B u).card : ℝ) ≤ 16 * r * T * (4 / 5 : ℝ) ^ u := by
  let Q := 8 * (T : ℝ) * (4 / 5 : ℝ) ^ u / Real.log T
  have hQ : 0 ≤ Q := div_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hT)).le
  have hc : (badSet r M T B u).card ≤
      ∑ p ∈ smallPrimes T B u, ∑ i : Fin r, (badAt M T p i.val).card := by
    unfold badSet
    exact card_biUnion_le.trans (sum_le_sum (fun p hp => card_biUnion_le))
  calc
    _ ≤ ∑ p ∈ smallPrimes T B u, ∑ i : Fin r, ((badAt M T p i.val).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ p ∈ smallPrimes T B u, ∑ _i : Fin r, Q * (Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpP, hBp, hpow⟩ := mem_filter.mp hp
      have hpprime := (mem_primesIn.mp hpP).2.2
      have hp5 : 5 ≤ p := by
        by_contra! h
        have : p = 4 := by omega
        subst p
        exact (by decide : ¬ Nat.Prime 4) hpprime
      apply sum_le_sum
      intro i hi
      exact badAtEstimate hT hpprime hp5 (by have := i.isLt; omega)
        (by have := i.isLt; omega) hpow
    _ = (r : ℝ) * Q * ∑ p ∈ smallPrimes T B u, Real.log p / p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      simp [nsmul_eq_mul, mul_assoc]
    _ ≤ (r : ℝ) * Q * ∑ p ∈ primesIn 0 T, Real.log p / p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesIn.mp hp).2.2.one_lt.le)) (by positivity)
    _ ≤ (r : ℝ) * Q * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left (logMass T hT) (by positivity)
    _ = _ := by
      dsimp [Q]
      have hlog : Real.log (T : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hT)).ne'
      field_simp [hlog]
      <;> ring

private theorem residueExists {M p : ℕ} (hp : 0 < p) (hc : p.Coprime M) (c : ℕ) :
    ∃ b < p, Nat.ModEq p (M * (b + 1)) c := by
  let f := fun t : ℕ => M * (t + 1) % p
  have hm : Set.MapsTo f (range p : Set ℕ) (range p : Set ℕ) := by
    intro t ht
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hi : Set.InjOn f (range p : Set ℕ) := by
    intro x hx y hy hxy
    have h : Nat.ModEq p (M * (x + 1)) (M * (y + 1)) := hxy
    exact (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hc h)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le f hm hi (le_refl (range p).card)
  obtain ⟨b, hb, hf⟩ := hs (show c % p ∈ (range p : Set ℕ) from mem_range.mpr (Nat.mod_lt _ hp))
  exact ⟨b, mem_range.mp hb, hf⟩

private noncomputable def hit (r M T : ℕ) (p : Fin r → ℕ) : Finset ℕ :=
  (range T).filter (fun t => ∀ i, p i ∣ shift M t i.val)

set_option maxHeartbeats 0 in
private theorem crtCount {r M T : ℕ} (p : Fin r → ℕ) (hrM : r < M)
    (hp : ∀ i, (p i).Prime) (hc : ∀ i, (p i).Coprime M)
    (hpair : Function.Injective p) (_hprod : (∏ i, p i) ≤ T) :
    T / (∏ i, p i) ≤ (hit r M T p).card := by
  let Q := ∏ i, p i
  have hQ : 0 < Q := prod_pos (fun i hi => (hp i).pos)
  choose b hb using fun i : Fin r => residueExists (hp i).pos (hc i) (i.val + 1)
  have hne : ∀ i ∈ (univ : Finset (Fin r)), p i ≠ 0 := fun i _ => (hp i).ne_zero
  have hpair' : (↑(univ : Finset (Fin r)) : Set (Fin r)).Pairwise (Function.onFun Nat.Coprime p) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hp i) (hp j)).2 (fun he => hij (hpair he))
  let z := Nat.chineseRemainderOfFinset b p univ hne hpair'
  have hz : (z : ℕ) < Q := Nat.chineseRemainderOfFinset_lt_prod b p hne hpair'
  let f := fun w : ℕ => (z : ℕ) + Q * w
  have hmap : Set.MapsTo f (range (T / Q) : Set ℕ) (hit r M T p : Set ℕ) := by
    intro w hw
    have hw' := mem_range.mp hw
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, ?_⟩
    · dsimp [f]
      have hh := Nat.mul_le_mul_left Q (show w + 1 ≤ T / Q by omega)
      have hd := Nat.div_mul_le_self T Q
      nlinarith
    · intro i
      have hpd : p i ∣ Q := by
        dsimp [Q]
        exact dvd_prod_of_mem p (mem_univ i)
      have hd : p i ∣ Q * w := dvd_mul_of_dvd_left hpd w
      have hm : Nat.ModEq (p i) (f w) (z : ℕ) := by
        simpa [f] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (z : ℕ)
      have h := ((hm.trans (z.property i (mem_univ i))).add_right 1).mul_left M
      have h' := h.trans (hb i).2
      have h0 : Nat.ModEq (p i) (shift M (f w) i.val) 0 := by
        apply Nat.ModEq.add_right_cancel' (i.val + 1)
        rw [shiftAdd (by have := i.isLt; omega), zero_add]
        exact h'
      exact Nat.modEq_zero_iff_dvd.mp h0
  have hinj : Set.InjOn f (range (T / Q) : Set ℕ) := by
    intro x hx y hy he
    dsimp [f] at he
    exact Nat.eq_of_mul_eq_mul_left hQ (by omega : Q * x = Q * y)
  simpa [Q] using card_le_card_of_injOn f hmap hinj

private noncomputable def largeSet (r M T : ℕ) (P : Fin r → Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun t => ∀ i : Fin r, ∃ p ∈ P i, p ∣ shift M t i.val)
    (fun _ => Classical.propDecidable _) (range T)

private theorem mem_largeSet {r M T t : ℕ} {P : Fin r → Finset ℕ} :
    t ∈ largeSet r M T P ↔ t ∈ range T ∧ ∀ i : Fin r, ∃ p ∈ P i, p ∣ shift M t i.val := by
  unfold largeSet
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

set_option maxHeartbeats 0 in
private theorem largeCount {r M T X Y K : ℕ} (P : Fin r → Finset ℕ)
    (hrM : r < M) (hMX : M ≤ X) (hX : 1 < X) (hYT : Y ^ r ≤ T)
    (hXT : X * T ≤ X ^ K)
    (hP : ∀ i p, p ∈ P i → X < p ∧ p ≤ Y ∧ p.Prime)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j))
    (c : ℝ) (hc : 0 ≤ c) (hmass : ∀ i, c ≤ ∑ p ∈ P i, (p : ℝ)⁻¹) :
    (T : ℝ) / 2 * c ^ r ≤ (K : ℝ) ^ r * (largeSet r M T P).card := by
  classical
  let A (i : Fin r) := ↥(P i)
  let C (f : ∀ i, A i) := hit r M T (fun i => (f i).val)
  let W (t : ℕ) (i : Fin r) := (P i).filter (fun p => p ∣ shift M t i.val)
  have hprodSum (f : ∀ i : Fin r, A i → ℝ) :
      (∏ i : Fin r, ∑ x : A i, f i x) = ∑ g : (∀ i, A i), ∏ i, f i (g i) := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun i : Fin r => (univ : Finset (A i))) f)
  have hmass' : c ^ r ≤ ∑ f : (∀ i, A i), ∏ i, ((f i).val : ℝ)⁻¹ := by
    calc
      c ^ r = ∏ _i : Fin r, c := by simp
      _ ≤ ∏ i : Fin r, ∑ x : A i, (x.val : ℝ)⁻¹ := by
        apply prod_le_prod (fun _ _ => hc)
        intro i hi
        have he : (∑ x : A i, (x.val : ℝ)⁻¹) = ∑ p ∈ P i, (p : ℝ)⁻¹ :=
          Finset.sum_coe_sort (P i) (fun p : ℕ => (p : ℝ)⁻¹)
        rw [he]
        exact hmass i
      _ = _ := hprodSum (fun (i : Fin r) (x : A i) => (x.val : ℝ)⁻¹)
  have hlower : (T : ℝ) / 2 * c ^ r ≤ ∑ f : (∀ i, A i), ((C f).card : ℝ) := by
    calc
      _ ≤ (T : ℝ) / 2 * ∑ f : (∀ i, A i), ∏ i, ((f i).val : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = ∑ f : (∀ i, A i), (T : ℝ) / 2 * ∏ i, ((f i).val : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := by
        apply sum_le_sum
        intro f hf
        let p := fun i : Fin r => (f i).val
        have hp : ∀ i, (p i).Prime := fun i => (hP i _ (f i).property).2.2
        have hcop : ∀ i, (p i).Coprime M := by
          intro i
          apply (hp i).coprime_iff_not_dvd.mpr
          intro hd
          have hpos : 0 < M := by omega
          exact (not_le_of_gt ((hP i _ (f i).property).1)) ((Nat.le_of_dvd hpos hd).trans hMX)
        have hinj : Function.Injective p := by
          intro i j he
          by_contra hne
          have hi : p i ∈ P i := (f i).property
          have hj : p j ∈ P j := (f j).property
          have hji : p i ∈ P j := by rw [he]; exact hj
          exact disjoint_left.mp (hdisj i j hne) hi hji
        have hQ : (∏ i, p i) ≤ T := (calc
          _ ≤ ∏ _i : Fin r, Y := by
            gcongr with i hi
            exact (hP i _ (f i).property).2.1
          _ = Y ^ r := by simp
          _ ≤ _ := hYT)
        have hpos : 0 < ∏ i, p i := prod_pos (fun i hi => (hp i).pos)
        have hh := (floorHalf hpos hQ).trans
          (show ((T / (∏ i, p i) : ℕ) : ℝ) ≤ ((C f).card : ℝ) by
            exact_mod_cast crtCount p hrM hp hcop hinj hQ)
        change (T : ℝ) / 2 * (∏ i, (p i : ℝ)⁻¹) ≤ _
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
        calc
          _ = (T : ℝ) / (2 * ((∏ i, p i : ℕ) : ℝ)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
          _ ≤ _ := hh
  have hdouble : (∑ f : (∀ i, A i), ((C f).card : ℝ)) =
      ∑ t ∈ range T, ∏ i : Fin r, ((W t i).card : ℝ) := by
    simp only [C, hit, natCast_card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    calc
      _ = ∑ f : (∀ i, A i), ∏ i : Fin r, if (f i).val ∣ shift M t i.val then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro f hf
        by_cases hall : ∀ i : Fin r, (f i).val ∣ shift M t i.val
        · simp [hall]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
      _ = ∏ i : Fin r, ∑ p : A i, if p.val ∣ shift M t i.val then (1 : ℝ) else 0 :=
        (hprodSum (fun (i : Fin r) (p : A i) =>
          if p.val ∣ shift M t i.val then (1 : ℝ) else 0)).symm
      _ = _ := by
        apply prod_congr rfl
        intro i hi
        calc
          (∑ p : A i, if p.val ∣ shift M t i.val then (1 : ℝ) else 0) =
              ∑ p ∈ P i, if p ∣ shift M t i.val then (1 : ℝ) else 0 :=
            Finset.sum_coe_sort (P i) (fun p : ℕ => if p ∣ shift M t i.val then (1 : ℝ) else 0)
          _ = ((W t i).card : ℝ) := by
            simp only [W, natCast_card_filter]
  have hW (t : ℕ) (ht : t ∈ range T) (i : Fin r) : (W t i).card ≤ K := by
    have hpos := shiftPos (t := t) (i := i.val) (by have := i.isLt; omega : i.val + 1 < M)
    have hprod : (∏ p ∈ W t i, p) ≤ shift M t i.val := by
      apply primeProdLe _ _ hpos
      intro p hp
      obtain ⟨hpP, hd⟩ := mem_filter.mp hp
      exact ⟨(hP i p hpP).2.2, hd⟩
    have hxpow : X ^ (W t i).card ≤ ∏ p ∈ W t i, p := by
      calc
        _ = ∏ _p ∈ W t i, X := by simp
        _ ≤ _ := by
          gcongr with p hp
          exact (hP i p (mem_filter.mp hp).1).1.le
    have hx := hxpow.trans (hprod.trans ((shiftLe (mem_range.mp ht)).trans
      ((Nat.mul_le_mul_right T hMX).trans hXT)))
    by_contra! hgt
    exact (not_lt_of_ge hx) (Nat.pow_lt_pow_right hX hgt)
  let G := largeSet r M T P
  have hupper : (∑ t ∈ range T, ∏ i : Fin r, ((W t i).card : ℝ)) ≤
      ∑ t ∈ range T, if t ∈ G then (K : ℝ) ^ r else 0 := by
    apply sum_le_sum
    intro t ht
    by_cases hg : t ∈ G
    · rw [if_pos hg]
      calc
        _ ≤ ∏ _i : Fin r, (K : ℝ) := by
          apply prod_le_prod (fun i hi => by positivity)
          intro i hi
          exact_mod_cast hW t ht i
        _ = _ := by simp
    · rw [if_neg hg]
      have hn : ¬ ∀ i : Fin r, ∃ p ∈ P i, p ∣ shift M t i.val := by
        intro hh
        exact hg (mem_largeSet.mpr ⟨ht, hh⟩)
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hw : W t i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hi p (mem_filter.mp hp).1 (mem_filter.mp hp).2
      have hz : ((W t i).card : ℝ) = 0 := by simp [hw]
      rw [prod_eq_zero (mem_univ i) hz]
  have hfilter : (range T).filter (fun t => t ∈ G) = G := by
    ext t
    simp only [mem_filter]
    exact ⟨And.right, fun ht => ⟨(mem_largeSet.mp ht).1, ht⟩⟩
  rw [← sum_filter, hfilter] at hupper
  have he : (∑ _t ∈ G, (K : ℝ) ^ r) = (K : ℝ) ^ r * G.card := by
    simp [nsmul_eq_mul, mul_comm]
  exact hlower.trans (hdouble.le.trans (hupper.trans he.le))

set_option maxHeartbeats 0 in
private theorem solve : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  intro k
  let r := k + 1
  let m := max 2 r
  let K := 2 * m + 1
  let L := 64 * (9 * r + r)
  let D := 4 * (L * K) ^ r
  let X (a : ℕ) := 16 ^ (9 * r * a)
  let Y (a : ℕ) := 16 ^ ((9 * r + r) * a)
  let T (a : ℕ) := (Y a) ^ m
  have hr : 0 < r := by dsimp [r]; omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hm : 2 ≤ m := le_max_left _ _
  have hrm : r ≤ m := le_max_right _ _
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D, K]; positivity
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (16 * (r : ℝ) * D) by positivity)
    (by norm_num : (4 / 5 : ℝ) < 1)
  let u := max 2 v
  have hu : 2 ≤ u := le_max_left _ _
  have hu' : v ≤ u := le_max_right _ _
  have hsmall : 16 * (r : ℝ) * D * (4 / 5 : ℝ) ^ u ≤ 1 := by
    have hle := (pow45Anti hu').trans hv.le
    have hpos : (0 : ℝ) < 16 * (r : ℝ) * D := by positivity
    have hh := (le_div_iff₀ hpos).mp hle
    calc
      _ = (4 / 5 : ℝ) ^ u * (16 * (r : ℝ) * D) := by ring
      _ ≤ _ := hh
  refine ⟨u, hu, ?_⟩
  intro a B M ha hB hrB hrM hMX
  have hMX' : M ≤ X a := hMX
  have ha0 : 0 < a := by omega
  have hX : 1 < X a := by
    dsimp [X]
    have he : 0 < 9 * r * a := by positivity
    simpa using (Nat.pow_lt_pow_right (by decide : 1 < 16) he)
  have hXY : X a ≤ Y a := by
    dsimp [X, Y]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right a (by omega)
  have hY : 1 < Y a := hX.trans_le hXY
  have hYT : Y a ^ r ≤ T a := Nat.pow_le_pow_right (by omega) hrm
  have hY2 : Y a ^ 2 ≤ T a := Nat.pow_le_pow_right (by omega) hm
  have hT : 1 < T a := by
    have hpow : Y a ≤ Y a ^ 2 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < Y a) (by decide : 1 ≤ 2))
    exact hY.trans_le (hpow.trans hY2)
  have hXYT : X a * Y a ≤ T a := by
    exact (Nat.mul_le_mul_right (Y a) hXY).trans (by simpa [pow_two] using hY2)
  have hXT : X a * T a ≤ X a ^ K := by
    dsimp [X, T, Y, K]
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [show 0 ≤ r * a * m by positivity]
  let P (i : Fin r) := primesIn (16 ^ ((9 * r + i.val) * a))
    (16 ^ ((9 * r + i.val + 1) * a))
  have hP : ∀ i p, p ∈ P i → X a < p ∧ p ≤ Y a ∧ p.Prime := by
    intro i p hp
    obtain ⟨hl, hh, hp'⟩ := mem_primesIn.mp hp
    have hx : X a ≤ 16 ^ ((9 * r + i.val) * a) := by
      dsimp [X]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
    have hy : 16 ^ ((9 * r + i.val + 1) * a) ≤ Y a := by
      dsimp [Y]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by have := i.isLt; omega))
    exact ⟨hx.trans_lt hl, hh.trans hy, hp'⟩
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hne
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨hi1, hi2, _⟩ := mem_primesIn.mp hi
    obtain ⟨hj1, hj2, _⟩ := mem_primesIn.mp hj
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hij | hij
    · have h : 16 ^ ((9 * r + i.val + 1) * a) ≤ 16 ^ ((9 * r + j.val) * a) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
      exact (not_lt_of_ge (hi2.trans h)) hj1
    · have h : 16 ^ ((9 * r + j.val + 1) * a) ≤ 16 ^ ((9 * r + i.val) * a) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a (by omega))
      exact (not_lt_of_ge (hj2.trans h)) hi1
  have hmass : ∀ i : Fin r, (1 : ℝ) / L ≤ ∑ p ∈ P i, (p : ℝ)⁻¹ := by
    intro i
    have hi : 4 ≤ (9 * r + i.val) * a := by
      have h9 : 9 ≤ 9 * r + i.val := by omega
      exact (by decide : 4 ≤ 9 * 2).trans (Nat.mul_le_mul h9 ha)
    have hj : (9 * r + i.val) * a + a ≤ (9 * r + r) * a := by
      have he : (9 * r + i.val) * a + a = (9 * r + i.val + 1) * a := by ring
      rw [he]
      exact Nat.mul_le_mul_right a (by have := i.isLt; omega)
    have h := bandMass ((9 * r + i.val) * a) a ((9 * r + r) * a) hi hj
    rw [show (9 * r + i.val) * a + a = (9 * r + i.val + 1) * a by ring] at h
    apply le_trans _ h
    have haR : (0 : ℝ) < a := by positivity
    have hrR' : (0 : ℝ) < 9 * (r : ℝ) + r := by positivity
    simp only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    calc
      _ ≤ 1 / (32 * (9 * (r : ℝ) + r)) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      _ = _ := by
        field_simp [haR.ne', hrR'.ne']
        <;> ring
  let G := largeSet r M (T a) P
  let Bad := badSet r M (T a) B u
  have hlarge := largeCount P hrM hMX' hX hYT hXT hP hdisj (1 / (L : ℝ)) (by positivity) hmass
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hcancel : (1 / (L : ℝ)) ^ r * (L : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    simp [hLR.ne']
  have hG : 2 * (T a : ℝ) ≤ (D : ℝ) * G.card := by
    have h' : (T a : ℝ) / 2 ≤ ((K : ℝ) ^ r * G.card) * (L : ℝ) ^ r := by
      calc
        _ = ((T a : ℝ) / 2 * (1 / (L : ℝ)) ^ r) * (L : ℝ) ^ r := by
          rw [mul_assoc, hcancel, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (by positivity)
    have hD' : (D : ℝ) = 4 * (K : ℝ) ^ r * (L : ℝ) ^ r := by
      simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring
    calc
      2 * (T a : ℝ) = 4 * ((T a : ℝ) / 2) := by ring
      _ ≤ 4 * (((K : ℝ) ^ r * G.card) * (L : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left h' (by norm_num)
      _ = (D : ℝ) * G.card := by rw [hD']; ring
  have hBad : (D : ℝ) * Bad.card ≤ T a := by
    calc
      _ ≤ (D : ℝ) * (16 * (r : ℝ) * T a * (4 / 5 : ℝ) ^ u) :=
        mul_le_mul_of_nonneg_left (badSetBound hT hB hrB hrM) hDreal.le
      _ = (T a : ℝ) * (16 * (r : ℝ) * D * (4 / 5 : ℝ) ^ u) := by ring
      _ ≤ (T a : ℝ) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := mul_one _
  let outer := (range (T a)).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → (p ^ (u + 2) ≤ T a ∨ M * T a < X a * p) →
      ∀ i ≤ k, p ∣ shift M t i →
        (shift M t i / p < p ∧ p ≤ 2 * (shift M t i / p)) ∨
          ∃ j ≥ 1, p ^ j ≤ 2 * ((shift M t i / p) % p ^ j))
  have hsub : G \ Bad ⊆ outer := by
    intro t ht
    obtain ⟨htG, htBad⟩ := mem_sdiff.mp ht
    obtain ⟨htr, hg⟩ := mem_largeSet.mp (show t ∈ largeSet r M (T a) P from htG)
    refine mem_filter.mpr ⟨htr, ?_⟩
    intro p hp hBp hRange i hi hd
    rcases hRange with hs | hl
    · right
      by_contra! hn
      let ii : Fin r := ⟨i, by dsimp [r]; omega⟩
      have hpp : p ≤ p ^ (u + 2) := by
        simpa using (Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ u + 2))
      have hpT : p ≤ T a := hpp.trans hs
      apply htBad
      apply mem_biUnion.mpr
      refine ⟨p, mem_filter.mpr ⟨mem_primesIn.mpr ⟨hp.pos, hpT, hp⟩, hBp, hs⟩, ?_⟩
      apply mem_biUnion.mpr
      refine ⟨ii, mem_univ _, mem_badAt.mpr ⟨htr, hd, ?_⟩⟩
      exact hn
    · exfalso
      let ii : Fin r := ⟨i, by dsimp [r]; omega⟩
      obtain ⟨q, hqP, hqd⟩ := hg ii
      obtain ⟨hXq, hqY, hq⟩ := hP ii q hqP
      have hYp : Y a < p := by
        by_contra! hle
        have hh := (Nat.mul_le_mul_left (X a) hle).trans hXYT
        have hMT : T a ≤ M * T a := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hne : q ≠ p := by omega
      have hcop := (Nat.coprime_primes hq hp).2 hne
      have hprod : q * p ∣ shift M t i := hcop.mul_dvd_of_dvd_of_dvd hqd hd
      have hrM' : k + 1 < M := hrM
      have hpos : 0 < shift M t i := shiftPos (by omega)
      have hle : q * p ≤ M * T a :=
        (Nat.le_of_dvd hpos hprod).trans (shiftLe (mem_range.mp htr))
      have hlt := Nat.mul_lt_mul_of_pos_right hXq hp.pos
      omega
  have hcard : G.card ≤ (G \ Bad).card + Bad.card := by
    have hs : G ⊆ (G \ Bad) ∪ Bad := by
      intro t ht
      by_cases hb : t ∈ Bad
      · exact mem_union.mpr (Or.inr hb)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht, hb⟩))
    exact (card_le_card hs).trans (card_union_le _ _)
  have hcardR : (G.card : ℝ) ≤ ((G \ Bad).card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_left hcardR hDreal.le
  have hgoal : (T a : ℝ) ≤ (D : ℝ) * ((G \ Bad).card : ℝ) := by
    rw [mul_add] at hmul
    linarith [hG, hBad, hmul]
  change T a ≤ D * outer.card
  exact (show T a ≤ D * (G \ Bad).card by exact_mod_cast hgoal).trans
    (Nat.mul_le_mul_left D (card_le_card hsub))

end Outer396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  exact Outer396.solve

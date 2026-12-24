import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Pure zero-search parametric algebraic proof of
`closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] 1487 1499 4 (10^21)`.

Abundancy uniformly forces `p6 <= 1554`, `p7 <= 1591`, `p8 <= 1708`, and `100 * sigma(n) < 201 * n`
for all primes `p5` in `[1487, 1498]`. Both `p5` and `p6` are handled uniformly without case
splitting via `7 * p5` and `7 * p6` in `ResCovers`, `L0 = 10500`, and a 6-rung small-`E` ladder
using `p8 - p5 >= 12`.
-/

namespace Erdos470Band1487To1499

open ArithmeticFunction Finset

private abbrev L0 : ℕ := 10500

/- ### Part 1: Basic powSum, sigma, and pseudoperfectness -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_ge_one_add (p e : ℕ) (he : 1 ≤ e) : p + 1 ≤ powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range]
    have h0 : 0 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    simp at hle
    omega

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

/- ### Part 2: Exact divisor subset sums of 1155 -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private lemma divs1155_nodup : divs1155.Nodup := by decide
private lemma divs1155_dvd : ∀ d ∈ divs1155, d ∣ 1155 := by decide

private def Good1155 (x : ℕ) : Prop :=
  x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)

private def check1155Bits : Bool :=
  let b := ssBits divs1155
  (List.range 2302).all (fun x =>
    if x == 0 || x == 1 || (3 ≤ x && x ≤ 1146) || (1158 ≤ x && x ≤ 2301) then b.testBit x else true)

private lemma check1155Bits_ok : check1155Bits = true := by decide +kernel

private lemma good1155_subset_sum {x : ℕ} (hx : Good1155 x) :
    ∃ T ⊆ (1155 : ℕ).divisors, T.sum id = x := by
  have hxlt : x < 2302 := by rcases hx with rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h1 := List.all_eq_true.mp check1155Bits_ok x (List.mem_range.mpr hxlt)
  have hcond : (x == 0 || x == 1 || (decide (3 ≤ x) && decide (x ≤ 1146)) ||
      (decide (1158 ≤ x) && decide (x ≤ 2301))) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [hcond] at h1
  simp only [↓reduceIte] at h1
  rcases ssBits_sound divs1155 divs1155_nodup x h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs1155_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: Uniform parametric covering of [10500, 1140 * p5 * p6] -/

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private lemma good_pair_p5 {p5 s : ℕ} (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (hr : s % p5 ≤ 1146 ∨ 1158 ≤ s % p5)
    (hq1 : Good1155 (s / p5))
    (hq2 : 1 ≤ s / p5 → Good1155 (s / p5 - 1))
    (hge : 3 ≤ s) :
    ∃ x w, Good1155 x ∧ Good1155 w ∧ w + p5 * x = s := by
  have hdiv : p5 * (s / p5) + s % p5 = s := Nat.div_add_mod s p5
  have hmod : s % p5 < p5 := Nat.mod_lt s (by omega)
  by_cases hr2 : s % p5 = 2
  · have hqpos : 1 ≤ s / p5 := by
      cases hq : s / p5 with
      | zero => rw [hq] at hdiv; simp at hdiv; omega
      | succ k => omega
    have hmul : p5 * (s / p5 - 1) + p5 = p5 * (s / p5) := by
      cases hq : s / p5 with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    refine ⟨s / p5 - 1, p5 + 2, hq2 hqpos, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), ?_⟩
    omega
  · refine ⟨s / p5, s % p5, hq1, ?_, by omega⟩
    unfold Good1155; omega

private lemma stepA_2500k {p5 p6 t : ℕ}
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554)
    (hlo : 10500 ≤ t) (hhi : t ≤ 2500000) :
    ∃ y x w, y ≤ 32 ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + p5 * x + p6 * y = t := by
  set d := p6 - p5
  have hd_lo : 2 ≤ d := by dsimp [d]; omega
  have hd_hi : d ≤ 67 := by dsimp [d]; omega
  have hp5_pos : 0 < p5 := by omega
  set q0 := t / p5
  set r0 := t % p5
  have hdiv : p5 * q0 + r0 = t := Nat.div_add_mod t p5
  have hmod : r0 < p5 := Nat.mod_lt t hp5_pos
  have hq0_lo : 7 ≤ q0 := (Nat.le_div_iff_mul_le hp5_pos).mpr (by nlinarith)
  have hq0_hi : q0 ≤ 1681 := by nlinarith
  by_cases hqgap : 1147 ≤ q0 ∧ q0 ≤ 1165
  · have hs1_le : 25 * p6 ≤ t := by nlinarith
    set s1 := t - 25 * p6
    set q1 := s1 / p5
    set r1 := s1 % p5
    have hdiv1 : p5 * q1 + r1 = s1 := Nat.div_add_mod s1 p5
    have hmod1 : r1 < p5 := Nat.mod_lt s1 hp5_pos
    have hs1_eq : s1 + 25 * p6 = t := by omega
    have hq1_lo : 10 ≤ q1 := by nlinarith
    have hq1_hi : q1 ≤ 1146 := by nlinarith
    by_cases hr1gap : 1147 ≤ r1 ∧ r1 ≤ 1157
    · have hmul : p5 * (q1 - 7) + 7 * p5 = p5 * q1 := by
        have : q1 = (q1 - 7) + 7 := by omega
        calc p5 * (q1 - 7) + 7 * p5 = p5 * ((q1 - 7) + 7) := by ring
          _ = p5 * q1 := by rw [← this]
      have h7d : 7 * p5 + 7 * d = 7 * p6 := by dsimp [d]; omega
      refine ⟨32, q1 - 7, r1 - 7 * d, by omega,
        Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)),
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
      omega
    · rcases good_pair_p5 hp5_lo hp5_hi (s := s1) (by omega)
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (fun _ => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by nlinarith) with ⟨x, w, hx, hw, hxw⟩
      exact ⟨25, x, w, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), hx, hw, by omega⟩
  · by_cases hrgap : 1147 ≤ r0 ∧ r0 ≤ 1157
    · by_cases hq9 : q0 = 9
      · have h8d : 8 * p5 + 8 * d = 8 * p6 := by dsimp [d]; omega
        refine ⟨8, 1, r0 - 8 * d, by omega,
          Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
          Or.inr (Or.inl rfl),
          Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
        rw [hq9] at hdiv; omega
      · have hmul : p5 * (q0 - 7) + 7 * p5 = p5 * q0 := by
          have : q0 = (q0 - 7) + 7 := by omega
          calc p5 * (q0 - 7) + 7 * p5 = p5 * ((q0 - 7) + 7) := by ring
            _ = p5 * q0 := by rw [← this]
        have h7d : 7 * p5 + 7 * d = 7 * p6 := by dsimp [d]; omega
        refine ⟨7, q0 - 7, r0 - 7 * d, by omega,
          Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), ?_,
          Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
        · unfold Good1155; omega
        · omega
    · have hq1g : Good1155 q0 := by unfold Good1155; omega
      have hq2g : 1 ≤ q0 → Good1155 (q0 - 1) := by intro _; unfold Good1155; omega
      rcases good_pair_p5 hp5_lo hp5_hi (s := t) (by omega) hq1g hq2g (by omega) with ⟨x, w, hx, hw, hxw⟩
      exact ⟨0, x, w, by omega, Or.inl rfl, hx, hw, by omega⟩

private lemma stepA_4800k {p5 p6 t : ℕ}
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554)
    (hlo : 10500 ≤ t) (hhi : t ≤ 4800000) :
    ∃ y x w, Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + p5 * x + p6 * y = t := by
  by_cases hle : t ≤ 2500000
  · rcases stepA_2500k hp5_lo hp5_hi h56 hp6_hi hlo hle with ⟨y, x, w, _, hy, hx, hw, heq⟩
    exact ⟨y, x, w, hy, hx, hw, heq⟩
  · rcases stepA_2500k hp5_lo hp5_hi h56 hp6_hi (t := t - 1600 * p6) (by omega) (by omega) with
      ⟨y, x, w, hy32, _, hx, hw, heq⟩
    refine ⟨y + 1600, x, w, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), hx, hw, ?_⟩
    have : p6 * (y + 1600) = p6 * y + 1600 * p6 := by ring
    omega

private lemma stepB_decomp {p5 p6 t : ℕ}
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554)
    (hlo : 10500 ≤ t) (hhi : t ≤ 1140 * (p5 * p6)) :
    ∃ z y x w, Good1155 z ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧
      w + p5 * x + p6 * y + (p5 * p6) * z = t := by
  set P := p5 * p6
  have hP_lo : 2214143 ≤ P := by dsimp [P]; nlinarith
  have hP_hi : P ≤ 2327892 := by dsimp [P]; nlinarith
  have hP_pos : 0 < P := by omega
  by_cases h1 : t ≤ 4800000
  · rcases stepA_4800k hp5_lo hp5_hi h56 hp6_hi hlo h1 with ⟨y, x, w, hy, hx, hw, heq⟩
    exact ⟨0, y, x, w, Or.inl rfl, hy, hx, hw, by omega⟩
  · by_cases h2 : t ≤ 4800000 + P
    · rcases stepA_4800k hp5_lo hp5_hi h56 hp6_hi (t := t - P) (by omega) (by omega) with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨1, y, x, w, Or.inr (Or.inl rfl), hy, hx, hw, by omega⟩
    · set z := (t - 10500) / P
      set u := t - P * z
      have hdiv : P * z + (t - 10500) % P = t - 10500 := Nat.div_add_mod (t - 10500) P
      have hmod := Nat.mod_lt (t - 10500) hP_pos
      have hz_lo : 3 ≤ z := (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
      have hz_lt : z < 1140 := (Nat.div_lt_iff_lt_mul hP_pos).mpr (by omega)
      have hz_hi : z ≤ 1146 := by omega
      have hu_lo : 10500 ≤ u := by dsimp [u]; omega
      have hu_hi : u ≤ 4800000 := by dsimp [u]; omega
      rcases stepA_4800k hp5_lo hp5_hi h56 hp6_hi hu_lo hu_hi with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨z, y, x, w, Or.inr (Or.inr (Or.inl ⟨hz_lo, hz_hi⟩)), hy, hx, hw, by omega⟩

private lemma base_covers_1155_p5_p6 {p5 p6 : ℕ} (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554) :
    Covers (1155 * p6 * p5 ^ 1) L0 (1140 * (p5 * p6)) := by
  have hne : 1155 * p6 * p5 ^ 1 ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hp6.ne_zero) (pow_ne_zero 1 hp5.ne_zero)
  have hnot_p5_1155 : ¬ p5 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p6_1155 : ¬ p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p5_p6 : ¬ p5 ∣ p6 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp5 hp6).mp hd; omega
  have hnot_p6_p5 : ¬ p6 ∣ p5 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp6 hp5).mp hd; omega
  intro t hlo hhi
  rcases stepB_decomp hp5_lo hp5_hi h56 hp6_hi hlo hhi with ⟨z, y, x, w, hz, hy, hx, hw, heq⟩
  rcases good1155_subset_sum hw with ⟨Tw, hTw, hTw_s⟩
  rcases good1155_subset_sum hx with ⟨Tx, hTx, hTx_s⟩
  rcases good1155_subset_sum hy with ⟨Ty, hTy, hTy_s⟩
  rcases good1155_subset_sum hz with ⟨Tz, hTz, hTz_s⟩
  set S1 := Tw
  set S2 := Tx.image (p5 * ·)
  set S3 := Ty.image (p6 * ·)
  set S4 := Tz.image ((p5 * p6) * ·)
  have hsub1 : S1 ⊆ (1155 * p6 * p5 ^ 1).divisors :=
    hTw.trans (Nat.divisors_subset_of_dvd hne ⟨p6 * p5, by ring⟩)
  have hsub2 : S2 ⊆ (1155 * p6 * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTx hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨p6 * q, by calc 1155 * p6 * p5 ^ 1 = (d * q) * p6 * p5 := by rw [hq]; ring
      _ = (p5 * d) * (p6 * q) := by ring⟩, hne⟩
  have hsub3 : S3 ⊆ (1155 * p6 * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTy hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨p5 * q, by calc 1155 * p6 * p5 ^ 1 = (d * q) * p6 * p5 := by rw [hq]; ring
      _ = (p6 * d) * (p5 * q) := by ring⟩, hne⟩
  have hsub4 : S4 ⊆ (1155 * p6 * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTz hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨q, by calc 1155 * p6 * p5 ^ 1 = (d * q) * p6 * p5 := by rw [hq]; ring
      _ = (p5 * p6 * d) * q := by ring⟩, hne⟩
  have hp5_not_1 : ∀ a ∈ S1, ¬ p5 ∣ a := fun a ha hd =>
    hnot_p5_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have hp6_not_1 : ∀ a ∈ S1, ¬ p6 ∣ a := fun a ha hd =>
    hnot_p6_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have hp5_dvd_2 : ∀ a ∈ S2, p5 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right p5 d
  have hp6_not_2 : ∀ a ∈ S2, ¬ p6 ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases hp6.dvd_mul.mp hd with h | h
    · exact hnot_p6_p5 h
    · exact hnot_p6_1155 (dvd_trans h (Nat.mem_divisors.mp (hTx hdT)).1)
  have hp5_not_3 : ∀ a ∈ S3, ¬ p5 ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases hp5.dvd_mul.mp hd with h | h
    · exact hnot_p5_p6 h
    · exact hnot_p5_1155 (dvd_trans h (Nat.mem_divisors.mp (hTy hdT)).1)
  have hp6_dvd_3 : ∀ a ∈ S3, p6 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right p6 d
  have hp5_dvd_4 : ∀ a ∈ S4, p5 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨p6 * d, by ring⟩
  have hp6_dvd_4 : ∀ a ∈ S4, p6 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨p5 * d, by ring⟩
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun a h1 h2 => hp5_not_1 a h1 (hp5_dvd_2 a h2)
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun a h12 h3 => by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hp6_not_1 a h1 (hp6_dvd_3 a h3)
    · exact hp6_not_2 a h2 (hp6_dvd_3 a h3)
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun a h123 h4 => by
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hp5_not_1 a h1 (hp5_dvd_4 a h4)
      · exact hp6_not_2 a h2 (hp6_dvd_4 a h4)
    · exact hp5_not_3 a h3 (hp5_dvd_4 a h4)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4, Finset.union_subset (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3) hsub4, ?_⟩
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs2 : S2.sum id = p5 * x := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp5.pos h)]
    simp only [id_eq] at hTx_s ⊢; rw [← Finset.mul_sum, hTx_s]
  have hs3 : S3.sum id = p6 * y := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp6.pos h)]
    simp only [id_eq] at hTy_s ⊢; rw [← Finset.mul_sum, hTy_s]
  have hs4 : S4.sum id = (p5 * p6) * z := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp5.pos hp6.pos) h)]
    simp only [id_eq] at hTz_s ⊢; rw [← Finset.mul_sum, hTz_s]
  rw [hTw_s, hs2, hs3, hs4, heq]

/- ### Part 4: Generic mul_lift_iter and lift_prime_pow -/

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private lemma resCovers_p5_of_1155_p6 {p5 p6 : ℕ}
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554) :
    ResCovers (1155 * p6) p5 12500 := by
  have hne : 1155 * p6 ≠ 0 := by omega
  have h7p6_mem : 7 * p6 ∈ (1155 * p6).divisors :=
    Nat.mem_divisors.mpr ⟨⟨165, by ring⟩, hne⟩
  have hnot_7p6 : ¬ 7 * p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r - 7 * (p6 - p5)) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 7 * p6 ∉ T := fun hmem => hnot_7p6 (Nat.mem_divisors.mp (hT hmem)).1
    have hmod : (7 * p6 + (r - 7 * (p6 - p5))) % p5 = r := by
      have heq : 7 * p6 + (r - 7 * (p6 - p5)) = r + p5 * 7 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    refine ⟨7 * p6 + (r - 7 * (p6 - p5)), by omega, hmod, insert (7 * p6) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h7p6_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := p5 + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
      have hmod : (p5 + 2) % p5 = 2 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨p5 + 2, by omega, hmod, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)), hTs⟩

private lemma resCovers_p6_of_1155_p5 {p5 p6 : ℕ}
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554) :
    ResCovers (1155 * p5) p6 12500 := by
  have hne : 1155 * p5 ≠ 0 := by omega
  have h7p5_mem : 7 * p5 ∈ (1155 * p5).divisors :=
    Nat.mem_divisors.mpr ⟨⟨165, by ring⟩, hne⟩
  have hnot_7p5 : ¬ 7 * p5 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r + 7 * (p6 - p5)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 7 * p5 ∉ T := fun hmem => hnot_7p5 (Nat.mem_divisors.mp (hT hmem)).1
    have hmod : (7 * p5 + (r + 7 * (p6 - p5))) % p6 = r := by
      have heq : 7 * p5 + (r + 7 * (p6 - p5)) = r + p6 * 7 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    refine ⟨7 * p5 + (r + 7 * (p6 - p5)), by omega, hmod, insert (7 * p5) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h7p5_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := p6 + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
      have hmod : (p6 + 2) % p6 = 2 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨p6 + 2, by omega, hmod, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)), hTs⟩

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

/- ### Part 5: Parametric abundancy bounds, 6-rung small-E ladder, and main theorem -/

private lemma aux_bounds {p5 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp5_ge : 1487 ≤ p5) (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7) (h78 : p7 + 2 ≤ p8)
    (hab : 2 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
           2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :
    p6 ≤ 1554 ∧ p7 ≤ 1591 ∧ p8 ≤ 1708 ∧
      100 * (2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) <
      201 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
  have r5 := powSum_ratio_le (e := e5) hp5 (by decide) hp5_ge
  set P := 1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set S := 2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8
  have hmul_gen : ∀ q6 q7 q8, 2 ≤ q6 → q6 ≤ p6 → 2 ≤ q7 → q7 ≤ p7 → 2 ≤ q8 → q8 ≤ p8 →
      S * (1155 * 1486 * (q6 - 1) * (q7 - 1) * (q8 - 1)) ≤ P * (2304 * 1487 * q6 * q7 * q8) := by
    intro q6 q7 q8 hq6_2 hq6 hq7_2 hq7 hq8_2 hq8
    have r6 := powSum_ratio_le (e := e6) hp6 hq6_2 hq6
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)
    calc S * (1155 * 1486 * (q6 - 1) * (q7 - 1) * (q8 - 1))
        = (1155 * 2304) * (((powSum p5 e5 * (1487 - 1)) * (powSum p6 e6 * (q6 - 1))) *
          ((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)))) := by dsimp [S]; ring
      _ ≤ (1155 * 2304) * (((p5 ^ e5 * 1487) * (p6 ^ e6 * q6)) *
          ((p7 ^ e7 * q7) * (p8 ^ e8 * q8))) := Nat.mul_le_mul_left _ hc
      _ = P * (2304 * 1487 * q6 * q7 * q8) := by dsimp [P]; ring
  have hp6_le : p6 ≤ 1554 := by
    by_contra! hgt
    have hle := hmul_gen 1555 1557 1559 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1487 * 1555 * 1557 * 1559 ≤
        2 * (1155 * 1486 * (1555 - 1) * (1557 - 1) * (1559 - 1)) := by decide
    have hcontra : S * (1155 * 1486 * (1555 - 1) * (1557 - 1) * (1559 - 1)) ≤
        (2 * P) * (1155 * 1486 * (1555 - 1) * (1557 - 1) * (1559 - 1)) := by
      calc _ ≤ P * (2304 * 1487 * 1555 * 1557 * 1559) := hle
        _ ≤ P * (2 * (1155 * 1486 * (1555 - 1) * (1557 - 1) * (1559 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1486 * (1555 - 1) * (1557 - 1) * (1559 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp7_le : p7 ≤ 1591 := by
    by_contra! hgt
    have hle := hmul_gen 1489 1592 1594 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1487 * 1489 * 1592 * 1594 ≤
        2 * (1155 * 1486 * (1489 - 1) * (1592 - 1) * (1594 - 1)) := by decide
    have hcontra : S * (1155 * 1486 * (1489 - 1) * (1592 - 1) * (1594 - 1)) ≤
        (2 * P) * (1155 * 1486 * (1489 - 1) * (1592 - 1) * (1594 - 1)) := by
      calc _ ≤ P * (2304 * 1487 * 1489 * 1592 * 1594) := hle
        _ ≤ P * (2 * (1155 * 1486 * (1489 - 1) * (1592 - 1) * (1594 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1486 * (1489 - 1) * (1592 - 1) * (1594 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 1708 := by
    by_contra! hgt
    have hle := hmul_gen 1489 1491 1709 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1487 * 1489 * 1491 * 1709 ≤
        2 * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1709 - 1)) := by decide
    have hcontra : S * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1709 - 1)) ≤
        (2 * P) * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1709 - 1)) := by
      calc _ ≤ P * (2304 * 1487 * 1489 * 1491 * 1709) := hle
        _ ≤ P * (2 * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1709 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1709 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h100 : 100 * S < 201 * P := by
    have hle := hmul_gen 1489 1491 1493 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 100 * (2304 * 1487 * 1489 * 1491 * 1493) <
        201 * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp5.pos e5))
        (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
    have hlt : 100 * S * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1)) <
        201 * P * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1)) := by
      calc 100 * S * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1))
          = 100 * (S * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1))) := by ring
        _ ≤ 100 * (P * (2304 * 1487 * 1489 * 1491 * 1493)) := Nat.mul_le_mul_left 100 hle
        _ = P * (100 * (2304 * 1487 * 1489 * 1491 * 1493)) := by ring
        _ < P * (201 * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1))) := Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 201 * P * (1155 * 1486 * (1489 - 1) * (1491 - 1) * (1493 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp6_le, hp7_le, hp8_le, h100⟩

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1155,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) 11),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
  decide

private lemma rung_subset_sum {n E p5 p8 : ℕ} (hn0 : n ≠ 0)
    (h1155 : 1155 ∣ n) (hp5_dvd : p5 ∣ n) (hp8_dvd : p8 ∣ n)
    (hp5_gt : 1155 < p5) (hgap_lo : p5 + 12 ≤ p8) (hgap_hi : p8 ≤ p5 + 221)
    (S : Finset ℕ) (hSsub : S ⊆ n.divisors) (hSgt : ∀ d ∈ S, 1155 < d)
    (hp5_not : p5 ∉ S) (hp8_not : p8 ∉ S)
    (hlo : 224 + p5 + S.sum id ≤ E) (hhi : E ≤ 2301 + p5 + S.sum id) :
    ∃ T ⊆ n.divisors, T.sum id = E := by
  have hp5_mem : p5 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp5_dvd, hn0⟩
  have hp8_mem : p8 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp8_dvd, hn0⟩
  have h1155_le : ∀ d ∈ (1155 : ℕ).divisors, d ≤ 1155 := fun d hd =>
    Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hd).1
  by_cases hgap : 1147 ≤ E - (p5 + S.sum id) ∧ E - (p5 + S.sum id) ≤ 1157
  · have hgood : Good1155 (E - (p8 + S.sum id)) := by unfold Good1155; omega
    rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
    have hdisjST : Disjoint S T := Finset.disjoint_left.mpr fun d hdS hdT => by
      have := hSgt d hdS; have := h1155_le d (hT hdT); omega
    have hp8_not_ST : p8 ∉ S ∪ T := by
      intro hm; rcases Finset.mem_union.mp hm with h | h
      · exact hp8_not h
      · have := h1155_le p8 (hT h); omega
    refine ⟨insert p8 (S ∪ T), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hST
      · exact hp8_mem
      · rcases Finset.mem_union.mp hST with hS | hT'
        · exact hSsub hS
        · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hT')
    · rw [Finset.sum_insert hp8_not_ST, Finset.sum_union hdisjST, id_eq, hTs]
      change p8 + (S.sum id + (E - (p8 + S.sum id))) = E; omega
  · have hgood : Good1155 (E - (p5 + S.sum id)) := by unfold Good1155; omega
    rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
    have hdisjST : Disjoint S T := Finset.disjoint_left.mpr fun d hdS hdT => by
      have := hSgt d hdS; have := h1155_le d (hT hdT); omega
    have hp5_not_ST : p5 ∉ S ∪ T := by
      intro hm; rcases Finset.mem_union.mp hm with h | h
      · exact hp5_not h
      · have := h1155_le p5 (hT h); omega
    refine ⟨insert p5 (S ∪ T), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hST
      · exact hp5_mem
      · rcases Finset.mem_union.mp hST with hS | hT'
        · exact hSsub hS
        · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hT')
    · rw [Finset.sum_insert hp5_not_ST, Finset.sum_union hdisjST, id_eq, hTs]
      change p5 + (S.sum id + (E - (p5 + S.sum id))) = E; omega

private lemma small_E_subset_sum {n E p5 p6 p7 p8 : ℕ} (hn0 : n ≠ 0)
    (h1155 : 1155 ∣ n) (hp5_dvd : p5 ∣ n) (hp6_dvd : p6 ∣ n) (hp7_dvd : p7 ∣ n) (hp8_dvd : p8 ∣ n)
    (h3p6_dvd : 3 * p6 ∣ n) (h5p6_dvd : 5 * p6 ∣ n)
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 1554)
    (h67 : p6 + 2 ≤ p7) (hp7_hi : p7 ≤ 1591)
    (h78 : p7 + 2 ≤ p8) (hp8_hi : p8 ≤ 1708) (h58 : p5 + 12 ≤ p8)
    (hE_lt : E < 10500) (hE_mod12 : E % 12 = 6) :
    ∃ T ⊆ n.divisors, T.sum id = E := by
  have hp6_m : p6 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp6_dvd, hn0⟩
  have hp7_m : p7 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp7_dvd, hn0⟩
  have h3p6_m : 3 * p6 ∈ n.divisors := Nat.mem_divisors.mpr ⟨h3p6_dvd, hn0⟩
  have h5p6_m : 5 * p6 ∈ n.divisors := Nat.mem_divisors.mpr ⟨h5p6_dvd, hn0⟩
  by_cases h0 : E ≤ 2301
  · have hE_good : Good1155 E := by unfold Good1155; omega
    rcases good1155_subset_sum hE_good with ⟨T, hT, hTs⟩
    exact ⟨T, hT.trans (Nat.divisors_subset_of_dvd hn0 h1155), hTs⟩
  · by_cases h1 : E ≤ 3788
    · exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) ∅
        (Finset.empty_subset _) (by simp) (by simp) (by simp) (by simp; omega) (by simp; omega)
    · by_cases h2 : E ≤ 5277
      · exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) {p6}
          (by intro d hd; simp at hd; rw [hd]; exact hp6_m)
          (by intro d hd; simp at hd; omega)
          (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      · by_cases h3 : E ≤ 6768
        · have hsum : ({p6, p7} : Finset ℕ).sum id = p6 + p7 := by
            rw [Finset.sum_pair (by omega)]; rfl
          exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) {p6, p7}
            (by intro d hd; simp at hd; rcases hd with rfl | rfl; exact hp6_m; exact hp7_m)
            (by intro d hd; simp at hd; omega)
            (by simp; omega) (by simp; omega) (by rw [hsum]; omega) (by rw [hsum]; omega)
        · by_cases h4 : E ≤ 8255
          · exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) {3 * p6}
              (by intro d hd; simp at hd; rw [hd]; exact h3p6_m)
              (by intro d hd; simp at hd; omega)
              (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
          · by_cases h5 : E ≤ 9746
            · have hsum : ({3 * p6, p7} : Finset ℕ).sum id = 3 * p6 + p7 := by
                rw [Finset.sum_pair (by omega)]; rfl
              exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) {3 * p6, p7}
                (by intro d hd; simp at hd; rcases hd with rfl | rfl; exact h3p6_m; exact hp7_m)
                (by intro d hd; simp at hd; omega)
                (by simp; omega) (by simp; omega) (by rw [hsum]; omega) (by rw [hsum]; omega)
            · exact rung_subset_sum hn0 h1155 hp5_dvd hp8_dvd (by omega) h58 (by omega) {5 * p6}
                (by intro d hd; simp at hd; rw [hd]; exact h5p6_m)
                (by intro d hd; simp at hd; omega)
                (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

private theorem solve_case {p5 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 0 < e5)
    (hp5_lo : 1487 ≤ p5) (hp5_hi : p5 ≤ 1498)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 0 < e6) (h56 : p5 + 2 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (_he8 : 0 < e8) (h78 : p7 + 2 ≤ p8) (h58 : p5 + 12 ≤ p8)
    (hweird : (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Weird) : False := by
  set n := 1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_1155 : ∀ p : ℕ, p.Prime → 12 < p → (1155 : ℕ).Coprime p := by
    intro p hp h12
    have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
    rw [h1155]
    exact (((cop_p 3 p (by decide) hp (by omega)).mul_left (cop_p 5 p (by decide) hp (by omega))).mul_left
      (cop_p 7 p (by decide) hp (by omega))).mul_left (cop_p 11 p (by decide) hp (by omega))
  have hcop5 : (1155 : ℕ).Coprime (p5 ^ e5) := (hcop_1155 p5 hp5 (by omega)).pow_right e5
  have hcop6 : (1155 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p p5 p6 hp5 hp6 (by omega)).pow_left e5)).pow_right e6
  have hcop7 : (1155 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p p5 p7 hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)).pow_right e7
  have hcop8 : (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p p5 p8 hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
      ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hsig_n : sigma 1 n = 2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop5,
      sigma_1155, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    rwa [hsig_n] at hab_s
  have ⟨hp6_hi, hp7_le, hp8_le, h100⟩ := aux_bounds hp5 hp6 hp7 hp8 hp5_lo h56 h67 h78 hab_exp
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hE_100 : 100 * E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : L0 ≤ E
    · set SA0 := 1140 * (p5 * p6)
      have hSA0_lo : 2524123020 ≤ SA0 := by dsimp [SA0]; nlinarith
      have hcop_1155_p6_p5 : (1155 * p6).Coprime p5 :=
        (hcop_1155 p5 hp5 (by omega)).mul_left (cop_p p6 p5 hp6 hp5 (by omega))
      have hcov5 : Covers (1155 * p5 ^ e5 * p6 ^ 1) L0 (p5 ^ (e5 - 1) * SA0) := by
        have h := mul_lift_iter (by omega : 1155 * p6 ≠ 0) hp5 hcop_1155_p6_p5
          (resCovers_p5_of_1155_p6 hp5_lo hp5_hi h56 hp6_hi) (by dsimp [L0]; omega)
          (base_covers_1155_p5_p6 hp5 hp6 hp5_lo hp5_hi h56 hp6_hi) (e5 - 1)
        have h1e : 1 + (e5 - 1) = e5 := by omega
        rw [h1e] at h
        have heq : 1155 * p6 * p5 ^ e5 = 1155 * p5 ^ e5 * p6 ^ 1 := by ring
        rwa [heq] at h
      have hne5 : 1155 * p5 ^ e5 ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero e5 hp5.ne_zero)
      have hcop_u5_p6 : (1155 * p5 ^ e5).Coprime p6 :=
        (hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p p5 p6 hp5 hp6 (by omega)).pow_left e5)
      have hrc_p6 : ResCovers (1155 * p5 ^ e5) p6 12500 := by
        have hdvd : 1155 * p5 ∣ 1155 * p5 ^ e5 :=
          Nat.mul_dvd_mul_left 1155 ⟨p5 ^ (e5 - 1), by
            calc p5 ^ e5 = p5 ^ (1 + (e5 - 1)) := by congr 1; omega
              _ = p5 * p5 ^ (e5 - 1) := by ring⟩
        exact resCovers_mono_dvd hne5 hdvd (resCovers_p6_of_1155_p5 hp5_lo hp5_hi h56 hp6_hi)
      have hSA5_ge : SA0 ≤ p5 ^ (e5 - 1) * SA0 :=
        Nat.le_mul_of_pos_left SA0 (pow_pos hp5.pos _)
      have hLU6 : p6 * L0 + 12500 ≤ p5 ^ (e5 - 1) * SA0 := by dsimp [L0]; omega
      have hcov6 : Covers (1155 * p5 ^ e5 * p6 ^ e6) L0 (p6 ^ (e6 - 1) * (p5 ^ (e5 - 1) * SA0)) := by
        have h := mul_lift_iter hne5 hp6 hcop_u5_p6 hrc_p6 hLU6 hcov5 (e6 - 1)
        have h1e : 1 + (e6 - 1) = e6 := by omega
        rwa [h1e] at h
      set SA6 := p6 ^ (e6 - 1) * (p5 ^ (e5 - 1) * SA0)
      have hSA6_ge : SA0 ≤ SA6 :=
        le_trans hSA5_ge (Nat.le_mul_of_pos_left _ (pow_pos hp6.pos _))
      have ha6 : 1155 * p5 ^ e5 * p6 ^ e6 ≠ 0 :=
        Nat.mul_ne_zero hne5 (pow_ne_zero e6 hp6.ne_zero)
      have hcop7_1 : (1155 * p5 ^ e5 * p6 ^ e6).Coprime p7 :=
        ((hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p p5 p7 hp5 hp7 (by omega)).pow_left e5)).mul_left
          ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)
      have hcov7 := lift_prime_pow ha6 hp7 hcop7_1 (by decide)
        (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcov6 e7
      set SA7 := SA6 * powSum p7 e7
      have hsig7_ge : 1492 ≤ powSum p7 e7 := by
        have := powSum_ge_one_add p7 e7 he7; omega
      have hSA7_ge : 3765991545840 ≤ SA7 := by
        calc 3765991545840 = 2524123020 * 1492 := by decide
          _ ≤ SA6 * powSum p7 e7 := Nat.mul_le_mul (le_trans hSA0_lo hSA6_ge) hsig7_ge
      have ha7 : 1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 ≠ 0 :=
        Nat.mul_ne_zero ha6 (pow_ne_zero e7 hp7.ne_zero)
      have hcop8_1 : (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime p8 :=
        (((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p p5 p8 hp5 hp8 (by omega)).pow_left e5)).mul_left
          ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
          ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
      have hcov8 := lift_prime_pow ha7 hp8 hcop8_1 (by decide)
        (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcov7 e8
      have hn_le : n ≤ 2 * (SA7 * powSum p8 e8) := by
        have hp5_pow : p5 ^ e5 = p5 * p5 ^ (e5 - 1) := by
          calc p5 ^ e5 = p5 ^ (1 + (e5 - 1)) := by congr 1; omega
            _ = p5 * p5 ^ (e5 - 1) := by ring
        have hp6_pow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
          calc p6 ^ e6 = p6 ^ (1 + (e6 - 1)) := by congr 1; omega
            _ = p6 * p6 ^ (e6 - 1) := by ring
        have hcoeff : 1155 * p5 * p6 ≤ 2 * SA0 := by dsimp [SA0]; nlinarith
        have hp7_le_s := pow_le_powSum p7 e7
        have hp8_le_s := pow_le_powSum p8 e8
        calc n = (1155 * p5 * p6) * (p5 ^ (e5 - 1) * p6 ^ (e6 - 1)) * (p7 ^ e7 * p8 ^ e8) := by
              dsimp [n]; rw [hp5_pow, hp6_pow]; ring
          _ ≤ (2 * SA0) * (p5 ^ (e5 - 1) * p6 ^ (e6 - 1)) * (powSum p7 e7 * powSum p8 e8) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) (Nat.mul_le_mul hp7_le_s hp8_le_s)
          _ = 2 * (SA7 * powSum p8 e8) := by dsimp [SA7, SA6]; ring
      have hE_le_SA : E ≤ SA7 * powSum p8 e8 := by omega
      rcases hcov8 E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
    · have hE_lt : E < 10500 := Nat.lt_of_not_ge hE_big
      have hn_odd : Odd n := by
        have h1 : Odd (1155 * p5 ^ e5) := (by decide : Odd 1155).mul hp5_odd.pow
        exact ((h1.mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨576 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_sig : 3 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨768 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_n : 3 ∣ n := by
        dsimp [n]; exact ⟨385 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
      have h3_E : 3 ∣ E := Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3_n 2)
      have hE_mod4 : E % 4 = 2 := by
        rcases hn_odd with ⟨k, hk⟩
        rcases h4_sig with ⟨q, hq⟩
        dsimp [E]; omega
      have hE_mod12 : E % 12 = 6 := by
        rcases h3_E with ⟨k, hk⟩
        omega
      have hn0 : n ≠ 0 := by
        dsimp [n]
        exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide)
          (pow_ne_zero e5 hp5.ne_zero)) (pow_ne_zero e6 hp6.ne_zero))
          (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)
      have h1155_dvd : 1155 ∣ n := by
        dsimp [n]; exact ⟨p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
      have hp5_dvd : p5 ∣ n := by
        dsimp [n]
        have h1 : p5 ∣ p5 ^ e5 := dvd_pow_self p5 (Nat.ne_of_gt he5)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 1155) _) _) _
      have hp6_dvd : p6 ∣ n := by
        dsimp [n]
        have h1 : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (Nat.ne_of_gt he6)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _
      have hp7_dvd : p7 ∣ n := by
        dsimp [n]
        have h1 : p7 ∣ p7 ^ e7 := dvd_pow_self p7 (Nat.ne_of_gt he7)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
      have hp8_dvd : p8 ∣ n := by
        dsimp [n]
        have h1 : p8 ∣ p8 ^ e8 := dvd_pow_self p8 (Nat.ne_of_gt _he8)
        exact dvd_mul_of_dvd_right h1 _
      have h3p6_dvd : 3 * p6 ∣ n := by
        have hp6_pow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
          calc p6 ^ e6 = p6 ^ (1 + (e6 - 1)) := by congr 1; omega
            _ = p6 * p6 ^ (e6 - 1) := by ring
        dsimp [n]; rw [hp6_pow]
        exact ⟨385 * p5 ^ e5 * p6 ^ (e6 - 1) * p7 ^ e7 * p8 ^ e8, by ring⟩
      have h5p6_dvd : 5 * p6 ∣ n := by
        have hp6_pow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
          calc p6 ^ e6 = p6 ^ (1 + (e6 - 1)) := by congr 1; omega
            _ = p6 * p6 ^ (e6 - 1) := by ring
        dsimp [n]; rw [hp6_pow]
        exact ⟨231 * p5 ^ e5 * p6 ^ (e6 - 1) * p7 ^ e7 * p8 ^ e8, by ring⟩
      rcases small_E_subset_sum hn0 h1155_dvd hp5_dvd hp6_dvd hp7_dvd hp8_dvd h3p6_dvd h5p6_dvd
        hp5_lo hp5_hi h56 hp6_hi h67 hp7_le h78 hp8_le h58 hE_lt hE_mod12 with ⟨T, hT, hTs⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs
  exact hnot_pp hpp

private lemma prime_in_1487_1509 {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hlo : 1487 ≤ q) (hhi : q ≤ 1509) :
    q = 1487 ∨ q = 1489 ∨ q = 1493 ∨ q = 1499 := by
  rcases hodd with ⟨k, hk⟩
  by_contra hne
  have hc : q = 1491 ∨ q = 1495 ∨ q = 1497 ∨ q = 1501 ∨ q = 1503 ∨ q = 1505 ∨ q = 1507 ∨ q = 1509 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hq.eq_one_or_self_of_dvd 3 ⟨497, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 5 ⟨299, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 3 ⟨499, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 19 ⟨79, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 3 ⟨501, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 5 ⟨301, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 11 ⟨137, rfl⟩ with h | h <;> omega
  · rcases hq.eq_one_or_self_of_dvd 3 ⟨503, rfl⟩ with h | h <;> omega

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H3 := by
  intro xs ys hupper ⟨hxs, hys_fold, hys_len⟩ _ n0 _ hweird _
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;> simp at hys_len
  have hp5_lt : y1.1 < 1499 := by
    rcases hupper with h0 | hhead
    · omega
    · exact hhead y1 (by simp)
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp5_lo, _, hp5, hp5_odd, he5_pos, h56, _, hp6, hp6_odd, he6_pos,
    h67, _, hp7, hp7_odd, he7_pos, h78, _, hp8, hp8_odd, he8_pos, _⟩
  have h58 : y1.1 + 12 ≤ y4.1 := by
    by_contra hlt'
    have h1 := prime_in_1487_1509 hp5 hp5_odd hp5_lo (by omega)
    have h2 := prime_in_1487_1509 hp6 hp6_odd (by omega) (by omega)
    have h3 := prime_in_1487_1509 hp7 hp7_odd (by omega) (by omega)
    have h4 := prime_in_1487_1509 hp8 hp8_odd (by omega) (by omega)
    omega
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4⟩
  rcases h1 with ⟨_, hx1_p, _, he1⟩
  rcases h2 with ⟨_, hx2_p, _, he2⟩
  rcases h3 with ⟨_, hx3_p, _, he3⟩
  rcases h4 with ⟨_, hx4_p, _, he4⟩
  have hn_eq : n0 = 1155 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    dsimp only [n0]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← he1, ← he2, ← he3, ← he4]
    ring
  rw [hn_eq] at hweird
  exact solve_case hp5 hp5_odd he5_pos hp5_lo (by omega)
    hp6 hp6_odd he6_pos h56 hp7 hp7_odd he7_pos h67 hp8 hp8_odd he8_pos h78 h58 hweird

end Erdos470Band1487To1499

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H3 :=
  Erdos470Band1487To1499.main_solution

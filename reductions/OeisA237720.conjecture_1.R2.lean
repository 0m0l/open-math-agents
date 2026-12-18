import FormalConjectures.OEIS.«237720»

/-!
# Two prime choices at explicit scales

The small case is covered by a kernel-checked list of 95 prime-pair intervals.
For the finite range through 9 * 10^36 the two choices use the prime-gap
computation of Oliveira e Silva, Herzog and Pardi, and the square intervals
verified by Sorenson and Webster. Above that range they use the same
power-bound twice. For an integer x >= 10^16, that bound follows from
Carneiro–Milinovich–Soundararajan, Theorem 5 (arXiv:1708.04122), using
sqrt(x) * log(x) <= x^(3/5). The Riemann hypothesis used by that theorem is
Alpöge's theorem as verified by the Lean FRO and Mathlib Initiative.

The three inputs appear as explicit hypotheses so that the arithmetic,
the verified small cover and the translation to A237720 can be checked
using the exact upstream statement.
-/

namespace OMA.R_OeisA237720_conjecture_1_R2

open Nat Finset

private theorem valid_pair {q p n : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hL : q ^ 2 + p ≤ n) (hU : n ≤ q ^ 2 + p + 2 * q) (hb : 2 * p ≤ n + 1) :
    0 < OeisA237720.a n := by
  have hmem : p ∈ Finset.Icc 1 ((n + 1) / 2) :=
    Finset.mem_Icc.mpr ⟨hp.pos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)⟩
  have hr : Nat.sqrt (n - p) = q := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.sqrt_lt'.mpr
      change n - p < (q + 1) ^ 2
      have he : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    · apply Nat.le_sqrt'.mpr
      omega
  unfold OeisA237720.a
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, hmem, by simp [hp, hr, hq]⟩

private theorem root_bounds {n s : ℕ} (hn : 2 ≤ n) (hs : s = Nat.sqrt (n - 2)) :
    s ^ 2 + 2 ≤ n ∧ n ≤ (s + 1) ^ 2 + 1 := by
  have hlo : s ^ 2 ≤ n - 2 := Nat.le_sqrt'.mp (le_of_eq hs)
  have hhi : n - 2 < (s + 1) ^ 2 :=
    Nat.sqrt_lt'.mp (by omega : Nat.sqrt (n - 2) < s + 1)
  omega

private theorem offset_upper {n s q g : ℕ} (hn : n ≤ (s + 1) ^ 2 + 1)
    (hq : q ≤ s) (hgap : s ≤ q + g) :
    n - q ^ 2 ≤ 2 * (s + 1) * (g + 1) := by
  let d := s + 1 - q
  have hd : q + d = s + 1 := by dsimp [d]; omega
  have he : (s + 1) ^ 2 = q ^ 2 + d * (s + 1 + q) := by
    rw [← hd]
    ring
  have hm : d * (s + 1 + q) ≤ (g + 1) * (2 * s + 1) :=
    Nat.mul_le_mul (by dsimp [d]; omega) (by omega)
  have hfin : (g + 1) * (2 * s + 1) + 1 ≤ 2 * (s + 1) * (g + 1) := by
    nlinarith
  omega

private theorem offset_within_half {n s q g : ℕ} (hn : n ≤ (s + 1) ^ 2 + 1)
    (hgap : s ≤ q + g) (hscale : 4 * (g + 1) ≤ s) :
    n ≤ 2 * q ^ 2 + 1 := by
  have hr : 3 * (s + 1) ≤ 4 * q := by omega
  have hsquare := Nat.pow_le_pow_left hr 2
  nlinarith only [hsquare, hn]

private theorem two_constant_gaps {n B C g G : ℕ} (hn : 2 ≤ n)
    (hqg : ∀ x : ℕ, 2 ≤ x → x ≤ B → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + g)
    (hpg : ∀ x : ℕ, 2 ≤ x → x ≤ C → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + G)
    (hroot : Nat.sqrt (n - 2) ≤ B)
    (hscale : 4 * (g + 1) ≤ Nat.sqrt (n - 2))
    (hwidth : G ≤ 2 * (Nat.sqrt (n - 2) - g))
    (hoff : 2 * (Nat.sqrt (n - 2) + 1) * (g + 1) ≤ C) :
    0 < OeisA237720.a n := by
  let s := Nat.sqrt (n - 2)
  obtain ⟨q, hq, hqs, hgap⟩ := hqg s (by dsimp [s]; omega) hroot
  obtain ⟨hnL, hnU⟩ := root_bounds hn (s := s) rfl
  have hq2 := Nat.pow_le_pow_left hqs 2
  have hD : 2 ≤ n - q ^ 2 := by omega
  have hDU := (offset_upper hnU hqs hgap).trans hoff
  obtain ⟨p, hp, hpD, hDgap⟩ := hpg (n - q ^ 2) hD hDU
  have hhalf := offset_within_half hnU hgap hscale
  have hw : G ≤ 2 * q := hwidth.trans (Nat.mul_le_mul_left 2 (by omega))
  apply valid_pair hq hp <;> omega

private theorem square_brackets_gap {M x : ℕ} (h : ∀ u : ℕ, 1 ≤ u → u ≤ M → ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2)
    (hx : 2 ≤ x) (hxM : Nat.sqrt x ≤ M + 1) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 4 * Nat.sqrt x := by
  by_cases hh : x < 4
  · interval_cases x
    · exact ⟨2, Nat.prime_two, by decide, by omega⟩
    · exact ⟨3, Nat.prime_three, by decide, by omega⟩
  · let v := Nat.sqrt x
    have hv : 2 ≤ v := Nat.le_sqrt'.mpr (by omega)
    obtain ⟨p, hp, hpL, hpU⟩ := h (v - 1) (by omega) (by omega)
    have hL : v ^ 2 ≤ x := Nat.le_sqrt'.mp le_rfl
    have hU : x < (v + 1) ^ 2 := Nat.sqrt_lt'.mp (by omega)
    have hs : (v - 1 + 1) ^ 2 = v ^ 2 := by congr 1; omega
    have hd : v - 1 + 1 = v := by omega
    have he : (v + 1) ^ 2 = (v - 1) ^ 2 + 4 * v := by
      have hv' : v + 1 = (v - 1) + 2 := by omega
      nlinarith [hv']
    exact ⟨p, hp, by omega, by omega⟩

private theorem square_brackets_transfer {n B M g : ℕ} (hn : 2 ≤ n)
    (hqg : ∀ x : ℕ, 2 ≤ x → x ≤ B → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + g)
    (hbr : ∀ u : ℕ, 1 ≤ u → u ≤ M → ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2)
    (hroot : Nat.sqrt (n - 2) ≤ B)
    (hscale : 64 * (g + 1) ≤ Nat.sqrt (n - 2))
    (hoff : 2 * (Nat.sqrt (n - 2) + 1) * (g + 1) < (M + 2) ^ 2) :
    0 < OeisA237720.a n := by
  let s := Nat.sqrt (n - 2)
  obtain ⟨q, hq, hqs, hgap⟩ := hqg s (by dsimp [s]; omega) hroot
  obtain ⟨hnL, hnU⟩ := root_bounds hn (s := s) rfl
  have hq2 := Nat.pow_le_pow_left hqs 2
  let D := n - q ^ 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hDs : D ≤ 2 * (s + 1) * (g + 1) := offset_upper hnU hqs hgap
  have hDU : Nat.sqrt D ≤ M + 1 :=
    Nat.lt_succ_iff.mp <| Nat.sqrt_lt'.mpr <| hDs.trans_lt hoff
  obtain ⟨p, hp, hpD, hDgap⟩ := square_brackets_gap hbr hD hDU
  have hs4 : 4 * (g + 1) ≤ s := by dsimp [s]; omega
  have hhalf := offset_within_half hnU hgap hs4
  have hqL : 3 * (s + 1) ≤ 4 * q := by omega
  have hqL2 := Nat.pow_le_pow_left hqL 2
  have hm : (s + 1) * (64 * (g + 1)) ≤ (s + 1) * s :=
    Nat.mul_le_mul_left (s + 1) hscale
  have hD4 : 4 * D ≤ q ^ 2 := by nlinarith only [hDs, hm, hqL2]
  have hDroot : Nat.sqrt D ^ 2 ≤ D := Nat.le_sqrt'.mp le_rfl
  have hw : 4 * Nat.sqrt D ≤ 2 * q := by
    by_contra! hnot
    have he : q + 1 ≤ 2 * Nat.sqrt D := by omega
    have hs := Nat.pow_le_pow_left he 2
    have hq0 := hq.pos
    nlinarith only [hs, hDroot, hD4, hq0]
  dsimp [D] at hpD hDgap hw
  apply valid_pair hq hp <;> omega

private theorem cover_through_nine_times_ten_pow_thirty_six
    (hsmall : ∀ n : ℕ, 5 < n → n ≤ 7057 → 0 < OeisA237720.a n)
    (hq1 : ∀ x : ℕ, 2 ≤ x → x ≤ 1024 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 20) (hq2 : ∀ x : ℕ, 2 ≤ x → x ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 40)
    (hp1 : ∀ x : ℕ, 2 ≤ x → x ≤ 1000000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 114) (hlarge : ∀ x : ℕ, 2 ≤ x → x ≤ 3 * 10 ^ 18 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 1600)
    (hbr : ∀ u : ℕ, 1 ≤ u → u ≤ 7 * 10 ^ 13 →
      ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2)
    {n : ℕ} (hn : 5 < n) (hcap : n ≤ 9 * 10 ^ 36) :
    0 < OeisA237720.a n := by
  let s := Nat.sqrt (n - 2)
  have hsN : s ≤ 3 * 10 ^ 18 := by
    apply Nat.lt_succ_iff.mp
    change Nat.sqrt (n - 2) < 3 * 10 ^ 18 + 1
    apply Nat.sqrt_lt'.mpr
    exact (Nat.sub_le _ _).trans_lt (hcap.trans_lt (by decide))
  by_cases hs0 : s < 84
  · have hb := (root_bounds (by omega : 2 ≤ n) (s := s) rfl).2
    have hle : s + 1 ≤ 84 := by omega
    have hp := Nat.pow_le_pow_left hle 2
    exact hsmall n hn (by norm_num at hp; omega)
  · by_cases hs1 : s ≤ 1024
    · apply two_constant_gaps (n := n) (by omega) hq1 hp1 hs1
      all_goals omega
    · by_cases hs2 : s ≤ 10000
      · apply two_constant_gaps (n := n) (by omega) hq2 hp1 hs2
        all_goals omega
      · by_cases hs3 : s ≤ 9 * 10 ^ 14
        · apply two_constant_gaps (n := n) (by omega) hlarge hlarge hsN
          all_goals norm_num at *; omega
        · apply square_brackets_transfer (n := n) (by omega) hlarge hbr hsN
          · change 64 * (1600 + 1) ≤ s
            norm_num at *
            omega
          · change 2 * (s + 1) * (1600 + 1) < (7 * 10 ^ 13 + 2) ^ 2
            norm_num at *
            omega

private theorem tail_from_power_gap {n : ℕ} (hn : 2 ≤ n)
    (hroot : 10 ^ 17 ≤ Nat.sqrt (n - 2)) (hgap : ∀ x : ℕ, 10 ^ 16 ≤ x →
      ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3) :
    0 < OeisA237720.a n := by
  let s := Nat.sqrt (n - 2)
  have hs : 10 ^ 17 ≤ s := hroot
  obtain ⟨q, hq, hqs, hpow⟩ := hgap s ((by decide : 10 ^ 16 ≤ 10 ^ 17).trans hs)
  let g := s - q
  have hg : g ^ 5 ≤ s ^ 3 := hpow
  have hsq := Nat.pow_le_pow_left hqs 2
  obtain ⟨hnL, hnU⟩ := root_bounds hn (s := s) rfl
  have hqg : s ≤ q + g := by dsimp [g]; omega
  have hsp : 1 ≤ s := (by decide : 1 ≤ 10 ^ 17).trans hs
  have hgp : (g + 1) ^ 5 ≤ 32 * s ^ 3 := by
    by_cases hz : g = 0
    · rw [hz]
      have hp := Nat.pow_le_pow_left hsp 3
      simp only [Nat.one_pow, Nat.zero_add]
      omega
    · calc
        (g + 1) ^ 5 ≤ (2 * g) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ = 32 * g ^ 5 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hg
  have hs2 : 32768 ≤ s ^ 2 :=
    (by decide : 32768 ≤ (10 ^ 17 : ℕ) ^ 2).trans (Nat.pow_le_pow_left hs 2)
  have hscale : 4 * (g + 1) ≤ s :=
    (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp <| calc
      (4 * (g + 1)) ^ 5 = 4 ^ 5 * (g + 1) ^ 5 := by ring
      _ ≤ 4 ^ 5 * (32 * s ^ 3) := Nat.mul_le_mul_left _ hgp
      _ = 32768 * s ^ 3 := by ring
      _ ≤ s ^ 2 * s ^ 3 := Nat.mul_le_mul_right _ hs2
      _ = s ^ 5 := by ring
  have hhalf := offset_within_half hnU hqg hscale
  have hqL : s ≤ 2 * q := by omega
  let D := n - q ^ 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  by_cases hsmall : D < 10 ^ 16
  · have hT : D ≤ s := (hsmall.trans_le (by decide : 10 ^ 16 ≤ 10 ^ 17)).le.trans hs
    dsimp [D] at hT hD
    apply valid_pair hq Nat.prime_two <;> omega
  · obtain ⟨p, hp, hpD, hpPow⟩ := hgap D (by omega)
    have hDS : D ≤ 2 * (s + 1) * (g + 1) := offset_upper hnU hqs hqg
    have hs5 : (s + 1) ^ 5 ≤ 32 * s ^ 5 := by
      calc
        (s + 1) ^ 5 ≤ (2 * s) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ = _ := by ring
    have hD5 : D ^ 5 ≤ 32768 * s ^ 8 := by
      calc
        D ^ 5 ≤ (2 * (s + 1) * (g + 1)) ^ 5 := Nat.pow_le_pow_left hDS 5
        _ = (32 * (s + 1) ^ 5) * (g + 1) ^ 5 := by ring
        _ ≤ (32 * (32 * s ^ 5)) * (32 * s ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs5) hgp
        _ = _ := by ring
    have h45 : (2 : ℕ) ^ 45 ≤ s := (by decide : (2 : ℕ) ^ 45 ≤ 10 ^ 17).trans hs
    have hpGap : D - p ≤ s :=
      (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp <| calc
        (D - p) ^ 25 = ((D - p) ^ 5) ^ 5 := by ring
        _ ≤ (D ^ 3) ^ 5 := Nat.pow_le_pow_left hpPow 5
        _ = (D ^ 5) ^ 3 := by ring
        _ ≤ (32768 * s ^ 8) ^ 3 := Nat.pow_le_pow_left hD5 3
        _ = 2 ^ 45 * s ^ 24 := by ring
        _ ≤ s * s ^ 24 := Nat.mul_le_mul_right _ h45
        _ = s ^ 25 := by ring
    dsimp [D] at hpD hpGap
    apply valid_pair hq hp <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small_cover {n : ℕ} (hn : 5 < n) (hcap : n ≤ 7057) :
    0 < OeisA237720.a n := by
  let step (current : Option ℕ) (pair : ℕ × ℕ) : Option ℕ :=
    match current with
    | none => none
    | some first =>
      let q := pair.1
      let p := pair.2
      if q.Prime ∧ p.Prime ∧ q ^ 2 + p ≤ first ∧
          first ≤ q ^ 2 + p + 2 * q ∧ 2 * p ≤ first + 1
      then some (q ^ 2 + p + 2 * q + 1) else none
  let check (first : ℕ) (steps : List (ℕ × ℕ)) := steps.foldl step (some first)
  have check_sound (steps : List (ℕ × ℕ)) (first last : ℕ)
      (h : check first steps = some last) (hl : first ≤ n) (hu : n < last) :
      0 < OeisA237720.a n := by
    induction steps generalizing first with
    | nil =>
      simp [check] at h
      omega
    | cons step rest ih =>
      obtain ⟨q, p⟩ := step
      simp only [check, List.foldl_cons, step] at h
      split at h
      next valid =>
        obtain ⟨hq, hp, hL, -, hb⟩ := valid
        by_cases hnext : n ≤ q ^ 2 + p + 2 * q
        · exact valid_pair hq hp (hL.trans hl) hnext (by omega)
        · exact ih _ h (by omega)
      next =>
        have none_fold (tail : List (ℕ × ℕ)) : tail.foldl step none = none := by
          induction tail with
          | nil => rfl
          | cons _ _ ih' => exact ih'
        rw [none_fold] at h
        cases h
  let pairs : List (ℕ × ℕ) :=
  [
    (2, 2), (3, 2), (3, 7), (3, 11), (5, 2), (5, 13), (5, 23),
    (7, 7), (7, 19), (7, 31), (7, 43), (7, 53), (7, 59), (11, 2),
    (11, 23), (11, 43), (13, 17), (13, 43), (13, 67), (13, 89), (13, 113),
    (17, 19), (17, 53), (19, 13), (19, 47), (19, 83), (17, 193), (19, 151),
    (23, 19), (23, 61), (23, 107), (23, 151), (23, 197), (23, 241), (23, 283),
    (29, 17), (29, 73), (31, 11), (31, 73), (31, 131), (31, 193), (31, 251),
    (31, 313), (31, 373), (37, 23), (37, 97), (37, 167), (37, 241), (41, 3),
    (41, 83), (41, 163), (43, 73), (43, 157), (43, 241), (41, 491), (47, 43),
    (47, 137), (47, 229), (47, 317), (47, 409), (47, 503), (47, 593), (53, 83),
    (53, 181), (53, 283), (53, 389), (53, 491), (53, 593), (59, 23), (59, 139),
    (61, 17), (61, 139), (61, 257), (61, 379), (61, 499), (61, 619), (61, 739),
    (67, 89), (67, 223), (67, 353), (67, 487), (71, 67), (67, 761), (73, 53),
    (73, 199), (71, 631), (71, 773), (73, 619), (73, 761), (73, 907), (79, 139),
    (79, 293), (79, 449), (79, 607), (83, 113)
  ]
  have hcheck : check 6 pairs = some 7169 := by
    dsimp only [check, pairs, step]
    decide +kernel
  exact check_sound pairs 6 7169 hcheck (by omega) (by omega)

/-- Bounded backward gaps from the published consecutive prime-gap data. -/
def H1 : Prop :=
  (∀ x : ℕ, 2 ≤ x → x ≤ 1024 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 20) ∧
  (∀ x : ℕ, 2 ≤ x → x ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 40) ∧
  (∀ x : ℕ, 2 ≤ x → x ≤ 1000000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 114) ∧
  (∀ x : ℕ, 2 ≤ x → x ≤ 3 * 10 ^ 18 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 1600)

/-- The bounded square-interval verification by Sorenson and Webster. -/
def H2 : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ 7 * 10 ^ 13 → ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2

/-- A backwards three-fifths-power gap at inputs at least 10^16. -/
def H3 : Prop :=
  ∀ x : ℕ, 10 ^ 16 ≤ x → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3

theorem main : H1 → H2 → H3 → type_of% @OeisA237720.conjecture_1 := by
  intro h1 h2 h3 n hn
  obtain ⟨hq1, hq2, hp1, hlarge⟩ := h1
  by_cases hcap : n ≤ 9 * 10 ^ 36
  · exact cover_through_nine_times_ten_pow_thirty_six
      (fun _ => small_cover) hq1 hq2 hp1 hlarge h2 hn hcap
  · refine tail_from_power_gap (by omega) (Nat.le_sqrt'.mpr ?_) h3
    norm_num at *
    omega

end OMA.R_OeisA237720_conjecture_1_R2

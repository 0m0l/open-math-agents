import OMAReductions.R_oeis_a320044_R1

-- Step oeis-a320044.R1.H1: hypothesis H1 of reduction oeis-a320044.R1
-- Credit: @csjune
-- H1 := ∀ p : ℕ, p.Prime → 256 ≤ p → p % 12 = 5 → (p+1)/6 ≤ cnt 3 p

namespace A320044H1

open scoped BigOperators
open Finset
open OMA.S_oeis_a320044 (cnt)

/-! ### Hoisted definitions -/

private noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

private noncomputable def cubicSum (p : ℕ) [NeZero p] (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, ep p (a * x + b * x ^ 3)

private def sgnZ (p : ℕ) (x : ZMod p) : ℝ :=
  if x.val = 0 then 0 else if 2 * x.val < p then 1 else -1

private noncomputable def smoothSgn (p D : ℕ) (x : ZMod p) : ℝ :=
  ((2 * (D : ℝ) + 1) ^ 2)⁻¹ *
    ∑ j1 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ j2 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
      sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p))

private noncomputable def fourierSgn (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, (sgnZ p x : ℂ) * ep p (a * x)

private noncomputable def fourierBox (p D : ℕ) (a : ZMod p) : ℂ :=
  ((2 * (D : ℂ) + 1))⁻¹ * ∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ep p (a * (j : ZMod p))

private noncomputable def fourierSmooth (p D : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, (smoothSgn p D x : ℂ) * ep p (a * x)

private def isHitRaw (p : ℕ) : ℕ → ℕ
  | 0 => nat_lit 0
  | k + 1 =>
    match Nat.blt p (Nat.mul (nat_lit 2) (Nat.mod (Nat.mul (Nat.mul (k + 1) (k + 1)) (k + 1)) p)) with
    | true => nat_lit 1
    | false => nat_lit 0

private def hits8 (p b : ℕ) : ℕ :=
  Nat.add
    (Nat.add (Nat.add (isHitRaw p (Nat.add b (nat_lit 1))) (isHitRaw p (Nat.add b (nat_lit 2))))
             (Nat.add (isHitRaw p (Nat.add b (nat_lit 3))) (isHitRaw p (Nat.add b (nat_lit 4)))))
    (Nat.add (Nat.add (isHitRaw p (Nat.add b (nat_lit 5))) (isHitRaw p (Nat.add b (nat_lit 6))))
             (Nat.add (isHitRaw p (Nat.add b (nat_lit 7))) (isHitRaw p (Nat.add b (nat_lit 8)))))

private def scan8Raw (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | 0, rem => Nat.beq rem (nat_lit 0)
  | n + 1, rem =>
    match Nat.mul (nat_lit 8) n with
    | 0 => scan8Raw p n (Nat.sub rem (hits8 p (nat_lit 0)))
    | b' + 1 => scan8Raw p n (Nat.sub rem (hits8 p (b' + 1)))

private def hasDivRaw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt n (Nat.mul d d) with
    | true => false
    | false =>
      match Nat.beq (Nat.mod n d) (nat_lit 0) with
      | true => true
      | false =>
        match Nat.add d (nat_lit 2) with
        | 0 => false
        | d' + 1 => hasDivRaw n fuel (d' + 1)

private def checkOneRaw : ℕ → Bool
  | 0 => false
  | p + 1 =>
    match hasDivRaw (p + 1) (nat_lit 55) (nat_lit 5) with
    | true => true
    | false => scan8Raw (p + 1) (Nat.div p (nat_lit 16)) (Nat.div (Nat.add p (nat_lit 2)) (nat_lit 6))

private def checkRangeRaw (rem12 lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    match checkOneRaw (Nat.add (Nat.mul (nat_lit 12) (Nat.add lo n)) rem12) with
    | true => checkRangeRaw rem12 lo n
    | false => false

/-! ### Part 1: Finite prime check below 12000 -/

-- === Part 1: Soundness and finite check for 256 <= p < 12000 (p % 12 = 5) ===

private lemma hasDivRaw_sound (n fuel d : ℕ) (hd : 2 ≤ d) (h : hasDivRaw n fuel d = true) :
    ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasDivRaw] at h
  | succ fuel ih =>
    unfold hasDivRaw at h
    cases hlt : Nat.blt n (d * d) with
    | true =>
      change (match Nat.blt n (d * d) with | true => false | false => _) = true at h
      rw [hlt] at h
      exact absurd h Bool.false_ne_true
    | false =>
      have hsq : d * d ≤ n := by
        by_contra hlt'
        have : n < d * d := by omega
        exact Bool.false_ne_true (hlt.symm.trans (Nat.blt_eq.mpr this))
      cases hmod : Nat.beq (n % d) 0 with
      | true =>
        intro hp
        have hrem : n % d = 0 := Nat.beq_eq.mp hmod
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hrem
        have hlt_n : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      | false =>
        change (match Nat.blt n (d * d) with
          | true => false
          | false => match Nat.beq (n % d) 0 with
            | true => true
            | false => hasDivRaw n fuel (d + 2)) = true at h
        rw [hlt, hmod] at h
        exact ih (d + 2) (by omega) h

private lemma isHitRaw_eq (p k : ℕ) (hk : 1 ≤ k) :
    isHitRaw p k = if p < 2 * (k ^ 3 % p) then 1 else 0 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold isHitRaw
    have hpow : (k + 1) * (k + 1) * (k + 1) = (k + 1) ^ 3 := by ring
    change (match Nat.blt p (2 * (((k + 1) * (k + 1) * (k + 1)) % p)) with
      | true => 1 | false => 0) = _
    rw [hpow]
    cases h : Nat.blt p (2 * ((k + 1) ^ 3 % p)) with
    | true =>
      have hlt : p < 2 * ((k + 1) ^ 3 % p) := Nat.blt_eq.mp h
      simp [hlt]
    | false =>
      have hge : ¬ (p < 2 * ((k + 1) ^ 3 % p)) := fun hlt =>
        Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr hlt))
      simp [hge]

private lemma hits8_eq_card (p b : ℕ) :
    hits8 p b = ((Finset.Ico (b + 1) (b + 9)).filter (fun k => p < 2 * (k ^ 3 % p))).card := by
  rw [Finset.card_filter]
  have hIco : Finset.Ico (b + 1) (b + 9) =
      {b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8} := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIco]
  have hneq1 : b + 1 ∉ ({b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8} : Finset ℕ) := by simp
  have hneq2 : b + 2 ∉ ({b + 3, b + 4, b + 5, b + 6, b + 7, b + 8} : Finset ℕ) := by simp
  have hneq3 : b + 3 ∉ ({b + 4, b + 5, b + 6, b + 7, b + 8} : Finset ℕ) := by simp
  have hneq4 : b + 4 ∉ ({b + 5, b + 6, b + 7, b + 8} : Finset ℕ) := by simp
  have hneq5 : b + 5 ∉ ({b + 6, b + 7, b + 8} : Finset ℕ) := by simp
  have hneq6 : b + 6 ∉ ({b + 7, b + 8} : Finset ℕ) := by simp
  have hneq7 : b + 7 ∉ ({b + 8} : Finset ℕ) := by simp
  rw [Finset.sum_insert hneq1, Finset.sum_insert hneq2, Finset.sum_insert hneq3,
      Finset.sum_insert hneq4, Finset.sum_insert hneq5, Finset.sum_insert hneq6,
      Finset.sum_insert hneq7, Finset.sum_singleton]
  unfold hits8
  change isHitRaw p (b + 1) + isHitRaw p (b + 2) + (isHitRaw p (b + 3) + isHitRaw p (b + 4)) +
    (isHitRaw p (b + 5) + isHitRaw p (b + 6) + (isHitRaw p (b + 7) + isHitRaw p (b + 8))) = _
  rw [isHitRaw_eq p (b + 1) (by omega), isHitRaw_eq p (b + 2) (by omega),
      isHitRaw_eq p (b + 3) (by omega), isHitRaw_eq p (b + 4) (by omega),
      isHitRaw_eq p (b + 5) (by omega), isHitRaw_eq p (b + 6) (by omega),
      isHitRaw_eq p (b + 7) (by omega), isHitRaw_eq p (b + 8) (by omega)]
  omega

private lemma scan8Raw_sound (p n rem : ℕ) (h : scan8Raw p n rem = true) :
    rem ≤ ((Finset.Ico 1 (8 * n + 1)).filter (fun k => p < 2 * (k ^ 3 % p))).card := by
  induction n generalizing rem with
  | zero =>
    cases rem with
    | zero => exact Nat.zero_le _
    | succ r =>
      unfold scan8Raw at h
      have : r + 1 = 0 := Nat.beq_eq.mp h
      omega
  | succ n ih =>
    cases rem with
    | zero => exact Nat.zero_le _
    | succ r =>
      have hnext : scan8Raw p n (Nat.sub (r + 1) (hits8 p (8 * n))) = true := by
        unfold scan8Raw at h
        change (match 8 * n with
          | 0 => scan8Raw p n (Nat.sub (r + 1) (hits8 p 0))
          | b' + 1 => scan8Raw p n (Nat.sub (r + 1) (hits8 p (b' + 1)))) = true at h
        cases hm : 8 * n with
        | zero => rw [hm] at h; exact h
        | succ b' => rw [hm] at h; exact h
      have hih := ih (Nat.sub (r + 1) (hits8 p (8 * n))) hnext
      have hdisj : Disjoint ((Finset.Ico 1 (8 * n + 1)).filter (fun k => p < 2 * (k ^ 3 % p)))
          ((Finset.Ico (8 * n + 1) (8 * n + 9)).filter (fun k => p < 2 * (k ^ 3 % p))) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
      have hunion : (Finset.Ico 1 (8 * (n + 1) + 1)).filter (fun k => p < 2 * (k ^ 3 % p)) =
          ((Finset.Ico 1 (8 * n + 1)).filter (fun k => p < 2 * (k ^ 3 % p))) ∪
          ((Finset.Ico (8 * n + 1) (8 * n + 9)).filter (fun k => p < 2 * (k ^ 3 % p))) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, ← hits8_eq_card p (8 * n)]
      change r + 1 - hits8 p (8 * n) ≤ _ at hih
      omega

private lemma checkOneRaw_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : checkOneRaw p = true) :
    (p + 1) / 6 ≤ cnt 3 p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold checkOneRaw at h
  cases hd : hasDivRaw (q + 1) (nat_lit 55) (nat_lit 5) with
  | true => exact absurd hp (hasDivRaw_sound (q + 1) 55 5 (by omega) hd)
  | false =>
    simp only [hd] at h
    have hscan := scan8Raw_sound (q + 1) (q / 16) ((q + 1 + 1) / 6) h
    have hsub : (Finset.Ico 1 (8 * (q / 16) + 1)).filter (fun k => q + 1 < 2 * (k ^ 3 % (q + 1))) ⊆
        (Finset.range (q + 1)).filter (fun k => 0 < k ∧ 2 * k < q + 1 ∧ q + 1 < 2 * (k ^ 3 % (q + 1))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
      refine ⟨by omega, by omega, by omega, hk.2⟩
    exact hscan.trans (Finset.card_le_card hsub)

private lemma checkRangeRaw_sound {rem12 lo len m : ℕ}
    (h : checkRangeRaw rem12 lo len = true) (hlo : lo ≤ m) (hhi : m < lo + len) :
    checkOneRaw (12 * m + rem12) = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    unfold checkRangeRaw at h
    cases hc : checkOneRaw (12 * (lo + len) + rem12) with
    | false =>
      change (match checkOneRaw (12 * (lo + len) + rem12) with | true => _ | false => false) = true at h
      rw [hc] at h
      exact absurd h Bool.false_ne_true
    | true =>
      by_cases hm : m = lo + len
      · subst hm; exact hc
      · change (match checkOneRaw (12 * (lo + len) + rem12) with | true => _ | false => false) = true at h
        rw [hc] at h
        exact ih h (by omega)

private lemma chunk_0 : checkRangeRaw 5 21 153 = true := by decide +kernel
private lemma chunk_1 : checkRangeRaw 5 174 71 = true := by decide +kernel
private lemma chunk_2 : checkRangeRaw 5 245 55 = true := by decide +kernel
private lemma chunk_3 : checkRangeRaw 5 300 46 = true := by decide +kernel
private lemma chunk_4 : checkRangeRaw 5 346 40 = true := by decide +kernel
private lemma chunk_5 : checkRangeRaw 5 386 37 = true := by decide +kernel
private lemma chunk_6 : checkRangeRaw 5 423 34 = true := by decide +kernel
private lemma chunk_7 : checkRangeRaw 5 457 31 = true := by decide +kernel
private lemma chunk_8 : checkRangeRaw 5 488 29 = true := by decide +kernel
private lemma chunk_9 : checkRangeRaw 5 517 28 = true := by decide +kernel
private lemma chunk_10 : checkRangeRaw 5 545 26 = true := by decide +kernel
private lemma chunk_11 : checkRangeRaw 5 571 25 = true := by decide +kernel
private lemma chunk_12 : checkRangeRaw 5 596 24 = true := by decide +kernel
private lemma chunk_13 : checkRangeRaw 5 620 23 = true := by decide +kernel
private lemma chunk_14 : checkRangeRaw 5 643 22 = true := by decide +kernel
private lemma chunk_15 : checkRangeRaw 5 665 22 = true := by decide +kernel
private lemma chunk_16 : checkRangeRaw 5 687 21 = true := by decide +kernel
private lemma chunk_17 : checkRangeRaw 5 708 20 = true := by decide +kernel
private lemma chunk_18 : checkRangeRaw 5 728 20 = true := by decide +kernel
private lemma chunk_19 : checkRangeRaw 5 748 19 = true := by decide +kernel
private lemma chunk_20 : checkRangeRaw 5 767 19 = true := by decide +kernel
private lemma chunk_21 : checkRangeRaw 5 786 18 = true := by decide +kernel
private lemma chunk_22 : checkRangeRaw 5 804 18 = true := by decide +kernel
private lemma chunk_23 : checkRangeRaw 5 822 18 = true := by decide +kernel
private lemma chunk_24 : checkRangeRaw 5 840 17 = true := by decide +kernel
private lemma chunk_25 : checkRangeRaw 5 857 17 = true := by decide +kernel
private lemma chunk_26 : checkRangeRaw 5 874 17 = true := by decide +kernel
private lemma chunk_27 : checkRangeRaw 5 891 16 = true := by decide +kernel
private lemma chunk_28 : checkRangeRaw 5 907 16 = true := by decide +kernel
private lemma chunk_29 : checkRangeRaw 5 923 16 = true := by decide +kernel
private lemma chunk_30 : checkRangeRaw 5 939 15 = true := by decide +kernel
private lemma chunk_31 : checkRangeRaw 5 954 15 = true := by decide +kernel
private lemma chunk_32 : checkRangeRaw 5 969 15 = true := by decide +kernel
private lemma chunk_33 : checkRangeRaw 5 984 15 = true := by decide +kernel
private lemma chunk_34 : checkRangeRaw 5 999 1 = true := by decide +kernel

private lemma small_prime_lower_bound_H1 {p : ℕ} (hp : p.Prime)
    (h256 : 256 ≤ p) (hlt : p < 12000) (h12 : p % 12 = 5) :
    (p + 1) / 6 ≤ cnt 3 p := by
  let m := p / 12
  have hm_eq : p = 12 * m + 5 := by dsimp [m]; omega
  have hm_lo : 21 ≤ m := by dsimp [m]; omega
  have hm_hi : m < 1000 := by dsimp [m]; omega
  have hchk : checkOneRaw (12 * m + 5) = true :=
  if h0 : m < 174 then checkRangeRaw_sound chunk_0 (by omega) h0
  else if h1 : m < 245 then checkRangeRaw_sound chunk_1 (by omega) h1
  else if h2 : m < 300 then checkRangeRaw_sound chunk_2 (by omega) h2
  else if h3 : m < 346 then checkRangeRaw_sound chunk_3 (by omega) h3
  else if h4 : m < 386 then checkRangeRaw_sound chunk_4 (by omega) h4
  else if h5 : m < 423 then checkRangeRaw_sound chunk_5 (by omega) h5
  else if h6 : m < 457 then checkRangeRaw_sound chunk_6 (by omega) h6
  else if h7 : m < 488 then checkRangeRaw_sound chunk_7 (by omega) h7
  else if h8 : m < 517 then checkRangeRaw_sound chunk_8 (by omega) h8
  else if h9 : m < 545 then checkRangeRaw_sound chunk_9 (by omega) h9
  else if h10 : m < 571 then checkRangeRaw_sound chunk_10 (by omega) h10
  else if h11 : m < 596 then checkRangeRaw_sound chunk_11 (by omega) h11
  else if h12 : m < 620 then checkRangeRaw_sound chunk_12 (by omega) h12
  else if h13 : m < 643 then checkRangeRaw_sound chunk_13 (by omega) h13
  else if h14 : m < 665 then checkRangeRaw_sound chunk_14 (by omega) h14
  else if h15 : m < 687 then checkRangeRaw_sound chunk_15 (by omega) h15
  else if h16 : m < 708 then checkRangeRaw_sound chunk_16 (by omega) h16
  else if h17 : m < 728 then checkRangeRaw_sound chunk_17 (by omega) h17
  else if h18 : m < 748 then checkRangeRaw_sound chunk_18 (by omega) h18
  else if h19 : m < 767 then checkRangeRaw_sound chunk_19 (by omega) h19
  else if h20 : m < 786 then checkRangeRaw_sound chunk_20 (by omega) h20
  else if h21 : m < 804 then checkRangeRaw_sound chunk_21 (by omega) h21
  else if h22 : m < 822 then checkRangeRaw_sound chunk_22 (by omega) h22
  else if h23 : m < 840 then checkRangeRaw_sound chunk_23 (by omega) h23
  else if h24 : m < 857 then checkRangeRaw_sound chunk_24 (by omega) h24
  else if h25 : m < 874 then checkRangeRaw_sound chunk_25 (by omega) h25
  else if h26 : m < 891 then checkRangeRaw_sound chunk_26 (by omega) h26
  else if h27 : m < 907 then checkRangeRaw_sound chunk_27 (by omega) h27
  else if h28 : m < 923 then checkRangeRaw_sound chunk_28 (by omega) h28
  else if h29 : m < 939 then checkRangeRaw_sound chunk_29 (by omega) h29
  else if h30 : m < 954 then checkRangeRaw_sound chunk_30 (by omega) h30
  else if h31 : m < 969 then checkRangeRaw_sound chunk_31 (by omega) h31
  else if h32 : m < 984 then checkRangeRaw_sound chunk_32 (by omega) h32
  else if h33 : m < 999 then checkRangeRaw_sound chunk_33 (by omega) h33
  else checkRangeRaw_sound chunk_34 (by omega) (by omega)
  rw [← hm_eq] at hchk
  exact checkOneRaw_sound hp (by omega) hchk

/-! ### Part 2: Exact 6th-moment Sato-Tate identity for cubic exponential sums -/

-- Helper lemmas for ep
private lemma ep_zero (p : ℕ) : ep p 0 = 1 := by
  simp [ep]

private lemma norm_ep (p : ℕ) (x : ZMod p) : ‖ep p x‖ = 1 := by
  unfold ep
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ)) =
      (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ep_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  unfold ep
  rw [← Complex.exp_add]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
  have hdiv : (x.val + y.val : ℕ) = (x + y).val + p * ((x.val + y.val) / p) := by
    rw [hval, Nat.mod_add_div]
  have hcast : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (p : ℂ) +
      (((x.val + y.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (p : ℂ) := by ring
    rw [h1, hcast]
    field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma ep_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    ep p (-x) = starRingEnd ℂ (ep p x) := by
  have h1 : ep p x * ep p (-x) = 1 := by
    rw [← ep_add, add_neg_cancel, ep_zero]
  have h2 : ep p x * starRingEnd ℂ (ep p x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]
    norm_num
  have hne : ep p x ≠ 0 := by
    intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma ep_ne_one {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    ep p a ≠ 1 := by
  intro heq
  rw [ep, Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (a.val : ℂ) / (p : ℂ) = (k : ℂ) := by
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (p : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
      calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (p : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
    exact mul_left_cancel₀ h2piI h2
  have hreal : (a.val : ℝ) = (k : ℝ) * (p : ℝ) := by
    have h2 : (a.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp0).mp h1
    exact_mod_cast h2
  have hint : (a.val : ℤ) = k * (p : ℤ) := by exact_mod_cast hreal
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have ha_lt : a.val < p := ZMod.val_lt a
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  omega

private lemma sum_ep_mul {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, ep p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ep_zero, ZMod.card]
  · have hshift : ep p a * ∑ x : ZMod p, ep p (a * x) = ∑ x : ZMod p, ep p (a * x) := by
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext x; rw [← ep_add, show a + a * x = a * (x + 1) by ring]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => ep p (a * x))
    have hsub : (ep p a - 1) * ∑ x : ZMod p, ep p (a * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ep_ne_one ha))

private lemma cube_bijective {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  let d : ℕ := (2 * p - 1) / 3
  have hd : 3 * d = 2 * (p - 1) + 1 := by omega
  have hinv : ∀ x : ZMod p, (x ^ 3) ^ d = x := by
    intro x
    rw [← pow_mul, hd, pow_succ, mul_comm 2 (p - 1), pow_mul]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [ZMod.pow_card_sub_one_eq_one hx]; simp
  refine ⟨fun x y h => by dsimp only at h; rw [← hinv x, ← hinv y, h], fun y => ⟨y ^ d, ?_⟩⟩
  dsimp only
  rw [← pow_mul, mul_comm, hd, pow_succ, mul_comm 2 (p - 1), pow_mul]
  by_cases hy : y = 0
  · subst hy; simp
  · rw [ZMod.pow_card_sub_one_eq_one hy]; simp

private lemma cubicSum_sixth_scaling {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5)
    {b : ZMod p} (hb : b ≠ 0) :
    ∑ a : ZMod p, ‖cubicSum p a b‖ ^ 6 = ∑ a : ZMod p, ‖cubicSum p a 1‖ ^ 6 := by
  obtain ⟨c, hc⟩ := (cube_bijective hp6).2 b⁻¹
  dsimp only at hc
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hc
    exact inv_ne_zero hb hc.symm
  have hbc : b * c ^ 3 = 1 := by rw [hc, mul_inv_cancel₀ hb]
  have hval : ∀ a : ZMod p, cubicSum p a b = cubicSum p (a * c) 1 := by
    intro a
    unfold cubicSum
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    calc a * (c * u) + b * (c * u) ^ 3
        = (a * c) * u + (b * c ^ 3) * u ^ 3 := by ring
      _ = (a * c) * u + 1 * u ^ 3 := by rw [hbc]
  simp_rw [hval]
  exact Equiv.sum_comp (Equiv.mulRight₀ c hc0) (fun a => ‖cubicSum p a 1‖ ^ 6)

-- Counting solutions to a^2 = b^2 in (ZMod p)^2 for odd prime p
private lemma card_sq_eq_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card = 2 * p - 1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have heq : (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2) =
      (Finset.univ.image fun b : ZMod p => (b, b)) ∪
      (Finset.univ.image fun b : ZMod p => (-b, b)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq,
      exists_eq_right]
    exact (sq_eq_sq_iff_eq_or_eq_neg (a := a) (b := b)).trans
      ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [heq, Finset.card_union]
  have h1 : (Finset.univ.image fun b : ZMod p => (b, b)).card = p := by
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      Finset.card_univ, ZMod.card]
  have h2 : (Finset.univ.image fun b : ZMod p => (-b, b)).card = p := by
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
      Finset.card_univ, ZMod.card]
  have hinter : (Finset.univ.image fun b : ZMod p => (b, b)) ∩
      (Finset.univ.image fun b : ZMod p => (-b, b)) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_image, mem_univ, true_and, Prod.mk.injEq, exists_eq_right,
      mem_singleton]
    constructor
    · rintro ⟨rfl, hneg⟩
      have h2b : (2 : ZMod p) * b = 0 := by linear_combination -hneg
      have hb0 : b = 0 := (mul_eq_zero.mp h2b).resolve_left h2ne
      exact ⟨hb0, hb0⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [h1, h2, hinter, Finset.card_singleton]
  have := (Fact.out : p.Prime).two_le
  omega

-- Counting solutions to X * Y = c (c ≠ 0) in (ZMod p)^2
private lemma card_mul_eq_nonzero {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 * q.2 = c).card = p - 1 := by
  have heq : (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 * q.2 = c) =
      (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p => (x, c * x⁻¹)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, Prod.mk.injEq]
    constructor
    · intro hxy
      have hx : x ≠ 0 := by intro h0; rw [h0, zero_mul] at hxy; exact hc hxy.symm
      refine ⟨x, ⟨hx, trivial⟩, rfl, ?_⟩
      rw [← hxy, mul_assoc, mul_comm y, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    · rintro ⟨x', ⟨hx', _⟩, rfl, rfl⟩
      rw [mul_comm c, ← mul_assoc, mul_inv_cancel₀ hx', one_mul]
  rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]

-- Counting solutions to u1 * z1^2 + u2 * z2^2 + u3 * z3^2 + u1 * u2 * u3 = 0
-- when u1 + u2 + u3 = 0 and u1, u2, u3 ≠ 0, via explicit rational point (u2, u1, 0)!
private lemma card_quadric_nonzero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u1 u2 u3 : ZMod p} (hsum : u1 + u2 + u3 = 0)
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) :
    (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
      u1 * z.1 ^ 2 + u2 * z.2.1 ^ 2 + u3 * z.2.2 ^ 2 + u1 * u2 * u3 = 0).card = p ^ 2 + p := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  -- Shift by the rational point (u2, u1, 0): w1 = z1 - u2, w2 = z2 - u1, w3 = z3
  let shift : (ZMod p × ZMod p × ZMod p) ≃ (ZMod p × ZMod p × ZMod p) :=
    { toFun := fun z => (z.1 - u2, z.2.1 - u1, z.2.2)
      invFun := fun w => (w.1 + u2, w.2.1 + u1, w.2.2)
      left_inv := fun ⟨a, b, c⟩ => by simp
      right_inv := fun ⟨a, b, c⟩ => by simp }
  have hshift_eq : ∀ w : ZMod p × ZMod p × ZMod p,
      u1 * (w.1 + u2) ^ 2 + u2 * (w.2.1 + u1) ^ 2 + u3 * w.2.2 ^ 2 + u1 * u2 * u3 =
      u1 * w.1 ^ 2 + u2 * w.2.1 ^ 2 + u3 * w.2.2 ^ 2 + 2 * u1 * u2 * (w.1 + w.2.1) := by
    intro ⟨w1, w2, w3⟩
    have hu3 : u3 = -(u1 + u2) := eq_neg_of_add_eq_zero_right hsum
    linear_combination u1 * u2 * hsum
  let S := Finset.univ.filter fun w : ZMod p × ZMod p × ZMod p =>
    u1 * w.1 ^ 2 + u2 * w.2.1 ^ 2 + u3 * w.2.2 ^ 2 + 2 * u1 * u2 * (w.1 + w.2.1) = 0
  have hcard_eq : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
      u1 * z.1 ^ 2 + u2 * z.2.1 ^ 2 + u3 * z.2.2 ^ 2 + u1 * u2 * u3 = 0).card = S.card := by
    refine Finset.card_bij (fun z _ => shift z) (fun z hz => ?_) (fun _ _ _ _ h => shift.injective h) (fun w hw => ?_)
    · simp only [mem_filter, mem_univ, true_and, S] at hz ⊢
      have h1' := hshift_eq (shift z)
      simp only [shift, Equiv.coe_fn_mk, sub_add_cancel] at h1' ⊢
      rw [← h1']; exact hz
    · refine ⟨shift.symm w, ?_, shift.apply_symm_apply w⟩
      simp only [mem_filter, mem_univ, true_and, S] at hw ⊢
      rw [show shift.symm w = (w.1 + u2, w.2.1 + u1, w.2.2) from rfl, hshift_eq w]
      exact hw
  rw [hcard_eq]
  -- Partition S by w1 + w2 = 0 vs w1 + w2 ≠ 0
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun w : ZMod p × ZMod p × ZMod p => w.1 + w.2.1 = 0)]
  -- Part 1: w1 + w2 = 0 → w2 = -w1 and u3 * (w3^2 - w1^2) = 0 → w3^2 = w1^2 → 2*p - 1 solutions
  have hpart1 : (S.filter fun w => w.1 + w.2.1 = 0).card = 2 * p - 1 := by
    rw [← card_sq_eq_sq hp2]
    refine Finset.card_bij (fun w _ => (w.1, w.2.2)) ?_ ?_ ?_
    · intro ⟨w1, w2, w3⟩ hw
      simp only [mem_filter, mem_univ, true_and, S] at hw ⊢
      rcases hw with ⟨heq, h0⟩
      have hw2 : w2 = -w1 := eq_neg_of_add_eq_zero_right h0
      have hcalc : u3 * (w3 ^ 2 - w1 ^ 2) = 0 := by
        linear_combination heq - w1 ^ 2 * hsum - 2 * u1 * u2 * h0 + u2 * (w1 - w2) * (by rw [hw2]; ring : w2 + w1 = 0)
      have hdiff : w3 ^ 2 - w1 ^ 2 = 0 := (mul_eq_zero.mp hcalc).resolve_left h3
      exact (sub_eq_zero.mp hdiff).symm
    · intro ⟨a1, a2, a3⟩ ha ⟨b1, b2, b3⟩ hb h
      simp only [mem_filter, S] at ha hb
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ha2 : a2 = -a1 := eq_neg_of_add_eq_zero_right ha.2
      have hb2 : b2 = -a1 := eq_neg_of_add_eq_zero_right hb.2
      rw [ha2, hb2]
    · intro ⟨w1, w3⟩ hw
      simp only [mem_filter, mem_univ, true_and] at hw
      refine ⟨(w1, -w1, w3), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, S, add_neg_cancel, mul_zero, add_zero]
      exact ⟨by linear_combination u3 * hw.symm + w1 ^ 2 * hsum, trivial⟩
  -- Part 2: w1 + w2 ≠ 0 → bijects with {(α, β) | u1*α^2 + u2*(1-α)^2 + u3*β^2 ≠ 0}
  let Q (ab : ZMod p × ZMod p) : ZMod p := u1 * ab.1 ^ 2 + u2 * (1 - ab.1) ^ 2 + u3 * ab.2 ^ 2
  have hpart2 : (S.filter fun w => ¬ w.1 + w.2.1 = 0).card =
      (Finset.univ.filter fun ab : ZMod p × ZMod p => Q ab ≠ 0).card := by
    refine Finset.card_bij (fun w _ => (w.1 * (w.1 + w.2.1)⁻¹, w.2.2 * (w.1 + w.2.1)⁻¹)) ?_ ?_ ?_
    · intro ⟨w1, w2, w3⟩ hw
      simp only [mem_filter, mem_univ, true_and, S] at hw ⊢
      rcases hw with ⟨heq, hsne⟩
      intro hQ0
      have h1m : 1 - w1 * (w1 + w2)⁻¹ = w2 * (w1 + w2)⁻¹ := by
        field_simp [hsne]; ring
      have hmul : (w1 + w2) ^ 2 * Q (w1 * (w1 + w2)⁻¹, w3 * (w1 + w2)⁻¹) =
          u1 * w1 ^ 2 + u2 * w2 ^ 2 + u3 * w3 ^ 2 := by
        dsimp only [Q]
        rw [h1m]
        field_simp [hsne]
      rw [hQ0, mul_zero] at hmul
      have hlin : 2 * u1 * u2 * (w1 + w2) = 0 := by linear_combination heq + hmul
      have hprod_ne : 2 * u1 * u2 * (w1 + w2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne h1) h2) hsne
      exact hprod_ne hlin
    · intro ⟨a1, a2, a3⟩ ha ⟨b1, b2, b3⟩ hb h
      simp only [mem_filter, mem_univ, true_and, S] at ha hb
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hα, hβ⟩
      have hsa : a1 + a2 ≠ 0 := ha.2
      have hsb : b1 + b2 ≠ 0 := hb.2
      have hQa : (a1 + a2) * Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹) = -(2 * u1 * u2) := by
        have h1m : 1 - a1 * (a1 + a2)⁻¹ = a2 * (a1 + a2)⁻¹ := by field_simp [hsa]; ring
        have h2' : (a1 + a2) ^ 2 * Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹) = u1 * a1 ^ 2 + u2 * a2 ^ 2 + u3 * a3 ^ 2 := by
          dsimp [Q]; rw [h1m]; field_simp [hsa]
        have h3' : (a1 + a2) * ((a1 + a2) * Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹)) = (a1 + a2) * (-(2 * u1 * u2)) := by
          linear_combination h2' + ha.1
        exact mul_left_cancel₀ hsa h3'
      have hQb : (b1 + b2) * Q (b1 * (b1 + b2)⁻¹, b3 * (b1 + b2)⁻¹) = -(2 * u1 * u2) := by
        have h1m : 1 - b1 * (b1 + b2)⁻¹ = b2 * (b1 + b2)⁻¹ := by field_simp [hsb]; ring
        have h2' : (b1 + b2) ^ 2 * Q (b1 * (b1 + b2)⁻¹, b3 * (b1 + b2)⁻¹) = u1 * b1 ^ 2 + u2 * b2 ^ 2 + u3 * b3 ^ 2 := by
          dsimp [Q]; rw [h1m]; field_simp [hsb]
        have h3' : (b1 + b2) * ((b1 + b2) * Q (b1 * (b1 + b2)⁻¹, b3 * (b1 + b2)⁻¹)) = (b1 + b2) * (-(2 * u1 * u2)) := by
          linear_combination h2' + hb.1
        exact mul_left_cancel₀ hsb h3'
      have hQne : Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hQa
        exact mul_ne_zero (mul_ne_zero h2ne h1) h2 (neg_eq_zero.mp hQa.symm)
      have hsab : a1 + a2 = b1 + b2 := by
        have : (a1 + a2) * Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹) = (b1 + b2) * Q (a1 * (a1 + a2)⁻¹, a3 * (a1 + a2)⁻¹) := by
          rw [hQa, ← hQb, hα, hβ]
        exact mul_right_cancel₀ hQne this
      have ha1b1 : a1 = b1 := by
        have h1' := congrArg (· * (a1 + a2)) hα
        rw [inv_mul_cancel_right₀ hsa, hsab, inv_mul_cancel_right₀ hsb] at h1'
        exact h1'
      have ha3b3 : a3 = b3 := by
        have h3' := congrArg (· * (a1 + a2)) hβ
        rw [inv_mul_cancel_right₀ hsa, hsab, inv_mul_cancel_right₀ hsb] at h3'
        exact h3'
      have ha2b2 : a2 = b2 := by linear_combination hsab - ha1b1
      rw [ha1b1, ha2b2, ha3b3]
    · intro ⟨α, β⟩ hab
      simp only [mem_filter, mem_univ, true_and] at hab
      let s : ZMod p := -(2 * u1 * u2) * (Q (α, β))⁻¹
      have hsne : s ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2ne h1) h2)) (inv_ne_zero hab)
      refine ⟨(α * s, (1 - α) * s, β * s), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, S]
        have hsum_w : α * s + (1 - α) * s = s := by ring
        rw [hsum_w]
        refine ⟨?_, hsne⟩
        have hQs : s * Q (α, β) = -(2 * u1 * u2) := by
          dsimp [s]; rw [mul_assoc, inv_mul_cancel₀ hab, mul_one]
        have h1' : u1 * (α * s) ^ 2 + u2 * ((1 - α) * s) ^ 2 + u3 * (β * s) ^ 2 = s ^ 2 * Q (α, β) := by
          dsimp [Q]; ring
        rw [h1']
        linear_combination s * hQs
      · have hsum_w : α * s + (1 - α) * s = s := by ring
        rw [hsum_w]
        simp only [mul_inv_cancel_right₀ hsne]
  -- Count Q(α, β) = 0 via linear bijection (α, β) ↦ (u3*α + u2 - u3*β, u3*α + u2 + u3*β)
  have hQzero : (Finset.univ.filter fun ab : ZMod p × ZMod p => Q ab = 0).card = p - 1 := by
    have hc_ne : -(u1 * u2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h1 h2)
    rw [← card_mul_eq_nonzero hc_ne]
    let e : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
      { toFun := fun ab => (u3 * ab.1 + u2 - u3 * ab.2, u3 * ab.1 + u2 + u3 * ab.2)
        invFun := fun xy => (((xy.1 + xy.2) * (2 : ZMod p)⁻¹ - u2) * u3⁻¹,
                             (xy.2 - xy.1) * (2 * u3)⁻¹)
        left_inv := fun ⟨α, β⟩ => by
          ext <;> dsimp <;> field_simp [h2ne, h3] <;> ring
        right_inv := fun ⟨x, y⟩ => by
          ext <;> dsimp <;> field_simp [h2ne, h3] <;> ring }
    refine Finset.card_bij (fun ab _ => e ab) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro ⟨α, β⟩ hab
      simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk] at hab ⊢
      dsimp only [Q] at hab
      linear_combination -u3 * hab + (u3 * α ^ 2 + u2) * hsum
    · intro ⟨x, y⟩ hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      refine ⟨e.symm (x, y), ?_, e.apply_symm_apply (x, y)⟩
      simp only [mem_filter, mem_univ, true_and]
      have hprod : (e (e.symm (x, y))).1 * (e (e.symm (x, y))).2 = -(u1 * u2) := by
        rw [e.apply_symm_apply]; exact hxy
      set ab := e.symm (x, y)
      have hrel : -u3 * Q ab = (e ab).1 * (e ab).2 + u1 * u2 := by
        dsimp only [Q, e, Equiv.coe_fn_mk]
        linear_combination -(u3 * ab.1 ^ 2 + u2) * hsum
      have h0 : -u3 * Q ab = 0 := by rw [hrel, hprod, neg_add_cancel]
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h3)
  have hQne_card : (Finset.univ.filter fun ab : ZMod p × ZMod p => Q ab ≠ 0).card = p ^ 2 - (p - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (fun ab => Q ab = 0)
    simp only [ne_eq] at htot ⊢
    rw [hQzero, Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq] at htot
    have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_sq : p - 1 ≤ p ^ 2 := by nlinarith
    omega
  rw [hpart1, hpart2, hQne_card]
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_sq : p ≤ p ^ 2 := by nlinarith
  omega

-- Total solution count N6 for x1+x2+x3 = y1+y2+y3 and x1^3+x2^3+x3^3 = y1^3+y2^3+y3^3
private lemma card_sol6 {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5) :
    ((Finset.univ.filter fun t : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) =>
      t.1.1 + t.1.2.1 + t.1.2.2 = t.2.1 + t.2.2.1 + t.2.2.2 ∧
      t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 = t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3).card : ℂ) =
    (p : ℂ) ^ 4 + 5 * (p : ℂ) ^ 3 - 10 * (p : ℂ) ^ 2 + 5 * (p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  -- Change variables: u_i = x_i - y_i, z_i = x_i + y_i; and u3 = -(u1 + u2)
  let Φ : ((ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p)) →
      ((ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p)) := fun q =>
    let u1 := q.1.1; let u2 := q.1.2; let u3 := -(u1 + u2)
    let z1 := q.2.1; let z2 := q.2.2.1; let z3 := q.2.2.2
    (((z1 + u1) * (2 : ZMod p)⁻¹, (z2 + u2) * (2 : ZMod p)⁻¹, (z3 + u3) * (2 : ZMod p)⁻¹),
     ((z1 - u1) * (2 : ZMod p)⁻¹, (z2 - u2) * (2 : ZMod p)⁻¹, (z3 - u3) * (2 : ZMod p)⁻¹))
  let T := Finset.univ.filter fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) =>
    q.1.1 * q.2.1 ^ 2 + q.1.2 * q.2.2.1 ^ 2 + (-(q.1.1 + q.1.2)) * q.2.2.2 ^ 2 +
      q.1.1 * q.1.2 * (-(q.1.1 + q.1.2)) = 0
  have hbij : (Finset.univ.filter fun t : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p) =>
      t.1.1 + t.1.2.1 + t.1.2.2 = t.2.1 + t.2.2.1 + t.2.2.2 ∧
      t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 = t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3).card = T.card := by
    symm
    refine Finset.card_bij (fun q _ => Φ q) ?_ ?_ ?_
    · intro ⟨⟨u1, u2⟩, ⟨z1, z2, z3⟩⟩ hq
      simp only [mem_filter, mem_univ, true_and, T, Φ] at hq ⊢
      constructor
      · field_simp [h2ne]; ring
      · have hcube : ∀ a b : ZMod p,
            ((a + b) * (2 : ZMod p)⁻¹) ^ 3 - ((a - b) * (2 : ZMod p)⁻¹) ^ 3 =
            (3 * b * a ^ 2 + b ^ 3) * (4 : ZMod p)⁻¹ := by
          intro a b; field_simp [h2ne, h4ne]; ring
        have hdiff : ((z1 + u1) * 2⁻¹) ^ 3 + ((z2 + u2) * 2⁻¹) ^ 3 + ((z3 + -(u1 + u2)) * 2⁻¹) ^ 3 -
            (((z1 - u1) * 2⁻¹) ^ 3 + ((z2 - u2) * 2⁻¹) ^ 3 + ((z3 - -(u1 + u2)) * 2⁻¹) ^ 3) =
            3 * (4 : ZMod p)⁻¹ * (u1 * z1 ^ 2 + u2 * z2 ^ 2 + (-(u1 + u2)) * z3 ^ 2 + u1 * u2 * (-(u1 + u2))) := by
          have := hcube z1 u1; have := hcube z2 u2; have := hcube z3 (-(u1 + u2))
          linear_combination (hcube z1 u1) + (hcube z2 u2) + (hcube z3 (-(u1 + u2)))
        rw [hq, mul_zero] at hdiff
        exact sub_eq_zero.mp hdiff
    · intro ⟨⟨a1, a2⟩, ⟨x1, x2, x3⟩⟩ _ ⟨⟨b1, b2⟩, ⟨y1, y2, y3⟩⟩ _ h
      simp only [Φ, Prod.mk.injEq] at h
      rcases h with ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have ha1 : a1 = b1 := by
        have := congrArg (· * 2) (sub_eq_zero.mpr h1)
        have := congrArg (· * 2) (sub_eq_zero.mpr h4)
        have h1' : x1 + a1 = y1 + b1 := by
          have := congrArg (· * 2) h1; simpa [inv_mul_cancel_right₀ h2ne] using this
        have h4' : x1 - a1 = y1 - b1 := by
          have := congrArg (· * 2) h4; simpa [inv_mul_cancel_right₀ h2ne] using this
        have h2a : (2 : ZMod p) * (a1 - b1) = 0 := by linear_combination h1' - h4'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2a).resolve_left h2ne)
      have ha2 : a2 = b2 := by
        have h2' : x2 + a2 = y2 + b2 := by
          have := congrArg (· * 2) h2; simpa [inv_mul_cancel_right₀ h2ne] using this
        have h5' : x2 - a2 = y2 - b2 := by
          have := congrArg (· * 2) h5; simpa [inv_mul_cancel_right₀ h2ne] using this
        have h2a : (2 : ZMod p) * (a2 - b2) = 0 := by linear_combination h2' - h5'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2a).resolve_left h2ne)
      have hx1 : x1 = y1 := by
        have h1' : x1 + a1 = y1 + b1 := by
          have := congrArg (· * 2) h1; simpa [inv_mul_cancel_right₀ h2ne] using this
        linear_combination h1' - ha1
      have hx2 : x2 = y2 := by
        have h2' : x2 + a2 = y2 + b2 := by
          have := congrArg (· * 2) h2; simpa [inv_mul_cancel_right₀ h2ne] using this
        linear_combination h2' - ha2
      have hx3 : x3 = y3 := by
        have h3' : x3 + -(a1 + a2) = y3 + -(b1 + b2) := by
          have := congrArg (· * 2) h3; simpa [inv_mul_cancel_right₀ h2ne] using this
        linear_combination h3' + ha1 + ha2
      rw [ha1, ha2, hx1, hx2, hx3]
    · intro ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩⟩ ht
      simp only [mem_filter, mem_univ, true_and] at ht
      rcases ht with ⟨hlin, hcub⟩
      let u1 := x1 - y1; let u2 := x2 - y2; let u3 := x3 - y3
      have hu3 : u3 = -(u1 + u2) := by dsimp [u1, u2, u3]; linear_combination hlin
      refine ⟨((u1, u2), (x1 + y1, x2 + y2, x3 + y3)), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, T]
        have halg : 3 * (u1 * (x1 + y1) ^ 2 + u2 * (x2 + y2) ^ 2 + (-(u1 + u2)) * (x3 + y3) ^ 2 +
            u1 * u2 * (-(u1 + u2))) =
            4 * ((x1 ^ 3 + x2 ^ 3 + x3 ^ 3) - (y1 ^ 3 + y2 ^ 3 + y3 ^ 3)) := by
          have hu3' : x3 - y3 = -(u1 + u2) := hu3
          dsimp only [u1, u2] at hu3' ⊢
          linear_combination -3 * (x3 + y3) ^ 2 * hu3' - (x3 - y3) ^ 2 * hu3' +
            (u1 + u2) * (x3 - y3) * hu3' - (u1 + u2) ^ 2 * hu3'
        rw [hcub, sub_self, mul_zero] at halg
        exact (mul_eq_zero.mp halg).resolve_left h3ne
      · simp only [Φ, Prod.mk.injEq]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · dsimp [u1]; field_simp [h2ne]; ring
        · dsimp [u2]; field_simp [h2ne]; ring
        · rw [← hu3]; dsimp [u3]; field_simp [h2ne]; ring
        · dsimp [u1]; field_simp [h2ne]; ring
        · dsimp [u2]; field_simp [h2ne]; ring
        · rw [← hu3]; dsimp [u3]; field_simp [h2ne]; ring
  rw [hbij]
  -- Count T by fibering over u = (u1, u2)
  have hfiber : T.card = ∑ u : ZMod p × ZMod p,
      (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
        u.1 * z.1 ^ 2 + u.2 * z.2.1 ^ 2 + (-(u.1 + u.2)) * z.2.2 ^ 2 +
        u.1 * u.2 * (-(u.1 + u.2)) = 0).card := by
    dsimp only [T]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfiber]
  -- Helper for each fiber u = (u1, u2):
  let fib (u : ZMod p × ZMod p) : ℕ :=
    (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
      u.1 * z.1 ^ 2 + u.2 * z.2.1 ^ 2 + (-(u.1 + u.2)) * z.2.2 ^ 2 +
      u.1 * u.2 * (-(u.1 + u.2)) = 0).card
  change ((∑ u : ZMod p × ZMod p, fib u : ℕ) : ℂ) = _
  have hfib_00 : fib (0, 0) = p ^ 3 := by
    simp [fib, Fintype.card_prod, ZMod.card]; ring
  have hfib_1zero : ∀ u1 u2 : ZMod p,
      ((u1 = 0 ∧ u2 ≠ 0) ∨ (u1 ≠ 0 ∧ u2 = 0) ∨ (u1 ≠ 0 ∧ u2 ≠ 0 ∧ u1 + u2 = 0)) →
      fib (u1, u2) = (2 * p - 1) * p := by
    intro u1 u2 hcase
    dsimp only [fib]
    rcases hcase with ⟨rfl, hne⟩ | ⟨hne, rfl⟩ | ⟨hne, _, hsum0⟩
    · have heq : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
          0 * z.1 ^ 2 + u2 * z.2.1 ^ 2 + -(0 + u2) * z.2.2 ^ 2 + 0 * u2 * -(0 + u2) = 0) =
          (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.2.1 ^ 2 = z.2.2 ^ 2) := by
        ext ⟨z1, z2, z3⟩; simp only [mem_filter, mem_univ, true_and]
        have h1' : 0 * z1 ^ 2 + u2 * z2 ^ 2 + -(0 + u2) * z3 ^ 2 + 0 * u2 * -(0 + u2) =
            u2 * (z2 ^ 2 - z3 ^ 2) := by ring
        rw [h1', mul_eq_zero, or_iff_right hne, sub_eq_zero]
      rw [heq]
      have hprod : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.2.1 ^ 2 = z.2.2 ^ 2).card =
          (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
        calc (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.2.1 ^ 2 = z.2.2 ^ 2).card
            = ((Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2) ×ˢ (Finset.univ : Finset (ZMod p))).card := by
              refine Finset.card_bij (fun z _ => ((z.2.1, z.2.2), z.1))
                (fun z hz => by simpa using hz)
                (fun ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ h => by simp at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
                (fun ⟨⟨a, b⟩, c⟩ h => ⟨(c, a, b), by simpa using h, rfl⟩)
          _ = (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
              rw [Finset.card_product, Finset.card_univ, ZMod.card]
      rw [hprod, card_sq_eq_sq hp2]
    · have heq : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
          u1 * z.1 ^ 2 + 0 * z.2.1 ^ 2 + -(u1 + 0) * z.2.2 ^ 2 + u1 * 0 * -(u1 + 0) = 0) =
          (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.2 ^ 2) := by
        ext ⟨z1, z2, z3⟩; simp only [mem_filter, mem_univ, true_and]
        have h1' : u1 * z1 ^ 2 + 0 * z2 ^ 2 + -(u1 + 0) * z3 ^ 2 + u1 * 0 * -(u1 + 0) =
            u1 * (z1 ^ 2 - z3 ^ 2) := by ring
        rw [h1', mul_eq_zero, or_iff_right hne, sub_eq_zero]
      rw [heq]
      have hprod : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.2 ^ 2).card =
          (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
        calc (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.2 ^ 2).card
            = ((Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2) ×ˢ (Finset.univ : Finset (ZMod p))).card := by
              refine Finset.card_bij (fun z _ => ((z.1, z.2.2), z.2.1))
                (fun z hz => by simpa using hz)
                (fun ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ h => by simp at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
                (fun ⟨⟨a, b⟩, c⟩ h => ⟨(a, c, b), by simpa using h, rfl⟩)
          _ = (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
              rw [Finset.card_product, Finset.card_univ, ZMod.card]
      rw [hprod, card_sq_eq_sq hp2]
    · have hu2 : u2 = -u1 := eq_neg_of_add_eq_zero_right hsum0
      have heq : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p =>
          u1 * z.1 ^ 2 + u2 * z.2.1 ^ 2 + -(u1 + u2) * z.2.2 ^ 2 + u1 * u2 * -(u1 + u2) = 0) =
          (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.1 ^ 2) := by
        ext ⟨z1, z2, z3⟩; simp only [mem_filter, mem_univ, true_and]
        have h1' : u1 * z1 ^ 2 + u2 * z2 ^ 2 + -(u1 + u2) * z3 ^ 2 + u1 * u2 * -(u1 + u2) =
            u1 * (z1 ^ 2 - z2 ^ 2) := by rw [hsum0, hu2]; ring
        rw [h1', mul_eq_zero, or_iff_right hne, sub_eq_zero]
      rw [heq]
      have hprod : (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.1 ^ 2).card =
          (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
        calc (Finset.univ.filter fun z : ZMod p × ZMod p × ZMod p => z.1 ^ 2 = z.2.1 ^ 2).card
            = ((Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2) ×ˢ (Finset.univ : Finset (ZMod p))).card := by
              refine Finset.card_bij (fun z _ => ((z.1, z.2.1), z.2.2))
                (fun z hz => by simpa using hz)
                (fun ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ h => by simp at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
                (fun ⟨⟨a, b⟩, c⟩ h => ⟨(a, b, c), by simpa using h, rfl⟩)
          _ = (Finset.univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 = q.2 ^ 2).card * p := by
              rw [Finset.card_product, Finset.card_univ, ZMod.card]
      rw [hprod, card_sq_eq_sq hp2]
  have hfib_nz : ∀ u1 u2 : ZMod p, u1 ≠ 0 → u2 ≠ 0 → u1 + u2 ≠ 0 →
      fib (u1, u2) = p ^ 2 + p := fun u1 u2 h1 h2 h12 =>
    card_quadric_nonzero hp2 (by ring) h1 h2 (neg_ne_zero.mpr h12)
  -- Partition Finset.univ : Finset (ZMod p × ZMod p) into 3 sets:
  let A0 : Finset (ZMod p × ZMod p) := {(0, 0)}
  let A1 : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u : ZMod p × ZMod p =>
    (u.1 = 0 ∧ u.2 ≠ 0) ∨ (u.1 ≠ 0 ∧ u.2 = 0) ∨ (u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 = 0)
  let A2 : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u : ZMod p × ZMod p =>
    u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 ≠ 0
  have hA1_card : A1.card = 3 * (p - 1) := by
    let B1 := (Finset.univ.erase (0 : ZMod p)).image fun x => ((0 : ZMod p), x)
    let B2 := (Finset.univ.erase (0 : ZMod p)).image fun x => (x, (0 : ZMod p))
    let B3 := (Finset.univ.erase (0 : ZMod p)).image fun x => (x, -x)
    have hA1_eq : A1 = B1 ∪ B2 ∪ B3 := by
      ext ⟨u1, u2⟩
      simp only [A1, B1, B2, B3, mem_filter, mem_univ, true_and, mem_union, mem_image,
        mem_erase, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h2⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h12⟩)
        · exact Or.inl (Or.inl ⟨u2, ⟨h2, trivial⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨u1, ⟨h1, trivial⟩, rfl, rfl⟩)
        · exact Or.inr ⟨u1, ⟨h1, trivial⟩, rfl, (eq_neg_of_add_eq_zero_right h12).symm⟩
      · rintro ((⟨x, ⟨hx, _⟩, rfl, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, hx⟩
        · exact Or.inr (Or.inl ⟨hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨hx, neg_ne_zero.mpr hx, add_neg_cancel x⟩)
    have hd12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [B1, B2, mem_image, mem_erase, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨x, ⟨hx, _⟩, rfl, rfl⟩
      rcases h2 with ⟨y, ⟨hy, _⟩, hy0, _⟩
      exact hy hy0
    have hd123 : Disjoint (B1 ∪ B2) B3 := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h12 h3
      simp only [B1, B2, B3, mem_union, mem_image, mem_erase, Prod.mk.injEq] at h12 h3
      rcases h3 with ⟨z, ⟨hz, _⟩, rfl, rfl⟩
      rcases h12 with ⟨x, ⟨_, _⟩, h0, _⟩ | ⟨x, ⟨_, _⟩, _, h0⟩
      · exact hz h0.symm
      · exact hz (neg_eq_zero.mp h0.symm)
    have hc1 : B1.card = p - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
        Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    have hc2 : B2.card = p - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
        Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    have hc3 : B3.card = p - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
        Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    rw [hA1_eq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]
    ring
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro u h0 h1
    simp only [A0, A1, mem_singleton, mem_filter, mem_univ, true_and] at h0 h1
    subst h0; simp at h1
  have hd012 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_left]; intro u h01 h2
    simp only [A0, A1, A2, mem_union, mem_singleton, mem_filter, mem_univ, true_and] at h01 h2
    rcases h01 with rfl | (⟨h1, _⟩ | ⟨_, h2'⟩ | ⟨_, _, h12⟩)
    · exact h2.1 rfl
    · exact h2.1 h1
    · exact h2.2.1 h2'
    · exact h2.2.2 h12
  have huniv : (Finset.univ : Finset (ZMod p × ZMod p)) = A0 ∪ A1 ∪ A2 := by
    ext ⟨u1, u2⟩
    simp only [A0, A1, A2, mem_univ, mem_union, mem_singleton, mem_filter, true_and, Prod.mk.injEq,
      true_iff]
    by_cases h1 : u1 = 0 <;> by_cases h2 : u2 = 0
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · by_cases h12 : u1 + u2 = 0
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h1, h2, h12⟩)))
      · exact Or.inr ⟨h1, h2, h12⟩
  have hA2_card : A2.card = (p - 1) * (p - 2) := by
    have htot := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_singleton, hA1_card, Finset.card_univ, Fintype.card_prod, ZMod.card] at htot
    have hp5 : 5 ≤ p := by omega
    zify [hp5, show 1 ≤ p by omega, show 2 ≤ p by omega] at htot ⊢
    nlinarith
  have hsum_nat : ∑ u : ZMod p × ZMod p, fib u =
      p ^ 3 + 3 * (p - 1) * ((2 * p - 1) * p) + (p - 1) * (p - 2) * (p ^ 2 + p) := by
    rw [huniv, Finset.sum_union hd012, Finset.sum_union hd01]
    have s0 : ∑ u ∈ A0, fib u = p ^ 3 := by simp [A0, hfib_00]
    have s1 : ∑ u ∈ A1, fib u = 3 * (p - 1) * ((2 * p - 1) * p) := by
      rw [Finset.sum_congr rfl fun u hu => hfib_1zero u.1 u.2 (Finset.mem_filter.mp hu).2,
        Finset.sum_const, smul_eq_mul, hA1_card]
    have s2 : ∑ u ∈ A2, fib u = (p - 1) * (p - 2) * (p ^ 2 + p) := by
      rw [Finset.sum_congr rfl fun u hu => by
        have h := (Finset.mem_filter.mp hu).2
        exact hfib_nz u.1 u.2 h.1 h.2.1 h.2.2,
        Finset.sum_const, smul_eq_mul, hA2_card]
    rw [s0, s1, s2]
  rw [hsum_nat]
  have hp5 : 5 ≤ p := by omega
  have h1p : (1 : ℕ) ≤ p := by omega
  have h2p : (2 : ℕ) ≤ p := by omega
  have h2p1 : (1 : ℕ) ≤ 2 * p := by omega
  push_cast [Nat.cast_sub h1p, Nat.cast_sub h2p, Nat.cast_sub h2p1]
  ring

private lemma sum_cubicSum_sixth_all {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5) :
    (∑ a : ZMod p, ∑ b : ZMod p, (‖cubicSum p a b‖ ^ 6 : ℂ)) =
    (p : ℂ) ^ 2 * ((p : ℂ) ^ 4 + 5 * (p : ℂ) ^ 3 - 10 * (p : ℂ) ^ 2 + 5 * (p : ℂ)) := by
  have hnorm6 (z : ℂ) : (‖z‖ ^ 6 : ℂ) = z ^ 3 * (starRingEnd ℂ z) ^ 3 := by
    have h1 : (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact (Complex.ofReal_pow ‖z‖ 2).symm
    calc (‖z‖ ^ 6 : ℂ) = ((‖z‖ ^ 2 : ℂ)) ^ 3 := by ring
      _ = (z * starRingEnd ℂ z) ^ 3 := by rw [h1]
      _ = z ^ 3 * (starRingEnd ℂ z) ^ 3 := mul_pow _ _ _
  simp_rw [hnorm6]
  have hterm (a b : ZMod p) :
      cubicSum p a b ^ 3 * (starRingEnd ℂ (cubicSum p a b)) ^ 3 =
      ∑ t : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p),
        ep p (a * (t.1.1 + t.1.2.1 + t.1.2.2 - (t.2.1 + t.2.2.1 + t.2.2.2))) *
        ep p (b * (t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 - (t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3))) := by
    have hconj : starRingEnd ℂ (cubicSum p a b) =
        ∑ y : ZMod p, ep p (-(a * y + b * y ^ 3)) := by
      unfold cubicSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => (ep_neg _).symm
    have hpow3 (f : ZMod p → ℂ) : (∑ x : ZMod p, f x) ^ 3 =
        ∑ t : ZMod p × ZMod p × ZMod p, f t.1 * f t.2.1 * f t.2.2 := by
      rw [pow_three, Fintype.sum_mul_sum, Fintype.sum_mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
        Finset.sum_congr rfl fun x3 _ => by ring
    rw [hconj, cubicSum, hpow3, hpow3, Fintype.sum_mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [← ep_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hinner (t : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p)) :
      ∑ b : ZMod p, ∑ a : ZMod p,
        ep p (a * (t.1.1 + t.1.2.1 + t.1.2.2 - (t.2.1 + t.2.2.1 + t.2.2.2))) *
        ep p (b * (t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 - (t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3))) =
      if t.1.1 + t.1.2.1 + t.1.2.2 = t.2.1 + t.2.2.1 + t.2.2.2 ∧
         t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 = t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3
      then (p : ℂ) ^ 2 else 0 := by
    conv_lhs =>
      arg 2; ext b
      rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    have hA : ∑ a : ZMod p, ep p (a * (t.1.1 + t.1.2.1 + t.1.2.2 - (t.2.1 + t.2.2.1 + t.2.2.2))) =
        if t.1.1 + t.1.2.1 + t.1.2.2 - (t.2.1 + t.2.2.1 + t.2.2.2) = 0 then (p : ℂ) else 0 := by
      conv_lhs => arg 2; ext a; rw [mul_comm]
      exact sum_ep_mul _
    have hB : ∑ b : ZMod p, ep p (b * (t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 - (t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3))) =
        if t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 - (t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3) = 0 then (p : ℂ) else 0 := by
      conv_lhs => arg 2; ext b; rw [mul_comm]
      exact sum_ep_mul _
    rw [hA, hB]
    simp only [sub_eq_zero]
    by_cases h1 : t.1.1 + t.1.2.1 + t.1.2.2 = t.2.1 + t.2.2.1 + t.2.2.2 <;>
    by_cases h2 : t.1.1 ^ 3 + t.1.2.1 ^ 3 + t.1.2.2 ^ 3 = t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2 ^ 3 <;>
    simp [h1, h2, sq]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_sol6 hp6]

private theorem cubicSum_sixth_moment {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5)
    {b : ZMod p} (hb : b ≠ 0) :
    ∑ a : ZMod p, ‖cubicSum p a b‖ ^ 6 = 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3 := by
  rw [cubicSum_sixth_scaling hp6 hb]
  have hb0 : ∑ a : ZMod p, (‖cubicSum p a 0‖ ^ 6 : ℂ) = (p : ℂ) ^ 6 := by
    have h0 (a : ZMod p) : cubicSum p a 0 = if a = 0 then (p : ℂ) else 0 := by
      unfold cubicSum
      simp only [zero_mul, add_zero]
      exact sum_ep_mul a
    simp_rw [h0]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (mem_univ 0) h
  have hsplit : (∑ a : ZMod p, ∑ b' : ZMod p, (‖cubicSum p a b'‖ ^ 6 : ℂ)) =
      (p : ℂ) ^ 6 + ((p : ℂ) - 1) * (∑ a : ZMod p, (‖cubicSum p a 1‖ ^ 6 : ℂ)) := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), hb0]
    congr 1
    have hconst : ∀ b' ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ a : ZMod p, (‖cubicSum p a b'‖ ^ 6 : ℂ)) = ∑ a : ZMod p, (‖cubicSum p a 1‖ ^ 6 : ℂ) := by
      intro b' hb'
      have hne : b' ≠ 0 := (Finset.mem_erase.mp hb').1
      have hr := cubicSum_sixth_scaling hp6 hne
      exact_mod_cast hr
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
    have h1p : 1 ≤ p := (Fact.out : p.Prime).one_le
    rw [Nat.cast_sub h1p, Nat.cast_one]
  have hall := sum_cubicSum_sixth_all hp6
  rw [hsplit] at hall
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    have hp5 : 5 ≤ p := by omega
    have : (p : ℂ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
    exact sub_ne_zero.mpr this
  have hC : (∑ a : ZMod p, (‖cubicSum p a 1‖ ^ 6 : ℂ)) = 5 * (p : ℂ) ^ 4 - 5 * (p : ℂ) ^ 3 := by
    apply mul_left_cancel₀ hp1
    linear_combination hall
  exact_mod_cast hC

/-! ### Part 3: Odd smoothing and elementary Fourier bound for p >= 12000 -/

-- === Section 3A: Elementary real / trig inequalities ===

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t - Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        linarith [Real.sin_le ht0])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        linarith [one_sub_sq_div_two_le_cos ht0])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma cos_le_one_sub_sq_add_pow4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t _
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by ring)
    exact (h2.sub h1).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        linarith [sub_cube_div_six_le_sin ht0])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma sin_le_sub_cube_add_pow5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)
    exact h2.sub h1
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        linarith [cos_le_one_sub_sq_add_pow4 ht0])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma sin_le_mul_one_sub_sq_div_eight {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 2) :
    Real.sin x ≤ x * (1 - x ^ 2 / 8) := by
  have h := sin_le_sub_cube_add_pow5 hx0
  have hsq : x ^ 2 ≤ 9 / 4 := by nlinarith
  have hcube : 0 ≤ x ^ 3 := by positivity
  nlinarith

private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt f (t * Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos])))
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

private lemma rpow_six_fifths_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x ^ 6 ≤ q ^ 5) :
    x ^ ((6 : ℝ) / 5) ≤ q := by
  have h1 : (x ^ ((6 : ℝ) / 5)) ^ (5 : ℝ) ≤ q ^ (5 : ℝ) := by
    rw [← Real.rpow_mul hx]
    have hmul : (6 : ℝ) / 5 * 5 = (6 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    exact h
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hq (by norm_num : (0 : ℝ) < 5)).mp h1

-- === Section 3B: sgnZ, smoothSgn, L1 smoothing loss ===

private lemma zmod_neg_val {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
  have hlt : x.val < p := ZMod.val_lt x
  rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega)]

private lemma sgnZ_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    sgnZ p (-x) = - sgnZ p x := by
  unfold sgnZ
  by_cases hx : x.val = 0
  · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp hx
    subst hx0; simp
  · have hne : x ≠ 0 := fun h => hx (by rw [h, ZMod.val_zero])
    have hneg_val : (-x).val = p - x.val := zmod_neg_val hne
    have hlt : x.val < p := ZMod.val_lt x
    have hpos : 0 < x.val := Nat.pos_of_ne_zero hx
    have hneg_nz : (-x).val ≠ 0 := by omega
    have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
    rw [if_neg hneg_nz, if_neg hx]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · omega

private lemma abs_sgnZ_le_one (p : ℕ) (x : ZMod p) : |sgnZ p x| ≤ 1 := by
  unfold sgnZ; split_ifs <;> norm_num

private lemma cnt_eq_sum_sgnZ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    4 * (cnt 3 p : ℝ) = (p : ℝ) - 1 - ∑ k : ZMod p, sgnZ p k * sgnZ p (k ^ 3) := by
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let L : Finset (ZMod p) := Finset.univ.filter fun k : ZMod p => 0 < k.val ∧ 2 * k.val < p
  let H : Finset (ZMod p) := Finset.univ.filter fun k : ZMod p => p < 2 * k.val
  have hdisj : Disjoint L H := by
    rw [Finset.disjoint_left]; intro k hL hH
    simp only [L, H, mem_filter, mem_univ, true_and] at hL hH; omega
  have hdisj0 : Disjoint ({0} : Finset (ZMod p)) (L ∪ H) := by
    rw [Finset.disjoint_left]; intro k h0 hLH
    simp only [mem_singleton, mem_union, L, H, mem_filter, mem_univ, true_and] at h0 hLH
    subst h0; simp at hLH
  have huniv : (Finset.univ : Finset (ZMod p)) = {0} ∪ (L ∪ H) := by
    ext k
    simp only [mem_univ, mem_union, mem_singleton, L, H, mem_filter, true_and, true_iff]
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).mp h)
      by_cases h2 : 2 * k.val < p
      · exact Or.inl ⟨hpos, h2⟩
      · exact Or.inr (by omega)
  have hsum_H_eq_L : ∑ k ∈ H, sgnZ p k * sgnZ p (k ^ 3) = ∑ k ∈ L, sgnZ p k * sgnZ p (k ^ 3) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [L, H, mem_filter, mem_univ, true_and] at hk ⊢
      have hne : k ≠ 0 := by intro h0; subst h0; simp at hk
      rw [zmod_neg_val hne]
      have hlt := ZMod.val_lt k
      omega
    · intro a _ b _ h; exact neg_injective h
    · intro k hk
      simp only [L, mem_filter, mem_univ, true_and] at hk
      have hne : k ≠ 0 := fun h0 => by subst h0; simp at hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [H, mem_filter, mem_univ, true_and]
      rw [zmod_neg_val hne]; omega
    · intro k _
      have hcube : (-k) ^ 3 = -(k ^ 3) := by ring
      rw [hcube, sgnZ_neg hp2, sgnZ_neg hp2]; ring
  have hsum_all : ∑ k : ZMod p, sgnZ p k * sgnZ p (k ^ 3) =
      2 * ∑ k ∈ L, sgnZ p k * sgnZ p (k ^ 3) := by
    rw [huniv, Finset.sum_union hdisj0, Finset.sum_union hdisj, hsum_H_eq_L]
    simp [sgnZ]
    ring
  have hL_card : L.card = (p - 1) / 2 := by
    have hbij : L.card = (Finset.Icc 1 ((p - 1) / 2)).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        simp only [L, mem_filter, mem_univ, true_and, Finset.mem_Icc] at hk ⊢
        omega
      · intro a _ b _ h; exact (ZMod.val_injective p) h
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        refine ⟨(n : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [L, mem_filter, mem_univ, true_and]
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
    rw [hbij, Nat.card_Icc]; omega
  let Lhi := L.filter fun k : ZMod p => p < 2 * (k ^ 3).val
  have hLhi_card : Lhi.card = cnt 3 p := by
    unfold cnt
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Lhi, L, mem_filter, mem_univ, true_and, Finset.mem_range] at hk ⊢
      refine ⟨ZMod.val_lt k, hk.1.1, hk.1.2, ?_⟩
      have hcast : (((k.val ^ 3 : ℕ) : ZMod p)) = k ^ 3 := by push_cast; simp
      have hval : (k ^ 3).val = k.val ^ 3 % p := by
        rw [← hcast, ZMod.val_natCast]
      rw [← hval]; exact hk.2
    · intro a _ b _ h; exact (ZMod.val_injective p) h
    · intro n hn
      simp only [mem_filter, Finset.mem_range] at hn
      refine ⟨(n : ZMod p), ?_, ZMod.val_natCast_of_lt hn.1⟩
      simp only [Lhi, L, mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt hn.1]
      refine ⟨⟨hn.2.1, hn.2.2.1⟩, ?_⟩
      have hval : ((n : ZMod p) ^ 3).val = n ^ 3 % p := by
        rw [← Nat.cast_pow, ZMod.val_natCast]
      rw [hval]; exact hn.2.2.2
  have hL_sum : ∑ k ∈ L, sgnZ p k * sgnZ p (k ^ 3) = (L.card : ℝ) - 2 * (Lhi.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun k : ZMod p => p < 2 * (k ^ 3).val)]
    have hhi : ∑ k ∈ Lhi, sgnZ p k * sgnZ p (k ^ 3) = -(Lhi.card : ℝ) := by
      have hterm : ∀ k ∈ Lhi, sgnZ p k * sgnZ p (k ^ 3) = -1 := by
        intro k hk
        simp only [Lhi, L, mem_filter, mem_univ, true_and] at hk
        have hk0 : k.val ≠ 0 := by omega
        have hk30 : (k ^ 3).val ≠ 0 := by omega
        simp only [sgnZ, if_neg hk0, if_pos hk.1.2, if_neg hk30, if_neg (show ¬ 2 * (k ^ 3).val < p by omega)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hlo : ∑ k ∈ L.filter (fun k : ZMod p => ¬ p < 2 * (k ^ 3).val), sgnZ p k * sgnZ p (k ^ 3) =
        ((L.filter fun k : ZMod p => ¬ p < 2 * (k ^ 3).val).card : ℝ) := by
      have hterm : ∀ k ∈ L.filter (fun k : ZMod p => ¬ p < 2 * (k ^ 3).val), sgnZ p k * sgnZ p (k ^ 3) = 1 := by
        intro k hk
        simp only [L, mem_filter, mem_univ, true_and] at hk
        have hk0 : k.val ≠ 0 := by omega
        have hk_ne : k ≠ 0 := fun h0 => hk0 (by rw [h0, ZMod.val_zero])
        have hk3_ne : k ^ 3 ≠ 0 := pow_ne_zero 3 hk_ne
        have hk30 : (k ^ 3).val ≠ 0 := fun h0 => hk3_ne ((ZMod.val_eq_zero _).mp h0)
        have hlt : 2 * (k ^ 3).val < p := by omega
        simp only [sgnZ, if_neg hk0, if_pos hk.1.2, if_neg hk30, if_pos hlt]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_split := Finset.card_filter_add_card_filter_not (s := L) (fun k : ZMod p => p < 2 * (k ^ 3).val)
    have hcard_R : (Lhi.card : ℝ) + ((L.filter fun k : ZMod p => ¬ p < 2 * (k ^ 3).val).card : ℝ) = (L.card : ℝ) := by
      exact_mod_cast hcard_split
    change ∑ k ∈ Lhi, sgnZ p k * sgnZ p (k ^ 3) + _ = _
    rw [hhi, hlo]
    linarith
  rw [hsum_all, hL_sum, hL_card, hLhi_card]
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  have h2mR : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    have hp1 : 1 ≤ p := by omega
    have : (2 * ((p - 1) / 2) : ℕ) = p - 1 := h2m
    have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_one] at hcast
    exact hcast
  linarith

private lemma abs_smoothSgn_le_one (p D : ℕ) (x : ZMod p) : |smoothSgn p D x| ≤ 1 := by
  unfold smoothSgn
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hW))]
  have hcard : (Finset.Icc (-(D : ℤ)) (D : ℤ)).card = 2 * D + 1 := by
    rw [Int.card_Icc]; omega
  calc ((2 * (D : ℝ) + 1) ^ 2)⁻¹ *
        |∑ j1 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ j2 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p))|
      ≤ ((2 * (D : ℝ) + 1) ^ 2)⁻¹ *
        ∑ j1 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ j2 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          |sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p))| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ((2 * (D : ℝ) + 1) ^ 2)⁻¹ *
        ∑ _j1 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ _j2 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (1 : ℝ) := by
        gcongr with j1 _ j2 _
        exact abs_sgnZ_le_one p _
    _ = 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        push_cast
        field_simp [hW.ne']

private lemma sum_abs_sgnZ_sub_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - 1)| = 4 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  let m : ℕ := (p + 1) / 2
  have hm_lt : m < p := by omega
  have hsupp : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 → x ≠ (m : ZMod p) →
      |sgnZ p x - sgnZ p (x - 1)| = 0 := by
    intro x hx0 hx1 hxm
    have hv0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    have hv1 : x.val ≠ 1 := fun h => hx1 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
    have hvm : x.val ≠ m := fun h => hxm (by rw [← ZMod.natCast_zmod_val x, h])
    have hlt : x.val < p := ZMod.val_lt x
    have hsub_val : (x - 1).val = x.val - 1 := by
      have hge : 1 ≤ x.val := by omega
      have h1 : ((x.val - 1 : ℕ) : ZMod p) = x - 1 := by
        rw [Nat.cast_sub hge, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [← h1, ZMod.val_natCast_of_lt (by omega)]
    have hsub_nz : (x - 1).val ≠ 0 := by omega
    simp only [sgnZ, if_neg hv0, if_neg hsub_nz]
    rw [hsub_val]
    dsimp only [m] at hvm
    by_cases h2 : 2 * x.val < p
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp
  let S : Finset (ZMod p) := {0, 1, (m : ZMod p)}
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h0m : (0 : ZMod p) ≠ (m : ZMod p) := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt hm_lt] at this; omega
  have h1m : (1 : ZMod p) ≠ (m : ZMod p) := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_natCast_of_lt hm_lt] at this; omega
  have hsub_sum : ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - 1)| = ∑ x ∈ S, |sgnZ p x - sgnZ p (x - 1)| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    simp only [S, mem_insert, mem_singleton, not_or] at hx
    exact hsupp x hx.1 hx.2.1 hx.2.2
  rw [hsub_sum]
  simp only [S, Finset.sum_insert (show (0 : ZMod p) ∉ ({1, (m : ZMod p)} : Finset (ZMod p)) by simp [h01, h0m]),
    Finset.sum_insert (show (1 : ZMod p) ∉ ({(m : ZMod p)} : Finset (ZMod p)) by simp [h1m]),
    Finset.sum_singleton]
  have hv_m1 : (-(1 : ZMod p)).val = p - 1 := by
    rw [zmod_neg_val one_ne_zero, ZMod.val_one]
  have hv_mm1 : ((m : ZMod p) - 1).val = m - 1 := by
    have h1 : ((m - 1 : ℕ) : ZMod p) = (m : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h1, ZMod.val_natCast_of_lt (by omega)]
  have h_at0 : |sgnZ p 0 - sgnZ p (0 - 1)| = 1 := by
    rw [zero_sub]
    simp only [sgnZ, ZMod.val_zero, ↓reduceIte, hv_m1, if_neg (show p - 1 ≠ 0 by omega),
      if_neg (show ¬ 2 * (p - 1) < p by omega)]
    norm_num
  have h_at1 : |sgnZ p 1 - sgnZ p (1 - 1)| = 1 := by
    rw [sub_self]
    simp only [sgnZ, ZMod.val_one, ZMod.val_zero, ↓reduceIte, if_neg (show (1 : ℕ) ≠ 0 by omega),
      if_pos (show 2 * 1 < p by omega)]
    norm_num
  have h_atm : |sgnZ p (m : ZMod p) - sgnZ p ((m : ZMod p) - 1)| = 2 := by
    simp only [sgnZ, ZMod.val_natCast_of_lt hm_lt, hv_mm1,
      if_neg (show m ≠ 0 by omega), if_neg (show m - 1 ≠ 0 by omega),
      if_neg (show ¬ 2 * m < p by omega), if_pos (show 2 * (m - 1) < p by omega)]
    norm_num
  rw [h_at0, h_at1, h_atm]; norm_num

private lemma sum_abs_sgnZ_sub_shift_nat {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) :
    ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - (n : ZMod p))| ≤ 4 * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htri (x : ZMod p) :
        |sgnZ p x - sgnZ p (x - ((n + 1 : ℕ) : ZMod p))| ≤
        |sgnZ p x - sgnZ p (x - (n : ZMod p))| +
        |sgnZ p (x - (n : ZMod p)) - sgnZ p ((x - (n : ZMod p)) - 1)| := by
      have hsub : x - ((n + 1 : ℕ) : ZMod p) = (x - (n : ZMod p)) - 1 := by push_cast; ring
      rw [hsub]
      exact abs_sub_le _ _ _
    have hshift : ∑ x : ZMod p, |sgnZ p (x - (n : ZMod p)) - sgnZ p ((x - (n : ZMod p)) - 1)| = 4 := by
      have h1 := Equiv.sum_comp (Equiv.subRight (n : ZMod p)) (fun y => |sgnZ p y - sgnZ p (y - 1)|)
      simpa [Equiv.subRight_apply] using h1.trans (sum_abs_sgnZ_sub_one hp5)
    calc ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - ((n + 1 : ℕ) : ZMod p))|
        ≤ ∑ x : ZMod p, (|sgnZ p x - sgnZ p (x - (n : ZMod p))| +
            |sgnZ p (x - (n : ZMod p)) - sgnZ p ((x - (n : ZMod p)) - 1)|) :=
          Finset.sum_le_sum fun x _ => htri x
      _ = (∑ x : ZMod p, |sgnZ p x - sgnZ p (x - (n : ZMod p))|) + 4 := by
          rw [Finset.sum_add_distrib, hshift]
      _ ≤ 4 * (n : ℝ) + 4 := by linarith
      _ = 4 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma sum_abs_sgnZ_sub_shift_int {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (d : ℤ) :
    ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - (d : ZMod p))| ≤ 4 * (|d| : ℝ) := by
  cases d with
  | ofNat n =>
    simpa using sum_abs_sgnZ_sub_shift_nat hp5 n
  | negSucc n =>
    have hd : (Int.negSucc n : ZMod p) = -(((n + 1 : ℕ) : ZMod p)) := by simp
    have hshift : ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - (Int.negSucc n : ZMod p))| =
        ∑ y : ZMod p, |sgnZ p y - sgnZ p (y - ((n + 1 : ℕ) : ZMod p))| := by
      rw [hd]
      rw [← Equiv.sum_comp (Equiv.subRight (((n + 1 : ℕ) : ZMod p)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.subRight_apply]
      have h1 : x - ((n + 1 : ℕ) : ZMod p) - -((n + 1 : ℕ) : ZMod p) = x := by ring
      rw [h1, abs_sub_comm]
    rw [hshift]
    have h_abs : (|Int.negSucc n| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
        rw [abs_of_neg (Int.negSucc_lt_zero n)]; omega
      exact_mod_cast this
    rw [h_abs]
    exact sum_abs_sgnZ_sub_shift_nat hp5 (n + 1)

private lemma sum_abs_add_Icc (D : ℕ) :
    3 * ∑ j1 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ j2 ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
      (|j1 + j2| : ℝ) = 4 * (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    let I := Finset.Icc (-(D : ℤ)) (D : ℤ)
    let I' := Finset.Icc (-((D + 1 : ℕ) : ℤ)) ((D + 1 : ℕ) : ℤ)
    have hI' : I' = insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) I) := by
      ext k; simp only [I', I, mem_Icc, mem_insert]; omega
    have hnot1 : ((D + 1 : ℕ) : ℤ) ∉ I := by simp only [I, mem_Icc]; omega
    have hnot2 : (-((D + 1 : ℕ) : ℤ)) ∉ insert ((D + 1 : ℕ) : ℤ) I := by
      simp only [I, mem_insert, mem_Icc]; omega
    have hsum_I : ∑ j ∈ I, (j : ℝ) = 0 := by
      have hsym : ∑ j ∈ I, (j : ℝ) = ∑ j ∈ I, (-(j : ℝ)) := by
        refine Finset.sum_bij (fun j _ => -j)
          (fun j hj => by simp only [I, mem_Icc] at hj ⊢; omega)
          (fun a _ b _ h => neg_injective h)
          (fun j hj => ⟨-j, by simp only [I, mem_Icc] at hj ⊢; omega, neg_neg j⟩)
          (fun j _ => by push_cast; ring)
      rw [Finset.sum_neg_distrib] at hsym
      linarith
    have hcard_I : (I.card : ℝ) = 2 * (D : ℝ) + 1 := by
      have : I.card = 2 * D + 1 := by simp only [I, Int.card_Icc]; omega
      exact_mod_cast this
    have hedge_pos : ∑ j ∈ I, (|((D + 1 : ℕ) : ℝ) + (j : ℝ)| : ℝ) = ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
      have hterm : ∀ j ∈ I, |((D + 1 : ℕ) : ℝ) + (j : ℝ)| = ((D : ℝ) + 1) + (j : ℝ) := by
        intro j hj
        simp only [I, mem_Icc] at hj
        have hpos : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) + (j : ℝ) := by
          have : (0 : ℤ) ≤ ((D + 1 : ℕ) : ℤ) + j := by omega
          exact_mod_cast this
        rw [abs_of_nonneg hpos]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hsum_I, add_zero, hcard_I]
      ring
    have hedge_neg : ∑ j ∈ I, (|-((D + 1 : ℕ) : ℝ) + (j : ℝ)| : ℝ) = ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
      have hterm : ∀ j ∈ I, |-((D + 1 : ℕ) : ℝ) + (j : ℝ)| = ((D : ℝ) + 1) - (j : ℝ) := by
        intro j hj
        simp only [I, mem_Icc] at hj
        have hneg : -((D + 1 : ℕ) : ℝ) + (j : ℝ) ≤ 0 := by
          have : -((D + 1 : ℕ) : ℤ) + j ≤ 0 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos hneg]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hsum_I, sub_zero, hcard_I]
      ring
    have hedge_pos2 : ∑ j ∈ I, (|(j : ℝ) + ((D + 1 : ℕ) : ℝ)| : ℝ) = ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
      simpa only [add_comm] using hedge_pos
    have hedge_neg2 : ∑ j ∈ I, (|(j : ℝ) + -((D + 1 : ℕ) : ℝ)| : ℝ) = ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
      simpa only [add_comm] using hedge_neg
    have hsplit : ∑ j1 ∈ I', ∑ j2 ∈ I', (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) =
        (∑ j1 ∈ I, ∑ j2 ∈ I, (|(j1 : ℝ) + (j2 : ℝ)| : ℝ)) + 8 * ((D : ℝ) + 1) ^ 2 := by
      rw [hI', Finset.sum_insert hnot2, Finset.sum_insert hnot1]
      have h1 : ∑ j2 ∈ insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) I),
          (|((-((D + 1 : ℕ) : ℤ) : ℝ) + (j2 : ℝ))| : ℝ) =
          2 * ((D : ℝ) + 1) + ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
        rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1]
        simp only [Int.cast_neg, Int.cast_natCast]
        rw [hedge_neg]
        have ha : |-((D + 1 : ℕ) : ℝ) + -((D + 1 : ℕ) : ℝ)| = 2 * ((D : ℝ) + 1) := by
          have : -((D + 1 : ℕ) : ℝ) + -((D + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) D]
          rw [abs_of_nonpos this]; push_cast; ring
        have hb : |-((D + 1 : ℕ) : ℝ) + ((D + 1 : ℕ) : ℝ)| = 0 := by simp
        rw [ha, hb, zero_add]
      have h2 : ∑ j2 ∈ insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) I),
          (|((((D + 1 : ℕ) : ℤ) : ℝ) + (j2 : ℝ))| : ℝ) =
          2 * ((D : ℝ) + 1) + ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
        rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1]
        simp only [Int.cast_neg, Int.cast_natCast]
        rw [hedge_pos]
        have ha : |((D + 1 : ℕ) : ℝ) + -((D + 1 : ℕ) : ℝ)| = 0 := by simp
        have hb : |((D + 1 : ℕ) : ℝ) + ((D + 1 : ℕ) : ℝ)| = 2 * ((D : ℝ) + 1) := by
          have : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) + ((D + 1 : ℕ) : ℝ) := by positivity
          rw [abs_of_nonneg this]; push_cast; ring
        rw [ha, hb, zero_add]
      have h3 : ∑ j1 ∈ I, ∑ j2 ∈ insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) I),
          (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) =
          (∑ j1 ∈ I, ∑ j2 ∈ I, (|(j1 : ℝ) + (j2 : ℝ)| : ℝ)) + 2 * (((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) := by
        have hstep : ∀ j1 ∈ I,
            ∑ j2 ∈ insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) I), (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) =
            (|(j1 : ℝ) + -((D + 1 : ℕ) : ℝ)| : ℝ) + (|(j1 : ℝ) + ((D + 1 : ℕ) : ℝ)| : ℝ) + ∑ j2 ∈ I, (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) := by
          intro j1 _; rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1]
          simp only [Int.cast_neg, Int.cast_natCast]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hedge_neg2, hedge_pos2]
        ring
      simp only [Int.cast_neg]
      rw [h1, h2, h3]; ring
    change 3 * ∑ j1 ∈ I', ∑ j2 ∈ I', (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) = _
    rw [hsplit]
    have ih' : 3 * ∑ j1 ∈ I, ∑ j2 ∈ I, (|(j1 : ℝ) + (j2 : ℝ)| : ℝ) = 4 * (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := ih
    push_cast
    linear_combination ih'

private lemma sum_abs_sgnZ_sub_smoothSgn_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (D : ℕ) :
    ∑ x : ZMod p, |sgnZ p x - smoothSgn p D x| ≤ 4 / 3 * (2 * (D : ℝ) + 1) := by
  let I := Finset.Icc (-(D : ℤ)) (D : ℤ)
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  have hcard : (I.card : ℝ) = 2 * (D : ℝ) + 1 := by
    have : I.card = 2 * D + 1 := by simp only [I, Int.card_Icc]; omega
    exact_mod_cast this
  have hdiff (x : ZMod p) : |sgnZ p x - smoothSgn p D x| ≤
      ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I,
        |sgnZ p x - sgnZ p (x - ((j1 + j2 : ℤ) : ZMod p))| := by
    have h1 : sgnZ p x - smoothSgn p D x =
        ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I,
          (sgnZ p x - sgnZ p (x - ((j1 + j2 : ℤ) : ZMod p))) := by
      unfold smoothSgn
      have hconst : ∑ _j1 ∈ I, ∑ _j2 ∈ I, sgnZ p x = (2 * (D : ℝ) + 1) ^ 2 * sgnZ p x := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      have hsub : ∑ j1 ∈ I, ∑ j2 ∈ I, (sgnZ p x - sgnZ p (x - ((j1 + j2 : ℤ) : ZMod p))) =
          (2 * (D : ℝ) + 1) ^ 2 * sgnZ p x -
          ∑ j1 ∈ I, ∑ j2 ∈ I, sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p)) := by
        simp only [Finset.sum_sub_distrib, hconst, Int.cast_add, sub_add_eq_sub_sub]
      rw [hsub]
      field_simp [hW.ne']; ring
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hW))]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  calc ∑ x : ZMod p, |sgnZ p x - smoothSgn p D x|
      ≤ ∑ x : ZMod p, (((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I,
          |sgnZ p x - sgnZ p (x - ((j1 + j2 : ℤ) : ZMod p))|) :=
        Finset.sum_le_sum fun x _ => hdiff x
    _ = ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I,
          ∑ x : ZMod p, |sgnZ p x - sgnZ p (x - ((j1 + j2 : ℤ) : ZMod p))| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
    _ ≤ ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I, (4 * (|(j1 : ℝ) + (j2 : ℝ)| : ℝ)) := by
        gcongr with j1 _ j2 _
        simpa only [Int.cast_add] using sum_abs_sgnZ_sub_shift_int hp5 (j1 + j2)
    _ = ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * (4 * ∑ j1 ∈ I, ∑ j2 ∈ I, (|j1 + j2| : ℝ)) := by
        simp only [← Finset.mul_sum]
    _ = ((2 * (D : ℝ) + 1) ^ 2)⁻¹ * (16 / 3 * (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) := by
        have h := sum_abs_add_Icc D
        change 3 * ∑ j1 ∈ I, ∑ j2 ∈ I, (|j1 + j2| : ℝ) = _ at h
        congr 1; linarith
    _ ≤ 4 / 3 * (2 * (D : ℝ) + 1) := by
        rw [inv_mul_le_iff₀ (sq_pos_of_pos hW)]
        have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        nlinarith

private lemma norm_ep_sub_one {p : ℕ} [NeZero p] (a : ZMod p) :
    ‖ep p a - 1‖ = 2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)) := by
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθpi : θ ≤ Real.pi := by
    have hlt : (a.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast (ZMod.val_lt a).le
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    dsimp only [θ]
    rw [div_le_iff₀ hp]
    nlinarith [Real.pi_pos]
  have hexp : ep p a - 1 = Complex.exp (θ * Complex.I) * (2 * Real.sin θ * Complex.I) := by
    have h1 : ep p a = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]; unfold ep; congr 1; dsimp only [θ]; push_cast; ring
    have h2 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsin : Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I)) = 2 * Real.sin θ * Complex.I := by
      rw [Complex.exp_mul_I, show -(θ * Complex.I) = (-θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      rw [Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [h1, ← h2, ← mul_sub, hsin]
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)]

private lemma fourierSgn_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    fourierSgn p 0 = 0 := by
  unfold fourierSgn
  simp only [zero_mul, ep_zero, mul_one]
  have hsym : ∑ x : ZMod p, (sgnZ p x : ℂ) = ∑ x : ZMod p, -(sgnZ p x : ℂ) := by
    refine Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => (sgnZ p x : ℂ)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    change (sgnZ p (-x) : ℂ) = _
    rw [sgnZ_neg hp2, Complex.ofReal_neg]
  rw [Finset.sum_neg_distrib] at hsym
  have h2 : (2 : ℂ) * ∑ x : ZMod p, (sgnZ p x : ℂ) = 0 := by linear_combination hsym
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma fourierSmooth_eq {p : ℕ} [NeZero p] (D : ℕ) (a : ZMod p) :
    fourierSmooth p D a = fourierSgn p a * (fourierBox p D a) ^ 2 := by
  unfold fourierSmooth smoothSgn fourierSgn fourierBox
  set I := Finset.Icc (-(D : ℤ)) (D : ℤ)
  have hcast : ∀ x : ZMod p,
      ((((2 * (D : ℝ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I, sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p)) : ℝ) : ℂ) =
      ((2 * (D : ℂ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I, (sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p)) : ℂ) := by
    intro x; push_cast; rfl
  simp_rw [hcast, mul_assoc, ← Finset.mul_sum]
  conv_lhs => arg 2; arg 2; ext x; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; arg 2; ext j1
    arg 2; ext x; rw [Finset.sum_mul]
  conv_lhs => arg 2; arg 2; ext j1; rw [Finset.sum_comm]
  have hinner (j1 j2 : ℤ) :
      ∑ x : ZMod p, (sgnZ p (x - (j1 : ZMod p) - (j2 : ZMod p)) : ℂ) * ep p (a * x) =
      (∑ y : ZMod p, (sgnZ p y : ℂ) * ep p (a * y)) * ep p (a * (j1 : ZMod p)) * ep p (a * (j2 : ZMod p)) := by
    rw [← Equiv.sum_comp (Equiv.addRight ((j1 : ZMod p) + (j2 : ZMod p)))]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [Equiv.coe_addRight]
    have hy : y + ((j1 : ZMod p) + (j2 : ZMod p)) - (j1 : ZMod p) - (j2 : ZMod p) = y := by ring
    rw [hy, mul_assoc, mul_assoc, ← ep_add, ← ep_add]
    congr 2; ring
  simp_rw [hinner]
  rw [pow_two]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq, mul_inv]
  ring

private lemma fourier_inversion_cubic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (D1 D2 : ℕ) :
    ((∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3) : ℝ) : ℂ) =
    ((p : ℂ) ^ 2)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ b ∈ Finset.univ.erase (0 : ZMod p),
      fourierSmooth p D1 a * fourierSmooth p D2 b * cubicSum p (-a) (-b) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hinv (D : ℕ) (x : ZMod p) :
      (smoothSgn p D x : ℂ) = (p : ℂ)⁻¹ * ∑ a : ZMod p, fourierSmooth p D a * ep p (-(a * x)) := by
    unfold fourierSmooth
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 (y : ZMod p) : ∑ a : ZMod p, (smoothSgn p D y : ℂ) * ep p (a * y) * ep p (-(a * x)) =
        (smoothSgn p D y : ℂ) * (if y - x = 0 then (p : ℂ) else 0) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← ep_add]
      congr 1
      have harg : ∀ a : ZMod p, a * y + -(a * x) = (y - x) * a := fun a => by ring
      simp_rw [harg]
      exact sum_ep_mul (y - x)
    simp_rw [h1, sub_eq_zero]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]; field_simp [hp0]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (mem_univ x) h
  have hf0 (D : ℕ) : fourierSmooth p D 0 = 0 := by
    rw [fourierSmooth_eq, fourierSgn_zero hp2, zero_mul]
  have hinv' (D : ℕ) (x : ZMod p) :
      (smoothSgn p D x : ℂ) = (p : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        fourierSmooth p D a * ep p (-(a * x)) := by
    rw [hinv, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), hf0, zero_mul, zero_add]
  push_cast
  simp_rw [hinv' D1, hinv' D2]
  have hterm (k : ZMod p) :
      ((p : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase 0, fourierSmooth p D1 a * ep p (-(a * k))) *
      ((p : ℂ)⁻¹ * ∑ b ∈ Finset.univ.erase 0, fourierSmooth p D2 b * ep p (-(b * k ^ 3))) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a ∈ Finset.univ.erase 0, ∑ b ∈ Finset.univ.erase 0,
        fourierSmooth p D1 a * fourierSmooth p D2 b * ep p ((-a) * k + (-b) * k ^ 3) := by
    have hpp : (p : ℂ)⁻¹ * (p : ℂ)⁻¹ = ((p : ℂ) ^ 2)⁻¹ := by ring
    rw [show ∀ u v w z : ℂ, (u * v) * (w * z) = (u * w) * (v * z) by intros; ring, hpp]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq : ep p (-(a * k)) * ep p (-(b * k ^ 3)) = ep p ((-a) * k + (-b) * k ^ 3) := by
      rw [← ep_add]; congr 1; ring
    calc fourierSmooth p D1 a * ep p (-(a * k)) * (fourierSmooth p D2 b * ep p (-(b * k ^ 3)))
        = fourierSmooth p D1 a * fourierSmooth p D2 b * (ep p (-(a * k)) * ep p (-(b * k ^ 3))) := by ring
      _ = _ := by rw [heq]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  rfl

private lemma parseval_fourierBox {p : ℕ} [Fact p.Prime] {D : ℕ} (hDp : 2 * D + 1 ≤ p) :
    ∑ a : ZMod p, ‖fourierBox p D a‖ ^ 2 = (p : ℝ) / (2 * (D : ℝ) + 1) := by
  let I := Finset.Icc (-(D : ℤ)) (D : ℤ)
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  have hW_C : (2 * (D : ℂ) + 1) ≠ 0 := by exact_mod_cast hW.ne'
  have hcard : I.card = 2 * D + 1 := by simp only [I, Int.card_Icc]; omega
  have hC : (∑ a : ZMod p, (‖fourierBox p D a‖ ^ 2 : ℂ)) = (p : ℂ) / (2 * (D : ℂ) + 1) := by
    have hsq (a : ZMod p) : (‖fourierBox p D a‖ ^ 2 : ℂ) =
        ((2 * (D : ℂ) + 1) ^ 2)⁻¹ * ∑ j1 ∈ I, ∑ j2 ∈ I, ep p (a * ((j1 - j2 : ℤ) : ZMod p)) := by
      have h1 : (‖fourierBox p D a‖ ^ 2 : ℂ) = fourierBox p D a * starRingEnd ℂ (fourierBox p D a) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [h1]
      unfold fourierBox
      rw [map_mul, map_inv₀, map_sum]
      have hWstar : starRingEnd ℂ (2 * (D : ℂ) + 1) = 2 * (D : ℂ) + 1 := by
        rw [map_add, map_mul, map_one, map_ofNat, Complex.conj_natCast]
      rw [hWstar]
      have hconj : ∀ j ∈ I, starRingEnd ℂ (ep p (a * (j : ZMod p))) = ep p (-(a * (j : ZMod p))) :=
        fun j _ => (ep_neg _).symm
      rw [Finset.sum_congr rfl hconj]
      have hinv2 : (2 * (D : ℂ) + 1)⁻¹ * (2 * (D : ℂ) + 1)⁻¹ = ((2 * (D : ℂ) + 1) ^ 2)⁻¹ := by
        rw [sq, mul_inv]
      calc (2 * (D : ℂ) + 1)⁻¹ * (∑ j1 ∈ I, ep p (a * (j1 : ZMod p))) *
            ((2 * (D : ℂ) + 1)⁻¹ * ∑ j2 ∈ I, ep p (-(a * (j2 : ZMod p))))
          = ((2 * (D : ℂ) + 1) ^ 2)⁻¹ *
            ((∑ j1 ∈ I, ep p (a * (j1 : ZMod p))) * (∑ j2 ∈ I, ep p (-(a * (j2 : ZMod p))))) := by
            rw [← hinv2]; ring
        _ = _ := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j2 _ => ?_
            rw [← ep_add]; congr 1; push_cast; ring
    simp_rw [hsq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext j1; rw [Finset.sum_comm]
    have hinner (j1 j2 : ℤ) (h1 : j1 ∈ I) (h2 : j2 ∈ I) :
        ∑ a : ZMod p, ep p (a * ((j1 - j2 : ℤ) : ZMod p)) = if j1 = j2 then (p : ℂ) else 0 := by
      have harg : ∀ a : ZMod p, a * ((j1 - j2 : ℤ) : ZMod p) = ((j1 - j2 : ℤ) : ZMod p) * a := fun a => mul_comm _ _
      simp_rw [harg, sum_ep_mul]
      have hiff : ((j1 - j2 : ℤ) : ZMod p) = 0 ↔ j1 = j2 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [I, mem_Icc] at h1 h2
        have hDpZ : 2 * (D : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast hDp
        constructor
        · rintro ⟨k, hk⟩
          have hlt : |j1 - j2| < (p : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          have hk0 : k = 0 := by
            by_contra hne
            have : (p : ℤ) ≤ |(p : ℤ) * k| := by
              rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ p)]
              have : 1 ≤ |k| := Int.one_le_abs hne
              nlinarith
            rw [← hk] at this; omega
          rw [hk0, mul_zero] at hk
          omega
        · rintro rfl; simp
      simp only [hiff]
    have hsum2 : ∑ j1 ∈ I, ∑ j2 ∈ I, ∑ a : ZMod p, ep p (a * ((j1 - j2 : ℤ) : ZMod p)) =
        (2 * (D : ℂ) + 1) * (p : ℂ) := by
      have h1 : ∀ j1 ∈ I, ∑ j2 ∈ I, ∑ a : ZMod p, ep p (a * ((j1 - j2 : ℤ) : ZMod p)) = (p : ℂ) := by
        intro j1 hj1
        rw [Finset.sum_congr rfl fun j2 hj2 => hinner j1 j2 hj1 hj2]
        simp [hj1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; ring
    rw [hsum2]
    field_simp [hW_C]
  have hR : ((∑ a : ZMod p, ‖fourierBox p D a‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) / (2 * (D : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; exact hC
  exact Complex.ofReal_injective hR

-- === Section 3D: Pointwise norm bounds on fourierSgn and fourierBox ===

private lemma norm_fourierSgn_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖fourierSgn p (-a)‖ = ‖fourierSgn p a‖ := by
  have h : fourierSgn p (-a) = starRingEnd ℂ (fourierSgn p a) := by
    unfold fourierSgn
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← ep_neg]
    congr 2; ring
  rw [h, Complex.norm_conj]

private lemma norm_fourierBox_neg {p : ℕ} [NeZero p] (D : ℕ) (a : ZMod p) :
    ‖fourierBox p D (-a)‖ = ‖fourierBox p D a‖ := by
  have h : fourierBox p D (-a) = starRingEnd ℂ (fourierBox p D a) := by
    unfold fourierBox
    rw [map_mul, map_inv₀, map_sum]
    have hW : starRingEnd ℂ (2 * (D : ℂ) + 1) = 2 * (D : ℂ) + 1 := by
      rw [map_add, map_mul, map_one, map_ofNat, Complex.conj_natCast]
    rw [hW]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ep_neg]; congr 2; ring
  rw [h, Complex.norm_conj]

private lemma norm_fourierBox_le_one {p : ℕ} (D : ℕ) (a : ZMod p) :
    ‖fourierBox p D a‖ ≤ 1 := by
  unfold fourierBox
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  have hcard : (Finset.Icc (-(D : ℤ)) (D : ℤ)).card = 2 * D + 1 := by
    rw [Int.card_Icc]; omega
  rw [norm_mul, norm_inv]
  have hWn : ‖(2 * (D : ℂ) + 1)‖ = 2 * (D : ℝ) + 1 := by
    have : (2 * (D : ℂ) + 1) = (((2 * (D : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg hW.le]
  rw [hWn]
  calc (2 * (D : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ep p (a * (j : ZMod p))‖
      ≤ (2 * (D : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ‖ep p (a * (j : ZMod p))‖ := by
        gcongr; exact norm_sum_le _ _
    _ = 1 := by
        simp only [norm_ep, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        push_cast; field_simp [hW.ne']

private lemma norm_fourierBox_le_sin {p : ℕ} [NeZero p] (D : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    ‖fourierBox p D a‖ ≤
    |Real.sin ((2 * (D : ℝ) + 1) * (Real.pi * (a.val : ℝ) / (p : ℝ)))| /
      ((2 * (D : ℝ) + 1) * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ))) := by
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ0 : 0 < θ := by
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    positivity
  have hθpi : θ < Real.pi := by
    have hlt : (a.val : ℝ) < (p : ℝ) := by exact_mod_cast ZMod.val_lt a
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    dsimp only [θ]; rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  -- Geometric sum: (ep p a - 1) * ∑_{j=-D}^D ep p (a * j) = ep p (a * (D + 1)) - ep p (a * (-D))
  have hgeom : (ep p a - 1) * ∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ep p (a * (j : ZMod p)) =
      ep p (a * (-(D : ℤ) : ZMod p)) * (ep p (a * ((2 * D + 1 : ℕ) : ZMod p)) - 1) := by
    have hbij : ∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ep p (a * (j : ZMod p)) =
        ep p (a * (-(D : ℤ) : ZMod p)) * ∑ k ∈ Finset.range (2 * D + 1), (ep p a) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (j + (D : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
      · intro x hx y hy h; simp only [mem_Icc] at hx hy; omega
      · intro k hk
        simp only [mem_range] at hk
        refine ⟨(k : ℤ) - (D : ℤ), by simp only [mem_Icc]; omega, by omega⟩
      · intro j hj
        simp only [mem_Icc] at hj
        have hpow : ∀ k : ℕ, (ep p a) ^ k = ep p (a * (k : ZMod p)) := by
          intro k; induction k with
          | zero => simp [ep_zero]
          | succ k ih => rw [pow_succ, ih, ← ep_add]; congr 1; push_cast; ring
        rw [hpow, ← ep_add]
        congr 1
        have hcast : (((j + (D : ℤ)).toNat : ℕ) : ℤ) = j + (D : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        have hcastZ : (((j + (D : ℤ)).toNat : ℕ) : ZMod p) = (j : ZMod p) + (D : ZMod p) := by
          have := congrArg (Int.cast (R := ZMod p)) hcast
          simpa only [Int.cast_natCast, Int.cast_add] using this
        rw [hcastZ]; push_cast; ring
    rw [hbij]
    have hsum : (ep p a - 1) * ∑ k ∈ Finset.range (2 * D + 1), (ep p a) ^ k = (ep p a) ^ (2 * D + 1) - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hpow : (ep p a) ^ (2 * D + 1) = ep p (a * ((2 * D + 1 : ℕ) : ZMod p)) := by
      have hgen : ∀ k : ℕ, (ep p a) ^ k = ep p (a * (k : ZMod p)) := by
        intro k; induction k with
        | zero => simp [ep_zero]
        | succ k ih => rw [pow_succ, ih, ← ep_add]; congr 1; push_cast; ring
      exact hgen (2 * D + 1)
    calc (ep p a - 1) * (ep p (a * (-(D : ℤ) : ZMod p)) * ∑ k ∈ Finset.range (2 * D + 1), (ep p a) ^ k)
        = ep p (a * (-(D : ℤ) : ZMod p)) * ((ep p a - 1) * ∑ k ∈ Finset.range (2 * D + 1), (ep p a) ^ k) := by ring
      _ = ep p (a * (-(D : ℤ) : ZMod p)) * (ep p (a * ((2 * D + 1 : ℕ) : ZMod p)) - 1) := by rw [hsum, hpow]
  have hnum : ‖ep p (a * ((2 * D + 1 : ℕ) : ZMod p)) - 1‖ =
      2 * |Real.sin ((2 * (D : ℝ) + 1) * θ)| := by
    -- Compute via exp(2 * I * W * θ) - 1!
    have hep : ep p (a * ((2 * D + 1 : ℕ) : ZMod p)) =
        Complex.exp (2 * ((2 * (D : ℝ) + 1) * θ) * Complex.I) := by
      have hgen : ∀ k : ℕ, ep p (a * (k : ZMod p)) = Complex.exp (2 * ((k : ℝ) * θ) * Complex.I) := by
        intro k; induction k with
        | zero => simp [ep_zero]
        | succ k ih =>
          have : a * ((k + 1 : ℕ) : ZMod p) = a * (k : ZMod p) + a := by push_cast; ring
          rw [this, ep_add, ih]
          unfold ep
          rw [← Complex.exp_add]
          congr 1; dsimp only [θ]; push_cast; ring
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hgen (2 * D + 1)
    rw [hep]
    let φ : ℝ := (2 * (D : ℝ) + 1) * θ
    have hfac : Complex.exp (2 * (φ : ℂ) * Complex.I) - 1 = Complex.exp ((φ : ℂ) * Complex.I) * (2 * Real.sin φ * Complex.I) := by
      have h1 : Complex.exp (2 * (φ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hsin : Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (-((φ : ℂ) * Complex.I)) = 2 * Real.sin φ * Complex.I := by
        rw [Complex.exp_mul_I, show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]; ring
      rw [h1, ← h2, ← mul_sub, hsin]
    rw [show 2 * ((2 * ((D : ℝ) : ℂ) + 1) * (θ : ℂ)) * Complex.I = 2 * (φ : ℂ) * Complex.I by
      dsimp only [φ]; push_cast; ring]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_geom := congrArg norm hgeom
  rw [norm_mul, norm_mul, norm_ep, one_mul, norm_ep_sub_one, hnum] at hnorm_geom
  unfold fourierBox
  rw [norm_mul, norm_inv]
  have hWn : ‖(2 * (D : ℂ) + 1)‖ = 2 * (D : ℝ) + 1 := by
    have : (2 * (D : ℂ) + 1) = (((2 * (D : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg hW.le]
  rw [hWn]
  have hsum_norm : ‖∑ j ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ep p (a * (j : ZMod p))‖ =
      |Real.sin ((2 * (D : ℝ) + 1) * θ)| / Real.sin θ := by
    rw [eq_div_iff hsin_pos.ne']
    linarith [hnorm_geom]
  rw [hsum_norm]
  exact le_of_eq (by dsimp only [θ]; field_simp [hW.ne', hsin_pos.ne'])

private lemma norm_fourierSgn_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha_pos : 0 < a.val) (ha_half : 2 * a.val < p) :
    (Odd a.val → ‖fourierSgn p a‖ ≤ 2 * (p : ℝ) / (Real.pi * (a.val : ℝ))) ∧
    (Even a.val → ‖fourierSgn p a‖ ≤ 1) := by
  have hodd_p : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  let m : ℕ := (p - 1) / 2
  have h2m1 : 2 * m + 1 = p := by omega
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ0 : 0 < θ := by
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  have hθhalf : θ < Real.pi / 2 := by
    have hlt : 2 * (a.val : ℝ) < (p : ℝ) := by exact_mod_cast ha_half
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    dsimp only [θ]; rw [div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  -- Compute fourierSgn p a = 2 * I * ∑_{k=1}^m sin(2 * k * θ)
  have hval_fs : fourierSgn p a = 2 * Complex.I * (∑ k ∈ Finset.Icc 1 m, Real.sin (2 * (k : ℝ) * θ) : ℝ) := by
    unfold fourierSgn
    let L : Finset (ZMod p) := Finset.univ.filter fun k : ZMod p => 0 < k.val ∧ 2 * k.val < p
    let H : Finset (ZMod p) := Finset.univ.filter fun k : ZMod p => p < 2 * k.val
    have hdisj : Disjoint L H := by
      rw [Finset.disjoint_left]; intro k hL hH
      simp only [L, H, mem_filter, mem_univ, true_and] at hL hH; omega
    have hdisj0 : Disjoint ({0} : Finset (ZMod p)) (L ∪ H) := by
      rw [Finset.disjoint_left]; intro k h0 hLH
      simp only [mem_singleton, mem_union, L, H, mem_filter, mem_univ, true_and] at h0 hLH
      subst h0; simp at hLH
    have huniv : (Finset.univ : Finset (ZMod p)) = {0} ∪ (L ∪ H) := by
      ext k
      simp only [mem_univ, mem_union, mem_singleton, L, H, mem_filter, true_and, true_iff]
      by_cases hk : k = 0
      · exact Or.inl hk
      · right
        have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).mp h)
        by_cases h2 : 2 * k.val < p
        · exact Or.inl ⟨hpos, h2⟩
        · exact Or.inr (by omega)
    rw [huniv, Finset.sum_union hdisj0, Finset.sum_union hdisj]
    have h0 : ∑ x ∈ ({0} : Finset (ZMod p)), (sgnZ p x : ℂ) * ep p (a * x) = 0 := by simp [sgnZ]
    have hH : ∑ x ∈ H, (sgnZ p x : ℂ) * ep p (a * x) = ∑ x ∈ L, -(ep p (-(a * x))) := by
      refine Finset.sum_bij (fun x _ => -x) ?_ (fun _ _ _ _ h => neg_injective h) ?_ ?_
      · intro k hk
        simp only [L, H, mem_filter, mem_univ, true_and] at hk ⊢
        have hne : k ≠ 0 := by intro h0; subst h0; simp at hk
        rw [zmod_neg_val hne]; have := ZMod.val_lt k; omega
      · intro k hk
        simp only [L, mem_filter, mem_univ, true_and] at hk
        have hne : k ≠ 0 := fun h0 => by subst h0; simp at hk
        refine ⟨-k, ?_, neg_neg k⟩
        simp only [H, mem_filter, mem_univ, true_and]
        rw [zmod_neg_val hne]; omega
      · intro k hk
        simp only [H, mem_filter, mem_univ, true_and] at hk
        have hne : k ≠ 0 := fun h0 => by subst h0; simp at hk
        have hk0 : k.val ≠ 0 := fun h => hne ((ZMod.val_eq_zero k).mp h)
        simp only [sgnZ, if_neg hk0, if_neg (show ¬ 2 * k.val < p by omega)]
        rw [show -(a * -k) = a * k by ring]
        push_cast; ring
    have hL : ∑ x ∈ L, (sgnZ p x : ℂ) * ep p (a * x) = ∑ x ∈ L, ep p (a * x) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [L, mem_filter, mem_univ, true_and] at hk
      simp only [sgnZ, if_neg (show k.val ≠ 0 by omega), if_pos hk.2]; simp
    rw [h0, zero_add, hL, hH, ← Finset.sum_add_distrib]
    have hbij : ∑ x ∈ L, (ep p (a * x) + -ep p (-(a * x))) =
        ∑ k ∈ Finset.Icc 1 m, (2 * Complex.I * (Real.sin (2 * (k : ℝ) * θ) : ℂ)) := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => (ZMod.val_injective p) h) ?_ ?_
      · intro x hx; simp only [L, mem_filter, mem_univ, true_and, mem_Icc] at hx ⊢; omega
      · intro k hk
        simp only [mem_Icc] at hk
        refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [L, mem_filter, mem_univ, true_and]
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · intro x hx
        have hep_k : ep p (a * x) = Complex.exp ((2 * (x.val : ℝ) * θ : ℝ) * Complex.I) := by
          have hgen : ∀ k : ℕ, ep p (a * (k : ZMod p)) = Complex.exp ((2 * (k : ℝ) * θ : ℝ) * Complex.I) := by
            intro k; induction k with
            | zero => simp [ep_zero]
            | succ k ih =>
              have : a * ((k + 1 : ℕ) : ZMod p) = a * (k : ZMod p) + a := by push_cast; ring
              rw [this, ep_add, ih]; unfold ep; rw [← Complex.exp_add]
              congr 1; dsimp only [θ]; push_cast; ring
          simpa [ZMod.natCast_zmod_val] using hgen x.val
        have hneg_k : ep p (-(a * x)) = Complex.exp ((-(2 * (x.val : ℝ) * θ) : ℝ) * Complex.I) := by
          rw [ep_neg, hep_k, ← Complex.exp_conj]
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        rw [hep_k, hneg_k, Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
    rw [hbij, ← Finset.mul_sum]
    push_cast; rfl
  -- Telescoping sum: 2 * sin θ * ∑_{k=1}^m sin(2*k*θ) = cos θ - (-1)^(a.val)
  have htele : 2 * Real.sin θ * ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * (k : ℝ) * θ) =
      Real.cos θ - (-1 : ℝ) ^ a.val := by
    have hstep (k : ℕ) : 2 * Real.sin θ * Real.sin (2 * (k : ℝ) * θ) =
        Real.cos ((2 * (k : ℝ) - 1) * θ) - Real.cos ((2 * (k : ℝ) + 1) * θ) := by
      have h1 := Real.cos_sub (2 * (k : ℝ) * θ) θ
      have h2 := Real.cos_add (2 * (k : ℝ) * θ) θ
      have ha : 2 * (k : ℝ) * θ - θ = (2 * (k : ℝ) - 1) * θ := by ring
      have hb : 2 * (k : ℝ) * θ + θ = (2 * (k : ℝ) + 1) * θ := by ring
      rw [ha] at h1; rw [hb] at h2
      linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hstep k]
    have hsum_t : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N,
        (Real.cos ((2 * (k : ℝ) - 1) * θ) - Real.cos ((2 * (k : ℝ) + 1) * θ)) =
        Real.cos θ - Real.cos ((2 * (N : ℝ) + 1) * θ) := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
          ext k; simp only [mem_Icc, mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
        push_cast
        have : (2 * ((N : ℝ) + 1) - 1) * θ = (2 * (N : ℝ) + 1) * θ := by ring
        rw [this]; ring
    rw [hsum_t m]
    have h2m1_R : (2 * (m : ℝ) + 1) * θ = (a.val : ℝ) * Real.pi := by
      have hcast : (2 * (m : ℝ) + 1) = (p : ℝ) := by exact_mod_cast h2m1
      have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [hcast]; dsimp only [θ]; field_simp [hp]
    rw [h2m1_R, Real.cos_nat_mul_pi]
  have hnorm_fs : ‖fourierSgn p a‖ = |Real.cos θ - (-1 : ℝ) ^ a.val| / Real.sin θ := by
    rw [hval_fs, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rw [eq_div_iff hsin_pos.ne']
    have h1 : 2 * |∑ k ∈ Finset.Icc 1 m, Real.sin (2 * (k : ℝ) * θ)| * Real.sin θ =
        |2 * Real.sin θ * ∑ k ∈ Finset.Icc 1 m, Real.sin (2 * (k : ℝ) * θ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin θ)]; ring
    rw [h1, htele]
  rw [hnorm_fs]
  have hhalf_pos : 0 < θ / 2 := by linarith
  have hhalf_lt : θ / 2 < Real.pi / 4 := by linarith
  have hsin_h : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  have hcos_h : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcos_double : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  constructor
  · intro hodd
    rw [hodd.neg_one_pow, sub_neg_eq_add, hcos_double, sub_add_cancel,
      abs_of_nonneg (by positivity), hsin_double]
    have hsimp : 2 * Real.cos (θ / 2) ^ 2 / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
        Real.cos (θ / 2) / Real.sin (θ / 2) := by
      field_simp [hsin_h.ne', hcos_h.ne']
    rw [hsimp]
    have hmc := mul_cos_le_sin hhalf_pos.le (by linarith [Real.pi_pos])
    rw [div_le_iff₀ hsin_h]
    have hinv_θ : 2 * (p : ℝ) / (Real.pi * (a.val : ℝ)) = (θ / 2)⁻¹ := by
      dsimp only [θ]; field_simp [Real.pi_ne_zero, (show (a.val : ℝ) ≠ 0 by exact_mod_cast ha_pos.ne')]
    rw [hinv_θ, inv_mul_eq_div, le_div_iff₀ hhalf_pos, mul_comm]
    exact hmc
  · intro heven
    rw [heven.neg_one_pow]
    have h1mc : Real.cos θ - 1 = -(2 * Real.sin (θ / 2) ^ 2) := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      linarith [hcos_double]
    rw [h1mc, abs_neg, abs_of_nonneg (by positivity), hsin_double]
    have hsimp : 2 * Real.sin (θ / 2) ^ 2 / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
        Real.sin (θ / 2) / Real.cos (θ / 2) := by
      field_simp [hsin_h.ne', hcos_h.ne']
    rw [hsimp, div_le_one hcos_h]
    rw [← Real.cos_pi_div_two_sub (θ / 2)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hhalf_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith)

-- === Section 3E: Finite telescoping tail bound & concrete numerical bounds for p >= 12000 ===

private lemma sum_inv_odd_cube_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / (((K + 2 + 2 * j : ℕ) : ℝ) ^ 3) ≤
    1 / (4 * (K : ℝ) ^ 2) := by
  have htele (j : ℕ) :
      (1 : ℝ) / (((K + 2 + 2 * j : ℕ) : ℝ) ^ 3) ≤
      (1 / (4 * ((K + 2 * j : ℕ) : ℝ) ^ 2) - 1 / (4 * ((K + 2 + 2 * j : ℕ) : ℝ) ^ 2)) := by
    set u : ℝ := ((K + 2 * j : ℕ) : ℝ)
    have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast (show 1 ≤ K + 2 * j by omega)
    have hu2 : ((K + 2 + 2 * j : ℕ) : ℝ) = u + 2 := by dsimp [u]; push_cast; ring
    rw [hu2]
    have hpos1 : 0 < u ^ 2 := by positivity
    have hpos2 : 0 < (u + 2) ^ 2 := by positivity
    have hpos3 : 0 < (u + 2) ^ 3 := by positivity
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hpos3 (by positivity)]
    nlinarith
  have hsum : ∑ j ∈ Finset.range N,
      (1 / (4 * ((K + 2 * j : ℕ) : ℝ) ^ 2) - 1 / (4 * ((K + 2 + 2 * j : ℕ) : ℝ) ^ 2)) =
      1 / (4 * (K : ℝ) ^ 2) - 1 / (4 * ((K + 2 * N : ℕ) : ℝ) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have : K + 2 + 2 * N = K + 2 * (N + 1) := by omega
      rw [this]; ring
  calc ∑ j ∈ Finset.range N, (1 : ℝ) / (((K + 2 + 2 * j : ℕ) : ℝ) ^ 3)
      ≤ ∑ j ∈ Finset.range N,
          (1 / (4 * ((K + 2 * j : ℕ) : ℝ) ^ 2) - 1 / (4 * ((K + 2 + 2 * j : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun j _ => htele j
    _ = 1 / (4 * (K : ℝ) ^ 2) - 1 / (4 * ((K + 2 * N : ℕ) : ℝ) ^ 2) := hsum
    _ ≤ 1 / (4 * (K : ℝ) ^ 2) := by
        have : 0 ≤ 1 / (4 * ((K + 2 * N : ℕ) : ℝ) ^ 2) := by positivity
        linarith

private lemma odd_term_ub1 {p D : ℕ} [Fact p.Prime] {a : ZMod p}
    (hp : 12000 ≤ p) {alpha : ℝ} (hα : 0 < alpha)
    (hWlo : alpha * (p : ℝ) ≤ 2 * (D : ℝ) + 1)
    (hWhi : 2 * (D : ℝ) + 1 ≤ alpha * (p : ℝ) + 3)
    (ha_pos : 0 < a.val) (ha_le : a.val ≤ 21)
    (hxmax : (31416 / 10000 : ℝ) * (alpha + 3 / 12000) * (a.val : ℝ) ≤ 3 / 2) :
    ‖fourierBox p D a‖ ≤
    (1 - ((314159 / 100000 : ℝ) * alpha * (a.val : ℝ)) ^ 2 / 8) * (10000 / 9999 : ℝ) := by
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpR : (12000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha_pos
  have haR_le : (a.val : ℝ) ≤ 21 := by exact_mod_cast ha_le
  have hne : a ≠ 0 := fun h => by rw [h, ZMod.val_zero] at ha_pos; omega
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ0 : 0 < θ := by positivity
  have hθ_ub : θ ≤ 6 / 1000 := by
    dsimp only [θ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]; nlinarith
  have hsin_θ_lb : θ * (9999 / 10000 : ℝ) ≤ Real.sin θ := by
    have h1 := sub_cube_div_six_le_sin hθ0.le
    have h2 : θ ^ 2 / 6 ≤ 1 / 10000 := by nlinarith
    nlinarith
  let x : ℝ := (2 * (D : ℝ) + 1) * θ
  have hx0 : 0 ≤ x := by positivity
  have hx_lb : (314159 / 100000 : ℝ) * alpha * (a.val : ℝ) ≤ x := by
    dsimp only [x, θ]
    have h1 : alpha * (p : ℝ) * (Real.pi * (a.val : ℝ) / (p : ℝ)) = Real.pi * alpha * (a.val : ℝ) := by
      field_simp [(by positivity : (p : ℝ) ≠ 0)]
    have h2 : alpha * (p : ℝ) * (Real.pi * (a.val : ℝ) / (p : ℝ)) ≤ (2 * (D : ℝ) + 1) * (Real.pi * (a.val : ℝ) / (p : ℝ)) := by
      gcongr
    nlinarith
  have hx_ub : x ≤ 3 / 2 := by
    dsimp only [x, θ]
    have hWp : (2 * (D : ℝ) + 1) / (p : ℝ) ≤ alpha + 3 / 12000 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
      have : 3 / 12000 * (p : ℝ) ≥ 3 := by nlinarith
      linarith
    have h1 : (2 * (D : ℝ) + 1) * (Real.pi * (a.val : ℝ) / (p : ℝ)) =
        Real.pi * ((2 * (D : ℝ) + 1) / (p : ℝ)) * (a.val : ℝ) := by ring
    rw [h1]
    have h2 : Real.pi * ((2 * (D : ℝ) + 1) / (p : ℝ)) * (a.val : ℝ) ≤
        (31416 / 10000 : ℝ) * (alpha + 3 / 12000) * (a.val : ℝ) := by
      have hpos : 0 ≤ (2 * (D : ℝ) + 1) / (p : ℝ) := by positivity
      have h3 : Real.pi * ((2 * (D : ℝ) + 1) / (p : ℝ)) ≤ (31416 / 10000 : ℝ) * (alpha + 3 / 12000) := by
        nlinarith
      nlinarith
    linarith
  have hsin_x_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hsin_x_ub : Real.sin x ≤ x * (1 - x ^ 2 / 8) := sin_le_mul_one_sub_sq_div_eight hx0 hx_ub
  have hsq_mono : 1 - x ^ 2 / 8 ≤ 1 - ((314159 / 100000 : ℝ) * alpha * (a.val : ℝ)) ^ 2 / 8 := by
    have hmin_nn : 0 ≤ (314159 / 100000 : ℝ) * alpha * (a.val : ℝ) := by positivity
    nlinarith
  have hsin_θ_pos : 0 < Real.sin θ := by linarith [mul_pos hθ0 (by norm_num : (0 : ℝ) < 9999 / 10000)]
  have h1mx : 0 ≤ 1 - x ^ 2 / 8 := by nlinarith
  calc ‖fourierBox p D a‖
      ≤ |Real.sin x| / ((2 * (D : ℝ) + 1) * Real.sin θ) := norm_fourierBox_le_sin D hne
    _ = Real.sin x / ((2 * (D : ℝ) + 1) * Real.sin θ) := by rw [abs_of_nonneg hsin_x_nn]
    _ ≤ (x * (1 - x ^ 2 / 8)) / ((2 * (D : ℝ) + 1) * (θ * (9999 / 10000))) := by
        apply div_le_div₀ (mul_nonneg hx0 h1mx) hsin_x_ub (by positivity)
        gcongr
    _ = (1 - x ^ 2 / 8) * (10000 / 9999) := by
        dsimp only [x]; field_simp [hW.ne', hθ0.ne']
    _ ≤ (1 - ((314159 / 100000 : ℝ) * alpha * (a.val : ℝ)) ^ 2 / 8) * (10000 / 9999) := by
        gcongr

private lemma odd_term_ub2 {p D : ℕ} [Fact p.Prime] {a : ZMod p}
    {alpha : ℝ} (hα : 0 < alpha)
    (hWlo : alpha * (p : ℝ) ≤ 2 * (D : ℝ) + 1)
    (ha_pos : 0 < a.val) (ha_12 : 12 * a.val ≤ p) :
    ‖fourierBox p D a‖ ≤ 10 / (31 * alpha * (a.val : ℝ)) := by
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hne : a ≠ 0 := fun h => by rw [h, ZMod.val_zero] at ha_pos; omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ha_R : (0 : ℝ) < a.val := Nat.cast_pos.mpr ha_pos
  have hW : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ0 : 0 < θ := by positivity
  have hθ_le : θ ≤ 31416 / 120000 := by
    have h12 : 12 * (a.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast ha_12
    dsimp only [θ]; rw [div_le_iff₀ hp_pos]; nlinarith
  have hsin_lb : (31 / 10 : ℝ) * ((a.val : ℝ) / (p : ℝ)) ≤ Real.sin θ := by
    have h1 := sub_cube_div_six_le_sin hθ0.le
    have h2 : θ ^ 2 / 6 ≤ 12 / 1000 := by nlinarith
    have h3 : θ * (988 / 1000 : ℝ) ≤ Real.sin θ := by nlinarith
    have h4 : (31 / 10 : ℝ) * ((a.val : ℝ) / (p : ℝ)) ≤ θ * (988 / 1000 : ℝ) := by
      dsimp only [θ]
      have : (31 / 10 : ℝ) ≤ Real.pi * (988 / 1000 : ℝ) := by nlinarith
      have hdiv : 0 ≤ (a.val : ℝ) / (p : ℝ) := by positivity
      calc (31 / 10 : ℝ) * ((a.val : ℝ) / (p : ℝ))
          ≤ (Real.pi * (988 / 1000 : ℝ)) * ((a.val : ℝ) / (p : ℝ)) := by gcongr
        _ = Real.pi * (a.val : ℝ) / (p : ℝ) * (988 / 1000 : ℝ) := by ring
    linarith
  have hsin_pos : 0 < Real.sin θ := by linarith [show 0 < (31 / 10 : ℝ) * ((a.val : ℝ) / (p : ℝ)) by positivity]
  calc ‖fourierBox p D a‖
      ≤ |Real.sin ((2 * (D : ℝ) + 1) * θ)| / ((2 * (D : ℝ) + 1) * Real.sin θ) :=
        norm_fourierBox_le_sin D hne
    _ ≤ 1 / ((2 * (D : ℝ) + 1) * Real.sin θ) := by
        gcongr; exact Real.abs_sin_le_one _
    _ ≤ 1 / ((alpha * (p : ℝ)) * ((31 / 10 : ℝ) * ((a.val : ℝ) / (p : ℝ)))) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact mul_le_mul hWlo hsin_lb (by positivity) hW.le
    _ = 10 / (31 * alpha * (a.val : ℝ)) := by
        field_simp [hp_pos.ne', hα.ne', ha_R.ne']

private lemma fourier_L1_bound {p : ℕ} [Fact p.Prime] (hp : 12000 ≤ p) :
    let D2 := p / 40 + 1
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D2 a‖ ≤ (9 / 4 : ℝ) * (p : ℝ) := by
  intro D2
  have hp2 : p ≠ 2 := by omega
  have hodd_p : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hpR : (12000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hWlo : (1 / 20 : ℝ) * (p : ℝ) ≤ 2 * (D2 : ℝ) + 1 := by
    have : p ≤ 20 * (2 * D2 + 1) := by dsimp only [D2]; omega
    have hR : (p : ℝ) ≤ 20 * (2 * (D2 : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hWhi : 2 * (D2 : ℝ) + 1 ≤ (1 / 20 : ℝ) * (p : ℝ) + 3 := by
    have : 20 * (2 * D2 + 1) ≤ p + 60 := by dsimp only [D2]; omega
    have hR : 20 * (2 * (D2 : ℝ) + 1) ≤ (p : ℝ) + 60 := by exact_mod_cast this
    linarith
  have hDp : 2 * D2 + 1 ≤ p := by dsimp only [D2]; omega
  -- Split univ.erase 0 into Low = {a | 1 <= a.val < p/2} and its negative -Low
  let Half : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => 0 < a.val ∧ 2 * a.val < p
  have hsym_tot : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D2 a‖ =
      2 * ∑ a ∈ Half, ‖fourierSmooth p D2 a‖ := by
    let Hi : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => p < 2 * a.val
    have hdisj : Disjoint Half Hi := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Half, Hi, mem_filter, mem_univ, true_and] at h1 h2; omega
    have heq : Finset.univ.erase (0 : ZMod p) = Half ∪ Hi := by
      ext a; simp only [mem_erase, mem_univ, and_true, mem_union, Half, Hi, mem_filter, true_and]
      constructor
      · intro hne
        have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => hne ((ZMod.val_eq_zero a).mp h)
        by_cases h2 : 2 * a.val < p
        · exact Or.inl ⟨hpos, h2⟩
        · exact Or.inr (by omega)
      · rintro (⟨hpos, _⟩ | hhi) h0
        · subst h0; simp at hpos
        · subst h0; simp at hhi
    have hHi : ∑ a ∈ Hi, ‖fourierSmooth p D2 a‖ = ∑ a ∈ Half, ‖fourierSmooth p D2 a‖ := by
      refine Finset.sum_bij (fun a _ => -a) ?_ (fun _ _ _ _ h => neg_injective h) ?_ ?_
      · intro a ha; simp only [Half, Hi, mem_filter, mem_univ, true_and] at ha ⊢
        have hne : a ≠ 0 := fun h0 => by subst h0; simp at ha
        rw [zmod_neg_val hne]; have := ZMod.val_lt a; omega
      · intro a ha; simp only [Half, mem_filter, mem_univ, true_and] at ha
        have hne : a ≠ 0 := fun h0 => by subst h0; simp at ha
        refine ⟨-a, ?_, neg_neg a⟩
        simp only [Hi, mem_filter, mem_univ, true_and]
        rw [zmod_neg_val hne]; omega
      · intro a _
        simp only [fourierSmooth_eq, norm_mul, norm_pow, norm_fourierSgn_neg, norm_fourierBox_neg]
    rw [heq, Finset.sum_union hdisj, hHi]; ring
  rw [hsym_tot]
  -- Partition Half into: LowOdd (odd, a.val <= 13), TailOdd (odd, 13 < a.val, 12*a.val <= p), Rest
  let LowOdd := Half.filter fun a : ZMod p => Odd a.val ∧ a.val ≤ 13
  let TailOdd := Half.filter fun a : ZMod p => Odd a.val ∧ 13 < a.val ∧ 12 * a.val ≤ p
  let Rest := Half.filter fun a : ZMod p => ¬ (Odd a.val ∧ 12 * a.val ≤ p)
  have hpart : ∑ a ∈ Half, ‖fourierSmooth p D2 a‖ =
      (∑ a ∈ LowOdd, ‖fourierSmooth p D2 a‖) + (∑ a ∈ TailOdd, ‖fourierSmooth p D2 a‖) +
      (∑ a ∈ Rest, ‖fourierSmooth p D2 a‖) := by
    have hd1 : Disjoint LowOdd TailOdd := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [LowOdd, TailOdd, mem_filter] at h1 h2; omega
    have hd2 : Disjoint (LowOdd ∪ TailOdd) Rest := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [LowOdd, TailOdd, Rest, mem_union, mem_filter] at h1 h2
      rcases h1 with ⟨_, ho, hle⟩ | ⟨_, ho, _, h12⟩
      · exact h2.2 ⟨ho, by omega⟩
      · exact h2.2 ⟨ho, h12⟩
    have hun : Half = LowOdd ∪ TailOdd ∪ Rest := by
      ext a; simp only [LowOdd, TailOdd, Rest, mem_union, mem_filter]
      constructor
      · intro ha
        by_cases h : Odd a.val ∧ 12 * a.val ≤ p
        · by_cases h13 : a.val ≤ 13
          · exact Or.inl (Or.inl ⟨ha, h.1, h13⟩)
          · exact Or.inl (Or.inr ⟨ha, h.1, by omega, h.2⟩)
        · exact Or.inr ⟨ha, h⟩
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    conv_lhs => rw [hun]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpart]
  -- Bound 1: LowOdd (7 explicit terms a = 1, 3, 5, 7, 9, 11, 13)
  have hLow_val : ∀ k : ℕ, Odd k → k ≤ 13 →
      ‖fourierSmooth p D2 (k : ZMod p)‖ ≤
      (2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (k : ℝ))) *
      (if k ≤ 7 then ((1 - ((314159 / 100000 : ℝ) * (1 / 20) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
       else (10 / (31 * (1 / 20 : ℝ) * (k : ℝ))) ^ 2) := by
    intro k hodd hk13
    have hkp : k < p := by omega
    have hval : ((k : ZMod p)).val = k := ZMod.val_natCast_of_lt hkp
    have hk_pos : 0 < k := by rcases hodd with ⟨m, rfl⟩; omega
    have hfs : ‖fourierSgn p (k : ZMod p)‖ ≤ 2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (k : ℝ)) := by
      have h1 := (norm_fourierSgn_half hp2 (a := (k : ZMod p)) (by omega) (by omega)).1 (by rwa [hval])
      rw [hval] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
    rw [fourierSmooth_eq, norm_mul, norm_pow]
    have hbox : ‖fourierBox p D2 (k : ZMod p)‖ ≤
        if k ≤ 7 then (1 - ((314159 / 100000 : ℝ) * (1 / 20) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)
        else 10 / (31 * (1 / 20 : ℝ) * (k : ℝ)) := by
      split_ifs with h7
      · have hxmax : (31416 / 10000 : ℝ) * ((1 / 20 : ℝ) + 3 / 12000) * (k : ℝ) ≤ 3 / 2 := by
          have : (k : ℝ) ≤ 7 := by exact_mod_cast h7
          nlinarith
        have h := odd_term_ub1 hp (by norm_num : (0 : ℝ) < 1 / 20) hWlo hWhi (a := (k : ZMod p))
          (by omega) (by omega) (by rwa [hval])
        rwa [hval] at h
      · have h := odd_term_ub2 (by norm_num : (0 : ℝ) < 1 / 20) hWlo (a := (k : ZMod p))
          (by omega) (by omega)
        rwa [hval] at h
    have hbox_sq : ‖fourierBox p D2 (k : ZMod p)‖ ^ 2 ≤
        if k ≤ 7 then ((1 - ((314159 / 100000 : ℝ) * (1 / 20) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
        else (10 / (31 * (1 / 20 : ℝ) * (k : ℝ))) ^ 2 := by
      split_ifs with h7
      · rw [if_pos h7] at hbox; exact pow_le_pow_left₀ (norm_nonneg _) hbox 2
      · rw [if_neg h7] at hbox; exact pow_le_pow_left₀ (norm_nonneg _) hbox 2
    exact mul_le_mul hfs hbox_sq (sq_nonneg _) (by positivity)
  have hLow_bound : ∑ a ∈ LowOdd, ‖fourierSmooth p D2 a‖ ≤ (1076 / 1000 : ℝ) * (p : ℝ) := by
    let S7 : Finset ℕ := {1, 3, 5, 7, 9, 11, 13}
    have heq : ∑ a ∈ LowOdd, ‖fourierSmooth p D2 a‖ = ∑ k ∈ S7, ‖fourierSmooth p D2 (k : ZMod p)‖ := by
      refine Finset.sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => (ZMod.val_injective p) h) ?_ ?_
      · intro a ha
        simp only [LowOdd, Half, mem_filter, mem_univ, true_and] at ha
        rcases ha.2.1 with ⟨j, hj⟩
        have : j ≤ 6 := by omega
        simp only [S7, mem_insert, mem_singleton]; omega
      · intro k hk
        simp only [S7, mem_insert, mem_singleton] at hk
        refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [LowOdd, Half, mem_filter, mem_univ, true_and]
        rw [ZMod.val_natCast_of_lt (by omega)]
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨⟨by omega, by omega⟩, by decide, by omega⟩
      · intro a _; simp
    rw [heq]
    have h1 := hLow_val 1 (by decide) (by omega)
    have h3 := hLow_val 3 (by decide) (by omega)
    have h5 := hLow_val 5 (by decide) (by omega)
    have h7 := hLow_val 7 (by decide) (by omega)
    have h9 := hLow_val 9 (by decide) (by omega)
    have h11 := hLow_val 11 (by decide) (by omega)
    have h13 := hLow_val 13 (by decide) (by omega)
    simp only [S7, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num at h1 h3 h5 h7 h9 h11 h13
    linarith
  -- Bound 2: TailOdd (odd a with 13 < a.val and 12 * a.val <= p)
  have hTail_bound : ∑ a ∈ TailOdd, ‖fourierSmooth p D2 a‖ ≤ (4 / 100 : ℝ) * (p : ℝ) := by
    have hterm : ∀ a ∈ TailOdd, ‖fourierSmooth p D2 a‖ ≤
        (2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (a.val : ℝ))) * (10 / (31 * (1 / 20 : ℝ) * (a.val : ℝ))) ^ 2 := by
      intro a ha
      simp only [TailOdd, Half, mem_filter, mem_univ, true_and] at ha
      have ha_pos : (0 : ℝ) < a.val := Nat.cast_pos.mpr ha.1.1
      have hfs : ‖fourierSgn p a‖ ≤ 2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (a.val : ℝ)) :=
        ((norm_fourierSgn_half hp2 ha.1.1 ha.1.2).1 ha.2.1).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      have hbox := odd_term_ub2 (by norm_num : (0 : ℝ) < 1 / 20) hWlo ha.1.1 ha.2.2.2
      rw [fourierSmooth_eq, norm_mul, norm_pow]
      exact mul_le_mul hfs (pow_le_pow_left₀ (norm_nonneg _) hbox 2) (sq_nonneg _) (by positivity)
    have hsimp (a : ZMod p) (ha : 0 < a.val) :
        (2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (a.val : ℝ))) * (10 / (31 * (1 / 20 : ℝ) * (a.val : ℝ))) ^ 2 =
        (8000000000 / 301906799 : ℝ) * (p : ℝ) * (1 / ((a.val : ℝ) ^ 3)) := by
      have ha_pos : (a.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      field_simp [ha_pos]
      ring
    have hsub : ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3) ≤
        ∑ j ∈ Finset.range p, (1 : ℝ) / (((13 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
      have hinj : ∀ a ∈ TailOdd, (a.val - 15) / 2 ∈ Finset.range p ∧
          13 + 2 + 2 * ((a.val - 15) / 2) = a.val := by
        intro a ha
        simp only [TailOdd, Half, mem_filter, mem_univ, true_and] at ha
        rcases ha.2.1 with ⟨k, hk⟩
        have hlt := ZMod.val_lt a
        refine ⟨mem_range.mpr (by omega), by omega⟩
      calc ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3)
          = ∑ j ∈ TailOdd.image (fun a : ZMod p => (a.val - 15) / 2),
              (1 : ℝ) / (((13 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
            symm
            refine Finset.sum_bij (fun j hj => ((13 + 2 + 2 * j : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
            · intro j hj
              obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]; exact ha
            · intro j1 hj1 j2 hj2 h
              obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hj1
              obtain ⟨a2, ha2, rfl⟩ := mem_image.mp hj2
              rw [(hinj a1 ha1).2, (hinj a2 ha2).2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
              rw [h]
            · intro a ha
              refine ⟨(a.val - 15) / 2, mem_image_of_mem _ ha, ?_⟩
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]
            · intro j hj
              obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]
        _ ≤ ∑ j ∈ Finset.range p, (1 : ℝ) / (((13 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
            exact (hinj a ha).1
    calc ∑ a ∈ TailOdd, ‖fourierSmooth p D2 a‖
        ≤ ∑ a ∈ TailOdd, ((8000000000 / 301906799 : ℝ) * (p : ℝ) * (1 / ((a.val : ℝ) ^ 3))) :=
          Finset.sum_le_sum fun a ha => by
            have ha_pos : 0 < a.val := by simp only [TailOdd, Half, mem_filter] at ha; exact ha.1.2.1
            rw [← hsimp a ha_pos]; exact hterm a ha
      _ = (8000000000 / 301906799 : ℝ) * (p : ℝ) * ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3) := by
          rw [← Finset.mul_sum]
      _ ≤ (8000000000 / 301906799 : ℝ) * (p : ℝ) * (1 / (4 * (13 : ℝ) ^ 2)) := by
          gcongr; exact hsub.trans (sum_inv_odd_cube_le 13 p (by omega))
      _ ≤ (4 / 100 : ℝ) * (p : ℝ) := by nlinarith
  -- Bound 3: Rest (‖fourierSgn p a‖ ≤ 8, bounded by Parseval)
  have hRest_bound : ∑ a ∈ Rest, ‖fourierSmooth p D2 a‖ ≤ (7 / 1000 : ℝ) * (p : ℝ) := by
    have hfs8 : ∀ a ∈ Rest, ‖fourierSgn p a‖ ≤ 8 := by
      intro a ha
      simp only [Rest, Half, mem_filter, mem_univ, true_and] at ha
      by_cases ho : Odd a.val
      · have hgt : p < 12 * a.val := by
          by_contra hle; exact ha.2 ⟨ho, Nat.le_of_not_lt hle⟩
        have h1 := (norm_fourierSgn_half hp2 ha.1.1 ha.1.2).1 ho
        have h12 : (p : ℝ) < 12 * (a.val : ℝ) := by exact_mod_cast hgt
        have ha_pos : (0 : ℝ) < a.val := Nat.cast_pos.mpr ha.1.1
        have : 2 * (p : ℝ) / (Real.pi * (a.val : ℝ)) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three]
        linarith
      · have hev : Even a.val := Nat.not_odd_iff_even.mp ho
        linarith [(norm_fourierSgn_half hp2 ha.1.1 ha.1.2).2 hev]
    have hparseval : 2 * ∑ a ∈ Rest, ‖fourierBox p D2 a‖ ^ 2 ≤ (p : ℝ) / (2 * (D2 : ℝ) + 1) := by
      have hdisj : Disjoint Rest (Rest.image Neg.neg) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha2
        simp only [Rest, Half, mem_filter, mem_univ, true_and] at ha1 hb
        have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
        rw [zmod_neg_val hb0] at ha1
        have := ZMod.val_lt b
        omega
      have himg : ∑ a ∈ Rest.image Neg.neg, ‖fourierBox p D2 a‖ ^ 2 = ∑ a ∈ Rest, ‖fourierBox p D2 a‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
        refine Finset.sum_congr rfl fun a _ => by rw [norm_fourierBox_neg]
      calc 2 * ∑ a ∈ Rest, ‖fourierBox p D2 a‖ ^ 2
          = ∑ a ∈ Rest ∪ Rest.image Neg.neg, ‖fourierBox p D2 a‖ ^ 2 := by
            rw [Finset.sum_union hdisj, himg]; ring
        _ ≤ ∑ a : ZMod p, ‖fourierBox p D2 a‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = (p : ℝ) / (2 * (D2 : ℝ) + 1) := parseval_fourierBox hDp
    have hdiv : (p : ℝ) / (2 * (D2 : ℝ) + 1) ≤ 20 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D2 : ℝ) + 1)]; linarith
    calc ∑ a ∈ Rest, ‖fourierSmooth p D2 a‖
        = ∑ a ∈ Rest, ‖fourierSgn p a‖ * ‖fourierBox p D2 a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => by rw [fourierSmooth_eq, norm_mul, norm_pow]
      _ ≤ ∑ a ∈ Rest, (8 * ‖fourierBox p D2 a‖ ^ 2) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hfs8 a ha) (sq_nonneg _)
      _ = 8 * ∑ a ∈ Rest, ‖fourierBox p D2 a‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 8 * 10 := by linarith
      _ ≤ (7 / 1000 : ℝ) * (p : ℝ) := by linarith
  --Wait: 2 * (1.076 + 0.04 + 0.007) = 2 * 1.123 = 2.246 < 2.25 = 9/4!!
  linarith

private lemma fourier_L65_bound {p : ℕ} [Fact p.Prime] (hp : 12000 ≤ p) :
    let D1 := p / 80 + 1
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
    (203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by
  intro D1
  have hp2 : p ≠ 2 := by omega
  have hodd_p : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hpR : (12000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hWlo : (1 / 40 : ℝ) * (p : ℝ) ≤ 2 * (D1 : ℝ) + 1 := by
    have : p ≤ 40 * (2 * D1 + 1) := by dsimp only [D1]; omega
    have hR : (p : ℝ) ≤ 40 * (2 * (D1 : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hWhi : 2 * (D1 : ℝ) + 1 ≤ (1 / 40 : ℝ) * (p : ℝ) + 3 := by
    have : 40 * (2 * D1 + 1) ≤ p + 120 := by dsimp only [D1]; omega
    have hR : 40 * (2 * (D1 : ℝ) + 1) ≤ (p : ℝ) + 120 := by exact_mod_cast this
    linarith
  have hDp : 2 * D1 + 1 ≤ p := by dsimp only [D1]; omega
  let Half : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => 0 < a.val ∧ 2 * a.val < p
  have hsym_tot : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) =
      2 * ∑ a ∈ Half, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) := by
    let Hi : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => p < 2 * a.val
    have hdisj : Disjoint Half Hi := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Half, Hi, mem_filter, mem_univ, true_and] at h1 h2; omega
    have heq : Finset.univ.erase (0 : ZMod p) = Half ∪ Hi := by
      ext a; simp only [mem_erase, mem_univ, and_true, mem_union, Half, Hi, mem_filter, true_and]
      constructor
      · intro hne
        have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => hne ((ZMod.val_eq_zero a).mp h)
        by_cases h2 : 2 * a.val < p
        · exact Or.inl ⟨hpos, h2⟩
        · exact Or.inr (by omega)
      · rintro (⟨hpos, _⟩ | hhi) h0
        · subst h0; simp at hpos
        · subst h0; simp at hhi
    have hHi : ∑ a ∈ Hi, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) =
        ∑ a ∈ Half, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) := by
      refine Finset.sum_bij (fun a _ => -a) ?_ (fun _ _ _ _ h => neg_injective h) ?_ ?_
      · intro a ha; simp only [Half, Hi, mem_filter, mem_univ, true_and] at ha ⊢
        have hne : a ≠ 0 := fun h0 => by subst h0; simp at ha
        rw [zmod_neg_val hne]; have := ZMod.val_lt a; omega
      · intro a ha; simp only [Half, mem_filter, mem_univ, true_and] at ha
        have hne : a ≠ 0 := fun h0 => by subst h0; simp at ha
        refine ⟨-a, ?_, neg_neg a⟩
        simp only [Hi, mem_filter, mem_univ, true_and]
        rw [zmod_neg_val hne]; omega
      · intro a _
        simp only [fourierSmooth_eq, norm_mul, norm_pow, norm_fourierSgn_neg, norm_fourierBox_neg]
    rw [heq, Finset.sum_union hdisj, hHi]; ring
  rw [hsym_tot]
  let LowOdd := Half.filter fun a : ZMod p => Odd a.val ∧ a.val ≤ 21
  let TailOdd := Half.filter fun a : ZMod p => Odd a.val ∧ 21 < a.val ∧ 12 * a.val ≤ p
  let Rest := Half.filter fun a : ZMod p => ¬ (Odd a.val ∧ 12 * a.val ≤ p)
  have hpart : ∑ a ∈ Half, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) =
      (∑ a ∈ LowOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)) +
      (∑ a ∈ TailOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)) +
      (∑ a ∈ Rest, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)) := by
    have hd1 : Disjoint LowOdd TailOdd := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [LowOdd, TailOdd, mem_filter] at h1 h2; omega
    have hd2 : Disjoint (LowOdd ∪ TailOdd) Rest := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [LowOdd, TailOdd, Rest, mem_union, mem_filter] at h1 h2
      rcases h1 with ⟨_, ho, hle⟩ | ⟨_, ho, _, h12⟩
      · exact h2.2 ⟨ho, by omega⟩
      · exact h2.2 ⟨ho, h12⟩
    have hun : Half = LowOdd ∪ TailOdd ∪ Rest := by
      ext a; simp only [LowOdd, TailOdd, Rest, mem_union, mem_filter]
      constructor
      · intro ha
        by_cases h : Odd a.val ∧ 12 * a.val ≤ p
        · by_cases h21 : a.val ≤ 21
          · exact Or.inl (Or.inl ⟨ha, h.1, h21⟩)
          · exact Or.inl (Or.inr ⟨ha, h.1, by omega, h.2⟩)
        · exact Or.inr ⟨ha, h⟩
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    conv_lhs => rw [hun]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpart]
  -- Helper for each LowOdd term
  have hLow_term (k : ℕ) (hodd : Odd k) (hk21 : k ≤ 21) (q : ℝ) (hq : 0 ≤ q)
      (hcert : ((2 / ((314159 / 100000 : ℝ) * (k : ℝ))) *
        (if k ≤ 15 then ((1 - ((314159 / 100000 : ℝ) * (1 / 40) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
         else (10 / (31 * (1 / 40 : ℝ) * (k : ℝ))) ^ 2)) ^ 6 ≤ q ^ 5) :
      ‖fourierSmooth p D1 (k : ZMod p)‖ ^ ((6 : ℝ) / 5) ≤ q * (p : ℝ) ^ ((6 : ℝ) / 5) := by
    have hkp : k < p := by omega
    have hval : ((k : ZMod p)).val = k := ZMod.val_natCast_of_lt hkp
    have hk_pos : 0 < k := by rcases hodd with ⟨m, rfl⟩; omega
    have hfs : ‖fourierSgn p (k : ZMod p)‖ ≤ (p : ℝ) * (2 / ((314159 / 100000 : ℝ) * (k : ℝ))) := by
      have h1 := (norm_fourierSgn_half hp2 (a := (k : ZMod p)) (by omega) (by omega)).1 (by rwa [hval])
      rw [hval] at h1
      have h2 : 2 * (p : ℝ) / (Real.pi * (k : ℝ)) ≤ 2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (k : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      linarith [show 2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (k : ℝ)) =
        (p : ℝ) * (2 / ((314159 / 100000 : ℝ) * (k : ℝ))) by ring]
    have hbox : ‖fourierBox p D1 (k : ZMod p)‖ ≤
        if k ≤ 15 then (1 - ((314159 / 100000 : ℝ) * (1 / 40) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)
        else 10 / (31 * (1 / 40 : ℝ) * (k : ℝ)) := by
      split_ifs with h15
      · have hxmax : (31416 / 10000 : ℝ) * ((1 / 40 : ℝ) + 3 / 12000) * (k : ℝ) ≤ 3 / 2 := by
          have : (k : ℝ) ≤ 15 := by exact_mod_cast h15
          nlinarith
        have h := odd_term_ub1 hp (by norm_num : (0 : ℝ) < 1 / 40) hWlo hWhi (a := (k : ZMod p))
          (by omega) (by omega) (by rwa [hval])
        rwa [hval] at h
      · have h := odd_term_ub2 (by norm_num : (0 : ℝ) < 1 / 40) hWlo (a := (k : ZMod p))
          (by omega) (by omega)
        rwa [hval] at h
    have hbox_sq : ‖fourierBox p D1 (k : ZMod p)‖ ^ 2 ≤
        if k ≤ 15 then ((1 - ((314159 / 100000 : ℝ) * (1 / 40) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
        else (10 / (31 * (1 / 40 : ℝ) * (k : ℝ))) ^ 2 := by
      split_ifs with h15
      · rw [if_pos h15] at hbox; exact pow_le_pow_left₀ (norm_nonneg _) hbox 2
      · rw [if_neg h15] at hbox; exact pow_le_pow_left₀ (norm_nonneg _) hbox 2
    set c : ℝ := (2 / ((314159 / 100000 : ℝ) * (k : ℝ))) *
      (if k ≤ 15 then ((1 - ((314159 / 100000 : ℝ) * (1 / 40) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
       else (10 / (31 * (1 / 40 : ℝ) * (k : ℝ))) ^ 2)
    have hc_nn : 0 ≤ c := by dsimp [c]; split_ifs <;> positivity
    have hprod : ‖fourierSmooth p D1 (k : ZMod p)‖ ≤ c * (p : ℝ) := by
      rw [fourierSmooth_eq, norm_mul, norm_pow]
      have := mul_le_mul hfs hbox_sq (sq_nonneg _) (by positivity)
      linarith [show (p : ℝ) * (2 / ((314159 / 100000 : ℝ) * (k : ℝ))) *
        (if k ≤ 15 then ((1 - ((314159 / 100000 : ℝ) * (1 / 40) * (k : ℝ)) ^ 2 / 8) * (10000 / 9999)) ^ 2
         else (10 / (31 * (1 / 40 : ℝ) * (k : ℝ))) ^ 2) = c * (p : ℝ) by dsimp [c]; ring]
    calc ‖fourierSmooth p D1 (k : ZMod p)‖ ^ ((6 : ℝ) / 5)
        ≤ (c * (p : ℝ)) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow (norm_nonneg _) hprod (by norm_num)
      _ = c ^ ((6 : ℝ) / 5) * (p : ℝ) ^ ((6 : ℝ) / 5) := Real.mul_rpow hc_nn hp_pos.le
      _ ≤ q * (p : ℝ) ^ ((6 : ℝ) / 5) := by
          gcongr; exact rpow_six_fifths_le hc_nn hq hcert
  have hLow_bound : ∑ a ∈ LowOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
      (988 / 1000 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by
    let S11 : Finset ℕ := {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21}
    have heq : ∑ a ∈ LowOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) =
        ∑ k ∈ S11, ‖fourierSmooth p D1 (k : ZMod p)‖ ^ ((6 : ℝ) / 5) := by
      refine Finset.sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => (ZMod.val_injective p) h) ?_ ?_
      · intro a ha
        simp only [LowOdd, Half, mem_filter, mem_univ, true_and] at ha
        rcases ha.2.1 with ⟨j, hj⟩
        have : j ≤ 10 := by omega
        simp only [S11, mem_insert, mem_singleton]; omega
      · intro k hk
        simp only [S11, mem_insert, mem_singleton] at hk
        refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [LowOdd, Half, mem_filter, mem_univ, true_and]
        rw [ZMod.val_natCast_of_lt (by omega)]
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨⟨by omega, by omega⟩, by decide, by omega⟩
      · intro a _; simp
    rw [heq]
    have h1 := hLow_term 1 (by decide) (by omega) (581 / 1000) (by norm_num) (by norm_num)
    have h3 := hLow_term 3 (by decide) (by omega) (154 / 1000) (by norm_num) (by norm_num)
    have h5 := hLow_term 5 (by decide) (by omega) (81 / 1000) (by norm_num) (by norm_num)
    have h7 := hLow_term 7 (by decide) (by omega) (52 / 1000) (by norm_num) (by norm_num)
    have h9 := hLow_term 9 (by decide) (by omega) (36 / 1000) (by norm_num) (by norm_num)
    have h11 := hLow_term 11 (by decide) (by omega) (26 / 1000) (by norm_num) (by norm_num)
    have h13 := hLow_term 13 (by decide) (by omega) (20 / 1000) (by norm_num) (by norm_num)
    have h15 := hLow_term 15 (by decide) (by omega) (15 / 1000) (by norm_num) (by norm_num)
    have h17 := hLow_term 17 (by decide) (by omega) (11 / 1000) (by norm_num) (by norm_num)
    have h19 := hLow_term 19 (by decide) (by omega) (7 / 1000) (by norm_num) (by norm_num)
    have h21 := hLow_term 21 (by decide) (by omega) (5 / 1000) (by norm_num) (by norm_num)
    simp only [S11, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    linarith
  -- Bound 2: TailOdd (odd a with 21 < a.val and 12 * a.val <= p)
  have hTail_bound : ∑ a ∈ TailOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
      (235 / 10000 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by
    set C0 : ℝ := 320000000 / 301906799
    -- Check C0 = 2 / (3.14159 * (3.1 * 1/40)^2) = 2 * 100000 * 160000 / (314159 * 961) = 32000000000 / 301906799? Wait:
    -- 2 / (314159/100000) * (10 / (31/40))^2 = 200000/314159 * (400/31)^2 = 200000 * 160000 / (314159 * 961) = 32000000000 / 301906799 ≈ 105.993!
    have hterm : ∀ a ∈ TailOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
        (821 / 20 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) * (1 / ((a.val : ℝ) ^ 3)) := by
      intro a ha
      simp only [TailOdd, Half, mem_filter, mem_univ, true_and] at ha
      have ha23 : (23 : ℝ) ≤ (a.val : ℝ) := by
        rcases ha.2.1 with ⟨m, hm⟩; exact_mod_cast (show 23 ≤ a.val by omega)
      have ha_pos : (0 : ℝ) < a.val := by linarith
      have hfs : ‖fourierSgn p a‖ ≤ 2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (a.val : ℝ)) :=
        ((norm_fourierSgn_half hp2 ha.1.1 ha.1.2).1 ha.2.1).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      have hbox := odd_term_ub2 (by norm_num : (0 : ℝ) < 1 / 40) hWlo ha.1.1 ha.2.2.2
      have hprod : ‖fourierSmooth p D1 a‖ ≤
          ((32000000000 / 301906799 : ℝ) / (a.val : ℝ) ^ 3) * (p : ℝ) := by
        rw [fourierSmooth_eq, norm_mul, norm_pow]
        have := mul_le_mul hfs (pow_le_pow_left₀ (norm_nonneg _) hbox 2) (sq_nonneg _) (by positivity)
        linarith [show (2 * (p : ℝ) / ((314159 / 100000 : ℝ) * (a.val : ℝ))) *
          (10 / (31 * (1 / 40 : ℝ) * (a.val : ℝ))) ^ 2 =
          ((32000000000 / 301906799 : ℝ) / (a.val : ℝ) ^ 3) * (p : ℝ) by ring]
      -- Bound ((32000000000/301906799) / a^3)^(6/5) <= (821/20) / a^3 via 6th-power check using a >= 23!
      have hfac : ((32000000000 / 301906799 : ℝ) / (a.val : ℝ) ^ 3) ^ ((6 : ℝ) / 5) ≤
          (821 / 20 : ℝ) * (1 / (a.val : ℝ) ^ 3) := by
        apply rpow_six_fifths_le (by positivity) (by positivity)
        rw [div_pow, mul_pow, one_div, inv_pow, ← pow_mul, ← pow_mul]
        rw [div_le_iff₀ (by positivity)]
        have hpow_a : (23 : ℝ) ^ 3 ≤ (a.val : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) ha23 3
        have hnum : (32000000000 / 301906799 : ℝ) ^ 6 ≤ (821 / 20 : ℝ) ^ 5 * (23 : ℝ) ^ 3 := by norm_num
        have hstep : ((821 / 20 : ℝ) ^ 5 * ((a.val : ℝ) ^ 15)⁻¹) * (a.val : ℝ) ^ 18 =
            (821 / 20 : ℝ) ^ 5 * (a.val : ℝ) ^ 3 := by
          field_simp [ha_pos.ne']
        rw [hstep]
        nlinarith [show (0 : ℝ) < (821 / 20 : ℝ) ^ 5 by positivity]
      calc ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)
          ≤ (((32000000000 / 301906799 : ℝ) / (a.val : ℝ) ^ 3) * (p : ℝ)) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow (norm_nonneg _) hprod (by norm_num)
        _ = ((32000000000 / 301906799 : ℝ) / (a.val : ℝ) ^ 3) ^ ((6 : ℝ) / 5) * (p : ℝ) ^ ((6 : ℝ) / 5) :=
            Real.mul_rpow (by positivity) hp_pos.le
        _ ≤ ((821 / 20 : ℝ) * (1 / (a.val : ℝ) ^ 3)) * (p : ℝ) ^ ((6 : ℝ) / 5) := by gcongr
        _ = (821 / 20 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) * (1 / (a.val : ℝ) ^ 3) := by ring
    have hsub : ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3) ≤
        ∑ j ∈ Finset.range p, (1 : ℝ) / (((21 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
      have hinj : ∀ a ∈ TailOdd, (a.val - 23) / 2 ∈ Finset.range p ∧
          21 + 2 + 2 * ((a.val - 23) / 2) = a.val := by
        intro a ha
        simp only [TailOdd, Half, mem_filter, mem_univ, true_and] at ha
        rcases ha.2.1 with ⟨k, hk⟩
        have hlt := ZMod.val_lt a
        refine ⟨mem_range.mpr (by omega), by omega⟩
      calc ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3)
          = ∑ j ∈ TailOdd.image (fun a : ZMod p => (a.val - 23) / 2),
              (1 : ℝ) / (((21 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
            symm
            refine Finset.sum_bij (fun j hj => ((21 + 2 + 2 * j : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
            · intro j hj
              obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]; exact ha
            · intro j1 hj1 j2 hj2 h
              obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hj1
              obtain ⟨a2, ha2, rfl⟩ := mem_image.mp hj2
              rw [(hinj a1 ha1).2, (hinj a2 ha2).2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
              rw [h]
            · intro a ha
              refine ⟨(a.val - 23) / 2, mem_image_of_mem _ ha, ?_⟩
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]
            · intro j hj
              obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
              rw [(hinj a ha).2, ZMod.natCast_zmod_val]
        _ ≤ ∑ j ∈ Finset.range p, (1 : ℝ) / (((21 + 2 + 2 * j : ℕ) : ℝ) ^ 3) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
            exact (hinj a ha).1
    calc ∑ a ∈ TailOdd, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)
        ≤ ∑ a ∈ TailOdd, ((821 / 20 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) * (1 / (a.val : ℝ) ^ 3)) :=
          Finset.sum_le_sum hterm
      _ = (821 / 20 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) * ∑ a ∈ TailOdd, (1 : ℝ) / ((a.val : ℝ) ^ 3) := by
          rw [← Finset.mul_sum]
      _ ≤ (821 / 20 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) * (1 / (4 * (21 : ℝ) ^ 2)) := by
          gcongr; exact hsub.trans (sum_inv_odd_cube_le 21 p (by omega))
      _ ≤ (235 / 10000 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by
          have hp65 : 0 ≤ (p : ℝ) ^ ((6 : ℝ) / 5) := by positivity
          nlinarith
  -- Bound 3: Rest (‖fourierSgn p a‖ ≤ 8, bounded by Parseval)
  have hRest_bound : ∑ a ∈ Rest, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
      (35 / 10000 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by
    have hfs8 : ∀ a ∈ Rest, ‖fourierSgn p a‖ ≤ 8 := by
      intro a ha
      simp only [Rest, Half, mem_filter, mem_univ, true_and] at ha
      by_cases ho : Odd a.val
      · have hgt : p < 12 * a.val := by
          by_contra hle; exact ha.2 ⟨ho, Nat.le_of_not_lt hle⟩
        have h1 := (norm_fourierSgn_half hp2 ha.1.1 ha.1.2).1 ho
        have h12 : (p : ℝ) < 12 * (a.val : ℝ) := by exact_mod_cast hgt
        have ha_pos : (0 : ℝ) < a.val := Nat.cast_pos.mpr ha.1.1
        have : 2 * (p : ℝ) / (Real.pi * (a.val : ℝ)) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three]
        linarith
      · have hev : Even a.val := Nat.not_odd_iff_even.mp ho
        linarith [(norm_fourierSgn_half hp2 ha.1.1 ha.1.2).2 hev]
    have h8_65 : (8 : ℝ) ^ ((6 : ℝ) / 5) ≤ 13 := rpow_six_fifths_le (by norm_num) (by norm_num) (by norm_num)
    have hterm : ∀ a ∈ Rest, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤ 13 * ‖fourierBox p D1 a‖ ^ 2 := by
      intro a ha
      rw [fourierSmooth_eq, norm_mul, norm_pow, Real.mul_rpow (norm_nonneg _) (sq_nonneg _)]
      have h1 : ‖fourierSgn p a‖ ^ ((6 : ℝ) / 5) ≤ 13 :=
        (Real.rpow_le_rpow (norm_nonneg _) (hfs8 a ha) (by norm_num)).trans h8_65
      have h2 : (‖fourierBox p D1 a‖ ^ 2) ^ ((6 : ℝ) / 5) ≤ ‖fourierBox p D1 a‖ ^ 2 := by
        have hle1 : ‖fourierBox p D1 a‖ ^ 2 ≤ 1 := by
          have := norm_fourierBox_le_one D1 a
          nlinarith [norm_nonneg (fourierBox p D1 a)]
        calc (‖fourierBox p D1 a‖ ^ 2) ^ ((6 : ℝ) / 5)
            ≤ (‖fourierBox p D1 a‖ ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' (sq_nonneg _) hle1 (by norm_num) (by norm_num)
          _ = ‖fourierBox p D1 a‖ ^ 2 := Real.rpow_one _
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (sq_nonneg _) _) (by norm_num)
    have hparseval : 2 * ∑ a ∈ Rest, ‖fourierBox p D1 a‖ ^ 2 ≤ (p : ℝ) / (2 * (D1 : ℝ) + 1) := by
      have hdisj : Disjoint Rest (Rest.image Neg.neg) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha2
        simp only [Rest, Half, mem_filter, mem_univ, true_and] at ha1 hb
        have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
        rw [zmod_neg_val hb0] at ha1
        have := ZMod.val_lt b
        omega
      have himg : ∑ a ∈ Rest.image Neg.neg, ‖fourierBox p D1 a‖ ^ 2 = ∑ a ∈ Rest, ‖fourierBox p D1 a‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
        refine Finset.sum_congr rfl fun a _ => by rw [norm_fourierBox_neg]
      calc 2 * ∑ a ∈ Rest, ‖fourierBox p D1 a‖ ^ 2
          = ∑ a ∈ Rest ∪ Rest.image Neg.neg, ‖fourierBox p D1 a‖ ^ 2 := by
            rw [Finset.sum_union hdisj, himg]; ring
        _ ≤ ∑ a : ZMod p, ‖fourierBox p D1 a‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = (p : ℝ) / (2 * (D1 : ℝ) + 1) := parseval_fourierBox hDp
    have hdiv : (p : ℝ) / (2 * (D1 : ℝ) + 1) ≤ 40 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D1 : ℝ) + 1)]; linarith
    have hp65 : (78000 : ℝ) ≤ (p : ℝ) ^ ((6 : ℝ) / 5) := by
      have h1 : (78000 : ℝ) ≤ (12000 : ℝ) ^ ((6 : ℝ) / 5) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 78000) (by positivity) (by norm_num : (0 : ℝ) < 5)]
        rw [← Real.rpow_mul (by norm_num)]
        have h6 : (6 : ℝ) / 5 * 5 = (6 : ℕ) := by norm_num
        rw [h6, Real.rpow_natCast, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have h2 : (12000 : ℝ) ^ ((6 : ℝ) / 5) ≤ (p : ℝ) ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow (by norm_num) hpR (by norm_num)
      linarith
    calc ∑ a ∈ Rest, ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)
        ≤ ∑ a ∈ Rest, (13 * ‖fourierBox p D1 a‖ ^ 2) := Finset.sum_le_sum hterm
      _ = 13 * ∑ a ∈ Rest, ‖fourierBox p D1 a‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 13 * 20 := by linarith
      _ ≤ (35 / 10000 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := by linarith
  -- 2 * (0.988 + 0.0235 + 0.0035) = 2 * 1.015 = 2.03 = 203/100!
  linarith

-- === Section 3F: Assemble for all p >= 12000 ===

private theorem large_prime_lower_bound {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5) (hp : 12000 ≤ p)
    (hcube_bij : Function.Bijective (fun x : ZMod p => x ^ 3))
    (hsixth : ∀ b : ZMod p, b ≠ 0 → ∑ a : ZMod p, ‖cubicSum p a b‖ ^ 6 = 5 * (p : ℝ) ^ 4 - 5 * (p : ℝ) ^ 3) :
    (p + 1) / 6 ≤ cnt 3 p := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by omega
  have hpR : (12000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  let D1 := p / 80 + 1
  let D2 := p / 40 + 1
  have hWhi1 : 2 * (D1 : ℝ) + 1 ≤ (1 / 40 : ℝ) * (p : ℝ) + 3 := by
    have : 40 * (2 * D1 + 1) ≤ p + 120 := by dsimp only [D1]; omega
    have hR : 40 * (2 * (D1 : ℝ) + 1) ≤ (p : ℝ) + 120 := by exact_mod_cast this
    linarith
  have hWhi2 : 2 * (D2 : ℝ) + 1 ≤ (1 / 20 : ℝ) * (p : ℝ) + 3 := by
    have : 20 * (2 * D2 + 1) ≤ p + 60 := by dsimp only [D2]; omega
    have hR : 20 * (2 * (D2 : ℝ) + 1) ≤ (p : ℝ) + 60 := by exact_mod_cast this
    linarith
  -- Smoothing difference bound
  have hsmooth_diff :
      ∑ k : ZMod p, sgnZ p k * sgnZ p (k ^ 3) ≤
      4 / 3 * ((2 * (D1 : ℝ) + 1) + (2 * (D2 : ℝ) + 1)) +
      |∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3)| := by
    have h1 : (∑ k : ZMod p, sgnZ p k * sgnZ p (k ^ 3)) -
        (∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3)) ≤
        4 / 3 * ((2 * (D1 : ℝ) + 1) + (2 * (D2 : ℝ) + 1)) := by
      rw [← Finset.sum_sub_distrib]
      have hpt (k : ZMod p) : sgnZ p k * sgnZ p (k ^ 3) - smoothSgn p D1 k * smoothSgn p D2 (k ^ 3) ≤
          |sgnZ p k - smoothSgn p D1 k| + |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| := by
        have hid : sgnZ p k * sgnZ p (k ^ 3) - smoothSgn p D1 k * smoothSgn p D2 (k ^ 3) =
            (sgnZ p k - smoothSgn p D1 k) * sgnZ p (k ^ 3) +
            smoothSgn p D1 k * (sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)) := by ring
        rw [hid]
        have ha : (sgnZ p k - smoothSgn p D1 k) * sgnZ p (k ^ 3) ≤ |sgnZ p k - smoothSgn p D1 k| := by
          calc (sgnZ p k - smoothSgn p D1 k) * sgnZ p (k ^ 3)
              ≤ |(sgnZ p k - smoothSgn p D1 k) * sgnZ p (k ^ 3)| := le_abs_self _
            _ = |sgnZ p k - smoothSgn p D1 k| * |sgnZ p (k ^ 3)| := abs_mul _ _
            _ ≤ |sgnZ p k - smoothSgn p D1 k| * 1 := mul_le_mul_of_nonneg_left (abs_sgnZ_le_one p _) (abs_nonneg _)
            _ = |sgnZ p k - smoothSgn p D1 k| := mul_one _
        have hb : smoothSgn p D1 k * (sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)) ≤
            |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| := by
          calc smoothSgn p D1 k * (sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3))
              ≤ |smoothSgn p D1 k * (sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3))| := le_abs_self _
            _ = |smoothSgn p D1 k| * |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| := abs_mul _ _
            _ ≤ 1 * |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| := mul_le_mul_of_nonneg_right (abs_smoothSgn_le_one p D1 k) (abs_nonneg _)
            _ = |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| := one_mul _
        linarith
      have hcube_sum : ∑ k : ZMod p, |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)| =
          ∑ y : ZMod p, |sgnZ p y - smoothSgn p D2 y| :=
        Equiv.sum_comp (Equiv.ofBijective _ hcube_bij) (fun y => |sgnZ p y - smoothSgn p D2 y|)
      calc ∑ k : ZMod p, (sgnZ p k * sgnZ p (k ^ 3) - smoothSgn p D1 k * smoothSgn p D2 (k ^ 3))
          ≤ ∑ k : ZMod p, (|sgnZ p k - smoothSgn p D1 k| + |sgnZ p (k ^ 3) - smoothSgn p D2 (k ^ 3)|) :=
            Finset.sum_le_sum fun k _ => hpt k
        _ = (∑ k : ZMod p, |sgnZ p k - smoothSgn p D1 k|) + (∑ y : ZMod p, |sgnZ p y - smoothSgn p D2 y|) := by
            rw [Finset.sum_add_distrib, hcube_sum]
        _ ≤ 4 / 3 * (2 * (D1 : ℝ) + 1) + 4 / 3 * (2 * (D2 : ℝ) + 1) :=
            add_le_add (sum_abs_sgnZ_sub_smoothSgn_le hp5 D1) (sum_abs_sgnZ_sub_smoothSgn_le hp5 D2)
        _ = 4 / 3 * ((2 * (D1 : ℝ) + 1) + (2 * (D2 : ℝ) + 1)) := by ring
    linarith [le_abs_self (∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3))]
  -- Fourier + Holder (6/5, 6) bound on |∑ smoothSgn D1 k * smoothSgn D2 (k^3)|
  let E := |∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3)|
  have hE6 : E ^ 6 ≤ 5 * (p : ℝ) ^ 4 * (203 / 100 : ℝ) ^ 5 * (9 / 4 : ℝ) ^ 6 := by
    have hinv := fourier_inversion_cubic hp2 D1 D2
    have hE_eq : E = ‖((∑ k : ZMod p, smoothSgn p D1 k * smoothSgn p D2 (k ^ 3) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hhold : Real.HolderConjugate ((6 : ℝ) / 5) 6 := by
      constructor <;> norm_num
    have hinner (b : ZMod p) (hb : b ≠ 0) :
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ * ‖cubicSum p (-a) (-b)‖ ≤
        ((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6) := by
      have h1 := Real.inner_le_Lp_mul_Lq (Finset.univ.erase (0 : ZMod p))
        (fun a => ‖fourierSmooth p D1 a‖) (fun a => ‖cubicSum p (-a) (-b)‖) hhold
      simp only [abs_of_nonneg (norm_nonneg _), one_div, inv_div] at h1
      have hL65 : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5) ≤
          (203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5) := fourier_L65_bound hp
      have hS6 : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖cubicSum p (-a) (-b)‖ ^ (6 : ℝ) ≤ 5 * (p : ℝ) ^ 4 := by
        have hcast : ∀ a : ZMod p, ‖cubicSum p (-a) (-b)‖ ^ (6 : ℝ) = ‖cubicSum p (-a) (-b)‖ ^ (6 : ℕ) := by
          intro a; rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
        simp_rw [hcast]
        have hsub : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖cubicSum p (-a) (-b)‖ ^ 6 ≤
            ∑ a : ZMod p, ‖cubicSum p (-a) (-b)‖ ^ 6 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        have hneg : ∑ a : ZMod p, ‖cubicSum p (-a) (-b)‖ ^ 6 = ∑ a : ZMod p, ‖cubicSum p a (-b)‖ ^ 6 :=
          Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a => ‖cubicSum p a (-b)‖ ^ 6)
        rw [hneg, hsixth (-b) (neg_ne_zero.mpr hb)] at hsub
        have : (0 : ℝ) ≤ 5 * (p : ℝ) ^ 3 := by positivity
        linarith
      calc ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ * ‖cubicSum p (-a) (-b)‖
          ≤ (∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) *
            (∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖cubicSum p (-a) (-b)‖ ^ (6 : ℝ)) ^ ((6 : ℝ)⁻¹) := h1
        _ ≤ ((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6) := by
            rw [show ((6 : ℝ)⁻¹) = (1 : ℝ) / 6 by norm_num]
            exact mul_le_mul
              (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hL65 (by norm_num))
              (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hS6 (by norm_num))
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
              (Real.rpow_nonneg (by positivity) _)
    have hE_le : E ≤ ((p : ℝ) ^ 2)⁻¹ * ((9 / 4 : ℝ) * (p : ℝ)) *
        (((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6)) := by
      rw [hE_eq, hinv, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have htri : ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ b ∈ Finset.univ.erase (0 : ZMod p),
            fourierSmooth p D1 a * fourierSmooth p D2 b * cubicSum p (-a) (-b)‖ ≤
          ∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D2 b‖ *
            ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D1 a‖ * ‖cubicSum p (-a) (-b)‖ := by
        rw [Finset.sum_comm]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, norm_mul]; linarith [le_refl (‖fourierSmooth p D2 b‖ * (‖fourierSmooth p D1 a‖ * ‖cubicSum p (-a) (-b)‖))]
      calc ((p : ℝ) ^ 2)⁻¹ * ‖∑ a ∈ Finset.univ.erase 0, ∑ b ∈ Finset.univ.erase 0,
              fourierSmooth p D1 a * fourierSmooth p D2 b * cubicSum p (-a) (-b)‖
          ≤ ((p : ℝ) ^ 2)⁻¹ * ∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D2 b‖ *
              (((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6)) := by
            gcongr
            exact htri.trans (Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_left (hinner b (Finset.mem_erase.mp hb).1) (norm_nonneg _))
        _ = ((p : ℝ) ^ 2)⁻¹ * (∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖fourierSmooth p D2 b‖) *
              (((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6)) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ ≤ _ := by
            gcongr
            exact fourier_L1_bound hp
    have hE_nn : 0 ≤ E := abs_nonneg _
    have h6 := pow_le_pow_left₀ hE_nn hE_le 6
    have hrhs_simp :
        (((p : ℝ) ^ 2)⁻¹ * ((9 / 4 : ℝ) * (p : ℝ)) *
          (((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) * (5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6))) ^ 6 =
        5 * (p : ℝ) ^ 4 * (203 / 100 : ℝ) ^ 5 * (9 / 4 : ℝ) ^ 6 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      have hA : (((203 / 100 : ℝ) * (p : ℝ) ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6)) ^ 6 =
          (203 / 100 : ℝ) ^ 5 * (p : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (5 : ℝ) / 6 * (6 : ℕ) = (5 : ℕ) by norm_num,
          Real.rpow_natCast, mul_pow]
        congr 1
        rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
          show (6 : ℝ) / 5 * (5 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      have hB : ((5 * (p : ℝ) ^ 4) ^ ((1 : ℝ) / 6)) ^ 6 = 5 * (p : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (1 : ℝ) / 6 * (6 : ℕ) = 1 by norm_num,
          Real.rpow_one]
      rw [hA, hB]
      field_simp [hp_pos.ne']
    linarith [h6, hrhs_simp]
  -- Final 6th-power polynomial inequality: for p >= 12000, E <= (7/30)*p - 29/3!
  have hE_final : E ≤ (7 / 30 : ℝ) * (p : ℝ) - 29 / 3 := by
    have hmargin_pos : 0 ≤ (7 / 30 : ℝ) * (p : ℝ) - 29 / 3 := by linarith
    have hpoly : 5 * (p : ℝ) ^ 4 * (203 / 100 : ℝ) ^ 5 * (9 / 4 : ℝ) ^ 6 ≤
        ((7 / 30 : ℝ) * (p : ℝ) - 29 / 3) ^ 6 := by
      set t : ℝ := (p : ℝ) - 12000
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hp_eq : (p : ℝ) = 12000 + t := by dsimp [t]; ring
      rw [hp_eq]
      -- Expand difference as polynomial in t >= 0 with all positive coefficients!
      have hexp : ((7 / 30 : ℝ) * (12000 + t) - 29 / 3) ^ 6 -
          5 * (12000 + t) ^ 4 * (203 / 100 : ℝ) ^ 5 * (9 / 4 : ℝ) ^ 6 =
          (7 / 30 : ℝ) ^ 6 * t ^ 6 +
          6 * (7 / 30 : ℝ) ^ 5 * (8371 / 3) * t ^ 5 +
          (15 * (7 / 30 : ℝ) ^ 4 * (8371 / 3) ^ 2 - 5 * (203 / 100) ^ 5 * (9 / 4) ^ 6) * t ^ 4 +
          (20 * (7 / 30 : ℝ) ^ 3 * (8371 / 3) ^ 3 - 5 * 4 * 12000 * (203 / 100) ^ 5 * (9 / 4) ^ 6) * t ^ 3 +
          (15 * (7 / 30 : ℝ) ^ 2 * (8371 / 3) ^ 4 - 5 * 6 * 12000 ^ 2 * (203 / 100) ^ 5 * (9 / 4) ^ 6) * t ^ 2 +
          (6 * (7 / 30 : ℝ) * (8371 / 3) ^ 5 - 5 * 4 * 12000 ^ 3 * (203 / 100) ^ 5 * (9 / 4) ^ 6) * t +
          ((8371 / 3 : ℝ) ^ 6 - 5 * 12000 ^ 4 * (203 / 100) ^ 5 * (9 / 4) ^ 6) := by ring
      have hc0 : (0 : ℝ) ≤ (8371 / 3 : ℝ) ^ 6 - 5 * 12000 ^ 4 * (203 / 100) ^ 5 * (9 / 4) ^ 6 := by norm_num
      have hc1 : (0 : ℝ) ≤ 6 * (7 / 30 : ℝ) * (8371 / 3) ^ 5 - 5 * 4 * 12000 ^ 3 * (203 / 100) ^ 5 * (9 / 4) ^ 6 := by norm_num
      have hc2 : (0 : ℝ) ≤ 15 * (7 / 30 : ℝ) ^ 2 * (8371 / 3) ^ 4 - 5 * 6 * 12000 ^ 2 * (203 / 100) ^ 5 * (9 / 4) ^ 6 := by norm_num
      have hc3 : (0 : ℝ) ≤ 20 * (7 / 30 : ℝ) ^ 3 * (8371 / 3) ^ 3 - 5 * 4 * 12000 * (203 / 100) ^ 5 * (9 / 4) ^ 6 := by norm_num
      have hc4 : (0 : ℝ) ≤ 15 * (7 / 30 : ℝ) ^ 4 * (8371 / 3) ^ 2 - 5 * (203 / 100) ^ 5 * (9 / 4) ^ 6 := by norm_num
      have hpos : 0 ≤ ((7 / 30 : ℝ) * (12000 + t) - 29 / 3) ^ 6 -
          5 * (12000 + t) ^ 4 * (203 / 100 : ℝ) ^ 5 * (9 / 4 : ℝ) ^ 6 := by
        rw [hexp]; positivity
      linarith
    have hle6 : E ^ 6 ≤ ((7 / 30 : ℝ) * (p : ℝ) - 29 / 3) ^ 6 := hE6.trans hpoly
    by_contra hgt
    push Not at hgt
    have : ((7 / 30 : ℝ) * (p : ℝ) - 29 / 3) ^ 6 < E ^ 6 :=
      pow_lt_pow_left₀ hgt hmargin_pos (by norm_num)
    linarith
  have hsum_ub : ∑ k : ZMod p, sgnZ p k * sgnZ p (k ^ 3) ≤ ((p : ℝ) - 5) / 3 := by
    linarith [hsmooth_diff, hWhi1, hWhi2, hE_final]
  have hcnt_R : 4 * (cnt 3 p : ℝ) ≥ 2 * ((p : ℝ) + 1) / 3 := by
    linarith [cnt_eq_sum_sgnZ (p := p) hp2, hsum_ub]
  have hdiv6 : 6 * ((p + 1) / 6) = p + 1 := by omega
  have hcnt_le : (((p + 1) / 6 : ℕ) : ℝ) ≤ (cnt 3 p : ℝ) := by
    have h6 : (6 : ℝ) * (((p + 1) / 6 : ℕ) : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hdiv6
    linarith
  exact_mod_cast hcnt_le

private lemma main_H1 : OMA.R_oeis_a320044_R1.H1 := by
  intro p hp h256 h12
  by_cases hlt : p < 12000
  · exact small_prime_lower_bound_H1 hp h256 hlt h12
  · have : Fact p.Prime := ⟨hp⟩
    have hp6 : p % 6 = 5 := by omega
    exact large_prime_lower_bound hp6 (by omega) (cube_bijective hp6)
      (fun b hb => cubicSum_sixth_moment hp6 hb)

end A320044H1

theorem OMA.solution : OMA.R_oeis_a320044_R1.H1 :=
  A320044H1.main_H1

import OMAReductions.R_mo_164129_R1

-- Reduction mo-164129.R1.H1.R1 of step mo-164129.R1.H1
-- Credit: @MatthewTomas
-- Unconditionally proves three structural eliminations for Pierce orbits below sqrt(a):
--   1. Universal next-step collapse: every step in R1.H1 whose successor is a large-drop step
--      (a % x <= (a % x - a % (a % x)) * L) occurs at most 2 * L^2 times.
--   2. Universal bounded-drop exclusion via Pigeonhole + Pairwise-Difference LCM:
--      for ANY fixed drop bound H >= 1 and ANY fixed exponent m >= 2, ALL bounded-drop steps
--      h_k <= H above a^(1/m) are eliminated unconditionally.
--   3. Universal 3-step polynomial drop exclusion: via the exact 3-step Pierce identity
--      q0^3 < d0 * (d0 * d1 + d1^2 + d2) * a, NO three consecutive tiny-drop steps below sqrt(a)
--      can satisfy 1152 * h_j^3 * a <= x_j^3, eliminating ALL sub-polynomial drops up to
--      Omega(a^(1/6)) in the mid-range a^(1/3) < x <= sqrt(a) unconditionally!
-- Remaining hypotheses:
--   H1: bottom-band persistent bounded-drop steps (for every H >= 1, some m >= 2 with x <= a^(1/m))
--   H2: sub-a^(1/3) persistent unbounded-drop steps (h > H for some H >= 1)
--   H3: mid-range a^(1/3) < x <= sqrt(a) persistent super-polynomial-drop steps (x^3 < 1152 * h^3 * a and h > H)

namespace OMA.R_mo_164129_R1_H1_R1

/-- Bottom-band persistent bounded-drop steps: for every fixed drop bound H >= 1, there exists
    an exponent m >= 2 such that persistent steps with L^2 < x <= a^(1/m) and h_k <= H occur
    at most O((log a)^2) times (all bounded-drop steps above a^(1/m) are eliminated unconditionally). -/
def H1 : Prop :=
  ∀ H : ℕ, 1 ≤ H → ∃ m : ℕ, 2 ≤ m ∧ ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      L ^ 2 < x ∧ x ^ m ≤ a ∧ (x - a % x) * L < x ∧
        (a % x - a % (a % x)) * L < a % x ∧
        x - a % x ≤ H)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Sub-a^(1/3) persistent unbounded-drop steps: there exists H >= 1 such that persistent
    tiny-drop steps with L^2 < x <= a^(1/3) and drop h_k > H occur O((log a)^2) times. -/
def H2 : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      L ^ 2 < x ∧ x ^ 3 ≤ a ∧ (x - a % x) * L < x ∧
        (a % x - a % (a % x)) * L < a % x ∧
        H < x - a % x)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Mid-range persistent super-polynomial-drop steps: there exists H >= 1 such that persistent
    tiny-drop steps with a^(1/3) < x <= sqrt(a), drop h_k > H, and x^3 < 1152 * h_k^3 * a
    (i.e. h_k > x_k / (1152 * a)^(1/3), reaching Omega(a^(1/6)) near sqrt(a)) occur O((log a)^2) times. -/
def H3 : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ ∃ C : ℕ, ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      L ^ 2 < x ∧ a < x ^ 3 ∧ x ^ 2 ≤ a ∧ (x - a % x) * L < x ∧
        (a % x - a % (a % x)) * L < a % x ∧
        H < x - a % x ∧ x ^ 3 < 1152 * (x - a % x) ^ 3 * a)).card ≤ C * (Nat.log 2 a) ^ 2

lemma iter_step_eq_zero_of_ge (a : ℕ) :
    ∀ k b : ℕ, OMA.S_mo_164129.P a b ≤ k →
      (fun y => if y = 0 then 0 else a % y)^[k] b = 0 := by
  intro k
  induction k with
  | zero =>
    intro b hk
    by_cases hb : b = 0
    · subst hb; simp
    · have hpos := OMA.R_mo_164129_R1.P_pos a b hb
      omega
  | succ k ih =>
    intro b hk
    rw [Function.iterate_succ_apply]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte]
      exact ih 0 (by rw [OMA.R_mo_164129_R1.P_zero]; omega)
    · simp only [hb, ↓reduceIte]
      rw [OMA.R_mo_164129_R1.P_pos a b hb] at hk
      exact ih (a % b) (by omega)

lemma lt_P_of_iter_pos (a b k : ℕ)
    (hpos : 0 < (fun y => if y = 0 then 0 else a % y)^[k] b) :
    k < OMA.S_mo_164129.P a b := by
  by_contra h
  have hz := iter_step_eq_zero_of_ge a k b (by omega)
  omega

lemma iter_step_succ_of_pos (a b k : ℕ)
    (hpos : 0 < (fun y => if y = 0 then 0 else a % y)^[k] b) :
    (fun y => if y = 0 then 0 else a % y)^[k + 1] b =
      a % (fun y => if y = 0 then 0 else a % y)^[k] b := by
  rw [Function.iterate_succ_apply']
  have hne : (fun y => if y = 0 then 0 else a % y)^[k] b ≠ 0 := by omega
  simp [hne]

lemma iter_step_antitone (a b : ℕ) :
    ∀ i j : ℕ, i ≤ j →
      (fun y => if y = 0 then 0 else a % y)^[j] b ≤
        (fun y => if y = 0 then 0 else a % y)^[i] b := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have hij' : i ≤ j := by omega
      have hstep : (fun y => if y = 0 then 0 else a % y)^[j + 1] b ≤
          (fun y => if y = 0 then 0 else a % y)^[j] b := by
        rw [Function.iterate_succ_apply']
        set x := (fun y => if y = 0 then 0 else a % y)^[j] b
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hx))
      exact le_trans hstep (ih hij')

lemma iter_step_strict_anti (a b : ℕ) :
    ∀ i j : ℕ, i < j →
      0 < (fun y => if y = 0 then 0 else a % y)^[i] b →
      (fun y => if y = 0 then 0 else a % y)^[j] b <
        (fun y => if y = 0 then 0 else a % y)^[i] b := by
  intro i j hij hpos
  have hsucc : (fun y => if y = 0 then 0 else a % y)^[i + 1] b <
      (fun y => if y = 0 then 0 else a % y)^[i] b := by
    rw [iter_step_succ_of_pos a b i hpos]
    exact Nat.mod_lt a hpos
  exact lt_of_le_of_lt (iter_step_antitone a b (i + 1) j (by omega)) hsucc

lemma card_large_drop_le_two_mul_sq (a b : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) :
    ((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * Nat.log 2 a)).card ≤ 2 * (Nat.log 2 a) ^ 2 := by
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hboundR := OMA.R_mo_164129_R1.card_large_drop_le a b ha hb1 hba
  have ha_lt_pow : (a : ℝ) < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hloga_lt : Real.log (a : ℝ) < ((L + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) ha_lt_pow
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hloga_lt_L1 : Real.log (a : ℝ) < (L : ℝ) + 1 := by
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((L + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) < ((L + 1 : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2_lt1 hL1_pos
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    linarith
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have hL_ge2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hfinalR : (((Finset.range (OMA.S_mo_164129.P a b)).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      x ≤ (x - a % x) * L)).card : ℝ) ≤ (2 * L ^ 2 : ℕ) := by
    push_cast
    nlinarith
  exact_mod_cast hfinalR

lemma card_next_large_le (a b : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) :
    ((Finset.range b).filter (fun k =>
      let x := (fun y => if y = 0 then 0 else a % y)^[k] b
      let L := Nat.log 2 a
      L ^ 2 < x ∧ x ^ 2 ≤ a ∧ (x - a % x) * L < x ∧
        a % x ≤ (a % x - a % (a % x)) * L)).card ≤ 2 * (Nat.log 2 a) ^ 2 := by
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  let Snl := (Finset.range b).filter (fun k =>
    let x := (fun y => if y = 0 then 0 else a % y)^[k] b
    L ^ 2 < x ∧ x ^ 2 ≤ a ∧ (x - a % x) * L < x ∧
      a % x ≤ (a % x - a % (a % x)) * L)
  let Slarge := (Finset.range (OMA.S_mo_164129.P a b)).filter (fun j =>
    let y := (fun z => if z = 0 then 0 else a % z)^[j] b
    y ≤ (y - a % y) * L)
  have hinj : Set.InjOn (fun k : ℕ => k + 1) (Snl : Set ℕ) := by
    intro i _ j _ heq
    dsimp only at heq
    omega
  have hmaps : Set.MapsTo (fun k : ℕ => k + 1) (Snl : Set ℕ) (Slarge : Set ℕ) := by
    intro k hk
    simp only [Snl, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    simp only [Slarge, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    set x := (fun y => if y = 0 then 0 else a % y)^[k] b
    rcases hk with ⟨_, hbot, _, htiny, hnl⟩
    have hxpos : 0 < x := by omega
    have hrpos : 0 < a % x := by
      by_contra h0
      have hr0 : a % x = 0 := by omega
      rw [hr0, Nat.sub_zero] at htiny
      have : x * 2 ≤ x * L := Nat.mul_le_mul_left x hL2
      omega
    have hsucc_eq : (fun y => if y = 0 then 0 else a % y)^[k + 1] b = a % x :=
      iter_step_succ_of_pos a b k hxpos
    have hk1P : k + 1 < OMA.S_mo_164129.P a b := by
      apply lt_P_of_iter_pos a b (k + 1)
      rw [hsucc_eq]
      exact hrpos
    refine ⟨hk1P, ?_⟩
    rw [hsucc_eq]
    exact hnl
  calc Snl.card
      ≤ Slarge.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ 2 * L ^ 2 := card_large_drop_le_two_mul_sq a b ha hb1 hba

lemma pierce_two_step_eq (a x : ℕ) (hx : 0 < x) (hr : 0 < a % x) :
    a / x < a / (a % x) ∧
      (a / x) * (x - a % x) + (a % x - a % (a % x)) =
        (a / (a % x) - a / x) * (a % x) := by
  set r := a % x
  set q := a / x
  set r2 := a % r
  set q2 := a / r
  have hrx : r < x := Nat.mod_lt a hx
  have hr2r : r2 < r := Nat.mod_lt a hr
  have hdm1 : x * q + r = a := Nat.div_add_mod a x
  have hdm2 : r * q2 + r2 = a := Nat.div_add_mod a r
  have hqlt : q < q2 := by
    by_contra hle
    have hq2le : q2 ≤ q := by omega
    have h1 : r * q2 ≤ r * q := Nat.mul_le_mul_left r hq2le
    have h2 : r * q + r ≤ x * q := by
      have : r + 1 ≤ x := by omega
      have hmul : (r + 1) * q ≤ x * q := Nat.mul_le_mul_right q this
      linarith
    omega
  refine ⟨hqlt, ?_⟩
  zify [le_of_lt hrx, le_of_lt hr2r, le_of_lt hqlt]
  have h1 : (x : ℤ) * (q : ℤ) + (r : ℤ) = (a : ℤ) := by exact_mod_cast hdm1
  have h2 : (r : ℤ) * (q2 : ℤ) + (r2 : ℤ) = (a : ℤ) := by exact_mod_cast hdm2
  nlinarith

lemma pierce_three_step_q_cube_lt (a x0 : ℕ) (hx0 : 0 < x0) (hq0 : 0 < a / x0)
    (hx1 : 0 < a % x0) (hx2 : 0 < a % (a % x0)) (hx3 : 0 < a % (a % (a % x0))) :
    let x1 := a % x0
    let x2 := a % x1
    let x3 := a % x2
    let d0 := a / x1 - a / x0
    let d1 := a / x2 - a / x1
    let d2 := a / x3 - a / x2
    (a / x0) ^ 3 < d0 * (d0 * d1 + d1 ^ 2 + d2) * a := by
  set x1 := a % x0
  set x2 := a % x1
  set x3 := a % x2
  set x4 := a % x3
  set q0 := a / x0
  set q1 := a / x1
  set q2 := a / x2
  set q3 := a / x3
  set h0 := x0 - x1
  set h1 := x1 - x2
  set h2 := x2 - x3
  set h3 := x3 - x4
  set d0 := q1 - q0
  set d1 := q2 - q1
  set d2 := q3 - q2
  have hs0 := pierce_two_step_eq a x0 hx0 hx1
  have hs1 := pierce_two_step_eq a x1 hx1 hx2
  have hs2 := pierce_two_step_eq a x2 hx2 hx3
  have hq01 : q0 < q1 := hs0.1
  have hq12 : q1 < q2 := hs1.1
  have hq23 : q2 < q3 := hs2.1
  have hd0 : 1 ≤ d0 := by omega
  have hd1 : 1 ≤ d1 := by omega
  have hd2 : 1 ≤ d2 := by omega
  have hx1_lt : x1 < x0 := Nat.mod_lt a hx0
  have hx2_lt : x2 < x1 := Nat.mod_lt a hx1
  have hx3_lt : x3 < x2 := Nat.mod_lt a hx2
  have hx4_lt : x4 < x3 := Nat.mod_lt a hx3
  have hh0 : 1 ≤ h0 := by omega
  have hh1 : 1 ≤ h1 := by omega
  have hh2 : 1 ≤ h2 := by omega
  have hh3 : 1 ≤ h3 := by omega
  have hq1_eq : (q1 : ℤ) = (q0 : ℤ) + (d0 : ℤ) := by omega
  have hq2_eq : (q2 : ℤ) = (q1 : ℤ) + (d1 : ℤ) := by omega
  have he0 : (q0 : ℤ) * (h0 : ℤ) + (h1 : ℤ) = (d0 : ℤ) * (x1 : ℤ) := by exact_mod_cast hs0.2
  have he1 : (q1 : ℤ) * (h1 : ℤ) + (h2 : ℤ) = (d1 : ℤ) * (x2 : ℤ) := by exact_mod_cast hs1.2
  have he2 : (q2 : ℤ) * (h2 : ℤ) + (h3 : ℤ) = (d2 : ℤ) * (x3 : ℤ) := by exact_mod_cast hs2.2
  have hx2_eq : (x2 : ℤ) = (x1 : ℤ) - (h1 : ℤ) := by omega
  have hx3_eq : (x3 : ℤ) = (x2 : ℤ) - (h2 : ℤ) := by omega
  -- 3-step identity at (0, 1):
  have hid01 : (q0 : ℤ) * ((d1 : ℤ) * (h0 : ℤ) - (d0 : ℤ) * (h1 : ℤ)) =
      ((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) + (d0 : ℤ) * (h2 : ℤ) := by
    linear_combination (d1 : ℤ) * he0 - (d0 : ℤ) * he1 -
      (d0 : ℤ) * (d1 : ℤ) * hx2_eq + (d0 : ℤ) * (h1 : ℤ) * hq1_eq
  -- 3-step identity at (1, 2):
  have hid12 : (q1 : ℤ) * ((d2 : ℤ) * (h1 : ℤ) - (d1 : ℤ) * (h2 : ℤ)) =
      ((d1 : ℤ) ^ 2 + (d1 : ℤ) * (d2 : ℤ) - (d2 : ℤ)) * (h2 : ℤ) + (d1 : ℤ) * (h3 : ℤ) := by
    linear_combination (d2 : ℤ) * he1 - (d1 : ℤ) * he2 -
      (d1 : ℤ) * (d2 : ℤ) * hx3_eq + (d1 : ℤ) * (h2 : ℤ) * hq2_eq
  have hd0Z : (1 : ℤ) ≤ (d0 : ℤ) := by exact_mod_cast hd0
  have hd1Z : (1 : ℤ) ≤ (d1 : ℤ) := by exact_mod_cast hd1
  have hd2Z : (1 : ℤ) ≤ (d2 : ℤ) := by exact_mod_cast hd2
  have hh1Z : (1 : ℤ) ≤ (h1 : ℤ) := by exact_mod_cast hh1
  have hh2Z : (1 : ℤ) ≤ (h2 : ℤ) := by exact_mod_cast hh2
  have hh3Z : (1 : ℤ) ≤ (h3 : ℤ) := by exact_mod_cast hh3
  have hdh01_pos : (1 : ℤ) ≤ (d1 : ℤ) * (h0 : ℤ) - (d0 : ℤ) * (h1 : ℤ) := by
    have hge0 : (0 : ℤ) ≤ ((d0 : ℤ) - 1) * (d1 : ℤ) := mul_nonneg (by linarith) (by linarith)
    have hcoef_pos : (0 : ℤ) < (d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ) := by
      have : (0 : ℤ) < (d0 : ℤ) ^ 2 := by positivity
      linarith
    have hrhs_pos : (0 : ℤ) < ((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) +
        (d0 : ℤ) * (h2 : ℤ) := by
      have hm1 : (0 : ℤ) < ((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) :=
        mul_pos hcoef_pos (by linarith)
      have hm2 : (0 : ℤ) < (d0 : ℤ) * (h2 : ℤ) := mul_pos (by linarith) (by linarith)
      linarith
    have hq0Z : (0 : ℤ) < (q0 : ℤ) := by positivity
    have hpos : (0 : ℤ) < (d1 : ℤ) * (h0 : ℤ) - (d0 : ℤ) * (h1 : ℤ) :=
      pos_of_mul_pos_right (by linarith) (le_of_lt hq0Z)
    omega
  have hdh12_pos : (1 : ℤ) ≤ (d2 : ℤ) * (h1 : ℤ) - (d1 : ℤ) * (h2 : ℤ) := by
    have hge0 : (0 : ℤ) ≤ ((d1 : ℤ) - 1) * (d2 : ℤ) := mul_nonneg (by linarith) (by linarith)
    have hcoef_pos : (0 : ℤ) < (d1 : ℤ) ^ 2 + (d1 : ℤ) * (d2 : ℤ) - (d2 : ℤ) := by
      have : (0 : ℤ) < (d1 : ℤ) ^ 2 := by positivity
      linarith
    have hrhs_pos : (0 : ℤ) < ((d1 : ℤ) ^ 2 + (d1 : ℤ) * (d2 : ℤ) - (d2 : ℤ)) * (h2 : ℤ) +
        (d1 : ℤ) * (h3 : ℤ) := by
      have hm1 : (0 : ℤ) < ((d1 : ℤ) ^ 2 + (d1 : ℤ) * (d2 : ℤ) - (d2 : ℤ)) * (h2 : ℤ) :=
        mul_pos hcoef_pos (by linarith)
      have hm2 : (0 : ℤ) < (d1 : ℤ) * (h3 : ℤ) := mul_pos (by linarith) (by linarith)
      linarith
    have hq1Z : (0 : ℤ) < (q1 : ℤ) := by omega
    have hpos : (0 : ℤ) < (d2 : ℤ) * (h1 : ℤ) - (d1 : ℤ) * (h2 : ℤ) :=
      pos_of_mul_pos_right (by linarith) (le_of_lt hq1Z)
    omega
  have hq0_le : (q0 : ℤ) ≤ ((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) +
      (d0 : ℤ) * (h2 : ℤ) := by
    have : (q0 : ℤ) * 1 ≤ (q0 : ℤ) * ((d1 : ℤ) * (h0 : ℤ) - (d0 : ℤ) * (h1 : ℤ)) :=
      mul_le_mul_of_nonneg_left hdh01_pos (by positivity)
    linarith
  have hd1q0_lt : (d1 : ℤ) * (q0 : ℤ) <
      (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h1 : ℤ) := by
    have hm1 : (d1 : ℤ) * (q0 : ℤ) ≤
        (d1 : ℤ) * (((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) +
          (d0 : ℤ) * (h2 : ℤ)) :=
      mul_le_mul_of_nonneg_left hq0_le (by positivity)
    have hm2 : (d0 : ℤ) * ((d1 : ℤ) * (h2 : ℤ)) < (d0 : ℤ) * ((d2 : ℤ) * (h1 : ℤ)) :=
      mul_lt_mul_of_pos_left (by linarith only [hdh12_pos]) (by positivity)
    have hm3 : (0 : ℤ) < (d1 : ℤ) ^ 2 * (h1 : ℤ) := by positivity
    calc (d1 : ℤ) * (q0 : ℤ)
        ≤ (d1 : ℤ) * (((d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) - (d1 : ℤ)) * (h1 : ℤ) +
            (d0 : ℤ) * (h2 : ℤ)) := hm1
      _ = ((d1 : ℤ) * (d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) ^ 2) * (h1 : ℤ) -
            (d1 : ℤ) ^ 2 * (h1 : ℤ) + (d0 : ℤ) * ((d1 : ℤ) * (h2 : ℤ)) := by ring
      _ < ((d1 : ℤ) * (d0 : ℤ) ^ 2 + (d0 : ℤ) * (d1 : ℤ) ^ 2) * (h1 : ℤ) +
            (d0 : ℤ) * ((d2 : ℤ) * (h1 : ℤ)) := by linarith only [hm2, hm3]
      _ = (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h1 : ℤ) := by ring
  have hq0_lt_h0 : (q0 : ℤ) < ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h0 : ℤ) := by
    have hd01_pos : (0 : ℤ) < (d0 : ℤ) * (d1 : ℤ) := by positivity
    have hK_pos : (0 : ℤ) < (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) := by
      positivity
    have hm1 : (d0 : ℤ) * ((d1 : ℤ) * (q0 : ℤ)) <
        (d0 : ℤ) * ((d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h1 : ℤ)) :=
      mul_lt_mul_of_pos_left hd1q0_lt (by positivity)
    have hm2 : (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) *
        ((d0 : ℤ) * (h1 : ℤ)) <
        (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) *
        ((d1 : ℤ) * (h0 : ℤ)) :=
      mul_lt_mul_of_pos_left (by linarith only [hdh01_pos]) hK_pos
    have hm3 : (d0 : ℤ) * (d1 : ℤ) * (q0 : ℤ) <
        (d0 : ℤ) * (d1 : ℤ) * (((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h0 : ℤ)) := by
      calc (d0 : ℤ) * (d1 : ℤ) * (q0 : ℤ)
          = (d0 : ℤ) * ((d1 : ℤ) * (q0 : ℤ)) := by ring
        _ < (d0 : ℤ) * ((d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h1 : ℤ)) := hm1
        _ = (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((d0 : ℤ) * (h1 : ℤ)) := by ring
        _ < (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((d1 : ℤ) * (h0 : ℤ)) := hm2
        _ = (d0 : ℤ) * (d1 : ℤ) * (((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h0 : ℤ)) := by ring
    exact lt_of_mul_lt_mul_left hm3 (le_of_lt hd01_pos)
  have hdm0 : (x0 : ℤ) * (q0 : ℤ) + (x1 : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a x0
  have hd0a_gt : (q0 : ℤ) ^ 2 * (h0 : ℤ) < (d0 : ℤ) * (a : ℤ) := by
    have hq0_posZ : (0 : ℤ) < (q0 : ℤ) := by positivity
    have hd0x1_gt : (q0 : ℤ) * (h0 : ℤ) < (d0 : ℤ) * (x1 : ℤ) := by linarith only [he0, hh1Z]
    have hx1_ltZ : (x1 : ℤ) < (x0 : ℤ) := by exact_mod_cast hx1_lt
    have hx1_posZ : (0 : ℤ) < (x1 : ℤ) := by exact_mod_cast hx1
    have hqx1_lt_a : (q0 : ℤ) * (x1 : ℤ) < (a : ℤ) := by
      have hm : (x1 : ℤ) * (q0 : ℤ) < (x0 : ℤ) * (q0 : ℤ) := mul_lt_mul_of_pos_right hx1_ltZ hq0_posZ
      linarith only [hm, hdm0, hx1_posZ]
    have hm1 : (q0 : ℤ) * ((q0 : ℤ) * (h0 : ℤ)) < (q0 : ℤ) * ((d0 : ℤ) * (x1 : ℤ)) :=
      mul_lt_mul_of_pos_left hd0x1_gt hq0_posZ
    have hm2 : (d0 : ℤ) * ((q0 : ℤ) * (x1 : ℤ)) < (d0 : ℤ) * (a : ℤ) :=
      mul_lt_mul_of_pos_left hqx1_lt_a (by positivity)
    calc (q0 : ℤ) ^ 2 * (h0 : ℤ)
        = (q0 : ℤ) * ((q0 : ℤ) * (h0 : ℤ)) := by ring
      _ < (q0 : ℤ) * ((d0 : ℤ) * (x1 : ℤ)) := hm1
      _ = (d0 : ℤ) * ((q0 : ℤ) * (x1 : ℤ)) := by ring
      _ < (d0 : ℤ) * (a : ℤ) := hm2
  have hfinalZ : (q0 : ℤ) ^ 3 < (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (a : ℤ) := by
    have hq0sq_pos : (0 : ℤ) < (q0 : ℤ) ^ 2 := by positivity
    have hcoef_pos : (0 : ℤ) < (d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ) := by positivity
    have hm1 : (q0 : ℤ) ^ 2 * (q0 : ℤ) <
        (q0 : ℤ) ^ 2 * (((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h0 : ℤ)) :=
      mul_lt_mul_of_pos_left hq0_lt_h0 hq0sq_pos
    have hm2 : ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((q0 : ℤ) ^ 2 * (h0 : ℤ)) <
        ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((d0 : ℤ) * (a : ℤ)) :=
      mul_lt_mul_of_pos_left hd0a_gt hcoef_pos
    calc (q0 : ℤ) ^ 3
        = (q0 : ℤ) ^ 2 * (q0 : ℤ) := by ring
      _ < (q0 : ℤ) ^ 2 * (((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (h0 : ℤ)) := hm1
      _ = ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((q0 : ℤ) ^ 2 * (h0 : ℤ)) := by ring
      _ < ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * ((d0 : ℤ) * (a : ℤ)) := hm2
      _ = (d0 : ℤ) * ((d0 : ℤ) * (d1 : ℤ) + (d1 : ℤ) ^ 2 + (d2 : ℤ)) * (a : ℤ) := by ring
  exact_mod_cast hfinalZ

lemma pierce_no_three_small_d (a x0 : ℕ) (hx0 : 0 < x0) (hq0 : 4 ≤ a / x0)
    (hx1 : 0 < a % x0) (hx2 : 0 < a % (a % x0)) (hx3 : 0 < a % (a % (a % x0)))
    (ht0 : 2 * (x0 - a % x0) < x0) (ht1 : 2 * (a % x0 - a % (a % x0)) < a % x0) :
    let x1 := a % x0
    let x2 := a % x1
    let x3 := a % x2
    let d0 := a / x1 - a / x0
    let d1 := a / x2 - a / x1
    let d2 := a / x3 - a / x2
    ¬ (18 * d0 ^ 3 * a ≤ (a / x0) ^ 3 ∧
        18 * d1 ^ 3 * a ≤ (a / x1) ^ 3 ∧
        18 * d2 ^ 3 * a ≤ (a / x2) ^ 3) := by
  dsimp only
  rintro ⟨hb0, hb1, hb2⟩
  set x1 := a % x0
  set x2 := a % x1
  set x3 := a % x2
  set q0 := a / x0
  set q1 := a / x1
  set q2 := a / x2
  set d0 := q1 - q0
  set d1 := q2 - q1
  set d2 := a / x3 - q2
  have hlt := pierce_three_step_q_cube_lt a x0 hx0 (by omega) hx1 hx2 hx3
  change q0 ^ 3 < d0 * (d0 * d1 + d1 ^ 2 + d2) * a at hlt
  have hd0 : 1 ≤ d0 := by
    have hqlt := (pierce_two_step_eq a x0 hx0 hx1).1
    change q0 < q1 at hqlt
    omega
  have h18a : 18 * a ≤ q0 ^ 3 := by
    have h1 : 1 ≤ d0 ^ 3 := Nat.one_le_pow 3 d0 hd0
    have h2 : 18 * a ≤ 18 * d0 ^ 3 * a := by
      have : 18 * 1 * a ≤ 18 * d0 ^ 3 * a :=
        Nat.mul_le_mul_right a (Nat.mul_le_mul_left 18 h1)
      simpa using this
    exact le_trans h2 hb0
  have hq1_le2 : q1 ≤ 2 * q0 + 1 := by
    have hdm0 : x0 * q0 + x1 = a := Nat.div_add_mod a x0
    have hx1_lt : x1 < x0 := Nat.mod_lt a hx0
    have hdm1 : x1 * q1 + x2 = a := Nat.div_add_mod a x1
    have hx0_lt : x0 < 2 * x1 := by omega
    have hmul : x1 * q1 < x1 * (2 * q0 + 2) := by nlinarith
    have hq1_lt : q1 < 2 * q0 + 2 := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hq1_le : q1 ≤ 3 * q0 := by omega
  have hq2_le : q2 ≤ 5 * q0 := by
    have hdm1 : x1 * q1 + x2 = a := Nat.div_add_mod a x1
    have hx2_lt : x2 < x1 := Nat.mod_lt a hx1
    have hdm2 : x2 * q2 + x3 = a := Nat.div_add_mod a x2
    have hx1_lt2 : x1 < 2 * x2 := by omega
    have hmul : x2 * q2 < x2 * (2 * q1 + 2) := by nlinarith
    have hq2_lt : q2 < 2 * q1 + 2 := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hb1' : 18 * d1 ^ 3 * a ≤ 27 * q0 ^ 3 := by
    have : q1 ^ 3 ≤ (3 * q0) ^ 3 := Nat.pow_le_pow_left hq1_le 3
    have h3 : (3 * q0) ^ 3 = 27 * q0 ^ 3 := by ring
    omega
  have hb2' : 18 * d2 ^ 3 * a ≤ 125 * q0 ^ 3 := by
    have : q2 ^ 3 ≤ (5 * q0) ^ 3 := Nat.pow_le_pow_left hq2_le 3
    have h5 : (5 * q0) ^ 3 = 125 * q0 ^ 3 := by ring
    omega
  have hc1 : 18 * d0 ^ 2 * d1 * a ≤ 3 * q0 ^ 3 := by
    by_contra h
    have hgt : 3 * q0 ^ 3 < 18 * d0 ^ 2 * d1 * a := by omega
    have hcube : (3 * q0 ^ 3) ^ 3 < (18 * d0 ^ 2 * d1 * a) ^ 3 :=
      Nat.pow_lt_pow_left hgt (by decide)
    have hprod : (18 * d0 ^ 3 * a) ^ 2 * (18 * d1 ^ 3 * a) ≤ (q0 ^ 3) ^ 2 * (27 * q0 ^ 3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hb0 2) hb1'
    have heqL : (18 * d0 ^ 2 * d1 * a) ^ 3 = (18 * d0 ^ 3 * a) ^ 2 * (18 * d1 ^ 3 * a) := by ring
    have heqR : (3 * q0 ^ 3) ^ 3 = (q0 ^ 3) ^ 2 * (27 * q0 ^ 3) := by ring
    omega
  have hc2 : 18 * d0 * d1 ^ 2 * a ≤ 9 * q0 ^ 3 := by
    by_contra h
    have hgt : 9 * q0 ^ 3 < 18 * d0 * d1 ^ 2 * a := by omega
    have hcube : (9 * q0 ^ 3) ^ 3 < (18 * d0 * d1 ^ 2 * a) ^ 3 :=
      Nat.pow_lt_pow_left hgt (by decide)
    have hprod : (18 * d0 ^ 3 * a) * (18 * d1 ^ 3 * a) ^ 2 ≤ q0 ^ 3 * (27 * q0 ^ 3) ^ 2 :=
      Nat.mul_le_mul hb0 (Nat.pow_le_pow_left hb1' 2)
    have heqL : (18 * d0 * d1 ^ 2 * a) ^ 3 = (18 * d0 ^ 3 * a) * (18 * d1 ^ 3 * a) ^ 2 := by ring
    have heqR : (9 * q0 ^ 3) ^ 3 = q0 ^ 3 * (27 * q0 ^ 3) ^ 2 := by ring
    omega
  have hc3 : 18 * d0 * d2 * a ≤ 5 * q0 ^ 3 := by
    by_contra h
    have hgt : 5 * q0 ^ 3 < 18 * d0 * d2 * a := by omega
    have hcube : (5 * q0 ^ 3) ^ 3 < (18 * d0 * d2 * a) ^ 3 :=
      Nat.pow_lt_pow_left hgt (by decide)
    have hprod : (18 * d0 ^ 3 * a) * (18 * d2 ^ 3 * a) * (18 * a) ≤
        q0 ^ 3 * (125 * q0 ^ 3) * q0 ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul hb0 hb2') h18a
    have heqL : (18 * d0 * d2 * a) ^ 3 = (18 * d0 ^ 3 * a) * (18 * d2 ^ 3 * a) * (18 * a) := by ring
    have heqR : (5 * q0 ^ 3) ^ 3 = q0 ^ 3 * (125 * q0 ^ 3) * q0 ^ 3 := by ring
    omega
  have hsum : 18 * (d0 * (d0 * d1 + d1 ^ 2 + d2) * a) =
      18 * d0 ^ 2 * d1 * a + 18 * d0 * d1 ^ 2 * a + 18 * d0 * d2 * a := by ring
  omega

lemma pierce_small_h_implies_small_d (a x : ℕ) (hx : 0 < x) (hsq : x ^ 2 ≤ a)
    (hr : 0 < a % x) (htiny : 2 * (x - a % x) < x)
    (hsm : 1152 * (x - a % x) ^ 3 * a ≤ x ^ 3) :
    18 * (a / (a % x) - a / x) ^ 3 * a ≤ (a / x) ^ 3 := by
  set r := a % x
  set q := a / x
  set h := x - r
  set d := a / r - q
  have hrx : r < x := Nat.mod_lt a hx
  have htwo2 : q * h + (r - a % r) = d * r := (pierce_two_step_eq a x hx hr).2
  have hq_ge_x : x ≤ q := by
    have : x * x ≤ a := by simpa [pow_two] using hsq
    exact (Nat.le_div_iff_mul_le hx).mpr this
  have hd_ge2 : 2 ≤ d := by
    have hr2_lt : a % r < r := Nat.mod_lt a hr
    have hh1 : 1 ≤ h := by omega
    have hqh_gt_r : r < q * h := by
      have hm1 : x ≤ q * h := by
        have : x * 1 ≤ q * h := Nat.mul_le_mul hq_ge_x hh1
        simpa using this
      omega
    have hm2 : r < d * r := by omega
    have : 1 < d := by
      by_contra hle
      have : d ≤ 1 := by omega
      have : d * r ≤ 1 * r := Nat.mul_le_mul_right r this
      omega
    omega
  have hdx_lt : d * x < 4 * q * h := by
    have hr2_lt : a % r < r := Nat.mod_lt a hr
    have hd1_r : (d - 1) * r ≤ q * h := by
      have hsub : (d - 1) * r + r = d * r := by
        have : d - 1 + 1 = d := by omega
        calc (d - 1) * r + r = (d - 1 + 1) * r := by ring
          _ = d * r := by rw [this]
      omega
    have hdr_le : d * r ≤ 2 * q * h := by
      have hle : d ≤ 2 * (d - 1) := by omega
      have hmul : d * r ≤ 2 * (d - 1) * r := Nat.mul_le_mul_right r hle
      linarith
    have hx_lt_2r : x < 2 * r := by omega
    have hmul2 : d * x < d * (2 * r) := Nat.mul_lt_mul_of_pos_left hx_lt_2r (by omega)
    linarith
  have hpow : (d * x) ^ 3 ≤ (4 * q * h) ^ 3 := Nat.pow_le_pow_left (le_of_lt hdx_lt) 3
  have hmul : 18 * (d * x) ^ 3 * a ≤ 18 * (4 * q * h) ^ 3 * a :=
    Nat.mul_le_mul_right a (Nat.mul_le_mul_left 18 hpow)
  have h1 : 18 * (4 * q * h) ^ 3 * a = q ^ 3 * (1152 * h ^ 3 * a) := by ring
  have h2 : q ^ 3 * (1152 * h ^ 3 * a) ≤ q ^ 3 * x ^ 3 := Nat.mul_le_mul_left _ hsm
  have h3 : 18 * (d * x) ^ 3 * a = (18 * d ^ 3 * a) * x ^ 3 := by ring
  have h4 : (18 * d ^ 3 * a) * x ^ 3 ≤ q ^ 3 * x ^ 3 := by omega
  have hx3_pos : 0 < x ^ 3 := by positivity
  exact Nat.le_of_mul_le_mul_right h4 hx3_pos

lemma gcd_mul_dvd_mul_gcd_self (u v w : ℕ) :
    Nat.gcd (u * v) w ∣ Nat.gcd u w * Nat.gcd v w := by
  have hz : ((Nat.gcd (u * v) w : ℕ) : ℤ) ∣ ((Nat.gcd u w * Nat.gcd v w : ℕ) : ℤ) := by
    have h1 : (Nat.gcd u w : ℤ) = (u : ℤ) * Nat.gcdA u w + (w : ℤ) * Nat.gcdB u w :=
      Nat.gcd_eq_gcd_ab u w
    have h2 : (Nat.gcd v w : ℤ) = (v : ℤ) * Nat.gcdA v w + (w : ℤ) * Nat.gcdB v w :=
      Nat.gcd_eq_gcd_ab v w
    have hduv : ((Nat.gcd (u * v) w : ℕ) : ℤ) ∣ (u : ℤ) * (v : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left (u * v) w
    have hdw : ((Nat.gcd (u * v) w : ℕ) : ℤ) ∣ (w : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right (u * v) w
    have hmul : ((Nat.gcd u w * Nat.gcd v w : ℕ) : ℤ) =
        (u : ℤ) * (v : ℤ) * (Nat.gcdA u w * Nat.gcdA v w) +
        (w : ℤ) * ((u : ℤ) * Nat.gcdA u w * Nat.gcdB v w +
          (v : ℤ) * Nat.gcdB u w * Nat.gcdA v w +
          (w : ℤ) * Nat.gcdB u w * Nat.gcdB v w) := by
      push_cast
      rw [h1, h2]
      ring
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_left hduv _) (dvd_mul_of_dvd_left hdw _)
  exact Int.ofNat_dvd.mp hz

lemma gcd_prod_dvd_prod_gcd (S : Finset ℕ) (x : ℕ) :
    Nat.gcd (∏ y ∈ S, y) x ∣ ∏ y ∈ S, Nat.gcd y x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := gcd_mul_dvd_mul_gcd_self a (∏ y ∈ S, y) x
    exact dvd_trans h1 (Nat.mul_dvd_mul_left (Nat.gcd a x) ih)

lemma prod_le_diam_pow_mul_of_dvd (S : Finset ℕ) (D M : ℕ) (hM : 0 < M) (hD : 1 ≤ D)
    (hdvd : ∀ y ∈ S, y ∣ M)
    (hdiam : ∀ y ∈ S, ∀ z ∈ S, y - z ≤ D) :
    ∏ y ∈ S, y ≤ D ^ (S.card * S.card) * M := by
  classical
  have hmain : ∀ T : Finset ℕ, (∀ y ∈ T, y ∣ M) → (∀ y ∈ T, ∀ z ∈ T, y - z ≤ D) →
      ∃ L : ℕ, L ∣ M ∧ L ∣ ∏ y ∈ T, y ∧ ∏ y ∈ T, y ≤ D ^ (T.card * T.card) * L := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨1, one_dvd M, dvd_refl 1, by simp⟩
    | @insert x T hx ih =>
      intro hdvdT hdiamT
      obtain ⟨L, hLM, hLprod, hbound⟩ :=
        ih (fun y hy => hdvdT y (Finset.mem_insert_of_mem hy))
          (fun y hy z hz => hdiamT y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz))
      refine ⟨Nat.lcm L x, Nat.lcm_dvd hLM (hdvdT x (Finset.mem_insert_self x T)), ?_, ?_⟩
      · rw [Finset.prod_insert hx]
        exact Nat.lcm_dvd (dvd_mul_of_dvd_right hLprod x) (dvd_mul_right x _)
      · have hgcd_dvd_prod : Nat.gcd L x ∣ ∏ y ∈ T, Nat.gcd y x := by
          have h1 : Nat.gcd L x ∣ Nat.gcd (∏ y ∈ T, y) x :=
            Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left L x) hLprod) (Nat.gcd_dvd_right L x)
          exact dvd_trans h1 (gcd_prod_dvd_prod_gcd T x)
        have hprod_gcd_pos : 0 < ∏ y ∈ T, Nat.gcd y x := by
          apply Finset.prod_pos
          intro y hy
          have hypos : 0 < y := Nat.pos_of_dvd_of_pos (hdvdT y (Finset.mem_insert_of_mem hy)) hM
          exact Nat.gcd_pos_of_pos_left x hypos
        have hgcd_le_D : ∀ y ∈ T, Nat.gcd y x ≤ D := by
          intro y hy
          have hne : y ≠ x := fun heq => hx (heq ▸ hy)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hdsub : Nat.gcd y x ∣ x - y :=
              Nat.dvd_sub (Nat.gcd_dvd_right y x) (Nat.gcd_dvd_left y x)
            have hle1 : Nat.gcd y x ≤ x - y := Nat.le_of_dvd (by omega) hdsub
            have hle2 : x - y ≤ D :=
              hdiamT x (Finset.mem_insert_self x T) y (Finset.mem_insert_of_mem hy)
            omega
          · have hdsub : Nat.gcd y x ∣ y - x :=
              Nat.dvd_sub (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
            have hle1 : Nat.gcd y x ≤ y - x := Nat.le_of_dvd (by omega) hdsub
            have hle2 : y - x ≤ D :=
              hdiamT y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self x T)
            omega
        have hprod_gcd_le : ∏ y ∈ T, Nat.gcd y x ≤ D ^ T.card := by
          calc ∏ y ∈ T, Nat.gcd y x
              ≤ ∏ _y ∈ T, D := Finset.prod_le_prod' (fun y hy => hgcd_le_D y hy)
            _ = D ^ T.card := by rw [Finset.prod_const]
        have hgcd_le : Nat.gcd L x ≤ D ^ T.card :=
          le_trans (Nat.le_of_dvd hprod_gcd_pos hgcd_dvd_prod) hprod_gcd_le
        have hLx_le : L * x ≤ D ^ T.card * Nat.lcm L x := by
          rw [← Nat.gcd_mul_lcm L x]
          exact Nat.mul_le_mul_right (Nat.lcm L x) hgcd_le
        have hexp_le : T.card * T.card + T.card ≤ (T.card + 1) * (T.card + 1) := by nlinarith
        have hpow_le : D ^ (T.card * T.card + T.card) ≤ D ^ ((T.card + 1) * (T.card + 1)) :=
          Nat.pow_le_pow_right hD hexp_le
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        calc x * ∏ y ∈ T, y
            ≤ x * (D ^ (T.card * T.card) * L) := Nat.mul_le_mul_left x hbound
          _ = D ^ (T.card * T.card) * (L * x) := by ring
          _ ≤ D ^ (T.card * T.card) * (D ^ T.card * Nat.lcm L x) :=
              Nat.mul_le_mul_left _ hLx_le
          _ = D ^ (T.card * T.card + T.card) * Nat.lcm L x := by rw [pow_add]; ring
          _ ≤ D ^ ((T.card + 1) * (T.card + 1)) * Nat.lcm L x :=
              Nat.mul_le_mul_right _ hpow_le
  obtain ⟨L, hLM, _, hbound⟩ := hmain S hdvd hdiam
  exact le_trans hbound (Nat.mul_le_mul_left _ (Nat.le_of_dvd hM hLM))

lemma iter_drop_le_mul (a b k H : ℕ) :
    ∀ j : ℕ, (∀ i < j, 0 < (fun y => if y = 0 then 0 else a % y)^[k + i] b ∧
      (fun y => if y = 0 then 0 else a % y)^[k + i] b -
        a % (fun y => if y = 0 then 0 else a % y)^[k + i] b ≤ H) →
    (fun y => if y = 0 then 0 else a % y)^[k] b -
      (fun y => if y = 0 then 0 else a % y)^[k + j] b ≤ j * H := by
  let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hsteps
    have hprev := ih (fun i hi => hsteps i (by omega))
    have hlast := hsteps j (by omega)
    have hsucc : iter (k + (j + 1)) = a % iter (k + j) := by
      have : k + (j + 1) = (k + j) + 1 := by omega
      rw [this]
      exact iter_step_succ_of_pos a b (k + j) hlast.1
    have hle1 : iter (k + (j + 1)) ≤ iter (k + j) :=
      iter_step_antitone a b (k + j) (k + (j + 1)) (by omega)
    have hle2 : iter (k + j) ≤ iter k :=
      iter_step_antitone a b k (k + j) (by omega)
    have hstep_drop : iter (k + j) - iter (k + (j + 1)) ≤ H := by
      rw [hsucc]; exact hlast.2
    have hmul : (j + 1) * H = j * H + H := by ring
    change iter k - iter (k + j) ≤ j * H at hprev
    change iter k - iter (k + (j + 1)) ≤ (j + 1) * H
    omega

lemma pierce_bounded_drop_exclusion (a b k H m : ℕ) (hH : 1 ≤ H) (hm : 2 ≤ m)
    (hrun : ∀ j ≤ H * m,
      let x := (fun y => if y = 0 then 0 else a % y)^[k + j] b
      0 < x ∧ x - a % x ≤ H) :
    let x0 := (fun y => if y = 0 then 0 else a % y)^[k] b
    let D := H ^ 2 * m
    (x0 - D) ^ (m + 1) ≤ D ^ ((m + 1) * (m + 1)) * (a + H) := by
  classical
  let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let D := H ^ 2 * m
  have hD1 : 1 ≤ D := by
    change 1 ≤ H ^ 2 * m
    have : 1 ≤ H ^ 2 := by nlinarith
    nlinarith
  let f : ℕ → ℕ := fun j => iter (k + j) - a % iter (k + j)
  have hmaps : ∀ j ∈ Finset.range (H * m + 1), f j ∈ Finset.Icc 1 H := by
    intro j hj
    have hjle : j ≤ H * m := by
      have := Finset.mem_range.mp hj
      omega
    have hst := hrun j hjle
    have hmod_lt : a % iter (k + j) < iter (k + j) := Nat.mod_lt a hst.1
    rw [Finset.mem_Icc]
    exact ⟨by dsimp only [f]; omega, hst.2⟩
  have hcard_lt : (Finset.Icc 1 H).card * m < (Finset.range (H * m + 1)).card := by
    rw [Nat.card_Icc, Finset.card_range]
    have : H + 1 - 1 = H := by omega
    rw [this]
    omega
  obtain ⟨h, hh_mem, hfib_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard_lt
  have hh_bounds := Finset.mem_Icc.mp hh_mem
  let F := (Finset.range (H * m + 1)).filter (fun j => f j = h)
  have hF_ge : m + 1 ≤ F.card := by
    change m < F.card at hfib_gt
    omega
  let Y := F.image (fun j => iter (k + j))
  have hinj : Set.InjOn (fun j => iter (k + j)) (F : Set ℕ) := by
    intro i hi j hj heq
    have hi_le : i ≤ H * m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    have hj_le : j ≤ H * m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hst := iter_step_strict_anti a b (k + i) (k + j) (by omega) (hrun i hi_le).1
      dsimp only [iter] at heq
      omega
    · have hst := iter_step_strict_anti a b (k + j) (k + i) (by omega) (hrun j hj_le).1
      dsimp only [iter] at heq
      omega
  have hY_card : Y.card = F.card := Finset.card_image_of_injOn hinj
  obtain ⟨Y', hY'_sub, hY'_card⟩ := Finset.exists_subset_card_eq (by omega : m + 1 ≤ Y.card)
  have hY'_dvd : ∀ y ∈ Y', y ∣ a + h := by
    intro y hy
    have hyY := hY'_sub hy
    obtain ⟨j, hjF, hj_eq⟩ := Finset.mem_image.mp hyY
    have hj_filt := Finset.mem_filter.mp hjF
    have hj_le : j ≤ H * m := by
      have := Finset.mem_range.mp hj_filt.1
      omega
    have hxj_pos : 0 < iter (k + j) := (hrun j hj_le).1
    have hfj : iter (k + j) - a % iter (k + j) = h := hj_filt.2
    have hmod_lt : a % iter (k + j) < iter (k + j) := Nat.mod_lt a hxj_pos
    have hdm : iter (k + j) * (a / iter (k + j)) + a % iter (k + j) = a :=
      Nat.div_add_mod a (iter (k + j))
    refine ⟨a / iter (k + j) + 1, ?_⟩
    rw [← hj_eq]
    have hmul : iter (k + j) * (a / iter (k + j) + 1) =
        iter (k + j) * (a / iter (k + j)) + iter (k + j) := by ring
    omega
  have hY'_range : ∀ y ∈ Y', iter k - D ≤ y ∧ y ≤ iter k := by
    intro y hy
    have hyY := hY'_sub hy
    obtain ⟨j, hjF, hj_eq⟩ := Finset.mem_image.mp hyY
    have hj_le : j ≤ H * m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hjF).1
      omega
    have hdrop := iter_drop_le_mul a b k H j (fun i hi => hrun i (by omega))
    change iter k - iter (k + j) ≤ j * H at hdrop
    have hjH_le : j * H ≤ D := by
      have h1 : j * H ≤ (H * m) * H := Nat.mul_le_mul_right H hj_le
      have h2 : (H * m) * H = H ^ 2 * m := by ring
      omega
    have hle_k : iter (k + j) ≤ iter k := iter_step_antitone a b k (k + j) (by omega)
    rw [← hj_eq]
    exact ⟨by omega, hle_k⟩
  have hY'_diam : ∀ y ∈ Y', ∀ z ∈ Y', y - z ≤ D := by
    intro y hy z hz
    have hyb := hY'_range y hy
    have hzb := hY'_range z hz
    omega
  have hlcm := prod_le_diam_pow_mul_of_dvd Y' D (a + h) (by omega) hD1 hY'_dvd hY'_diam
  rw [hY'_card] at hlcm
  have hlow : (iter k - D) ^ (m + 1) ≤ ∏ y ∈ Y', y := by
    calc (iter k - D) ^ (m + 1)
        = (iter k - D) ^ Y'.card := by rw [hY'_card]
      _ = ∏ _y ∈ Y', (iter k - D) := by rw [Finset.prod_const]
      _ ≤ ∏ y ∈ Y', y := Finset.prod_le_prod' (fun y hy => (hY'_range y hy).1)
  have haH : a + h ≤ a + H := by omega
  exact le_trans hlow (le_trans hlcm (Nat.mul_le_mul_left _ haH))

lemma card_cross_pow_le_one (a b m B : ℕ) :
    ((Finset.range b).filter (fun e =>
      let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
      0 < e ∧ (iter e) ^ m ≤ B ∧ B < (iter (e - 1)) ^ m)).card ≤ 1 := by
  let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let Scross := (Finset.range b).filter (fun e =>
    0 < e ∧ (iter e) ^ m ≤ B ∧ B < (iter (e - 1)) ^ m)
  change Scross.card ≤ 1
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  simp only [Scross, Finset.mem_filter] at he1 he2
  rcases he1 with ⟨_, _, hle1, hgt1⟩
  rcases he2 with ⟨_, _, hle2, hgt2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : iter (e2 - 1) ≤ iter e1 := iter_step_antitone a b e1 (e2 - 1) (by omega)
    have hpow : (iter (e2 - 1)) ^ m ≤ (iter e1) ^ m := Nat.pow_le_pow_left hanti m
    omega
  · have hanti : iter (e1 - 1) ≤ iter e2 := iter_step_antitone a b e2 (e1 - 1) (by omega)
    have hpow : (iter (e1 - 1)) ^ m ≤ (iter e2) ^ m := Nat.pow_le_pow_left hanti m
    omega

lemma card_cross_val_le_one (a b v : ℕ) :
    ((Finset.range b).filter (fun e =>
      let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
      0 < e ∧ iter e ≤ v ∧ v < iter (e - 1))).card ≤ 1 := by
  let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let Scross := (Finset.range b).filter (fun e =>
    0 < e ∧ iter e ≤ v ∧ v < iter (e - 1))
  change Scross.card ≤ 1
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  simp only [Scross, Finset.mem_filter] at he1 he2
  rcases he1 with ⟨_, _, hle1, hgt1⟩
  rcases he2 with ⟨_, _, hle2, hgt2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : iter (e2 - 1) ≤ iter e1 := iter_step_antitone a b e1 (e2 - 1) (by omega)
    omega
  · have hanti : iter (e1 - 1) ≤ iter e2 := iter_step_antitone a b e2 (e1 - 1) (by omega)
    omega

theorem main : H1 → H2 → H3 → OMA.R_mo_164129_R1.H1 := by
  intro hH1
  rintro ⟨H2v, hH2v, C2, hC2⟩ ⟨H3v, hH3v, C3, hC3⟩
  set H := max H2v H3v
  have hH1_ge : 1 ≤ H := le_trans hH2v (le_max_left H2v H3v)
  obtain ⟨m, hm2, C1, hC1⟩ := hH1 H hH1_ge
  set D := H ^ 2 * m
  set K := D ^ ((m + 1) * (m + 1))
  set A0 := max H (max ((2 * D) ^ m) ((2 ^ (m + 2) * K) ^ m))
  refine ⟨A0 + 2 + C1 + 2 * (4 + C3) + (H * m + 1) * (4 + C2 + C3), ?_⟩
  intro a b ha hb1 hba
  set L := Nat.log 2 a
  let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let S := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 2 ≤ a ∧ (iter k - a % iter k) * L < iter k)
  change S.card ≤ (A0 + 2 + C1 + 2 * (4 + C3) + (H * m + 1) * (4 + C2 + C3)) * L ^ 2
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith
  by_cases ha_small : a < A0
  · have hSb : S.card ≤ b := by
      calc S.card ≤ (Finset.range b).card := Finset.card_filter_le _ _
        _ = b := Finset.card_range b
    have hA0_le : A0 ≤ A0 * L ^ 2 := Nat.le_mul_of_pos_right A0 (by omega)
    have hC_le : A0 * L ^ 2 ≤ (A0 + 2 + C1 + 2 * (4 + C3) + (H * m + 1) * (4 + C2 + C3)) * L ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have ha_ge : A0 ≤ a := by omega
    set T := 1152 * H ^ 3 * a
    let Snl := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 2 ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
        a % iter k ≤ (a % iter k - a % (a % iter k)) * L)
    let S2 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
        (a % iter k - a % (a % iter k)) * L < a % iter k ∧
        H < iter k - a % iter k)
    let S3 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (iter k - a % iter k) * L < iter k ∧
        (a % iter k - a % (a % iter k)) * L < a % iter k ∧
        H < iter k - a % iter k ∧ (iter k) ^ 3 < 1152 * (iter k - a % iter k) ^ 3 * a)
    let S3poly := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ T ≤ (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
        (iter k - a % iter k) * L < iter k ∧
        (a % iter k - a % (a % iter k)) * L < a % iter k ∧
        1152 * (iter k - a % iter k) ^ 3 * a ≤ (iter k) ^ 3)
    let S1bot := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ m ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
        (a % iter k - a % (a % iter k)) * L < a % iter k ∧
        iter k - a % iter k ≤ H)
    let S1bulk := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 2 ≤ a ∧ a < (iter k) ^ m ∧ (iter k) ^ 3 < T ∧
        (iter k - a % iter k) * L < iter k ∧
        (a % iter k - a % (a % iter k)) * L < a % iter k ∧
        iter k - a % iter k ≤ H)
    let ScrossT := (Finset.range b).filter (fun e =>
      0 < e ∧ (iter e) ^ 3 < T ∧ T ≤ (iter (e - 1)) ^ 3)
    let ScrossM := (Finset.range b).filter (fun e =>
      0 < e ∧ (iter e) ^ m ≤ a ∧ a < (iter (e - 1)) ^ m)
    let ScrossL := (Finset.range b).filter (fun e =>
      0 < e ∧ iter e ≤ L ^ 2 ∧ L ^ 2 < iter (e - 1))
    let Epoly := ScrossT ∪ (ScrossL ∪ (Snl ∪ S3))
    let Ebulk := ScrossM ∪ (ScrossL ∪ (Snl ∪ (S2 ∪ S3)))
    have hT_gt_a : a < T := by
      have hH3 : 1 ≤ H ^ 3 := Nat.one_le_pow 3 H hH1_ge
      change a < 1152 * H ^ 3 * a
      nlinarith
    have hcover : S ⊆ Snl ∪ (S1bot ∪ (S1bulk ∪ (S3poly ∪ (S2 ∪ S3)))) := by
      intro k hk
      simp only [S, Finset.mem_filter] at hk
      rcases hk with ⟨hkb, hbot, hsq, htiny⟩
      by_cases hnl : a % iter k ≤ (a % iter k - a % (a % iter k)) * L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hbot, hsq, htiny, hnl⟩)
      · apply Finset.mem_union_right
        have hnl' : (a % iter k - a % (a % iter k)) * L < a % iter k := by omega
        by_cases hcub : (iter k) ^ 3 ≤ a
        · by_cases hsm : iter k - a % iter k ≤ H
          · by_cases hbotm : (iter k) ^ m ≤ a
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hkb, hbot, hbotm, htiny, hnl', hsm⟩)
            · apply Finset.mem_union_right
              exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hkb, hbot, hsq, by omega, by omega, htiny, hnl', hsm⟩)
          · apply Finset.mem_union_right
            apply Finset.mem_union_right
            apply Finset.mem_union_right
            exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hkb, hbot, hcub, htiny, hnl', by omega⟩)
        · have ha_lt_cub : a < (iter k) ^ 3 := by omega
          by_cases hgeT : T ≤ (iter k) ^ 3
          · by_cases hpoly : 1152 * (iter k - a % iter k) ^ 3 * a ≤ (iter k) ^ 3
            · apply Finset.mem_union_right
              apply Finset.mem_union_right
              exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hkb, hbot, hgeT, hsq, htiny, hnl', hpoly⟩)
            · have hpoly' : (iter k) ^ 3 < 1152 * (iter k - a % iter k) ^ 3 * a := by omega
              have hbig : H < iter k - a % iter k := by
                by_contra hle
                have hpow : (iter k - a % iter k) ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left (by omega) 3
                have hmul : 1152 * (iter k - a % iter k) ^ 3 * a ≤ T :=
                  Nat.mul_le_mul_right a (Nat.mul_le_mul_left 1152 hpow)
                omega
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hkb, hbot, ha_lt_cub, hsq, htiny, hnl', hbig, hpoly'⟩)
          · have hltT : (iter k) ^ 3 < T := by omega
            by_cases hsm : iter k - a % iter k ≤ H
            · by_cases hbotm : (iter k) ^ m ≤ a
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hkb, hbot, hbotm, htiny, hnl', hsm⟩)
              · apply Finset.mem_union_right
                exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hkb, hbot, hsq, by omega, hltT, htiny, hnl', hsm⟩)
            · have hbig : H < iter k - a % iter k := by omega
              have hpoly' : (iter k) ^ 3 < 1152 * (iter k - a % iter k) ^ 3 * a := by
                have hpow : H ^ 3 < (iter k - a % iter k) ^ 3 := Nat.pow_lt_pow_left hbig (by decide)
                have hmul : T < 1152 * (iter k - a % iter k) ^ 3 * a :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow (by decide)) (by omega)
                omega
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hkb, hbot, ha_lt_cub, hsq, htiny, hnl', hbig, hpoly'⟩)
    -- Step A: Eliminate S3poly via pierce_no_three_small_d + pierce_small_h_implies_small_d!
    have hpoly_sub : S3poly ⊆ (Finset.Icc 1 2).biUnion (fun t => Epoly.image (fun e => e - t)) := by
      intro k hk
      have hnot3 : ¬ (k + 1 ∈ S3poly ∧ k + 2 ∈ S3poly) := by
        rintro ⟨hk1, hk2⟩
        have hm0 := Finset.mem_filter.mp hk
        have hm1 := Finset.mem_filter.mp hk1
        have hm2 := Finset.mem_filter.mp hk2
        rcases hm0 with ⟨_, hbot0, _, hsq0, htiny0, _, hsm0⟩
        rcases hm1 with ⟨_, hbot1, _, hsq1, htiny1, _, hsm1⟩
        rcases hm2 with ⟨_, hbot2, _, hsq2, htiny2, _, hsm2⟩
        have hx0_pos : 0 < iter k := by omega
        have hx1_pos : 0 < iter (k + 1) := by omega
        have hx2_pos : 0 < iter (k + 2) := by omega
        have hx1_eq : iter (k + 1) = a % iter k := iter_step_succ_of_pos a b k hx0_pos
        have hx2_eq : iter (k + 2) = a % (a % iter k) := by
          have hstep2 : iter ((k + 1) + 1) = a % iter (k + 1) :=
            iter_step_succ_of_pos a b (k + 1) hx1_pos
          have hk2eq : k + 2 = (k + 1) + 1 := rfl
          rw [hk2eq, hstep2, hx1_eq]
        have hx3_pos : 0 < a % (a % (a % iter k)) := by
          rw [← hx2_eq]
          by_contra h0
          have hr0 : a % iter (k + 2) = 0 := by omega
          rw [hr0, Nat.sub_zero] at htiny2
          have : iter (k + 2) * 2 ≤ iter (k + 2) * L := Nat.mul_le_mul_left _ hL2
          omega
        have ht0 : 2 * (iter k - a % iter k) < iter k := by
          have : (iter k - a % iter k) * 2 ≤ (iter k - a % iter k) * L := Nat.mul_le_mul_left _ hL2
          omega
        have ht1 : 2 * (a % iter k - a % (a % iter k)) < a % iter k := by
          rw [← hx1_eq]
          have : (iter (k + 1) - a % iter (k + 1)) * 2 ≤ (iter (k + 1) - a % iter (k + 1)) * L :=
            Nat.mul_le_mul_left _ hL2
          omega
        have ht2 : 2 * (a % (a % iter k) - a % (a % (a % iter k))) < a % (a % iter k) := by
          rw [← hx2_eq]
          have : (iter (k + 2) - a % iter (k + 2)) * 2 ≤ (iter (k + 2) - a % iter (k + 2)) * L :=
            Nat.mul_le_mul_left _ hL2
          omega
        have hq0_ge4 : 4 ≤ a / iter k := by
          have h1 : 4 ≤ iter k := by nlinarith
          have h2 : iter k ≤ a / iter k :=
            (Nat.le_div_iff_mul_le hx0_pos).mpr (by simpa [pow_two] using hsq0)
          omega
        have hd0 := pierce_small_h_implies_small_d a (iter k) hx0_pos hsq0
          (by rw [← hx1_eq]; exact hx1_pos) ht0 hsm0
        have hd1 := pierce_small_h_implies_small_d a (a % iter k)
          (by rw [← hx1_eq]; exact hx1_pos) (by rw [← hx1_eq]; exact hsq1)
          (by rw [← hx2_eq]; exact hx2_pos) ht1 (by rw [← hx1_eq]; exact hsm1)
        have hd2 := pierce_small_h_implies_small_d a (a % (a % iter k))
          (by rw [← hx2_eq]; exact hx2_pos) (by rw [← hx2_eq]; exact hsq2)
          hx3_pos ht2 (by rw [← hx2_eq]; exact hsm2)
        exact pierce_no_three_small_d a (iter k) hx0_pos hq0_ge4
          (by rw [← hx1_eq]; exact hx1_pos) (by rw [← hx2_eq]; exact hx2_pos) hx3_pos
          ht0 ht1 ⟨hd0, hd1, hd2⟩
      have hex : ∃ t, 1 ≤ t ∧ t ≤ 2 ∧ k + t ∉ S3poly ∧ k + (t - 1) ∈ S3poly := by
        by_cases h1 : k + 1 ∈ S3poly
        · exact ⟨2, by omega, by omega, fun h2 => hnot3 ⟨h1, h2⟩, h1⟩
        · exact ⟨1, by omega, by omega, h1, by simpa using hk⟩
      obtain ⟨t, ht1, ht2, htnot, htprev⟩ := hex
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht2⟩, Finset.mem_image.mpr ⟨k + t, ?_, by omega⟩⟩
      have hprev_m := Finset.mem_filter.mp htprev
      rcases hprev_m with ⟨_, hbot_p, hgeT_p, hsq_p, htiny_p, hnext_p, _⟩
      have hxp_pos : 0 < iter (k + (t - 1)) := by omega
      have hrp_pos : 0 < a % iter (k + (t - 1)) := by
        by_contra h0
        have hr0 : a % iter (k + (t - 1)) = 0 := by omega
        rw [hr0, Nat.sub_zero] at htiny_p
        have : iter (k + (t - 1)) * 2 ≤ iter (k + (t - 1)) * L := Nat.mul_le_mul_left _ hL2
        omega
      have hkt_eq : iter (k + t) = a % iter (k + (t - 1)) := by
        have : k + t = (k + (t - 1)) + 1 := by omega
        rw [this]
        exact iter_step_succ_of_pos a b (k + (t - 1)) hxp_pos
      have hxt_pos : 0 < iter (k + t) := by rw [hkt_eq]; exact hrp_pos
      have hkt_mem : k + t ∈ Finset.range b :=
        Finset.mem_range.mpr (lt_of_lt_of_le (lt_P_of_iter_pos a b (k + t) hxt_pos)
          (OMA.R_mo_164129_R1.P_le a b))
      have hxt_lt_xp : iter (k + t) < iter (k + (t - 1)) := by
        rw [hkt_eq]; exact Nat.mod_lt a hxp_pos
      have hsq_t : (iter (k + t)) ^ 2 ≤ a :=
        le_trans (Nat.pow_le_pow_left (le_of_lt hxt_lt_xp) 2) hsq_p
      have htiny_t : (iter (k + t) - a % iter (k + t)) * L < iter (k + t) := by
        rw [hkt_eq]; exact hnext_p
      have hpred : k + t - 1 = k + (t - 1) := by omega
      by_cases hgeT_t : T ≤ (iter (k + t)) ^ 3
      · apply Finset.mem_union_right
        by_cases hbot_t : L ^ 2 < iter (k + t)
        · apply Finset.mem_union_right
          by_cases hnl_t : a % iter (k + t) ≤ (a % iter (k + t) - a % (a % iter (k + t))) * L
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hkt_mem, hbot_t, hsq_t, htiny_t, hnl_t⟩)
          · apply Finset.mem_union_right
            have hnl_t' : (a % iter (k + t) - a % (a % iter (k + t))) * L < a % iter (k + t) := by
              omega
            have hpoly_t' : (iter (k + t)) ^ 3 < 1152 * (iter (k + t) - a % iter (k + t)) ^ 3 * a := by
              by_contra hle
              exact htnot (Finset.mem_filter.mpr
                ⟨hkt_mem, hbot_t, hgeT_t, hsq_t, htiny_t, hnl_t', by omega⟩)
            have hbig_t : H < iter (k + t) - a % iter (k + t) := by
              by_contra hle
              have hpow : (iter (k + t) - a % iter (k + t)) ^ 3 ≤ H ^ 3 :=
                Nat.pow_le_pow_left (by omega) 3
              have hmul : 1152 * (iter (k + t) - a % iter (k + t)) ^ 3 * a ≤ T :=
                Nat.mul_le_mul_right a (Nat.mul_le_mul_left 1152 hpow)
              omega
            exact Finset.mem_filter.mpr
              ⟨hkt_mem, hbot_t, by omega, hsq_t, htiny_t, hnl_t', hbig_t, hpoly_t'⟩
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hkt_mem, by omega, by omega, by rw [hpred]; exact hbot_p⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hkt_mem, by omega, by omega, by rw [hpred]; exact hgeT_p⟩
    -- Step B: Eliminate S1bulk via Pigeonhole + Pairwise-Difference LCM!
    have hbulk_sub : S1bulk ⊆ (Finset.Icc 1 (H * m)).biUnion (fun t => Ebulk.image (fun e => e - t)) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      rcases hk_mem with ⟨_, hbotk, hsqk, hxm, hltTk, htinyk, _, _⟩
      have hnot_all : ¬ ∀ j ≤ H * m, k + j ∈ S1bulk := by
        intro hall
        have hrun : ∀ j ≤ H * m,
            let x := iter (k + j)
            0 < x ∧ x - a % x ≤ H := by
          intro j hj
          have hkj := Finset.mem_filter.mp (hall j hj)
          rcases hkj with ⟨_, hbotj, _, _, _, _, _, hsmj⟩
          exact ⟨by omega, hsmj⟩
        have hexcl := pierce_bounded_drop_exclusion a b k H m hH1_ge hm2 hrun
        change (iter k - D) ^ (m + 1) ≤ K * (a + H) at hexcl
        have hH_le_a : H ≤ a := le_trans (le_max_left _ _) ha_ge
        have h2D_pow : (2 * D) ^ m ≤ a :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_ge
        have h2K_pow : (2 ^ (m + 2) * K) ^ m ≤ a :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_ge
        have h2D_lt_x : 2 * D < iter k := by
          by_contra hle
          have hpow : (iter k) ^ m ≤ (2 * D) ^ m := Nat.pow_le_pow_left (by omega) m
          omega
        have hx_le_2sub : iter k ≤ 2 * (iter k - D) := by omega
        have hx_pow : (iter k) ^ (m + 1) ≤ 2 ^ (m + 2) * K * a := by
          have h1 : (iter k) ^ (m + 1) ≤ (2 * (iter k - D)) ^ (m + 1) :=
            Nat.pow_le_pow_left hx_le_2sub (m + 1)
          rw [mul_pow] at h1
          have h2 : 2 ^ (m + 1) * (iter k - D) ^ (m + 1) ≤ 2 ^ (m + 1) * (K * (a + H)) :=
            Nat.mul_le_mul_left _ hexcl
          have h3 : a + H ≤ 2 * a := by omega
          have h4 : 2 ^ (m + 1) * (K * (a + H)) ≤ 2 ^ (m + 1) * (K * (2 * a)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
          have h5 : 2 ^ (m + 1) * (K * (2 * a)) = 2 ^ (m + 2) * K * a := by
            rw [pow_succ]; ring
          omega
        have ha_lt_rhs : a ^ (m + 1) < (2 ^ (m + 2) * K) ^ m * a ^ m := by
          have h1 : a ^ (m + 1) < ((iter k) ^ m) ^ (m + 1) :=
            Nat.pow_lt_pow_left hxm (by omega)
          have h2 : ((iter k) ^ m) ^ (m + 1) = ((iter k) ^ (m + 1)) ^ m := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          have h3 : ((iter k) ^ (m + 1)) ^ m ≤ (2 ^ (m + 2) * K * a) ^ m :=
            Nat.pow_le_pow_left hx_pow m
          rw [mul_pow] at h3
          omega
        have ha_split : a ^ (m + 1) = a * a ^ m := by rw [pow_succ, mul_comm]
        rw [ha_split] at ha_lt_rhs
        have ha_lt : a < (2 ^ (m + 2) * K) ^ m := Nat.lt_of_mul_lt_mul_right ha_lt_rhs
        omega
      push Not at hnot_all
      have hex_step : ∃ t, 1 ≤ t ∧ t ≤ H * m ∧ k + t ∉ S1bulk ∧ k + (t - 1) ∈ S1bulk := by
        obtain ⟨j, hj, hjn⟩ := hnot_all
        have hstep_ind : ∀ n, n ≤ H * m → k + n ∉ S1bulk →
            ∃ t, 1 ≤ t ∧ t ≤ n ∧ k + t ∉ S1bulk ∧ k + (t - 1) ∈ S1bulk := by
          intro n
          induction n with
          | zero =>
            intro _ h0
            simp only [Nat.add_zero] at h0
            exact absurd hk h0
          | succ n ihn =>
            intro hn hns
            by_cases hprev : k + n ∈ S1bulk
            · exact ⟨n + 1, by omega, le_rfl, hns, hprev⟩
            · obtain ⟨t, ht1, htn, htnot, htprev⟩ := ihn (by omega) hprev
              exact ⟨t, ht1, by omega, htnot, htprev⟩
        obtain ⟨t, ht1, htj, htnot, htprev⟩ := hstep_ind j hj hjn
        exact ⟨t, ht1, by omega, htnot, htprev⟩
      obtain ⟨t, ht1, htHm, htnot, htprev⟩ := hex_step
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, htHm⟩, Finset.mem_image.mpr ⟨k + t, ?_, by omega⟩⟩
      have hprev_m := Finset.mem_filter.mp htprev
      rcases hprev_m with ⟨_, hbot_p, hsq_p, hxm_p, hltT_p, htiny_p, hnext_p, _⟩
      have hxp_pos : 0 < iter (k + (t - 1)) := by omega
      have hrp_pos : 0 < a % iter (k + (t - 1)) := by
        by_contra h0
        have hr0 : a % iter (k + (t - 1)) = 0 := by omega
        rw [hr0, Nat.sub_zero] at htiny_p
        have : iter (k + (t - 1)) * 2 ≤ iter (k + (t - 1)) * L := Nat.mul_le_mul_left _ hL2
        omega
      have hkt_eq : iter (k + t) = a % iter (k + (t - 1)) := by
        have : k + t = (k + (t - 1)) + 1 := by omega
        rw [this]
        exact iter_step_succ_of_pos a b (k + (t - 1)) hxp_pos
      have hxt_pos : 0 < iter (k + t) := by rw [hkt_eq]; exact hrp_pos
      have hkt_mem : k + t ∈ Finset.range b :=
        Finset.mem_range.mpr (lt_of_lt_of_le (lt_P_of_iter_pos a b (k + t) hxt_pos)
          (OMA.R_mo_164129_R1.P_le a b))
      have hxt_lt_xp : iter (k + t) < iter (k + (t - 1)) := by
        rw [hkt_eq]; exact Nat.mod_lt a hxp_pos
      have hsq_t : (iter (k + t)) ^ 2 ≤ a :=
        le_trans (Nat.pow_le_pow_left (le_of_lt hxt_lt_xp) 2) hsq_p
      have hltT_t : (iter (k + t)) ^ 3 < T :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (le_of_lt hxt_lt_xp) 3) hltT_p
      have htiny_t : (iter (k + t) - a % iter (k + t)) * L < iter (k + t) := by
        rw [hkt_eq]; exact hnext_p
      have hpred : k + t - 1 = k + (t - 1) := by omega
      by_cases hxm_t : a < (iter (k + t)) ^ m
      · apply Finset.mem_union_right
        by_cases hbot_t : L ^ 2 < iter (k + t)
        · apply Finset.mem_union_right
          by_cases hnl_t : a % iter (k + t) ≤ (a % iter (k + t) - a % (a % iter (k + t))) * L
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hkt_mem, hbot_t, hsq_t, htiny_t, hnl_t⟩)
          · apply Finset.mem_union_right
            have hnl_t' : (a % iter (k + t) - a % (a % iter (k + t))) * L < a % iter (k + t) := by
              omega
            have hbig_t : H < iter (k + t) - a % iter (k + t) := by
              by_contra hsm_t
              have hsm_t' : iter (k + t) - a % iter (k + t) ≤ H := by omega
              exact htnot (Finset.mem_filter.mpr
                ⟨hkt_mem, hbot_t, hsq_t, hxm_t, hltT_t, htiny_t, hnl_t', hsm_t'⟩)
            by_cases hcub_t : (iter (k + t)) ^ 3 ≤ a
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hkt_mem, hbot_t, hcub_t, htiny_t, hnl_t', hbig_t⟩)
            · have hpoly_t' : (iter (k + t)) ^ 3 < 1152 * (iter (k + t) - a % iter (k + t)) ^ 3 * a := by
                have hpow : H ^ 3 < (iter (k + t) - a % iter (k + t)) ^ 3 :=
                  Nat.pow_lt_pow_left hbig_t (by decide)
                have hmul : T < 1152 * (iter (k + t) - a % iter (k + t)) ^ 3 * a :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow (by decide)) (by omega)
                omega
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hkt_mem, hbot_t, by omega, hsq_t, htiny_t, hnl_t', hbig_t, hpoly_t'⟩)
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hkt_mem, by omega, by omega, by rw [hpred]; exact hbot_p⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hkt_mem, by omega, by omega, by rw [hpred]; exact hxm_p⟩
    have hc_nl : Snl.card ≤ 2 * L ^ 2 := card_next_large_le a b ha hb1 hba
    have hc_crossT : ScrossT.card ≤ 1 := by
      have hsub : ScrossT ⊆ (Finset.range b).filter (fun e =>
          0 < e ∧ (iter e) ^ 3 ≤ T - 1 ∧ T - 1 < (iter (e - 1)) ^ 3) := by
        intro e he
        simp only [ScrossT, Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.1, by omega, by omega⟩
      exact le_trans (Finset.card_le_card hsub) (card_cross_pow_le_one a b 3 (T - 1))
    have hc_crossM : ScrossM.card ≤ 1 := card_cross_pow_le_one a b m a
    have hc_crossL : ScrossL.card ≤ 1 := card_cross_val_le_one a b (L ^ 2)
    have hc_1bot : S1bot.card ≤ C1 * L ^ 2 := hC1 a b ha hb1 hba
    have hc_2 : S2.card ≤ C2 * L ^ 2 := by
      have hsub : S2 ⊆ (Finset.range b).filter (fun k =>
          L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
            (a % iter k - a % (a % iter k)) * L < a % iter k ∧
            H2v < iter k - a % iter k) := by
        intro k hk
        simp only [S2, Finset.mem_filter] at hk ⊢
        rcases hk with ⟨hkb, hbot, hcub, htiny, hnl, hbig⟩
        have hle : H2v ≤ H := le_max_left H2v H3v
        exact ⟨hkb, hbot, hcub, htiny, hnl, by omega⟩
      exact le_trans (Finset.card_le_card hsub) (hC2 a b ha hb1 hba)
    have hc_3 : S3.card ≤ C3 * L ^ 2 := by
      have hsub : S3 ⊆ (Finset.range b).filter (fun k =>
          L ^ 2 < iter k ∧ a < (iter k) ^ 3 ∧ (iter k) ^ 2 ≤ a ∧
            (iter k - a % iter k) * L < iter k ∧
            (a % iter k - a % (a % iter k)) * L < a % iter k ∧
            H3v < iter k - a % iter k ∧ (iter k) ^ 3 < 1152 * (iter k - a % iter k) ^ 3 * a) := by
        intro k hk
        simp only [S3, Finset.mem_filter] at hk ⊢
        rcases hk with ⟨hkb, hbot, hcub, hsq, htiny, hnl, hbig, hpoly⟩
        have hle : H3v ≤ H := le_max_right H2v H3v
        exact ⟨hkb, hbot, hcub, hsq, htiny, hnl, by omega, hpoly⟩
      exact le_trans (Finset.card_le_card hsub) (hC3 a b ha hb1 hba)
    have hc_Epoly : Epoly.card ≤ (4 + C3) * L ^ 2 := by
      change (ScrossT ∪ (ScrossL ∪ (Snl ∪ S3))).card ≤ (4 + C3) * L ^ 2
      have u1 := Finset.card_union_le ScrossT (ScrossL ∪ (Snl ∪ S3))
      have u2 := Finset.card_union_le ScrossL (Snl ∪ S3)
      have u3 := Finset.card_union_le Snl S3
      have hsumP : L ^ 2 + L ^ 2 + 2 * L ^ 2 + C3 * L ^ 2 = (4 + C3) * L ^ 2 := by ring
      omega
    have hc_Ebulk : Ebulk.card ≤ (4 + C2 + C3) * L ^ 2 := by
      change (ScrossM ∪ (ScrossL ∪ (Snl ∪ (S2 ∪ S3)))).card ≤ (4 + C2 + C3) * L ^ 2
      have u1 := Finset.card_union_le ScrossM (ScrossL ∪ (Snl ∪ (S2 ∪ S3)))
      have u2 := Finset.card_union_le ScrossL (Snl ∪ (S2 ∪ S3))
      have u3 := Finset.card_union_le Snl (S2 ∪ S3)
      have u4 := Finset.card_union_le S2 S3
      have hsumE : L ^ 2 + L ^ 2 + 2 * L ^ 2 + C2 * L ^ 2 + C3 * L ^ 2 = (4 + C2 + C3) * L ^ 2 := by
        ring
      omega
    have hc_poly : S3poly.card ≤ 2 * Epoly.card := by
      calc S3poly.card
          ≤ ((Finset.Icc 1 2).biUnion (fun t => Epoly.image (fun e => e - t))).card :=
            Finset.card_le_card hpoly_sub
        _ ≤ ∑ t ∈ Finset.Icc 1 2, (Epoly.image (fun e => e - t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Icc 1 2, Epoly.card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = (Finset.Icc 1 2).card * Epoly.card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * Epoly.card := by
            rw [Nat.card_Icc]
    have hc_bulk : S1bulk.card ≤ (H * m) * Ebulk.card := by
      calc S1bulk.card
          ≤ ((Finset.Icc 1 (H * m)).biUnion (fun t => Ebulk.image (fun e => e - t))).card :=
            Finset.card_le_card hbulk_sub
        _ ≤ ∑ t ∈ Finset.Icc 1 (H * m), (Ebulk.image (fun e => e - t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Icc 1 (H * m), Ebulk.card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = (Finset.Icc 1 (H * m)).card * Ebulk.card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (H * m) * Ebulk.card := by
            rw [Nat.card_Icc]
            have : H * m + 1 - 1 = H * m := by omega
            rw [this]
    have hcard : S.card ≤ Snl.card + S1bot.card + S1bulk.card + S3poly.card + S2.card + S3.card := by
      have h0 := Finset.card_le_card hcover
      have u1 := Finset.card_union_le Snl (S1bot ∪ (S1bulk ∪ (S3poly ∪ (S2 ∪ S3))))
      have u2 := Finset.card_union_le S1bot (S1bulk ∪ (S3poly ∪ (S2 ∪ S3)))
      have u3 := Finset.card_union_le S1bulk (S3poly ∪ (S2 ∪ S3))
      have u4 := Finset.card_union_le S3poly (S2 ∪ S3)
      have u5 := Finset.card_union_le S2 S3
      omega
    have hpoly_L : S3poly.card ≤ 2 * ((4 + C3) * L ^ 2) :=
      le_trans hc_poly (Nat.mul_le_mul_left 2 hc_Epoly)
    have hbulk_L : S1bulk.card ≤ (H * m) * ((4 + C2 + C3) * L ^ 2) :=
      le_trans hc_bulk (Nat.mul_le_mul_left (H * m) hc_Ebulk)
    have hsum_all : 2 * L ^ 2 + C1 * L ^ 2 + (H * m) * ((4 + C2 + C3) * L ^ 2) +
        2 * ((4 + C3) * L ^ 2) + C2 * L ^ 2 + C3 * L ^ 2 ≤
        (A0 + 2 + C1 + 2 * (4 + C3) + (H * m + 1) * (4 + C2 + C3)) * L ^ 2 := by
      have hring : (A0 + 2 + C1 + 2 * (4 + C3) + (H * m + 1) * (4 + C2 + C3)) * L ^ 2 =
          A0 * L ^ 2 + 2 * L ^ 2 + C1 * L ^ 2 + 2 * ((4 + C3) * L ^ 2) +
            (H * m) * ((4 + C2 + C3) * L ^ 2) + 4 * L ^ 2 + C2 * L ^ 2 + C3 * L ^ 2 := by ring
      omega
    omega

end OMA.R_mo_164129_R1_H1_R1

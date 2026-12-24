import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# Pascal rows on the progression q = 8021 + 9450 i

Here the exponent is 25990745 + 30618000 i.
We use three periods to certify the following witnesses.

* column 21 on 9 classes modulo 21, accounting for 297 classes modulo 693,
* columns 22 and 23 on 55 and 36 classes modulo 231, giving 165 and 108,
* column 24 on another 28 classes modulo 693.

This proves the conclusion on 598 of 693 classes with no hypotheses.
For column 24 we verify the representatives whose shorter run has length
at most half of 10609137000. H1 asks for the remaining 24 finite checks in
that column. H2 retains the unbounded existence question on 71 classes.
For example, i = 10 remains in this last set.

In each long division the 90-bit suffixes are handled separately.
The triples in the tables give the exponent, remaining width, and parity
of a window. The kernel checks these from the falling factorial and
the quotient calculation. No numerical entry is assumed in the proof
of the four columns.
-/

-- Reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- uses note #662592
-- uses note #664079
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

/- Using the periodicity lemma of PanPapag and the short-window division
   certificates from the neighboring branch. Thanks to thehalvo for the
   progression and the initial classes in notes #662592 and #664079. All cases were recomputed. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H4.lean (via LTS Wiki)

-- Adapted from my A249609 certificate in Left to Solve receipt 103255.

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + n % 2 := by
  have hh := count_ones_append (n / 2) 1 (n % 2)
    (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  rw [hh]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem parity_xor :
    let parity (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2
    ∀ (a b : ℕ),
      parity (a ^^^ b) = (parity a + parity b) % 2 := by
  intro parity a b
  unfold parity
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      rfl
    have half := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private theorem parity_append :
    let parity (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2
    ∀ (v w c : ℕ) (_hc : c < 2 ^ w),
      parity (v * 2 ^ w + c) = (parity v + parity c) % 2 := by
  intro parity v w c hc
  simp only [parity, count_ones_append v w c hc]
  exact Nat.add_mod _ _ _

private theorem withNat_eq :
    let withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
      Nat.casesOn (motive := fun _ => α) n (f 0) (fun i => f (i + 1))
    ∀ {α : Type} (n : ℕ) (f : ℕ → α),
      withNat n f = f n := by
  intro withNat α n f
  cases n <;> rfl

private theorem foldParity_eq :
    let parity (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2
    let withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
      Nat.casesOn (motive := fun _ => α) n (f 0) (fun i => f (i + 1))
    let foldParity : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) parity (fun j step v =>
        let w := 8 * 2 ^ j
        withNat ((v >>> w) ^^^ (v &&& ((1 <<< w) - 1))) step)
    ∀ (j v : ℕ),
      foldParity j v = parity v := by
  intro parity withNat foldParity j v
  have parity_xor : ∀ (a b : ℕ),
      parity (a ^^^ b) = (parity a + parity b) % 2 := @parity_xor
  have parity_append : ∀ (v w c : ℕ) (hc : c < 2 ^ w),
      parity (v * 2 ^ w + c) = (parity v + parity c) % 2 := @parity_append
  have withNat_eq : ∀ {α : Type} (n : ℕ) (f : ℕ → α),
      withNat n f = f n := @withNat_eq
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    change withNat ((v >>> (8 * 2 ^ j)) ^^^ (v &&& ((1 <<< (8 * 2 ^ j)) - 1)))
      (foldParity j) = _
    rw [withNat_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, ih, parity_xor, ← parity_append _ _ _ (Nat.mod_lt _ (by positivity)),
      Nat.div_add_mod']

private theorem twoPowMod_eq :
    let twoPowMod (d : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d) (fun _ step w =>
        let x := step (w / 2)
        (x * x * (if w % 2 = 0 then 1 else 2)) % d)
    ∀ (d j w : ℕ) (_hw : w < 2 ^ j),
      twoPowMod d j w = 2 ^ w % d := by
  intro twoPowMod d j w hw
  induction j generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w
    rfl
  | succ j ih =>
    have hhalf : w / 2 < 2 ^ j := by rw [pow_succ] at hw; omega
    have hexp : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w / 2) * (if w % 2 = 0 then 1 else 2) := by
      conv_lhs => rw [show w = w / 2 + w / 2 + w % 2 by omega, pow_add, pow_add]
      rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h | h <;> simp [h]
    change (twoPowMod d j (w / 2) * twoPowMod d j (w / 2) *
      (if w % 2 = 0 then 1 else 2)) % d = _
    rw [ih _ hhalf, hexp]
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)

private theorem uniformRemainder_eq (bits : ℕ) :
    let fill (b : Bool) (w : ℕ) : ℕ := if b then 2 ^ w - 1 else 0
    let twoPowMod (d : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d) (fun _ step w =>
        let x := step (w / 2)
        (x * x * (if w % 2 = 0 then 1 else 2)) % d)
    let uniformRemainder (d w : ℕ) (b : Bool) (r : ℕ) : ℕ :=
      ((r + (if b then 1 else 0)) * twoPowMod d bits w + (if b then d - 1 else 0)) % d
    ∀ (d w n : ℕ) (b : Bool) (_hd : 0 < d)
    (_hw : w < 2 ^ bits),
      uniformRemainder d w b (n % d) = (n * 2 ^ w + fill b w) % d := by
  intro fill twoPowMod uniformRemainder d w n b hd hw
  have twoPowMod_eq : ∀ (d j w : ℕ) (hw : w < 2 ^ j),
      twoPowMod d j w = 2 ^ w % d := @twoPowMod_eq
  unfold uniformRemainder
  rw [twoPowMod_eq _ _ _ hw]
  have hm := (((Nat.mod_modEq n d).add (Nat.ModEq.refl (if b then 1 else 0))).mul
    (Nat.mod_modEq (2 ^ w) d)).add (Nat.ModEq.refl (if b then d - 1 else 0))
  refine hm.trans ?_
  cases b
  · simp [Nat.ModEq, fill]
  · simp only [if_true, fill, Nat.ModEq]
    have h : (n + 1) * 2 ^ w + (d - 1) = (n * 2 ^ w + (2 ^ w - 1)) + d := by
      rw [Nat.add_mul, Nat.one_mul]
      have hp := Nat.one_le_two_pow (n := w)
      omega
    rw [h, Nat.add_mod_right]

/- A separate decision for each window bounds the size of each kernel computation. -/
lemma check_cons {α : Type} (x : α) (xs : List α) (P : α → Bool)
    (h : [x].all P = true) (hs : xs.all P = true) :
    (x :: xs).all P = true := by
  simpa only [List.all_cons, hs, Bool.and_true, List.all_nil] using h

/- The symbolic argument only needs correctness of the modular powers
   and of the binary parity fold. Their implementations are supplied
   separately, so this induction never evaluates a long quotient. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem with_table (bits folds windowWidth : ℕ) :
    have parity (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2
    have withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
      Nat.casesOn (motive := fun _ => α) n (f 0) (fun i => f (i + 1))
    have foldParity : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) parity (fun j step v =>
        have w := 8 * 2 ^ j
        withNat ((v >>> w) ^^^ (v &&& ((1 <<< w) - 1))) step)
    have twoPowMod (d : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d) (fun _ step w =>
        have x := step (w / 2)
        (x * x * (if w % 2 = 0 then 1 else 2)) % d)
    have uniformRemainder (d w : ℕ) (b : Bool) (r : ℕ) : ℕ :=
      ((r + (if b then 1 else 0)) * twoPowMod d bits w + (if b then d - 1 else 0)) % d
    have _divisionState (d n : ℕ) : ℕ × ℕ := (n % d, parity (n / d))
    have fill (b : Bool) (w : ℕ) : ℕ := if b then 2 ^ w - 1 else 0
    have runValue (w : ℕ) (s : ℕ × Bool) : ℕ := s.1 * 2 ^ w + fill s.2 w
    have _runRemainder (d w : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
      ((runValue w s) % d, s.2)
    have runParity (d w : ℕ) (s : ℕ × Bool) : ℕ := parity (runValue w s / d)
    have _totalParity (d w : ℕ) (runs : List (ℕ × Bool)) : ℕ :=
      runs.foldr (fun s p => (runParity d w s + p) % 2) 0
    have shorterWidth (l w : ℕ) : ℕ := if w ≤ l then w else l + l - w
    have prepareDigit (d l w : ℕ) (s : Bool × ℕ)
        (state : ℕ × ℕ × List (ℕ × Bool)) : ℕ × ℕ × List (ℕ × Bool) :=
      withNat (uniformRemainder d w s.1 state.1) fun rem =>
        have part := (rem <<< 90) + s.2
        have start := if w ≤ l then state.1 else rem
        (part % d, (state.2.1 + foldParity 4 (part / d)) % 2, (start, s.1) :: state.2.2)
    have prepare (d l w : ℕ) (ds : List (Bool × ℕ)) : ℕ × ℕ × List (ℕ × Bool) :=
      ds.foldr (prepareDigit d l w) (0, 0, [])
    have numerator (w : ℕ) (ds : List (Bool × ℕ)) : ℕ :=
      ds.foldr (fun s n => (n * 2 ^ w + fill s.1 w) * 2 ^ 90 + s.2) 0
    have windowWord (d q m : ℕ) (s : ℕ × Bool) : ℕ :=
      have scale := s.1 + (if s.2 then 1 else 0)
      scale * q + (scale * m + s.1) / d
    have windowParity (d w : ℕ) (runs : List (ℕ × Bool)) : ℕ :=
      have word := (1 <<< w) - 1
      withNat (word / d) fun q =>
        withNat (word % d) fun m =>
          withNat (runs.foldr (fun s acc => windowWord d q m s ^^^ acc) 0) (foldParity folds)
    have jump (d w : ℕ) (runs : List (ℕ × Bool)) : List (ℕ × Bool) :=
      runs.map fun s => (uniformRemainder d w s.2 s.1, s.2)
    have windowChecks (d : ℕ) (runs : List (ℕ × Bool)) (w : ℕ) (ps : List ℕ) : Prop :=
      ps.foldr (fun p (tail : ℕ → Prop) width =>
        windowParity d (min windowWidth width) (jump d (width - windowWidth) runs) = p ∧
          tail (width - windowWidth)) (fun _ => True) w
    have _rowChecks (d l : ℕ) (ds : List (Bool × ℕ)) (r : ℕ) (ps : List ℕ) : Prop :=
      windowChecks d (prepare d l (r - 90) ds).2.2 (shorterWidth l (r - 90)) ps
    ∀ (d k l : ℕ) (ds : List (Bool × ℕ)) (_hd : 0 < d)
        (_hs : ∀ s ∈ ds, s.2 < 2 ^ 90) (_hp : 2 ^ l ≡ 1 [MOD d])
        (_hf : ∀ w, numerator w ds = (2 ^ (w + 90)).descFactorial k)
        (db : List (ℕ × ℕ × ℕ)),
        db.all (fun t =>
          have r := t.1
          have width := t.2.1
          have runs := (prepare d l (r - 90) ds).2.2
          windowParity d (min windowWidth width)
            (jump d (width - windowWidth) runs) == t.2.2) = true →
      ∀ (r : ℕ) (ps : List ℕ) (_hr : 90 ≤ r ∧ r - 90 ≤ l + l ∧ r - 90 < 2 ^ bits)
        (_hcover : shorterWidth l (r - 90) ≤ windowWidth * ps.length)
        (_hpar : ((prepare d l (r - 90) ds).2.1 + ps.sum) % 2 = 0)
        (_hc : ps.foldr (fun p (tail : ℕ → Prop) width =>
          (r, width, p) ∈ db ∧ tail (width - windowWidth)) (fun _ => True)
          (shorterWidth l (r - 90))),
        (Nat.digits 2 ((2 ^ r).descFactorial k / d)).count 1 % 2 = 0 := by
  intro parity withNat foldParity twoPowMod uniformRemainder
  have foldParity_eq : ∀ j v, foldParity j v = parity v := @foldParity_eq
  have uniformRemainder_eq : ∀ (d w n : ℕ) (b : Bool), 0 < d → w < 2 ^ bits →
      uniformRemainder d w b (n % d) =
        (n * 2 ^ w + (if b then 2 ^ w - 1 else 0)) % d := @uniformRemainder_eq bits
  clear_value foldParity uniformRemainder
  intro divisionState fill runValue runRemainder runParity totalParity shorterWidth prepareDigit prepare numerator windowWord windowParity jump windowChecks rowChecks
  have weight_half (n : ℕ) :
      (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + n % 2 := by
    have hh := count_ones_append (n / 2) 1 (n % 2)
      (by simpa using Nat.mod_lt n (by decide : 0 < 2))
    rw [pow_one, Nat.div_add_mod'] at hh
    rw [hh]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;> rfl

  have parity_xor (a b : ℕ) : parity (a ^^^ b) = (parity a + parity b) % 2 := by
    unfold parity
    induction h : a + b using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      by_cases hzero : n = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a b
        rfl
      have half := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have ha := weight_half a
      have hb := weight_half b
      have hab := weight_half (a ^^^ b)
      rw [Nat.xor_div_two] at hab
      have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
      omega

  have parity_append (v w c : ℕ) (hc : c < 2 ^ w) :
      parity (v * 2 ^ w + c) = (parity v + parity c) % 2 := by
    simp only [parity, count_ones_append v w c hc]
    exact Nat.add_mod _ _ _

  have withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) :
      withNat n f = f n := by
    cases n <;> rfl

  have divisionState_append (d n w c : ℕ) (hd : 0 < d) (hc : c < 2 ^ w) :
      divisionState d (n * 2 ^ w + c) =
        let part := n % d * 2 ^ w + c
        (part % d, (parity (n / d) + parity (part / d)) % 2) := by
    let part := n % d * 2 ^ w + c
    have hpart : part / d < 2 ^ w := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
      rw [Nat.succ_mul, Nat.mul_comm d] at h
      dsimp only [part]
      omega
    have hjoin : n * 2 ^ w + c = part + (n / d * 2 ^ w) * d := by
      conv_lhs => rw [← Nat.mod_add_div n d]
      dsimp only [part]
      ring
    change ((n * 2 ^ w + c) % d, parity ((n * 2 ^ w + c) / d)) = _
    rw [hjoin, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
      Nat.add_comm (part / d), parity_append _ _ _ hpart]

  have fill_lt (b : Bool) (w : ℕ) : fill b w < 2 ^ w := by
    cases b
    · exact Nat.two_pow_pos w
    · exact Nat.sub_lt (Nat.two_pow_pos w) (by decide)

  have append_fill (n : ℕ) (b : Bool) (w u : ℕ) :
      (n * 2 ^ w + fill b w) * 2 ^ u + fill b u = n * 2 ^ (w + u) + fill b (w + u) := by
    rw [pow_add]
    cases b
    · simp [fill, Nat.mul_assoc]
    · simp only [fill, if_true, pow_add]
      have hw := Nat.sub_add_cancel (Nat.one_le_two_pow (n := w))
      have hu := Nat.sub_add_cancel (Nat.one_le_two_pow (n := u))
      have hwu : 1 ≤ 2 ^ w * 2 ^ u := Nat.succ_le_of_lt (by positivity)
      have h := congrArg (· * 2 ^ u) hw
      simp only [Nat.add_mul, Nat.one_mul] at h ⊢
      rw [Nat.mul_assoc]
      omega

  have uniform_period (d l n : ℕ) (b : Bool) (hd : 0 < d)
      (hp : 2 ^ l ≡ 1 [MOD d]) :
      divisionState d (n * 2 ^ (l + l) + fill b (l + l)) = divisionState d n := by
    have hdiv : d ∣ 2 ^ l - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hp.symm
    have hz : fill b l ≡ 0 [MOD d] := by
      cases b <;> simp [fill, Nat.ModEq, Nat.mod_eq_zero_of_dvd hdiv]
    have hrem (x : ℕ) : (x * 2 ^ l + fill b l) % d = x % d := by
      simpa [Nat.ModEq] using ((Nat.ModEq.refl x).mul hp).add hz
    have he := congrArg Prod.snd (divisionState_append d n l (fill b l) hd (fill_lt _ _))
    change parity ((n * 2 ^ l + fill b l) / d) =
      (parity (n / d) + parity ((n % d * 2 ^ l + fill b l) / d)) % 2 at he
    rw [← append_fill n b l l, divisionState_append _ _ _ _ hd (fill_lt _ _), hrem]
    dsimp only
    rw [hrem, Nat.mod_mod, he]
    unfold divisionState
    congr 1
    unfold parity
    omega

  have runParity_append (d w u : ℕ) (s : ℕ × Bool) (hd : 0 < d) :
      runParity d (w + u) s =
        (runParity d w s + runParity d u (runRemainder d w s)) % 2 := by
    unfold runParity runRemainder runValue
    rw [← append_fill s.1 s.2 w u]
    exact congrArg Prod.snd
      (divisionState_append d (s.1 * 2 ^ w + fill s.2 w) u _ hd (fill_lt _ _))

  have totalParity_append (d w u : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d) :
      totalParity d (w + u) runs =
        (totalParity d w runs + totalParity d u (runs.map (runRemainder d w))) % 2 := by
    induction runs with
    | nil => rfl
    | cons s runs ih =>
      simp only [totalParity, List.foldr_cons, List.map_cons] at ih ⊢
      rw [runParity_append _ _ _ _ hd, ih]
      omega

  have shorterWidth_le (l w : ℕ) : shorterWidth l w ≤ w := by
    unfold shorterWidth
    split <;> omega

  have runParity_shorter (d l w n : ℕ) (b : Bool) (hd : 0 < d)
      (hp : 2 ^ l ≡ 1 [MOD d]) (hw : w ≤ l + l) :
      runParity d w (n % d, b) =
        runParity d (shorterWidth l w) (if w ≤ l then n % d else (runValue w (n, b)) % d, b) := by
    by_cases h : w ≤ l
    · simp [shorterWidth, h]
    · have hwu : w + (l + l - w) = l + l := by omega
      let u := l + l - w
      have hc := uniform_period d l n b hd hp
      rw [← hwu] at hc
      change divisionState d (runValue (w + u) (n, b)) = divisionState d n at hc
      have hs := congrArg Prod.snd hc
      change runParity d (w + u) (n, b) = parity (n / d) at hs
      rw [runParity_append _ _ _ _ hd] at hs
      have hv := runParity_append d 0 w (n,b) hd
      simp only [Nat.zero_add] at hv
      have ht : runRemainder d 0 (n, b) = (n % d, b) := by
        cases b <;> simp [runRemainder, runValue, fill]
      have hzero : runParity d 0 (n, b) = parity (n / d) := by
        cases b <;> simp [runParity, runValue, fill]
      rw [ht, hzero] at hv
      simp only [shorterWidth, if_neg h]
      change runParity d w (n % d, b) = runParity d u (runRemainder d w (n,b))
      unfold runParity parity at hs hv ⊢
      omega

  have prepare_eq (d l w : ℕ) (ds : List (Bool × ℕ)) (hd : 0 < d)
      (hs : ∀ s ∈ ds, s.2 < 2 ^ 90) (hp : 2 ^ l ≡ 1 [MOD d])
      (hw : w ≤ l + l) (hlarge : w < 2 ^ bits) :
      let data := prepare d l w ds
      let num := numerator w ds
      data.1 = num % d ∧ parity (num / d) =
        (data.2.1 + totalParity d (shorterWidth l w) data.2.2) % 2 := by
    induction ds with
    | nil => simp [prepare, numerator, parity, totalParity]
    | cons s ds ih =>
      let data := prepare d l w ds
      let n := numerator w ds
      let run := runValue w (n, s.1)
      let part := run % d * 2 ^ 90 + s.2
      have ⟨hr, hpar⟩ := ih (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      change data.1 = n % d at hr
      change parity (n / d) = (data.2.1 + totalParity d (shorterWidth l w) data.2.2) % 2 at hpar
      have hc := hs s List.mem_cons_self
      have hr' : uniformRemainder d w s.1 data.1 = run % d := by
        rw [hr, uniformRemainder_eq _ _ _ _ hd hlarge]
      have hh := divisionState_append d run 90 s.2 hd hc
      have hrun := runParity_append d 0 w (n, s.1) hd
      simp only [Nat.zero_add] at hrun
      have ht : runRemainder d 0 (n, s.1) = (n % d, s.1) := by
        cases s.1 <;> simp [runRemainder, runValue, fill]
      have hz : runParity d 0 (n, s.1) = parity (n / d) := by
        cases s.1 <;> simp [runParity, runValue, fill]
      rw [ht, hz, runParity_shorter d l w n s.1 hd hp hw] at hrun
      have hport : parity (run / d) =
          (parity (n / d) +
            runParity d (shorterWidth l w) (if w ≤ l then n % d else run % d, s.1)) % 2 := hrun
      have hrem : (run * 2 ^ 90 + s.2) % d = part % d := congrArg Prod.fst hh
      have hfinal : parity ((run * 2 ^ 90 + s.2) / d) =
          (parity (run / d) + parity (part / d)) % 2 := congrArg Prod.snd hh
      have he : prepare d l w (s :: ds) =
          (part % d, (data.2.1 + parity (part / d)) % 2,
            (if w ≤ l then n % d else run % d, s.1) :: data.2.2) := by
        change prepareDigit d l w s data = _
        simp only [prepareDigit, withNat_eq, Nat.shiftLeft_eq, hr', foldParity_eq, part]
        rw [hr]
      change (prepare d l w (s :: ds)).1 = (run * 2 ^ 90 + s.2) % d ∧
        parity ((run * 2 ^ 90 + s.2) / d) =
          ((prepare d l w (s :: ds)).2.1 +
            totalParity d (shorterWidth l w) (prepare d l w (s :: ds)).2.2) % 2
      rw [he, hrem, hfinal, hport]
      refine ⟨rfl, ?_⟩
      let a := runParity d (shorterWidth l w) (if w ≤ l then n % d else run % d, s.1)
      let b := totalParity d (shorterWidth l w) data.2.2
      let c := parity (part / d)
      change ((parity (n / d) + a) % 2 + c) % 2 = ((data.2.1 + c) % 2 + (a + b) % 2) % 2
      change parity (n / d) = (data.2.1 + b) % 2 at hpar
      rw [hpar]
      omega

  have windowWord_eq (d w : ℕ) (s : ℕ × Bool) (hd : 0 < d) :
      windowWord d ((2 ^ w - 1) / d) ((2 ^ w - 1) % d) s = runValue w s / d := by
    let a := 2 ^ w - 1
    let scale := s.1 + (if s.2 then 1 else 0)
    let low := scale * (a % d) + s.1
    have ha : a + 1 = 2 ^ w := Nat.sub_add_cancel Nat.one_le_two_pow
    have hpart : runValue w s = low + (scale * (a / d)) * d := by
      calc
        _ = scale * a + s.1 := by
          change s.1 * 2 ^ w + (if s.2 then a else 0) = (s.1 + (if s.2 then 1 else 0)) * a + s.1
          rw [← ha]
          cases s.2 <;> simp <;> ring
        _ = _ := by
          conv_lhs => rw [← Nat.mod_add_div a d]
          dsimp only [low]
          ring
    change scale * (a / d) + low / d = _
    rw [hpart, Nat.add_mul_div_right _ _ hd, Nat.add_comm (low / d)]

  have windowParity_eq (d w : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d) :
      windowParity d w runs = totalParity d w runs := by
    simp only [windowParity, withNat_eq, Nat.shiftLeft_eq, Nat.one_mul, foldParity_eq]
    induction runs with
    | nil => rfl
    | cons s runs ih =>
      simp only [List.foldr_cons, parity_xor]
      rw [ih, windowWord_eq _ _ _ hd]
      rfl

  have jump_eq (d w : ℕ) (runs : List (ℕ × Bool)) (hd : 0 < d)
      (hw : w < 2 ^ bits) (hr : ∀ s ∈ runs, s.1 < d) :
      jump d w runs = runs.map (runRemainder d w) := by
    unfold jump
    apply List.map_congr_left
    intro s hs
    have h := uniformRemainder_eq d w s.1 s.2 hd hw
    rw [Nat.mod_eq_of_lt (hr s hs)] at h
    simp [runRemainder, runValue, fill, h]

  have prepare_remainders (d l w : ℕ) (ds : List (Bool × ℕ)) (hd : 0 < d) (hlarge : w < 2 ^ bits) :
      let data := prepare d l w ds
      data.1 < d ∧ ∀ s ∈ data.2.2, s.1 < d := by
    induction ds with
    | nil => simpa [prepare]
    | cons s ds ih =>
      change (prepareDigit d l w s (prepare d l w ds)).1 < d ∧
        ∀ v ∈ (prepareDigit d l w s (prepare d l w ds)).2.2, v.1 < d
      simp only [prepareDigit, withNat_eq, List.mem_cons]
      refine ⟨Nat.mod_lt _ hd, ?_⟩
      rintro v (rfl | hv)
      · split
        · exact ih.1
        · have he := uniformRemainder_eq d w (prepare d l w ds).1 s.1 hd hlarge
          rw [Nat.mod_eq_of_lt ih.1] at he
          exact he.trans_lt (Nat.mod_lt _ hd)
      · exact ih.2 v hv

  have totalParity_zero (d : ℕ) (runs : List (ℕ × Bool))
      (hr : ∀ s ∈ runs, s.1 < d) : totalParity d 0 runs = 0 := by
    induction runs with
    | nil => rfl
    | cons s runs ih =>
      have hv : runValue 0 s = s.1 := by
        obtain ⟨r, b⟩ := s
        cases b <;> simp [runValue, fill]
      change (runParity d 0 s + totalParity d 0 runs) % 2 = 0
      dsimp only [runParity]
      rw [hv, Nat.div_eq_of_lt (hr s List.mem_cons_self),
        ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))]
      rfl

  have windowChecks_eq (d : ℕ) (runs : List (ℕ × Bool)) (w : ℕ) (ps : List ℕ)
      (hd : 0 < d) (hr : ∀ s ∈ runs, s.1 < d) (hw : w < 2 ^ bits)
      (hcover : w ≤ windowWidth * ps.length) (hc : windowChecks d runs w ps) :
      totalParity d w runs = ps.sum % 2 := by
    induction ps generalizing w with
    | nil =>
      have hz : w = 0 := by simpa using hcover
      subst w
      exact totalParity_zero d runs hr
    | cons p ps ih =>
      let off := w - windowWidth
      let size := min windowWidth w
      have hlen : off + size = w := by dsimp [off, size]; omega
      have hoff : off < 2 ^ bits := lt_of_le_of_lt (Nat.sub_le ..) hw
      have hcover' : off ≤ windowWidth * ps.length := by
        rw [List.length_cons, Nat.mul_succ] at hcover
        dsimp [off]
        omega
      change windowParity d size (jump d off runs) = p ∧ windowChecks d runs off ps at hc
      calc
        _ = totalParity d (off + size) runs := by rw [hlen]
        _ = (totalParity d off runs + totalParity d size (runs.map (runRemainder d off))) % 2 :=
          totalParity_append d off size runs hd
        _ = _ := by
          rw [← jump_eq _ _ _ hd hoff hr, ← windowParity_eq d size (jump d off runs) hd,
            hc.1, ih off hoff hcover' hc.2]
          simp only [List.sum_cons]
          omega

  intro d k l ds hd hs hp hf db database
  let recorded (r w : ℕ) (ps : List ℕ) : Prop :=
    ps.foldr (fun p (tail : ℕ → Prop) width =>
      (r, width, p) ∈ db ∧ tail (width - windowWidth)) (fun _ => True) w
  have readRow (r : ℕ) (ps : List ℕ)
      (hit : recorded r (shorterWidth l (r - 90)) ps) :
      rowChecks d l ds r ps := by
    let runs := (prepare d l (r - 90) ds).2.2
    suffices step : ∀ w, recorded r w ps → windowChecks d runs w ps from
      step _ hit
    clear hit
    induction ps with
    | nil => exact fun _ _ => True.intro
    | cons p ps ih =>
      intro w hw
      change (r, w, p) ∈ db ∧ recorded r (w - windowWidth) ps at hw
      have h := List.all_eq_true.mp database (r, w, p) hw.1
      change (windowParity d (min windowWidth w)
        (jump d (w - windowWidth) runs) == p) = true at h
      exact And.intro (beq_iff_eq.mp h) (ih _ hw.2)
  intro r ps hr hcover hpar hit
  have hc := readRow r ps hit
  have hwidth := lt_of_le_of_lt (shorterWidth_le l (r - 90)) hr.2.2
  have hrem := (prepare_remainders d l (r - 90) ds hd hr.2.2).2
  have hparts := (prepare_eq d l (r - 90) ds hd hs hp hr.2.1 hr.2.2).2
  have hwindow := windowChecks_eq d _ _ ps hd hrem hwidth hcover hc
  rw [hf, Nat.sub_add_cancel hr.1, hwindow] at hparts
  change parity ((2 ^ r).descFactorial k / d) = 0
  rw [hparts, Nat.add_mod_mod, hpar]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899124014) 20614) 1237940039285380274897867374) 53327945) 1237940039285380273226843404) 40171771629) 1237940039285379518787939724) 11310276995380) 1237940039285244689716224694) 1307535010540394) 1237940039275237975033612774) 63030812099294895) 1237940038974046631737733584) 1206647803780373359) 1237940035685400756951517024) 8037811822645051775) 1237940026414449029748135424) 13803759753640703999) 1237940030532432238137524224) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        rw [f21]
        simp only [Nat.succ_sub_one]
        ring

private lemma period21 : 2 ^ 321489000 ≡ 1 [MOD 194896477400625] := by
  change 2 ^ 321489000 % 194896477400625 = 1 % 194896477400625
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift21 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (25990745 + 30618000*(i%21))).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (25990745 + 30618000*i)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (25990745+30618000*i-90) % (321489000+321489000) + 90 = (25990745 + 30618000*(i%21)) by omega]
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]
        simp only [Nat.succ_sub_one]
        ring

private lemma period22 : 2 ^ 3536379000 ≡ 1 [MOD 2143861251406875] := by
  change 2 ^ 3536379000 % 2143861251406875 = 1 % 2143861251406875
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift22 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (25990745 + 30618000*(i%231))).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (25990745 + 30618000*i)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (25990745+30618000*i-90) % (3536379000+3536379000) + 90 = (25990745 + 30618000*(i%231)) by omega]
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]
        simp only [Nat.succ_sub_one]
        ring

private lemma period23 : 2 ^ 3536379000 ≡ 1 [MOD 49308808782358125] := by
  change 2 ^ 3536379000 % 49308808782358125 = 1 % 49308808782358125
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift23 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (25990745 + 30618000*(i%231))).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (25990745 + 30618000*i)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (25990745+30618000*i-90) % (3536379000+3536379000) + 90 = (25990745 + 30618000*(i%231)) by omega]
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]
        simp only [Nat.succ_sub_one]
        ring

lemma period24 : 2 ^ 10609137000 ≡ 1 [MOD 147926426347074375] := by
  change 2 ^ 10609137000 % 147926426347074375 = 1 % 147926426347074375
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift24 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (25990745 + 30618000*(i%693))).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (25990745 + 30618000*i)).choose 24) = true := by
  apply (periodic_column (t := 90) (l := 10609137000) (d := 147926426347074375) (z := 22)
    (ds := ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period24 (by decide)
    (fun e => by rw [pow_add]; exact falling24 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (25990745+30618000*i-90) % (10609137000+10609137000) + 90 = (25990745 + 30618000*(i%693)) by omega]
  exact hc

/- Each digit ends in 90 explicit bits. For long runs of equal bits we
   store the incoming remainder. Two full periods have even parity, so
   one may replace a run longer than a period by the complementary run.
   Each row records the last window first. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem pair21 :
    (∀ j ∈ ([0, 3, 6, 7, 8, 11, 14, 15, 17] : List ℕ),
      (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) ∧
    (∀ j ∈ ([1, 4, 5, 12, 13, 16, 23, 34, 41, 44, 51, 52, 61, 65, 72, 73, 76, 79, 82, 83, 85, 86,
      88, 102, 103, 106, 114, 127, 128, 139, 146, 148, 149, 151, 152, 157, 159, 167,
      169, 172, 173, 178, 181, 184, 191, 201, 202, 205, 212, 214, 215, 219, 222, 223,
      226] : List ℕ),
      (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) := by
  constructor
  · have hf (w : ℕ) :
        ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
          (2 ^ (w + 90)).descFactorial 21 := by
      rw [pow_add]
      exact falling21 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
    have certify21 := with_table 35 23 67108864 194896477400625 21 321489000
      ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))
      (by decide) (by decide) period21 hf
      ([(25990745, 25990655, 0), (117844745, 117844655, 0), (117844745, 50735791, 0), (209698745,
        209698655, 0), (209698745, 142589791, 0), (209698745, 75480927, 1), (209698745,
        8372063, 1), (240316745, 240316655, 1), (240316745, 173207791, 1), (240316745,
        106098927, 0), (240316745, 38990063, 1), (270934745, 270934655, 0), (270934745,
        203825791, 0), (270934745, 136716927, 1), (270934745, 69608063, 1), (270934745,
        2499199, 0), (362788745, 280189345, 1), (362788745, 213080481, 1), (362788745,
        145971617, 0), (362788745, 78862753, 1), (362788745, 11753889, 0), (454642745,
        188335345, 1), (454642745, 121226481, 1), (454642745, 54117617, 0), (485260745,
        157717345, 0), (485260745, 90608481, 0), (485260745, 23499617, 0), (546496745,
        96481345, 0), (546496745, 29372481, 1)] : List (ℕ × ℕ × ℕ)) (by
        iterate 29
          apply check_cons
          · decide +kernel
        rfl)
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine certify21 (25990745 + 30618000*0)
        [0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*3)
        [0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*6)
        [0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*7)
        [1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*8)
        [0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*11)
        [1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*14)
        [1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*15)
        [0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (25990745 + 30618000*17)
        [0, 1] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
  · have part22_0 :
        ∀ j ∈ ([1, 4, 5, 12, 13, 16, 23, 34, 41, 44, 51, 52, 61, 65, 72, 73, 76] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(56608745, 56608655, 0), (148462745, 148462655, 1), (148462745, 81353791, 1), (148462745,
          14244927, 1), (179080745, 179080655, 1), (179080745, 111971791, 1), (179080745,
          44862927, 1), (393406745, 393406655, 0), (393406745, 326297791, 0), (393406745,
          259188927, 1), (393406745, 192080063, 1), (393406745, 124971199, 1), (393406745,
          57862335, 0), (424024745, 424024655, 1), (424024745, 356915791, 0), (424024745,
          289806927, 0), (424024745, 222698063, 1), (424024745, 155589199, 1), (424024745,
          88480335, 0), (424024745, 21371471, 1), (515878745, 515878655, 0), (515878745,
          448769791, 0), (515878745, 381660927, 0), (515878745, 314552063, 1), (515878745,
          247443199, 1), (515878745, 180334335, 0), (515878745, 113225471, 0), (515878745,
          46116607, 0), (730204745, 730204655, 0), (730204745, 663095791, 0), (730204745,
          595986927, 0), (730204745, 528878063, 0), (730204745, 461769199, 0), (730204745,
          394660335, 1), (730204745, 327551471, 0), (730204745, 260442607, 0), (730204745,
          193333743, 0), (730204745, 126224879, 1), (730204745, 59116015, 1), (1067002745,
          1067002655, 1), (1067002745, 999893791, 0), (1067002745, 932784927, 0), (1067002745,
          865676063, 0), (1067002745, 798567199, 0), (1067002745, 731458335, 0), (1067002745,
          664349471, 1), (1067002745, 597240607, 1), (1067002745, 530131743, 0), (1067002745,
          463022879, 1), (1067002745, 395914015, 1), (1067002745, 328805151, 1), (1067002745,
          261696287, 1), (1067002745, 194587423, 0), (1067002745, 127478559, 1), (1067002745,
          60369695, 1), (1281328745, 1281328655, 0), (1281328745, 1214219791, 1), (1281328745,
          1147110927, 0), (1281328745, 1080002063, 1), (1281328745, 1012893199, 0), (1281328745,
          945784335, 1), (1281328745, 878675471, 1), (1281328745, 811566607, 0), (1281328745,
          744457743, 0), (1281328745, 677348879, 1), (1281328745, 610240015, 0), (1281328745,
          543131151, 0), (1281328745, 476022287, 1), (1281328745, 408913423, 0), (1281328745,
          341804559, 0), (1281328745, 274695695, 0), (1281328745, 207586831, 1), (1281328745,
          140477967, 1), (1281328745, 73369103, 0), (1281328745, 6260239, 0), (1373182745,
          1373182655, 0), (1373182745, 1306073791, 1), (1373182745, 1238964927, 0), (1373182745,
          1171856063, 0), (1373182745, 1104747199, 1), (1373182745, 1037638335, 1), (1373182745,
          970529471, 1), (1373182745, 903420607, 0), (1373182745, 836311743, 0), (1373182745,
          769202879, 1), (1373182745, 702094015, 1), (1373182745, 634985151, 1), (1373182745,
          567876287, 1), (1373182745, 500767423, 1), (1373182745, 433658559, 0), (1373182745,
          366549695, 1), (1373182745, 299440831, 1), (1373182745, 232331967, 0), (1373182745,
          165223103, 1), (1373182745, 98114239, 1), (1373182745, 31005375, 1), (1587508745,
          1587508655, 0), (1587508745, 1520399791, 1), (1587508745, 1453290927, 0), (1587508745,
          1386182063, 0), (1587508745, 1319073199, 0), (1587508745, 1251964335, 0), (1587508745,
          1184855471, 1), (1587508745, 1117746607, 1), (1587508745, 1050637743, 1), (1587508745,
          983528879, 0), (1587508745, 916420015, 1), (1587508745, 849311151, 1), (1587508745,
          782202287, 1), (1587508745, 715093423, 1), (1587508745, 647984559, 0), (1587508745,
          580875695, 0), (1587508745, 513766831, 0), (1587508745, 446657967, 1), (1587508745,
          379549103, 0), (1587508745, 312440239, 1), (1587508745, 245331375, 1), (1587508745,
          178222511, 1), (1587508745, 111113647, 1), (1587508745, 44004783, 1), (1618126745,
          1618126655, 1), (1618126745, 1551017791, 0), (1618126745, 1483908927, 1), (1618126745,
          1416800063, 1), (1618126745, 1349691199, 1), (1618126745, 1282582335, 0), (1618126745,
          1215473471, 1), (1618126745, 1148364607, 0), (1618126745, 1081255743, 0), (1618126745,
          1014146879, 1), (1618126745, 947038015, 1), (1618126745, 879929151, 1), (1618126745,
          812820287, 0), (1618126745, 745711423, 1), (1618126745, 678602559, 0), (1618126745,
          611493695, 0), (1618126745, 544384831, 0), (1618126745, 477275967, 1), (1618126745,
          410167103, 0), (1618126745, 343058239, 1), (1618126745, 275949375, 0), (1618126745,
          208840511, 0), (1618126745, 141731647, 1), (1618126745, 74622783, 0), (1618126745,
          7513919, 0), (1893688745, 1893688655, 0), (1893688745, 1826579791, 1), (1893688745,
          1759470927, 1), (1893688745, 1692362063, 0), (1893688745, 1625253199, 1), (1893688745,
          1558144335, 1), (1893688745, 1491035471, 0), (1893688745, 1423926607, 0), (1893688745,
          1356817743, 0), (1893688745, 1289708879, 1), (1893688745, 1222600015, 1), (1893688745,
          1155491151, 1), (1893688745, 1088382287, 0), (1893688745, 1021273423, 0), (1893688745,
          954164559, 0), (1893688745, 887055695, 1), (1893688745, 819946831, 0), (1893688745,
          752837967, 0), (1893688745, 685729103, 1), (1893688745, 618620239, 0), (1893688745,
          551511375, 1), (1893688745, 484402511, 0), (1893688745, 417293647, 0), (1893688745,
          350184783, 0), (1893688745, 283075919, 1), (1893688745, 215967055, 1), (1893688745,
          148858191, 1), (1893688745, 81749327, 1), (1893688745, 14640463, 1), (2016160745,
          2016160655, 0), (2016160745, 1949051791, 0), (2016160745, 1881942927, 0), (2016160745,
          1814834063, 0), (2016160745, 1747725199, 0), (2016160745, 1680616335, 1), (2016160745,
          1613507471, 1), (2016160745, 1546398607, 1), (2016160745, 1479289743, 1), (2016160745,
          1412180879, 0), (2016160745, 1345072015, 1), (2016160745, 1277963151, 0), (2016160745,
          1210854287, 0), (2016160745, 1143745423, 0), (2016160745, 1076636559, 1), (2016160745,
          1009527695, 0), (2016160745, 942418831, 1), (2016160745, 875309967, 0), (2016160745,
          808201103, 0), (2016160745, 741092239, 0), (2016160745, 673983375, 1), (2016160745,
          606874511, 1), (2016160745, 539765647, 1), (2016160745, 472656783, 0), (2016160745,
          405547919, 1), (2016160745, 338439055, 0), (2016160745, 271330191, 0), (2016160745,
          204221327, 1), (2016160745, 137112463, 0), (2016160745, 70003599, 1), (2016160745,
          2894735, 0), (2230486745, 2230486655, 0), (2230486745, 2163377791, 0), (2230486745,
          2096268927, 1), (2230486745, 2029160063, 1), (2230486745, 1962051199, 0), (2230486745,
          1894942335, 0), (2230486745, 1827833471, 1), (2230486745, 1760724607, 1), (2230486745,
          1693615743, 1), (2230486745, 1626506879, 1), (2230486745, 1559398015, 1), (2230486745,
          1492289151, 1), (2230486745, 1425180287, 1), (2230486745, 1358071423, 1), (2230486745,
          1290962559, 0), (2230486745, 1223853695, 1), (2230486745, 1156744831, 1), (2230486745,
          1089635967, 0), (2230486745, 1022527103, 0), (2230486745, 955418239, 0), (2230486745,
          888309375, 1), (2230486745, 821200511, 1), (2230486745, 754091647, 0), (2230486745,
          686982783, 1), (2230486745, 619873919, 1), (2230486745, 552765055, 0), (2230486745,
          485656191, 0), (2230486745, 418547327, 1), (2230486745, 351438463, 0), (2230486745,
          284329599, 1), (2230486745, 217220735, 0), (2230486745, 150111871, 0), (2230486745,
          83003007, 1), (2230486745, 15894143, 0), (2261104745, 2261104655, 0), (2261104745,
          2193995791, 0), (2261104745, 2126886927, 1), (2261104745, 2059778063, 1), (2261104745,
          1992669199, 0), (2261104745, 1925560335, 1), (2261104745, 1858451471, 1), (2261104745,
          1791342607, 1), (2261104745, 1724233743, 0), (2261104745, 1657124879, 1), (2261104745,
          1590016015, 1), (2261104745, 1522907151, 0), (2261104745, 1455798287, 0), (2261104745,
          1388689423, 1), (2261104745, 1321580559, 1), (2261104745, 1254471695, 1), (2261104745,
          1187362831, 1), (2261104745, 1120253967, 1), (2261104745, 1053145103, 1), (2261104745,
          986036239, 0), (2261104745, 918927375, 1), (2261104745, 851818511, 1), (2261104745,
          784709647, 1), (2261104745, 717600783, 0), (2261104745, 650491919, 1), (2261104745,
          583383055, 1), (2261104745, 516274191, 0), (2261104745, 449165327, 1), (2261104745,
          382056463, 0), (2261104745, 314947599, 1), (2261104745, 247838735, 1), (2261104745,
          180729871, 0), (2261104745, 113621007, 1), (2261104745, 46512143, 1), (2352958745,
          2352958655, 0), (2352958745, 2285849791, 0), (2352958745, 2218740927, 1), (2352958745,
          2151632063, 1), (2352958745, 2084523199, 0), (2352958745, 2017414335, 1), (2352958745,
          1950305471, 0), (2352958745, 1883196607, 0), (2352958745, 1816087743, 0), (2352958745,
          1748978879, 0), (2352958745, 1681870015, 1), (2352958745, 1614761151, 0), (2352958745,
          1547652287, 1), (2352958745, 1480543423, 0), (2352958745, 1413434559, 0), (2352958745,
          1346325695, 0), (2352958745, 1279216831, 1), (2352958745, 1212107967, 0), (2352958745,
          1144999103, 0), (2352958745, 1077890239, 1), (2352958745, 1010781375, 0), (2352958745,
          943672511, 0), (2352958745, 876563647, 0), (2352958745, 809454783, 1), (2352958745,
          742345919, 1), (2352958745, 675237055, 1), (2352958745, 608128191, 1), (2352958745,
          541019327, 0), (2352958745, 473910463, 0), (2352958745, 406801599, 0), (2352958745,
          339692735, 1), (2352958745, 272583871, 0), (2352958745, 205475007, 1), (2352958745,
          138366143, 0), (2352958745, 71257279, 1), (2352958745, 4148415, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 309
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (25990745 + 30618000*1)
          [0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*4)
          [1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*5)
          [1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*12)
          [0, 0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*13)
          [1, 0, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*16)
          [0, 0, 0, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*23)
          [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*34)
          [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*41)
          [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*44)
          [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*51)
          [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*52)
          [1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*61)
          [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*65)
          [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*72)
          [0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*73)
          [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*76)
          [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_1 :
        ∀ j ∈ ([79, 82, 83, 85, 86, 88, 102] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(2444812745, 2444812655, 1), (2444812745, 2377703791, 0), (2444812745, 2310594927, 1),
          (2444812745, 2243486063, 1), (2444812745, 2176377199, 0), (2444812745, 2109268335, 0),
          (2444812745, 2042159471, 0), (2444812745, 1975050607, 0), (2444812745, 1907941743, 1),
          (2444812745, 1840832879, 0), (2444812745, 1773724015, 0), (2444812745, 1706615151, 0),
          (2444812745, 1639506287, 1), (2444812745, 1572397423, 1), (2444812745, 1505288559, 0),
          (2444812745, 1438179695, 0), (2444812745, 1371070831, 0), (2444812745, 1303961967, 0),
          (2444812745, 1236853103, 1), (2444812745, 1169744239, 0), (2444812745, 1102635375, 1),
          (2444812745, 1035526511, 0), (2444812745, 968417647, 0), (2444812745, 901308783, 0),
          (2444812745, 834199919, 1), (2444812745, 767091055, 0), (2444812745, 699982191, 0),
          (2444812745, 632873327, 0), (2444812745, 565764463, 0), (2444812745, 498655599, 1),
          (2444812745, 431546735, 0), (2444812745, 364437871, 0), (2444812745, 297329007, 1),
          (2444812745, 230220143, 0), (2444812745, 163111279, 0), (2444812745, 96002415, 0),
          (2444812745, 28893551, 0), (2536666745, 2536666655, 1), (2536666745, 2469557791, 1),
          (2536666745, 2402448927, 1), (2536666745, 2335340063, 0), (2536666745, 2268231199, 1),
          (2536666745, 2201122335, 1), (2536666745, 2134013471, 1), (2536666745, 2066904607, 1),
          (2536666745, 1999795743, 1), (2536666745, 1932686879, 1), (2536666745, 1865578015, 1),
          (2536666745, 1798469151, 1), (2536666745, 1731360287, 0), (2536666745, 1664251423, 1),
          (2536666745, 1597142559, 0), (2536666745, 1530033695, 1), (2536666745, 1462924831, 1),
          (2536666745, 1395815967, 1), (2536666745, 1328707103, 1), (2536666745, 1261598239, 0),
          (2536666745, 1194489375, 1), (2536666745, 1127380511, 0), (2536666745, 1060271647, 0),
          (2536666745, 993162783, 1), (2536666745, 926053919, 0), (2536666745, 858945055, 1),
          (2536666745, 791836191, 1), (2536666745, 724727327, 1), (2536666745, 657618463, 0),
          (2536666745, 590509599, 0), (2536666745, 523400735, 0), (2536666745, 456291871, 0),
          (2536666745, 389183007, 0), (2536666745, 322074143, 0), (2536666745, 254965279, 1),
          (2536666745, 187856415, 0), (2536666745, 120747551, 1), (2536666745, 53638687, 0),
          (2567284745, 2567284655, 1), (2567284745, 2500175791, 1), (2567284745, 2433066927, 1),
          (2567284745, 2365958063, 0), (2567284745, 2298849199, 1), (2567284745, 2231740335, 1),
          (2567284745, 2164631471, 1), (2567284745, 2097522607, 1), (2567284745, 2030413743, 0),
          (2567284745, 1963304879, 1), (2567284745, 1896196015, 1), (2567284745, 1829087151, 1),
          (2567284745, 1761978287, 1), (2567284745, 1694869423, 1), (2567284745, 1627760559, 0),
          (2567284745, 1560651695, 0), (2567284745, 1493542831, 1), (2567284745, 1426433967, 0),
          (2567284745, 1359325103, 0), (2567284745, 1292216239, 0), (2567284745, 1225107375, 1),
          (2567284745, 1157998511, 0), (2567284745, 1090889647, 0), (2567284745, 1023780783, 0),
          (2567284745, 956671919, 0), (2567284745, 889563055, 0), (2567284745, 822454191, 0),
          (2567284745, 755345327, 1), (2567284745, 688236463, 1), (2567284745, 621127599, 0),
          (2567284745, 554018735, 0), (2567284745, 486909871, 1), (2567284745, 419801007, 0),
          (2567284745, 352692143, 1), (2567284745, 285583279, 1), (2567284745, 218474415, 1),
          (2567284745, 151365551, 0), (2567284745, 84256687, 0), (2567284745, 17147823, 1),
          (2628520745, 2628520655, 1), (2628520745, 2561411791, 1), (2628520745, 2494302927, 1),
          (2628520745, 2427194063, 1), (2628520745, 2360085199, 1), (2628520745, 2292976335, 1),
          (2628520745, 2225867471, 1), (2628520745, 2158758607, 0), (2628520745, 2091649743, 1),
          (2628520745, 2024540879, 0), (2628520745, 1957432015, 0), (2628520745, 1890323151, 0),
          (2628520745, 1823214287, 0), (2628520745, 1756105423, 0), (2628520745, 1688996559, 0),
          (2628520745, 1621887695, 1), (2628520745, 1554778831, 1), (2628520745, 1487669967, 0),
          (2628520745, 1420561103, 0), (2628520745, 1353452239, 0), (2628520745, 1286343375, 0),
          (2628520745, 1219234511, 1), (2628520745, 1152125647, 0), (2628520745, 1085016783, 1),
          (2628520745, 1017907919, 0), (2628520745, 950799055, 1), (2628520745, 883690191, 0),
          (2628520745, 816581327, 1), (2628520745, 749472463, 0), (2628520745, 682363599, 0),
          (2628520745, 615254735, 1), (2628520745, 548145871, 1), (2628520745, 481037007, 1),
          (2628520745, 413928143, 1), (2628520745, 346819279, 0), (2628520745, 279710415, 1),
          (2628520745, 212601551, 1), (2628520745, 145492687, 0), (2628520745, 78383823, 1),
          (2628520745, 11274959, 0), (2659138745, 2659138655, 1), (2659138745, 2592029791, 1),
          (2659138745, 2524920927, 1), (2659138745, 2457812063, 0), (2659138745, 2390703199, 1),
          (2659138745, 2323594335, 0), (2659138745, 2256485471, 1), (2659138745, 2189376607, 1),
          (2659138745, 2122267743, 0), (2659138745, 2055158879, 1), (2659138745, 1988050015, 1),
          (2659138745, 1920941151, 0), (2659138745, 1853832287, 1), (2659138745, 1786723423, 0),
          (2659138745, 1719614559, 1), (2659138745, 1652505695, 1), (2659138745, 1585396831, 1),
          (2659138745, 1518287967, 0), (2659138745, 1451179103, 1), (2659138745, 1384070239, 1),
          (2659138745, 1316961375, 1), (2659138745, 1249852511, 1), (2659138745, 1182743647, 0),
          (2659138745, 1115634783, 1), (2659138745, 1048525919, 0), (2659138745, 981417055, 0),
          (2659138745, 914308191, 0), (2659138745, 847199327, 0), (2659138745, 780090463, 0),
          (2659138745, 712981599, 0), (2659138745, 645872735, 1), (2659138745, 578763871, 1),
          (2659138745, 511655007, 0), (2659138745, 444546143, 0), (2659138745, 377437279, 1),
          (2659138745, 310328415, 0), (2659138745, 243219551, 1), (2659138745, 176110687, 0),
          (2659138745, 109001823, 1), (2659138745, 41892959, 0), (2720374745, 2720374655, 1),
          (2720374745, 2653265791, 1), (2720374745, 2586156927, 1), (2720374745, 2519048063, 1),
          (2720374745, 2451939199, 0), (2720374745, 2384830335, 0), (2720374745, 2317721471, 0),
          (2720374745, 2250612607, 0), (2720374745, 2183503743, 1), (2720374745, 2116394879, 1),
          (2720374745, 2049286015, 1), (2720374745, 1982177151, 0), (2720374745, 1915068287, 1),
          (2720374745, 1847959423, 0), (2720374745, 1780850559, 0), (2720374745, 1713741695, 1),
          (2720374745, 1646632831, 1), (2720374745, 1579523967, 1), (2720374745, 1512415103, 1),
          (2720374745, 1445306239, 1), (2720374745, 1378197375, 0), (2720374745, 1311088511, 1),
          (2720374745, 1243979647, 0), (2720374745, 1176870783, 1), (2720374745, 1109761919, 0),
          (2720374745, 1042653055, 1), (2720374745, 975544191, 1), (2720374745, 908435327, 0),
          (2720374745, 841326463, 1), (2720374745, 774217599, 1), (2720374745, 707108735, 1),
          (2720374745, 639999871, 0), (2720374745, 572891007, 1), (2720374745, 505782143, 1),
          (2720374745, 438673279, 1), (2720374745, 371564415, 0), (2720374745, 304455551, 1),
          (2720374745, 237346687, 0), (2720374745, 170237823, 1), (2720374745, 103128959, 0),
          (2720374745, 36020095, 0), (3149026745, 3149026655, 0), (3149026745, 3081917791, 0),
          (3149026745, 3014808927, 1), (3149026745, 2947700063, 1), (3149026745, 2880591199, 0),
          (3149026745, 2813482335, 1), (3149026745, 2746373471, 0), (3149026745, 2679264607, 1),
          (3149026745, 2612155743, 0), (3149026745, 2545046879, 0), (3149026745, 2477938015, 1),
          (3149026745, 2410829151, 0), (3149026745, 2343720287, 1), (3149026745, 2276611423, 0),
          (3149026745, 2209502559, 1), (3149026745, 2142393695, 1), (3149026745, 2075284831, 0),
          (3149026745, 2008175967, 1), (3149026745, 1941067103, 0), (3149026745, 1873958239, 1),
          (3149026745, 1806849375, 0), (3149026745, 1739740511, 0), (3149026745, 1672631647, 0),
          (3149026745, 1605522783, 0), (3149026745, 1538413919, 1), (3149026745, 1471305055, 0),
          (3149026745, 1404196191, 1), (3149026745, 1337087327, 0), (3149026745, 1269978463, 1),
          (3149026745, 1202869599, 0), (3149026745, 1135760735, 1), (3149026745, 1068651871, 1),
          (3149026745, 1001543007, 0), (3149026745, 934434143, 1), (3149026745, 867325279, 0),
          (3149026745, 800216415, 1), (3149026745, 733107551, 1), (3149026745, 665998687, 1),
          (3149026745, 598889823, 0), (3149026745, 531780959, 1), (3149026745, 464672095, 0),
          (3149026745, 397563231, 1), (3149026745, 330454367, 1), (3149026745, 263345503, 0),
          (3149026745, 196236639, 1), (3149026745, 129127775, 1), (3149026745, 62018911, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 282
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (25990745 + 30618000*79)
          [1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*82)
          [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*83)
          [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*85)
          [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*86)
          [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*88)
          [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*102)
          [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_2 :
        ∀ j ∈ ([103, 106, 114, 127, 128, 139] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(3179644745, 3179644655, 1), (3179644745, 3112535791, 0), (3179644745, 3045426927, 1),
          (3179644745, 2978318063, 1), (3179644745, 2911209199, 0), (3179644745, 2844100335, 1),
          (3179644745, 2776991471, 1), (3179644745, 2709882607, 1), (3179644745, 2642773743, 1),
          (3179644745, 2575664879, 0), (3179644745, 2508556015, 0), (3179644745, 2441447151, 0),
          (3179644745, 2374338287, 0), (3179644745, 2307229423, 1), (3179644745, 2240120559, 0),
          (3179644745, 2173011695, 1), (3179644745, 2105902831, 1), (3179644745, 2038793967, 0),
          (3179644745, 1971685103, 0), (3179644745, 1904576239, 1), (3179644745, 1837467375, 0),
          (3179644745, 1770358511, 1), (3179644745, 1703249647, 1), (3179644745, 1636140783, 1),
          (3179644745, 1569031919, 1), (3179644745, 1501923055, 0), (3179644745, 1434814191, 1),
          (3179644745, 1367705327, 0), (3179644745, 1300596463, 0), (3179644745, 1233487599, 0),
          (3179644745, 1166378735, 0), (3179644745, 1099269871, 1), (3179644745, 1032161007, 1),
          (3179644745, 965052143, 1), (3179644745, 897943279, 0), (3179644745, 830834415, 0),
          (3179644745, 763725551, 1), (3179644745, 696616687, 1), (3179644745, 629507823, 1),
          (3179644745, 562398959, 1), (3179644745, 495290095, 0), (3179644745, 428181231, 1),
          (3179644745, 361072367, 1), (3179644745, 293963503, 1), (3179644745, 226854639, 0),
          (3179644745, 159745775, 1), (3179644745, 92636911, 1), (3179644745, 25528047, 1),
          (3271498745, 3271498655, 1), (3271498745, 3204389791, 1), (3271498745, 3137280927, 1),
          (3271498745, 3070172063, 0), (3271498745, 3003063199, 1), (3271498745, 2935954335, 0),
          (3271498745, 2868845471, 0), (3271498745, 2801736607, 1), (3271498745, 2734627743, 0),
          (3271498745, 2667518879, 0), (3271498745, 2600410015, 0), (3271498745, 2533301151, 0),
          (3271498745, 2466192287, 0), (3271498745, 2399083423, 1), (3271498745, 2331974559, 0),
          (3271498745, 2264865695, 1), (3271498745, 2197756831, 1), (3271498745, 2130647967, 0),
          (3271498745, 2063539103, 0), (3271498745, 1996430239, 1), (3271498745, 1929321375, 1),
          (3271498745, 1862212511, 0), (3271498745, 1795103647, 1), (3271498745, 1727994783, 1),
          (3271498745, 1660885919, 1), (3271498745, 1593777055, 1), (3271498745, 1526668191, 0),
          (3271498745, 1459559327, 1), (3271498745, 1392450463, 0), (3271498745, 1325341599, 0),
          (3271498745, 1258232735, 0), (3271498745, 1191123871, 0), (3271498745, 1124015007, 1),
          (3271498745, 1056906143, 0), (3271498745, 989797279, 1), (3271498745, 922688415, 0),
          (3271498745, 855579551, 1), (3271498745, 788470687, 0), (3271498745, 721361823, 1),
          (3271498745, 654252959, 1), (3271498745, 587144095, 0), (3271498745, 520035231, 0),
          (3271498745, 452926367, 1), (3271498745, 385817503, 0), (3271498745, 318708639, 0),
          (3271498745, 251599775, 0), (3271498745, 184490911, 1), (3271498745, 117382047, 0),
          (3271498745, 50273183, 1), (3516442745, 3516442655, 0), (3516442745, 3449333791, 1),
          (3516442745, 3382224927, 1), (3516442745, 3315116063, 0), (3516442745, 3248007199, 0),
          (3516442745, 3180898335, 1), (3516442745, 3113789471, 1), (3516442745, 3046680607, 1),
          (3516442745, 2979571743, 0), (3516442745, 2912462879, 0), (3516442745, 2845354015, 0),
          (3516442745, 2778245151, 0), (3516442745, 2711136287, 1), (3516442745, 2644027423, 0),
          (3516442745, 2576918559, 1), (3516442745, 2509809695, 1), (3516442745, 2442700831, 0),
          (3516442745, 2375591967, 0), (3516442745, 2308483103, 0), (3516442745, 2241374239, 1),
          (3516442745, 2174265375, 0), (3516442745, 2107156511, 0), (3516442745, 2040047647, 0),
          (3516442745, 1972938783, 0), (3516442745, 1905829919, 0), (3516442745, 1838721055, 0),
          (3516442745, 1771612191, 1), (3516442745, 1704503327, 1), (3516442745, 1637394463, 1),
          (3516442745, 1570285599, 1), (3516442745, 1503176735, 1), (3516442745, 1436067871, 0),
          (3516442745, 1368959007, 0), (3516442745, 1301850143, 0), (3516442745, 1234741279, 1),
          (3516442745, 1167632415, 0), (3516442745, 1100523551, 1), (3516442745, 1033414687, 1),
          (3516442745, 966305823, 0), (3516442745, 899196959, 0), (3516442745, 832088095, 0),
          (3516442745, 764979231, 1), (3516442745, 697870367, 1), (3516442745, 630761503, 0),
          (3516442745, 563652639, 0), (3516442745, 496543775, 1), (3516442745, 429434911, 1),
          (3516442745, 362326047, 1), (3516442745, 295217183, 0), (3516442745, 228108319, 0),
          (3516442745, 160999455, 1), (3516442745, 93890591, 0), (3516442745, 26781727, 0),
          (3914476745, 3158281345, 1), (3914476745, 3091172481, 0), (3914476745, 3024063617, 1),
          (3914476745, 2956954753, 0), (3914476745, 2889845889, 0), (3914476745, 2822737025, 0),
          (3914476745, 2755628161, 0), (3914476745, 2688519297, 1), (3914476745, 2621410433, 1),
          (3914476745, 2554301569, 1), (3914476745, 2487192705, 0), (3914476745, 2420083841, 0),
          (3914476745, 2352974977, 1), (3914476745, 2285866113, 1), (3914476745, 2218757249, 1),
          (3914476745, 2151648385, 0), (3914476745, 2084539521, 0), (3914476745, 2017430657, 1),
          (3914476745, 1950321793, 1), (3914476745, 1883212929, 1), (3914476745, 1816104065, 0),
          (3914476745, 1748995201, 1), (3914476745, 1681886337, 1), (3914476745, 1614777473, 0),
          (3914476745, 1547668609, 1), (3914476745, 1480559745, 0), (3914476745, 1413450881, 1),
          (3914476745, 1346342017, 0), (3914476745, 1279233153, 0), (3914476745, 1212124289, 1),
          (3914476745, 1145015425, 0), (3914476745, 1077906561, 1), (3914476745, 1010797697, 0),
          (3914476745, 943688833, 1), (3914476745, 876579969, 0), (3914476745, 809471105, 1),
          (3914476745, 742362241, 1), (3914476745, 675253377, 1), (3914476745, 608144513, 1),
          (3914476745, 541035649, 1), (3914476745, 473926785, 1), (3914476745, 406817921, 0),
          (3914476745, 339709057, 0), (3914476745, 272600193, 0), (3914476745, 205491329, 1),
          (3914476745, 138382465, 1), (3914476745, 71273601, 1), (3914476745, 4164737, 0),
          (3945094745, 3127663345, 0), (3945094745, 3060554481, 0), (3945094745, 2993445617, 1),
          (3945094745, 2926336753, 0), (3945094745, 2859227889, 1), (3945094745, 2792119025, 1),
          (3945094745, 2725010161, 0), (3945094745, 2657901297, 1), (3945094745, 2590792433, 1),
          (3945094745, 2523683569, 1), (3945094745, 2456574705, 0), (3945094745, 2389465841, 1),
          (3945094745, 2322356977, 1), (3945094745, 2255248113, 0), (3945094745, 2188139249, 1),
          (3945094745, 2121030385, 0), (3945094745, 2053921521, 0), (3945094745, 1986812657, 0),
          (3945094745, 1919703793, 0), (3945094745, 1852594929, 0), (3945094745, 1785486065, 0),
          (3945094745, 1718377201, 0), (3945094745, 1651268337, 0), (3945094745, 1584159473, 1),
          (3945094745, 1517050609, 0), (3945094745, 1449941745, 1), (3945094745, 1382832881, 1),
          (3945094745, 1315724017, 1), (3945094745, 1248615153, 0), (3945094745, 1181506289, 0),
          (3945094745, 1114397425, 0), (3945094745, 1047288561, 0), (3945094745, 980179697, 0),
          (3945094745, 913070833, 0), (3945094745, 845961969, 1), (3945094745, 778853105, 1),
          (3945094745, 711744241, 1), (3945094745, 644635377, 0), (3945094745, 577526513, 1),
          (3945094745, 510417649, 1), (3945094745, 443308785, 0), (3945094745, 376199921, 1),
          (3945094745, 309091057, 0), (3945094745, 241982193, 1), (3945094745, 174873329, 1),
          (3945094745, 107764465, 0), (3945094745, 40655601, 1), (4281892745, 2790865345, 0),
          (4281892745, 2723756481, 1), (4281892745, 2656647617, 0), (4281892745, 2589538753, 0),
          (4281892745, 2522429889, 0), (4281892745, 2455321025, 0), (4281892745, 2388212161, 0),
          (4281892745, 2321103297, 0), (4281892745, 2253994433, 1), (4281892745, 2186885569, 0),
          (4281892745, 2119776705, 0), (4281892745, 2052667841, 1), (4281892745, 1985558977, 1),
          (4281892745, 1918450113, 0), (4281892745, 1851341249, 1), (4281892745, 1784232385, 0),
          (4281892745, 1717123521, 1), (4281892745, 1650014657, 1), (4281892745, 1582905793, 1),
          (4281892745, 1515796929, 0), (4281892745, 1448688065, 0), (4281892745, 1381579201, 1),
          (4281892745, 1314470337, 0), (4281892745, 1247361473, 1), (4281892745, 1180252609, 0),
          (4281892745, 1113143745, 0), (4281892745, 1046034881, 0), (4281892745, 978926017, 1),
          (4281892745, 911817153, 0), (4281892745, 844708289, 0), (4281892745, 777599425, 0),
          (4281892745, 710490561, 1), (4281892745, 643381697, 1), (4281892745, 576272833, 1),
          (4281892745, 509163969, 0), (4281892745, 442055105, 0), (4281892745, 374946241, 1),
          (4281892745, 307837377, 0), (4281892745, 240728513, 1), (4281892745, 173619649, 1),
          (4281892745, 106510785, 0), (4281892745, 39401921, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 287
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (25990745 + 30618000*103)
          [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*106)
          [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*114)
          [0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*127)
          [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*128)
          [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*139)
          [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_3 :
        ∀ j ∈ ([146, 148, 149, 151, 152, 157, 159, 167, 169] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(4496218745, 2576539345, 1), (4496218745, 2509430481, 0), (4496218745, 2442321617, 0),
          (4496218745, 2375212753, 0), (4496218745, 2308103889, 0), (4496218745, 2240995025, 1),
          (4496218745, 2173886161, 0), (4496218745, 2106777297, 0), (4496218745, 2039668433, 0),
          (4496218745, 1972559569, 1), (4496218745, 1905450705, 1), (4496218745, 1838341841, 0),
          (4496218745, 1771232977, 1), (4496218745, 1704124113, 1), (4496218745, 1637015249, 1),
          (4496218745, 1569906385, 0), (4496218745, 1502797521, 0), (4496218745, 1435688657, 0),
          (4496218745, 1368579793, 1), (4496218745, 1301470929, 0), (4496218745, 1234362065, 1),
          (4496218745, 1167253201, 0), (4496218745, 1100144337, 1), (4496218745, 1033035473, 0),
          (4496218745, 965926609, 1), (4496218745, 898817745, 1), (4496218745, 831708881, 1),
          (4496218745, 764600017, 0), (4496218745, 697491153, 0), (4496218745, 630382289, 0),
          (4496218745, 563273425, 1), (4496218745, 496164561, 1), (4496218745, 429055697, 0),
          (4496218745, 361946833, 0), (4496218745, 294837969, 0), (4496218745, 227729105, 0),
          (4496218745, 160620241, 1), (4496218745, 93511377, 1), (4496218745, 26402513, 0),
          (4557454745, 2515303345, 1), (4557454745, 2448194481, 1), (4557454745, 2381085617, 0),
          (4557454745, 2313976753, 1), (4557454745, 2246867889, 1), (4557454745, 2179759025, 0),
          (4557454745, 2112650161, 1), (4557454745, 2045541297, 1), (4557454745, 1978432433, 1),
          (4557454745, 1911323569, 0), (4557454745, 1844214705, 0), (4557454745, 1777105841, 0),
          (4557454745, 1709996977, 1), (4557454745, 1642888113, 1), (4557454745, 1575779249, 0),
          (4557454745, 1508670385, 0), (4557454745, 1441561521, 0), (4557454745, 1374452657, 1),
          (4557454745, 1307343793, 1), (4557454745, 1240234929, 0), (4557454745, 1173126065, 1),
          (4557454745, 1106017201, 0), (4557454745, 1038908337, 1), (4557454745, 971799473, 1),
          (4557454745, 904690609, 0), (4557454745, 837581745, 1), (4557454745, 770472881, 1),
          (4557454745, 703364017, 0), (4557454745, 636255153, 1), (4557454745, 569146289, 0),
          (4557454745, 502037425, 0), (4557454745, 434928561, 0), (4557454745, 367819697, 0),
          (4557454745, 300710833, 1), (4557454745, 233601969, 1), (4557454745, 166493105, 1),
          (4557454745, 99384241, 1), (4557454745, 32275377, 1), (4588072745, 2484685345, 1),
          (4588072745, 2417576481, 0), (4588072745, 2350467617, 1), (4588072745, 2283358753, 0),
          (4588072745, 2216249889, 1), (4588072745, 2149141025, 1), (4588072745, 2082032161, 1),
          (4588072745, 2014923297, 1), (4588072745, 1947814433, 1), (4588072745, 1880705569, 1),
          (4588072745, 1813596705, 1), (4588072745, 1746487841, 0), (4588072745, 1679378977, 0),
          (4588072745, 1612270113, 0), (4588072745, 1545161249, 1), (4588072745, 1478052385, 0),
          (4588072745, 1410943521, 0), (4588072745, 1343834657, 1), (4588072745, 1276725793, 0),
          (4588072745, 1209616929, 1), (4588072745, 1142508065, 1), (4588072745, 1075399201, 0),
          (4588072745, 1008290337, 0), (4588072745, 941181473, 0), (4588072745, 874072609, 0),
          (4588072745, 806963745, 0), (4588072745, 739854881, 1), (4588072745, 672746017, 1),
          (4588072745, 605637153, 1), (4588072745, 538528289, 0), (4588072745, 471419425, 0),
          (4588072745, 404310561, 1), (4588072745, 337201697, 0), (4588072745, 270092833, 0),
          (4588072745, 202983969, 0), (4588072745, 135875105, 0), (4588072745, 68766241, 1),
          (4588072745, 1657377, 1), (4649308745, 2423449345, 1), (4649308745, 2356340481, 1),
          (4649308745, 2289231617, 0), (4649308745, 2222122753, 0), (4649308745, 2155013889, 1),
          (4649308745, 2087905025, 0), (4649308745, 2020796161, 0), (4649308745, 1953687297, 1),
          (4649308745, 1886578433, 1), (4649308745, 1819469569, 1), (4649308745, 1752360705, 0),
          (4649308745, 1685251841, 0), (4649308745, 1618142977, 0), (4649308745, 1551034113, 0),
          (4649308745, 1483925249, 1), (4649308745, 1416816385, 1), (4649308745, 1349707521, 0),
          (4649308745, 1282598657, 1), (4649308745, 1215489793, 0), (4649308745, 1148380929, 1),
          (4649308745, 1081272065, 1), (4649308745, 1014163201, 1), (4649308745, 947054337, 1),
          (4649308745, 879945473, 0), (4649308745, 812836609, 1), (4649308745, 745727745, 1),
          (4649308745, 678618881, 0), (4649308745, 611510017, 1), (4649308745, 544401153, 1),
          (4649308745, 477292289, 0), (4649308745, 410183425, 1), (4649308745, 343074561, 1),
          (4649308745, 275965697, 1), (4649308745, 208856833, 0), (4649308745, 141747969, 0),
          (4649308745, 74639105, 0), (4649308745, 7530241, 0), (4679926745, 2392831345, 1),
          (4679926745, 2325722481, 0), (4679926745, 2258613617, 0), (4679926745, 2191504753, 0),
          (4679926745, 2124395889, 1), (4679926745, 2057287025, 0), (4679926745, 1990178161, 0),
          (4679926745, 1923069297, 1), (4679926745, 1855960433, 0), (4679926745, 1788851569, 0),
          (4679926745, 1721742705, 1), (4679926745, 1654633841, 1), (4679926745, 1587524977, 1),
          (4679926745, 1520416113, 1), (4679926745, 1453307249, 0), (4679926745, 1386198385, 0),
          (4679926745, 1319089521, 1), (4679926745, 1251980657, 0), (4679926745, 1184871793, 0),
          (4679926745, 1117762929, 0), (4679926745, 1050654065, 1), (4679926745, 983545201, 1),
          (4679926745, 916436337, 0), (4679926745, 849327473, 0), (4679926745, 782218609, 1),
          (4679926745, 715109745, 0), (4679926745, 648000881, 0), (4679926745, 580892017, 1),
          (4679926745, 513783153, 1), (4679926745, 446674289, 0), (4679926745, 379565425, 0),
          (4679926745, 312456561, 1), (4679926745, 245347697, 1), (4679926745, 178238833, 0),
          (4679926745, 111129969, 1), (4679926745, 44021105, 0), (4833016745, 2239741345, 1),
          (4833016745, 2172632481, 0), (4833016745, 2105523617, 1), (4833016745, 2038414753, 1),
          (4833016745, 1971305889, 0), (4833016745, 1904197025, 0), (4833016745, 1837088161, 0),
          (4833016745, 1769979297, 0), (4833016745, 1702870433, 0), (4833016745, 1635761569, 0),
          (4833016745, 1568652705, 1), (4833016745, 1501543841, 1), (4833016745, 1434434977, 1),
          (4833016745, 1367326113, 1), (4833016745, 1300217249, 0), (4833016745, 1233108385, 0),
          (4833016745, 1165999521, 0), (4833016745, 1098890657, 1), (4833016745, 1031781793, 1),
          (4833016745, 964672929, 0), (4833016745, 897564065, 0), (4833016745, 830455201, 0),
          (4833016745, 763346337, 1), (4833016745, 696237473, 0), (4833016745, 629128609, 1),
          (4833016745, 562019745, 0), (4833016745, 494910881, 1), (4833016745, 427802017, 1),
          (4833016745, 360693153, 1), (4833016745, 293584289, 0), (4833016745, 226475425, 1),
          (4833016745, 159366561, 1), (4833016745, 92257697, 0), (4833016745, 25148833, 0),
          (4894252745, 2178505345, 1), (4894252745, 2111396481, 0), (4894252745, 2044287617, 0),
          (4894252745, 1977178753, 1), (4894252745, 1910069889, 1), (4894252745, 1842961025, 1),
          (4894252745, 1775852161, 1), (4894252745, 1708743297, 1), (4894252745, 1641634433, 0),
          (4894252745, 1574525569, 1), (4894252745, 1507416705, 0), (4894252745, 1440307841, 0),
          (4894252745, 1373198977, 0), (4894252745, 1306090113, 1), (4894252745, 1238981249, 1),
          (4894252745, 1171872385, 0), (4894252745, 1104763521, 0), (4894252745, 1037654657, 1),
          (4894252745, 970545793, 1), (4894252745, 903436929, 0), (4894252745, 836328065, 0),
          (4894252745, 769219201, 1), (4894252745, 702110337, 0), (4894252745, 635001473, 1),
          (4894252745, 567892609, 1), (4894252745, 500783745, 0), (4894252745, 433674881, 1),
          (4894252745, 366566017, 0), (4894252745, 299457153, 0), (4894252745, 232348289, 0),
          (4894252745, 165239425, 0), (4894252745, 98130561, 0), (4894252745, 31021697, 1),
          (5139196745, 1933561345, 1), (5139196745, 1866452481, 0), (5139196745, 1799343617, 0),
          (5139196745, 1732234753, 0), (5139196745, 1665125889, 0), (5139196745, 1598017025, 0),
          (5139196745, 1530908161, 1), (5139196745, 1463799297, 0), (5139196745, 1396690433, 1),
          (5139196745, 1329581569, 0), (5139196745, 1262472705, 1), (5139196745, 1195363841, 1),
          (5139196745, 1128254977, 1), (5139196745, 1061146113, 0), (5139196745, 994037249, 1),
          (5139196745, 926928385, 1), (5139196745, 859819521, 1), (5139196745, 792710657, 1),
          (5139196745, 725601793, 0), (5139196745, 658492929, 1), (5139196745, 591384065, 1),
          (5139196745, 524275201, 1), (5139196745, 457166337, 0), (5139196745, 390057473, 1),
          (5139196745, 322948609, 0), (5139196745, 255839745, 0), (5139196745, 188730881, 0),
          (5139196745, 121622017, 0), (5139196745, 54513153, 1), (5200432745, 1872325345, 0),
          (5200432745, 1805216481, 1), (5200432745, 1738107617, 0), (5200432745, 1670998753, 0),
          (5200432745, 1603889889, 1), (5200432745, 1536781025, 1), (5200432745, 1469672161, 0),
          (5200432745, 1402563297, 1), (5200432745, 1335454433, 0), (5200432745, 1268345569, 1),
          (5200432745, 1201236705, 0), (5200432745, 1134127841, 1), (5200432745, 1067018977, 1),
          (5200432745, 999910113, 1), (5200432745, 932801249, 1), (5200432745, 865692385, 1),
          (5200432745, 798583521, 0), (5200432745, 731474657, 1), (5200432745, 664365793, 1),
          (5200432745, 597256929, 0), (5200432745, 530148065, 1), (5200432745, 463039201, 1),
          (5200432745, 395930337, 1), (5200432745, 328821473, 1), (5200432745, 261712609, 1),
          (5200432745, 194603745, 1), (5200432745, 127494881, 0), (5200432745, 60386017, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 312
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (25990745 + 30618000*146)
          [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*148)
          [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*149)
          [1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*151)
          [1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*152)
          [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*157)
          [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*159)
          [1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*167)
          [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*169)
          [0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_4 :
        ∀ j ∈ ([172, 173, 178, 181, 184, 191, 201, 202, 205, 212, 214, 215, 219, 222, 223, 226] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(5292286745, 1780471345, 1), (5292286745, 1713362481, 1), (5292286745, 1646253617, 0),
          (5292286745, 1579144753, 1), (5292286745, 1512035889, 0), (5292286745, 1444927025, 0),
          (5292286745, 1377818161, 1), (5292286745, 1310709297, 1), (5292286745, 1243600433, 1),
          (5292286745, 1176491569, 1), (5292286745, 1109382705, 1), (5292286745, 1042273841, 1),
          (5292286745, 975164977, 1), (5292286745, 908056113, 1), (5292286745, 840947249, 1),
          (5292286745, 773838385, 0), (5292286745, 706729521, 0), (5292286745, 639620657, 1),
          (5292286745, 572511793, 0), (5292286745, 505402929, 0), (5292286745, 438294065, 0),
          (5292286745, 371185201, 1), (5292286745, 304076337, 0), (5292286745, 236967473, 1),
          (5292286745, 169858609, 0), (5292286745, 102749745, 0), (5292286745, 35640881, 0),
          (5322904745, 1749853345, 0), (5322904745, 1682744481, 0), (5322904745, 1615635617, 1),
          (5322904745, 1548526753, 1), (5322904745, 1481417889, 1), (5322904745, 1414309025, 1),
          (5322904745, 1347200161, 0), (5322904745, 1280091297, 1), (5322904745, 1212982433, 0),
          (5322904745, 1145873569, 1), (5322904745, 1078764705, 1), (5322904745, 1011655841, 1),
          (5322904745, 944546977, 1), (5322904745, 877438113, 1), (5322904745, 810329249, 0),
          (5322904745, 743220385, 1), (5322904745, 676111521, 0), (5322904745, 609002657, 1),
          (5322904745, 541893793, 1), (5322904745, 474784929, 0), (5322904745, 407676065, 1),
          (5322904745, 340567201, 0), (5322904745, 273458337, 1), (5322904745, 206349473, 0),
          (5322904745, 139240609, 0), (5322904745, 72131745, 0), (5322904745, 5022881, 0),
          (5475994745, 1596763345, 1), (5475994745, 1529654481, 1), (5475994745, 1462545617, 1),
          (5475994745, 1395436753, 1), (5475994745, 1328327889, 1), (5475994745, 1261219025, 0),
          (5475994745, 1194110161, 1), (5475994745, 1127001297, 1), (5475994745, 1059892433, 0),
          (5475994745, 992783569, 0), (5475994745, 925674705, 0), (5475994745, 858565841, 0),
          (5475994745, 791456977, 1), (5475994745, 724348113, 1), (5475994745, 657239249, 0),
          (5475994745, 590130385, 0), (5475994745, 523021521, 1), (5475994745, 455912657, 1),
          (5475994745, 388803793, 0), (5475994745, 321694929, 1), (5475994745, 254586065, 1),
          (5475994745, 187477201, 1), (5475994745, 120368337, 0), (5475994745, 53259473, 0),
          (5567848745, 1504909345, 0), (5567848745, 1437800481, 1), (5567848745, 1370691617, 0),
          (5567848745, 1303582753, 0), (5567848745, 1236473889, 1), (5567848745, 1169365025, 1),
          (5567848745, 1102256161, 1), (5567848745, 1035147297, 1), (5567848745, 968038433, 1),
          (5567848745, 900929569, 1), (5567848745, 833820705, 0), (5567848745, 766711841, 0),
          (5567848745, 699602977, 1), (5567848745, 632494113, 1), (5567848745, 565385249, 1),
          (5567848745, 498276385, 1), (5567848745, 431167521, 0), (5567848745, 364058657, 1),
          (5567848745, 296949793, 1), (5567848745, 229840929, 0), (5567848745, 162732065, 0),
          (5567848745, 95623201, 1), (5567848745, 28514337, 1), (5659702745, 1413055345, 0),
          (5659702745, 1345946481, 1), (5659702745, 1278837617, 0), (5659702745, 1211728753, 0),
          (5659702745, 1144619889, 0), (5659702745, 1077511025, 1), (5659702745, 1010402161, 0),
          (5659702745, 943293297, 1), (5659702745, 876184433, 1), (5659702745, 809075569, 0),
          (5659702745, 741966705, 0), (5659702745, 674857841, 0), (5659702745, 607748977, 1),
          (5659702745, 540640113, 0), (5659702745, 473531249, 1), (5659702745, 406422385, 0),
          (5659702745, 339313521, 0), (5659702745, 272204657, 1), (5659702745, 205095793, 1),
          (5659702745, 137986929, 0), (5659702745, 70878065, 0), (5659702745, 3769201, 1),
          (5874028745, 1198729345, 0), (5874028745, 1131620481, 1), (5874028745, 1064511617, 0),
          (5874028745, 997402753, 0), (5874028745, 930293889, 1), (5874028745, 863185025, 1),
          (5874028745, 796076161, 0), (5874028745, 728967297, 0), (5874028745, 661858433, 0),
          (5874028745, 594749569, 1), (5874028745, 527640705, 1), (5874028745, 460531841, 1),
          (5874028745, 393422977, 1), (5874028745, 326314113, 1), (5874028745, 259205249, 0),
          (5874028745, 192096385, 0), (5874028745, 124987521, 0), (5874028745, 57878657, 0),
          (6180208745, 892549345, 0), (6180208745, 825440481, 1), (6180208745, 758331617, 1),
          (6180208745, 691222753, 0), (6180208745, 624113889, 1), (6180208745, 557005025, 1),
          (6180208745, 489896161, 0), (6180208745, 422787297, 1), (6180208745, 355678433, 1),
          (6180208745, 288569569, 0), (6180208745, 221460705, 1), (6180208745, 154351841, 1),
          (6180208745, 87242977, 0), (6180208745, 20134113, 1), (6210826745, 861931345, 1),
          (6210826745, 794822481, 1), (6210826745, 727713617, 0), (6210826745, 660604753, 1),
          (6210826745, 593495889, 0), (6210826745, 526387025, 1), (6210826745, 459278161, 1),
          (6210826745, 392169297, 0), (6210826745, 325060433, 1), (6210826745, 257951569, 0),
          (6210826745, 190842705, 0), (6210826745, 123733841, 1), (6210826745, 56624977, 0),
          (6302680745, 770077345, 0), (6302680745, 702968481, 1), (6302680745, 635859617, 0),
          (6302680745, 568750753, 0), (6302680745, 501641889, 1), (6302680745, 434533025, 1),
          (6302680745, 367424161, 0), (6302680745, 300315297, 0), (6302680745, 233206433, 1),
          (6302680745, 166097569, 0), (6302680745, 98988705, 1), (6302680745, 31879841, 1),
          (6517006745, 555751345, 1), (6517006745, 488642481, 0), (6517006745, 421533617, 1),
          (6517006745, 354424753, 0), (6517006745, 287315889, 0), (6517006745, 220207025, 0),
          (6517006745, 153098161, 1), (6517006745, 85989297, 0), (6517006745, 18880433, 1),
          (6578242745, 494515345, 0), (6578242745, 427406481, 0), (6578242745, 360297617, 1),
          (6578242745, 293188753, 0), (6578242745, 226079889, 1), (6578242745, 158971025, 0),
          (6578242745, 91862161, 0), (6578242745, 24753297, 0), (6608860745, 463897345, 0),
          (6608860745, 396788481, 0), (6608860745, 329679617, 0), (6608860745, 262570753, 0),
          (6608860745, 195461889, 1), (6608860745, 128353025, 1), (6608860745, 61244161, 0),
          (6731332745, 341425345, 1), (6731332745, 274316481, 1), (6731332745, 207207617, 0),
          (6731332745, 140098753, 1), (6731332745, 72989889, 0), (6731332745, 5881025, 0),
          (6823186745, 249571345, 0), (6823186745, 182462481, 0), (6823186745, 115353617, 1),
          (6823186745, 48244753, 0), (6853804745, 218953345, 1), (6853804745, 151844481, 1),
          (6853804745, 84735617, 1), (6853804745, 17626753, 1), (6945658745, 127099345, 1),
          (6945658745, 59990481, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 220
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (25990745 + 30618000*172)
          [1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*173)
          [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*178)
          [1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*181)
          [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*184)
          [0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*191)
          [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*201)
          [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*202)
          [1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*205)
          [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*212)
          [1, 0, 1, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*214)
          [0, 0, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*215)
          [0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*219)
          [1, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*222)
          [0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*223)
          [1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (25990745 + 30618000*226)
          [1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part22_0 1 (by decide)
    · exact part22_0 4 (by decide)
    · exact part22_0 5 (by decide)
    · exact part22_0 12 (by decide)
    · exact part22_0 13 (by decide)
    · exact part22_0 16 (by decide)
    · exact part22_0 23 (by decide)
    · exact part22_0 34 (by decide)
    · exact part22_0 41 (by decide)
    · exact part22_0 44 (by decide)
    · exact part22_0 51 (by decide)
    · exact part22_0 52 (by decide)
    · exact part22_0 61 (by decide)
    · exact part22_0 65 (by decide)
    · exact part22_0 72 (by decide)
    · exact part22_0 73 (by decide)
    · exact part22_0 76 (by decide)
    · exact part22_1 79 (by decide)
    · exact part22_1 82 (by decide)
    · exact part22_1 83 (by decide)
    · exact part22_1 85 (by decide)
    · exact part22_1 86 (by decide)
    · exact part22_1 88 (by decide)
    · exact part22_1 102 (by decide)
    · exact part22_2 103 (by decide)
    · exact part22_2 106 (by decide)
    · exact part22_2 114 (by decide)
    · exact part22_2 127 (by decide)
    · exact part22_2 128 (by decide)
    · exact part22_2 139 (by decide)
    · exact part22_3 146 (by decide)
    · exact part22_3 148 (by decide)
    · exact part22_3 149 (by decide)
    · exact part22_3 151 (by decide)
    · exact part22_3 152 (by decide)
    · exact part22_3 157 (by decide)
    · exact part22_3 159 (by decide)
    · exact part22_3 167 (by decide)
    · exact part22_3 169 (by decide)
    · exact part22_4 172 (by decide)
    · exact part22_4 173 (by decide)
    · exact part22_4 178 (by decide)
    · exact part22_4 181 (by decide)
    · exact part22_4 184 (by decide)
    · exact part22_4 191 (by decide)
    · exact part22_4 201 (by decide)
    · exact part22_4 202 (by decide)
    · exact part22_4 205 (by decide)
    · exact part22_4 212 (by decide)
    · exact part22_4 214 (by decide)
    · exact part22_4 215 (by decide)
    · exact part22_4 219 (by decide)
    · exact part22_4 222 (by decide)
    · exact part22_4 223 (by decide)
    · exact part22_4 226 (by decide)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem pair23 :
    (∀ j ∈ ([2, 19, 20, 25, 26, 33, 46, 55, 58, 60, 67, 81, 96, 100, 104, 107, 115, 117, 123, 130,
      131, 135, 136, 142, 144, 163, 165, 177, 190, 194, 199, 207, 209, 228, 229, 230] : List ℕ),
      (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) ∧
    (∀ j ∈ ([9, 22, 39, 40, 47, 54, 62, 68, 75, 89, 94, 145, 156, 166, 524, 530, 537, 556, 572,
      600, 622, 628, 632, 649, 655, 660, 670, 682] : List ℕ),
      (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) := by
  constructor
  · have part23_0 :
        ∀ j ∈ ([2, 19, 20, 25, 26, 33, 46, 55, 58, 60, 67, 81, 96] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(87226745, 87226655, 0), (87226745, 20117791, 0), (607732745, 607732655, 1), (607732745,
          540623791, 1), (607732745, 473514927, 1), (607732745, 406406063, 1), (607732745,
          339297199, 1), (607732745, 272188335, 1), (607732745, 205079471, 1), (607732745,
          137970607, 1), (607732745, 70861743, 0), (607732745, 3752879, 1), (638350745,
          638350655, 0), (638350745, 571241791, 1), (638350745, 504132927, 1), (638350745,
          437024063, 1), (638350745, 369915199, 1), (638350745, 302806335, 0), (638350745,
          235697471, 0), (638350745, 168588607, 1), (638350745, 101479743, 0), (638350745,
          34370879, 1), (791440745, 791440655, 1), (791440745, 724331791, 0), (791440745,
          657222927, 0), (791440745, 590114063, 0), (791440745, 523005199, 0), (791440745,
          455896335, 0), (791440745, 388787471, 1), (791440745, 321678607, 1), (791440745,
          254569743, 1), (791440745, 187460879, 1), (791440745, 120352015, 0), (791440745,
          53243151, 0), (822058745, 822058655, 0), (822058745, 754949791, 1), (822058745,
          687840927, 0), (822058745, 620732063, 0), (822058745, 553623199, 1), (822058745,
          486514335, 1), (822058745, 419405471, 1), (822058745, 352296607, 1), (822058745,
          285187743, 1), (822058745, 218078879, 0), (822058745, 150970015, 0), (822058745,
          83861151, 1), (822058745, 16752287, 1), (1036384745, 1036384655, 0), (1036384745,
          969275791, 0), (1036384745, 902166927, 0), (1036384745, 835058063, 0), (1036384745,
          767949199, 1), (1036384745, 700840335, 0), (1036384745, 633731471, 1), (1036384745,
          566622607, 0), (1036384745, 499513743, 1), (1036384745, 432404879, 1), (1036384745,
          365296015, 0), (1036384745, 298187151, 1), (1036384745, 231078287, 1), (1036384745,
          163969423, 0), (1036384745, 96860559, 1), (1036384745, 29751695, 0), (1434418745,
          1434418655, 0), (1434418745, 1367309791, 1), (1434418745, 1300200927, 0), (1434418745,
          1233092063, 0), (1434418745, 1165983199, 1), (1434418745, 1098874335, 0), (1434418745,
          1031765471, 0), (1434418745, 964656607, 1), (1434418745, 897547743, 0), (1434418745,
          830438879, 1), (1434418745, 763330015, 1), (1434418745, 696221151, 1), (1434418745,
          629112287, 0), (1434418745, 562003423, 1), (1434418745, 494894559, 0), (1434418745,
          427785695, 1), (1434418745, 360676831, 0), (1434418745, 293567967, 0), (1434418745,
          226459103, 0), (1434418745, 159350239, 0), (1434418745, 92241375, 0), (1434418745,
          25132511, 0), (1709980745, 1709980655, 1), (1709980745, 1642871791, 1), (1709980745,
          1575762927, 0), (1709980745, 1508654063, 1), (1709980745, 1441545199, 1), (1709980745,
          1374436335, 1), (1709980745, 1307327471, 1), (1709980745, 1240218607, 0), (1709980745,
          1173109743, 1), (1709980745, 1106000879, 0), (1709980745, 1038892015, 1), (1709980745,
          971783151, 0), (1709980745, 904674287, 0), (1709980745, 837565423, 0), (1709980745,
          770456559, 0), (1709980745, 703347695, 1), (1709980745, 636238831, 0), (1709980745,
          569129967, 0), (1709980745, 502021103, 0), (1709980745, 434912239, 0), (1709980745,
          367803375, 1), (1709980745, 300694511, 1), (1709980745, 233585647, 0), (1709980745,
          166476783, 1), (1709980745, 99367919, 1), (1709980745, 32259055, 1), (1801834745,
          1801834655, 0), (1801834745, 1734725791, 0), (1801834745, 1667616927, 1), (1801834745,
          1600508063, 0), (1801834745, 1533399199, 1), (1801834745, 1466290335, 1), (1801834745,
          1399181471, 1), (1801834745, 1332072607, 0), (1801834745, 1264963743, 0), (1801834745,
          1197854879, 1), (1801834745, 1130746015, 0), (1801834745, 1063637151, 0), (1801834745,
          996528287, 1), (1801834745, 929419423, 1), (1801834745, 862310559, 0), (1801834745,
          795201695, 1), (1801834745, 728092831, 0), (1801834745, 660983967, 1), (1801834745,
          593875103, 1), (1801834745, 526766239, 0), (1801834745, 459657375, 1), (1801834745,
          392548511, 1), (1801834745, 325439647, 1), (1801834745, 258330783, 1), (1801834745,
          191221919, 1), (1801834745, 124113055, 0), (1801834745, 57004191, 0), (1863070745,
          1863070655, 0), (1863070745, 1795961791, 1), (1863070745, 1728852927, 1), (1863070745,
          1661744063, 1), (1863070745, 1594635199, 1), (1863070745, 1527526335, 0), (1863070745,
          1460417471, 1), (1863070745, 1393308607, 0), (1863070745, 1326199743, 0), (1863070745,
          1259090879, 1), (1863070745, 1191982015, 0), (1863070745, 1124873151, 0), (1863070745,
          1057764287, 0), (1863070745, 990655423, 0), (1863070745, 923546559, 0), (1863070745,
          856437695, 0), (1863070745, 789328831, 1), (1863070745, 722219967, 1), (1863070745,
          655111103, 0), (1863070745, 588002239, 0), (1863070745, 520893375, 1), (1863070745,
          453784511, 1), (1863070745, 386675647, 1), (1863070745, 319566783, 1), (1863070745,
          252457919, 0), (1863070745, 185349055, 0), (1863070745, 118240191, 0), (1863070745,
          51131327, 1), (2077396745, 2077396655, 1), (2077396745, 2010287791, 0), (2077396745,
          1943178927, 0), (2077396745, 1876070063, 0), (2077396745, 1808961199, 0), (2077396745,
          1741852335, 0), (2077396745, 1674743471, 0), (2077396745, 1607634607, 1), (2077396745,
          1540525743, 1), (2077396745, 1473416879, 0), (2077396745, 1406308015, 0), (2077396745,
          1339199151, 1), (2077396745, 1272090287, 0), (2077396745, 1204981423, 1), (2077396745,
          1137872559, 1), (2077396745, 1070763695, 1), (2077396745, 1003654831, 0), (2077396745,
          936545967, 1), (2077396745, 869437103, 1), (2077396745, 802328239, 1), (2077396745,
          735219375, 0), (2077396745, 668110511, 1), (2077396745, 601001647, 0), (2077396745,
          533892783, 1), (2077396745, 466783919, 0), (2077396745, 399675055, 1), (2077396745,
          332566191, 1), (2077396745, 265457327, 1), (2077396745, 198348463, 0), (2077396745,
          131239599, 0), (2077396745, 64130735, 1), (2506048745, 2506048655, 1), (2506048745,
          2438939791, 0), (2506048745, 2371830927, 0), (2506048745, 2304722063, 0), (2506048745,
          2237613199, 1), (2506048745, 2170504335, 0), (2506048745, 2103395471, 1), (2506048745,
          2036286607, 1), (2506048745, 1969177743, 0), (2506048745, 1902068879, 1), (2506048745,
          1834960015, 1), (2506048745, 1767851151, 0), (2506048745, 1700742287, 0), (2506048745,
          1633633423, 0), (2506048745, 1566524559, 1), (2506048745, 1499415695, 0), (2506048745,
          1432306831, 0), (2506048745, 1365197967, 1), (2506048745, 1298089103, 0), (2506048745,
          1230980239, 1), (2506048745, 1163871375, 1), (2506048745, 1096762511, 0), (2506048745,
          1029653647, 0), (2506048745, 962544783, 1), (2506048745, 895435919, 1), (2506048745,
          828327055, 1), (2506048745, 761218191, 0), (2506048745, 694109327, 1), (2506048745,
          627000463, 0), (2506048745, 559891599, 0), (2506048745, 492782735, 1), (2506048745,
          425673871, 1), (2506048745, 358565007, 0), (2506048745, 291456143, 0), (2506048745,
          224347279, 0), (2506048745, 157238415, 1), (2506048745, 90129551, 1), (2506048745,
          23020687, 1), (2965318745, 2965318655, 1), (2965318745, 2898209791, 0), (2965318745,
          2831100927, 1), (2965318745, 2763992063, 1), (2965318745, 2696883199, 1), (2965318745,
          2629774335, 1), (2965318745, 2562665471, 0), (2965318745, 2495556607, 1), (2965318745,
          2428447743, 0), (2965318745, 2361338879, 1), (2965318745, 2294230015, 1), (2965318745,
          2227121151, 1), (2965318745, 2160012287, 1), (2965318745, 2092903423, 1), (2965318745,
          2025794559, 0), (2965318745, 1958685695, 0), (2965318745, 1891576831, 0), (2965318745,
          1824467967, 1), (2965318745, 1757359103, 1), (2965318745, 1690250239, 1), (2965318745,
          1623141375, 0), (2965318745, 1556032511, 0), (2965318745, 1488923647, 1), (2965318745,
          1421814783, 0), (2965318745, 1354705919, 1), (2965318745, 1287597055, 1), (2965318745,
          1220488191, 0), (2965318745, 1153379327, 1), (2965318745, 1086270463, 1), (2965318745,
          1019161599, 0), (2965318745, 952052735, 0), (2965318745, 884943871, 0), (2965318745,
          817835007, 1), (2965318745, 750726143, 1), (2965318745, 683617279, 0), (2965318745,
          616508415, 0), (2965318745, 549399551, 1), (2965318745, 482290687, 1), (2965318745,
          415181823, 0), (2965318745, 348072959, 0), (2965318745, 280964095, 0), (2965318745,
          213855231, 0), (2965318745, 146746367, 1), (2965318745, 79637503, 1), (2965318745,
          12528639, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 280
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (25990745 + 30618000*2)
          [0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*19)
          [1, 1, 1, 1, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*20)
          [0, 1, 1, 1, 1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*25)
          [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*26)
          [0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*33)
          [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*46)
          [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*55)
          [1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*58)
          [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*60)
          [0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*67)
          [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*81)
          [1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*96)
          [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part23_1 :
        ∀ j ∈ ([100, 104, 107, 115, 117, 123] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(3087790745, 3087790655, 1), (3087790745, 3020681791, 0), (3087790745, 2953572927, 1),
          (3087790745, 2886464063, 1), (3087790745, 2819355199, 1), (3087790745, 2752246335, 1),
          (3087790745, 2685137471, 1), (3087790745, 2618028607, 0), (3087790745, 2550919743, 1),
          (3087790745, 2483810879, 0), (3087790745, 2416702015, 1), (3087790745, 2349593151, 1),
          (3087790745, 2282484287, 0), (3087790745, 2215375423, 1), (3087790745, 2148266559, 1),
          (3087790745, 2081157695, 1), (3087790745, 2014048831, 1), (3087790745, 1946939967, 0),
          (3087790745, 1879831103, 1), (3087790745, 1812722239, 1), (3087790745, 1745613375, 0),
          (3087790745, 1678504511, 1), (3087790745, 1611395647, 0), (3087790745, 1544286783, 0),
          (3087790745, 1477177919, 1), (3087790745, 1410069055, 1), (3087790745, 1342960191, 1),
          (3087790745, 1275851327, 0), (3087790745, 1208742463, 1), (3087790745, 1141633599, 1),
          (3087790745, 1074524735, 1), (3087790745, 1007415871, 1), (3087790745, 940307007, 0),
          (3087790745, 873198143, 0), (3087790745, 806089279, 0), (3087790745, 738980415, 0),
          (3087790745, 671871551, 0), (3087790745, 604762687, 0), (3087790745, 537653823, 1),
          (3087790745, 470544959, 0), (3087790745, 403436095, 1), (3087790745, 336327231, 0),
          (3087790745, 269218367, 1), (3087790745, 202109503, 1), (3087790745, 135000639, 0),
          (3087790745, 67891775, 1), (3087790745, 782911, 1), (3210262745, 3210262655, 0),
          (3210262745, 3143153791, 0), (3210262745, 3076044927, 1), (3210262745, 3008936063, 0),
          (3210262745, 2941827199, 0), (3210262745, 2874718335, 1), (3210262745, 2807609471, 0),
          (3210262745, 2740500607, 0), (3210262745, 2673391743, 0), (3210262745, 2606282879, 1),
          (3210262745, 2539174015, 0), (3210262745, 2472065151, 1), (3210262745, 2404956287, 0),
          (3210262745, 2337847423, 1), (3210262745, 2270738559, 1), (3210262745, 2203629695, 0),
          (3210262745, 2136520831, 1), (3210262745, 2069411967, 1), (3210262745, 2002303103, 1),
          (3210262745, 1935194239, 1), (3210262745, 1868085375, 1), (3210262745, 1800976511, 1),
          (3210262745, 1733867647, 1), (3210262745, 1666758783, 0), (3210262745, 1599649919, 1),
          (3210262745, 1532541055, 1), (3210262745, 1465432191, 0), (3210262745, 1398323327, 0),
          (3210262745, 1331214463, 0), (3210262745, 1264105599, 1), (3210262745, 1196996735, 1),
          (3210262745, 1129887871, 1), (3210262745, 1062779007, 1), (3210262745, 995670143, 1),
          (3210262745, 928561279, 0), (3210262745, 861452415, 0), (3210262745, 794343551, 1),
          (3210262745, 727234687, 0), (3210262745, 660125823, 0), (3210262745, 593016959, 0),
          (3210262745, 525908095, 1), (3210262745, 458799231, 1), (3210262745, 391690367, 1),
          (3210262745, 324581503, 0), (3210262745, 257472639, 0), (3210262745, 190363775, 0),
          (3210262745, 123254911, 0), (3210262745, 56146047, 0), (3302116745, 3302116655, 0),
          (3302116745, 3235007791, 1), (3302116745, 3167898927, 1), (3302116745, 3100790063, 1),
          (3302116745, 3033681199, 1), (3302116745, 2966572335, 0), (3302116745, 2899463471, 0),
          (3302116745, 2832354607, 0), (3302116745, 2765245743, 0), (3302116745, 2698136879, 1),
          (3302116745, 2631028015, 0), (3302116745, 2563919151, 0), (3302116745, 2496810287, 1),
          (3302116745, 2429701423, 1), (3302116745, 2362592559, 0), (3302116745, 2295483695, 0),
          (3302116745, 2228374831, 0), (3302116745, 2161265967, 1), (3302116745, 2094157103, 1),
          (3302116745, 2027048239, 1), (3302116745, 1959939375, 1), (3302116745, 1892830511, 0),
          (3302116745, 1825721647, 1), (3302116745, 1758612783, 1), (3302116745, 1691503919, 1),
          (3302116745, 1624395055, 1), (3302116745, 1557286191, 0), (3302116745, 1490177327, 1),
          (3302116745, 1423068463, 1), (3302116745, 1355959599, 1), (3302116745, 1288850735, 1),
          (3302116745, 1221741871, 1), (3302116745, 1154633007, 1), (3302116745, 1087524143, 1),
          (3302116745, 1020415279, 1), (3302116745, 953306415, 1), (3302116745, 886197551, 1),
          (3302116745, 819088687, 0), (3302116745, 751979823, 1), (3302116745, 684870959, 0),
          (3302116745, 617762095, 0), (3302116745, 550653231, 0), (3302116745, 483544367, 0),
          (3302116745, 416435503, 1), (3302116745, 349326639, 1), (3302116745, 282217775, 1),
          (3302116745, 215108911, 0), (3302116745, 148000047, 0), (3302116745, 80891183, 0),
          (3302116745, 13782319, 0), (3547060745, 3525697345, 0), (3547060745, 3458588481, 0),
          (3547060745, 3391479617, 0), (3547060745, 3324370753, 0), (3547060745, 3257261889, 1),
          (3547060745, 3190153025, 0), (3547060745, 3123044161, 1), (3547060745, 3055935297, 0),
          (3547060745, 2988826433, 1), (3547060745, 2921717569, 0), (3547060745, 2854608705, 0),
          (3547060745, 2787499841, 1), (3547060745, 2720390977, 0), (3547060745, 2653282113, 0),
          (3547060745, 2586173249, 1), (3547060745, 2519064385, 0), (3547060745, 2451955521, 0),
          (3547060745, 2384846657, 1), (3547060745, 2317737793, 0), (3547060745, 2250628929, 0),
          (3547060745, 2183520065, 1), (3547060745, 2116411201, 0), (3547060745, 2049302337, 0),
          (3547060745, 1982193473, 1), (3547060745, 1915084609, 1), (3547060745, 1847975745, 1),
          (3547060745, 1780866881, 0), (3547060745, 1713758017, 0), (3547060745, 1646649153, 0),
          (3547060745, 1579540289, 1), (3547060745, 1512431425, 1), (3547060745, 1445322561, 1),
          (3547060745, 1378213697, 1), (3547060745, 1311104833, 1), (3547060745, 1243995969, 1),
          (3547060745, 1176887105, 0), (3547060745, 1109778241, 1), (3547060745, 1042669377, 1),
          (3547060745, 975560513, 0), (3547060745, 908451649, 1), (3547060745, 841342785, 1),
          (3547060745, 774233921, 1), (3547060745, 707125057, 0), (3547060745, 640016193, 1),
          (3547060745, 572907329, 0), (3547060745, 505798465, 0), (3547060745, 438689601, 1),
          (3547060745, 371580737, 0), (3547060745, 304471873, 1), (3547060745, 237363009, 1),
          (3547060745, 170254145, 1), (3547060745, 103145281, 1), (3547060745, 36036417, 0),
          (3608296745, 3464461345, 1), (3608296745, 3397352481, 1), (3608296745, 3330243617, 0),
          (3608296745, 3263134753, 1), (3608296745, 3196025889, 0), (3608296745, 3128917025, 0),
          (3608296745, 3061808161, 0), (3608296745, 2994699297, 1), (3608296745, 2927590433, 1),
          (3608296745, 2860481569, 0), (3608296745, 2793372705, 1), (3608296745, 2726263841, 1),
          (3608296745, 2659154977, 0), (3608296745, 2592046113, 1), (3608296745, 2524937249, 0),
          (3608296745, 2457828385, 0), (3608296745, 2390719521, 0), (3608296745, 2323610657, 1),
          (3608296745, 2256501793, 0), (3608296745, 2189392929, 0), (3608296745, 2122284065, 0),
          (3608296745, 2055175201, 0), (3608296745, 1988066337, 1), (3608296745, 1920957473, 0),
          (3608296745, 1853848609, 0), (3608296745, 1786739745, 0), (3608296745, 1719630881, 1),
          (3608296745, 1652522017, 0), (3608296745, 1585413153, 0), (3608296745, 1518304289, 0),
          (3608296745, 1451195425, 1), (3608296745, 1384086561, 1), (3608296745, 1316977697, 0),
          (3608296745, 1249868833, 0), (3608296745, 1182759969, 0), (3608296745, 1115651105, 0),
          (3608296745, 1048542241, 1), (3608296745, 981433377, 1), (3608296745, 914324513, 1),
          (3608296745, 847215649, 1), (3608296745, 780106785, 1), (3608296745, 712997921, 0),
          (3608296745, 645889057, 1), (3608296745, 578780193, 0), (3608296745, 511671329, 1),
          (3608296745, 444562465, 0), (3608296745, 377453601, 1), (3608296745, 310344737, 1),
          (3608296745, 243235873, 0), (3608296745, 176127009, 0), (3608296745, 109018145, 1),
          (3608296745, 41909281, 1), (3792004745, 3280753345, 0), (3792004745, 3213644481, 1),
          (3792004745, 3146535617, 0), (3792004745, 3079426753, 0), (3792004745, 3012317889, 1),
          (3792004745, 2945209025, 0), (3792004745, 2878100161, 1), (3792004745, 2810991297, 1),
          (3792004745, 2743882433, 1), (3792004745, 2676773569, 1), (3792004745, 2609664705, 1),
          (3792004745, 2542555841, 0), (3792004745, 2475446977, 0), (3792004745, 2408338113, 1),
          (3792004745, 2341229249, 0), (3792004745, 2274120385, 1), (3792004745, 2207011521, 1),
          (3792004745, 2139902657, 0), (3792004745, 2072793793, 1), (3792004745, 2005684929, 0),
          (3792004745, 1938576065, 0), (3792004745, 1871467201, 1), (3792004745, 1804358337, 0),
          (3792004745, 1737249473, 0), (3792004745, 1670140609, 1), (3792004745, 1603031745, 0),
          (3792004745, 1535922881, 0), (3792004745, 1468814017, 1), (3792004745, 1401705153, 0),
          (3792004745, 1334596289, 0), (3792004745, 1267487425, 1), (3792004745, 1200378561, 0),
          (3792004745, 1133269697, 0), (3792004745, 1066160833, 1), (3792004745, 999051969, 1),
          (3792004745, 931943105, 0), (3792004745, 864834241, 0), (3792004745, 797725377, 0),
          (3792004745, 730616513, 0), (3792004745, 663507649, 1), (3792004745, 596398785, 1),
          (3792004745, 529289921, 1), (3792004745, 462181057, 0), (3792004745, 395072193, 0),
          (3792004745, 327963329, 0), (3792004745, 260854465, 1), (3792004745, 193745601, 0),
          (3792004745, 126636737, 1), (3792004745, 59527873, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 299
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (25990745 + 30618000*100)
          [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*104)
          [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*107)
          [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*115)
          [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*117)
          [1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*123)
          [0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part23_2 :
        ∀ j ∈ ([130, 131, 135, 136, 142, 144, 163, 165] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(4006330745, 3066427345, 1), (4006330745, 2999318481, 0), (4006330745, 2932209617, 0),
          (4006330745, 2865100753, 0), (4006330745, 2797991889, 1), (4006330745, 2730883025, 0),
          (4006330745, 2663774161, 1), (4006330745, 2596665297, 0), (4006330745, 2529556433, 1),
          (4006330745, 2462447569, 1), (4006330745, 2395338705, 0), (4006330745, 2328229841, 1),
          (4006330745, 2261120977, 0), (4006330745, 2194012113, 1), (4006330745, 2126903249, 0),
          (4006330745, 2059794385, 1), (4006330745, 1992685521, 0), (4006330745, 1925576657, 0),
          (4006330745, 1858467793, 1), (4006330745, 1791358929, 0), (4006330745, 1724250065, 0),
          (4006330745, 1657141201, 1), (4006330745, 1590032337, 1), (4006330745, 1522923473, 1),
          (4006330745, 1455814609, 1), (4006330745, 1388705745, 0), (4006330745, 1321596881, 0),
          (4006330745, 1254488017, 1), (4006330745, 1187379153, 1), (4006330745, 1120270289, 0),
          (4006330745, 1053161425, 1), (4006330745, 986052561, 0), (4006330745, 918943697, 1),
          (4006330745, 851834833, 1), (4006330745, 784725969, 1), (4006330745, 717617105, 0),
          (4006330745, 650508241, 1), (4006330745, 583399377, 0), (4006330745, 516290513, 0),
          (4006330745, 449181649, 0), (4006330745, 382072785, 1), (4006330745, 314963921, 1),
          (4006330745, 247855057, 0), (4006330745, 180746193, 1), (4006330745, 113637329, 1),
          (4006330745, 46528465, 0), (4036948745, 3035809345, 1), (4036948745, 2968700481, 0),
          (4036948745, 2901591617, 1), (4036948745, 2834482753, 1), (4036948745, 2767373889, 1),
          (4036948745, 2700265025, 0), (4036948745, 2633156161, 0), (4036948745, 2566047297, 1),
          (4036948745, 2498938433, 1), (4036948745, 2431829569, 0), (4036948745, 2364720705, 1),
          (4036948745, 2297611841, 1), (4036948745, 2230502977, 1), (4036948745, 2163394113, 0),
          (4036948745, 2096285249, 0), (4036948745, 2029176385, 0), (4036948745, 1962067521, 0),
          (4036948745, 1894958657, 0), (4036948745, 1827849793, 0), (4036948745, 1760740929, 0),
          (4036948745, 1693632065, 0), (4036948745, 1626523201, 1), (4036948745, 1559414337, 0),
          (4036948745, 1492305473, 0), (4036948745, 1425196609, 0), (4036948745, 1358087745, 0),
          (4036948745, 1290978881, 0), (4036948745, 1223870017, 1), (4036948745, 1156761153, 0),
          (4036948745, 1089652289, 0), (4036948745, 1022543425, 1), (4036948745, 955434561, 0),
          (4036948745, 888325697, 0), (4036948745, 821216833, 1), (4036948745, 754107969, 1),
          (4036948745, 686999105, 1), (4036948745, 619890241, 1), (4036948745, 552781377, 1),
          (4036948745, 485672513, 1), (4036948745, 418563649, 1), (4036948745, 351454785, 1),
          (4036948745, 284345921, 0), (4036948745, 217237057, 1), (4036948745, 150128193, 0),
          (4036948745, 83019329, 1), (4036948745, 15910465, 0), (4159420745, 2913337345, 1),
          (4159420745, 2846228481, 0), (4159420745, 2779119617, 0), (4159420745, 2712010753, 0),
          (4159420745, 2644901889, 0), (4159420745, 2577793025, 0), (4159420745, 2510684161, 1),
          (4159420745, 2443575297, 1), (4159420745, 2376466433, 1), (4159420745, 2309357569, 0),
          (4159420745, 2242248705, 1), (4159420745, 2175139841, 0), (4159420745, 2108030977, 0),
          (4159420745, 2040922113, 1), (4159420745, 1973813249, 0), (4159420745, 1906704385, 1),
          (4159420745, 1839595521, 0), (4159420745, 1772486657, 0), (4159420745, 1705377793, 0),
          (4159420745, 1638268929, 1), (4159420745, 1571160065, 1), (4159420745, 1504051201, 1),
          (4159420745, 1436942337, 1), (4159420745, 1369833473, 1), (4159420745, 1302724609, 1),
          (4159420745, 1235615745, 0), (4159420745, 1168506881, 0), (4159420745, 1101398017, 1),
          (4159420745, 1034289153, 1), (4159420745, 967180289, 1), (4159420745, 900071425, 1),
          (4159420745, 832962561, 1), (4159420745, 765853697, 0), (4159420745, 698744833, 1),
          (4159420745, 631635969, 0), (4159420745, 564527105, 1), (4159420745, 497418241, 1),
          (4159420745, 430309377, 0), (4159420745, 363200513, 1), (4159420745, 296091649, 1),
          (4159420745, 228982785, 0), (4159420745, 161873921, 0), (4159420745, 94765057, 0),
          (4159420745, 27656193, 0), (4190038745, 2882719345, 0), (4190038745, 2815610481, 1),
          (4190038745, 2748501617, 0), (4190038745, 2681392753, 0), (4190038745, 2614283889, 0),
          (4190038745, 2547175025, 1), (4190038745, 2480066161, 1), (4190038745, 2412957297, 0),
          (4190038745, 2345848433, 1), (4190038745, 2278739569, 0), (4190038745, 2211630705, 1),
          (4190038745, 2144521841, 1), (4190038745, 2077412977, 1), (4190038745, 2010304113, 1),
          (4190038745, 1943195249, 1), (4190038745, 1876086385, 1), (4190038745, 1808977521, 1),
          (4190038745, 1741868657, 0), (4190038745, 1674759793, 0), (4190038745, 1607650929, 1),
          (4190038745, 1540542065, 0), (4190038745, 1473433201, 0), (4190038745, 1406324337, 1),
          (4190038745, 1339215473, 1), (4190038745, 1272106609, 0), (4190038745, 1204997745, 1),
          (4190038745, 1137888881, 0), (4190038745, 1070780017, 1), (4190038745, 1003671153, 1),
          (4190038745, 936562289, 1), (4190038745, 869453425, 1), (4190038745, 802344561, 0),
          (4190038745, 735235697, 1), (4190038745, 668126833, 0), (4190038745, 601017969, 1),
          (4190038745, 533909105, 1), (4190038745, 466800241, 1), (4190038745, 399691377, 0),
          (4190038745, 332582513, 1), (4190038745, 265473649, 1), (4190038745, 198364785, 0),
          (4190038745, 131255921, 0), (4190038745, 64147057, 1), (4373746745, 2699011345, 0),
          (4373746745, 2631902481, 0), (4373746745, 2564793617, 1), (4373746745, 2497684753, 1),
          (4373746745, 2430575889, 0), (4373746745, 2363467025, 1), (4373746745, 2296358161, 1),
          (4373746745, 2229249297, 0), (4373746745, 2162140433, 1), (4373746745, 2095031569, 0),
          (4373746745, 2027922705, 0), (4373746745, 1960813841, 0), (4373746745, 1893704977, 0),
          (4373746745, 1826596113, 1), (4373746745, 1759487249, 0), (4373746745, 1692378385, 1),
          (4373746745, 1625269521, 0), (4373746745, 1558160657, 0), (4373746745, 1491051793, 1),
          (4373746745, 1423942929, 1), (4373746745, 1356834065, 1), (4373746745, 1289725201, 0),
          (4373746745, 1222616337, 1), (4373746745, 1155507473, 0), (4373746745, 1088398609, 0),
          (4373746745, 1021289745, 1), (4373746745, 954180881, 0), (4373746745, 887072017, 0),
          (4373746745, 819963153, 0), (4373746745, 752854289, 0), (4373746745, 685745425, 1),
          (4373746745, 618636561, 0), (4373746745, 551527697, 1), (4373746745, 484418833, 1),
          (4373746745, 417309969, 0), (4373746745, 350201105, 0), (4373746745, 283092241, 1),
          (4373746745, 215983377, 0), (4373746745, 148874513, 0), (4373746745, 81765649, 0),
          (4373746745, 14656785, 1), (4434982745, 2637775345, 1), (4434982745, 2570666481, 1),
          (4434982745, 2503557617, 1), (4434982745, 2436448753, 1), (4434982745, 2369339889, 1),
          (4434982745, 2302231025, 0), (4434982745, 2235122161, 1), (4434982745, 2168013297, 1),
          (4434982745, 2100904433, 0), (4434982745, 2033795569, 0), (4434982745, 1966686705, 0),
          (4434982745, 1899577841, 1), (4434982745, 1832468977, 0), (4434982745, 1765360113, 0),
          (4434982745, 1698251249, 1), (4434982745, 1631142385, 1), (4434982745, 1564033521, 0),
          (4434982745, 1496924657, 1), (4434982745, 1429815793, 1), (4434982745, 1362706929, 1),
          (4434982745, 1295598065, 0), (4434982745, 1228489201, 1), (4434982745, 1161380337, 0),
          (4434982745, 1094271473, 0), (4434982745, 1027162609, 0), (4434982745, 960053745, 0),
          (4434982745, 892944881, 0), (4434982745, 825836017, 0), (4434982745, 758727153, 1),
          (4434982745, 691618289, 1), (4434982745, 624509425, 0), (4434982745, 557400561, 1),
          (4434982745, 490291697, 1), (4434982745, 423182833, 1), (4434982745, 356073969, 1),
          (4434982745, 288965105, 1), (4434982745, 221856241, 0), (4434982745, 154747377, 1),
          (4434982745, 87638513, 0), (4434982745, 20529649, 0), (5016724745, 2056033345, 1),
          (5016724745, 1988924481, 0), (5016724745, 1921815617, 0), (5016724745, 1854706753, 0),
          (5016724745, 1787597889, 0), (5016724745, 1720489025, 0), (5016724745, 1653380161, 0),
          (5016724745, 1586271297, 1), (5016724745, 1519162433, 0), (5016724745, 1452053569, 0),
          (5016724745, 1384944705, 0), (5016724745, 1317835841, 0), (5016724745, 1250726977, 0),
          (5016724745, 1183618113, 0), (5016724745, 1116509249, 0), (5016724745, 1049400385, 1),
          (5016724745, 982291521, 0), (5016724745, 915182657, 1), (5016724745, 848073793, 0),
          (5016724745, 780964929, 0), (5016724745, 713856065, 0), (5016724745, 646747201, 0),
          (5016724745, 579638337, 1), (5016724745, 512529473, 1), (5016724745, 445420609, 1),
          (5016724745, 378311745, 1), (5016724745, 311202881, 1), (5016724745, 244094017, 0),
          (5016724745, 176985153, 1), (5016724745, 109876289, 1), (5016724745, 42767425, 1),
          (5077960745, 1994797345, 1), (5077960745, 1927688481, 0), (5077960745, 1860579617, 0),
          (5077960745, 1793470753, 1), (5077960745, 1726361889, 0), (5077960745, 1659253025, 1),
          (5077960745, 1592144161, 1), (5077960745, 1525035297, 0), (5077960745, 1457926433, 0),
          (5077960745, 1390817569, 1), (5077960745, 1323708705, 0), (5077960745, 1256599841, 0),
          (5077960745, 1189490977, 0), (5077960745, 1122382113, 0), (5077960745, 1055273249, 1),
          (5077960745, 988164385, 1), (5077960745, 921055521, 0), (5077960745, 853946657, 0),
          (5077960745, 786837793, 0), (5077960745, 719728929, 1), (5077960745, 652620065, 1),
          (5077960745, 585511201, 0), (5077960745, 518402337, 0), (5077960745, 451293473, 1),
          (5077960745, 384184609, 0), (5077960745, 317075745, 1), (5077960745, 249966881, 1),
          (5077960745, 182858017, 1), (5077960745, 115749153, 0), (5077960745, 48640289, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 321
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (25990745 + 30618000*130)
          [1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*131)
          [1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*135)
          [1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*136)
          [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*142)
          [0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*144)
          [1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*163)
          [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*165)
          [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part23_3 :
        ∀ j ∈ ([177, 190, 194, 199, 207, 209, 228, 229, 230] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(5445376745, 1627381345, 0), (5445376745, 1560272481, 0), (5445376745, 1493163617, 0),
          (5445376745, 1426054753, 1), (5445376745, 1358945889, 1), (5445376745, 1291837025, 0),
          (5445376745, 1224728161, 1), (5445376745, 1157619297, 1), (5445376745, 1090510433, 0),
          (5445376745, 1023401569, 1), (5445376745, 956292705, 0), (5445376745, 889183841, 0),
          (5445376745, 822074977, 1), (5445376745, 754966113, 0), (5445376745, 687857249, 0),
          (5445376745, 620748385, 0), (5445376745, 553639521, 0), (5445376745, 486530657, 1),
          (5445376745, 419421793, 0), (5445376745, 352312929, 0), (5445376745, 285204065, 0),
          (5445376745, 218095201, 1), (5445376745, 150986337, 0), (5445376745, 83877473, 0),
          (5445376745, 16768609, 1), (5843410745, 1229347345, 1), (5843410745, 1162238481, 1),
          (5843410745, 1095129617, 1), (5843410745, 1028020753, 1), (5843410745, 960911889, 1),
          (5843410745, 893803025, 0), (5843410745, 826694161, 1), (5843410745, 759585297, 1),
          (5843410745, 692476433, 1), (5843410745, 625367569, 1), (5843410745, 558258705, 1),
          (5843410745, 491149841, 0), (5843410745, 424040977, 1), (5843410745, 356932113, 1),
          (5843410745, 289823249, 1), (5843410745, 222714385, 0), (5843410745, 155605521, 0),
          (5843410745, 88496657, 1), (5843410745, 21387793, 1), (5965882745, 1106875345, 0),
          (5965882745, 1039766481, 0), (5965882745, 972657617, 1), (5965882745, 905548753, 0),
          (5965882745, 838439889, 1), (5965882745, 771331025, 1), (5965882745, 704222161, 0),
          (5965882745, 637113297, 0), (5965882745, 570004433, 1), (5965882745, 502895569, 1),
          (5965882745, 435786705, 1), (5965882745, 368677841, 1), (5965882745, 301568977, 1),
          (5965882745, 234460113, 1), (5965882745, 167351249, 0), (5965882745, 100242385, 1),
          (5965882745, 33133521, 1), (6118972745, 953785345, 1), (6118972745, 886676481, 0),
          (6118972745, 819567617, 1), (6118972745, 752458753, 0), (6118972745, 685349889, 1),
          (6118972745, 618241025, 0), (6118972745, 551132161, 0), (6118972745, 484023297, 0),
          (6118972745, 416914433, 1), (6118972745, 349805569, 1), (6118972745, 282696705, 0),
          (6118972745, 215587841, 1), (6118972745, 148478977, 0), (6118972745, 81370113, 0),
          (6118972745, 14261249, 1), (6363916745, 708841345, 1), (6363916745, 641732481, 0),
          (6363916745, 574623617, 1), (6363916745, 507514753, 0), (6363916745, 440405889, 1),
          (6363916745, 373297025, 1), (6363916745, 306188161, 1), (6363916745, 239079297, 0),
          (6363916745, 171970433, 1), (6363916745, 104861569, 1), (6363916745, 37752705, 1),
          (6425152745, 647605345, 1), (6425152745, 580496481, 1), (6425152745, 513387617, 1),
          (6425152745, 446278753, 1), (6425152745, 379169889, 1), (6425152745, 312061025, 0),
          (6425152745, 244952161, 0), (6425152745, 177843297, 1), (6425152745, 110734433, 0),
          (6425152745, 43625569, 0), (7006894745, 65863345, 1), (7037512745, 35245345, 0),
          (7068130745, 4627345, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 100
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (25990745 + 30618000*177)
          [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*190)
          [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*194)
          [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*199)
          [1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*207)
          [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*209)
          [1, 1, 1, 1, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*228)
          [1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*229)
          [0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (25990745 + 30618000*230)
          [1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part23_0 2 (by decide)
    · exact part23_0 19 (by decide)
    · exact part23_0 20 (by decide)
    · exact part23_0 25 (by decide)
    · exact part23_0 26 (by decide)
    · exact part23_0 33 (by decide)
    · exact part23_0 46 (by decide)
    · exact part23_0 55 (by decide)
    · exact part23_0 58 (by decide)
    · exact part23_0 60 (by decide)
    · exact part23_0 67 (by decide)
    · exact part23_0 81 (by decide)
    · exact part23_0 96 (by decide)
    · exact part23_1 100 (by decide)
    · exact part23_1 104 (by decide)
    · exact part23_1 107 (by decide)
    · exact part23_1 115 (by decide)
    · exact part23_1 117 (by decide)
    · exact part23_1 123 (by decide)
    · exact part23_2 130 (by decide)
    · exact part23_2 131 (by decide)
    · exact part23_2 135 (by decide)
    · exact part23_2 136 (by decide)
    · exact part23_2 142 (by decide)
    · exact part23_2 144 (by decide)
    · exact part23_2 163 (by decide)
    · exact part23_2 165 (by decide)
    · exact part23_3 177 (by decide)
    · exact part23_3 190 (by decide)
    · exact part23_3 194 (by decide)
    · exact part23_3 199 (by decide)
    · exact part23_3 207 (by decide)
    · exact part23_3 209 (by decide)
    · exact part23_3 228 (by decide)
    · exact part23_3 229 (by decide)
    · exact part23_3 230 (by decide)
  · have part24_0 :
        ∀ j ∈ ([9, 22, 39, 40, 47, 54, 62, 68, 75, 89, 94] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(301552745, 301552655, 1), (301552745, 234443791, 1), (301552745, 167334927, 0), (301552745,
          100226063, 0), (301552745, 33117199, 0), (699586745, 699586655, 1), (699586745,
          632477791, 1), (699586745, 565368927, 0), (699586745, 498260063, 0), (699586745,
          431151199, 1), (699586745, 364042335, 1), (699586745, 296933471, 0), (699586745,
          229824607, 1), (699586745, 162715743, 0), (699586745, 95606879, 1), (699586745,
          28498015, 0), (1220092745, 1220092655, 0), (1220092745, 1152983791, 1), (1220092745,
          1085874927, 0), (1220092745, 1018766063, 1), (1220092745, 951657199, 1), (1220092745,
          884548335, 1), (1220092745, 817439471, 0), (1220092745, 750330607, 0), (1220092745,
          683221743, 0), (1220092745, 616112879, 1), (1220092745, 549004015, 1), (1220092745,
          481895151, 1), (1220092745, 414786287, 1), (1220092745, 347677423, 1), (1220092745,
          280568559, 1), (1220092745, 213459695, 0), (1220092745, 146350831, 0), (1220092745,
          79241967, 1), (1220092745, 12133103, 1), (1250710745, 1250710655, 0), (1250710745,
          1183601791, 1), (1250710745, 1116492927, 0), (1250710745, 1049384063, 1), (1250710745,
          982275199, 0), (1250710745, 915166335, 0), (1250710745, 848057471, 0), (1250710745,
          780948607, 1), (1250710745, 713839743, 1), (1250710745, 646730879, 0), (1250710745,
          579622015, 0), (1250710745, 512513151, 0), (1250710745, 445404287, 1), (1250710745,
          378295423, 0), (1250710745, 311186559, 1), (1250710745, 244077695, 0), (1250710745,
          176968831, 0), (1250710745, 109859967, 0), (1250710745, 42751103, 1), (1465036745,
          1465036655, 0), (1465036745, 1397927791, 1), (1465036745, 1330818927, 0), (1465036745,
          1263710063, 0), (1465036745, 1196601199, 1), (1465036745, 1129492335, 1), (1465036745,
          1062383471, 1), (1465036745, 995274607, 1), (1465036745, 928165743, 0), (1465036745,
          861056879, 1), (1465036745, 793948015, 0), (1465036745, 726839151, 0), (1465036745,
          659730287, 1), (1465036745, 592621423, 1), (1465036745, 525512559, 0), (1465036745,
          458403695, 0), (1465036745, 391294831, 0), (1465036745, 324185967, 0), (1465036745,
          257077103, 0), (1465036745, 189968239, 0), (1465036745, 122859375, 0), (1465036745,
          55750511, 1), (1679362745, 1679362655, 1), (1679362745, 1612253791, 0), (1679362745,
          1545144927, 0), (1679362745, 1478036063, 0), (1679362745, 1410927199, 0), (1679362745,
          1343818335, 0), (1679362745, 1276709471, 1), (1679362745, 1209600607, 1), (1679362745,
          1142491743, 1), (1679362745, 1075382879, 1), (1679362745, 1008274015, 1), (1679362745,
          941165151, 0), (1679362745, 874056287, 1), (1679362745, 806947423, 0), (1679362745,
          739838559, 0), (1679362745, 672729695, 0), (1679362745, 605620831, 0), (1679362745,
          538511967, 0), (1679362745, 471403103, 1), (1679362745, 404294239, 0), (1679362745,
          337185375, 0), (1679362745, 270076511, 0), (1679362745, 202967647, 1), (1679362745,
          135858783, 1), (1679362745, 68749919, 1), (1679362745, 1641055, 0), (1924306745,
          1924306655, 1), (1924306745, 1857197791, 1), (1924306745, 1790088927, 1), (1924306745,
          1722980063, 1), (1924306745, 1655871199, 1), (1924306745, 1588762335, 1), (1924306745,
          1521653471, 1), (1924306745, 1454544607, 0), (1924306745, 1387435743, 1), (1924306745,
          1320326879, 1), (1924306745, 1253218015, 0), (1924306745, 1186109151, 1), (1924306745,
          1119000287, 0), (1924306745, 1051891423, 0), (1924306745, 984782559, 0), (1924306745,
          917673695, 0), (1924306745, 850564831, 1), (1924306745, 783455967, 1), (1924306745,
          716347103, 0), (1924306745, 649238239, 0), (1924306745, 582129375, 0), (1924306745,
          515020511, 1), (1924306745, 447911647, 1), (1924306745, 380802783, 0), (1924306745,
          313693919, 1), (1924306745, 246585055, 0), (1924306745, 179476191, 0), (1924306745,
          112367327, 0), (1924306745, 45258463, 0), (2108014745, 2108014655, 0), (2108014745,
          2040905791, 0), (2108014745, 1973796927, 1), (2108014745, 1906688063, 1), (2108014745,
          1839579199, 1), (2108014745, 1772470335, 0), (2108014745, 1705361471, 0), (2108014745,
          1638252607, 1), (2108014745, 1571143743, 1), (2108014745, 1504034879, 0), (2108014745,
          1436926015, 0), (2108014745, 1369817151, 0), (2108014745, 1302708287, 1), (2108014745,
          1235599423, 1), (2108014745, 1168490559, 0), (2108014745, 1101381695, 1), (2108014745,
          1034272831, 0), (2108014745, 967163967, 1), (2108014745, 900055103, 0), (2108014745,
          832946239, 1), (2108014745, 765837375, 0), (2108014745, 698728511, 0), (2108014745,
          631619647, 1), (2108014745, 564510783, 1), (2108014745, 497401919, 0), (2108014745,
          430293055, 0), (2108014745, 363184191, 0), (2108014745, 296075327, 0), (2108014745,
          228966463, 1), (2108014745, 161857599, 0), (2108014745, 94748735, 0), (2108014745,
          27639871, 1), (2322340745, 2322340655, 1), (2322340745, 2255231791, 0), (2322340745,
          2188122927, 0), (2322340745, 2121014063, 0), (2322340745, 2053905199, 0), (2322340745,
          1986796335, 1), (2322340745, 1919687471, 1), (2322340745, 1852578607, 0), (2322340745,
          1785469743, 0), (2322340745, 1718360879, 0), (2322340745, 1651252015, 1), (2322340745,
          1584143151, 1), (2322340745, 1517034287, 0), (2322340745, 1449925423, 0), (2322340745,
          1382816559, 1), (2322340745, 1315707695, 1), (2322340745, 1248598831, 0), (2322340745,
          1181489967, 1), (2322340745, 1114381103, 1), (2322340745, 1047272239, 0), (2322340745,
          980163375, 1), (2322340745, 913054511, 1), (2322340745, 845945647, 0), (2322340745,
          778836783, 0), (2322340745, 711727919, 0), (2322340745, 644619055, 0), (2322340745,
          577510191, 1), (2322340745, 510401327, 1), (2322340745, 443292463, 0), (2322340745,
          376183599, 1), (2322340745, 309074735, 1), (2322340745, 241965871, 1), (2322340745,
          174857007, 1), (2322340745, 107748143, 1), (2322340745, 40639279, 1), (2750992745,
          2750992655, 1), (2750992745, 2683883791, 1), (2750992745, 2616774927, 0), (2750992745,
          2549666063, 1), (2750992745, 2482557199, 1), (2750992745, 2415448335, 0), (2750992745,
          2348339471, 1), (2750992745, 2281230607, 0), (2750992745, 2214121743, 1), (2750992745,
          2147012879, 0), (2750992745, 2079904015, 0), (2750992745, 2012795151, 1), (2750992745,
          1945686287, 1), (2750992745, 1878577423, 1), (2750992745, 1811468559, 0), (2750992745,
          1744359695, 0), (2750992745, 1677250831, 1), (2750992745, 1610141967, 1), (2750992745,
          1543033103, 1), (2750992745, 1475924239, 0), (2750992745, 1408815375, 1), (2750992745,
          1341706511, 1), (2750992745, 1274597647, 0), (2750992745, 1207488783, 0), (2750992745,
          1140379919, 0), (2750992745, 1073271055, 1), (2750992745, 1006162191, 0), (2750992745,
          939053327, 0), (2750992745, 871944463, 1), (2750992745, 804835599, 1), (2750992745,
          737726735, 0), (2750992745, 670617871, 0), (2750992745, 603509007, 1), (2750992745,
          536400143, 1), (2750992745, 469291279, 0), (2750992745, 402182415, 1), (2750992745,
          335073551, 1), (2750992745, 267964687, 1), (2750992745, 200855823, 0), (2750992745,
          133746959, 0), (2750992745, 66638095, 1), (2904082745, 2904082655, 0), (2904082745,
          2836973791, 1), (2904082745, 2769864927, 0), (2904082745, 2702756063, 1), (2904082745,
          2635647199, 1), (2904082745, 2568538335, 0), (2904082745, 2501429471, 0), (2904082745,
          2434320607, 0), (2904082745, 2367211743, 1), (2904082745, 2300102879, 1), (2904082745,
          2232994015, 0), (2904082745, 2165885151, 1), (2904082745, 2098776287, 1), (2904082745,
          2031667423, 0), (2904082745, 1964558559, 0), (2904082745, 1897449695, 1), (2904082745,
          1830340831, 1), (2904082745, 1763231967, 0), (2904082745, 1696123103, 0), (2904082745,
          1629014239, 1), (2904082745, 1561905375, 1), (2904082745, 1494796511, 0), (2904082745,
          1427687647, 1), (2904082745, 1360578783, 0), (2904082745, 1293469919, 0), (2904082745,
          1226361055, 1), (2904082745, 1159252191, 0), (2904082745, 1092143327, 0), (2904082745,
          1025034463, 1), (2904082745, 957925599, 0), (2904082745, 890816735, 1), (2904082745,
          823707871, 1), (2904082745, 756599007, 0), (2904082745, 689490143, 0), (2904082745,
          622381279, 1), (2904082745, 555272415, 0), (2904082745, 488163551, 0), (2904082745,
          421054687, 1), (2904082745, 353945823, 0), (2904082745, 286836959, 1), (2904082745,
          219728095, 0), (2904082745, 152619231, 0), (2904082745, 85510367, 1), (2904082745,
          18401503, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 283
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify24 (25990745 + 30618000*9)
          [1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*22)
          [1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*39)
          [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*40)
          [0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*47)
          [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*54)
          [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*62)
          [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*68)
          [0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*75)
          [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*89)
          [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*94)
          [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part24_1 :
        ∀ j ∈ ([145, 156, 166, 524] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(4465600745, 4465600655, 0), (4465600745, 4398491791, 1), (4465600745, 4331382927, 0),
          (4465600745, 4264274063, 0), (4465600745, 4197165199, 0), (4465600745, 4130056335, 0),
          (4465600745, 4062947471, 1), (4465600745, 3995838607, 1), (4465600745, 3928729743, 0),
          (4465600745, 3861620879, 1), (4465600745, 3794512015, 1), (4465600745, 3727403151, 1),
          (4465600745, 3660294287, 0), (4465600745, 3593185423, 1), (4465600745, 3526076559, 0),
          (4465600745, 3458967695, 1), (4465600745, 3391858831, 0), (4465600745, 3324749967, 0),
          (4465600745, 3257641103, 0), (4465600745, 3190532239, 0), (4465600745, 3123423375, 1),
          (4465600745, 3056314511, 1), (4465600745, 2989205647, 1), (4465600745, 2922096783, 0),
          (4465600745, 2854987919, 1), (4465600745, 2787879055, 1), (4465600745, 2720770191, 0),
          (4465600745, 2653661327, 1), (4465600745, 2586552463, 1), (4465600745, 2519443599, 1),
          (4465600745, 2452334735, 0), (4465600745, 2385225871, 0), (4465600745, 2318117007, 0),
          (4465600745, 2251008143, 0), (4465600745, 2183899279, 1), (4465600745, 2116790415, 1),
          (4465600745, 2049681551, 0), (4465600745, 1982572687, 1), (4465600745, 1915463823, 0),
          (4465600745, 1848354959, 1), (4465600745, 1781246095, 1), (4465600745, 1714137231, 1),
          (4465600745, 1647028367, 1), (4465600745, 1579919503, 0), (4465600745, 1512810639, 1),
          (4465600745, 1445701775, 0), (4465600745, 1378592911, 1), (4465600745, 1311484047, 0),
          (4465600745, 1244375183, 0), (4465600745, 1177266319, 1), (4465600745, 1110157455, 1),
          (4465600745, 1043048591, 1), (4465600745, 975939727, 0), (4465600745, 908830863, 0),
          (4465600745, 841721999, 0), (4465600745, 774613135, 1), (4465600745, 707504271, 0),
          (4465600745, 640395407, 1), (4465600745, 573286543, 1), (4465600745, 506177679, 0),
          (4465600745, 439068815, 0), (4465600745, 371959951, 1), (4465600745, 304851087, 0),
          (4465600745, 237742223, 0), (4465600745, 170633359, 0), (4465600745, 103524495, 1),
          (4465600745, 36415631, 1), (4802398745, 4802398655, 0), (4802398745, 4735289791, 0),
          (4802398745, 4668180927, 1), (4802398745, 4601072063, 1), (4802398745, 4533963199, 1),
          (4802398745, 4466854335, 0), (4802398745, 4399745471, 1), (4802398745, 4332636607, 1),
          (4802398745, 4265527743, 0), (4802398745, 4198418879, 1), (4802398745, 4131310015, 1),
          (4802398745, 4064201151, 0), (4802398745, 3997092287, 0), (4802398745, 3929983423, 1),
          (4802398745, 3862874559, 1), (4802398745, 3795765695, 1), (4802398745, 3728656831, 0),
          (4802398745, 3661547967, 0), (4802398745, 3594439103, 0), (4802398745, 3527330239, 1),
          (4802398745, 3460221375, 0), (4802398745, 3393112511, 1), (4802398745, 3326003647, 0),
          (4802398745, 3258894783, 1), (4802398745, 3191785919, 0), (4802398745, 3124677055, 1),
          (4802398745, 3057568191, 1), (4802398745, 2990459327, 1), (4802398745, 2923350463, 1),
          (4802398745, 2856241599, 0), (4802398745, 2789132735, 0), (4802398745, 2722023871, 0),
          (4802398745, 2654915007, 1), (4802398745, 2587806143, 0), (4802398745, 2520697279, 1),
          (4802398745, 2453588415, 1), (4802398745, 2386479551, 0), (4802398745, 2319370687, 1),
          (4802398745, 2252261823, 1), (4802398745, 2185152959, 1), (4802398745, 2118044095, 0),
          (4802398745, 2050935231, 1), (4802398745, 1983826367, 0), (4802398745, 1916717503, 0),
          (4802398745, 1849608639, 1), (4802398745, 1782499775, 1), (4802398745, 1715390911, 1),
          (4802398745, 1648282047, 0), (4802398745, 1581173183, 1), (4802398745, 1514064319, 0),
          (4802398745, 1446955455, 0), (4802398745, 1379846591, 0), (4802398745, 1312737727, 1),
          (4802398745, 1245628863, 1), (4802398745, 1178519999, 0), (4802398745, 1111411135, 0),
          (4802398745, 1044302271, 1), (4802398745, 977193407, 1), (4802398745, 910084543, 1),
          (4802398745, 842975679, 1), (4802398745, 775866815, 0), (4802398745, 708757951, 0),
          (4802398745, 641649087, 0), (4802398745, 574540223, 0), (4802398745, 507431359, 1),
          (4802398745, 440322495, 0), (4802398745, 373213631, 1), (4802398745, 306104767, 1),
          (4802398745, 238995903, 0), (4802398745, 171887039, 1), (4802398745, 104778175, 0),
          (4802398745, 37669311, 1), (5108578745, 5108578655, 1), (5108578745, 5041469791, 1),
          (5108578745, 4974360927, 1), (5108578745, 4907252063, 0), (5108578745, 4840143199, 0),
          (5108578745, 4773034335, 0), (5108578745, 4705925471, 0), (5108578745, 4638816607, 1),
          (5108578745, 4571707743, 0), (5108578745, 4504598879, 1), (5108578745, 4437490015, 1),
          (5108578745, 4370381151, 0), (5108578745, 4303272287, 1), (5108578745, 4236163423, 0),
          (5108578745, 4169054559, 1), (5108578745, 4101945695, 0), (5108578745, 4034836831, 0),
          (5108578745, 3967727967, 0), (5108578745, 3900619103, 0), (5108578745, 3833510239, 0),
          (5108578745, 3766401375, 1), (5108578745, 3699292511, 0), (5108578745, 3632183647, 0),
          (5108578745, 3565074783, 1), (5108578745, 3497965919, 0), (5108578745, 3430857055, 0),
          (5108578745, 3363748191, 1), (5108578745, 3296639327, 0), (5108578745, 3229530463, 0),
          (5108578745, 3162421599, 1), (5108578745, 3095312735, 0), (5108578745, 3028203871, 0),
          (5108578745, 2961095007, 0), (5108578745, 2893986143, 1), (5108578745, 2826877279, 1),
          (5108578745, 2759768415, 1), (5108578745, 2692659551, 1), (5108578745, 2625550687, 0),
          (5108578745, 2558441823, 1), (5108578745, 2491332959, 1), (5108578745, 2424224095, 0),
          (5108578745, 2357115231, 1), (5108578745, 2290006367, 0), (5108578745, 2222897503, 1),
          (5108578745, 2155788639, 1), (5108578745, 2088679775, 1), (5108578745, 2021570911, 0),
          (5108578745, 1954462047, 1), (5108578745, 1887353183, 1), (5108578745, 1820244319, 1),
          (5108578745, 1753135455, 0), (5108578745, 1686026591, 1), (5108578745, 1618917727, 1),
          (5108578745, 1551808863, 0), (5108578745, 1484699999, 1), (5108578745, 1417591135, 1),
          (5108578745, 1350482271, 1), (5108578745, 1283373407, 1), (5108578745, 1216264543, 1),
          (5108578745, 1149155679, 1), (5108578745, 1082046815, 0), (5108578745, 1014937951, 0),
          (5108578745, 947829087, 1), (5108578745, 880720223, 0), (5108578745, 813611359, 0),
          (5108578745, 746502495, 0), (5108578745, 679393631, 0), (5108578745, 612284767, 0),
          (5108578745, 545175903, 0), (5108578745, 478067039, 1), (5108578745, 410958175, 0),
          (5108578745, 343849311, 1), (5108578745, 276740447, 1), (5108578745, 209631583, 1),
          (5108578745, 142522719, 0), (5108578745, 75413855, 0), (5108578745, 8304991, 1),
          (16069822745, 5148451345, 0), (16069822745, 5081342481, 0), (16069822745, 5014233617,
          1), (16069822745, 4947124753, 1), (16069822745, 4880015889, 0), (16069822745,
          4812907025, 0), (16069822745, 4745798161, 1), (16069822745, 4678689297, 0),
          (16069822745, 4611580433, 1), (16069822745, 4544471569, 1), (16069822745, 4477362705,
          1), (16069822745, 4410253841, 1), (16069822745, 4343144977, 0), (16069822745,
          4276036113, 1), (16069822745, 4208927249, 0), (16069822745, 4141818385, 0),
          (16069822745, 4074709521, 1), (16069822745, 4007600657, 1), (16069822745, 3940491793,
          1), (16069822745, 3873382929, 1), (16069822745, 3806274065, 1), (16069822745,
          3739165201, 0), (16069822745, 3672056337, 0), (16069822745, 3604947473, 0),
          (16069822745, 3537838609, 1), (16069822745, 3470729745, 0), (16069822745, 3403620881,
          0), (16069822745, 3336512017, 0), (16069822745, 3269403153, 1), (16069822745,
          3202294289, 1), (16069822745, 3135185425, 1), (16069822745, 3068076561, 0),
          (16069822745, 3000967697, 1), (16069822745, 2933858833, 0), (16069822745, 2866749969,
          1), (16069822745, 2799641105, 1), (16069822745, 2732532241, 0), (16069822745,
          2665423377, 1), (16069822745, 2598314513, 1), (16069822745, 2531205649, 1),
          (16069822745, 2464096785, 0), (16069822745, 2396987921, 1), (16069822745, 2329879057,
          0), (16069822745, 2262770193, 0), (16069822745, 2195661329, 1), (16069822745,
          2128552465, 0), (16069822745, 2061443601, 1), (16069822745, 1994334737, 0),
          (16069822745, 1927225873, 0), (16069822745, 1860117009, 1), (16069822745, 1793008145,
          0), (16069822745, 1725899281, 0), (16069822745, 1658790417, 0), (16069822745,
          1591681553, 0), (16069822745, 1524572689, 1), (16069822745, 1457463825, 0),
          (16069822745, 1390354961, 1), (16069822745, 1323246097, 1), (16069822745, 1256137233,
          1), (16069822745, 1189028369, 0), (16069822745, 1121919505, 1), (16069822745,
          1054810641, 1), (16069822745, 987701777, 0), (16069822745, 920592913, 1), (16069822745,
          853484049, 0), (16069822745, 786375185, 1), (16069822745, 719266321, 1), (16069822745,
          652157457, 0), (16069822745, 585048593, 0), (16069822745, 517939729, 1), (16069822745,
          450830865, 1), (16069822745, 383722001, 1), (16069822745, 316613137, 0), (16069822745,
          249504273, 0), (16069822745, 182395409, 0), (16069822745, 115286545, 1), (16069822745,
          48177681, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 293
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · refine certify24 (25990745 + 30618000*145)
          [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*156)
          [0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*166)
          [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*524)
          [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part24_2 :
        ∀ j ∈ ([530, 537, 556, 572, 600] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(16253530745, 4964743345, 1), (16253530745, 4897634481, 1), (16253530745, 4830525617, 1),
          (16253530745, 4763416753, 0), (16253530745, 4696307889, 0), (16253530745, 4629199025,
          0), (16253530745, 4562090161, 1), (16253530745, 4494981297, 0), (16253530745,
          4427872433, 0), (16253530745, 4360763569, 1), (16253530745, 4293654705, 0),
          (16253530745, 4226545841, 1), (16253530745, 4159436977, 0), (16253530745, 4092328113,
          0), (16253530745, 4025219249, 1), (16253530745, 3958110385, 0), (16253530745,
          3891001521, 1), (16253530745, 3823892657, 0), (16253530745, 3756783793, 1),
          (16253530745, 3689674929, 0), (16253530745, 3622566065, 0), (16253530745, 3555457201,
          1), (16253530745, 3488348337, 0), (16253530745, 3421239473, 0), (16253530745,
          3354130609, 1), (16253530745, 3287021745, 1), (16253530745, 3219912881, 0),
          (16253530745, 3152804017, 0), (16253530745, 3085695153, 0), (16253530745, 3018586289,
          0), (16253530745, 2951477425, 0), (16253530745, 2884368561, 1), (16253530745,
          2817259697, 1), (16253530745, 2750150833, 0), (16253530745, 2683041969, 0),
          (16253530745, 2615933105, 0), (16253530745, 2548824241, 0), (16253530745, 2481715377,
          1), (16253530745, 2414606513, 0), (16253530745, 2347497649, 1), (16253530745,
          2280388785, 1), (16253530745, 2213279921, 1), (16253530745, 2146171057, 1),
          (16253530745, 2079062193, 1), (16253530745, 2011953329, 0), (16253530745, 1944844465,
          0), (16253530745, 1877735601, 0), (16253530745, 1810626737, 1), (16253530745,
          1743517873, 1), (16253530745, 1676409009, 1), (16253530745, 1609300145, 1),
          (16253530745, 1542191281, 1), (16253530745, 1475082417, 1), (16253530745, 1407973553,
          1), (16253530745, 1340864689, 1), (16253530745, 1273755825, 0), (16253530745,
          1206646961, 0), (16253530745, 1139538097, 1), (16253530745, 1072429233, 1),
          (16253530745, 1005320369, 1), (16253530745, 938211505, 0), (16253530745, 871102641, 0),
          (16253530745, 803993777, 1), (16253530745, 736884913, 0), (16253530745, 669776049, 0),
          (16253530745, 602667185, 1), (16253530745, 535558321, 0), (16253530745, 468449457, 1),
          (16253530745, 401340593, 0), (16253530745, 334231729, 1), (16253530745, 267122865, 1),
          (16253530745, 200014001, 0), (16253530745, 132905137, 1), (16253530745, 65796273, 0),
          (16467856745, 4750417345, 0), (16467856745, 4683308481, 1), (16467856745, 4616199617,
          0), (16467856745, 4549090753, 1), (16467856745, 4481981889, 1), (16467856745,
          4414873025, 0), (16467856745, 4347764161, 0), (16467856745, 4280655297, 0),
          (16467856745, 4213546433, 0), (16467856745, 4146437569, 0), (16467856745, 4079328705,
          1), (16467856745, 4012219841, 1), (16467856745, 3945110977, 1), (16467856745,
          3878002113, 1), (16467856745, 3810893249, 1), (16467856745, 3743784385, 1),
          (16467856745, 3676675521, 0), (16467856745, 3609566657, 1), (16467856745, 3542457793,
          1), (16467856745, 3475348929, 0), (16467856745, 3408240065, 0), (16467856745,
          3341131201, 0), (16467856745, 3274022337, 0), (16467856745, 3206913473, 1),
          (16467856745, 3139804609, 1), (16467856745, 3072695745, 0), (16467856745, 3005586881,
          1), (16467856745, 2938478017, 1), (16467856745, 2871369153, 1), (16467856745,
          2804260289, 1), (16467856745, 2737151425, 1), (16467856745, 2670042561, 0),
          (16467856745, 2602933697, 0), (16467856745, 2535824833, 1), (16467856745, 2468715969,
          1), (16467856745, 2401607105, 0), (16467856745, 2334498241, 1), (16467856745,
          2267389377, 0), (16467856745, 2200280513, 0), (16467856745, 2133171649, 0),
          (16467856745, 2066062785, 0), (16467856745, 1998953921, 0), (16467856745, 1931845057,
          0), (16467856745, 1864736193, 0), (16467856745, 1797627329, 0), (16467856745,
          1730518465, 1), (16467856745, 1663409601, 1), (16467856745, 1596300737, 1),
          (16467856745, 1529191873, 0), (16467856745, 1462083009, 0), (16467856745, 1394974145,
          1), (16467856745, 1327865281, 0), (16467856745, 1260756417, 0), (16467856745,
          1193647553, 1), (16467856745, 1126538689, 0), (16467856745, 1059429825, 0),
          (16467856745, 992320961, 0), (16467856745, 925212097, 0), (16467856745, 858103233, 0),
          (16467856745, 790994369, 0), (16467856745, 723885505, 0), (16467856745, 656776641, 0),
          (16467856745, 589667777, 0), (16467856745, 522558913, 0), (16467856745, 455450049, 1),
          (16467856745, 388341185, 1), (16467856745, 321232321, 1), (16467856745, 254123457, 1),
          (16467856745, 187014593, 0), (16467856745, 119905729, 0), (16467856745, 52796865, 0),
          (17049598745, 4168675345, 0), (17049598745, 4101566481, 1), (17049598745, 4034457617,
          0), (17049598745, 3967348753, 1), (17049598745, 3900239889, 1), (17049598745,
          3833131025, 0), (17049598745, 3766022161, 0), (17049598745, 3698913297, 0),
          (17049598745, 3631804433, 0), (17049598745, 3564695569, 0), (17049598745, 3497586705,
          1), (17049598745, 3430477841, 1), (17049598745, 3363368977, 1), (17049598745,
          3296260113, 1), (17049598745, 3229151249, 0), (17049598745, 3162042385, 0),
          (17049598745, 3094933521, 1), (17049598745, 3027824657, 0), (17049598745, 2960715793,
          0), (17049598745, 2893606929, 1), (17049598745, 2826498065, 0), (17049598745,
          2759389201, 1), (17049598745, 2692280337, 1), (17049598745, 2625171473, 1),
          (17049598745, 2558062609, 1), (17049598745, 2490953745, 1), (17049598745, 2423844881,
          0), (17049598745, 2356736017, 0), (17049598745, 2289627153, 0), (17049598745,
          2222518289, 0), (17049598745, 2155409425, 0), (17049598745, 2088300561, 0),
          (17049598745, 2021191697, 0), (17049598745, 1954082833, 1), (17049598745, 1886973969,
          0), (17049598745, 1819865105, 0), (17049598745, 1752756241, 1), (17049598745,
          1685647377, 1), (17049598745, 1618538513, 0), (17049598745, 1551429649, 0),
          (17049598745, 1484320785, 1), (17049598745, 1417211921, 0), (17049598745, 1350103057,
          1), (17049598745, 1282994193, 0), (17049598745, 1215885329, 1), (17049598745,
          1148776465, 0), (17049598745, 1081667601, 1), (17049598745, 1014558737, 1),
          (17049598745, 947449873, 0), (17049598745, 880341009, 1), (17049598745, 813232145, 0),
          (17049598745, 746123281, 0), (17049598745, 679014417, 0), (17049598745, 611905553, 1),
          (17049598745, 544796689, 1), (17049598745, 477687825, 1), (17049598745, 410578961, 1),
          (17049598745, 343470097, 1), (17049598745, 276361233, 1), (17049598745, 209252369, 0),
          (17049598745, 142143505, 0), (17049598745, 75034641, 1), (17049598745, 7925777, 1),
          (17539486745, 3678787345, 0), (17539486745, 3611678481, 1), (17539486745, 3544569617,
          0), (17539486745, 3477460753, 0), (17539486745, 3410351889, 1), (17539486745,
          3343243025, 1), (17539486745, 3276134161, 1), (17539486745, 3209025297, 1),
          (17539486745, 3141916433, 1), (17539486745, 3074807569, 0), (17539486745, 3007698705,
          1), (17539486745, 2940589841, 0), (17539486745, 2873480977, 0), (17539486745,
          2806372113, 1), (17539486745, 2739263249, 1), (17539486745, 2672154385, 0),
          (17539486745, 2605045521, 0), (17539486745, 2537936657, 0), (17539486745, 2470827793,
          0), (17539486745, 2403718929, 1), (17539486745, 2336610065, 0), (17539486745,
          2269501201, 1), (17539486745, 2202392337, 0), (17539486745, 2135283473, 1),
          (17539486745, 2068174609, 1), (17539486745, 2001065745, 0), (17539486745, 1933956881,
          0), (17539486745, 1866848017, 0), (17539486745, 1799739153, 0), (17539486745,
          1732630289, 0), (17539486745, 1665521425, 1), (17539486745, 1598412561, 0),
          (17539486745, 1531303697, 0), (17539486745, 1464194833, 1), (17539486745, 1397085969,
          1), (17539486745, 1329977105, 1), (17539486745, 1262868241, 0), (17539486745,
          1195759377, 1), (17539486745, 1128650513, 1), (17539486745, 1061541649, 1),
          (17539486745, 994432785, 1), (17539486745, 927323921, 1), (17539486745, 860215057, 0),
          (17539486745, 793106193, 1), (17539486745, 725997329, 0), (17539486745, 658888465, 0),
          (17539486745, 591779601, 1), (17539486745, 524670737, 1), (17539486745, 457561873, 1),
          (17539486745, 390453009, 0), (17539486745, 323344145, 1), (17539486745, 256235281, 0),
          (17539486745, 189126417, 1), (17539486745, 122017553, 1), (17539486745, 54908689, 0),
          (18396790745, 2821483345, 1), (18396790745, 2754374481, 0), (18396790745, 2687265617,
          1), (18396790745, 2620156753, 1), (18396790745, 2553047889, 0), (18396790745,
          2485939025, 0), (18396790745, 2418830161, 0), (18396790745, 2351721297, 0),
          (18396790745, 2284612433, 0), (18396790745, 2217503569, 0), (18396790745, 2150394705,
          1), (18396790745, 2083285841, 0), (18396790745, 2016176977, 1), (18396790745,
          1949068113, 0), (18396790745, 1881959249, 0), (18396790745, 1814850385, 1),
          (18396790745, 1747741521, 1), (18396790745, 1680632657, 0), (18396790745, 1613523793,
          1), (18396790745, 1546414929, 1), (18396790745, 1479306065, 1), (18396790745,
          1412197201, 1), (18396790745, 1345088337, 1), (18396790745, 1277979473, 1),
          (18396790745, 1210870609, 0), (18396790745, 1143761745, 0), (18396790745, 1076652881,
          1), (18396790745, 1009544017, 1), (18396790745, 942435153, 1), (18396790745, 875326289,
          1), (18396790745, 808217425, 0), (18396790745, 741108561, 0), (18396790745, 673999697,
          0), (18396790745, 606890833, 0), (18396790745, 539781969, 1), (18396790745, 472673105,
          0), (18396790745, 405564241, 1), (18396790745, 338455377, 1), (18396790745, 271346513,
          1), (18396790745, 204237649, 1), (18396790745, 137128785, 0), (18396790745, 70019921,
          1), (18396790745, 2911057, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 306
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · refine certify24 (25990745 + 30618000*530)
          [1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*537)
          [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*556)
          [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*572)
          [0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*600)
          [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part24_3 :
        ∀ j ∈ ([622, 628, 632, 649, 655, 660, 670, 682] : List ℕ),
          (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(19070386745, 2147887345, 0), (19070386745, 2080778481, 0), (19070386745, 2013669617, 1),
          (19070386745, 1946560753, 1), (19070386745, 1879451889, 0), (19070386745, 1812343025,
          0), (19070386745, 1745234161, 0), (19070386745, 1678125297, 0), (19070386745,
          1611016433, 1), (19070386745, 1543907569, 1), (19070386745, 1476798705, 1),
          (19070386745, 1409689841, 0), (19070386745, 1342580977, 0), (19070386745, 1275472113,
          1), (19070386745, 1208363249, 0), (19070386745, 1141254385, 0), (19070386745,
          1074145521, 1), (19070386745, 1007036657, 0), (19070386745, 939927793, 1),
          (19070386745, 872818929, 0), (19070386745, 805710065, 1), (19070386745, 738601201, 1),
          (19070386745, 671492337, 1), (19070386745, 604383473, 0), (19070386745, 537274609, 1),
          (19070386745, 470165745, 1), (19070386745, 403056881, 1), (19070386745, 335948017, 0),
          (19070386745, 268839153, 1), (19070386745, 201730289, 0), (19070386745, 134621425, 0),
          (19070386745, 67512561, 1), (19070386745, 403697, 0), (19254094745, 1964179345, 0),
          (19254094745, 1897070481, 1), (19254094745, 1829961617, 1), (19254094745, 1762852753,
          1), (19254094745, 1695743889, 1), (19254094745, 1628635025, 0), (19254094745,
          1561526161, 1), (19254094745, 1494417297, 0), (19254094745, 1427308433, 0),
          (19254094745, 1360199569, 1), (19254094745, 1293090705, 1), (19254094745, 1225981841,
          0), (19254094745, 1158872977, 0), (19254094745, 1091764113, 1), (19254094745,
          1024655249, 1), (19254094745, 957546385, 1), (19254094745, 890437521, 0), (19254094745,
          823328657, 0), (19254094745, 756219793, 1), (19254094745, 689110929, 1), (19254094745,
          622002065, 1), (19254094745, 554893201, 0), (19254094745, 487784337, 1), (19254094745,
          420675473, 0), (19254094745, 353566609, 0), (19254094745, 286457745, 0), (19254094745,
          219348881, 0), (19254094745, 152240017, 1), (19254094745, 85131153, 1), (19254094745,
          18022289, 1), (19376566745, 1841707345, 0), (19376566745, 1774598481, 0), (19376566745,
          1707489617, 1), (19376566745, 1640380753, 0), (19376566745, 1573271889, 1),
          (19376566745, 1506163025, 1), (19376566745, 1439054161, 0), (19376566745, 1371945297,
          1), (19376566745, 1304836433, 1), (19376566745, 1237727569, 1), (19376566745,
          1170618705, 0), (19376566745, 1103509841, 0), (19376566745, 1036400977, 1),
          (19376566745, 969292113, 0), (19376566745, 902183249, 0), (19376566745, 835074385, 1),
          (19376566745, 767965521, 0), (19376566745, 700856657, 1), (19376566745, 633747793, 0),
          (19376566745, 566638929, 1), (19376566745, 499530065, 0), (19376566745, 432421201, 0),
          (19376566745, 365312337, 1), (19376566745, 298203473, 0), (19376566745, 231094609, 0),
          (19376566745, 163985745, 1), (19376566745, 96876881, 1), (19376566745, 29768017, 0),
          (19897072745, 1321201345, 0), (19897072745, 1254092481, 0), (19897072745, 1186983617,
          1), (19897072745, 1119874753, 0), (19897072745, 1052765889, 1), (19897072745,
          985657025, 0), (19897072745, 918548161, 0), (19897072745, 851439297, 1), (19897072745,
          784330433, 0), (19897072745, 717221569, 1), (19897072745, 650112705, 0), (19897072745,
          583003841, 1), (19897072745, 515894977, 0), (19897072745, 448786113, 1), (19897072745,
          381677249, 0), (19897072745, 314568385, 0), (19897072745, 247459521, 1), (19897072745,
          180350657, 1), (19897072745, 113241793, 0), (19897072745, 46132929, 1), (20080780745,
          1137493345, 1), (20080780745, 1070384481, 1), (20080780745, 1003275617, 0),
          (20080780745, 936166753, 1), (20080780745, 869057889, 0), (20080780745, 801949025, 0),
          (20080780745, 734840161, 1), (20080780745, 667731297, 1), (20080780745, 600622433, 0),
          (20080780745, 533513569, 0), (20080780745, 466404705, 1), (20080780745, 399295841, 0),
          (20080780745, 332186977, 1), (20080780745, 265078113, 0), (20080780745, 197969249, 1),
          (20080780745, 130860385, 0), (20080780745, 63751521, 0), (20233870745, 984403345, 1),
          (20233870745, 917294481, 1), (20233870745, 850185617, 0), (20233870745, 783076753, 1),
          (20233870745, 715967889, 1), (20233870745, 648859025, 0), (20233870745, 581750161, 1),
          (20233870745, 514641297, 1), (20233870745, 447532433, 0), (20233870745, 380423569, 0),
          (20233870745, 313314705, 0), (20233870745, 246205841, 1), (20233870745, 179096977, 1),
          (20233870745, 111988113, 1), (20233870745, 44879249, 1), (20540050745, 678223345, 0),
          (20540050745, 611114481, 1), (20540050745, 544005617, 1), (20540050745, 476896753, 1),
          (20540050745, 409787889, 1), (20540050745, 342679025, 1), (20540050745, 275570161, 0),
          (20540050745, 208461297, 1), (20540050745, 141352433, 1), (20540050745, 74243569, 0),
          (20540050745, 7134705, 1), (20907466745, 310807345, 1), (20907466745, 243698481, 0),
          (20907466745, 176589617, 0), (20907466745, 109480753, 0), (20907466745, 42371889, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 159
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify24 (25990745 + 30618000*622)
          [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*628)
          [0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*632)
          [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*649)
          [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*655)
          [1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*660)
          [1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*670)
          [0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (25990745 + 30618000*682)
          [1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part24_0 9 (by decide)
    · exact part24_0 22 (by decide)
    · exact part24_0 39 (by decide)
    · exact part24_0 40 (by decide)
    · exact part24_0 47 (by decide)
    · exact part24_0 54 (by decide)
    · exact part24_0 62 (by decide)
    · exact part24_0 68 (by decide)
    · exact part24_0 75 (by decide)
    · exact part24_0 89 (by decide)
    · exact part24_0 94 (by decide)
    · exact part24_1 145 (by decide)
    · exact part24_1 156 (by decide)
    · exact part24_1 166 (by decide)
    · exact part24_1 524 (by decide)
    · exact part24_2 530 (by decide)
    · exact part24_2 537 (by decide)
    · exact part24_2 556 (by decide)
    · exact part24_2 572 (by decide)
    · exact part24_2 600 (by decide)
    · exact part24_3 622 (by decide)
    · exact part24_3 628 (by decide)
    · exact part24_3 632 (by decide)
    · exact part24_3 649 (by decide)
    · exact part24_3 655 (by decide)
    · exact part24_3 660 (by decide)
    · exact part24_3 670 (by decide)
    · exact part24_3 682 (by decide)

/- Use a pair of short finite ranges to check the partition of the residues. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma route (i : ℕ) :
    i % 21 ∈ ([0, 3, 6, 7, 8, 11, 14, 15, 17] : List ℕ) ∨
    i % 231 ∈ ([1, 4, 5, 12, 13, 16, 23, 34, 41, 44, 51, 52, 61, 65, 72, 73, 76, 79, 82, 83, 85, 86,
      88, 102, 103, 106, 114, 127, 128, 139, 146, 148, 149, 151, 152, 157, 159, 167,
      169, 172, 173, 178, 181, 184, 191, 201, 202, 205, 212, 214, 215, 219, 222, 223,
      226] : List ℕ) ∨
    i % 231 ∈ ([2, 19, 20, 25, 26, 33, 46, 55, 58, 60, 67, 81, 96, 100, 104, 107, 115, 117, 123, 130,
      131, 135, 136, 142, 144, 163, 165, 177, 190, 194, 199, 207, 209, 228, 229, 230] : List ℕ) ∨
    i % 693 ∈ ([9, 22, 39, 40, 47, 54, 62, 68, 75, 89, 94, 145, 156, 166, 524, 530, 537, 556, 572,
      600, 622, 628, 632, 649, 655, 660, 670, 682] : List ℕ) ∨
    i % 693 ∈ ([180, 186, 208, 211, 262, 271, 274, 285, 341, 349, 352, 355, 356, 369, 376, 401, 411,
      442, 472, 480, 492, 501, 505, 516] : List ℕ) ∨
    i % 693 ∈ ([10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673] : List ℕ) := by
  have table (t : Fin 33) : ∀ r : Fin 21,
      (r.val + 21*t.val) % 21 ∈ ([0, 3, 6, 7, 8, 11, 14, 15, 17] : List ℕ) ∨
      (r.val + 21*t.val) % 231 ∈ ([1, 4, 5, 12, 13, 16, 23, 34, 41, 44, 51, 52, 61, 65, 72, 73, 76, 79, 82, 83, 85, 86,
      88, 102, 103, 106, 114, 127, 128, 139, 146, 148, 149, 151, 152, 157, 159, 167,
      169, 172, 173, 178, 181, 184, 191, 201, 202, 205, 212, 214, 215, 219, 222, 223,
      226] : List ℕ) ∨
      (r.val + 21*t.val) % 231 ∈ ([2, 19, 20, 25, 26, 33, 46, 55, 58, 60, 67, 81, 96, 100, 104, 107, 115, 117, 123, 130,
      131, 135, 136, 142, 144, 163, 165, 177, 190, 194, 199, 207, 209, 228, 229, 230] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([9, 22, 39, 40, 47, 54, 62, 68, 75, 89, 94, 145, 156, 166, 524, 530, 537, 556, 572,
      600, 622, 628, 632, 649, 655, 660, 670, 682] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([180, 186, 208, 211, 262, 271, 274, 285, 341, 349, 352, 355, 356, 369, 376, 401, 411,
      442, 472, 480, 492, 501, 505, 516] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673] : List ℕ) := by
    fin_cases t <;> decide +kernel
  have row := table ⟨i / 21 % 33, Nat.mod_lt _ (by decide)⟩ ⟨i % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at row
  rw [show i % 21 + 21 * (i / 21 % 33) = i % 693 by omega] at row
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 21 ∣ 693),
    Nat.mod_mod_of_dvd _ (by decide : 231 ∣ 693), Nat.mod_mod] using row

def H1 : Prop :=
  ∀ j ∈ ([180, 186, 208, 211, 262, 271, 274, 285, 341, 349, 352, 355, 356, 369, 376, 401, 411,
      442, 472, 480, 492, 501, 505, 516] : List ℕ),
      (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ n : ℕ, n % 693 ∈ ([10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (25990745 + 30618000*n)),
      OeisA249609.isEvil ((2 ^ (25990745 + 30618000*n)).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h24 hrest q hq
  obtain ⟨column21, column22⟩ := pair21
  obtain ⟨column23, column24⟩ := pair23
  have shift : 3240*q + 2705 = 25990745 + 30618000*(q / 9450) := by omega
  rw [shift]
  let i := q / 9450
  have bound : 24 ≤ 2 ^ (25990745 + 30618000*i) :=
    le_trans (by decide : 24 ≤ 2^5)
      (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 5 ≤ 25990745) (Nat.le_add_right _ _)))
  rcases route i with h | h | h | h | h | h
  · exact witness _ 21 (by decide) (le_trans (by decide : 21 ≤ 24) bound)
      (lift21 i (column21 _ h))
  · exact witness _ 22 (by decide) (le_trans (by decide : 22 ≤ 24) bound)
      (lift22 i (column22 _ h))
  · exact witness _ 23 (by decide) (le_trans (by decide : 23 ≤ 24) bound)
      (lift23 i (column23 _ h))
  · exact witness _ 24 (by decide) (le_trans (by decide : 24 ≤ 24) bound)
      (lift24 i (column24 _ h))
  · exact witness _ 24 (by decide) (le_trans (by decide : 24 ≤ 24) bound)
      (lift24 i (h24 _ h))
  · exact hrest (q / 9450) h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

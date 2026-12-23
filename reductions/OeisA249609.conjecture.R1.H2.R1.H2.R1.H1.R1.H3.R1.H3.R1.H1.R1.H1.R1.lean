import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-!
# Pascal rows on the progression q = 41 + 18900 n

Put i = 2 n. Then the exponent is 135545 + 30618000 i.
Doubling permutes the 693 residues. The witnesses that we prove here are

* column 21 on 11 classes modulo 21, accounting for 363 classes modulo 693,
* columns 22 and 23 on 55 and 28 classes modulo 231, giving 165 and 84,
* column 24 on another 20 classes modulo 693.

This proves the conclusion on 632 of 693 classes with no hypotheses.
For column 24 we verify the representatives whose shorter run has length
at most half of 10609137000. H1 asks for the remaining 22 finite checks in
that column. H2 retains the unbounded existence question on 39 classes.
The latter uses only even i, as in the given progression.

In each long division the 90-bit suffixes are handled separately.
The triples in the tables give the exponent, remaining width, and parity
of a window. The kernel checks these from the falling factorial and
the quotient calculation. No numerical entry is assumed in the proof
of the four columns.
-/

-- Reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1 of step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1
-- Credit: @Cameron-Lyons

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

/- Using the periodicity lemma of PanPapag and the short-window division
   certificates from the neighboring branch. Thanks to thehalvo for the
   numerical pattern in team note #587072. All cases were recomputed. -/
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
    (hc : (Nat.digits 2 ((2 ^ (135545 + 30618000*(i%21))).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (135545 + 30618000*i)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (135545+30618000*i-90) % (321489000+321489000) + 90 = (135545 + 30618000*(i%21)) by omega]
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
    (hc : (Nat.digits 2 ((2 ^ (135545 + 30618000*(i%231))).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (135545 + 30618000*i)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (135545+30618000*i-90) % (3536379000+3536379000) + 90 = (135545 + 30618000*(i%231)) by omega]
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
    (hc : (Nat.digits 2 ((2 ^ (135545 + 30618000*(i%231))).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (135545 + 30618000*i)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (135545+30618000*i-90) % (3536379000+3536379000) + 90 = (135545 + 30618000*(i%231)) by omega]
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
    (hc : (Nat.digits 2 ((2 ^ (135545 + 30618000*(i%693))).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (135545 + 30618000*i)).choose 24) = true := by
  apply (periodic_column (t := 90) (l := 10609137000) (d := 147926426347074375) (z := 22)
    (ds := ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period24 (by decide)
    (fun e => by rw [pow_add]; exact falling24 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (135545+30618000*i-90) % (10609137000+10609137000) + 90 = (135545 + 30618000*(i%693)) by omega]
  exact hc

/- Each digit ends in 90 explicit bits. For long runs of equal bits we
   store the incoming remainder. Two full periods have even parity, so
   one may replace a run longer than a period by the complementary run.
   Each row records the last window first. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem pair21 :
    (∀ j ∈ ([1, 2, 3, 5, 6, 9, 10, 13, 14, 15, 18] : List ℕ),
      (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) ∧
    (∀ j ∈ ([0, 4, 7, 8, 11, 16, 19, 21, 25, 28, 29, 32, 37, 38, 42, 46, 50, 61, 62, 71, 75, 83,
      84, 91, 95, 103, 104, 116, 117, 121, 122, 138, 143, 145, 146, 154, 163, 164,
      166, 168, 172, 176, 180, 185, 187, 189, 193, 208, 209, 217, 218, 221, 222, 227,
      230] : List ℕ),
      (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) := by
  constructor
  · have hf (w : ℕ) :
        ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
          (2 ^ (w + 90)).descFactorial 21 := by
      rw [pow_add]
      exact falling21 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
    have certify21 := with_table 35 23 67108864 194896477400625 21 321489000
      ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))
      (by decide) (by decide) period21 hf
      ([(30753545, 30753455, 0), (61371545, 61371455, 0), (91989545, 91989455, 0), (91989545,
        24880591, 0), (153225545, 153225455, 1), (153225545, 86116591, 0), (153225545,
        19007727, 0), (183843545, 183843455, 1), (183843545, 116734591, 0), (183843545,
        49625727, 0), (275697545, 275697455, 0), (275697545, 208588591, 0), (275697545,
        141479727, 0), (275697545, 74370863, 0), (275697545, 7261999, 1), (306315545,
        306315455, 1), (306315545, 239206591, 0), (306315545, 172097727, 1), (306315545,
        104988863, 1), (306315545, 37879999, 1), (398169545, 244808545, 1), (398169545,
        177699681, 0), (398169545, 110590817, 0), (398169545, 43481953, 0), (428787545,
        214190545, 1), (428787545, 147081681, 0), (428787545, 79972817, 1), (428787545,
        12863953, 0), (459405545, 183572545, 0), (459405545, 116463681, 1), (459405545,
        49354817, 0), (551259545, 91718545, 0), (551259545, 24609681, 0)] : List (ℕ × ℕ × ℕ)) (by
        iterate 33
          apply check_cons
          · decide +kernel
        rfl)
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine certify21 (135545 + 30618000*1)
        [0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*2)
        [0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*3)
        [0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*5)
        [1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*6)
        [1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*9)
        [0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*10)
        [1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*13)
        [1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*14)
        [1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*15)
        [0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
    · refine certify21 (135545 + 30618000*18)
        [0, 0] (by decide) (by decide) (by decide +kernel) ?_
      repeat' first | apply And.intro | exact True.intro
      all_goals decide +kernel
  · have part22_0 :
        ∀ j ∈ ([0, 4, 7, 8, 11, 16, 19, 21, 25, 28, 29, 32, 37, 38, 42, 46, 50, 61, 62, 71, 75] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(135545, 135455, 0), (122607545, 122607455, 0), (122607545, 55498591, 1), (214461545,
          214461455, 0), (214461545, 147352591, 0), (214461545, 80243727, 0), (214461545,
          13134863, 1), (245079545, 245079455, 0), (245079545, 177970591, 0), (245079545,
          110861727, 0), (245079545, 43752863, 0), (336933545, 336933455, 1), (336933545,
          269824591, 0), (336933545, 202715727, 1), (336933545, 135606863, 1), (336933545,
          68497999, 0), (336933545, 1389135, 0), (490023545, 490023455, 1), (490023545,
          422914591, 1), (490023545, 355805727, 0), (490023545, 288696863, 1), (490023545,
          221587999, 0), (490023545, 154479135, 1), (490023545, 87370271, 1), (490023545,
          20261407, 1), (581877545, 581877455, 1), (581877545, 514768591, 1), (581877545,
          447659727, 0), (581877545, 380550863, 1), (581877545, 313441999, 1), (581877545,
          246333135, 1), (581877545, 179224271, 1), (581877545, 112115407, 0), (581877545,
          45006543, 1), (643113545, 643113455, 0), (643113545, 576004591, 0), (643113545,
          508895727, 1), (643113545, 441786863, 1), (643113545, 374677999, 1), (643113545,
          307569135, 1), (643113545, 240460271, 1), (643113545, 173351407, 0), (643113545,
          106242543, 0), (643113545, 39133679, 0), (765585545, 765585455, 0), (765585545,
          698476591, 1), (765585545, 631367727, 1), (765585545, 564258863, 1), (765585545,
          497149999, 0), (765585545, 430041135, 0), (765585545, 362932271, 1), (765585545,
          295823407, 0), (765585545, 228714543, 0), (765585545, 161605679, 0), (765585545,
          94496815, 0), (765585545, 27387951, 1), (857439545, 857439455, 0), (857439545,
          790330591, 1), (857439545, 723221727, 1), (857439545, 656112863, 1), (857439545,
          589003999, 1), (857439545, 521895135, 1), (857439545, 454786271, 0), (857439545,
          387677407, 0), (857439545, 320568543, 0), (857439545, 253459679, 1), (857439545,
          186350815, 0), (857439545, 119241951, 0), (857439545, 52133087, 1), (888057545,
          888057455, 1), (888057545, 820948591, 0), (888057545, 753839727, 1), (888057545,
          686730863, 0), (888057545, 619621999, 0), (888057545, 552513135, 0), (888057545,
          485404271, 0), (888057545, 418295407, 0), (888057545, 351186543, 1), (888057545,
          284077679, 1), (888057545, 216968815, 0), (888057545, 149859951, 1), (888057545,
          82751087, 0), (888057545, 15642223, 1), (979911545, 979911455, 0), (979911545,
          912802591, 0), (979911545, 845693727, 1), (979911545, 778584863, 0), (979911545,
          711475999, 0), (979911545, 644367135, 0), (979911545, 577258271, 1), (979911545,
          510149407, 0), (979911545, 443040543, 1), (979911545, 375931679, 1), (979911545,
          308822815, 0), (979911545, 241713951, 0), (979911545, 174605087, 1), (979911545,
          107496223, 0), (979911545, 40387359, 0), (1133001545, 1133001455, 1), (1133001545,
          1065892591, 0), (1133001545, 998783727, 0), (1133001545, 931674863, 1), (1133001545,
          864565999, 0), (1133001545, 797457135, 1), (1133001545, 730348271, 1), (1133001545,
          663239407, 0), (1133001545, 596130543, 1), (1133001545, 529021679, 1), (1133001545,
          461912815, 0), (1133001545, 394803951, 1), (1133001545, 327695087, 0), (1133001545,
          260586223, 0), (1133001545, 193477359, 0), (1133001545, 126368495, 0), (1133001545,
          59259631, 1), (1163619545, 1163619455, 0), (1163619545, 1096510591, 1), (1163619545,
          1029401727, 0), (1163619545, 962292863, 1), (1163619545, 895183999, 1), (1163619545,
          828075135, 0), (1163619545, 760966271, 1), (1163619545, 693857407, 1), (1163619545,
          626748543, 0), (1163619545, 559639679, 1), (1163619545, 492530815, 0), (1163619545,
          425421951, 0), (1163619545, 358313087, 0), (1163619545, 291204223, 1), (1163619545,
          224095359, 1), (1163619545, 156986495, 0), (1163619545, 89877631, 0), (1163619545,
          22768767, 1), (1286091545, 1286091455, 1), (1286091545, 1218982591, 0), (1286091545,
          1151873727, 1), (1286091545, 1084764863, 1), (1286091545, 1017655999, 0), (1286091545,
          950547135, 1), (1286091545, 883438271, 1), (1286091545, 816329407, 0), (1286091545,
          749220543, 0), (1286091545, 682111679, 1), (1286091545, 615002815, 0), (1286091545,
          547893951, 1), (1286091545, 480785087, 1), (1286091545, 413676223, 1), (1286091545,
          346567359, 1), (1286091545, 279458495, 1), (1286091545, 212349631, 1), (1286091545,
          145240767, 0), (1286091545, 78131903, 0), (1286091545, 11023039, 1), (1408563545,
          1408563455, 1), (1408563545, 1341454591, 0), (1408563545, 1274345727, 1), (1408563545,
          1207236863, 0), (1408563545, 1140127999, 0), (1408563545, 1073019135, 1), (1408563545,
          1005910271, 1), (1408563545, 938801407, 1), (1408563545, 871692543, 1), (1408563545,
          804583679, 1), (1408563545, 737474815, 0), (1408563545, 670365951, 0), (1408563545,
          603257087, 1), (1408563545, 536148223, 1), (1408563545, 469039359, 1), (1408563545,
          401930495, 0), (1408563545, 334821631, 1), (1408563545, 267712767, 0), (1408563545,
          200603903, 0), (1408563545, 133495039, 0), (1408563545, 66386175, 0), (1531035545,
          1531035455, 0), (1531035545, 1463926591, 0), (1531035545, 1396817727, 1), (1531035545,
          1329708863, 1), (1531035545, 1262599999, 1), (1531035545, 1195491135, 1), (1531035545,
          1128382271, 1), (1531035545, 1061273407, 0), (1531035545, 994164543, 1), (1531035545,
          927055679, 0), (1531035545, 859946815, 0), (1531035545, 792837951, 1), (1531035545,
          725729087, 1), (1531035545, 658620223, 0), (1531035545, 591511359, 0), (1531035545,
          524402495, 0), (1531035545, 457293631, 0), (1531035545, 390184767, 0), (1531035545,
          323075903, 0), (1531035545, 255967039, 1), (1531035545, 188858175, 0), (1531035545,
          121749311, 1), (1531035545, 54640447, 0), (1867833545, 1867833455, 0), (1867833545,
          1800724591, 1), (1867833545, 1733615727, 1), (1867833545, 1666506863, 0), (1867833545,
          1599397999, 1), (1867833545, 1532289135, 1), (1867833545, 1465180271, 1), (1867833545,
          1398071407, 1), (1867833545, 1330962543, 0), (1867833545, 1263853679, 0), (1867833545,
          1196744815, 1), (1867833545, 1129635951, 1), (1867833545, 1062527087, 1), (1867833545,
          995418223, 0), (1867833545, 928309359, 0), (1867833545, 861200495, 1), (1867833545,
          794091631, 1), (1867833545, 726982767, 1), (1867833545, 659873903, 1), (1867833545,
          592765039, 0), (1867833545, 525656175, 0), (1867833545, 458547311, 1), (1867833545,
          391438447, 0), (1867833545, 324329583, 1), (1867833545, 257220719, 0), (1867833545,
          190111855, 0), (1867833545, 123002991, 0), (1867833545, 55894127, 0), (1898451545,
          1898451455, 0), (1898451545, 1831342591, 0), (1898451545, 1764233727, 0), (1898451545,
          1697124863, 0), (1898451545, 1630015999, 0), (1898451545, 1562907135, 1), (1898451545,
          1495798271, 0), (1898451545, 1428689407, 0), (1898451545, 1361580543, 1), (1898451545,
          1294471679, 0), (1898451545, 1227362815, 0), (1898451545, 1160253951, 1), (1898451545,
          1093145087, 1), (1898451545, 1026036223, 0), (1898451545, 958927359, 0), (1898451545,
          891818495, 0), (1898451545, 824709631, 1), (1898451545, 757600767, 1), (1898451545,
          690491903, 1), (1898451545, 623383039, 0), (1898451545, 556274175, 0), (1898451545,
          489165311, 1), (1898451545, 422056447, 1), (1898451545, 354947583, 0), (1898451545,
          287838719, 0), (1898451545, 220729855, 1), (1898451545, 153620991, 0), (1898451545,
          86512127, 0), (1898451545, 19403263, 0), (2174013545, 2174013455, 1), (2174013545,
          2106904591, 0), (2174013545, 2039795727, 1), (2174013545, 1972686863, 1), (2174013545,
          1905577999, 1), (2174013545, 1838469135, 0), (2174013545, 1771360271, 0), (2174013545,
          1704251407, 1), (2174013545, 1637142543, 1), (2174013545, 1570033679, 1), (2174013545,
          1502924815, 1), (2174013545, 1435815951, 0), (2174013545, 1368707087, 0), (2174013545,
          1301598223, 1), (2174013545, 1234489359, 0), (2174013545, 1167380495, 1), (2174013545,
          1100271631, 0), (2174013545, 1033162767, 1), (2174013545, 966053903, 0), (2174013545,
          898945039, 1), (2174013545, 831836175, 1), (2174013545, 764727311, 1), (2174013545,
          697618447, 0), (2174013545, 630509583, 1), (2174013545, 563400719, 0), (2174013545,
          496291855, 0), (2174013545, 429182991, 0), (2174013545, 362074127, 1), (2174013545,
          294965263, 1), (2174013545, 227856399, 0), (2174013545, 160747535, 1), (2174013545,
          93638671, 1), (2174013545, 26529807, 1), (2296485545, 2296485455, 0), (2296485545,
          2229376591, 1), (2296485545, 2162267727, 1), (2296485545, 2095158863, 0), (2296485545,
          2028049999, 0), (2296485545, 1960941135, 0), (2296485545, 1893832271, 1), (2296485545,
          1826723407, 0), (2296485545, 1759614543, 1), (2296485545, 1692505679, 0), (2296485545,
          1625396815, 0), (2296485545, 1558287951, 0), (2296485545, 1491179087, 0), (2296485545,
          1424070223, 1), (2296485545, 1356961359, 0), (2296485545, 1289852495, 0), (2296485545,
          1222743631, 1), (2296485545, 1155634767, 1), (2296485545, 1088525903, 1), (2296485545,
          1021417039, 1), (2296485545, 954308175, 0), (2296485545, 887199311, 0), (2296485545,
          820090447, 1), (2296485545, 752981583, 1), (2296485545, 685872719, 0), (2296485545,
          618763855, 1), (2296485545, 551654991, 1), (2296485545, 484546127, 0), (2296485545,
          417437263, 1), (2296485545, 350328399, 1), (2296485545, 283219535, 1), (2296485545,
          216110671, 1), (2296485545, 149001807, 1), (2296485545, 81892943, 1), (2296485545,
          14784079, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 322
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (135545 + 30618000*0)
          [0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*4)
          [0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*7)
          [0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*8)
          [0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*11)
          [1, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*16)
          [1, 1, 0, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*19)
          [1, 1, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*21)
          [0, 0, 1, 1, 1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*25)
          [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*28)
          [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*29)
          [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*32)
          [0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*37)
          [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*38)
          [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*42)
          [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*46)
          [1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*50)
          [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*61)
          [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*62)
          [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*71)
          [1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*75)
          [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_1 :
        ∀ j ∈ ([83, 84, 91, 95, 103, 104, 116] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(2541429545, 2541429455, 0), (2541429545, 2474320591, 0), (2541429545, 2407211727, 0),
          (2541429545, 2340102863, 1), (2541429545, 2272993999, 1), (2541429545, 2205885135, 1),
          (2541429545, 2138776271, 0), (2541429545, 2071667407, 1), (2541429545, 2004558543, 1),
          (2541429545, 1937449679, 1), (2541429545, 1870340815, 0), (2541429545, 1803231951, 0),
          (2541429545, 1736123087, 1), (2541429545, 1669014223, 0), (2541429545, 1601905359, 1),
          (2541429545, 1534796495, 1), (2541429545, 1467687631, 1), (2541429545, 1400578767, 1),
          (2541429545, 1333469903, 1), (2541429545, 1266361039, 0), (2541429545, 1199252175, 0),
          (2541429545, 1132143311, 1), (2541429545, 1065034447, 1), (2541429545, 997925583, 0),
          (2541429545, 930816719, 0), (2541429545, 863707855, 1), (2541429545, 796598991, 0),
          (2541429545, 729490127, 0), (2541429545, 662381263, 1), (2541429545, 595272399, 0),
          (2541429545, 528163535, 0), (2541429545, 461054671, 1), (2541429545, 393945807, 0),
          (2541429545, 326836943, 1), (2541429545, 259728079, 0), (2541429545, 192619215, 1),
          (2541429545, 125510351, 0), (2541429545, 58401487, 0), (2572047545, 2572047455, 1),
          (2572047545, 2504938591, 1), (2572047545, 2437829727, 0), (2572047545, 2370720863, 0),
          (2572047545, 2303611999, 0), (2572047545, 2236503135, 1), (2572047545, 2169394271, 1),
          (2572047545, 2102285407, 0), (2572047545, 2035176543, 1), (2572047545, 1968067679, 1),
          (2572047545, 1900958815, 1), (2572047545, 1833849951, 1), (2572047545, 1766741087, 1),
          (2572047545, 1699632223, 1), (2572047545, 1632523359, 0), (2572047545, 1565414495, 0),
          (2572047545, 1498305631, 1), (2572047545, 1431196767, 1), (2572047545, 1364087903, 1),
          (2572047545, 1296979039, 1), (2572047545, 1229870175, 1), (2572047545, 1162761311, 0),
          (2572047545, 1095652447, 0), (2572047545, 1028543583, 1), (2572047545, 961434719, 0),
          (2572047545, 894325855, 0), (2572047545, 827216991, 1), (2572047545, 760108127, 1),
          (2572047545, 692999263, 0), (2572047545, 625890399, 0), (2572047545, 558781535, 1),
          (2572047545, 491672671, 0), (2572047545, 424563807, 1), (2572047545, 357454943, 0),
          (2572047545, 290346079, 1), (2572047545, 223237215, 0), (2572047545, 156128351, 0),
          (2572047545, 89019487, 1), (2572047545, 21910623, 1), (2786373545, 2786373455, 1),
          (2786373545, 2719264591, 0), (2786373545, 2652155727, 1), (2786373545, 2585046863, 0),
          (2786373545, 2517937999, 1), (2786373545, 2450829135, 1), (2786373545, 2383720271, 0),
          (2786373545, 2316611407, 0), (2786373545, 2249502543, 1), (2786373545, 2182393679, 0),
          (2786373545, 2115284815, 1), (2786373545, 2048175951, 0), (2786373545, 1981067087, 0),
          (2786373545, 1913958223, 0), (2786373545, 1846849359, 0), (2786373545, 1779740495, 1),
          (2786373545, 1712631631, 0), (2786373545, 1645522767, 1), (2786373545, 1578413903, 0),
          (2786373545, 1511305039, 1), (2786373545, 1444196175, 0), (2786373545, 1377087311, 1),
          (2786373545, 1309978447, 1), (2786373545, 1242869583, 1), (2786373545, 1175760719, 1),
          (2786373545, 1108651855, 0), (2786373545, 1041542991, 1), (2786373545, 974434127, 0),
          (2786373545, 907325263, 0), (2786373545, 840216399, 1), (2786373545, 773107535, 0),
          (2786373545, 705998671, 0), (2786373545, 638889807, 0), (2786373545, 571780943, 0),
          (2786373545, 504672079, 0), (2786373545, 437563215, 1), (2786373545, 370454351, 1),
          (2786373545, 303345487, 0), (2786373545, 236236623, 0), (2786373545, 169127759, 0),
          (2786373545, 102018895, 0), (2786373545, 34910031, 1), (2908845545, 2908845455, 1),
          (2908845545, 2841736591, 1), (2908845545, 2774627727, 0), (2908845545, 2707518863, 1),
          (2908845545, 2640409999, 1), (2908845545, 2573301135, 1), (2908845545, 2506192271, 1),
          (2908845545, 2439083407, 1), (2908845545, 2371974543, 0), (2908845545, 2304865679, 1),
          (2908845545, 2237756815, 1), (2908845545, 2170647951, 0), (2908845545, 2103539087, 1),
          (2908845545, 2036430223, 1), (2908845545, 1969321359, 0), (2908845545, 1902212495, 0),
          (2908845545, 1835103631, 0), (2908845545, 1767994767, 0), (2908845545, 1700885903, 1),
          (2908845545, 1633777039, 1), (2908845545, 1566668175, 1), (2908845545, 1499559311, 1),
          (2908845545, 1432450447, 0), (2908845545, 1365341583, 0), (2908845545, 1298232719, 1),
          (2908845545, 1231123855, 1), (2908845545, 1164014991, 0), (2908845545, 1096906127, 0),
          (2908845545, 1029797263, 0), (2908845545, 962688399, 1), (2908845545, 895579535, 1),
          (2908845545, 828470671, 1), (2908845545, 761361807, 0), (2908845545, 694252943, 0),
          (2908845545, 627144079, 1), (2908845545, 560035215, 1), (2908845545, 492926351, 1),
          (2908845545, 425817487, 0), (2908845545, 358708623, 1), (2908845545, 291599759, 1),
          (2908845545, 224490895, 1), (2908845545, 157382031, 0), (2908845545, 90273167, 0),
          (2908845545, 23164303, 0), (3153789545, 3153789455, 0), (3153789545, 3086680591, 0),
          (3153789545, 3019571727, 1), (3153789545, 2952462863, 1), (3153789545, 2885353999, 0),
          (3153789545, 2818245135, 0), (3153789545, 2751136271, 0), (3153789545, 2684027407, 0),
          (3153789545, 2616918543, 1), (3153789545, 2549809679, 0), (3153789545, 2482700815, 1),
          (3153789545, 2415591951, 1), (3153789545, 2348483087, 1), (3153789545, 2281374223, 0),
          (3153789545, 2214265359, 1), (3153789545, 2147156495, 1), (3153789545, 2080047631, 0),
          (3153789545, 2012938767, 1), (3153789545, 1945829903, 0), (3153789545, 1878721039, 1),
          (3153789545, 1811612175, 1), (3153789545, 1744503311, 0), (3153789545, 1677394447, 1),
          (3153789545, 1610285583, 1), (3153789545, 1543176719, 0), (3153789545, 1476067855, 0),
          (3153789545, 1408958991, 1), (3153789545, 1341850127, 1), (3153789545, 1274741263, 0),
          (3153789545, 1207632399, 1), (3153789545, 1140523535, 0), (3153789545, 1073414671, 1),
          (3153789545, 1006305807, 0), (3153789545, 939196943, 0), (3153789545, 872088079, 1),
          (3153789545, 804979215, 1), (3153789545, 737870351, 0), (3153789545, 670761487, 0),
          (3153789545, 603652623, 0), (3153789545, 536543759, 1), (3153789545, 469434895, 1),
          (3153789545, 402326031, 1), (3153789545, 335217167, 0), (3153789545, 268108303, 1),
          (3153789545, 200999439, 1), (3153789545, 133890575, 0), (3153789545, 66781711, 0),
          (3184407545, 3184407455, 1), (3184407545, 3117298591, 1), (3184407545, 3050189727, 1),
          (3184407545, 2983080863, 0), (3184407545, 2915971999, 0), (3184407545, 2848863135, 0),
          (3184407545, 2781754271, 0), (3184407545, 2714645407, 0), (3184407545, 2647536543, 1),
          (3184407545, 2580427679, 1), (3184407545, 2513318815, 0), (3184407545, 2446209951, 1),
          (3184407545, 2379101087, 0), (3184407545, 2311992223, 1), (3184407545, 2244883359, 1),
          (3184407545, 2177774495, 0), (3184407545, 2110665631, 0), (3184407545, 2043556767, 1),
          (3184407545, 1976447903, 0), (3184407545, 1909339039, 1), (3184407545, 1842230175, 0),
          (3184407545, 1775121311, 0), (3184407545, 1708012447, 1), (3184407545, 1640903583, 0),
          (3184407545, 1573794719, 0), (3184407545, 1506685855, 1), (3184407545, 1439576991, 0),
          (3184407545, 1372468127, 1), (3184407545, 1305359263, 1), (3184407545, 1238250399, 0),
          (3184407545, 1171141535, 0), (3184407545, 1104032671, 1), (3184407545, 1036923807, 0),
          (3184407545, 969814943, 0), (3184407545, 902706079, 0), (3184407545, 835597215, 0),
          (3184407545, 768488351, 0), (3184407545, 701379487, 1), (3184407545, 634270623, 0),
          (3184407545, 567161759, 0), (3184407545, 500052895, 0), (3184407545, 432944031, 1),
          (3184407545, 365835167, 0), (3184407545, 298726303, 0), (3184407545, 231617439, 0),
          (3184407545, 164508575, 1), (3184407545, 97399711, 0), (3184407545, 30290847, 0),
          (3551823545, 3520934545, 0), (3551823545, 3453825681, 1), (3551823545, 3386716817, 1),
          (3551823545, 3319607953, 1), (3551823545, 3252499089, 0), (3551823545, 3185390225, 1),
          (3551823545, 3118281361, 1), (3551823545, 3051172497, 0), (3551823545, 2984063633, 0),
          (3551823545, 2916954769, 0), (3551823545, 2849845905, 1), (3551823545, 2782737041, 1),
          (3551823545, 2715628177, 0), (3551823545, 2648519313, 0), (3551823545, 2581410449, 0),
          (3551823545, 2514301585, 0), (3551823545, 2447192721, 1), (3551823545, 2380083857, 1),
          (3551823545, 2312974993, 0), (3551823545, 2245866129, 0), (3551823545, 2178757265, 0),
          (3551823545, 2111648401, 0), (3551823545, 2044539537, 0), (3551823545, 1977430673, 1),
          (3551823545, 1910321809, 1), (3551823545, 1843212945, 0), (3551823545, 1776104081, 0),
          (3551823545, 1708995217, 0), (3551823545, 1641886353, 0), (3551823545, 1574777489, 0),
          (3551823545, 1507668625, 0), (3551823545, 1440559761, 1), (3551823545, 1373450897, 1),
          (3551823545, 1306342033, 1), (3551823545, 1239233169, 0), (3551823545, 1172124305, 1),
          (3551823545, 1105015441, 0), (3551823545, 1037906577, 1), (3551823545, 970797713, 1),
          (3551823545, 903688849, 0), (3551823545, 836579985, 0), (3551823545, 769471121, 0),
          (3551823545, 702362257, 0), (3551823545, 635253393, 1), (3551823545, 568144529, 0),
          (3551823545, 501035665, 1), (3551823545, 433926801, 0), (3551823545, 366817937, 0),
          (3551823545, 299709073, 1), (3551823545, 232600209, 0), (3551823545, 165491345, 1),
          (3551823545, 98382481, 0), (3551823545, 31273617, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 311
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (135545 + 30618000*83)
          [0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*84)
          [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*91)
          [1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*95)
          [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*103)
          [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*104)
          [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*116)
          [0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_2 :
        ∀ j ∈ ([117, 121, 122, 138, 143, 145, 146] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(3582441545, 3490316545, 1), (3582441545, 3423207681, 0), (3582441545, 3356098817, 0),
          (3582441545, 3288989953, 0), (3582441545, 3221881089, 0), (3582441545, 3154772225, 1),
          (3582441545, 3087663361, 0), (3582441545, 3020554497, 1), (3582441545, 2953445633, 1),
          (3582441545, 2886336769, 1), (3582441545, 2819227905, 1), (3582441545, 2752119041, 1),
          (3582441545, 2685010177, 1), (3582441545, 2617901313, 1), (3582441545, 2550792449, 0),
          (3582441545, 2483683585, 0), (3582441545, 2416574721, 1), (3582441545, 2349465857, 0),
          (3582441545, 2282356993, 0), (3582441545, 2215248129, 0), (3582441545, 2148139265, 0),
          (3582441545, 2081030401, 1), (3582441545, 2013921537, 1), (3582441545, 1946812673, 1),
          (3582441545, 1879703809, 1), (3582441545, 1812594945, 0), (3582441545, 1745486081, 1),
          (3582441545, 1678377217, 0), (3582441545, 1611268353, 0), (3582441545, 1544159489, 0),
          (3582441545, 1477050625, 0), (3582441545, 1409941761, 1), (3582441545, 1342832897, 1),
          (3582441545, 1275724033, 0), (3582441545, 1208615169, 1), (3582441545, 1141506305, 0),
          (3582441545, 1074397441, 0), (3582441545, 1007288577, 0), (3582441545, 940179713, 0),
          (3582441545, 873070849, 1), (3582441545, 805961985, 0), (3582441545, 738853121, 0),
          (3582441545, 671744257, 1), (3582441545, 604635393, 0), (3582441545, 537526529, 1),
          (3582441545, 470417665, 0), (3582441545, 403308801, 1), (3582441545, 336199937, 0),
          (3582441545, 269091073, 0), (3582441545, 201982209, 0), (3582441545, 134873345, 1),
          (3582441545, 67764481, 1), (3582441545, 655617, 0), (3704913545, 3367844545, 1),
          (3704913545, 3300735681, 0), (3704913545, 3233626817, 0), (3704913545, 3166517953, 1),
          (3704913545, 3099409089, 0), (3704913545, 3032300225, 1), (3704913545, 2965191361, 0),
          (3704913545, 2898082497, 1), (3704913545, 2830973633, 0), (3704913545, 2763864769, 0),
          (3704913545, 2696755905, 0), (3704913545, 2629647041, 0), (3704913545, 2562538177, 1),
          (3704913545, 2495429313, 0), (3704913545, 2428320449, 0), (3704913545, 2361211585, 1),
          (3704913545, 2294102721, 0), (3704913545, 2226993857, 0), (3704913545, 2159884993, 0),
          (3704913545, 2092776129, 1), (3704913545, 2025667265, 1), (3704913545, 1958558401, 1),
          (3704913545, 1891449537, 0), (3704913545, 1824340673, 1), (3704913545, 1757231809, 0),
          (3704913545, 1690122945, 0), (3704913545, 1623014081, 0), (3704913545, 1555905217, 0),
          (3704913545, 1488796353, 1), (3704913545, 1421687489, 1), (3704913545, 1354578625, 0),
          (3704913545, 1287469761, 0), (3704913545, 1220360897, 0), (3704913545, 1153252033, 1),
          (3704913545, 1086143169, 0), (3704913545, 1019034305, 1), (3704913545, 951925441, 1),
          (3704913545, 884816577, 1), (3704913545, 817707713, 0), (3704913545, 750598849, 0),
          (3704913545, 683489985, 0), (3704913545, 616381121, 1), (3704913545, 549272257, 0),
          (3704913545, 482163393, 0), (3704913545, 415054529, 1), (3704913545, 347945665, 1),
          (3704913545, 280836801, 1), (3704913545, 213727937, 0), (3704913545, 146619073, 1),
          (3704913545, 79510209, 1), (3704913545, 12401345, 1), (3735531545, 3337226545, 1),
          (3735531545, 3270117681, 1), (3735531545, 3203008817, 1), (3735531545, 3135899953, 1),
          (3735531545, 3068791089, 0), (3735531545, 3001682225, 0), (3735531545, 2934573361, 0),
          (3735531545, 2867464497, 1), (3735531545, 2800355633, 1), (3735531545, 2733246769, 0),
          (3735531545, 2666137905, 1), (3735531545, 2599029041, 0), (3735531545, 2531920177, 0),
          (3735531545, 2464811313, 0), (3735531545, 2397702449, 1), (3735531545, 2330593585, 0),
          (3735531545, 2263484721, 1), (3735531545, 2196375857, 1), (3735531545, 2129266993, 1),
          (3735531545, 2062158129, 0), (3735531545, 1995049265, 0), (3735531545, 1927940401, 0),
          (3735531545, 1860831537, 1), (3735531545, 1793722673, 0), (3735531545, 1726613809, 1),
          (3735531545, 1659504945, 0), (3735531545, 1592396081, 1), (3735531545, 1525287217, 1),
          (3735531545, 1458178353, 0), (3735531545, 1391069489, 1), (3735531545, 1323960625, 0),
          (3735531545, 1256851761, 1), (3735531545, 1189742897, 0), (3735531545, 1122634033, 0),
          (3735531545, 1055525169, 0), (3735531545, 988416305, 0), (3735531545, 921307441, 1),
          (3735531545, 854198577, 0), (3735531545, 787089713, 1), (3735531545, 719980849, 0),
          (3735531545, 652871985, 0), (3735531545, 585763121, 0), (3735531545, 518654257, 1),
          (3735531545, 451545393, 0), (3735531545, 384436529, 1), (3735531545, 317327665, 1),
          (3735531545, 250218801, 1), (3735531545, 183109937, 1), (3735531545, 116001073, 1),
          (3735531545, 48892209, 0), (4225419545, 2847338545, 0), (4225419545, 2780229681, 0),
          (4225419545, 2713120817, 0), (4225419545, 2646011953, 1), (4225419545, 2578903089, 0),
          (4225419545, 2511794225, 0), (4225419545, 2444685361, 1), (4225419545, 2377576497, 0),
          (4225419545, 2310467633, 0), (4225419545, 2243358769, 1), (4225419545, 2176249905, 0),
          (4225419545, 2109141041, 1), (4225419545, 2042032177, 1), (4225419545, 1974923313, 1),
          (4225419545, 1907814449, 0), (4225419545, 1840705585, 0), (4225419545, 1773596721, 0),
          (4225419545, 1706487857, 0), (4225419545, 1639378993, 0), (4225419545, 1572270129, 1),
          (4225419545, 1505161265, 1), (4225419545, 1438052401, 1), (4225419545, 1370943537, 0),
          (4225419545, 1303834673, 1), (4225419545, 1236725809, 0), (4225419545, 1169616945, 0),
          (4225419545, 1102508081, 1), (4225419545, 1035399217, 1), (4225419545, 968290353, 0),
          (4225419545, 901181489, 1), (4225419545, 834072625, 1), (4225419545, 766963761, 0),
          (4225419545, 699854897, 1), (4225419545, 632746033, 0), (4225419545, 565637169, 0),
          (4225419545, 498528305, 1), (4225419545, 431419441, 0), (4225419545, 364310577, 1),
          (4225419545, 297201713, 1), (4225419545, 230092849, 1), (4225419545, 162983985, 1),
          (4225419545, 95875121, 1), (4225419545, 28766257, 0), (4378509545, 2694248545, 0),
          (4378509545, 2627139681, 1), (4378509545, 2560030817, 0), (4378509545, 2492921953, 0),
          (4378509545, 2425813089, 1), (4378509545, 2358704225, 1), (4378509545, 2291595361, 1),
          (4378509545, 2224486497, 1), (4378509545, 2157377633, 0), (4378509545, 2090268769, 1),
          (4378509545, 2023159905, 0), (4378509545, 1956051041, 1), (4378509545, 1888942177, 0),
          (4378509545, 1821833313, 0), (4378509545, 1754724449, 1), (4378509545, 1687615585, 0),
          (4378509545, 1620506721, 0), (4378509545, 1553397857, 1), (4378509545, 1486288993, 0),
          (4378509545, 1419180129, 0), (4378509545, 1352071265, 0), (4378509545, 1284962401, 0),
          (4378509545, 1217853537, 1), (4378509545, 1150744673, 1), (4378509545, 1083635809, 0),
          (4378509545, 1016526945, 1), (4378509545, 949418081, 1), (4378509545, 882309217, 1),
          (4378509545, 815200353, 0), (4378509545, 748091489, 1), (4378509545, 680982625, 1),
          (4378509545, 613873761, 0), (4378509545, 546764897, 0), (4378509545, 479656033, 0),
          (4378509545, 412547169, 0), (4378509545, 345438305, 0), (4378509545, 278329441, 1),
          (4378509545, 211220577, 1), (4378509545, 144111713, 1), (4378509545, 77002849, 0),
          (4378509545, 9893985, 1), (4439745545, 2633012545, 0), (4439745545, 2565903681, 1),
          (4439745545, 2498794817, 0), (4439745545, 2431685953, 0), (4439745545, 2364577089, 0),
          (4439745545, 2297468225, 1), (4439745545, 2230359361, 0), (4439745545, 2163250497, 0),
          (4439745545, 2096141633, 0), (4439745545, 2029032769, 0), (4439745545, 1961923905, 0),
          (4439745545, 1894815041, 0), (4439745545, 1827706177, 0), (4439745545, 1760597313, 1),
          (4439745545, 1693488449, 1), (4439745545, 1626379585, 1), (4439745545, 1559270721, 1),
          (4439745545, 1492161857, 0), (4439745545, 1425052993, 0), (4439745545, 1357944129, 1),
          (4439745545, 1290835265, 0), (4439745545, 1223726401, 0), (4439745545, 1156617537, 0),
          (4439745545, 1089508673, 0), (4439745545, 1022399809, 0), (4439745545, 955290945, 1),
          (4439745545, 888182081, 1), (4439745545, 821073217, 0), (4439745545, 753964353, 0),
          (4439745545, 686855489, 0), (4439745545, 619746625, 1), (4439745545, 552637761, 0),
          (4439745545, 485528897, 0), (4439745545, 418420033, 1), (4439745545, 351311169, 1),
          (4439745545, 284202305, 0), (4439745545, 217093441, 0), (4439745545, 149984577, 1),
          (4439745545, 82875713, 0), (4439745545, 15766849, 1), (4470363545, 2602394545, 0),
          (4470363545, 2535285681, 1), (4470363545, 2468176817, 1), (4470363545, 2401067953, 0),
          (4470363545, 2333959089, 0), (4470363545, 2266850225, 0), (4470363545, 2199741361, 0),
          (4470363545, 2132632497, 0), (4470363545, 2065523633, 0), (4470363545, 1998414769, 0),
          (4470363545, 1931305905, 1), (4470363545, 1864197041, 1), (4470363545, 1797088177, 0),
          (4470363545, 1729979313, 1), (4470363545, 1662870449, 1), (4470363545, 1595761585, 1),
          (4470363545, 1528652721, 1), (4470363545, 1461543857, 0), (4470363545, 1394434993, 0),
          (4470363545, 1327326129, 1), (4470363545, 1260217265, 0), (4470363545, 1193108401, 0),
          (4470363545, 1125999537, 0), (4470363545, 1058890673, 1), (4470363545, 991781809, 1),
          (4470363545, 924672945, 1), (4470363545, 857564081, 1), (4470363545, 790455217, 1),
          (4470363545, 723346353, 0), (4470363545, 656237489, 1), (4470363545, 589128625, 1),
          (4470363545, 522019761, 0), (4470363545, 454910897, 0), (4470363545, 387802033, 1),
          (4470363545, 320693169, 1), (4470363545, 253584305, 1), (4470363545, 186475441, 1),
          (4470363545, 119366577, 0), (4470363545, 52257713, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 317
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (135545 + 30618000*117)
          [1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*121)
          [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*122)
          [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*138)
          [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*143)
          [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*145)
          [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*146)
          [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_3 :
        ∀ j ∈ ([154, 163, 164, 166, 168, 172, 176, 180, 185, 187, 189, 193] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(4715307545, 2357450545, 0), (4715307545, 2290341681, 1), (4715307545, 2223232817, 1),
          (4715307545, 2156123953, 0), (4715307545, 2089015089, 0), (4715307545, 2021906225, 0),
          (4715307545, 1954797361, 1), (4715307545, 1887688497, 0), (4715307545, 1820579633, 0),
          (4715307545, 1753470769, 1), (4715307545, 1686361905, 0), (4715307545, 1619253041, 0),
          (4715307545, 1552144177, 1), (4715307545, 1485035313, 1), (4715307545, 1417926449, 0),
          (4715307545, 1350817585, 0), (4715307545, 1283708721, 1), (4715307545, 1216599857, 1),
          (4715307545, 1149490993, 0), (4715307545, 1082382129, 0), (4715307545, 1015273265, 0),
          (4715307545, 948164401, 1), (4715307545, 881055537, 0), (4715307545, 813946673, 0),
          (4715307545, 746837809, 1), (4715307545, 679728945, 0), (4715307545, 612620081, 0),
          (4715307545, 545511217, 1), (4715307545, 478402353, 1), (4715307545, 411293489, 0),
          (4715307545, 344184625, 1), (4715307545, 277075761, 1), (4715307545, 209966897, 1),
          (4715307545, 142858033, 1), (4715307545, 75749169, 0), (4715307545, 8640305, 1),
          (4990869545, 2081888545, 0), (4990869545, 2014779681, 1), (4990869545, 1947670817, 1),
          (4990869545, 1880561953, 1), (4990869545, 1813453089, 0), (4990869545, 1746344225, 1),
          (4990869545, 1679235361, 1), (4990869545, 1612126497, 0), (4990869545, 1545017633, 0),
          (4990869545, 1477908769, 0), (4990869545, 1410799905, 1), (4990869545, 1343691041, 1),
          (4990869545, 1276582177, 0), (4990869545, 1209473313, 0), (4990869545, 1142364449, 0),
          (4990869545, 1075255585, 1), (4990869545, 1008146721, 1), (4990869545, 941037857, 1),
          (4990869545, 873928993, 1), (4990869545, 806820129, 1), (4990869545, 739711265, 0),
          (4990869545, 672602401, 1), (4990869545, 605493537, 1), (4990869545, 538384673, 0),
          (4990869545, 471275809, 1), (4990869545, 404166945, 0), (4990869545, 337058081, 1),
          (4990869545, 269949217, 0), (4990869545, 202840353, 1), (4990869545, 135731489, 1),
          (4990869545, 68622625, 1), (4990869545, 1513761, 1), (5021487545, 2051270545, 1),
          (5021487545, 1984161681, 1), (5021487545, 1917052817, 0), (5021487545, 1849943953, 1),
          (5021487545, 1782835089, 0), (5021487545, 1715726225, 0), (5021487545, 1648617361, 1),
          (5021487545, 1581508497, 0), (5021487545, 1514399633, 0), (5021487545, 1447290769, 0),
          (5021487545, 1380181905, 1), (5021487545, 1313073041, 0), (5021487545, 1245964177, 0),
          (5021487545, 1178855313, 1), (5021487545, 1111746449, 0), (5021487545, 1044637585, 0),
          (5021487545, 977528721, 1), (5021487545, 910419857, 0), (5021487545, 843310993, 1),
          (5021487545, 776202129, 0), (5021487545, 709093265, 0), (5021487545, 641984401, 0),
          (5021487545, 574875537, 1), (5021487545, 507766673, 0), (5021487545, 440657809, 0),
          (5021487545, 373548945, 1), (5021487545, 306440081, 1), (5021487545, 239331217, 1),
          (5021487545, 172222353, 1), (5021487545, 105113489, 1), (5021487545, 38004625, 0),
          (5082723545, 1990034545, 0), (5082723545, 1922925681, 0), (5082723545, 1855816817, 0),
          (5082723545, 1788707953, 1), (5082723545, 1721599089, 0), (5082723545, 1654490225, 0),
          (5082723545, 1587381361, 1), (5082723545, 1520272497, 1), (5082723545, 1453163633, 0),
          (5082723545, 1386054769, 0), (5082723545, 1318945905, 0), (5082723545, 1251837041, 1),
          (5082723545, 1184728177, 0), (5082723545, 1117619313, 0), (5082723545, 1050510449, 0),
          (5082723545, 983401585, 1), (5082723545, 916292721, 0), (5082723545, 849183857, 1),
          (5082723545, 782074993, 1), (5082723545, 714966129, 0), (5082723545, 647857265, 1),
          (5082723545, 580748401, 0), (5082723545, 513639537, 1), (5082723545, 446530673, 1),
          (5082723545, 379421809, 1), (5082723545, 312312945, 0), (5082723545, 245204081, 1),
          (5082723545, 178095217, 1), (5082723545, 110986353, 0), (5082723545, 43877489, 1),
          (5143959545, 1928798545, 0), (5143959545, 1861689681, 1), (5143959545, 1794580817, 0),
          (5143959545, 1727471953, 0), (5143959545, 1660363089, 0), (5143959545, 1593254225, 0),
          (5143959545, 1526145361, 0), (5143959545, 1459036497, 1), (5143959545, 1391927633, 0),
          (5143959545, 1324818769, 1), (5143959545, 1257709905, 1), (5143959545, 1190601041, 0),
          (5143959545, 1123492177, 0), (5143959545, 1056383313, 1), (5143959545, 989274449, 1),
          (5143959545, 922165585, 0), (5143959545, 855056721, 1), (5143959545, 787947857, 0),
          (5143959545, 720838993, 0), (5143959545, 653730129, 1), (5143959545, 586621265, 1),
          (5143959545, 519512401, 1), (5143959545, 452403537, 0), (5143959545, 385294673, 0),
          (5143959545, 318185809, 1), (5143959545, 251076945, 1), (5143959545, 183968081, 0),
          (5143959545, 116859217, 1), (5143959545, 49750353, 0), (5266431545, 1806326545, 1),
          (5266431545, 1739217681, 0), (5266431545, 1672108817, 0), (5266431545, 1604999953, 1),
          (5266431545, 1537891089, 1), (5266431545, 1470782225, 0), (5266431545, 1403673361, 0),
          (5266431545, 1336564497, 1), (5266431545, 1269455633, 1), (5266431545, 1202346769, 0),
          (5266431545, 1135237905, 1), (5266431545, 1068129041, 1), (5266431545, 1001020177, 0),
          (5266431545, 933911313, 1), (5266431545, 866802449, 0), (5266431545, 799693585, 0),
          (5266431545, 732584721, 1), (5266431545, 665475857, 0), (5266431545, 598366993, 0),
          (5266431545, 531258129, 1), (5266431545, 464149265, 0), (5266431545, 397040401, 1),
          (5266431545, 329931537, 1), (5266431545, 262822673, 0), (5266431545, 195713809, 0),
          (5266431545, 128604945, 1), (5266431545, 61496081, 1), (5388903545, 1683854545, 1),
          (5388903545, 1616745681, 0), (5388903545, 1549636817, 0), (5388903545, 1482527953, 1),
          (5388903545, 1415419089, 0), (5388903545, 1348310225, 0), (5388903545, 1281201361, 0),
          (5388903545, 1214092497, 0), (5388903545, 1146983633, 1), (5388903545, 1079874769, 0),
          (5388903545, 1012765905, 1), (5388903545, 945657041, 0), (5388903545, 878548177, 1),
          (5388903545, 811439313, 0), (5388903545, 744330449, 0), (5388903545, 677221585, 1),
          (5388903545, 610112721, 0), (5388903545, 543003857, 1), (5388903545, 475894993, 0),
          (5388903545, 408786129, 0), (5388903545, 341677265, 1), (5388903545, 274568401, 0),
          (5388903545, 207459537, 1), (5388903545, 140350673, 1), (5388903545, 73241809, 0),
          (5388903545, 6132945, 1), (5511375545, 1561382545, 1), (5511375545, 1494273681, 0),
          (5511375545, 1427164817, 0), (5511375545, 1360055953, 1), (5511375545, 1292947089, 1),
          (5511375545, 1225838225, 0), (5511375545, 1158729361, 0), (5511375545, 1091620497, 1),
          (5511375545, 1024511633, 0), (5511375545, 957402769, 0), (5511375545, 890293905, 0),
          (5511375545, 823185041, 1), (5511375545, 756076177, 0), (5511375545, 688967313, 0),
          (5511375545, 621858449, 1), (5511375545, 554749585, 1), (5511375545, 487640721, 0),
          (5511375545, 420531857, 0), (5511375545, 353422993, 0), (5511375545, 286314129, 0),
          (5511375545, 219205265, 1), (5511375545, 152096401, 1), (5511375545, 84987537, 0),
          (5511375545, 17878673, 0), (5664465545, 1408292545, 1), (5664465545, 1341183681, 0),
          (5664465545, 1274074817, 1), (5664465545, 1206965953, 1), (5664465545, 1139857089, 1),
          (5664465545, 1072748225, 1), (5664465545, 1005639361, 1), (5664465545, 938530497, 0),
          (5664465545, 871421633, 0), (5664465545, 804312769, 0), (5664465545, 737203905, 0),
          (5664465545, 670095041, 1), (5664465545, 602986177, 0), (5664465545, 535877313, 0),
          (5664465545, 468768449, 0), (5664465545, 401659585, 0), (5664465545, 334550721, 0),
          (5664465545, 267441857, 0), (5664465545, 200332993, 1), (5664465545, 133224129, 0),
          (5664465545, 66115265, 1), (5725701545, 1347056545, 1), (5725701545, 1279947681, 0),
          (5725701545, 1212838817, 0), (5725701545, 1145729953, 0), (5725701545, 1078621089, 0),
          (5725701545, 1011512225, 0), (5725701545, 944403361, 1), (5725701545, 877294497, 0),
          (5725701545, 810185633, 0), (5725701545, 743076769, 0), (5725701545, 675967905, 0),
          (5725701545, 608859041, 0), (5725701545, 541750177, 1), (5725701545, 474641313, 0),
          (5725701545, 407532449, 0), (5725701545, 340423585, 0), (5725701545, 273314721, 1),
          (5725701545, 206205857, 1), (5725701545, 139096993, 0), (5725701545, 71988129, 0),
          (5725701545, 4879265, 1), (5786937545, 1285820545, 1), (5786937545, 1218711681, 1),
          (5786937545, 1151602817, 0), (5786937545, 1084493953, 1), (5786937545, 1017385089, 1),
          (5786937545, 950276225, 0), (5786937545, 883167361, 1), (5786937545, 816058497, 1),
          (5786937545, 748949633, 1), (5786937545, 681840769, 0), (5786937545, 614731905, 1),
          (5786937545, 547623041, 0), (5786937545, 480514177, 1), (5786937545, 413405313, 0),
          (5786937545, 346296449, 0), (5786937545, 279187585, 0), (5786937545, 212078721, 0),
          (5786937545, 144969857, 1), (5786937545, 77860993, 0), (5786937545, 10752129, 1),
          (5909409545, 1163348545, 1), (5909409545, 1096239681, 1), (5909409545, 1029130817, 1),
          (5909409545, 962021953, 0), (5909409545, 894913089, 1), (5909409545, 827804225, 0),
          (5909409545, 760695361, 0), (5909409545, 693586497, 0), (5909409545, 626477633, 1),
          (5909409545, 559368769, 0), (5909409545, 492259905, 1), (5909409545, 425151041, 1),
          (5909409545, 358042177, 0), (5909409545, 290933313, 0), (5909409545, 223824449, 0),
          (5909409545, 156715585, 0), (5909409545, 89606721, 0), (5909409545, 22497857, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 315
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (135545 + 30618000*154)
          [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*163)
          [0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*164)
          [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*166)
          [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*168)
          [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*172)
          [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*176)
          [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*180)
          [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*185)
          [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*187)
          [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*189)
          [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*193)
          [1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part22_4 :
        ∀ j ∈ ([208, 209, 217, 218, 221, 222, 227, 230] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 22 := by
        rw [pow_add]
        exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify22 := with_table 35 23 67108864 2143861251406875 22 3536379000
        ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period22 hf
        ([(6368679545, 704078545, 0), (6368679545, 636969681, 1), (6368679545, 569860817, 1),
          (6368679545, 502751953, 0), (6368679545, 435643089, 1), (6368679545, 368534225, 0),
          (6368679545, 301425361, 0), (6368679545, 234316497, 1), (6368679545, 167207633, 1),
          (6368679545, 100098769, 1), (6368679545, 32989905, 1), (6399297545, 673460545, 0),
          (6399297545, 606351681, 1), (6399297545, 539242817, 0), (6399297545, 472133953, 0),
          (6399297545, 405025089, 1), (6399297545, 337916225, 1), (6399297545, 270807361, 0),
          (6399297545, 203698497, 0), (6399297545, 136589633, 1), (6399297545, 69480769, 0),
          (6399297545, 2371905, 1), (6644241545, 428516545, 1), (6644241545, 361407681, 1),
          (6644241545, 294298817, 1), (6644241545, 227189953, 0), (6644241545, 160081089, 1),
          (6644241545, 92972225, 0), (6644241545, 25863361, 1), (6674859545, 397898545, 0),
          (6674859545, 330789681, 0), (6674859545, 263680817, 0), (6674859545, 196571953, 0),
          (6674859545, 129463089, 1), (6674859545, 62354225, 0), (6766713545, 306044545, 0),
          (6766713545, 238935681, 0), (6766713545, 171826817, 1), (6766713545, 104717953, 1),
          (6766713545, 37609089, 0), (6797331545, 275426545, 1), (6797331545, 208317681, 1),
          (6797331545, 141208817, 1), (6797331545, 74099953, 1), (6797331545, 6991089, 1),
          (6950421545, 122336545, 1), (6950421545, 55227681, 0), (7042275545, 30482545, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 48
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify22 (135545 + 30618000*208)
          [0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*209)
          [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*217)
          [1, 1, 1, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*218)
          [0, 0, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*221)
          [0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*222)
          [1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*227)
          [1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify22 (135545 + 30618000*230)
          [0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part22_0 0 (by decide)
    · exact part22_0 4 (by decide)
    · exact part22_0 7 (by decide)
    · exact part22_0 8 (by decide)
    · exact part22_0 11 (by decide)
    · exact part22_0 16 (by decide)
    · exact part22_0 19 (by decide)
    · exact part22_0 21 (by decide)
    · exact part22_0 25 (by decide)
    · exact part22_0 28 (by decide)
    · exact part22_0 29 (by decide)
    · exact part22_0 32 (by decide)
    · exact part22_0 37 (by decide)
    · exact part22_0 38 (by decide)
    · exact part22_0 42 (by decide)
    · exact part22_0 46 (by decide)
    · exact part22_0 50 (by decide)
    · exact part22_0 61 (by decide)
    · exact part22_0 62 (by decide)
    · exact part22_0 71 (by decide)
    · exact part22_0 75 (by decide)
    · exact part22_1 83 (by decide)
    · exact part22_1 84 (by decide)
    · exact part22_1 91 (by decide)
    · exact part22_1 95 (by decide)
    · exact part22_1 103 (by decide)
    · exact part22_1 104 (by decide)
    · exact part22_1 116 (by decide)
    · exact part22_2 117 (by decide)
    · exact part22_2 121 (by decide)
    · exact part22_2 122 (by decide)
    · exact part22_2 138 (by decide)
    · exact part22_2 143 (by decide)
    · exact part22_2 145 (by decide)
    · exact part22_2 146 (by decide)
    · exact part22_3 154 (by decide)
    · exact part22_3 163 (by decide)
    · exact part22_3 164 (by decide)
    · exact part22_3 166 (by decide)
    · exact part22_3 168 (by decide)
    · exact part22_3 172 (by decide)
    · exact part22_3 176 (by decide)
    · exact part22_3 180 (by decide)
    · exact part22_3 185 (by decide)
    · exact part22_3 187 (by decide)
    · exact part22_3 189 (by decide)
    · exact part22_3 193 (by decide)
    · exact part22_4 208 (by decide)
    · exact part22_4 209 (by decide)
    · exact part22_4 217 (by decide)
    · exact part22_4 218 (by decide)
    · exact part22_4 221 (by decide)
    · exact part22_4 222 (by decide)
    · exact part22_4 227 (by decide)
    · exact part22_4 230 (by decide)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem pair23 :
    (∀ j ∈ ([33, 53, 54, 63, 67, 70, 79, 80, 82, 88, 96, 105, 112, 113, 125, 130, 134, 147, 151,
      159, 175, 179, 184, 196, 201, 205, 214, 229] : List ℕ),
      (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) ∧
    (∀ j ∈ ([12, 20, 40, 58, 92, 100, 101, 109, 133, 142, 155, 158, 562, 563, 588, 604, 617, 659,
      668, 672] : List ℕ),
      (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) := by
  constructor
  · have part23_0 :
        ∀ j ∈ ([33, 53, 54, 63, 67, 70, 79, 80, 82, 88] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(1010529545, 1010529455, 1), (1010529545, 943420591, 1), (1010529545, 876311727, 1),
          (1010529545, 809202863, 1), (1010529545, 742093999, 0), (1010529545, 674985135, 0),
          (1010529545, 607876271, 1), (1010529545, 540767407, 1), (1010529545, 473658543, 0),
          (1010529545, 406549679, 0), (1010529545, 339440815, 0), (1010529545, 272331951, 0),
          (1010529545, 205223087, 1), (1010529545, 138114223, 1), (1010529545, 71005359, 0),
          (1010529545, 3896495, 0), (1622889545, 1622889455, 1), (1622889545, 1555780591, 1),
          (1622889545, 1488671727, 0), (1622889545, 1421562863, 1), (1622889545, 1354453999, 0),
          (1622889545, 1287345135, 0), (1622889545, 1220236271, 0), (1622889545, 1153127407, 0),
          (1622889545, 1086018543, 0), (1622889545, 1018909679, 1), (1622889545, 951800815, 0),
          (1622889545, 884691951, 0), (1622889545, 817583087, 0), (1622889545, 750474223, 1),
          (1622889545, 683365359, 1), (1622889545, 616256495, 0), (1622889545, 549147631, 0),
          (1622889545, 482038767, 0), (1622889545, 414929903, 1), (1622889545, 347821039, 1),
          (1622889545, 280712175, 1), (1622889545, 213603311, 1), (1622889545, 146494447, 1),
          (1622889545, 79385583, 1), (1622889545, 12276719, 1), (1653507545, 1653507455, 0),
          (1653507545, 1586398591, 1), (1653507545, 1519289727, 1), (1653507545, 1452180863, 1),
          (1653507545, 1385071999, 0), (1653507545, 1317963135, 1), (1653507545, 1250854271, 0),
          (1653507545, 1183745407, 0), (1653507545, 1116636543, 0), (1653507545, 1049527679, 0),
          (1653507545, 982418815, 1), (1653507545, 915309951, 1), (1653507545, 848201087, 0),
          (1653507545, 781092223, 0), (1653507545, 713983359, 0), (1653507545, 646874495, 1),
          (1653507545, 579765631, 0), (1653507545, 512656767, 0), (1653507545, 445547903, 0),
          (1653507545, 378439039, 0), (1653507545, 311330175, 1), (1653507545, 244221311, 0),
          (1653507545, 177112447, 1), (1653507545, 110003583, 0), (1653507545, 42894719, 0),
          (1929069545, 1929069455, 0), (1929069545, 1861960591, 1), (1929069545, 1794851727, 0),
          (1929069545, 1727742863, 0), (1929069545, 1660633999, 1), (1929069545, 1593525135, 1),
          (1929069545, 1526416271, 1), (1929069545, 1459307407, 0), (1929069545, 1392198543, 1),
          (1929069545, 1325089679, 0), (1929069545, 1257980815, 1), (1929069545, 1190871951, 1),
          (1929069545, 1123763087, 1), (1929069545, 1056654223, 1), (1929069545, 989545359, 1),
          (1929069545, 922436495, 1), (1929069545, 855327631, 1), (1929069545, 788218767, 1),
          (1929069545, 721109903, 0), (1929069545, 654001039, 1), (1929069545, 586892175, 1),
          (1929069545, 519783311, 0), (1929069545, 452674447, 0), (1929069545, 385565583, 0),
          (1929069545, 318456719, 0), (1929069545, 251347855, 1), (1929069545, 184238991, 0),
          (1929069545, 117130127, 0), (1929069545, 50021263, 0), (2051541545, 2051541455, 0),
          (2051541545, 1984432591, 1), (2051541545, 1917323727, 0), (2051541545, 1850214863, 1),
          (2051541545, 1783105999, 0), (2051541545, 1715997135, 0), (2051541545, 1648888271, 1),
          (2051541545, 1581779407, 1), (2051541545, 1514670543, 0), (2051541545, 1447561679, 1),
          (2051541545, 1380452815, 1), (2051541545, 1313343951, 1), (2051541545, 1246235087, 0),
          (2051541545, 1179126223, 0), (2051541545, 1112017359, 1), (2051541545, 1044908495, 1),
          (2051541545, 977799631, 1), (2051541545, 910690767, 1), (2051541545, 843581903, 1),
          (2051541545, 776473039, 1), (2051541545, 709364175, 1), (2051541545, 642255311, 1),
          (2051541545, 575146447, 1), (2051541545, 508037583, 1), (2051541545, 440928719, 1),
          (2051541545, 373819855, 0), (2051541545, 306710991, 1), (2051541545, 239602127, 1),
          (2051541545, 172493263, 1), (2051541545, 105384399, 1), (2051541545, 38275535, 0),
          (2143395545, 2143395455, 0), (2143395545, 2076286591, 0), (2143395545, 2009177727, 1),
          (2143395545, 1942068863, 1), (2143395545, 1874959999, 0), (2143395545, 1807851135, 1),
          (2143395545, 1740742271, 1), (2143395545, 1673633407, 0), (2143395545, 1606524543, 0),
          (2143395545, 1539415679, 1), (2143395545, 1472306815, 0), (2143395545, 1405197951, 0),
          (2143395545, 1338089087, 0), (2143395545, 1270980223, 0), (2143395545, 1203871359, 1),
          (2143395545, 1136762495, 1), (2143395545, 1069653631, 1), (2143395545, 1002544767, 0),
          (2143395545, 935435903, 1), (2143395545, 868327039, 0), (2143395545, 801218175, 0),
          (2143395545, 734109311, 1), (2143395545, 667000447, 1), (2143395545, 599891583, 1),
          (2143395545, 532782719, 0), (2143395545, 465673855, 1), (2143395545, 398564991, 1),
          (2143395545, 331456127, 1), (2143395545, 264347263, 0), (2143395545, 197238399, 0),
          (2143395545, 130129535, 0), (2143395545, 63020671, 0), (2418957545, 2418957455, 1),
          (2418957545, 2351848591, 0), (2418957545, 2284739727, 1), (2418957545, 2217630863, 1),
          (2418957545, 2150521999, 1), (2418957545, 2083413135, 0), (2418957545, 2016304271, 0),
          (2418957545, 1949195407, 0), (2418957545, 1882086543, 0), (2418957545, 1814977679, 1),
          (2418957545, 1747868815, 0), (2418957545, 1680759951, 0), (2418957545, 1613651087, 1),
          (2418957545, 1546542223, 1), (2418957545, 1479433359, 0), (2418957545, 1412324495, 1),
          (2418957545, 1345215631, 0), (2418957545, 1278106767, 1), (2418957545, 1210997903, 1),
          (2418957545, 1143889039, 1), (2418957545, 1076780175, 1), (2418957545, 1009671311, 0),
          (2418957545, 942562447, 1), (2418957545, 875453583, 1), (2418957545, 808344719, 0),
          (2418957545, 741235855, 0), (2418957545, 674126991, 0), (2418957545, 607018127, 0),
          (2418957545, 539909263, 1), (2418957545, 472800399, 1), (2418957545, 405691535, 1),
          (2418957545, 338582671, 0), (2418957545, 271473807, 1), (2418957545, 204364943, 0),
          (2418957545, 137256079, 1), (2418957545, 70147215, 1), (2418957545, 3038351, 1),
          (2449575545, 2449575455, 0), (2449575545, 2382466591, 0), (2449575545, 2315357727, 0),
          (2449575545, 2248248863, 0), (2449575545, 2181139999, 1), (2449575545, 2114031135, 0),
          (2449575545, 2046922271, 1), (2449575545, 1979813407, 0), (2449575545, 1912704543, 1),
          (2449575545, 1845595679, 0), (2449575545, 1778486815, 1), (2449575545, 1711377951, 1),
          (2449575545, 1644269087, 1), (2449575545, 1577160223, 0), (2449575545, 1510051359, 0),
          (2449575545, 1442942495, 1), (2449575545, 1375833631, 1), (2449575545, 1308724767, 0),
          (2449575545, 1241615903, 0), (2449575545, 1174507039, 0), (2449575545, 1107398175, 1),
          (2449575545, 1040289311, 1), (2449575545, 973180447, 1), (2449575545, 906071583, 0),
          (2449575545, 838962719, 1), (2449575545, 771853855, 0), (2449575545, 704744991, 0),
          (2449575545, 637636127, 1), (2449575545, 570527263, 0), (2449575545, 503418399, 1),
          (2449575545, 436309535, 0), (2449575545, 369200671, 0), (2449575545, 302091807, 0),
          (2449575545, 234982943, 1), (2449575545, 167874079, 0), (2449575545, 100765215, 0),
          (2449575545, 33656351, 0), (2510811545, 2510811455, 1), (2510811545, 2443702591, 1),
          (2510811545, 2376593727, 1), (2510811545, 2309484863, 0), (2510811545, 2242375999, 0),
          (2510811545, 2175267135, 1), (2510811545, 2108158271, 0), (2510811545, 2041049407, 1),
          (2510811545, 1973940543, 1), (2510811545, 1906831679, 1), (2510811545, 1839722815, 1),
          (2510811545, 1772613951, 1), (2510811545, 1705505087, 1), (2510811545, 1638396223, 0),
          (2510811545, 1571287359, 1), (2510811545, 1504178495, 0), (2510811545, 1437069631, 1),
          (2510811545, 1369960767, 0), (2510811545, 1302851903, 1), (2510811545, 1235743039, 1),
          (2510811545, 1168634175, 0), (2510811545, 1101525311, 0), (2510811545, 1034416447, 1),
          (2510811545, 967307583, 1), (2510811545, 900198719, 1), (2510811545, 833089855, 1),
          (2510811545, 765980991, 0), (2510811545, 698872127, 0), (2510811545, 631763263, 0),
          (2510811545, 564654399, 0), (2510811545, 497545535, 1), (2510811545, 430436671, 1),
          (2510811545, 363327807, 1), (2510811545, 296218943, 1), (2510811545, 229110079, 0),
          (2510811545, 162001215, 1), (2510811545, 94892351, 1), (2510811545, 27783487, 1),
          (2694519545, 2694519455, 0), (2694519545, 2627410591, 1), (2694519545, 2560301727, 0),
          (2694519545, 2493192863, 1), (2694519545, 2426083999, 1), (2694519545, 2358975135, 1),
          (2694519545, 2291866271, 1), (2694519545, 2224757407, 1), (2694519545, 2157648543, 0),
          (2694519545, 2090539679, 1), (2694519545, 2023430815, 0), (2694519545, 1956321951, 1),
          (2694519545, 1889213087, 1), (2694519545, 1822104223, 0), (2694519545, 1754995359, 1),
          (2694519545, 1687886495, 0), (2694519545, 1620777631, 0), (2694519545, 1553668767, 0),
          (2694519545, 1486559903, 1), (2694519545, 1419451039, 0), (2694519545, 1352342175, 0),
          (2694519545, 1285233311, 0), (2694519545, 1218124447, 0), (2694519545, 1151015583, 1),
          (2694519545, 1083906719, 0), (2694519545, 1016797855, 0), (2694519545, 949688991, 0),
          (2694519545, 882580127, 0), (2694519545, 815471263, 1), (2694519545, 748362399, 0),
          (2694519545, 681253535, 0), (2694519545, 614144671, 0), (2694519545, 547035807, 1),
          (2694519545, 479926943, 1), (2694519545, 412818079, 1), (2694519545, 345709215, 0),
          (2694519545, 278600351, 0), (2694519545, 211491487, 1), (2694519545, 144382623, 0),
          (2694519545, 77273759, 1), (2694519545, 10164895, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 311
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (135545 + 30618000*33)
          [1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*53)
          [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*54)
          [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*63)
          [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*67)
          [0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*70)
          [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*79)
          [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*80)
          [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*82)
          [1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*88)
          [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part23_1 :
        ∀ j ∈ ([96, 105, 112, 113, 125, 130] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(2939463545, 2939463455, 1), (2939463545, 2872354591, 1), (2939463545, 2805245727, 0),
          (2939463545, 2738136863, 0), (2939463545, 2671027999, 0), (2939463545, 2603919135, 0),
          (2939463545, 2536810271, 0), (2939463545, 2469701407, 0), (2939463545, 2402592543, 0),
          (2939463545, 2335483679, 1), (2939463545, 2268374815, 1), (2939463545, 2201265951, 1),
          (2939463545, 2134157087, 0), (2939463545, 2067048223, 0), (2939463545, 1999939359, 1),
          (2939463545, 1932830495, 0), (2939463545, 1865721631, 1), (2939463545, 1798612767, 1),
          (2939463545, 1731503903, 1), (2939463545, 1664395039, 1), (2939463545, 1597286175, 1),
          (2939463545, 1530177311, 1), (2939463545, 1463068447, 1), (2939463545, 1395959583, 1),
          (2939463545, 1328850719, 0), (2939463545, 1261741855, 1), (2939463545, 1194632991, 1),
          (2939463545, 1127524127, 1), (2939463545, 1060415263, 0), (2939463545, 993306399, 0),
          (2939463545, 926197535, 0), (2939463545, 859088671, 0), (2939463545, 791979807, 0),
          (2939463545, 724870943, 0), (2939463545, 657762079, 1), (2939463545, 590653215, 1),
          (2939463545, 523544351, 0), (2939463545, 456435487, 0), (2939463545, 389326623, 1),
          (2939463545, 322217759, 1), (2939463545, 255108895, 0), (2939463545, 188000031, 1),
          (2939463545, 120891167, 1), (2939463545, 53782303, 1), (3215025545, 3215025455, 0),
          (3215025545, 3147916591, 1), (3215025545, 3080807727, 1), (3215025545, 3013698863, 0),
          (3215025545, 2946589999, 1), (3215025545, 2879481135, 0), (3215025545, 2812372271, 1),
          (3215025545, 2745263407, 0), (3215025545, 2678154543, 0), (3215025545, 2611045679, 1),
          (3215025545, 2543936815, 1), (3215025545, 2476827951, 0), (3215025545, 2409719087, 0),
          (3215025545, 2342610223, 0), (3215025545, 2275501359, 1), (3215025545, 2208392495, 0),
          (3215025545, 2141283631, 1), (3215025545, 2074174767, 1), (3215025545, 2007065903, 1),
          (3215025545, 1939957039, 1), (3215025545, 1872848175, 1), (3215025545, 1805739311, 1),
          (3215025545, 1738630447, 0), (3215025545, 1671521583, 0), (3215025545, 1604412719, 0),
          (3215025545, 1537303855, 1), (3215025545, 1470194991, 0), (3215025545, 1403086127, 1),
          (3215025545, 1335977263, 0), (3215025545, 1268868399, 1), (3215025545, 1201759535, 1),
          (3215025545, 1134650671, 0), (3215025545, 1067541807, 1), (3215025545, 1000432943, 0),
          (3215025545, 933324079, 1), (3215025545, 866215215, 1), (3215025545, 799106351, 0),
          (3215025545, 731997487, 0), (3215025545, 664888623, 1), (3215025545, 597779759, 1),
          (3215025545, 530670895, 0), (3215025545, 463562031, 1), (3215025545, 396453167, 0),
          (3215025545, 329344303, 1), (3215025545, 262235439, 1), (3215025545, 195126575, 0),
          (3215025545, 128017711, 0), (3215025545, 60908847, 1), (3429351545, 3429351455, 1),
          (3429351545, 3362242591, 0), (3429351545, 3295133727, 1), (3429351545, 3228024863, 1),
          (3429351545, 3160915999, 1), (3429351545, 3093807135, 1), (3429351545, 3026698271, 0),
          (3429351545, 2959589407, 0), (3429351545, 2892480543, 1), (3429351545, 2825371679, 0),
          (3429351545, 2758262815, 1), (3429351545, 2691153951, 0), (3429351545, 2624045087, 1),
          (3429351545, 2556936223, 0), (3429351545, 2489827359, 1), (3429351545, 2422718495, 1),
          (3429351545, 2355609631, 1), (3429351545, 2288500767, 0), (3429351545, 2221391903, 0),
          (3429351545, 2154283039, 0), (3429351545, 2087174175, 1), (3429351545, 2020065311, 1),
          (3429351545, 1952956447, 0), (3429351545, 1885847583, 0), (3429351545, 1818738719, 0),
          (3429351545, 1751629855, 0), (3429351545, 1684520991, 1), (3429351545, 1617412127, 1),
          (3429351545, 1550303263, 0), (3429351545, 1483194399, 1), (3429351545, 1416085535, 0),
          (3429351545, 1348976671, 0), (3429351545, 1281867807, 0), (3429351545, 1214758943, 0),
          (3429351545, 1147650079, 0), (3429351545, 1080541215, 1), (3429351545, 1013432351, 1),
          (3429351545, 946323487, 0), (3429351545, 879214623, 1), (3429351545, 812105759, 1),
          (3429351545, 744996895, 1), (3429351545, 677888031, 1), (3429351545, 610779167, 0),
          (3429351545, 543670303, 1), (3429351545, 476561439, 1), (3429351545, 409452575, 1),
          (3429351545, 342343711, 1), (3429351545, 275234847, 1), (3429351545, 208125983, 0),
          (3429351545, 141017119, 1), (3429351545, 73908255, 1), (3429351545, 6799391, 1),
          (3459969545, 3459969455, 0), (3459969545, 3392860591, 1), (3459969545, 3325751727, 1),
          (3459969545, 3258642863, 1), (3459969545, 3191533999, 0), (3459969545, 3124425135, 0),
          (3459969545, 3057316271, 1), (3459969545, 2990207407, 1), (3459969545, 2923098543, 1),
          (3459969545, 2855989679, 1), (3459969545, 2788880815, 0), (3459969545, 2721771951, 1),
          (3459969545, 2654663087, 0), (3459969545, 2587554223, 1), (3459969545, 2520445359, 1),
          (3459969545, 2453336495, 0), (3459969545, 2386227631, 0), (3459969545, 2319118767, 1),
          (3459969545, 2252009903, 0), (3459969545, 2184901039, 1), (3459969545, 2117792175, 0),
          (3459969545, 2050683311, 0), (3459969545, 1983574447, 1), (3459969545, 1916465583, 0),
          (3459969545, 1849356719, 1), (3459969545, 1782247855, 0), (3459969545, 1715138991, 1),
          (3459969545, 1648030127, 0), (3459969545, 1580921263, 1), (3459969545, 1513812399, 1),
          (3459969545, 1446703535, 0), (3459969545, 1379594671, 0), (3459969545, 1312485807, 1),
          (3459969545, 1245376943, 1), (3459969545, 1178268079, 0), (3459969545, 1111159215, 0),
          (3459969545, 1044050351, 0), (3459969545, 976941487, 0), (3459969545, 909832623, 1),
          (3459969545, 842723759, 0), (3459969545, 775614895, 1), (3459969545, 708506031, 1),
          (3459969545, 641397167, 1), (3459969545, 574288303, 0), (3459969545, 507179439, 0),
          (3459969545, 440070575, 0), (3459969545, 372961711, 1), (3459969545, 305852847, 0),
          (3459969545, 238743983, 1), (3459969545, 171635119, 1), (3459969545, 104526255, 0),
          (3459969545, 37417391, 1), (3827385545, 3245372545, 0), (3827385545, 3178263681, 1),
          (3827385545, 3111154817, 0), (3827385545, 3044045953, 0), (3827385545, 2976937089, 1),
          (3827385545, 2909828225, 0), (3827385545, 2842719361, 0), (3827385545, 2775610497, 1),
          (3827385545, 2708501633, 0), (3827385545, 2641392769, 1), (3827385545, 2574283905, 0),
          (3827385545, 2507175041, 1), (3827385545, 2440066177, 0), (3827385545, 2372957313, 0),
          (3827385545, 2305848449, 0), (3827385545, 2238739585, 0), (3827385545, 2171630721, 1),
          (3827385545, 2104521857, 0), (3827385545, 2037412993, 1), (3827385545, 1970304129, 1),
          (3827385545, 1903195265, 1), (3827385545, 1836086401, 1), (3827385545, 1768977537, 1),
          (3827385545, 1701868673, 0), (3827385545, 1634759809, 1), (3827385545, 1567650945, 1),
          (3827385545, 1500542081, 1), (3827385545, 1433433217, 0), (3827385545, 1366324353, 1),
          (3827385545, 1299215489, 0), (3827385545, 1232106625, 0), (3827385545, 1164997761, 1),
          (3827385545, 1097888897, 1), (3827385545, 1030780033, 0), (3827385545, 963671169, 1),
          (3827385545, 896562305, 1), (3827385545, 829453441, 1), (3827385545, 762344577, 1),
          (3827385545, 695235713, 0), (3827385545, 628126849, 0), (3827385545, 561017985, 1),
          (3827385545, 493909121, 1), (3827385545, 426800257, 0), (3827385545, 359691393, 1),
          (3827385545, 292582529, 0), (3827385545, 225473665, 1), (3827385545, 158364801, 0),
          (3827385545, 91255937, 0), (3827385545, 24147073, 0), (3980475545, 3092282545, 1),
          (3980475545, 3025173681, 1), (3980475545, 2958064817, 1), (3980475545, 2890955953, 0),
          (3980475545, 2823847089, 1), (3980475545, 2756738225, 0), (3980475545, 2689629361, 0),
          (3980475545, 2622520497, 1), (3980475545, 2555411633, 0), (3980475545, 2488302769, 1),
          (3980475545, 2421193905, 1), (3980475545, 2354085041, 1), (3980475545, 2286976177, 0),
          (3980475545, 2219867313, 0), (3980475545, 2152758449, 0), (3980475545, 2085649585, 0),
          (3980475545, 2018540721, 0), (3980475545, 1951431857, 1), (3980475545, 1884322993, 1),
          (3980475545, 1817214129, 0), (3980475545, 1750105265, 0), (3980475545, 1682996401, 1),
          (3980475545, 1615887537, 1), (3980475545, 1548778673, 0), (3980475545, 1481669809, 1),
          (3980475545, 1414560945, 1), (3980475545, 1347452081, 0), (3980475545, 1280343217, 0),
          (3980475545, 1213234353, 0), (3980475545, 1146125489, 1), (3980475545, 1079016625, 0),
          (3980475545, 1011907761, 0), (3980475545, 944798897, 1), (3980475545, 877690033, 1),
          (3980475545, 810581169, 0), (3980475545, 743472305, 0), (3980475545, 676363441, 0),
          (3980475545, 609254577, 0), (3980475545, 542145713, 1), (3980475545, 475036849, 1),
          (3980475545, 407927985, 0), (3980475545, 340819121, 0), (3980475545, 273710257, 0),
          (3980475545, 206601393, 1), (3980475545, 139492529, 1), (3980475545, 72383665, 0),
          (3980475545, 5274801, 0)] : List (ℕ × ℕ × ℕ)) (by
          iterate 292
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (135545 + 30618000*96)
          [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*105)
          [0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*112)
          [1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*113)
          [0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*125)
          [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*130)
          [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part23_2 :
        ∀ j ∈ ([134, 147, 151, 159, 175, 179, 184, 196, 201, 205, 214, 229] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 23 := by
        rw [pow_add]
        exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify23 := with_table 35 23 67108864 49308808782358125 23 3536379000
        ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period23 hf
        ([(4102947545, 2969810545, 0), (4102947545, 2902701681, 0), (4102947545, 2835592817, 0),
          (4102947545, 2768483953, 0), (4102947545, 2701375089, 0), (4102947545, 2634266225, 1),
          (4102947545, 2567157361, 0), (4102947545, 2500048497, 1), (4102947545, 2432939633, 0),
          (4102947545, 2365830769, 1), (4102947545, 2298721905, 0), (4102947545, 2231613041, 1),
          (4102947545, 2164504177, 1), (4102947545, 2097395313, 0), (4102947545, 2030286449, 0),
          (4102947545, 1963177585, 0), (4102947545, 1896068721, 1), (4102947545, 1828959857, 1),
          (4102947545, 1761850993, 1), (4102947545, 1694742129, 1), (4102947545, 1627633265, 0),
          (4102947545, 1560524401, 0), (4102947545, 1493415537, 1), (4102947545, 1426306673, 1),
          (4102947545, 1359197809, 0), (4102947545, 1292088945, 0), (4102947545, 1224980081, 1),
          (4102947545, 1157871217, 1), (4102947545, 1090762353, 1), (4102947545, 1023653489, 1),
          (4102947545, 956544625, 1), (4102947545, 889435761, 1), (4102947545, 822326897, 0),
          (4102947545, 755218033, 1), (4102947545, 688109169, 0), (4102947545, 621000305, 1),
          (4102947545, 553891441, 0), (4102947545, 486782577, 0), (4102947545, 419673713, 0),
          (4102947545, 352564849, 0), (4102947545, 285455985, 0), (4102947545, 218347121, 1),
          (4102947545, 151238257, 1), (4102947545, 84129393, 1), (4102947545, 17020529, 1),
          (4500981545, 2571776545, 1), (4500981545, 2504667681, 0), (4500981545, 2437558817, 1),
          (4500981545, 2370449953, 0), (4500981545, 2303341089, 0), (4500981545, 2236232225, 0),
          (4500981545, 2169123361, 1), (4500981545, 2102014497, 0), (4500981545, 2034905633, 0),
          (4500981545, 1967796769, 0), (4500981545, 1900687905, 0), (4500981545, 1833579041, 1),
          (4500981545, 1766470177, 0), (4500981545, 1699361313, 0), (4500981545, 1632252449, 0),
          (4500981545, 1565143585, 1), (4500981545, 1498034721, 1), (4500981545, 1430925857, 0),
          (4500981545, 1363816993, 1), (4500981545, 1296708129, 1), (4500981545, 1229599265, 1),
          (4500981545, 1162490401, 0), (4500981545, 1095381537, 1), (4500981545, 1028272673, 1),
          (4500981545, 961163809, 0), (4500981545, 894054945, 1), (4500981545, 826946081, 1),
          (4500981545, 759837217, 0), (4500981545, 692728353, 1), (4500981545, 625619489, 0),
          (4500981545, 558510625, 0), (4500981545, 491401761, 0), (4500981545, 424292897, 0),
          (4500981545, 357184033, 0), (4500981545, 290075169, 0), (4500981545, 222966305, 0),
          (4500981545, 155857441, 0), (4500981545, 88748577, 0), (4500981545, 21639713, 0),
          (4623453545, 2449304545, 1), (4623453545, 2382195681, 0), (4623453545, 2315086817, 1),
          (4623453545, 2247977953, 1), (4623453545, 2180869089, 0), (4623453545, 2113760225, 0),
          (4623453545, 2046651361, 1), (4623453545, 1979542497, 0), (4623453545, 1912433633, 0),
          (4623453545, 1845324769, 1), (4623453545, 1778215905, 1), (4623453545, 1711107041, 0),
          (4623453545, 1643998177, 1), (4623453545, 1576889313, 1), (4623453545, 1509780449, 1),
          (4623453545, 1442671585, 1), (4623453545, 1375562721, 1), (4623453545, 1308453857, 1),
          (4623453545, 1241344993, 0), (4623453545, 1174236129, 1), (4623453545, 1107127265, 0),
          (4623453545, 1040018401, 1), (4623453545, 972909537, 0), (4623453545, 905800673, 0),
          (4623453545, 838691809, 0), (4623453545, 771582945, 1), (4623453545, 704474081, 1),
          (4623453545, 637365217, 0), (4623453545, 570256353, 1), (4623453545, 503147489, 0),
          (4623453545, 436038625, 0), (4623453545, 368929761, 0), (4623453545, 301820897, 1),
          (4623453545, 234712033, 0), (4623453545, 167603169, 0), (4623453545, 100494305, 1),
          (4623453545, 33385441, 0), (4868397545, 2204360545, 1), (4868397545, 2137251681, 0),
          (4868397545, 2070142817, 1), (4868397545, 2003033953, 0), (4868397545, 1935925089, 1),
          (4868397545, 1868816225, 0), (4868397545, 1801707361, 1), (4868397545, 1734598497, 0),
          (4868397545, 1667489633, 0), (4868397545, 1600380769, 0), (4868397545, 1533271905, 0),
          (4868397545, 1466163041, 1), (4868397545, 1399054177, 1), (4868397545, 1331945313, 1),
          (4868397545, 1264836449, 0), (4868397545, 1197727585, 1), (4868397545, 1130618721, 0),
          (4868397545, 1063509857, 1), (4868397545, 996400993, 0), (4868397545, 929292129, 1),
          (4868397545, 862183265, 0), (4868397545, 795074401, 1), (4868397545, 727965537, 1),
          (4868397545, 660856673, 0), (4868397545, 593747809, 1), (4868397545, 526638945, 0),
          (4868397545, 459530081, 0), (4868397545, 392421217, 1), (4868397545, 325312353, 0),
          (4868397545, 258203489, 0), (4868397545, 191094625, 1), (4868397545, 123985761, 1),
          (4868397545, 56876897, 0), (5358285545, 1714472545, 0), (5358285545, 1647363681, 0),
          (5358285545, 1580254817, 1), (5358285545, 1513145953, 1), (5358285545, 1446037089, 0),
          (5358285545, 1378928225, 1), (5358285545, 1311819361, 0), (5358285545, 1244710497, 1),
          (5358285545, 1177601633, 1), (5358285545, 1110492769, 0), (5358285545, 1043383905, 0),
          (5358285545, 976275041, 0), (5358285545, 909166177, 0), (5358285545, 842057313, 0),
          (5358285545, 774948449, 0), (5358285545, 707839585, 0), (5358285545, 640730721, 1),
          (5358285545, 573621857, 0), (5358285545, 506512993, 0), (5358285545, 439404129, 0),
          (5358285545, 372295265, 1), (5358285545, 305186401, 1), (5358285545, 238077537, 1),
          (5358285545, 170968673, 0), (5358285545, 103859809, 1), (5358285545, 36750945, 1),
          (5480757545, 1592000545, 0), (5480757545, 1524891681, 0), (5480757545, 1457782817, 0),
          (5480757545, 1390673953, 1), (5480757545, 1323565089, 1), (5480757545, 1256456225, 1),
          (5480757545, 1189347361, 1), (5480757545, 1122238497, 0), (5480757545, 1055129633, 0),
          (5480757545, 988020769, 1), (5480757545, 920911905, 0), (5480757545, 853803041, 1),
          (5480757545, 786694177, 0), (5480757545, 719585313, 0), (5480757545, 652476449, 0),
          (5480757545, 585367585, 1), (5480757545, 518258721, 1), (5480757545, 451149857, 0),
          (5480757545, 384040993, 0), (5480757545, 316932129, 1), (5480757545, 249823265, 0),
          (5480757545, 182714401, 0), (5480757545, 115605537, 0), (5480757545, 48496673, 0),
          (5633847545, 1438910545, 0), (5633847545, 1371801681, 1), (5633847545, 1304692817, 1),
          (5633847545, 1237583953, 1), (5633847545, 1170475089, 0), (5633847545, 1103366225, 0),
          (5633847545, 1036257361, 1), (5633847545, 969148497, 0), (5633847545, 902039633, 0),
          (5633847545, 834930769, 1), (5633847545, 767821905, 0), (5633847545, 700713041, 0),
          (5633847545, 633604177, 0), (5633847545, 566495313, 1), (5633847545, 499386449, 1),
          (5633847545, 432277585, 0), (5633847545, 365168721, 0), (5633847545, 298059857, 0),
          (5633847545, 230950993, 1), (5633847545, 163842129, 1), (5633847545, 96733265, 0),
          (5633847545, 29624401, 0), (6001263545, 1071494545, 1), (6001263545, 1004385681, 1),
          (6001263545, 937276817, 0), (6001263545, 870167953, 0), (6001263545, 803059089, 0),
          (6001263545, 735950225, 1), (6001263545, 668841361, 1), (6001263545, 601732497, 1),
          (6001263545, 534623633, 1), (6001263545, 467514769, 1), (6001263545, 400405905, 0),
          (6001263545, 333297041, 0), (6001263545, 266188177, 1), (6001263545, 199079313, 0),
          (6001263545, 131970449, 1), (6001263545, 64861585, 0), (6154353545, 918404545, 0),
          (6154353545, 851295681, 0), (6154353545, 784186817, 1), (6154353545, 717077953, 0),
          (6154353545, 649969089, 1), (6154353545, 582860225, 0), (6154353545, 515751361, 0),
          (6154353545, 448642497, 1), (6154353545, 381533633, 0), (6154353545, 314424769, 0),
          (6154353545, 247315905, 0), (6154353545, 180207041, 0), (6154353545, 113098177, 1),
          (6154353545, 45989313, 0), (6276825545, 795932545, 0), (6276825545, 728823681, 1),
          (6276825545, 661714817, 1), (6276825545, 594605953, 1), (6276825545, 527497089, 1),
          (6276825545, 460388225, 1), (6276825545, 393279361, 1), (6276825545, 326170497, 1),
          (6276825545, 259061633, 1), (6276825545, 191952769, 0), (6276825545, 124843905, 1),
          (6276825545, 57735041, 0), (6552387545, 520370545, 0), (6552387545, 453261681, 1),
          (6552387545, 386152817, 1), (6552387545, 319043953, 1), (6552387545, 251935089, 0),
          (6552387545, 184826225, 1), (6552387545, 117717361, 1), (6552387545, 50608497, 0),
          (7011657545, 61100545, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 277
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify23 (135545 + 30618000*134)
          [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*147)
          [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*151)
          [1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*159)
          [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*175)
          [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*179)
          [0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*184)
          [0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*196)
          [1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*201)
          [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*205)
          [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*214)
          [0, 1, 1, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify23 (135545 + 30618000*229)
          [1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part23_0 33 (by decide)
    · exact part23_0 53 (by decide)
    · exact part23_0 54 (by decide)
    · exact part23_0 63 (by decide)
    · exact part23_0 67 (by decide)
    · exact part23_0 70 (by decide)
    · exact part23_0 79 (by decide)
    · exact part23_0 80 (by decide)
    · exact part23_0 82 (by decide)
    · exact part23_0 88 (by decide)
    · exact part23_1 96 (by decide)
    · exact part23_1 105 (by decide)
    · exact part23_1 112 (by decide)
    · exact part23_1 113 (by decide)
    · exact part23_1 125 (by decide)
    · exact part23_1 130 (by decide)
    · exact part23_2 134 (by decide)
    · exact part23_2 147 (by decide)
    · exact part23_2 151 (by decide)
    · exact part23_2 159 (by decide)
    · exact part23_2 175 (by decide)
    · exact part23_2 179 (by decide)
    · exact part23_2 184 (by decide)
    · exact part23_2 196 (by decide)
    · exact part23_2 201 (by decide)
    · exact part23_2 205 (by decide)
    · exact part23_2 214 (by decide)
    · exact part23_2 229 (by decide)
  · have part24_0 :
        ∀ j ∈ ([12, 20, 40, 58, 92, 100, 101, 109, 133] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(367551545, 367551455, 0), (367551545, 300442591, 1), (367551545, 233333727, 1), (367551545,
          166224863, 0), (367551545, 99115999, 0), (367551545, 32007135, 0), (612495545,
          612495455, 1), (612495545, 545386591, 1), (612495545, 478277727, 1), (612495545,
          411168863, 0), (612495545, 344059999, 0), (612495545, 276951135, 0), (612495545,
          209842271, 0), (612495545, 142733407, 1), (612495545, 75624543, 1), (612495545,
          8515679, 0), (1224855545, 1224855455, 0), (1224855545, 1157746591, 1), (1224855545,
          1090637727, 0), (1224855545, 1023528863, 1), (1224855545, 956419999, 0), (1224855545,
          889311135, 0), (1224855545, 822202271, 0), (1224855545, 755093407, 0), (1224855545,
          687984543, 1), (1224855545, 620875679, 0), (1224855545, 553766815, 1), (1224855545,
          486657951, 1), (1224855545, 419549087, 1), (1224855545, 352440223, 1), (1224855545,
          285331359, 0), (1224855545, 218222495, 1), (1224855545, 151113631, 0), (1224855545,
          84004767, 0), (1224855545, 16895903, 0), (1775979545, 1775979455, 1), (1775979545,
          1708870591, 1), (1775979545, 1641761727, 0), (1775979545, 1574652863, 1), (1775979545,
          1507543999, 1), (1775979545, 1440435135, 0), (1775979545, 1373326271, 1), (1775979545,
          1306217407, 0), (1775979545, 1239108543, 0), (1775979545, 1171999679, 0), (1775979545,
          1104890815, 0), (1775979545, 1037781951, 0), (1775979545, 970673087, 0), (1775979545,
          903564223, 1), (1775979545, 836455359, 1), (1775979545, 769346495, 1), (1775979545,
          702237631, 1), (1775979545, 635128767, 0), (1775979545, 568019903, 1), (1775979545,
          500911039, 1), (1775979545, 433802175, 1), (1775979545, 366693311, 1), (1775979545,
          299584447, 1), (1775979545, 232475583, 0), (1775979545, 165366719, 0), (1775979545,
          98257855, 1), (1775979545, 31148991, 0), (2816991545, 2816991455, 0), (2816991545,
          2749882591, 1), (2816991545, 2682773727, 0), (2816991545, 2615664863, 1), (2816991545,
          2548555999, 1), (2816991545, 2481447135, 1), (2816991545, 2414338271, 1), (2816991545,
          2347229407, 1), (2816991545, 2280120543, 1), (2816991545, 2213011679, 1), (2816991545,
          2145902815, 1), (2816991545, 2078793951, 1), (2816991545, 2011685087, 1), (2816991545,
          1944576223, 0), (2816991545, 1877467359, 0), (2816991545, 1810358495, 0), (2816991545,
          1743249631, 0), (2816991545, 1676140767, 1), (2816991545, 1609031903, 0), (2816991545,
          1541923039, 1), (2816991545, 1474814175, 0), (2816991545, 1407705311, 0), (2816991545,
          1340596447, 0), (2816991545, 1273487583, 1), (2816991545, 1206378719, 1), (2816991545,
          1139269855, 1), (2816991545, 1072160991, 1), (2816991545, 1005052127, 0), (2816991545,
          937943263, 0), (2816991545, 870834399, 1), (2816991545, 803725535, 0), (2816991545,
          736616671, 1), (2816991545, 669507807, 1), (2816991545, 602398943, 1), (2816991545,
          535290079, 0), (2816991545, 468181215, 1), (2816991545, 401072351, 0), (2816991545,
          333963487, 1), (2816991545, 266854623, 1), (2816991545, 199745759, 0), (2816991545,
          132636895, 0), (2816991545, 65528031, 0), (3061935545, 3061935455, 1), (3061935545,
          2994826591, 1), (3061935545, 2927717727, 0), (3061935545, 2860608863, 1), (3061935545,
          2793499999, 0), (3061935545, 2726391135, 1), (3061935545, 2659282271, 0), (3061935545,
          2592173407, 1), (3061935545, 2525064543, 0), (3061935545, 2457955679, 0), (3061935545,
          2390846815, 1), (3061935545, 2323737951, 1), (3061935545, 2256629087, 1), (3061935545,
          2189520223, 1), (3061935545, 2122411359, 1), (3061935545, 2055302495, 1), (3061935545,
          1988193631, 0), (3061935545, 1921084767, 0), (3061935545, 1853975903, 0), (3061935545,
          1786867039, 1), (3061935545, 1719758175, 0), (3061935545, 1652649311, 1), (3061935545,
          1585540447, 1), (3061935545, 1518431583, 1), (3061935545, 1451322719, 0), (3061935545,
          1384213855, 1), (3061935545, 1317104991, 1), (3061935545, 1249996127, 1), (3061935545,
          1182887263, 0), (3061935545, 1115778399, 1), (3061935545, 1048669535, 0), (3061935545,
          981560671, 1), (3061935545, 914451807, 1), (3061935545, 847342943, 0), (3061935545,
          780234079, 1), (3061935545, 713125215, 0), (3061935545, 646016351, 1), (3061935545,
          578907487, 0), (3061935545, 511798623, 0), (3061935545, 444689759, 0), (3061935545,
          377580895, 0), (3061935545, 310472031, 1), (3061935545, 243363167, 1), (3061935545,
          176254303, 1), (3061935545, 109145439, 1), (3061935545, 42036575, 1), (3092553545,
          3092553455, 1), (3092553545, 3025444591, 1), (3092553545, 2958335727, 0), (3092553545,
          2891226863, 0), (3092553545, 2824117999, 0), (3092553545, 2757009135, 0), (3092553545,
          2689900271, 0), (3092553545, 2622791407, 1), (3092553545, 2555682543, 0), (3092553545,
          2488573679, 0), (3092553545, 2421464815, 0), (3092553545, 2354355951, 1), (3092553545,
          2287247087, 1), (3092553545, 2220138223, 0), (3092553545, 2153029359, 1), (3092553545,
          2085920495, 1), (3092553545, 2018811631, 1), (3092553545, 1951702767, 0), (3092553545,
          1884593903, 1), (3092553545, 1817485039, 0), (3092553545, 1750376175, 0), (3092553545,
          1683267311, 1), (3092553545, 1616158447, 0), (3092553545, 1549049583, 1), (3092553545,
          1481940719, 1), (3092553545, 1414831855, 0), (3092553545, 1347722991, 1), (3092553545,
          1280614127, 1), (3092553545, 1213505263, 1), (3092553545, 1146396399, 1), (3092553545,
          1079287535, 1), (3092553545, 1012178671, 1), (3092553545, 945069807, 0), (3092553545,
          877960943, 0), (3092553545, 810852079, 1), (3092553545, 743743215, 0), (3092553545,
          676634351, 0), (3092553545, 609525487, 1), (3092553545, 542416623, 0), (3092553545,
          475307759, 1), (3092553545, 408198895, 0), (3092553545, 341090031, 1), (3092553545,
          273981167, 0), (3092553545, 206872303, 0), (3092553545, 139763439, 1), (3092553545,
          72654575, 1), (3092553545, 5545711, 0), (3337497545, 3337497455, 1), (3337497545,
          3270388591, 0), (3337497545, 3203279727, 1), (3337497545, 3136170863, 0), (3337497545,
          3069061999, 0), (3337497545, 3001953135, 0), (3337497545, 2934844271, 0), (3337497545,
          2867735407, 1), (3337497545, 2800626543, 0), (3337497545, 2733517679, 0), (3337497545,
          2666408815, 1), (3337497545, 2599299951, 1), (3337497545, 2532191087, 0), (3337497545,
          2465082223, 1), (3337497545, 2397973359, 0), (3337497545, 2330864495, 0), (3337497545,
          2263755631, 1), (3337497545, 2196646767, 0), (3337497545, 2129537903, 1), (3337497545,
          2062429039, 0), (3337497545, 1995320175, 0), (3337497545, 1928211311, 1), (3337497545,
          1861102447, 0), (3337497545, 1793993583, 0), (3337497545, 1726884719, 0), (3337497545,
          1659775855, 0), (3337497545, 1592666991, 0), (3337497545, 1525558127, 0), (3337497545,
          1458449263, 1), (3337497545, 1391340399, 0), (3337497545, 1324231535, 1), (3337497545,
          1257122671, 0), (3337497545, 1190013807, 1), (3337497545, 1122904943, 1), (3337497545,
          1055796079, 1), (3337497545, 988687215, 0), (3337497545, 921578351, 1), (3337497545,
          854469487, 1), (3337497545, 787360623, 0), (3337497545, 720251759, 0), (3337497545,
          653142895, 1), (3337497545, 586034031, 0), (3337497545, 518925167, 1), (3337497545,
          451816303, 1), (3337497545, 384707439, 0), (3337497545, 317598575, 0), (3337497545,
          250489711, 0), (3337497545, 183380847, 1), (3337497545, 116271983, 0), (3337497545,
          49163119, 0), (4072329545, 4072329455, 0), (4072329545, 4005220591, 1), (4072329545,
          3938111727, 0), (4072329545, 3871002863, 0), (4072329545, 3803893999, 1), (4072329545,
          3736785135, 0), (4072329545, 3669676271, 1), (4072329545, 3602567407, 1), (4072329545,
          3535458543, 1), (4072329545, 3468349679, 1), (4072329545, 3401240815, 1), (4072329545,
          3334131951, 1), (4072329545, 3267023087, 0), (4072329545, 3199914223, 1), (4072329545,
          3132805359, 0), (4072329545, 3065696495, 1), (4072329545, 2998587631, 1), (4072329545,
          2931478767, 0), (4072329545, 2864369903, 0), (4072329545, 2797261039, 1), (4072329545,
          2730152175, 1), (4072329545, 2663043311, 1), (4072329545, 2595934447, 0), (4072329545,
          2528825583, 1), (4072329545, 2461716719, 1), (4072329545, 2394607855, 1), (4072329545,
          2327498991, 0), (4072329545, 2260390127, 1), (4072329545, 2193281263, 0), (4072329545,
          2126172399, 0), (4072329545, 2059063535, 1), (4072329545, 1991954671, 0), (4072329545,
          1924845807, 0), (4072329545, 1857736943, 0), (4072329545, 1790628079, 1), (4072329545,
          1723519215, 1), (4072329545, 1656410351, 0), (4072329545, 1589301487, 1), (4072329545,
          1522192623, 1), (4072329545, 1455083759, 1), (4072329545, 1387974895, 1), (4072329545,
          1320866031, 0), (4072329545, 1253757167, 1), (4072329545, 1186648303, 1), (4072329545,
          1119539439, 1), (4072329545, 1052430575, 0), (4072329545, 985321711, 0), (4072329545,
          918212847, 0), (4072329545, 851103983, 0), (4072329545, 783995119, 1), (4072329545,
          716886255, 1), (4072329545, 649777391, 1), (4072329545, 582668527, 1), (4072329545,
          515559663, 1), (4072329545, 448450799, 0), (4072329545, 381341935, 1), (4072329545,
          314233071, 0), (4072329545, 247124207, 0), (4072329545, 180015343, 0), (4072329545,
          112906479, 1), (4072329545, 45797615, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 308
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify24 (135545 + 30618000*12)
          [0, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*20)
          [1, 1, 1, 0, 0, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*40)
          [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*58)
          [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*92)
          [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*100)
          [1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*101)
          [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*109)
          [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*133)
          [0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part24_1 :
        ∀ j ∈ ([142, 155, 158, 562] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(4347891545, 4347891455, 0), (4347891545, 4280782591, 0), (4347891545, 4213673727, 1),
          (4347891545, 4146564863, 0), (4347891545, 4079455999, 0), (4347891545, 4012347135, 0),
          (4347891545, 3945238271, 0), (4347891545, 3878129407, 1), (4347891545, 3811020543, 0),
          (4347891545, 3743911679, 0), (4347891545, 3676802815, 0), (4347891545, 3609693951, 1),
          (4347891545, 3542585087, 1), (4347891545, 3475476223, 0), (4347891545, 3408367359, 1),
          (4347891545, 3341258495, 0), (4347891545, 3274149631, 0), (4347891545, 3207040767, 0),
          (4347891545, 3139931903, 1), (4347891545, 3072823039, 1), (4347891545, 3005714175, 1),
          (4347891545, 2938605311, 0), (4347891545, 2871496447, 0), (4347891545, 2804387583, 0),
          (4347891545, 2737278719, 0), (4347891545, 2670169855, 1), (4347891545, 2603060991, 1),
          (4347891545, 2535952127, 1), (4347891545, 2468843263, 1), (4347891545, 2401734399, 1),
          (4347891545, 2334625535, 0), (4347891545, 2267516671, 1), (4347891545, 2200407807, 0),
          (4347891545, 2133298943, 1), (4347891545, 2066190079, 0), (4347891545, 1999081215, 1),
          (4347891545, 1931972351, 1), (4347891545, 1864863487, 0), (4347891545, 1797754623, 1),
          (4347891545, 1730645759, 1), (4347891545, 1663536895, 1), (4347891545, 1596428031, 1),
          (4347891545, 1529319167, 1), (4347891545, 1462210303, 1), (4347891545, 1395101439, 1),
          (4347891545, 1327992575, 0), (4347891545, 1260883711, 0), (4347891545, 1193774847, 1),
          (4347891545, 1126665983, 0), (4347891545, 1059557119, 1), (4347891545, 992448255, 0),
          (4347891545, 925339391, 1), (4347891545, 858230527, 1), (4347891545, 791121663, 1),
          (4347891545, 724012799, 0), (4347891545, 656903935, 1), (4347891545, 589795071, 1),
          (4347891545, 522686207, 0), (4347891545, 455577343, 1), (4347891545, 388468479, 0),
          (4347891545, 321359615, 1), (4347891545, 254250751, 0), (4347891545, 187141887, 0),
          (4347891545, 120033023, 1), (4347891545, 52924159, 1), (4745925545, 4745925455, 1),
          (4745925545, 4678816591, 1), (4745925545, 4611707727, 0), (4745925545, 4544598863, 1),
          (4745925545, 4477489999, 1), (4745925545, 4410381135, 0), (4745925545, 4343272271, 0),
          (4745925545, 4276163407, 1), (4745925545, 4209054543, 0), (4745925545, 4141945679, 0),
          (4745925545, 4074836815, 1), (4745925545, 4007727951, 1), (4745925545, 3940619087, 0),
          (4745925545, 3873510223, 0), (4745925545, 3806401359, 0), (4745925545, 3739292495, 0),
          (4745925545, 3672183631, 0), (4745925545, 3605074767, 1), (4745925545, 3537965903, 1),
          (4745925545, 3470857039, 1), (4745925545, 3403748175, 1), (4745925545, 3336639311, 1),
          (4745925545, 3269530447, 1), (4745925545, 3202421583, 1), (4745925545, 3135312719, 1),
          (4745925545, 3068203855, 0), (4745925545, 3001094991, 1), (4745925545, 2933986127, 1),
          (4745925545, 2866877263, 0), (4745925545, 2799768399, 0), (4745925545, 2732659535, 0),
          (4745925545, 2665550671, 0), (4745925545, 2598441807, 1), (4745925545, 2531332943, 1),
          (4745925545, 2464224079, 0), (4745925545, 2397115215, 0), (4745925545, 2330006351, 0),
          (4745925545, 2262897487, 0), (4745925545, 2195788623, 0), (4745925545, 2128679759, 0),
          (4745925545, 2061570895, 0), (4745925545, 1994462031, 0), (4745925545, 1927353167, 0),
          (4745925545, 1860244303, 1), (4745925545, 1793135439, 0), (4745925545, 1726026575, 1),
          (4745925545, 1658917711, 1), (4745925545, 1591808847, 1), (4745925545, 1524699983, 0),
          (4745925545, 1457591119, 0), (4745925545, 1390482255, 1), (4745925545, 1323373391, 1),
          (4745925545, 1256264527, 1), (4745925545, 1189155663, 0), (4745925545, 1122046799, 1),
          (4745925545, 1054937935, 0), (4745925545, 987829071, 1), (4745925545, 920720207, 0),
          (4745925545, 853611343, 0), (4745925545, 786502479, 1), (4745925545, 719393615, 1),
          (4745925545, 652284751, 1), (4745925545, 585175887, 0), (4745925545, 518067023, 0),
          (4745925545, 450958159, 1), (4745925545, 383849295, 1), (4745925545, 316740431, 1),
          (4745925545, 249631567, 0), (4745925545, 182522703, 0), (4745925545, 115413839, 0),
          (4745925545, 48304975, 0), (4837779545, 4837779455, 1), (4837779545, 4770670591, 0),
          (4837779545, 4703561727, 0), (4837779545, 4636452863, 1), (4837779545, 4569343999, 1),
          (4837779545, 4502235135, 1), (4837779545, 4435126271, 0), (4837779545, 4368017407, 0),
          (4837779545, 4300908543, 1), (4837779545, 4233799679, 0), (4837779545, 4166690815, 1),
          (4837779545, 4099581951, 1), (4837779545, 4032473087, 0), (4837779545, 3965364223, 1),
          (4837779545, 3898255359, 0), (4837779545, 3831146495, 0), (4837779545, 3764037631, 0),
          (4837779545, 3696928767, 1), (4837779545, 3629819903, 0), (4837779545, 3562711039, 1),
          (4837779545, 3495602175, 0), (4837779545, 3428493311, 0), (4837779545, 3361384447, 1),
          (4837779545, 3294275583, 1), (4837779545, 3227166719, 0), (4837779545, 3160057855, 0),
          (4837779545, 3092948991, 0), (4837779545, 3025840127, 0), (4837779545, 2958731263, 0),
          (4837779545, 2891622399, 0), (4837779545, 2824513535, 1), (4837779545, 2757404671, 0),
          (4837779545, 2690295807, 0), (4837779545, 2623186943, 0), (4837779545, 2556078079, 0),
          (4837779545, 2488969215, 1), (4837779545, 2421860351, 0), (4837779545, 2354751487, 0),
          (4837779545, 2287642623, 1), (4837779545, 2220533759, 1), (4837779545, 2153424895, 1),
          (4837779545, 2086316031, 0), (4837779545, 2019207167, 1), (4837779545, 1952098303, 1),
          (4837779545, 1884989439, 0), (4837779545, 1817880575, 1), (4837779545, 1750771711, 0),
          (4837779545, 1683662847, 0), (4837779545, 1616553983, 0), (4837779545, 1549445119, 0),
          (4837779545, 1482336255, 1), (4837779545, 1415227391, 0), (4837779545, 1348118527, 0),
          (4837779545, 1281009663, 1), (4837779545, 1213900799, 1), (4837779545, 1146791935, 0),
          (4837779545, 1079683071, 0), (4837779545, 1012574207, 1), (4837779545, 945465343, 1),
          (4837779545, 878356479, 0), (4837779545, 811247615, 0), (4837779545, 744138751, 0),
          (4837779545, 677029887, 1), (4837779545, 609921023, 1), (4837779545, 542812159, 1),
          (4837779545, 475703295, 1), (4837779545, 408594431, 1), (4837779545, 341485567, 0),
          (4837779545, 274376703, 1), (4837779545, 207267839, 1), (4837779545, 140158975, 1),
          (4837779545, 73050111, 1), (4837779545, 5941247, 1), (17207451545, 4010822545, 0),
          (17207451545, 3943713681, 1), (17207451545, 3876604817, 1), (17207451545, 3809495953,
          0), (17207451545, 3742387089, 0), (17207451545, 3675278225, 1), (17207451545,
          3608169361, 1), (17207451545, 3541060497, 0), (17207451545, 3473951633, 1),
          (17207451545, 3406842769, 0), (17207451545, 3339733905, 0), (17207451545, 3272625041,
          1), (17207451545, 3205516177, 0), (17207451545, 3138407313, 1), (17207451545,
          3071298449, 1), (17207451545, 3004189585, 0), (17207451545, 2937080721, 0),
          (17207451545, 2869971857, 1), (17207451545, 2802862993, 0), (17207451545, 2735754129,
          0), (17207451545, 2668645265, 1), (17207451545, 2601536401, 0), (17207451545,
          2534427537, 0), (17207451545, 2467318673, 0), (17207451545, 2400209809, 1),
          (17207451545, 2333100945, 0), (17207451545, 2265992081, 0), (17207451545, 2198883217,
          1), (17207451545, 2131774353, 1), (17207451545, 2064665489, 0), (17207451545,
          1997556625, 0), (17207451545, 1930447761, 1), (17207451545, 1863338897, 1),
          (17207451545, 1796230033, 0), (17207451545, 1729121169, 0), (17207451545, 1662012305,
          1), (17207451545, 1594903441, 0), (17207451545, 1527794577, 1), (17207451545,
          1460685713, 0), (17207451545, 1393576849, 0), (17207451545, 1326467985, 1),
          (17207451545, 1259359121, 1), (17207451545, 1192250257, 0), (17207451545, 1125141393,
          0), (17207451545, 1058032529, 1), (17207451545, 990923665, 1), (17207451545, 923814801,
          1), (17207451545, 856705937, 1), (17207451545, 789597073, 1), (17207451545, 722488209,
          0), (17207451545, 655379345, 0), (17207451545, 588270481, 0), (17207451545, 521161617,
          1), (17207451545, 454052753, 1), (17207451545, 386943889, 0), (17207451545, 319835025,
          0), (17207451545, 252726161, 1), (17207451545, 185617297, 1), (17207451545, 118508433,
          0), (17207451545, 51399569, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 269
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · refine certify24 (135545 + 30618000*142)
          [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*155)
          [1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*158)
          [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*562)
          [0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    have part24_2 :
        ∀ j ∈ ([563, 588, 604, 617, 659, 668, 672] : List ℕ),
          (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
      have hf (w : ℕ) :
          ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
            (2 ^ (w + 90)).descFactorial 24 := by
        rw [pow_add]
        exact falling24 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
      have certify24 := with_table 35 23 67108864 147926426347074375 24 10609137000
        ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))
        (by decide) (by decide) period24 hf
        ([(17238069545, 3980204545, 1), (17238069545, 3913095681, 0), (17238069545, 3845986817, 1),
          (17238069545, 3778877953, 0), (17238069545, 3711769089, 1), (17238069545, 3644660225,
          1), (17238069545, 3577551361, 1), (17238069545, 3510442497, 0), (17238069545,
          3443333633, 0), (17238069545, 3376224769, 0), (17238069545, 3309115905, 1),
          (17238069545, 3242007041, 1), (17238069545, 3174898177, 1), (17238069545, 3107789313,
          1), (17238069545, 3040680449, 1), (17238069545, 2973571585, 1), (17238069545,
          2906462721, 0), (17238069545, 2839353857, 0), (17238069545, 2772244993, 0),
          (17238069545, 2705136129, 1), (17238069545, 2638027265, 1), (17238069545, 2570918401,
          0), (17238069545, 2503809537, 0), (17238069545, 2436700673, 0), (17238069545,
          2369591809, 0), (17238069545, 2302482945, 0), (17238069545, 2235374081, 0),
          (17238069545, 2168265217, 0), (17238069545, 2101156353, 0), (17238069545, 2034047489,
          1), (17238069545, 1966938625, 0), (17238069545, 1899829761, 0), (17238069545,
          1832720897, 0), (17238069545, 1765612033, 0), (17238069545, 1698503169, 0),
          (17238069545, 1631394305, 1), (17238069545, 1564285441, 1), (17238069545, 1497176577,
          0), (17238069545, 1430067713, 0), (17238069545, 1362958849, 0), (17238069545,
          1295849985, 1), (17238069545, 1228741121, 1), (17238069545, 1161632257, 0),
          (17238069545, 1094523393, 1), (17238069545, 1027414529, 0), (17238069545, 960305665,
          0), (17238069545, 893196801, 0), (17238069545, 826087937, 1), (17238069545, 758979073,
          1), (17238069545, 691870209, 1), (17238069545, 624761345, 1), (17238069545, 557652481,
          1), (17238069545, 490543617, 1), (17238069545, 423434753, 1), (17238069545, 356325889,
          0), (17238069545, 289217025, 1), (17238069545, 222108161, 0), (17238069545, 154999297,
          0), (17238069545, 87890433, 1), (17238069545, 20781569, 0), (18003519545, 3214754545,
          0), (18003519545, 3147645681, 1), (18003519545, 3080536817, 0), (18003519545,
          3013427953, 1), (18003519545, 2946319089, 1), (18003519545, 2879210225, 0),
          (18003519545, 2812101361, 1), (18003519545, 2744992497, 0), (18003519545, 2677883633,
          1), (18003519545, 2610774769, 0), (18003519545, 2543665905, 1), (18003519545,
          2476557041, 1), (18003519545, 2409448177, 1), (18003519545, 2342339313, 1),
          (18003519545, 2275230449, 1), (18003519545, 2208121585, 0), (18003519545, 2141012721,
          0), (18003519545, 2073903857, 0), (18003519545, 2006794993, 1), (18003519545,
          1939686129, 0), (18003519545, 1872577265, 0), (18003519545, 1805468401, 0),
          (18003519545, 1738359537, 0), (18003519545, 1671250673, 1), (18003519545, 1604141809,
          1), (18003519545, 1537032945, 1), (18003519545, 1469924081, 1), (18003519545,
          1402815217, 1), (18003519545, 1335706353, 1), (18003519545, 1268597489, 1),
          (18003519545, 1201488625, 0), (18003519545, 1134379761, 0), (18003519545, 1067270897,
          0), (18003519545, 1000162033, 0), (18003519545, 933053169, 1), (18003519545, 865944305,
          1), (18003519545, 798835441, 1), (18003519545, 731726577, 0), (18003519545, 664617713,
          0), (18003519545, 597508849, 0), (18003519545, 530399985, 0), (18003519545, 463291121,
          0), (18003519545, 396182257, 1), (18003519545, 329073393, 1), (18003519545, 261964529,
          1), (18003519545, 194855665, 1), (18003519545, 127746801, 1), (18003519545, 60637937,
          0), (18493407545, 2724866545, 1), (18493407545, 2657757681, 0), (18493407545,
          2590648817, 0), (18493407545, 2523539953, 0), (18493407545, 2456431089, 1),
          (18493407545, 2389322225, 1), (18493407545, 2322213361, 0), (18493407545, 2255104497,
          1), (18493407545, 2187995633, 0), (18493407545, 2120886769, 0), (18493407545,
          2053777905, 1), (18493407545, 1986669041, 0), (18493407545, 1919560177, 0),
          (18493407545, 1852451313, 1), (18493407545, 1785342449, 1), (18493407545, 1718233585,
          1), (18493407545, 1651124721, 1), (18493407545, 1584015857, 1), (18493407545,
          1516906993, 0), (18493407545, 1449798129, 1), (18493407545, 1382689265, 1),
          (18493407545, 1315580401, 0), (18493407545, 1248471537, 1), (18493407545, 1181362673,
          0), (18493407545, 1114253809, 0), (18493407545, 1047144945, 0), (18493407545,
          980036081, 0), (18493407545, 912927217, 1), (18493407545, 845818353, 0), (18493407545,
          778709489, 0), (18493407545, 711600625, 1), (18493407545, 644491761, 1), (18493407545,
          577382897, 1), (18493407545, 510274033, 1), (18493407545, 443165169, 1), (18493407545,
          376056305, 0), (18493407545, 308947441, 1), (18493407545, 241838577, 1), (18493407545,
          174729713, 1), (18493407545, 107620849, 1), (18493407545, 40511985, 0), (18891441545,
          2326832545, 1), (18891441545, 2259723681, 0), (18891441545, 2192614817, 0),
          (18891441545, 2125505953, 1), (18891441545, 2058397089, 1), (18891441545, 1991288225,
          1), (18891441545, 1924179361, 0), (18891441545, 1857070497, 1), (18891441545,
          1789961633, 1), (18891441545, 1722852769, 1), (18891441545, 1655743905, 0),
          (18891441545, 1588635041, 1), (18891441545, 1521526177, 0), (18891441545, 1454417313,
          1), (18891441545, 1387308449, 0), (18891441545, 1320199585, 0), (18891441545,
          1253090721, 1), (18891441545, 1185981857, 0), (18891441545, 1118872993, 0),
          (18891441545, 1051764129, 0), (18891441545, 984655265, 1), (18891441545, 917546401, 1),
          (18891441545, 850437537, 1), (18891441545, 783328673, 1), (18891441545, 716219809, 1),
          (18891441545, 649110945, 1), (18891441545, 582002081, 0), (18891441545, 514893217, 1),
          (18891441545, 447784353, 0), (18891441545, 380675489, 1), (18891441545, 313566625, 0),
          (18891441545, 246457761, 0), (18891441545, 179348897, 1), (18891441545, 112240033, 0),
          (18891441545, 45131169, 0), (20177397545, 1040876545, 1), (20177397545, 973767681, 0),
          (20177397545, 906658817, 1), (20177397545, 839549953, 0), (20177397545, 772441089, 1),
          (20177397545, 705332225, 0), (20177397545, 638223361, 0), (20177397545, 571114497, 0),
          (20177397545, 504005633, 0), (20177397545, 436896769, 0), (20177397545, 369787905, 0),
          (20177397545, 302679041, 0), (20177397545, 235570177, 1), (20177397545, 168461313, 1),
          (20177397545, 101352449, 1), (20177397545, 34243585, 1), (20452959545, 765314545, 0),
          (20452959545, 698205681, 1), (20452959545, 631096817, 0), (20452959545, 563987953, 0),
          (20452959545, 496879089, 0), (20452959545, 429770225, 1), (20452959545, 362661361, 0),
          (20452959545, 295552497, 0), (20452959545, 228443633, 0), (20452959545, 161334769, 1),
          (20452959545, 94225905, 1), (20452959545, 27117041, 1), (20575431545, 642842545, 1),
          (20575431545, 575733681, 1), (20575431545, 508624817, 1), (20575431545, 441515953, 1),
          (20575431545, 374407089, 1), (20575431545, 307298225, 0), (20575431545, 240189361, 1),
          (20575431545, 173080497, 1), (20575431545, 105971633, 1), (20575431545, 38862769, 1)] : List (ℕ × ℕ × ℕ)) (by
          iterate 222
            apply check_cons
            · decide +kernel
          rfl)
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine certify24 (135545 + 30618000*563)
          [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*588)
          [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*604)
          [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*617)
          [1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*659)
          [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*668)
          [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel
      · refine certify24 (135545 + 30618000*672)
          [1, 1, 1, 1, 1, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
        repeat' first | apply And.intro | exact True.intro
        all_goals decide +kernel

    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part24_0 12 (by decide)
    · exact part24_0 20 (by decide)
    · exact part24_0 40 (by decide)
    · exact part24_0 58 (by decide)
    · exact part24_0 92 (by decide)
    · exact part24_0 100 (by decide)
    · exact part24_0 101 (by decide)
    · exact part24_0 109 (by decide)
    · exact part24_0 133 (by decide)
    · exact part24_1 142 (by decide)
    · exact part24_1 155 (by decide)
    · exact part24_1 158 (by decide)
    · exact part24_1 562 (by decide)
    · exact part24_2 563 (by decide)
    · exact part24_2 588 (by decide)
    · exact part24_2 604 (by decide)
    · exact part24_2 617 (by decide)
    · exact part24_2 659 (by decide)
    · exact part24_2 668 (by decide)
    · exact part24_2 672 (by decide)

/- Use a pair of short finite ranges to check the partition of the residues. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma route (i : ℕ) :
    i % 21 ∈ ([1, 2, 3, 5, 6, 9, 10, 13, 14, 15, 18] : List ℕ) ∨
    i % 231 ∈ ([0, 4, 7, 8, 11, 16, 19, 21, 25, 28, 29, 32, 37, 38, 42, 46, 50, 61, 62, 71, 75, 83,
      84, 91, 95, 103, 104, 116, 117, 121, 122, 138, 143, 145, 146, 154, 163, 164,
      166, 168, 172, 176, 180, 185, 187, 189, 193, 208, 209, 217, 218, 221, 222, 227,
      230] : List ℕ) ∨
    i % 231 ∈ ([33, 53, 54, 63, 67, 70, 79, 80, 82, 88, 96, 105, 112, 113, 125, 130, 134, 147, 151,
      159, 175, 179, 184, 196, 201, 205, 214, 229] : List ℕ) ∨
    i % 693 ∈ ([12, 20, 40, 58, 92, 100, 101, 109, 133, 142, 155, 158, 562, 563, 588, 604, 617, 659,
      668, 672] : List ℕ) ∨
    i % 693 ∈ ([200, 206, 243, 271, 272, 290, 305, 323, 331, 332, 340, 355, 357, 364, 389, 419, 431,
      437, 457, 482, 503, 511] : List ℕ) ∨
    i % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ) := by
  have table (t : Fin 33) : ∀ r : Fin 21,
      (r.val + 21*t.val) % 21 ∈ ([1, 2, 3, 5, 6, 9, 10, 13, 14, 15, 18] : List ℕ) ∨
      (r.val + 21*t.val) % 231 ∈ ([0, 4, 7, 8, 11, 16, 19, 21, 25, 28, 29, 32, 37, 38, 42, 46, 50, 61, 62, 71, 75, 83,
      84, 91, 95, 103, 104, 116, 117, 121, 122, 138, 143, 145, 146, 154, 163, 164,
      166, 168, 172, 176, 180, 185, 187, 189, 193, 208, 209, 217, 218, 221, 222, 227,
      230] : List ℕ) ∨
      (r.val + 21*t.val) % 231 ∈ ([33, 53, 54, 63, 67, 70, 79, 80, 82, 88, 96, 105, 112, 113, 125, 130, 134, 147, 151,
      159, 175, 179, 184, 196, 201, 205, 214, 229] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([12, 20, 40, 58, 92, 100, 101, 109, 133, 142, 155, 158, 562, 563, 588, 604, 617, 659,
      668, 672] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([200, 206, 243, 271, 272, 290, 305, 323, 331, 332, 340, 355, 357, 364, 389, 419, 431,
      437, 457, 482, 503, 511] : List ℕ) ∨
      (r.val + 21*t.val) % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ) := by
    fin_cases t <;> decide +kernel
  have row := table ⟨i / 21 % 33, Nat.mod_lt _ (by decide)⟩ ⟨i % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at row
  rw [show i % 21 + 21 * (i / 21 % 33) = i % 693 by omega] at row
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 21 ∣ 693),
    Nat.mod_mod_of_dvd _ (by decide : 231 ∣ 693), Nat.mod_mod] using row

def H1 : Prop :=
  ∀ j ∈ ([200, 206, 243, 271, 272, 290, 305, 323, 331, 332, 340, 355, 357, 364, 389, 419, 431,
      437, 457, 482, 503, 511] : List ℕ),
      (Nat.digits 2 ((2 ^ (135545 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ n : ℕ, (2*n) % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (135545 + 30618000*(2*n))),
      OeisA249609.isEvil ((2 ^ (135545 + 30618000*(2*n))).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h24 hrest q hq
  obtain ⟨column21, column22⟩ := pair21
  obtain ⟨column23, column24⟩ := pair23
  have shift : 3240*q + 2705 = 135545 + 30618000*(2*(q / 18900)) := by omega
  rw [shift]
  let i := 2*(q / 18900)
  have bound : 24 ≤ 2 ^ (135545 + 30618000*i) :=
    le_trans (by decide : 24 ≤ 2^5)
      (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 5 ≤ 135545) (Nat.le_add_right _ _)))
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
  · exact hrest (q / 18900) h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

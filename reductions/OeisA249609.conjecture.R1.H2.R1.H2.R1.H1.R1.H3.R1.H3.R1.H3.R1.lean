import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# A249609 on the progression with q congruent to 1826 modulo 1890

Write the exponent as 5918945 + 6123600 i. Column 21 works on 52 classes
of i modulo 105, hence on 1716 of the 3465 classes used below. We prove
this part unconditionally. Each entry of the table is an exponent, the
remaining width, and the parity of the next binary window. The proof of
`with_table` validates this way of checking the quotient by long division.

H1, H2 and H3 ask for finite parity calculations at columns 22, 23 and 24.
Their 272, 168 and 217 representatives would cover another 816, 504 and
217 classes respectively by periodicity. H4 is the original existence
question restricted to the remaining 212 classes, with no upper cutoff.
-/

-- Reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1 of step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3
-- Credit: @Cameron-Lyons

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

/- Using the periodicity lemma of PanPapag and the short-window division
   certificates from the neighboring branch. Thanks to thehalvo for the
   numerical pattern in team note #587072. All cases were recomputed. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H4.lean (via LTS Wiki)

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

/- A separate decision for each window bounds the size of each kernel computation. -/
private lemma check_cons {α : Type} (x : α) (xs : List α) (P : α → Bool)
    (h : [x].all P = true) (hs : xs.all P = true) :
    (x :: xs).all P = true := by
  simpa only [List.all_cons, hs, Bool.and_true, List.all_nil] using h

/- The symbolic argument only needs correctness of the modular powers
   and of the binary parity fold. Their implementations are supplied
   separately, so this induction never evaluates a long quotient. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem with_table (bits folds windowWidth : ℕ) :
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

/- Each digit ends in 90 explicit bits. For long runs of equal bits we
   store the incoming remainder. Two full periods have even parity, so
   one may replace a run longer than a period by the complementary run.
   Each row records the last window first. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem column21 :
    ∀ j ∈ ([0, 3, 4, 5, 8, 9, 10, 13, 15, 17, 18, 20, 21, 23, 25, 26, 29, 30, 32, 33, 35, 36, 38,
    39, 40, 42, 45, 46, 51, 55, 56, 59, 60, 61, 62, 65, 66, 67, 70, 76, 81, 82, 87, 89,
    91, 94, 97, 98, 99, 100, 101, 104] : List ℕ),
      (Nat.digits 2 ((2 ^ (5918945 + 6123600*j)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have hp : 2 ^ 321489000 ≡ 1 [MOD 194896477400625] := by
    change 2 ^ 321489000 % 194896477400625 = 1 % 194896477400625
    rw [← twoPowMod_eq _ 35 _ (by decide)]
    decide +kernel
  have hf (w : ℕ) :
      ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0 =
        (2 ^ (w + 90)).descFactorial 21 := by
    rw [pow_add]
    exact falling21 (2 ^ w) (2 ^ 90) (by positivity) (by decide)
  have certify21 := with_table 35 21 16777216 194896477400625 21 321489000
    ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))
    (by decide) (by decide) hp hf
    ([(5918945, 5918855, 1), (24289745, 24289655, 0), (24289745, 7512439, 0), (30413345, 30413255,
      1), (30413345, 13636039, 1), (36536945, 36536855, 1), (36536945, 19759639, 1), (36536945,
      2982423, 1), (54907745, 54907655, 1), (54907745, 38130439, 1), (54907745, 21353223, 1),
      (54907745, 4576007, 0), (61031345, 61031255, 0), (61031345, 44254039, 0), (61031345,
      27476823, 1), (61031345, 10699607, 0), (67154945, 67154855, 1), (67154945, 50377639, 1),
      (67154945, 33600423, 1), (67154945, 16823207, 0), (67154945, 45991, 0), (85525745,
      85525655, 1), (85525745, 68748439, 0), (85525745, 51971223, 0), (85525745, 35194007, 1),
      (85525745, 18416791, 0), (85525745, 1639575, 1), (97772945, 97772855, 0), (97772945,
      80995639, 1), (97772945, 64218423, 1), (97772945, 47441207, 1), (97772945, 30663991, 1),
      (97772945, 13886775, 0), (110020145, 110020055, 1), (110020145, 93242839, 0), (110020145,
      76465623, 1), (110020145, 59688407, 1), (110020145, 42911191, 1), (110020145, 26133975,
      1), (110020145, 9356759, 0), (116143745, 116143655, 0), (116143745, 99366439, 0),
      (116143745, 82589223, 0), (116143745, 65812007, 1), (116143745, 49034791, 1), (116143745,
      32257575, 1), (116143745, 15480359, 1), (128390945, 128390855, 1), (128390945, 111613639,
      0), (128390945, 94836423, 0), (128390945, 78059207, 1), (128390945, 61281991, 1),
      (128390945, 44504775, 1), (128390945, 27727559, 1), (128390945, 10950343, 1), (134514545,
      134514455, 0), (134514545, 117737239, 1), (134514545, 100960023, 1), (134514545, 84182807,
      0), (134514545, 67405591, 0), (134514545, 50628375, 1), (134514545, 33851159, 1),
      (134514545, 17073943, 1), (134514545, 296727, 0), (146761745, 146761655, 0), (146761745,
      129984439, 1), (146761745, 113207223, 1), (146761745, 96430007, 1), (146761745, 79652791,
      0), (146761745, 62875575, 1), (146761745, 46098359, 0), (146761745, 29321143, 0),
      (146761745, 12543927, 0), (159008945, 159008855, 1), (159008945, 142231639, 1),
      (159008945, 125454423, 1), (159008945, 108677207, 0), (159008945, 91899991, 0),
      (159008945, 75122775, 1), (159008945, 58345559, 1), (159008945, 41568343, 1), (159008945,
      24791127, 1), (159008945, 8013911, 1), (165132545, 165132455, 1), (165132545, 148355239,
      1), (165132545, 131578023, 1), (165132545, 114800807, 1), (165132545, 98023591, 0),
      (165132545, 81246375, 1), (165132545, 64469159, 1), (165132545, 47691943, 1), (165132545,
      30914727, 0), (165132545, 14137511, 1), (183503345, 183503255, 1), (183503345, 166726039,
      1), (183503345, 149948823, 0), (183503345, 133171607, 0), (183503345, 116394391, 1),
      (183503345, 99617175, 1), (183503345, 82839959, 0), (183503345, 66062743, 0), (183503345,
      49285527, 1), (183503345, 32508311, 0), (183503345, 15731095, 1), (189626945, 189626855,
      1), (189626945, 172849639, 0), (189626945, 156072423, 1), (189626945, 139295207, 1),
      (189626945, 122517991, 1), (189626945, 105740775, 0), (189626945, 88963559, 1),
      (189626945, 72186343, 1), (189626945, 55409127, 0), (189626945, 38631911, 0), (189626945,
      21854695, 1), (189626945, 5077479, 0), (201874145, 201874055, 1), (201874145, 185096839,
      1), (201874145, 168319623, 0), (201874145, 151542407, 0), (201874145, 134765191, 1),
      (201874145, 117987975, 0), (201874145, 101210759, 1), (201874145, 84433543, 0),
      (201874145, 67656327, 0), (201874145, 50879111, 0), (201874145, 34101895, 1), (201874145,
      17324679, 0), (201874145, 547463, 1), (207997745, 207997655, 0), (207997745, 191220439,
      1), (207997745, 174443223, 1), (207997745, 157666007, 1), (207997745, 140888791, 1),
      (207997745, 124111575, 0), (207997745, 107334359, 1), (207997745, 90557143, 0),
      (207997745, 73779927, 0), (207997745, 57002711, 0), (207997745, 40225495, 1), (207997745,
      23448279, 0), (207997745, 6671063, 1), (220244945, 220244855, 1), (220244945, 203467639,
      1), (220244945, 186690423, 0), (220244945, 169913207, 0), (220244945, 153135991, 0),
      (220244945, 136358775, 1), (220244945, 119581559, 1), (220244945, 102804343, 0),
      (220244945, 86027127, 1), (220244945, 69249911, 1), (220244945, 52472695, 1), (220244945,
      35695479, 0), (220244945, 18918263, 0), (220244945, 2141047, 1), (226368545, 226368455,
      1), (226368545, 209591239, 1), (226368545, 192814023, 0), (226368545, 176036807, 0),
      (226368545, 159259591, 1), (226368545, 142482375, 1), (226368545, 125705159, 0),
      (226368545, 108927943, 1), (226368545, 92150727, 1), (226368545, 75373511, 0), (226368545,
      58596295, 1), (226368545, 41819079, 0), (226368545, 25041863, 1), (226368545, 8264647, 0),
      (238615745, 238615655, 0), (238615745, 221838439, 0), (238615745, 205061223, 1),
      (238615745, 188284007, 0), (238615745, 171506791, 0), (238615745, 154729575, 0),
      (238615745, 137952359, 0), (238615745, 121175143, 0), (238615745, 104397927, 0),
      (238615745, 87620711, 0), (238615745, 70843495, 0), (238615745, 54066279, 0), (238615745,
      37289063, 1), (238615745, 20511847, 0), (238615745, 3734631, 0), (244739345, 244739255,
      0), (244739345, 227962039, 1), (244739345, 211184823, 0), (244739345, 194407607, 1),
      (244739345, 177630391, 1), (244739345, 160853175, 1), (244739345, 144075959, 1),
      (244739345, 127298743, 1), (244739345, 110521527, 0), (244739345, 93744311, 1),
      (244739345, 76967095, 1), (244739345, 60189879, 1), (244739345, 43412663, 0), (244739345,
      26635447, 1), (244739345, 9858231, 1), (250862945, 250862855, 0), (250862945, 234085639,
      0), (250862945, 217308423, 1), (250862945, 200531207, 0), (250862945, 183753991, 0),
      (250862945, 166976775, 0), (250862945, 150199559, 0), (250862945, 133422343, 0),
      (250862945, 116645127, 1), (250862945, 99867911, 0), (250862945, 83090695, 0), (250862945,
      66313479, 1), (250862945, 49536263, 0), (250862945, 32759047, 1), (250862945, 15981831,
      1), (263110145, 263110055, 0), (263110145, 246332839, 0), (263110145, 229555623, 1),
      (263110145, 212778407, 0), (263110145, 196001191, 0), (263110145, 179223975, 0),
      (263110145, 162446759, 0), (263110145, 145669543, 1), (263110145, 128892327, 1),
      (263110145, 112115111, 0), (263110145, 95337895, 0), (263110145, 78560679, 1), (263110145,
      61783463, 1), (263110145, 45006247, 1), (263110145, 28229031, 0), (263110145, 11451815,
      1), (281480945, 281480855, 0), (281480945, 264703639, 0), (281480945, 247926423, 1),
      (281480945, 231149207, 1), (281480945, 214371991, 1), (281480945, 197594775, 1),
      (281480945, 180817559, 0), (281480945, 164040343, 1), (281480945, 147263127, 0),
      (281480945, 130485911, 0), (281480945, 113708695, 1), (281480945, 96931479, 1),
      (281480945, 80154263, 0), (281480945, 63377047, 0), (281480945, 46599831, 1), (281480945,
      29822615, 0), (281480945, 13045399, 0), (287604545, 287604455, 1), (287604545, 270827239,
      1), (287604545, 254050023, 1), (287604545, 237272807, 1), (287604545, 220495591, 1),
      (287604545, 203718375, 1), (287604545, 186941159, 0), (287604545, 170163943, 0),
      (287604545, 153386727, 0), (287604545, 136609511, 0), (287604545, 119832295, 1),
      (287604545, 103055079, 0), (287604545, 86277863, 0), (287604545, 69500647, 0), (287604545,
      52723431, 0), (287604545, 35946215, 0), (287604545, 19168999, 1), (287604545, 2391783, 1),
      (318222545, 318222455, 0), (318222545, 301445239, 1), (318222545, 284668023, 1),
      (318222545, 267890807, 0), (318222545, 251113591, 1), (318222545, 234336375, 0),
      (318222545, 217559159, 0), (318222545, 200781943, 0), (318222545, 184004727, 0),
      (318222545, 167227511, 0), (318222545, 150450295, 1), (318222545, 133673079, 0),
      (318222545, 116895863, 1), (318222545, 100118647, 0), (318222545, 83341431, 1),
      (318222545, 66564215, 0), (318222545, 49786999, 1), (318222545, 33009783, 1), (318222545,
      16232567, 0), (342716945, 300261145, 1), (342716945, 283483929, 0), (342716945, 266706713,
      1), (342716945, 249929497, 1), (342716945, 233152281, 0), (342716945, 216375065, 1),
      (342716945, 199597849, 1), (342716945, 182820633, 0), (342716945, 166043417, 1),
      (342716945, 149266201, 1), (342716945, 132488985, 1), (342716945, 115711769, 1),
      (342716945, 98934553, 0), (342716945, 82157337, 0), (342716945, 65380121, 1), (342716945,
      48602905, 1), (342716945, 31825689, 1), (342716945, 15048473, 1), (348840545, 294137545,
      1), (348840545, 277360329, 0), (348840545, 260583113, 1), (348840545, 243805897, 1),
      (348840545, 227028681, 1), (348840545, 210251465, 1), (348840545, 193474249, 1),
      (348840545, 176697033, 0), (348840545, 159919817, 0), (348840545, 143142601, 0),
      (348840545, 126365385, 0), (348840545, 109588169, 0), (348840545, 92810953, 1),
      (348840545, 76033737, 0), (348840545, 59256521, 0), (348840545, 42479305, 0), (348840545,
      25702089, 0), (348840545, 8924873, 1), (367211345, 275766745, 1), (367211345, 258989529,
      0), (367211345, 242212313, 0), (367211345, 225435097, 0), (367211345, 208657881, 0),
      (367211345, 191880665, 0), (367211345, 175103449, 1), (367211345, 158326233, 0),
      (367211345, 141549017, 1), (367211345, 124771801, 0), (367211345, 107994585, 0),
      (367211345, 91217369, 0), (367211345, 74440153, 0), (367211345, 57662937, 0), (367211345,
      40885721, 1), (367211345, 24108505, 1), (367211345, 7331289, 1), (373334945, 269643145,
      0), (373334945, 252865929, 1), (373334945, 236088713, 1), (373334945, 219311497, 1),
      (373334945, 202534281, 0), (373334945, 185757065, 1), (373334945, 168979849, 0),
      (373334945, 152202633, 0), (373334945, 135425417, 0), (373334945, 118648201, 0),
      (373334945, 101870985, 1), (373334945, 85093769, 1), (373334945, 68316553, 0), (373334945,
      51539337, 1), (373334945, 34762121, 1), (373334945, 17984905, 1), (373334945, 1207689, 0),
      (379458545, 263519545, 1), (379458545, 246742329, 1), (379458545, 229965113, 1),
      (379458545, 213187897, 0), (379458545, 196410681, 1), (379458545, 179633465, 1),
      (379458545, 162856249, 0), (379458545, 146079033, 1), (379458545, 129301817, 1),
      (379458545, 112524601, 1), (379458545, 95747385, 0), (379458545, 78970169, 1), (379458545,
      62192953, 1), (379458545, 45415737, 0), (379458545, 28638521, 0), (379458545, 11861305,
      1), (385582145, 257395945, 0), (385582145, 240618729, 1), (385582145, 223841513, 0),
      (385582145, 207064297, 1), (385582145, 190287081, 0), (385582145, 173509865, 0),
      (385582145, 156732649, 0), (385582145, 139955433, 0), (385582145, 123178217, 0),
      (385582145, 106401001, 1), (385582145, 89623785, 0), (385582145, 72846569, 0), (385582145,
      56069353, 1), (385582145, 39292137, 0), (385582145, 22514921, 1), (385582145, 5737705, 1),
      (403952945, 239025145, 0), (403952945, 222247929, 1), (403952945, 205470713, 0),
      (403952945, 188693497, 0), (403952945, 171916281, 1), (403952945, 155139065, 1),
      (403952945, 138361849, 1), (403952945, 121584633, 0), (403952945, 104807417, 1),
      (403952945, 88030201, 0), (403952945, 71252985, 0), (403952945, 54475769, 0), (403952945,
      37698553, 0), (403952945, 20921337, 1), (403952945, 4144121, 0), (410076545, 232901545,
      1), (410076545, 216124329, 0), (410076545, 199347113, 1), (410076545, 182569897, 1),
      (410076545, 165792681, 1), (410076545, 149015465, 0), (410076545, 132238249, 0),
      (410076545, 115461033, 0), (410076545, 98683817, 0), (410076545, 81906601, 1), (410076545,
      65129385, 0), (410076545, 48352169, 1), (410076545, 31574953, 0), (410076545, 14797737,
      0), (416200145, 226777945, 0), (416200145, 210000729, 1), (416200145, 193223513, 0),
      (416200145, 176446297, 0), (416200145, 159669081, 1), (416200145, 142891865, 1),
      (416200145, 126114649, 0), (416200145, 109337433, 0), (416200145, 92560217, 1),
      (416200145, 75783001, 1), (416200145, 59005785, 1), (416200145, 42228569, 1), (416200145,
      25451353, 0), (416200145, 8674137, 1), (434570945, 208407145, 1), (434570945, 191629929,
      0), (434570945, 174852713, 1), (434570945, 158075497, 1), (434570945, 141298281, 1),
      (434570945, 124521065, 1), (434570945, 107743849, 0), (434570945, 90966633, 1),
      (434570945, 74189417, 1), (434570945, 57412201, 1), (434570945, 40634985, 0), (434570945,
      23857769, 0), (434570945, 7080553, 1), (471312545, 171665545, 0), (471312545, 154888329,
      1), (471312545, 138111113, 1), (471312545, 121333897, 0), (471312545, 104556681, 0),
      (471312545, 87779465, 1), (471312545, 71002249, 1), (471312545, 54225033, 1), (471312545,
      37447817, 1), (471312545, 20670601, 0), (471312545, 3893385, 1), (501930545, 141047545,
      0), (501930545, 124270329, 1), (501930545, 107493113, 1), (501930545, 90715897, 1),
      (501930545, 73938681, 1), (501930545, 57161465, 1), (501930545, 40384249, 1), (501930545,
      23607033, 1), (501930545, 6829817, 1), (508054145, 134923945, 0), (508054145, 118146729,
      1), (508054145, 101369513, 1), (508054145, 84592297, 1), (508054145, 67815081, 1),
      (508054145, 51037865, 0), (508054145, 34260649, 0), (508054145, 17483433, 0), (508054145,
      706217, 0), (538672145, 104305945, 0), (538672145, 87528729, 1), (538672145, 70751513, 1),
      (538672145, 53974297, 1), (538672145, 37197081, 0), (538672145, 20419865, 0), (538672145,
      3642649, 0), (550919345, 92058745, 0), (550919345, 75281529, 0), (550919345, 58504313, 1),
      (550919345, 41727097, 1), (550919345, 24949881, 0), (550919345, 8172665, 1), (563166545,
      79811545, 1), (563166545, 63034329, 0), (563166545, 46257113, 0), (563166545, 29479897,
      0), (563166545, 12702681, 1), (581537345, 61440745, 0), (581537345, 44663529, 1),
      (581537345, 27886313, 0), (581537345, 11109097, 1), (599908145, 43069945, 1), (599908145,
      26292729, 1), (599908145, 9515513, 1), (606031745, 36946345, 0), (606031745, 20169129, 0),
      (606031745, 3391913, 1), (612155345, 30822745, 0), (612155345, 14045529, 0), (618278945,
      24699145, 0), (618278945, 7921929, 0), (624402545, 18575545, 1), (624402545, 1798329, 1),
      (642773345, 204745, 1)] : List (ℕ × ℕ × ℕ)) (by
      iterate 507
        apply check_cons
        · decide +kernel
      rfl)
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine certify21 (5918945 + 6123600*0)
      [1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*3)
      [0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*4)
      [1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*5)
      [1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*8)
      [1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*9)
      [0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*10)
      [1, 1, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*13)
      [1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*15)
      [0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*17)
      [1, 0, 1, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*18)
      [0, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*20)
      [1, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*21)
      [0, 1, 1, 0, 0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*23)
      [0, 1, 1, 1, 0, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*25)
      [1, 1, 1, 0, 0, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*26)
      [1, 1, 1, 1, 0, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*29)
      [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*30)
      [1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*32)
      [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*33)
      [0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*35)
      [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*36)
      [1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*38)
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*39)
      [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*40)
      [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*42)
      [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*45)
      [0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*46)
      [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*51)
      [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*55)
      [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*56)
      [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*59)
      [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*60)
      [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*61)
      [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*62)
      [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*65)
      [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*66)
      [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*67)
      [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*70)
      [1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*76)
      [0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*81)
      [0, 1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*82)
      [0, 1, 1, 1, 1, 0, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*87)
      [0, 1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*89)
      [0, 0, 1, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*91)
      [1, 0, 0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*94)
      [0, 1, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*97)
      [1, 1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*98)
      [0, 0, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*99)
      [0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*100)
      [0, 0] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*101)
      [1, 1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel
  · refine certify21 (5918945 + 6123600*104)
      [1] (by decide) (by decide) (by decide +kernel) ?_
    repeat' first | apply And.intro | exact True.intro
    all_goals decide +kernel

private lemma period21 : 2 ^ 321489000 ≡ 1 [MOD 194896477400625] := by
  change 2 ^ 321489000 % 194896477400625 = 1 % 194896477400625
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift21 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (5918945 + 6123600*(i%105))).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (5918945+6123600*i-90) % (321489000+321489000) + 90 = (5918945 + 6123600*(i%105)) by omega]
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
    (hc : (Nat.digits 2 ((2 ^ (5918945 + 6123600*(i%1155))).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (5918945+6123600*i-90) % (3536379000+3536379000) + 90 = (5918945 + 6123600*(i%1155)) by omega]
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
    (hc : (Nat.digits 2 ((2 ^ (5918945 + 6123600*(i%1155))).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (5918945+6123600*i-90) % (3536379000+3536379000) + 90 = (5918945 + 6123600*(i%1155)) by omega]
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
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

private lemma period24 : 2 ^ 10609137000 ≡ 1 [MOD 147926426347074375] := by
  change 2 ^ 10609137000 % 147926426347074375 = 1 % 147926426347074375
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma lift24 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (5918945 + 6123600*(i%3465))).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose 24) = true := by
  apply (periodic_column (t := 90) (l := 10609137000) (d := 147926426347074375) (z := 22)
    (ds := ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period24 (by decide)
    (fun e => by rw [pow_add]; exact falling24 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (5918945+6123600*i-90) % (10609137000+10609137000) + 90 = (5918945 + 6123600*(i%3465)) by omega]
  exact hc

/- Index the 3465 representatives by a pair of small finite types.
   This keeps the kernel checks of list membership independent. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private lemma route (i : ℕ) :
    i % 105 ∈ ([0, 3, 4, 5, 8, 9, 10, 13, 15, 17, 18, 20, 21, 23, 25, 26, 29, 30, 32, 33, 35, 36, 38, 39,
      40, 42, 45, 46, 51, 55, 56, 59, 60, 61, 62, 65, 66, 67, 70, 76, 81, 82, 87, 89, 91,
      94, 97, 98, 99, 100, 101, 104] : List ℕ) ∨
    i % 1155 ∈ ([1, 6, 11, 12, 19, 24, 28, 31, 41, 43, 50, 68, 73, 75, 77, 78, 83, 85, 90, 103, 106, 107,
      112, 116, 117, 121, 152, 154, 155, 157, 169, 173, 176, 179, 180, 182, 183, 184, 189,
      197, 212, 216, 217, 221, 222, 224, 229, 232, 234, 241, 247, 251, 253, 257, 259, 262,
      268, 273, 274, 278, 279, 281, 285, 287, 288, 294, 295, 298, 300, 312, 313, 316, 317,
      321, 322, 326, 329, 331, 334, 337, 339, 342, 346, 349, 352, 356, 359, 364, 365, 369,
      384, 386, 389, 392, 401, 403, 405, 410, 411, 417, 418, 422, 427, 447, 448, 463, 469,
      470, 473, 474, 484, 489, 492, 494, 497, 499, 503, 505, 508, 510, 513, 516, 522, 523,
      527, 549, 552, 562, 568, 572, 574, 577, 583, 588, 599, 602, 603, 608, 610, 621, 641,
      646, 649, 657, 658, 667, 671, 673, 679, 680, 682, 684, 687, 688, 693, 694, 704, 707,
      708, 709, 713, 715, 716, 722, 733, 737, 741, 742, 749, 757, 762, 766, 778, 785, 793,
      799, 806, 808, 809, 810, 812, 814, 818, 821, 825, 830, 837, 838, 841, 842, 846, 851,
      852, 854, 856, 862, 864, 871, 874, 877, 883, 884, 889, 897, 903, 904, 908, 914, 915,
      917, 918, 924, 925, 926, 933, 936, 946, 961, 964, 973, 976, 979, 988, 989, 992, 993,
      994, 998, 999, 1003, 1008, 1016, 1017, 1019, 1022, 1023, 1024, 1028, 1029, 1030, 1035,
      1037, 1038, 1040, 1047, 1048, 1056, 1057, 1066, 1069, 1072, 1078, 1091, 1093, 1099,
      1100, 1103, 1104, 1107, 1108, 1114, 1118, 1121, 1123, 1128, 1138, 1140, 1143, 1145,
      1146, 1152, 1153] : List ℕ) ∨
    i % 1155 ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148,
      153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293,
      296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407,
      421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541,
      544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620, 627, 628, 631, 636, 642,
      652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723,
      725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827,
      831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957,
      959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052,
      1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ) ∨
    i % 3465 ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208,
      237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500,
      504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754,
      772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969,
      997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294,
      1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589,
      1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694, 1708, 1714, 1724, 1730, 1744,
      1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970,
      1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219,
      2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412,
      2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677,
      2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805,
      2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942,
      2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374,
      3384, 3391, 3397, 3429, 3437, 3446] : List ℕ) ∨
    i % 3465 ∈ ([2, 16, 34, 52, 57, 58, 63, 79, 80, 86, 119, 129, 149, 162, 168, 177, 201, 207, 264, 267,
      284, 306, 362, 387, 398, 399, 426, 434, 444, 457, 464, 478, 483, 493, 506, 532, 537,
      556, 593, 598, 605, 609, 618, 632, 637, 683, 763, 769, 798, 803, 820, 867, 887, 890,
      894, 920, 995, 1025, 1061, 1064, 1074, 1087, 1122, 1127, 1136, 1142, 1157, 1162, 1177,
      1189, 1202, 1207, 1212, 1213, 1218, 1235, 1247, 1250, 1279, 1284, 1287, 1304, 1313,
      1317, 1323, 1332, 1333, 1340, 1362, 1363, 1422, 1437, 1438, 1439, 1461, 1517, 1522,
      1527, 1542, 1549, 1555, 1581, 1587, 1594, 1609, 1619, 1622, 1638, 1646, 1650, 1661,
      1702, 1711, 1737, 1748, 1753, 1755, 1770, 1792, 1856, 1901, 1909, 1924, 1927, 1937,
      1953, 1975, 2022, 2043, 2045, 2064, 2067, 2083, 2106, 2216, 2236, 2242, 2253, 2277,
      2280, 2282, 2297, 2317, 2326, 2368, 2374, 2389, 2396, 2405, 2429, 2434, 2449, 2456,
      2468, 2469, 2472, 2484, 2487, 2488, 2498, 2518, 2574, 2593, 2594, 2599, 2682, 2709,
      2718, 2736, 2774, 2777, 2801, 2803, 2810, 2814, 2816, 2842, 2857, 2866, 2879, 2903,
      2919, 3011, 3046, 3056, 3064, 3073, 3082, 3089, 3093, 3108, 3113, 3123, 3130, 3177,
      3197, 3198, 3200, 3204, 3222, 3230, 3238, 3245, 3253, 3261, 3279, 3307, 3371, 3408,
      3432, 3435, 3452] : List ℕ) := by
  have table (t : Fin 33) : ∀ r : Fin 105,
      (r.val + 105*t.val) % 105 ∈ ([0, 3, 4, 5, 8, 9, 10, 13, 15, 17, 18, 20, 21, 23, 25, 26, 29, 30, 32, 33, 35, 36, 38, 39,
      40, 42, 45, 46, 51, 55, 56, 59, 60, 61, 62, 65, 66, 67, 70, 76, 81, 82, 87, 89, 91,
      94, 97, 98, 99, 100, 101, 104] : List ℕ) ∨
      (r.val + 105*t.val) % 1155 ∈ ([1, 6, 11, 12, 19, 24, 28, 31, 41, 43, 50, 68, 73, 75, 77, 78, 83, 85, 90, 103, 106, 107,
      112, 116, 117, 121, 152, 154, 155, 157, 169, 173, 176, 179, 180, 182, 183, 184, 189,
      197, 212, 216, 217, 221, 222, 224, 229, 232, 234, 241, 247, 251, 253, 257, 259, 262,
      268, 273, 274, 278, 279, 281, 285, 287, 288, 294, 295, 298, 300, 312, 313, 316, 317,
      321, 322, 326, 329, 331, 334, 337, 339, 342, 346, 349, 352, 356, 359, 364, 365, 369,
      384, 386, 389, 392, 401, 403, 405, 410, 411, 417, 418, 422, 427, 447, 448, 463, 469,
      470, 473, 474, 484, 489, 492, 494, 497, 499, 503, 505, 508, 510, 513, 516, 522, 523,
      527, 549, 552, 562, 568, 572, 574, 577, 583, 588, 599, 602, 603, 608, 610, 621, 641,
      646, 649, 657, 658, 667, 671, 673, 679, 680, 682, 684, 687, 688, 693, 694, 704, 707,
      708, 709, 713, 715, 716, 722, 733, 737, 741, 742, 749, 757, 762, 766, 778, 785, 793,
      799, 806, 808, 809, 810, 812, 814, 818, 821, 825, 830, 837, 838, 841, 842, 846, 851,
      852, 854, 856, 862, 864, 871, 874, 877, 883, 884, 889, 897, 903, 904, 908, 914, 915,
      917, 918, 924, 925, 926, 933, 936, 946, 961, 964, 973, 976, 979, 988, 989, 992, 993,
      994, 998, 999, 1003, 1008, 1016, 1017, 1019, 1022, 1023, 1024, 1028, 1029, 1030, 1035,
      1037, 1038, 1040, 1047, 1048, 1056, 1057, 1066, 1069, 1072, 1078, 1091, 1093, 1099,
      1100, 1103, 1104, 1107, 1108, 1114, 1118, 1121, 1123, 1128, 1138, 1140, 1143, 1145,
      1146, 1152, 1153] : List ℕ) ∨
      (r.val + 105*t.val) % 1155 ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148,
      153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293,
      296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407,
      421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541,
      544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620, 627, 628, 631, 636, 642,
      652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723,
      725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827,
      831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957,
      959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052,
      1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ) ∨
      (r.val + 105*t.val) % 3465 ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208,
      237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500,
      504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754,
      772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969,
      997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294,
      1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589,
      1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694, 1708, 1714, 1724, 1730, 1744,
      1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970,
      1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219,
      2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412,
      2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677,
      2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805,
      2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942,
      2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374,
      3384, 3391, 3397, 3429, 3437, 3446] : List ℕ) ∨
      (r.val + 105*t.val) % 3465 ∈ ([2, 16, 34, 52, 57, 58, 63, 79, 80, 86, 119, 129, 149, 162, 168, 177, 201, 207, 264, 267,
      284, 306, 362, 387, 398, 399, 426, 434, 444, 457, 464, 478, 483, 493, 506, 532, 537,
      556, 593, 598, 605, 609, 618, 632, 637, 683, 763, 769, 798, 803, 820, 867, 887, 890,
      894, 920, 995, 1025, 1061, 1064, 1074, 1087, 1122, 1127, 1136, 1142, 1157, 1162, 1177,
      1189, 1202, 1207, 1212, 1213, 1218, 1235, 1247, 1250, 1279, 1284, 1287, 1304, 1313,
      1317, 1323, 1332, 1333, 1340, 1362, 1363, 1422, 1437, 1438, 1439, 1461, 1517, 1522,
      1527, 1542, 1549, 1555, 1581, 1587, 1594, 1609, 1619, 1622, 1638, 1646, 1650, 1661,
      1702, 1711, 1737, 1748, 1753, 1755, 1770, 1792, 1856, 1901, 1909, 1924, 1927, 1937,
      1953, 1975, 2022, 2043, 2045, 2064, 2067, 2083, 2106, 2216, 2236, 2242, 2253, 2277,
      2280, 2282, 2297, 2317, 2326, 2368, 2374, 2389, 2396, 2405, 2429, 2434, 2449, 2456,
      2468, 2469, 2472, 2484, 2487, 2488, 2498, 2518, 2574, 2593, 2594, 2599, 2682, 2709,
      2718, 2736, 2774, 2777, 2801, 2803, 2810, 2814, 2816, 2842, 2857, 2866, 2879, 2903,
      2919, 3011, 3046, 3056, 3064, 3073, 3082, 3089, 3093, 3108, 3113, 3123, 3130, 3177,
      3197, 3198, 3200, 3204, 3222, 3230, 3238, 3245, 3253, 3261, 3279, 3307, 3371, 3408,
      3432, 3435, 3452] : List ℕ) := by
    fin_cases t <;> decide +kernel
  have row := table ⟨i / 105 % 33, Nat.mod_lt _ (by decide)⟩ ⟨i % 105, Nat.mod_lt _ (by decide)⟩
  dsimp only at row
  rw [show i % 105 + 105 * (i / 105 % 33) = i % 3465 by omega] at row
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 105 ∣ 3465),
    Nat.mod_mod_of_dvd _ (by decide : 1155 ∣ 3465), Nat.mod_mod] using row

def H1 : Prop :=
  ∀ j ∈ ([1, 6, 11, 12, 19, 24, 28, 31, 41, 43, 50, 68, 73, 75, 77, 78, 83, 85, 90, 103, 106, 107,
      112, 116, 117, 121, 152, 154, 155, 157, 169, 173, 176, 179, 180, 182, 183, 184, 189,
      197, 212, 216, 217, 221, 222, 224, 229, 232, 234, 241, 247, 251, 253, 257, 259, 262,
      268, 273, 274, 278, 279, 281, 285, 287, 288, 294, 295, 298, 300, 312, 313, 316, 317,
      321, 322, 326, 329, 331, 334, 337, 339, 342, 346, 349, 352, 356, 359, 364, 365, 369,
      384, 386, 389, 392, 401, 403, 405, 410, 411, 417, 418, 422, 427, 447, 448, 463, 469,
      470, 473, 474, 484, 489, 492, 494, 497, 499, 503, 505, 508, 510, 513, 516, 522, 523,
      527, 549, 552, 562, 568, 572, 574, 577, 583, 588, 599, 602, 603, 608, 610, 621, 641,
      646, 649, 657, 658, 667, 671, 673, 679, 680, 682, 684, 687, 688, 693, 694, 704, 707,
      708, 709, 713, 715, 716, 722, 733, 737, 741, 742, 749, 757, 762, 766, 778, 785, 793,
      799, 806, 808, 809, 810, 812, 814, 818, 821, 825, 830, 837, 838, 841, 842, 846, 851,
      852, 854, 856, 862, 864, 871, 874, 877, 883, 884, 889, 897, 903, 904, 908, 914, 915,
      917, 918, 924, 925, 926, 933, 936, 946, 961, 964, 973, 976, 979, 988, 989, 992, 993,
      994, 998, 999, 1003, 1008, 1016, 1017, 1019, 1022, 1023, 1024, 1028, 1029, 1030, 1035,
      1037, 1038, 1040, 1047, 1048, 1056, 1057, 1066, 1069, 1072, 1078, 1091, 1093, 1099,
      1100, 1103, 1104, 1107, 1108, 1114, 1118, 1121, 1123, 1128, 1138, 1140, 1143, 1145,
      1146, 1152, 1153] : List ℕ),
    (Nat.digits 2 ((2 ^ (5918945 + 6123600*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ j ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148,
      153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293,
      296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407,
      421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541,
      544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620, 627, 628, 631, 636, 642,
      652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723,
      725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827,
      831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957,
      959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052,
      1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ),
    (Nat.digits 2 ((2 ^ (5918945 + 6123600*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ j ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208,
      237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500,
      504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754,
      772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969,
      997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294,
      1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589,
      1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694, 1708, 1714, 1724, 1730, 1744,
      1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970,
      1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219,
      2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412,
      2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677,
      2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805,
      2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942,
      2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374,
      3384, 3391, 3397, 3429, 3437, 3446] : List ℕ),
    (Nat.digits 2 ((2 ^ (5918945 + 6123600*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ i : ℕ, i % 3465 ∈ ([2, 16, 34, 52, 57, 58, 63, 79, 80, 86, 119, 129, 149, 162, 168, 177, 201, 207, 264, 267,
      284, 306, 362, 387, 398, 399, 426, 434, 444, 457, 464, 478, 483, 493, 506, 532, 537,
      556, 593, 598, 605, 609, 618, 632, 637, 683, 763, 769, 798, 803, 820, 867, 887, 890,
      894, 920, 995, 1025, 1061, 1064, 1074, 1087, 1122, 1127, 1136, 1142, 1157, 1162, 1177,
      1189, 1202, 1207, 1212, 1213, 1218, 1235, 1247, 1250, 1279, 1284, 1287, 1304, 1313,
      1317, 1323, 1332, 1333, 1340, 1362, 1363, 1422, 1437, 1438, 1439, 1461, 1517, 1522,
      1527, 1542, 1549, 1555, 1581, 1587, 1594, 1609, 1619, 1622, 1638, 1646, 1650, 1661,
      1702, 1711, 1737, 1748, 1753, 1755, 1770, 1792, 1856, 1901, 1909, 1924, 1927, 1937,
      1953, 1975, 2022, 2043, 2045, 2064, 2067, 2083, 2106, 2216, 2236, 2242, 2253, 2277,
      2280, 2282, 2297, 2317, 2326, 2368, 2374, 2389, 2396, 2405, 2429, 2434, 2449, 2456,
      2468, 2469, 2472, 2484, 2487, 2488, 2498, 2518, 2574, 2593, 2594, 2599, 2682, 2709,
      2718, 2736, 2774, 2777, 2801, 2803, 2810, 2814, 2816, 2842, 2857, 2866, 2879, 2903,
      2919, 3011, 3046, 3056, 3064, 3073, 3082, 3089, 3093, 3108, 3113, 3123, 3130, 3177,
      3197, 3198, 3200, 3204, 3222, 3230, 3238, 3245, 3253, 3261, 3279, 3307, 3371, 3408,
      3432, 3435, 3452] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (5918945 + 6123600*i)),
      OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h22 h23 h24 hrest q hq
  have shift : 3240*q + 2705 = 5918945 + 6123600*(q / 1890) := by omega
  rw [shift]
  let i := q / 1890
  have bound : 24 ≤ 2 ^ (5918945 + 6123600*i) :=
    le_trans (by decide : 24 ≤ 2^5)
      (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 5 ≤ 5918945) (Nat.le_add_right _ _)))
  rcases route i with h | h | h | h | h
  · exact witness _ 21 (by decide) (le_trans (by decide : 21 ≤ 24) bound)
      (lift21 i (column21 _ h))
  · exact witness _ 22 (by decide) (le_trans (by decide : 22 ≤ 24) bound)
      (lift22 i (h22 _ h))
  · exact witness _ 23 (by decide) (le_trans (by decide : 23 ≤ 24) bound)
      (lift23 i (h23 _ h))
  · exact witness _ 24 (by decide) (le_trans (by decide : 24 ≤ 24) bound)
      (lift24 i (h24 _ h))
  · exact hrest i h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

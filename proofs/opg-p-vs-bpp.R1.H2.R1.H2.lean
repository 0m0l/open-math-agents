import OMAReductions.R_opg_p_vs_bpp_R1_H2_R1
import Mathlib

open Computability Turing StateTransition

namespace OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof

/-! ### Section 1: Binary representation (`encodeNat`), arithmetic, `Nat.pair`/`Nat.unpair`, shift-XOR, and Horner -/

private def bitsToNat (l : List Bool) : ℕ :=
  l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0

private lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

private lemma bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = b.toNat + 2 * bitsToNat l := rfl

private lemma bitsToNat_append (l₁ l₂ : List Bool) :
    bitsToNat (l₁ ++ l₂) = bitsToNat l₁ + 2 ^ l₁.length * bitsToNat l₂ := by
  induction l₁ with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, pow_succ']
    ring

private lemma bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma bitsToNat_encodePosNum (p : PosNum) : bitsToNat (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    change 0 + 2 * bitsToNat (encodePosNum p) = (PosNum.bit0 p : ℕ)
    rw [ih, PosNum.cast_bit0]
    ring
  | bit1 p ih =>
    change 1 + 2 * bitsToNat (encodePosNum p) = (PosNum.bit1 p : ℕ)
    rw [ih, PosNum.cast_bit1]
    ring

private lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (encodeNat n) = n := by
  have h := Num.to_of_nat n
  unfold encodeNat encodeNum
  cases hnum : (n : Num) with
  | zero =>
    rw [hnum] at h
    exact h
  | pos p =>
    rw [hnum] at h
    simpa [← h] using bitsToNat_encodePosNum p

private lemma testBit_bitsToNat (l : List Bool) (i : ℕ) :
    (bitsToNat l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    cases i with
    | zero =>
      simp only [bitsToNat_cons, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    | succ i =>
      simp only [bitsToNat_cons, Nat.testBit_succ, List.getD_cons_succ]
      have hdiv : (b.toNat + 2 * bitsToNat tl) / 2 = bitsToNat tl := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
      exact ih i

private lemma testBit_encodeNat (n i : ℕ) : n.testBit i = (encodeNat n).getD i false := by
  conv_lhs => rw [← bitsToNat_encodeNat n]
  exact testBit_bitsToNat (encodeNat n) i

private def trimTrailingFalse (l : List Bool) : List Bool :=
  (l.reverse.dropWhile (!·)).reverse

private lemma bitsToNat_dropWhile_rev (r : List Bool) :
    bitsToNat (r.dropWhile (!·)).reverse = bitsToNat r.reverse := by
  induction r with
  | nil => rfl
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte, List.reverse_cons,
        bitsToNat_append, bitsToNat_cons, bitsToNat_nil, Bool.toNat_false, mul_zero, add_zero]
      exact ih
    | true =>
      simp

private lemma bitsToNat_trimTrailingFalse (l : List Bool) :
    bitsToNat (trimTrailingFalse l) = bitsToNat l := by
  unfold trimTrailingFalse
  rw [bitsToNat_dropWhile_rev, List.reverse_reverse]

private lemma head_rev_dropWhile_ne_false (r : List Bool) :
    (r.dropWhile (!·)).head? ≠ some false := by
  induction r with
  | nil => simp
  | cons b tl ih =>
    cases b with
    | false => simpa [List.dropWhile_cons] using ih
    | true => simp

private lemma head_rev_encodePosNum_eq_true (p : PosNum) :
    (encodePosNum p).reverse.head? = some true := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons]
    have hne : (encodePosNum p).reverse ≠ [] := by
      simp [encodePosNum_nonempty]
    cases h : (encodePosNum p).reverse with
    | nil => exact absurd h hne
    | cons x xs =>
      rw [h] at ih
      simpa using ih
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons]
    have hne : (encodePosNum p).reverse ≠ [] := by
      simp [encodePosNum_nonempty]
    cases h : (encodePosNum p).reverse with
    | nil => exact absurd h hne
    | cons x xs =>
      rw [h] at ih
      simpa using ih

private lemma head_rev_encodeNat_ne_false (n : ℕ) :
    (encodeNat n).reverse.head? ≠ some false := by
  unfold encodeNat encodeNum
  cases (n : Num) with
  | zero => simp
  | pos p => rw [head_rev_encodePosNum_eq_true p]; simp

private lemma bitsToNat_ne_zero_of_head_rev_ne_false {l : List Bool}
    (hne : l ≠ []) (h : l.reverse.head? ≠ some false) : bitsToNat l ≠ 0 := by
  cases hr : l.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
  | cons x xs =>
    have hx : x = true := by
      cases x with
      | false => simp [hr] at h
      | true => rfl
    subst hx
    have hl : l = xs.reverse ++ [true] := by
      have := congrArg List.reverse hr
      simpa using this
    rw [hl, bitsToNat_append]
    simp [bitsToNat]

private lemma canon_eq_of_bitsToNat {l₁ l₂ : List Bool}
    (h₁ : l₁.reverse.head? ≠ some false) (h₂ : l₂.reverse.head? ≠ some false)
    (heq : bitsToNat l₁ = bitsToNat l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b tl =>
      exact absurd heq.symm (bitsToNat_ne_zero_of_head_rev_ne_false (List.cons_ne_nil _ _) h₂)
  | cons b₁ tl₁ ih =>
    cases l₂ with
    | nil =>
      exact absurd heq (bitsToNat_ne_zero_of_head_rev_ne_false (List.cons_ne_nil _ _) h₁)
    | cons b₂ tl₂ =>
      simp only [bitsToNat_cons] at heq
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp_all <;> omega
      subst hb
      have htl : bitsToNat tl₁ = bitsToNat tl₂ := by omega
      have h1' : tl₁.reverse.head? ≠ some false := by
        cases h : tl₁.reverse with
        | nil => simp
        | cons x xs =>
          simp only [List.reverse_cons, h, List.cons_append, List.head?_cons] at h₁
          simpa using h₁
      have h2' : tl₂.reverse.head? ≠ some false := by
        cases h : tl₂.reverse with
        | nil => simp
        | cons x xs =>
          simp only [List.reverse_cons, h, List.cons_append, List.head?_cons] at h₂
          simpa using h₂
      exact congrArg (List.cons b₁) (ih h1' h2' htl)

private lemma trimTrailingFalse_eq_encodeNat (l : List Bool) :
    trimTrailingFalse l = encodeNat (bitsToNat l) := by
  apply canon_eq_of_bitsToNat
  · unfold trimTrailingFalse
    rw [List.reverse_reverse]
    exact head_rev_dropWhile_ne_false l.reverse
  · exact head_rev_encodeNat_ne_false _
  · rw [bitsToNat_trimTrailingFalse, bitsToNat_encodeNat]

private lemma encodeNat_pow_two (k : ℕ) :
    encodeNat (2 ^ k) = List.replicate k false ++ [true] := by
  have h1 : (List.replicate k false ++ [true]).reverse.head? ≠ some false := by
    simp
  have h2 : bitsToNat (List.replicate k false ++ [true]) = 2 ^ k := by
    rw [bitsToNat_append]
    have hrep : bitsToNat (List.replicate k false) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, bitsToNat_cons, ih]
    rw [hrep, List.length_replicate]
    simp [bitsToNat]
  rw [← h2]
  exact (canon_eq_of_bitsToNat h1 (head_rev_encodeNat_ne_false _)
    (by rw [bitsToNat_encodeNat])).symm

private lemma len_encodeNat_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  rw [OMA.R_opg_p_vs_bpp_R1_H2_R1.len_encodeNat, Nat.size_le]
  exact h

private lemma lt_two_pow_len_encodeNat (n : ℕ) :
    n < 2 ^ (encodeNat n).length := by
  conv_lhs => rw [← bitsToNat_encodeNat n]
  exact bitsToNat_lt_two_pow (encodeNat n)

private lemma len_encodeNat_add_le (a b : ℕ) :
    (encodeNat (a + b)).length ≤ max (encodeNat a).length (encodeNat b).length + 1 := by
  apply len_encodeNat_le_of_lt_pow
  have ha := lt_two_pow_len_encodeNat a
  have hb := lt_two_pow_len_encodeNat b
  set m := max (encodeNat a).length (encodeNat b).length
  have ha' : a < 2 ^ m := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb' : b < 2 ^ m := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ']
  omega

private lemma len_encodeNat_mul_le (a b : ℕ) :
    (encodeNat (a * b)).length ≤ (encodeNat a).length + (encodeNat b).length := by
  apply len_encodeNat_le_of_lt_pow
  rw [pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_len_encodeNat a) (lt_two_pow_len_encodeNat b)

private lemma len_encodeNat_pair_le (a b : ℕ) :
    (encodeNat (Nat.pair a b)).length ≤ 2 * ((encodeNat a).length + (encodeNat b).length) + 2 := by
  apply len_encodeNat_le_of_lt_pow
  have ha := lt_two_pow_len_encodeNat a
  have hb := lt_two_pow_len_encodeNat b
  set M := (encodeNat a).length + (encodeNat b).length
  have ha' : a < 2 ^ M := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
  have hb' : b < 2 ^ M := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  have h1 : 2 ^ M * 2 ^ M = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
  have h2 : 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M) := by rw [pow_add]; ring
  have hge : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by norm_num)
  have hle : 2 ^ M ≤ 2 ^ (2 * M) := by rw [← h1]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold Nat.pair
  split_ifs
  · have hbb : b * b < 2 ^ (2 * M) := by rw [← h1]; exact Nat.mul_lt_mul'' hb' hb'
    omega
  · have haa : a * a < 2 ^ (2 * M) := by rw [← h1]; exact Nat.mul_lt_mul'' ha' ha'
    omega

/-! #### Bitwise addition, subtraction, shift-XOR, and Horner lemmas -/

private def addBit (a b c : Bool) : Bool × Bool :=
  (xor (xor a b) c, (a && b) || (a && c) || (b && c))

private lemma addBit_spec (a b c : Bool) :
    (addBit a b c).1.toNat + 2 * (addBit a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

private def addBitsAux : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, [], b :: bs =>
    let p := addBit false b c
    p.1 :: addBitsAux p.2 [] bs
  | c, a :: as, [] =>
    let p := addBit a false c
    p.1 :: addBitsAux p.2 as []
  | c, a :: as, b :: bs =>
    let p := addBit a b c
    p.1 :: addBitsAux p.2 as bs

private lemma bitsToNat_addBitsAux (c : Bool) (a b : List Bool) :
    bitsToNat (addBitsAux c a b) = bitsToNat a + bitsToNat b + c.toNat := by
  induction a generalizing c b with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [addBitsAux, bitsToNat]
    | cons d ds ih =>
      simp only [addBitsAux, bitsToNat_cons, bitsToNat_nil, ih]
      have h := addBit_spec false d c
      simp only [Bool.toNat_false, zero_add] at h
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addBitsAux, bitsToNat_cons, bitsToNat_nil, ih]
      have h := addBit_spec x false c
      simp only [Bool.toNat_false, add_zero] at h
      omega
    | cons y ys =>
      simp only [addBitsAux, bitsToNat_cons, ih]
      have h := addBit_spec x y c
      omega

private def subBit (a b borrow : Bool) : Bool × Bool :=
  (xor (xor a b) borrow, (!a && b) || (!a && borrow) || (b && borrow))

private lemma subBit_spec (a b borrow : Bool) :
    (subBit a b borrow).1.toNat + b.toNat + borrow.toNat =
      a.toNat + 2 * (subBit a b borrow).2.toNat := by
  cases a <;> cases b <;> cases borrow <;> decide

private def subBitsAux : Bool → List Bool → List Bool → List Bool × Bool
  | br, [], [] => ([], br)
  | br, [], b :: bs =>
    let p := subBit false b br
    let r := subBitsAux p.2 [] bs
    (p.1 :: r.1, r.2)
  | br, a :: as, [] =>
    let p := subBit a false br
    let r := subBitsAux p.2 as []
    (p.1 :: r.1, r.2)
  | br, a :: as, b :: bs =>
    let p := subBit a b br
    let r := subBitsAux p.2 as bs
    (p.1 :: r.1, r.2)

private lemma subBitsAux_spec (br : Bool) (a b : List Bool) :
    bitsToNat (subBitsAux br a b).1 + bitsToNat b + br.toNat =
      bitsToNat a + (subBitsAux br a b).2.toNat * 2 ^ (subBitsAux br a b).1.length := by
  induction a generalizing br b with
  | nil =>
    induction b generalizing br with
    | nil => simp [subBitsAux, bitsToNat]
    | cons d ds ih =>
      simp only [subBitsAux, bitsToNat_cons, bitsToNat_nil, List.length_cons, pow_succ']
      have h1 := ih (subBit false d br).2
      have h2 := subBit_spec false d br
      simp only [bitsToNat_nil, Bool.toNat_false, zero_add] at h1 h2
      have hmul : (subBitsAux (subBit false d br).2 [] ds).2.toNat *
          (2 * 2 ^ (subBitsAux (subBit false d br).2 [] ds).1.length) =
          2 * ((subBitsAux (subBit false d br).2 [] ds).2.toNat *
          2 ^ (subBitsAux (subBit false d br).2 [] ds).1.length) := by ring
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [subBitsAux, bitsToNat_cons, bitsToNat_nil, List.length_cons, pow_succ']
      have h1 := ih (subBit x false br).2 []
      have h2 := subBit_spec x false br
      simp only [bitsToNat_nil, add_zero, Bool.toNat_false] at h1 h2
      have hmul : (subBitsAux (subBit x false br).2 xs []).2.toNat *
          (2 * 2 ^ (subBitsAux (subBit x false br).2 xs []).1.length) =
          2 * ((subBitsAux (subBit x false br).2 xs []).2.toNat *
          2 ^ (subBitsAux (subBit x false br).2 xs []).1.length) := by ring
      omega
    | cons y ys =>
      simp only [subBitsAux, bitsToNat_cons, List.length_cons, pow_succ']
      have h1 := ih (subBit x y br).2 ys
      have h2 := subBit_spec x y br
      have hmul : (subBitsAux (subBit x y br).2 xs ys).2.toNat *
          (2 * 2 ^ (subBitsAux (subBit x y br).2 xs ys).1.length) =
          2 * ((subBitsAux (subBit x y br).2 xs ys).2.toNat *
          2 ^ (subBitsAux (subBit x y br).2 xs ys).1.length) := by ring
      omega

private lemma subBitsAux_snd_eq_lt (a b : List Bool) :
    (subBitsAux false a b).2 = decide (bitsToNat a < bitsToNat b) := by
  have hspec := subBitsAux_spec false a b
  have hlt := bitsToNat_lt_two_pow (subBitsAux false a b).1
  simp only [Bool.toNat_false, add_zero] at hspec
  cases hbr : (subBitsAux false a b).2 with
  | false =>
    rw [hbr] at hspec
    simp only [Bool.toNat_false, zero_mul, add_zero] at hspec
    symm
    exact decide_eq_false (by omega)
  | true =>
    rw [hbr] at hspec
    simp only [Bool.toNat_true, one_mul] at hspec
    symm
    exact decide_eq_true (by omega)

private lemma bitsToNat_subBitsAux_of_ge {a b : List Bool} (h : bitsToNat b ≤ bitsToNat a) :
    bitsToNat (subBitsAux false a b).1 = bitsToNat a - bitsToNat b := by
  have hspec := subBitsAux_spec false a b
  have hbr : (subBitsAux false a b).2 = false := by
    rw [subBitsAux_snd_eq_lt]
    exact decide_eq_false (by omega)
  rw [hbr] at hspec
  simp only [Bool.toNat_false, zero_mul, add_zero] at hspec
  omega

private def padTake (k : ℕ) (l : List Bool) : List Bool :=
  match k with
  | 0 => []
  | k + 1 =>
    match l with
    | [] => false :: padTake k []
    | b :: tl => b :: padTake k tl

private lemma padTake_length (k : ℕ) (l : List Bool) : (padTake k l).length = k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l <;> simp [padTake, ih]

private lemma padTake_getD (k : ℕ) (l : List Bool) (i : ℕ) :
    (padTake k l).getD i false = if i < k then l.getD i false else false := by
  induction k generalizing l i with
  | zero => simp [padTake]
  | succ k ih =>
    cases i with
    | zero =>
      cases l <;> simp [padTake]
    | succ i =>
      cases l with
      | nil =>
        simp only [padTake, List.getD_cons_succ, Nat.succ_lt_succ_iff, ih]
        simp
      | cons b tl =>
        simp only [padTake, List.getD_cons_succ, Nat.succ_lt_succ_iff, ih]

private def xorPad : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, [] => a :: xorPad as []
  | a :: as, b :: bs => xor a b :: xorPad as bs

private lemma xorPad_length (z s : List Bool) : (xorPad z s).length = z.length := by
  induction z generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases s <;> simp [xorPad, ih]

private lemma xorPad_getD (z s : List Bool) (i : ℕ) :
    (xorPad z s).getD i false =
      if i < z.length then xor (z.getD i false) (s.getD i false) else false := by
  induction z generalizing s i with
  | nil => simp [xorPad]
  | cons a as ih =>
    cases i with
    | zero =>
      cases s <;> simp [xorPad]
    | succ i =>
      cases s with
      | nil =>
        simp only [xorPad, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, ih]
        simp
      | cons b bs =>
        simp only [xorPad, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, ih]

private lemma getD_drop (l : List Bool) (d i : ℕ) :
    (l.drop d).getD i false = l.getD (d + i) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma shiftXor_encodeNat (r s k j : ℕ) :
    trimTrailingFalse (xorPad (padTake k (encodeNat r)) ((encodeNat s).drop (j * k))) =
      encodeNat ((r % 2 ^ k) ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) := by
  rw [trimTrailingFalse_eq_encodeNat]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsToNat, xorPad_getD, padTake_length, padTake_getD, getD_drop,
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    ← pow_mul, Nat.testBit_div_two_pow, testBit_encodeNat, testBit_encodeNat]
  by_cases hi : i < k
  · have hidx : i + k * j = j * k + i := by ring
    rw [hidx]
    simp [hi]
  · simp [hi]

/-! #### Horner arithmetic -/

private def hornerPrefix (P : Polynomial ℕ) (D n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => hornerPrefix P D n j * n + P.coeff (D - 1 - j)

private def hornerStep (P : Polynomial ℕ) (D n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => hornerStep P D n j (acc * n + P.coeff j)

private lemma hornerStep_eq (P : Polynomial ℕ) (D n : ℕ) :
    ∀ k acc : ℕ, hornerStep P D n k acc = acc * n ^ k + ∑ i ∈ Finset.range k, P.coeff i * n ^ i := by
  intro k
  induction k with
  | zero => intro acc; simp [hornerStep]
  | succ k ih =>
    intro acc
    simp only [hornerStep, ih, Finset.sum_range_succ]
    ring

private lemma hornerPrefix_eq_hornerStep (P : Polynomial ℕ) (D n : ℕ) :
    ∀ d j : ℕ, j + d = D → hornerStep P D n d (hornerPrefix P D n j) = hornerPrefix P D n D := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have h : j = D := by omega
    subst h
    rfl
  | succ d ih =>
    intro j hj
    have hidx : D - 1 - j = d := by omega
    have hstep : hornerPrefix P D n (j + 1) = hornerPrefix P D n j * n + P.coeff d := by
      simp [hornerPrefix, hidx]
    simp only [hornerStep, ← hstep]
    exact ih (j + 1) (by omega)

private lemma hornerPrefix_D (P : Polynomial ℕ) {D : ℕ} (hD : P.natDegree < D) (n : ℕ) :
    hornerPrefix P D n D = P.eval n := by
  have h := hornerPrefix_eq_hornerStep P D n D 0 (Nat.zero_add D)
  simp only [hornerPrefix, hornerStep_eq, zero_mul, zero_add] at h
  rw [← Polynomial.eval_eq_sum_range' hD] at h
  exact h.symm

private lemma hornerPrefix_le_eval_succ (P : Polynomial ℕ) {D : ℕ} (hD : P.natDegree < D)
    (n j : ℕ) (hj : j ≤ D) :
    hornerPrefix P D n j ≤ P.eval (n + 1) := by
  have h1 : ∀ k, hornerPrefix P D n k ≤ hornerPrefix P D (n + 1) k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      simp only [hornerPrefix]
      exact Nat.add_le_add_right (Nat.mul_le_mul ih (Nat.le_succ n)) _
  have h2 : ∀ a b, a ≤ b → hornerPrefix P D (n + 1) a ≤ hornerPrefix P D (n + 1) b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b _ ih =>
      calc hornerPrefix P D (n + 1) a
          ≤ hornerPrefix P D (n + 1) b := ih
        _ ≤ hornerPrefix P D (n + 1) b * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
        _ ≤ hornerPrefix P D (n + 1) b * (n + 1) + P.coeff (D - 1 - b) := Nat.le_add_right _ _
  calc hornerPrefix P D n j
      ≤ hornerPrefix P D (n + 1) j := h1 j
    _ ≤ hornerPrefix P D (n + 1) D := h2 j D hj
    _ = P.eval (n + 1) := hornerPrefix_D P hD (n + 1)

private lemma coeff_le_eval_succ (P : Polynomial ℕ) (n k : ℕ) :
    P.coeff k ≤ P.eval (n + 1) := by
  by_cases hk : k ≤ P.natDegree
  · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    have hmem : k ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc P.coeff k
        ≤ P.coeff k * (n + 1) ^ k :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n))
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (n + 1) ^ i :=
          Finset.single_le_sum (f := fun i => P.coeff i * (n + 1) ^ i)
            (fun _ _ => Nat.zero_le _) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-! ### Section 2: Structured Stack Program (`SProg`) Compiler to `FinTM2` -/

private inductive Reg
  | wIn
  | regX
  | regS
  | regR
  | uLoop
  | regAns
  | vArg
  | uW
  | uRoot
  | uBit
  | uCand
  | uCnt
  | mA
  | mB
  | mAcc
  | aX
  | aY
  | aOut
  | aFlag
  | t1
  | t2
  deriving DecidableEq

private def regEquivFin : Reg ≃ Fin 21 where
  toFun
    | .wIn => 0 | .regX => 1 | .regS => 2 | .regR => 3 | .uLoop => 4 | .regAns => 5
    | .vArg => 6 | .uW => 7 | .uRoot => 8 | .uBit => 9 | .uCand => 10 | .uCnt => 11
    | .mA => 12 | .mB => 13 | .mAcc => 14 | .aX => 15 | .aY => 16 | .aOut => 17
    | .aFlag => 18 | .t1 => 19 | .t2 => 20
  invFun
    | ⟨0, _⟩ => .wIn | ⟨1, _⟩ => .regX | ⟨2, _⟩ => .regS | ⟨3, _⟩ => .regR | ⟨4, _⟩ => .uLoop
    | ⟨5, _⟩ => .regAns | ⟨6, _⟩ => .vArg | ⟨7, _⟩ => .uW | ⟨8, _⟩ => .uRoot | ⟨9, _⟩ => .uBit
    | ⟨10, _⟩ => .uCand | ⟨11, _⟩ => .uCnt | ⟨12, _⟩ => .mA | ⟨13, _⟩ => .mB | ⟨14, _⟩ => .mAcc
    | ⟨15, _⟩ => .aX | ⟨16, _⟩ => .aY | ⟨17, _⟩ => .aOut | ⟨18, _⟩ => .aFlag | ⟨19, _⟩ => .t1
    | ⟨20, _⟩ => .t2 | ⟨_ + 21, h⟩ => absurd h (by omega)
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype Reg := Fintype.ofEquiv (Fin 21) regEquivFin.symm

private inductive SProg : Type
  | skip
  | pushMany (r : Reg) (bs : List Bool)
  | seq (p₁ p₂ : SProg)
  | popBranch (r : Reg) (onNil onFalse onTrue : SProg)
  | whilePop (r : Reg) (onFalse onTrue : SProg)
  | callV (argReg : Reg) (onFalse onTrue : SProg)

private def SLabel : SProg → Type
  | .skip => Empty
  | .pushMany _ _ => Unit
  | .seq p₁ p₂ => SLabel p₁ ⊕ SLabel p₂
  | .popBranch _ p0 pF pT => Unit ⊕ SLabel p0 ⊕ SLabel pF ⊕ SLabel pT
  | .whilePop _ pF pT => Unit ⊕ SLabel pF ⊕ SLabel pT
  | .callV _ pF pT => Bool ⊕ SLabel pF ⊕ SLabel pT

private instance instFintypeSLabel : (p : SProg) → Fintype (SLabel p)
  | .skip => inferInstanceAs (Fintype Empty)
  | .pushMany _ _ => inferInstanceAs (Fintype Unit)
  | .seq p₁ p₂ => @instFintypeSum _ _ (instFintypeSLabel p₁) (instFintypeSLabel p₂)
  | .popBranch _ p0 pF pT =>
    @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (instFintypeSLabel p0)
        (@instFintypeSum _ _ (instFintypeSLabel pF) (instFintypeSLabel pT)))
  | .whilePop _ pF pT =>
    @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (instFintypeSLabel pF) (instFintypeSLabel pT))
  | .callV _ pF pT =>
    @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (instFintypeSLabel pF) (instFintypeSLabel pT))

private def entry {L : Type} : (p : SProg) → (SLabel p → L) → Option L → Option L
  | .skip, _, cont => cont
  | .pushMany _ _, emb, _ => some (emb ())
  | .seq p₁ p₂, emb, cont => entry p₁ (emb ∘ Sum.inl) (entry p₂ (emb ∘ Sum.inr) cont)
  | .popBranch _ _ _ _, emb, _ => some (emb (.inl ()))
  | .whilePop _ _ _, emb, _ => some (emb (.inl ()))
  | .callV _ _ _, emb, _ => some (emb (.inl false))

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => TM2.Stmt.push k (fun _ => x) (pushList k xs q)

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev liftΓ (tm : FinTM2) : tm.K ⊕ Reg → Type :=
  Sum.rec tm.Γ (fun _ => Bool)

private abbrev Liftσ (tm : FinTM2) (L : Type) : Type :=
  tm.σ × Option Bool × Option L

private def liftStmt (tm : FinTM2) (L : Type) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (tm.Λ ⊕ Option L) (Liftσ tm L)
  | .push s f q => .push (.inl s) (fun v => f v.1) (liftStmt tm L q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm L q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm L q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm L q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm L q₁) (liftStmt tm L q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun v => .inr v.2.2)

private def compile {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    {L : Type} :
    (p : SProg) → (SLabel p → L) → Option L → SLabel p →
      TM2.Stmt (liftΓ c.tm) (c.tm.Λ ⊕ Option L) (Liftσ c.tm L)
  | .skip, _, _, e => e.elim
  | .pushMany r bs, _, cont, () =>
    pushList (.inr r) bs.reverse (.goto (fun _ => .inr cont))
  | .seq p₁ p₂, emb, cont, .inl l₁ =>
    compile c p₁ (emb ∘ Sum.inl) (entry p₂ (emb ∘ Sum.inr) cont) l₁
  | .seq _ p₂, emb, cont, .inr l₂ =>
    compile c p₂ (emb ∘ Sum.inr) cont l₂
  | .popBranch r p0 pF pT, emb, cont, .inl () =>
    .pop (.inr r) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.branch (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr (entry pT (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) cont)))
          (.goto (fun _ => .inr (entry pF (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) cont))))
        (.goto (fun _ => .inr (entry p0 (emb ∘ Sum.inr ∘ Sum.inl) cont))))
  | .popBranch _ p0 _ _, emb, cont, .inr (.inl l0) =>
    compile c p0 (emb ∘ Sum.inr ∘ Sum.inl) cont l0
  | .popBranch _ _ pF _, emb, cont, .inr (.inr (.inl lF)) =>
    compile c pF (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) cont lF
  | .popBranch _ _ _ pT, emb, cont, .inr (.inr (.inr lT)) =>
    compile c pT (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) cont lT
  | .whilePop r pF pT, emb, cont, .inl () =>
    .pop (.inr r) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.branch (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr (entry pT (emb ∘ Sum.inr ∘ Sum.inr) (some (emb (.inl ()))))))
          (.goto (fun _ => .inr (entry pF (emb ∘ Sum.inr ∘ Sum.inl) (some (emb (.inl ())))))))
        (.goto (fun _ => .inr cont)))
  | .whilePop _ pF _, emb, _, .inr (.inl lF) =>
    compile c pF (emb ∘ Sum.inr ∘ Sum.inl) (some (emb (.inl ()))) lF
  | .whilePop _ _ pT, emb, _, .inr (.inr lT) =>
    compile c pT (emb ∘ Sum.inr ∘ Sum.inr) (some (emb (.inl ()))) lT
  | .callV argReg _ _, emb, _, .inl false =>
    .pop (.inr argReg) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inl c.tm.k₀) (fun v => c.inputAlphabet.invFun (v.2.1.getD false))
          (.goto (fun _ => .inr (some (emb (.inl false))))))
        (.load (fun _ => (c.tm.initialState, none, some (emb (.inl true))))
          (.goto (fun _ => .inl c.tm.main))))
  | .callV _ pF pT, emb, cont, .inl true =>
    .pop (.inl c.tm.k₁) (fun v o => (v.1, o.map c.outputAlphabet, none))
      (.branch (fun v => v.2.1 == some true)
        (.goto (fun _ => .inr (entry pT (emb ∘ Sum.inr ∘ Sum.inr) cont)))
        (.goto (fun _ => .inr (entry pF (emb ∘ Sum.inr ∘ Sum.inl) cont))))
  | .callV _ pF _, emb, cont, .inr (.inl lF) =>
    compile c pF (emb ∘ Sum.inr ∘ Sum.inl) cont lF
  | .callV _ _ pT, emb, cont, .inr (.inr lT) =>
    compile c pT (emb ∘ Sum.inr ∘ Sum.inr) cont lT

private abbrev compileTM {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) : FinTM2 where
  K := c.tm.K ⊕ Reg
  kDecidableEq := inferInstance
  kFin := @instFintypeSum c.tm.K Reg c.tm.kFin inferInstance
  k₀ := .inr .wIn
  k₁ := .inr .wIn
  Γ := liftΓ c.tm
  Λ := c.tm.Λ ⊕ Option (SLabel root)
  main := .inr (entry root id none)
  ΛFin := @instFintypeSum c.tm.Λ (Option (SLabel root)) c.tm.ΛFin inferInstance
  σ := Liftσ c.tm (SLabel root)
  initialState := (c.tm.initialState, none, none)
  σFin := @instFintypeProd c.tm.σ (Option Bool × Option (SLabel root)) c.tm.σFin inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => liftStmt c.tm (SLabel root) (c.tm.m l)
    | .inr (some l) => compile c root id none l
    | .inr none => .load (fun _ => (c.tm.initialState, none, none)) .halt

private def Runs (tm : FinTM2) (c₁ c₂ : tm.Cfg) (bound : ℕ) : Prop :=
  ∃ steps ≤ bound, (flip bind tm.step)^[steps] (some c₁) = some c₂

private lemma Runs.refl {tm : FinTM2} (c : tm.Cfg) : Runs tm c c 0 :=
  ⟨0, le_rfl, rfl⟩

private lemma Runs.one {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    Runs tm c₁ c₂ 1 :=
  ⟨1, le_rfl, h⟩

private lemma Runs.trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {b₁ b₂ : ℕ}
    (r₁ : Runs tm c₁ c₂ b₁) (r₂ : Runs tm c₂ c₃ b₂) : Runs tm c₁ c₃ (b₁ + b₂) := by
  rcases r₁ with ⟨s₁, hle₁, hev₁⟩
  rcases r₂ with ⟨s₂, hle₂, hev₂⟩
  refine ⟨s₁ + s₂, Nat.add_le_add hle₁ hle₂, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, hev₁, hev₂]

private lemma Runs.weaken {tm : FinTM2} {c₁ c₂ : tm.Cfg} {b₁ b₂ : ℕ}
    (r : Runs tm c₁ c₂ b₁) (h : b₁ ≤ b₂) : Runs tm c₁ c₂ b₂ := by
  rcases r with ⟨s, hle, hev⟩
  exact ⟨s, le_trans hle h, hev⟩

private def mkStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : Reg → List Bool) :
    ∀ s', List (liftΓ tm s')
  | .inl s => S s
  | .inr r => st r

private lemma update_mkStk_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : Reg → List Bool)
    (s : tm.K) (xs : List (tm.Γ s)) :
    Function.update (mkStk tm S st) (.inl s) xs = mkStk tm (Function.update S s xs) st := by
  funext s'
  rcases s' with j | r
  · by_cases h : j = s
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]

private lemma update_mkStk_inr (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : Reg → List Bool)
    (r : Reg) (xs : List Bool) :
    Function.update (mkStk tm S st) (.inr r) xs = mkStk tm S (Function.update st r xs) := by
  funext s'
  rcases s' with j | r'
  · simp [mkStk]
  · by_cases h : r' = r
    · subst h; simp [mkStk]
    · simp [mkStk, h]

private def singleK₀ (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ s, List (tm.Γ s) :=
  Function.update (fun _ => []) tm.k₀ w

private lemma singleK₀_eq_initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w = (initList tm w).stk := by
  funext s
  dsimp only [singleK₀, initList]
  by_cases h : s = tm.k₀
  · subst h; rw [Function.update_self, dif_pos rfl]; rfl
  · rw [Function.update_of_ne h, dif_neg h]

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]; rw [dif_pos rfl]; rfl

private lemma update_haltList_stk_nil (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    Function.update (haltList tm s).stk tm.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]
    dsimp only [haltList]
    rw [dif_neg h]

private def progCfg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (lbl : Option (SLabel root))
    (ob : Option Bool) (ret : Option (SLabel root))
    (S : ∀ s, List (c.tm.Γ s)) (st : Reg → List Bool) : (compileTM c root).Cfg where
  l := some (.inr lbl)
  var := (c.tm.initialState, ob, ret)
  stk := mkStk c.tm S st

private def liftCfg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (ret : Option (SLabel root))
    (st : Reg → List Bool) (cfg : c.tm.Cfg) : (compileTM c root).Cfg where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr ret)
  var := (cfg.var, none, ret)
  stk := mkStk c.tm cfg.stk st

private lemma stepAux_liftStmt {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (ret : Option (SLabel root)) (st : Reg → List Bool)
    (stmt : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ) (S : ∀ s, List (c.tm.Γ s)) :
    TM2.stepAux (liftStmt c.tm (SLabel root) stmt) (v, none, ret) (mkStk c.tm S st) =
      liftCfg c root ret st (TM2.stepAux stmt v S) := by
  induction stmt generalizing v S with
  | push s f q' ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, update_mkStk_inl]
    exact ih v (Function.update S s (f v :: S s))
  | peek s f q' ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f v (S s).head?) S
  | pop s f q' ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, update_mkStk_inl]
    exact ih (f v (S s).head?) (Function.update S s (S s).tail)
  | load f q' ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma step_liftCfg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (ret : Option (SLabel root)) (st : Reg → List Bool)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (compileTM c root).step (liftCfg c root ret st cfg) = some (liftCfg c root ret st cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c root ret st (c.tm.m l) v S)

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_liftCfg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (ret : Option (SLabel root)) (st : Reg → List Bool) (n : ℕ)
    {cfg cfg' : c.tm.Cfg} (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (compileTM c root).step)^[n] (some (liftCfg c root ret st cfg)) =
      some (liftCfg c root ret st cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c.tm.step)^[n] (c.tm.step cfg) = some cfg' at h
    cases hstep : c.tm.step cfg with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (compileTM c root).step)^[n]
        ((compileTM c root).step (liftCfg c root ret st cfg)) = _
      rw [step_liftCfg c root ret st hstep]
      exact ih h

private def Embedded {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root p : SProg) (emb : SLabel p → SLabel root) (cont : Option (SLabel root)) : Prop :=
  ∀ l : SLabel p, compile c root id none (emb l) = compile c p emb cont l

private def Spec {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root p : SProg) (st₁ st₂ : Reg → List Bool) (bound : ℕ) : Prop :=
  ∀ (emb : SLabel p → SLabel root) (cont : Option (SLabel root))
    (ob : Option Bool) (ret : Option (SLabel root)),
    Embedded c root p emb cont →
    ∃ ob' ret',
      Runs (compileTM c root)
        (progCfg c root (entry p emb cont) ob ret (fun _ => []) st₁)
        (progCfg c root cont ob' ret' (fun _ => []) st₂)
        bound

private lemma Spec.weaken {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p : SProg} {st₁ st₂ : Reg → List Bool} {b₁ b₂ : ℕ}
    (h : Spec c root p st₁ st₂ b₁) (hle : b₁ ≤ b₂) : Spec c root p st₁ st₂ b₂ := by
  intro emb cont ob ret hemb
  rcases h emb cont ob ret hemb with ⟨ob', ret', hr⟩
  exact ⟨ob', ret', hr.weaken hle⟩

private lemma Spec.congr {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p : SProg} {st₁ st₁' st₂ st₂' : Reg → List Bool} {b : ℕ}
    (h₁ : st₁ = st₁') (h₂ : st₂ = st₂') (h : Spec c root p st₁ st₂ b) :
    Spec c root p st₁' st₂' b := by
  subst h₁; subst h₂; exact h

private lemma Spec.skip {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (st : Reg → List Bool) :
    Spec c root .skip st st 0 := by
  intro emb cont ob ret _
  exact ⟨ob, ret, Runs.refl _⟩

private lemma Spec.pushMany {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (r : Reg) (bs : List Bool) (st : Reg → List Bool) :
    Spec c root (.pushMany r bs) st (Function.update st r (bs ++ st r)) 1 := by
  intro emb cont ob ret hemb
  refine ⟨ob, ret, Runs.one ?_⟩
  simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (), compile, stepAux_pushList,
    List.reverse_reverse, mkStk, update_mkStk_inr, TM2.stepAux]
  rfl

private lemma Spec.seq {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p₁ p₂ : SProg} {st₁ st₂ st₃ : Reg → List Bool} {b₁ b₂ : ℕ}
    (h₁ : Spec c root p₁ st₁ st₂ b₁) (h₂ : Spec c root p₂ st₂ st₃ b₂) :
    Spec c root (.seq p₁ p₂) st₁ st₃ (b₁ + b₂) := by
  intro emb cont ob ret hemb
  have hemb₁ : Embedded c root p₁ (emb ∘ Sum.inl) (entry p₂ (emb ∘ Sum.inr) cont) :=
    fun l => hemb (.inl l)
  have hemb₂ : Embedded c root p₂ (emb ∘ Sum.inr) cont :=
    fun l => hemb (.inr l)
  rcases h₁ (emb ∘ Sum.inl) (entry p₂ (emb ∘ Sum.inr) cont) ob ret hemb₁ with ⟨ob₁, ret₁, hr₁⟩
  rcases h₂ (emb ∘ Sum.inr) cont ob₁ ret₁ hemb₂ with ⟨ob₂, ret₂, hr₂⟩
  exact ⟨ob₂, ret₂, hr₁.trans hr₂⟩

private lemma Spec.popBranch_nil {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p0 pF pT : SProg} {r : Reg} {st st' : Reg → List Bool} {b : ℕ}
    (hr : st r = []) (h0 : Spec c root p0 st st' b) :
    Spec c root (.popBranch r p0 pF pT) st st' (b + 1) := by
  intro emb cont ob ret hemb
  have hemb0 : Embedded c root p0 (emb ∘ Sum.inr ∘ Sum.inl) cont :=
    fun l => hemb (.inr (.inl l))
  have hstep : (compileTM c root).step
      (progCfg c root (entry (.popBranch r p0 pF pT) emb cont) ob ret (fun _ => []) st) =
      some (progCfg c root (entry p0 (emb ∘ Sum.inr ∘ Sum.inl) cont) none ret (fun _ => []) st) := by
    simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
      hr, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_inr]
    rw [show Function.update st r [] = st by rw [← hr, Function.update_eq_self]]
    rfl
  rcases h0 (emb ∘ Sum.inr ∘ Sum.inl) cont none ret hemb0 with ⟨ob', ret', hrun⟩
  exact ⟨ob', ret', ((Runs.one hstep).trans hrun).weaken (by omega)⟩

private lemma Spec.popBranch_cons_false {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p0 pF pT : SProg} {r : Reg} {st st' : Reg → List Bool} {tl : List Bool} {b : ℕ}
    (hr : st r = false :: tl) (hF : Spec c root pF (Function.update st r tl) st' b) :
    Spec c root (.popBranch r p0 pF pT) st st' (b + 1) := by
  intro emb cont ob ret hemb
  have hembF : Embedded c root pF (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) cont :=
    fun l => hemb (.inr (.inr (.inl l)))
  have hstep : (compileTM c root).step
      (progCfg c root (entry (.popBranch r p0 pF pT) emb cont) ob ret (fun _ => []) st) =
      some (progCfg c root (entry pF (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) cont)
        (some false) ret (fun _ => []) (Function.update st r tl)) := by
    simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
      hr, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
      Bool.cond_false, update_mkStk_inr]
    rfl
  rcases hF (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) cont (some false) ret hembF with ⟨ob', ret', hrun⟩
  exact ⟨ob', ret', ((Runs.one hstep).trans hrun).weaken (by omega)⟩

private lemma Spec.popBranch_cons_true {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root p0 pF pT : SProg} {r : Reg} {st st' : Reg → List Bool} {tl : List Bool} {b : ℕ}
    (hr : st r = true :: tl) (hT : Spec c root pT (Function.update st r tl) st' b) :
    Spec c root (.popBranch r p0 pF pT) st st' (b + 1) := by
  intro emb cont ob ret hemb
  have hembT : Embedded c root pT (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) cont :=
    fun l => hemb (.inr (.inr (.inr l)))
  have hstep : (compileTM c root).step
      (progCfg c root (entry (.popBranch r p0 pF pT) emb cont) ob ret (fun _ => []) st) =
      some (progCfg c root (entry pT (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) cont)
        (some true) ret (fun _ => []) (Function.update st r tl)) := by
    simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
      hr, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
      update_mkStk_inr]
    rfl
  rcases hT (emb ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) cont (some true) ret hembT with ⟨ob', ret', hrun⟩
  exact ⟨ob', ret', ((Runs.one hstep).trans hrun).weaken (by omega)⟩

private lemma Spec.whilePop_nil {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root pF pT : SProg} {r : Reg} {st : Reg → List Bool}
    (hr : st r = []) :
    Spec c root (.whilePop r pF pT) st st 1 := by
  intro emb cont ob ret hemb
  refine ⟨none, ret, Runs.one ?_⟩
  simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
    hr, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_inr]
  rw [show Function.update st r [] = st by rw [← hr, Function.update_eq_self]]
  rfl

private lemma Spec.whilePop_cons_false {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root pF pT : SProg} {r : Reg} {st st₁ st₂ : Reg → List Bool} {tl : List Bool} {b₁ b₂ : ℕ}
    (hr : st r = false :: tl)
    (hF : Spec c root pF (Function.update st r tl) st₁ b₁)
    (hrest : Spec c root (.whilePop r pF pT) st₁ st₂ b₂) :
    Spec c root (.whilePop r pF pT) st st₂ (b₁ + b₂ + 1) := by
  intro emb cont ob ret hemb
  have hembF : Embedded c root pF (emb ∘ Sum.inr ∘ Sum.inl) (some (emb (.inl ()))) :=
    fun l => hemb (.inr (.inl l))
  have hstep : (compileTM c root).step
      (progCfg c root (entry (.whilePop r pF pT) emb cont) ob ret (fun _ => []) st) =
      some (progCfg c root (entry pF (emb ∘ Sum.inr ∘ Sum.inl) (some (emb (.inl ()))))
        (some false) ret (fun _ => []) (Function.update st r tl)) := by
    simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
      hr, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
      Bool.cond_false, update_mkStk_inr]
    rfl
  rcases hF (emb ∘ Sum.inr ∘ Sum.inl) (some (emb (.inl ()))) (some false) ret hembF with
    ⟨ob₁, ret₁, hr₁⟩
  rcases hrest emb cont ob₁ ret₁ hemb with ⟨ob₂, ret₂, hr₂⟩
  exact ⟨ob₂, ret₂, (((Runs.one hstep).trans hr₁).trans hr₂).weaken (by omega)⟩

private lemma Spec.whilePop_cons_true {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root pF pT : SProg} {r : Reg} {st st₁ st₂ : Reg → List Bool} {tl : List Bool} {b₁ b₂ : ℕ}
    (hr : st r = true :: tl)
    (hT : Spec c root pT (Function.update st r tl) st₁ b₁)
    (hrest : Spec c root (.whilePop r pF pT) st₁ st₂ b₂) :
    Spec c root (.whilePop r pF pT) st st₂ (b₁ + b₂ + 1) := by
  intro emb cont ob ret hemb
  have hembT : Embedded c root pT (emb ∘ Sum.inr ∘ Sum.inr) (some (emb (.inl ()))) :=
    fun l => hemb (.inr (.inr l))
  have hstep : (compileTM c root).step
      (progCfg c root (entry (.whilePop r pF pT) emb cont) ob ret (fun _ => []) st) =
      some (progCfg c root (entry pT (emb ∘ Sum.inr ∘ Sum.inr) (some (emb (.inl ()))))
        (some true) ret (fun _ => []) (Function.update st r tl)) := by
    simp only [FinTM2.step, TM2.step, progCfg, entry, hemb (.inl ()), compile, TM2.stepAux, mkStk,
      hr, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
      update_mkStk_inr]
    rfl
  rcases hT (emb ∘ Sum.inr ∘ Sum.inr) (some (emb (.inl ()))) (some true) ret hembT with
    ⟨ob₁, ret₁, hr₁⟩
  rcases hrest emb cont ob₁ ret₁ hemb with ⟨ob₂, ret₂, hr₂⟩
  exact ⟨ob₂, ret₂, (((Runs.one hstep).trans hr₁).trans hr₂).weaken (by omega)⟩

private lemma run_callV_load {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root pF pT : SProg) (argReg : Reg)
    (emb : SLabel (.callV argReg pF pT) → SLabel root) (cont : Option (SLabel root))
    (hemb : Embedded c root (.callV argReg pF pT) emb cont)
    (st : Reg → List Bool) (l : List Bool) (acc : List (c.tm.Γ c.tm.k₀))
    (ob : Option Bool) (ret : Option (SLabel root)) :
    Runs (compileTM c root)
      (progCfg c root (some (emb (.inl false))) ob ret
        (singleK₀ c.tm acc) (Function.update st argReg l))
      (liftCfg c root (some (emb (.inl true))) (Function.update st argReg [])
        (initList c.tm (l.reverse.map c.inputAlphabet.invFun ++ acc)))
      (l.length + 1) := by
  induction l generalizing acc ob with
  | nil =>
    refine Runs.one ?_
    simp only [FinTM2.step, TM2.step, progCfg, hemb (.inl false), compile, TM2.stepAux, mkStk,
      Function.update_self, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, Function.update_idem, List.reverse_nil, List.map_nil, List.nil_append]
    congr 1
    simp only [liftCfg, initList, singleK₀_eq_initList_stk]
  | cons b tl ih =>
    have hstep : (compileTM c root).step
        (progCfg c root (some (emb (.inl false))) ob ret
          (singleK₀ c.tm acc) (Function.update st argReg (b :: tl))) =
        some (progCfg c root (some (emb (.inl false))) (some b) ret
          (singleK₀ c.tm (c.inputAlphabet.invFun b :: acc)) (Function.update st argReg tl)) := by
      simp only [FinTM2.step, TM2.step, progCfg, hemb (.inl false), compile, TM2.stepAux, mkStk,
        Function.update_self, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, update_mkStk_inl, Function.update_idem]
      simp [singleK₀]
      rfl
    have hrest := ih (c.inputAlphabet.invFun b :: acc) (some b)
    rw [show tl.reverse.map c.inputAlphabet.invFun ++ c.inputAlphabet.invFun b :: acc =
        (b :: tl).reverse.map c.inputAlphabet.invFun ++ acc by simp] at hrest
    exact ((Runs.one hstep).trans hrest).weaken (by simp; omega)

private lemma Spec.callV {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root pF pT : SProg} {argReg : Reg} {st st' : Reg → List Bool} {n b : ℕ}
    (harg : st argReg = (encodeNat n).reverse)
    (hbranch : if V' n then Spec c root pT (Function.update st argReg []) st' b
               else Spec c root pF (Function.update st argReg []) st' b) :
    Spec c root (.callV argReg pF pT) st st'
      ((encodeNat n).length + 1 + c.time.eval (encodeNat n).length + 1 + b) := by
  intro emb cont ob ret hemb
  have hst_eq : Function.update st argReg (encodeNat n).reverse = st := by
    rw [← harg, Function.update_eq_self]
  have hnil : singleK₀ c.tm [] = fun _ => [] := by
    funext s
    by_cases h : s = c.tm.k₀
    · subst h; simp [singleK₀]
    · simp [singleK₀, h]
  have hload := run_callV_load c root pF pT argReg emb cont hemb st (encodeNat n).reverse [] ob ret
  rw [hst_eq, hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at hload
  have hV := c.outputsFun n
  have hsim : Runs (compileTM c root)
      (liftCfg c root (some (emb (.inl true))) (Function.update st argReg [])
        (initList c.tm ((encodeNat n).map c.inputAlphabet.invFun)))
      (liftCfg c root (some (emb (.inl true))) (Function.update st argReg [])
        (haltList c.tm [c.outputAlphabet.invFun (V' n)]))
      (c.time.eval (encodeNat n).length) := by
    refine ⟨hV.steps, hV.steps_le_m, ?_⟩
    exact iterate_liftCfg c root (some (emb (.inl true))) (Function.update st argReg [])
      hV.steps hV.evals_in_steps
  have hpost : (compileTM c root).step
      (liftCfg c root (some (emb (.inl true))) (Function.update st argReg [])
        (haltList c.tm [c.outputAlphabet.invFun (V' n)])) =
      some (progCfg c root
        (if V' n then entry pT (emb ∘ Sum.inr ∘ Sum.inr) cont
         else entry pF (emb ∘ Sum.inr ∘ Sum.inl) cont)
        (some (V' n)) none (fun _ => []) (Function.update st argReg [])) := by
    simp only [FinTM2.step, TM2.step, liftCfg, progCfg]
    change some (TM2.stepAux (compile c root id none (emb (.inl true)))
      (c.tm.initialState, none, some (emb (.inl true)))
      (mkStk c.tm (haltList c.tm [c.outputAlphabet.invFun (V' n)]).stk
        (Function.update st argReg []))) = _
    rw [hemb (.inl true)]
    simp only [compile, TM2.stepAux, mkStk, haltList_stk_self, List.head?_cons, List.tail_cons,
      Option.map_some, update_mkStk_inl, update_haltList_stk_nil]
    have hinv : c.outputAlphabet (c.outputAlphabet.invFun (V' n)) = V' n :=
      c.outputAlphabet.right_inv (V' n)
    rw [hinv]
    cases V' n <;> rfl
  have h123 := (hload.trans hsim).trans (Runs.one hpost)
  cases hVn : V' n with
  | false =>
    simp only [hVn, Bool.false_eq_true, ↓reduceIte] at hbranch h123
    have hembF : Embedded c root pF (emb ∘ Sum.inr ∘ Sum.inl) cont :=
      fun l => hemb (.inr (.inl l))
    rcases hbranch (emb ∘ Sum.inr ∘ Sum.inl) cont (some false) none hembF with ⟨ob', ret', hrun⟩
    exact ⟨ob', ret', h123.trans hrun⟩
  | true =>
    simp only [hVn, ↓reduceIte] at hbranch h123
    have hembT : Embedded c root pT (emb ∘ Sum.inr ∘ Sum.inr) cont :=
      fun l => hemb (.inr (.inr l))
    rcases hbranch (emb ∘ Sum.inr ∘ Sum.inr) cont (some true) none hembT with ⟨ob', ret', hrun⟩
    exact ⟨ob', ret', h123.trans hrun⟩

/-! ### Section 3: Reusable `SProg` leaf combinators and binary arithmetic (`add`, `sub`, `mul`) -/

private def push1 (r : Reg) (b : Bool) : SProg := .pushMany r [b]
private def popDrop (r : Reg) : SProg := .popBranch r .skip .skip .skip
private def drain (r : Reg) : SProg := .whilePop r .skip .skip
private def moveRev (src dst : Reg) : SProg := .whilePop src (push1 dst false) (push1 dst true)
private def move (src dst tmp : Reg) : SProg := .seq (moveRev src tmp) (moveRev tmp dst)
private def copy (src dst tmp : Reg) : SProg :=
  .seq (moveRev src tmp)
    (.whilePop tmp (.seq (push1 src false) (push1 dst false))
                   (.seq (push1 src true) (push1 dst true)))

private def trimRev (src dst flag : Reg) : SProg :=
  .seq
    (.whilePop src
      (.popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
      (.seq (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
            (push1 dst true)))
    (popDrop flag)

private lemma Spec.push1 {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (r : Reg) (b : Bool) (st : Reg → List Bool) :
    Spec c root (push1 r b) st (Function.update st r (b :: st r)) 1 :=
  Spec.pushMany r [b] st

private lemma spec_popDrop_nil {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} {r : Reg} {st : Reg → List Bool} (hr : st r = []) :
    Spec c root (popDrop r) st st 1 :=
  Spec.popBranch_nil hr (Spec.skip st)

private lemma spec_popDrop_cons {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} {r : Reg} {st : Reg → List Bool} {b : Bool} {tl : List Bool}
    (hr : st r = b :: tl) :
    Spec c root (popDrop r) st (Function.update st r tl) 1 := by
  cases b with
  | false => exact Spec.popBranch_cons_false hr (Spec.skip _)
  | true => exact Spec.popBranch_cons_true hr (Spec.skip _)

private lemma spec_drain {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (r : Reg) (st : Reg → List Bool) (l : List Bool) (hr : st r = l) :
    Spec c root (drain r) st (Function.update st r []) (l.length + 1) := by
  induction l generalizing st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root) (pF := .skip) (pT := .skip) hr
    exact h.congr rfl (by rw [← hr, Function.update_eq_self])
  | cons b tl ih =>
    have hrest := ih (Function.update st r tl) (Function.update_self r tl st)
    rw [Function.update_idem] at hrest
    cases b with
    | false =>
      exact (Spec.whilePop_cons_false hr (Spec.skip _) hrest).weaken (by simp)
    | true =>
      exact (Spec.whilePop_cons_true hr (Spec.skip _) hrest).weaken (by simp)

private lemma spec_moveRev_aux {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst : Reg) (hne : src ≠ dst)
    (st : Reg → List Bool) (l acc : List Bool) (hs : st src = l) (hd : st dst = acc) :
    Spec c root (moveRev src dst) st
      (Function.update (Function.update st src []) dst (l.reverse ++ acc))
      (2 * l.length + 1) := by
  induction l generalizing st acc with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := push1 dst false) (pT := push1 dst true) hs
    refine h.congr rfl ?_
    simp only [List.reverse_nil, List.nil_append]
    rw [← hs, Function.update_eq_self, ← hd, Function.update_eq_self]
  | cons b tl ih =>
    let st₁ := Function.update st src tl
    have h1 : Spec c root (push1 dst b) st₁ (Function.update st₁ dst (b :: acc)) 1 := by
      have hp := Spec.push1 (c := c) (root := root) dst b st₁
      have hst1d : st₁ dst = acc := by simp [st₁, hne.symm, hd]
      rwa [hst1d] at hp
    let st₂ := Function.update st₁ dst (b :: acc)
    have hst2s : st₂ src = tl := by simp [st₂, st₁, hne]
    have hst2d : st₂ dst = b :: acc := by simp [st₂]
    have hrest := ih st₂ (b :: acc) hst2s hst2d
    have hfin : Function.update (Function.update st₂ src []) dst (tl.reverse ++ b :: acc) =
        Function.update (Function.update st src []) dst ((b :: tl).reverse ++ acc) := by
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp [st₂, st₁]
      · by_cases hrs : r = src
        · subst hrs; simp [st₂, st₁, hrd]
        · simp [st₂, st₁, hrd, hrs]
    rw [hfin] at hrest
    cases b with
    | false => exact (Spec.whilePop_cons_false hs h1 hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hs h1 hrest).weaken (by simp; omega)

private lemma spec_moveRev {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst : Reg) (hne : src ≠ dst)
    (st : Reg → List Bool) (l : List Bool) (hs : st src = l) (hd : st dst = []) :
    Spec c root (moveRev src dst) st
      (Function.update (Function.update st src []) dst l.reverse)
      (2 * l.length + 1) := by
  simpa using spec_moveRev_aux (c := c) (root := root) src dst hne st l [] hs hd

private lemma spec_move {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst tmp : Reg)
    (h1 : src ≠ tmp) (h2 : tmp ≠ dst) (h3 : src ≠ dst)
    (st : Reg → List Bool) (l : List Bool)
    (hs : st src = l) (hd : st dst = []) (ht : st tmp = []) :
    Spec c root (move src dst tmp) st
      (Function.update (Function.update st src []) dst l)
      (4 * l.length + 2) := by
  have p1 := spec_moveRev (c := c) (root := root) src tmp h1 st l hs ht
  let st₁ := Function.update (Function.update st src []) tmp l.reverse
  have hst1t : st₁ tmp = l.reverse := by simp [st₁]
  have hst1d : st₁ dst = [] := by simp [st₁, h2.symm, h3.symm, hd]
  have p2 := spec_moveRev (c := c) (root := root) tmp dst h2 st₁ l.reverse hst1t hst1d
  have hfin : Function.update (Function.update st₁ tmp []) dst l.reverse.reverse =
      Function.update (Function.update st src []) dst l := by
    funext r
    by_cases hrd : r = dst
    · subst hrd; simp [st₁]
    · by_cases hrt : r = tmp
      · subst hrt; simp [st₁, h1.symm, hrd, ht]
      · by_cases hrs : r = src
        · subst hrs; simp [st₁, hrd, hrt]
        · simp [st₁, hrd, hrt, hrs]
  exact ((p1.seq p2).congr rfl hfin).weaken (by simp; omega)

private lemma spec_copy_loop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst tmp : Reg)
    (h1 : tmp ≠ src) (h2 : tmp ≠ dst) (h3 : src ≠ dst)
    (st : Reg → List Bool) (l accS accD : List Bool)
    (ht : st tmp = l) (hs : st src = accS) (hd : st dst = accD) :
    Spec c root
      (.whilePop tmp (.seq (push1 src false) (push1 dst false))
                     (.seq (push1 src true) (push1 dst true)))
      st
      (Function.update (Function.update (Function.update st tmp []) src (l.reverse ++ accS))
        dst (l.reverse ++ accD))
      (3 * l.length + 1) := by
  induction l generalizing st accS accD with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 src false) (push1 dst false))
      (pT := .seq (push1 src true) (push1 dst true)) ht
    refine h.congr rfl ?_
    funext r
    by_cases hrd : r = dst
    · subst hrd; simp [hd]
    · by_cases hrs : r = src
      · subst hrs; simp [hrd, hs]
      · by_cases hrt : r = tmp
        · subst hrt; simp [hrd, hrs, ht]
        · simp [hrd, hrs, hrt]
  | cons b tl ih =>
    let st₁ := Function.update st tmp tl
    have hps := Spec.push1 (c := c) (root := root) src b st₁
    have hst1s : st₁ src = accS := by simp [st₁, h1.symm, hs]
    rw [hst1s] at hps
    let st₂ := Function.update st₁ src (b :: accS)
    have hpd := Spec.push1 (c := c) (root := root) dst b st₂
    have hst2d : st₂ dst = accD := by simp [st₂, st₁, h2.symm, h3.symm, hd]
    rw [hst2d] at hpd
    let st₃ := Function.update st₂ dst (b :: accD)
    have hbody := hps.seq hpd
    have hrest := ih st₃ (b :: accS) (b :: accD)
      (by simp [st₃, st₂, st₁, h1, h2])
      (by simp [st₃, st₂, h3])
      (by simp [st₃])
    have hfin :
        Function.update (Function.update (Function.update st₃ tmp []) src (tl.reverse ++ b :: accS))
          dst (tl.reverse ++ b :: accD) =
        Function.update (Function.update (Function.update st tmp []) src ((b :: tl).reverse ++ accS))
          dst ((b :: tl).reverse ++ accD) := by
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp [st₃, st₂, st₁]
      · by_cases hrs : r = src
        · subst hrs; simp [st₃, st₂, st₁, hrd]
        · by_cases hrt : r = tmp
          · subst hrt; simp [st₃, st₂, st₁, hrd, hrs]
          · simp [st₃, st₂, st₁, hrd, hrs, hrt]
    rw [hfin] at hrest
    cases b with
    | false => exact (Spec.whilePop_cons_false ht hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true ht hbody hrest).weaken (by simp; omega)

private lemma spec_copy {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst tmp : Reg)
    (h1 : src ≠ tmp) (h2 : tmp ≠ dst) (h3 : src ≠ dst)
    (st : Reg → List Bool) (l : List Bool)
    (hs : st src = l) (hd : st dst = []) (ht : st tmp = []) :
    Spec c root (copy src dst tmp) st
      (Function.update st dst l)
      (5 * l.length + 2) := by
  have p1 := spec_moveRev (c := c) (root := root) src tmp h1 st l hs ht
  let st₁ := Function.update (Function.update st src []) tmp l.reverse
  have p2 := spec_copy_loop (c := c) (root := root) src dst tmp h1.symm h2 h3 st₁ l.reverse [] []
    (by simp [st₁]) (by simp [st₁, h1]) (by simp [st₁, h2.symm, h3.symm, hd])
  have hfin :
      Function.update (Function.update (Function.update st₁ tmp []) src (l.reverse.reverse ++ []))
        dst (l.reverse.reverse ++ []) = Function.update st dst l := by
    funext r
    by_cases hrd : r = dst
    · subst hrd; simp
    · by_cases hrs : r = src
      · subst hrs; simp [hrd, hs]
      · by_cases hrt : r = tmp
        · subst hrt; simp [hrd, hrs, ht]
        · simp [st₁, hrd, hrs, hrt]
  exact ((p1.seq p2).congr rfl hfin).weaken (by simp; omega)

private lemma spec_trimRev_seen {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst flag : Reg)
    (h1 : src ≠ dst) (h2 : src ≠ flag) (h3 : dst ≠ flag)
    (st : Reg → List Bool) (r acc : List Bool)
    (hs : st src = r) (hd : st dst = acc) (hf : st flag = [true]) :
    Spec c root
      (.whilePop src
        (.popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
        (.seq (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
              (push1 dst true)))
      st
      (Function.update (Function.update st src []) dst (r.reverse ++ acc))
      (4 * r.length + 1) := by
  induction r generalizing st acc with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
      (pT := .seq (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
                   (push1 dst true)) hs
    refine h.congr rfl ?_
    funext k
    by_cases hkd : k = dst
    · subst hkd; simp [hd]
    · by_cases hks : k = src
      · subst hks; simp [hkd, hs]
      · simp [hkd, hks]
  | cons b tl ih =>
    let st₁ := Function.update st src tl
    have hst1f : st₁ flag = [true] := by simp [st₁, h2.symm, hf]
    have hst1d : st₁ dst = acc := by simp [st₁, h1.symm, hd]
    cases b with
    | false =>
      let st₂ := Function.update st₁ flag []
      have hp1 := Spec.push1 (c := c) (root := root) flag true st₂
      have hp2 := Spec.push1 (c := c) (root := root) dst false (Function.update st₂ flag (true :: st₂ flag))
      have hbody : Spec c root
          (.popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
          st₁ (Function.update st₁ dst (false :: acc)) 3 := by
        have hseq := hp1.seq hp2
        have hbr := Spec.popBranch_cons_true (p0 := .skip) (pF := .skip) hst1f hseq
        refine hbr.congr rfl ?_
        funext k
        by_cases hkd : k = dst
        · subst hkd; simp [st₂, h3, hst1d]
        · by_cases hkf : k = flag
          · subst hkf; simp [st₂, hkd, hst1f]
          · simp [st₂, hkd, hkf]
      let stNext := Function.update st₁ dst (false :: acc)
      have hrest := ih stNext (false :: acc) (by simp [stNext, st₁, h1]) (by simp [stNext])
        (by simp [stNext, h3.symm, hst1f])
      have hfin : Function.update (Function.update stNext src []) dst (tl.reverse ++ false :: acc) =
          Function.update (Function.update st src []) dst ((false :: tl).reverse ++ acc) := by
        funext k
        by_cases hkd : k = dst
        · subst hkd; simp [stNext, st₁]
        · by_cases hks : k = src
          · subst hks; simp [stNext, st₁, hkd]
          · simp [stNext, st₁, hkd, hks]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_false hs hbody hrest).weaken (by simp; omega)
    | true =>
      let st₂ := Function.update st₁ flag []
      have hp1 := Spec.push1 (c := c) (root := root) flag true st₂
      have hbr : Spec c root
          (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
          st₁ st₁ 2 := by
        refine (Spec.popBranch_cons_true hst1f hp1).congr rfl ?_
        funext k
        by_cases hkf : k = flag
        · subst hkf; simp [st₂, hst1f]
        · simp [st₂, hkf]
      have hp2 := Spec.push1 (c := c) (root := root) dst true st₁
      rw [hst1d] at hp2
      have hbody := hbr.seq hp2
      let stNext := Function.update st₁ dst (true :: acc)
      have hrest := ih stNext (true :: acc) (by simp [stNext, st₁, h1]) (by simp [stNext])
        (by simp [stNext, h3.symm, hst1f])
      have hfin : Function.update (Function.update stNext src []) dst (tl.reverse ++ true :: acc) =
          Function.update (Function.update st src []) dst ((true :: tl).reverse ++ acc) := by
        funext k
        by_cases hkd : k = dst
        · subst hkd; simp [stNext, st₁]
        · by_cases hks : k = src
          · subst hks; simp [stNext, st₁, hkd]
          · simp [stNext, st₁, hkd, hks]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_true hs hbody hrest).weaken (by simp; omega)

private lemma spec_trimRev_loop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst flag : Reg)
    (h1 : src ≠ dst) (h2 : src ≠ flag) (h3 : dst ≠ flag)
    (st : Reg → List Bool) (r : List Bool)
    (hs : st src = r) (hd : st dst = []) (hf : st flag = []) :
    Spec c root
      (.whilePop src
        (.popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
        (.seq (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
              (push1 dst true)))
      st
      (Function.update
        (Function.update (Function.update st src []) dst (r.dropWhile (!·)).reverse)
        flag (if r.dropWhile (!·) = [] then [] else [true]))
      (4 * r.length + 1) := by
  induction r generalizing st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
      (pT := .seq (.popBranch flag (push1 flag true) (push1 flag true) (push1 flag true))
                   (push1 dst true)) hs
    refine h.congr rfl ?_
    funext k
    by_cases hkf : k = flag
    · subst hkf; simp [hf]
    · by_cases hkd : k = dst
      · subst hkd; simp [hkf, hd]
      · by_cases hks : k = src
        · subst hks; simp [hkf, hkd, hs]
        · simp [hkf, hkd, hks]
  | cons b tl ih =>
    let st₁ := Function.update st src tl
    have hst1f : st₁ flag = [] := by simp [st₁, h2.symm, hf]
    have hst1d : st₁ dst = [] := by simp [st₁, h1.symm, hd]
    cases b with
    | false =>
      have hbody : Spec c root
          (.popBranch flag .skip .skip (.seq (push1 flag true) (push1 dst false)))
          st₁ st₁ 1 := Spec.popBranch_nil hst1f (Spec.skip st₁)
      have hrest := ih st₁ (by simp [st₁]) hst1d hst1f
      have hfin :
          Function.update
            (Function.update (Function.update st₁ src []) dst (tl.dropWhile (!·)).reverse)
            flag (if tl.dropWhile (!·) = [] then [] else [true]) =
          Function.update
            (Function.update (Function.update st src []) dst ((false :: tl).dropWhile (!·)).reverse)
            flag (if (false :: tl).dropWhile (!·) = [] then [] else [true]) := by
        simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte, st₁, Function.update_idem]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_false hs hbody hrest).weaken (by simp; omega)
    | true =>
      have hp1 := Spec.push1 (c := c) (root := root) flag true st₁
      rw [hst1f] at hp1
      have hbr := Spec.popBranch_nil (p0 := push1 flag true)
        (pF := push1 flag true) (pT := push1 flag true) hst1f hp1
      let st₂ := Function.update st₁ flag [true]
      have hp2 := Spec.push1 (c := c) (root := root) dst true st₂
      have hst2d : st₂ dst = [] := by simp [st₂, h3, hst1d]
      rw [hst2d] at hp2
      have hbody := hbr.seq hp2
      let stNext := Function.update st₂ dst [true]
      have hrest := spec_trimRev_seen (c := c) (root := root) src dst flag h1 h2 h3
        stNext tl [true]
        (by simp [stNext, st₂, st₁, h1, h2])
        (by simp [stNext])
        (by simp [stNext, st₂, h3.symm])
      have hfin :
          Function.update (Function.update stNext src []) dst (tl.reverse ++ [true]) =
          Function.update
            (Function.update (Function.update st src []) dst ((true :: tl).dropWhile (!·)).reverse)
            flag (if (true :: tl).dropWhile (!·) = [] then [] else [true]) := by
        simp only [List.dropWhile_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_ne_nil, List.reverse_cons]
        funext k
        by_cases hkf : k = flag
        · subst hkf; simp [stNext, st₂, st₁, h2.symm, h3.symm]
        · by_cases hkd : k = dst
          · subst hkd; simp [stNext, st₂, st₁, hkf]
          · by_cases hks : k = src
            · subst hks; simp [stNext, st₂, st₁, hkf, hkd]
            · simp [stNext, st₂, st₁, hkf, hkd, hks]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_true hs hbody hrest).weaken (by simp; omega)

private lemma spec_trimRev {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src dst flag : Reg)
    (h1 : src ≠ dst) (h2 : src ≠ flag) (h3 : dst ≠ flag)
    (st : Reg → List Bool) (l : List Bool)
    (hs : st src = l.reverse) (hd : st dst = []) (hf : st flag = []) :
    Spec c root (trimRev src dst flag) st
      (Function.update (Function.update st src []) dst (trimTrailingFalse l))
      (4 * l.length + 2) := by
  have p1 := spec_trimRev_loop (c := c) (root := root) src dst flag h1 h2 h3 st l.reverse hs hd hf
  let st₁ := Function.update
    (Function.update (Function.update st src []) dst (l.reverse.dropWhile (!·)).reverse)
    flag (if l.reverse.dropWhile (!·) = [] then [] else [true])
  have p2 : Spec c root (popDrop flag) st₁
      (Function.update (Function.update st src []) dst (trimTrailingFalse l)) 1 := by
    by_cases he : l.reverse.dropWhile (!·) = []
    · have hsf : st₁ flag = [] := by simp [st₁, he]
      refine (spec_popDrop_nil hsf).congr rfl ?_
      funext k
      by_cases hkf : k = flag
      · subst hkf; simp [st₁, he, h2.symm, h3.symm, hf]
      · simp [st₁, hkf, trimTrailingFalse]
    · have hsf : st₁ flag = [true] := by simp [st₁, he]
      refine (spec_popDrop_cons hsf).congr rfl ?_
      funext k
      by_cases hkf : k = flag
      · subst hkf; simp [st₁, h2.symm, h3.symm, hf]
      · simp [st₁, hkf, trimTrailingFalse]
  exact (p1.seq p2).weaken (by simp)

/-! #### Binary addition (`addProg`), subtraction (`subProg`), and multiplication (`mulProg`) -/

private def flagBits (b : Bool) : List Bool :=
  if b then [true] else []

private def emitAddBit (da db c : Bool) : SProg :=
  let p := addBit da db c
  if p.2 then .seq (push1 .t1 p.1) (push1 .aFlag true)
  else push1 .t1 p.1

private def addWithFlag (da db : Bool) : SProg :=
  .popBranch .aFlag (emitAddBit da db false) (emitAddBit da db false) (emitAddBit da db true)

private def addStepX (da : Bool) : SProg :=
  .popBranch .aY (addWithFlag da false) (addWithFlag da false) (addWithFlag da true)

private def addProg : SProg :=
  .seq (.whilePop .aX (addStepX false) (addStepX true))
    (.seq (.whilePop .aY (addWithFlag false false) (addWithFlag false true))
      (.seq (.popBranch .aFlag .skip .skip (push1 .t1 true))
        (trimRev .t1 .aOut .aFlag)))

private lemma spec_emitAddBit {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da db carry : Bool) (st : Reg → List Bool) (acc : List Bool)
    (ht : st .t1 = acc) (hf : st .aFlag = []) :
    Spec c root (emitAddBit da db carry) st
      (Function.update (Function.update st .t1 ((addBit da db carry).1 :: acc))
        .aFlag (flagBits (addBit da db carry).2)) 2 := by
  unfold emitAddBit
  cases h2 : (addBit da db carry).2 with
  | false =>
    simp only [h2, Bool.false_eq_true, ↓reduceIte, flagBits]
    have hp := Spec.push1 (c := c) (root := root) .t1 (addBit da db carry).1 st
    rw [ht] at hp
    refine (hp.congr rfl ?_).weaken (by omega)
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [hf]
    · simp [hkf]
  | true =>
    simp only [h2, ↓reduceIte, flagBits]
    have hp1 := Spec.push1 (c := c) (root := root) .t1 (addBit da db carry).1 st
    rw [ht] at hp1
    let st₁ := Function.update st .t1 ((addBit da db carry).1 :: acc)
    have hp2 := Spec.push1 (c := c) (root := root) .aFlag true st₁
    have hst1f : st₁ .aFlag = [] := by simp [st₁, hf]
    rw [hst1f] at hp2
    exact hp1.seq hp2

private lemma spec_addWithFlag {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da db carry : Bool) (st : Reg → List Bool) (acc : List Bool)
    (ht : st .t1 = acc) (hf : st .aFlag = flagBits carry) :
    Spec c root (addWithFlag da db) st
      (Function.update (Function.update st .t1 ((addBit da db carry).1 :: acc))
        .aFlag (flagBits (addBit da db carry).2)) 3 := by
  cases carry with
  | false =>
    simp only [flagBits, Bool.false_eq_true, ↓reduceIte] at hf
    exact Spec.popBranch_nil hf (spec_emitAddBit da db false st acc ht hf)
  | true =>
    simp only [flagBits, ↓reduceIte] at hf
    let st₁ := Function.update st .aFlag []
    have he := spec_emitAddBit (c := c) (root := root) da db true st₁ acc
      (by simp [st₁, ht]) (by simp [st₁])
    refine (Spec.popBranch_cons_true hf he).congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [st₁]
    · by_cases hkt : k = .t1
      · subst hkt; simp [st₁]
      · simp [st₁, hkf, hkt]

private def addLoopY : Bool → List Bool → List Bool × Bool
  | c, [] => ([], c)
  | c, b :: bs =>
    let p := addBit false b c
    let r := addLoopY p.2 bs
    (p.1 :: r.1, r.2)

private lemma addLoopY_eq (c : Bool) (b : List Bool) :
    (addLoopY c b).1 ++ flagBits (addLoopY c b).2 = addBitsAux c [] b := by
  induction b generalizing c with
  | nil => cases c <;> simp [addLoopY, addBitsAux, flagBits]
  | cons d ds ih =>
    simp only [addLoopY, addBitsAux, List.cons_append]
    congr 1
    exact ih (addBit false d c).2

private lemma addLoopY_len (c : Bool) (b : List Bool) : (addLoopY c b).1.length = b.length := by
  induction b generalizing c with
  | nil => rfl
  | cons d ds ih => simp [addLoopY, ih]

private def addLoopX : Bool → List Bool → List Bool → List Bool × List Bool × Bool
  | c, [], bs => ([], bs, c)
  | c, a :: as, [] =>
    let p := addBit a false c
    let r := addLoopX p.2 as []
    (p.1 :: r.1, r.2.1, r.2.2)
  | c, a :: as, b :: bs =>
    let p := addBit a b c
    let r := addLoopX p.2 as bs
    (p.1 :: r.1, r.2.1, r.2.2)

private lemma addLoopX_eq (c : Bool) (a b : List Bool) :
    let r1 := addLoopX c a b
    let r2 := addLoopY r1.2.2 r1.2.1
    r1.1 ++ r2.1 ++ flagBits r2.2 = addBitsAux c a b := by
  induction a generalizing c b with
  | nil =>
    simp only [addLoopX, List.nil_append]
    exact addLoopY_eq c b
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addLoopX, addBitsAux, List.cons_append]
      congr 1
      exact ih (addBit x false c).2 []
    | cons y ys =>
      simp only [addLoopX, addBitsAux, List.cons_append]
      congr 1
      exact ih (addBit x y c).2 ys

private lemma addLoopX_len (c : Bool) (a b : List Bool) :
    (addLoopX c a b).1.length = a.length ∧ (addLoopX c a b).2.1.length ≤ b.length := by
  induction a generalizing c b with
  | nil => simp [addLoopX]
  | cons x xs ih =>
    cases b with
    | nil =>
      rcases ih (addBit x false c).2 [] with ⟨h1, h2⟩
      exact ⟨by simp [addLoopX, h1], by simpa [addLoopX] using h2⟩
    | cons y ys =>
      rcases ih (addBit x y c).2 ys with ⟨h1, h2⟩
      exact ⟨by simp [addLoopX, h1], by simp [addLoopX]; omega⟩

private lemma spec_addStepX {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da carry : Bool) (b acc : List Bool) (st : Reg → List Bool)
    (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits carry) :
    Spec c root (addStepX da) st
      (Function.update
        (Function.update (Function.update st .aY b.tail)
          .t1 ((addBit da (b.headD false) carry).1 :: acc))
        .aFlag (flagBits (addBit da (b.headD false) carry).2)) 4 := by
  cases b with
  | nil =>
    have h := spec_addWithFlag (c := c) (root := root) da false carry st acc ht hf
    refine (Spec.popBranch_nil hy h).congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp
    · by_cases hkt : k = .t1
      · subst hkt; simp
      · by_cases hky : k = .aY
        · subst hky; simp [hy]
        · simp [hkf, hkt, hky]
  | cons y ys =>
    let st₁ := Function.update st .aY ys
    have h := spec_addWithFlag (c := c) (root := root) da y carry st₁ acc
      (by simp [st₁, ht]) (by simp [st₁, hf])
    cases y with
    | false => exact Spec.popBranch_cons_false hy h
    | true => exact Spec.popBranch_cons_true hy h

private lemma spec_addLoopY {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (b acc : List Bool) (carry : Bool) (st : Reg → List Bool)
    (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits carry) :
    Spec c root (.whilePop .aY (addWithFlag false false) (addWithFlag false true)) st
      (Function.update
        (Function.update (Function.update st .aY [])
          .t1 ((addLoopY carry b).1.reverse ++ acc))
        .aFlag (flagBits (addLoopY carry b).2))
      (4 * b.length + 1) := by
  induction b generalizing carry acc st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := addWithFlag false false) (pT := addWithFlag false true) hy
    refine h.congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [addLoopY, hf]
    · by_cases hkt : k = .t1
      · subst hkt; simp [addLoopY, ht]
      · by_cases hky : k = .aY
        · subst hky; simp [hy]
        · simp [hkf, hkt, hky]
  | cons d ds ih =>
    let st₁ := Function.update st .aY ds
    have hbody := spec_addWithFlag (c := c) (root := root) false d carry st₁ acc
      (by simp [st₁, ht]) (by simp [st₁, hf])
    let p := addBit false d carry
    let st₂ := Function.update (Function.update st₁ .t1 (p.1 :: acc)) .aFlag (flagBits p.2)
    have hrest := ih (p.1 :: acc) p.2 st₂ (by simp [st₂, st₁]) (by simp [st₂]) (by simp [st₂])
    have hfin :
        Function.update
          (Function.update (Function.update st₂ .aY [])
            .t1 ((addLoopY p.2 ds).1.reverse ++ p.1 :: acc))
          .aFlag (flagBits (addLoopY p.2 ds).2) =
        Function.update
          (Function.update (Function.update st .aY [])
            .t1 ((addLoopY carry (d :: ds)).1.reverse ++ acc))
          .aFlag (flagBits (addLoopY carry (d :: ds)).2) := by
      simp only [addLoopY, List.reverse_cons, List.append_assoc, List.singleton_append]
      funext k
      by_cases hkf : k = .aFlag
      · subst hkf; simp [st₂, st₁, p]
      · by_cases hkt : k = .t1
        · subst hkt; simp [st₂, st₁, p]
        · by_cases hky : k = .aY
          · subst hky; simp [st₂, st₁]
          · simp [st₂, st₁, hkf, hkt, hky]
    rw [hfin] at hrest
    cases d with
    | false => exact (Spec.whilePop_cons_false hy hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hy hbody hrest).weaken (by simp; omega)

private lemma spec_addLoopX {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (a b acc : List Bool) (carry : Bool) (st : Reg → List Bool)
    (hx : st .aX = a) (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits carry) :
    Spec c root (.whilePop .aX (addStepX false) (addStepX true)) st
      (Function.update
        (Function.update
          (Function.update (Function.update st .aX []) .aY (addLoopX carry a b).2.1)
          .t1 ((addLoopX carry a b).1.reverse ++ acc))
        .aFlag (flagBits (addLoopX carry a b).2.2))
      (5 * a.length + 1) := by
  induction a generalizing b carry acc st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := addStepX false) (pT := addStepX true) hx
    refine h.congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [addLoopX, hf]
    · by_cases hkt : k = .t1
      · subst hkt; simp [addLoopX, ht]
      · by_cases hky : k = .aY
        · subst hky; simp [addLoopX, hy]
        · by_cases hkx : k = .aX
          · subst hkx; simp [hx]
          · simp [hkf, hkt, hky, hkx]
  | cons x xs ih =>
    let st₁ := Function.update st .aX xs
    have hbody := spec_addStepX (c := c) (root := root) x carry b acc st₁
      (by simp [st₁, hy]) (by simp [st₁, ht]) (by simp [st₁, hf])
    let p := addBit x (b.headD false) carry
    let st₂ := Function.update (Function.update (Function.update st₁ .aY b.tail)
      .t1 (p.1 :: acc)) .aFlag (flagBits p.2)
    have hrest := ih b.tail (p.1 :: acc) p.2 st₂
      (by simp [st₂, st₁]) (by simp [st₂]) (by simp [st₂]) (by simp [st₂])
    have hfin :
        Function.update
          (Function.update
            (Function.update (Function.update st₂ .aX []) .aY (addLoopX p.2 xs b.tail).2.1)
            .t1 ((addLoopX p.2 xs b.tail).1.reverse ++ p.1 :: acc))
          .aFlag (flagBits (addLoopX p.2 xs b.tail).2.2) =
        Function.update
          (Function.update
            (Function.update (Function.update st .aX []) .aY (addLoopX carry (x :: xs) b).2.1)
            .t1 ((addLoopX carry (x :: xs) b).1.reverse ++ acc))
          .aFlag (flagBits (addLoopX carry (x :: xs) b).2.2) := by
      cases b with
      | nil =>
        simp only [addLoopX, List.headD_nil, List.tail_nil, List.reverse_cons, List.append_assoc,
          List.singleton_append, p]
        funext k
        by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂, st₁]
        · by_cases hkt : k = .t1
          · subst hkt; simp [st₂, st₁]
          · by_cases hky : k = .aY
            · subst hky; simp [st₂, st₁]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₂, st₁]
              · simp [st₂, st₁, hkf, hkt, hky, hkx]
      | cons y ys =>
        simp only [addLoopX, List.headD_cons, List.tail_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, p]
        funext k
        by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂, st₁]
        · by_cases hkt : k = .t1
          · subst hkt; simp [st₂, st₁]
          · by_cases hky : k = .aY
            · subst hky; simp [st₂, st₁]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₂, st₁]
              · simp [st₂, st₁, hkf, hkt, hky, hkx]
    rw [hfin] at hrest
    cases x with
    | false => exact (Spec.whilePop_cons_false hx hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hx hbody hrest).weaken (by simp; omega)

private lemma spec_addProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l₁ l₂ : List Bool) (st : Reg → List Bool)
    (hx : st .aX = l₁) (hy : st .aY = l₂)
    (ho : st .aOut = []) (hf : st .aFlag = []) (ht : st .t1 = []) :
    Spec c root addProg st
      (Function.update (Function.update (Function.update st .aX []) .aY [])
        .aOut (encodeNat (bitsToNat l₁ + bitsToNat l₂)))
      (10 * (l₁.length + l₂.length + 1)) := by
  have h1 := spec_addLoopX (c := c) (root := root) l₁ l₂ [] false st hx hy ht (by simpa [flagBits] using hf)
  let r1 := addLoopX false l₁ l₂
  let st₁ := Function.update
    (Function.update (Function.update (Function.update st .aX []) .aY r1.2.1)
      .t1 (r1.1.reverse ++ []))
    .aFlag (flagBits r1.2.2)
  have h2 := spec_addLoopY (c := c) (root := root) r1.2.1 (r1.1.reverse ++ []) r1.2.2 st₁
    (by simp [st₁]) (by simp [st₁]) (by simp [st₁])
  let r2 := addLoopY r1.2.2 r1.2.1
  let st₂ := Function.update
    (Function.update (Function.update st₁ .aY [])
      .t1 (r2.1.reverse ++ (r1.1.reverse ++ [])))
    .aFlag (flagBits r2.2)
  let sumBits := addBitsAux false l₁ l₂
  have hsum : r1.1 ++ r2.1 ++ flagBits r2.2 = sumBits := addLoopX_eq false l₁ l₂
  have hrev_eq : (flagBits r2.2).reverse ++ (r2.1.reverse ++ (r1.1.reverse ++ [])) = sumBits.reverse := by
    rw [← hsum]
    simp [List.reverse_append, List.append_assoc]
  have h3 : Spec c root (.popBranch .aFlag .skip .skip (push1 .t1 true)) st₂
      (Function.update (Function.update st₂ .aFlag []) .t1 sumBits.reverse) 2 := by
    cases hc2 : r2.2 with
    | false =>
      have hsf : st₂ .aFlag = [] := by simp [st₂, flagBits, hc2]
      refine ((Spec.popBranch_nil (p0 := .skip) (pF := .skip) (pT := push1 .t1 true)
        hsf (Spec.skip st₂)).congr rfl ?_).weaken (by omega)
      rw [← hrev_eq, hc2]
      funext k
      by_cases hkt : k = .t1
      · subst hkt; simp [st₂, flagBits]
      · by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂, flagBits, hc2]
        · simp [hkt, hkf]
    | true =>
      have hsf : st₂ .aFlag = [true] := by simp [st₂, flagBits, hc2]
      let st₂' := Function.update st₂ .aFlag []
      have hp := Spec.push1 (c := c) (root := root) .t1 true st₂'
      refine (Spec.popBranch_cons_true hsf hp).congr rfl ?_
      rw [← hrev_eq, hc2]
      funext k
      by_cases hkt : k = .t1
      · subst hkt; simp [st₂', st₂, flagBits]
      · by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂']
        · simp [st₂', hkt, hkf]
  let st₃ := Function.update (Function.update st₂ .aFlag []) .t1 sumBits.reverse
  have h4 := spec_trimRev (c := c) (root := root) .t1 .aOut .aFlag
    (by decide) (by decide) (by decide) st₃ sumBits
    (by simp [st₃]) (by simp [st₃, st₂, st₁, ho]) (by simp [st₃])
  have htrim : trimTrailingFalse sumBits = encodeNat (bitsToNat l₁ + bitsToNat l₂) := by
    rw [trimTrailingFalse_eq_encodeNat, bitsToNat_addBitsAux]
    simp
  have hfin : Function.update (Function.update st₃ .t1 []) .aOut (trimTrailingFalse sumBits) =
      Function.update (Function.update (Function.update st .aX []) .aY [])
        .aOut (encodeNat (bitsToNat l₁ + bitsToNat l₂)) := by
    rw [htrim]
    funext k
    by_cases hko : k = .aOut
    · subst hko; simp
    · by_cases hkt : k = .t1
      · subst hkt; simp [ht]
      · by_cases hkf : k = .aFlag
        · subst hkf; simp [st₃, hf]
        · by_cases hky : k = .aY
          · subst hky; simp [st₃, st₂]
          · by_cases hkx : k = .aX
            · subst hkx; simp [st₃, st₂, st₁]
            · simp [st₃, st₂, st₁, hko, hkt, hkf, hky, hkx]
  have hlen1 : r1.1.length = l₁.length ∧ r1.2.1.length ≤ l₂.length := addLoopX_len false l₁ l₂
  have hlen2 : r2.1.length = r1.2.1.length := addLoopY_len r1.2.2 r1.2.1
  have hsum_len : sumBits.length ≤ l₁.length + l₂.length + 1 := by
    rw [← hsum]
    simp only [List.length_append]
    have hfl : (flagBits r2.2).length ≤ 1 := by cases r2.2 <;> simp [flagBits]
    omega
  exact ((h1.seq (h2.seq (h3.seq h4))).congr rfl hfin).weaken (by omega)

/-! #### Binary subtraction (`subProg`) -/

private def emitSubBit (da db br : Bool) : SProg :=
  let p := subBit da db br
  if p.2 then .seq (push1 .t1 p.1) (push1 .aFlag true)
  else push1 .t1 p.1

private def subWithFlag (da db : Bool) : SProg :=
  .popBranch .aFlag (emitSubBit da db false) (emitSubBit da db false) (emitSubBit da db true)

private def subStepX (da : Bool) : SProg :=
  .popBranch .aY (subWithFlag da false) (subWithFlag da false) (subWithFlag da true)

private def subProg : SProg :=
  .seq (.whilePop .aX (subStepX false) (subStepX true))
    (.seq (.whilePop .aY (subWithFlag false false) (subWithFlag false true))
      (.popBranch .aFlag
        (trimRev .t1 .aOut .aFlag)
        (trimRev .t1 .aOut .aFlag)
        (.seq (drain .t1) (push1 .aFlag true))))

private def subLoopY : Bool → List Bool → List Bool × Bool
  | br, [] => ([], br)
  | br, b :: bs =>
    let p := subBit false b br
    let r := subLoopY p.2 bs
    (p.1 :: r.1, r.2)

private lemma subLoopY_eq (br : Bool) (b : List Bool) :
    subLoopY br b = subBitsAux br [] b := by
  induction b generalizing br with
  | nil => cases br <;> simp [subLoopY, subBitsAux]
  | cons d ds ih =>
    simp only [subLoopY, subBitsAux]
    rw [ih (subBit false d br).2]

private lemma subLoopY_len (br : Bool) (b : List Bool) : (subLoopY br b).1.length = b.length := by
  induction b generalizing br with
  | nil => rfl
  | cons d ds ih => simp [subLoopY, ih]

private def subLoopX : Bool → List Bool → List Bool → List Bool × List Bool × Bool
  | br, [], bs => ([], bs, br)
  | br, a :: as, [] =>
    let p := subBit a false br
    let r := subLoopX p.2 as []
    (p.1 :: r.1, r.2.1, r.2.2)
  | br, a :: as, b :: bs =>
    let p := subBit a b br
    let r := subLoopX p.2 as bs
    (p.1 :: r.1, r.2.1, r.2.2)

private lemma subLoopX_eq (br : Bool) (a b : List Bool) :
    let r1 := subLoopX br a b
    let r2 := subLoopY r1.2.2 r1.2.1
    (r1.1 ++ r2.1, r2.2) = subBitsAux br a b := by
  induction a generalizing br b with
  | nil =>
    simp only [subLoopX, List.nil_append]
    exact subLoopY_eq br b
  | cons x xs ih =>
    cases b with
    | nil =>
      have h := ih (subBit x false br).2 []
      simp only [subLoopX, subBitsAux, List.cons_append]
      rw [← h]
    | cons y ys =>
      have h := ih (subBit x y br).2 ys
      simp only [subLoopX, subBitsAux, List.cons_append]
      rw [← h]

private lemma subLoopX_len (br : Bool) (a b : List Bool) :
    (subLoopX br a b).1.length = a.length ∧ (subLoopX br a b).2.1.length ≤ b.length := by
  induction a generalizing br b with
  | nil => simp [subLoopX]
  | cons x xs ih =>
    cases b with
    | nil =>
      rcases ih (subBit x false br).2 [] with ⟨h1, h2⟩
      exact ⟨by simp [subLoopX, h1], by simpa [subLoopX] using h2⟩
    | cons y ys =>
      rcases ih (subBit x y br).2 ys with ⟨h1, h2⟩
      exact ⟨by simp [subLoopX, h1], by simp [subLoopX]; omega⟩

private lemma spec_emitSubBit {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da db br : Bool) (st : Reg → List Bool) (acc : List Bool)
    (ht : st .t1 = acc) (hf : st .aFlag = []) :
    Spec c root (emitSubBit da db br) st
      (Function.update (Function.update st .t1 ((subBit da db br).1 :: acc))
        .aFlag (flagBits (subBit da db br).2)) 2 := by
  unfold emitSubBit
  cases h2 : (subBit da db br).2 with
  | false =>
    simp only [h2, Bool.false_eq_true, ↓reduceIte, flagBits]
    have hp := Spec.push1 (c := c) (root := root) .t1 (subBit da db br).1 st
    rw [ht] at hp
    refine (hp.congr rfl ?_).weaken (by omega)
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [hf]
    · simp [hkf]
  | true =>
    simp only [h2, ↓reduceIte, flagBits]
    have hp1 := Spec.push1 (c := c) (root := root) .t1 (subBit da db br).1 st
    rw [ht] at hp1
    let st₁ := Function.update st .t1 ((subBit da db br).1 :: acc)
    have hp2 := Spec.push1 (c := c) (root := root) .aFlag true st₁
    have hst1f : st₁ .aFlag = [] := by simp [st₁, hf]
    rw [hst1f] at hp2
    exact hp1.seq hp2

private lemma spec_subWithFlag {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da db br : Bool) (st : Reg → List Bool) (acc : List Bool)
    (ht : st .t1 = acc) (hf : st .aFlag = flagBits br) :
    Spec c root (subWithFlag da db) st
      (Function.update (Function.update st .t1 ((subBit da db br).1 :: acc))
        .aFlag (flagBits (subBit da db br).2)) 3 := by
  cases br with
  | false =>
    simp only [flagBits, Bool.false_eq_true, ↓reduceIte] at hf
    exact Spec.popBranch_nil hf (spec_emitSubBit da db false st acc ht hf)
  | true =>
    simp only [flagBits, ↓reduceIte] at hf
    let st₁ := Function.update st .aFlag []
    have he := spec_emitSubBit (c := c) (root := root) da db true st₁ acc
      (by simp [st₁, ht]) (by simp [st₁])
    refine (Spec.popBranch_cons_true hf he).congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [st₁]
    · by_cases hkt : k = .t1
      · subst hkt; simp [st₁]
      · simp [st₁, hkf, hkt]

private lemma spec_subStepX {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (da br : Bool) (b acc : List Bool) (st : Reg → List Bool)
    (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits br) :
    Spec c root (subStepX da) st
      (Function.update
        (Function.update (Function.update st .aY b.tail)
          .t1 ((subBit da (b.headD false) br).1 :: acc))
        .aFlag (flagBits (subBit da (b.headD false) br).2)) 4 := by
  cases b with
  | nil =>
    have h := spec_subWithFlag (c := c) (root := root) da false br st acc ht hf
    refine (Spec.popBranch_nil hy h).congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp
    · by_cases hkt : k = .t1
      · subst hkt; simp
      · by_cases hky : k = .aY
        · subst hky; simp [hy]
        · simp [hkf, hkt, hky]
  | cons y ys =>
    let st₁ := Function.update st .aY ys
    have h := spec_subWithFlag (c := c) (root := root) da y br st₁ acc
      (by simp [st₁, ht]) (by simp [st₁, hf])
    cases y with
    | false => exact Spec.popBranch_cons_false hy h
    | true => exact Spec.popBranch_cons_true hy h

private lemma spec_subLoopY {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (b acc : List Bool) (br : Bool) (st : Reg → List Bool)
    (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits br) :
    Spec c root (.whilePop .aY (subWithFlag false false) (subWithFlag false true)) st
      (Function.update
        (Function.update (Function.update st .aY [])
          .t1 ((subLoopY br b).1.reverse ++ acc))
        .aFlag (flagBits (subLoopY br b).2))
      (4 * b.length + 1) := by
  induction b generalizing br acc st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := subWithFlag false false) (pT := subWithFlag false true) hy
    refine h.congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [subLoopY, hf]
    · by_cases hkt : k = .t1
      · subst hkt; simp [subLoopY, ht]
      · by_cases hky : k = .aY
        · subst hky; simp [hy]
        · simp [hkf, hkt, hky]
  | cons d ds ih =>
    let st₁ := Function.update st .aY ds
    have hbody := spec_subWithFlag (c := c) (root := root) false d br st₁ acc
      (by simp [st₁, ht]) (by simp [st₁, hf])
    let p := subBit false d br
    let st₂ := Function.update (Function.update st₁ .t1 (p.1 :: acc)) .aFlag (flagBits p.2)
    have hrest := ih (p.1 :: acc) p.2 st₂ (by simp [st₂, st₁]) (by simp [st₂]) (by simp [st₂])
    have hfin :
        Function.update
          (Function.update (Function.update st₂ .aY [])
            .t1 ((subLoopY p.2 ds).1.reverse ++ p.1 :: acc))
          .aFlag (flagBits (subLoopY p.2 ds).2) =
        Function.update
          (Function.update (Function.update st .aY [])
            .t1 ((subLoopY br (d :: ds)).1.reverse ++ acc))
          .aFlag (flagBits (subLoopY br (d :: ds)).2) := by
      simp only [subLoopY, List.reverse_cons, List.append_assoc, List.singleton_append]
      funext k
      by_cases hkf : k = .aFlag
      · subst hkf; simp [st₂, st₁, p]
      · by_cases hkt : k = .t1
        · subst hkt; simp [st₂, st₁, p]
        · by_cases hky : k = .aY
          · subst hky; simp [st₂, st₁]
          · simp [st₂, st₁, hkf, hkt, hky]
    rw [hfin] at hrest
    cases d with
    | false => exact (Spec.whilePop_cons_false hy hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hy hbody hrest).weaken (by simp; omega)

private lemma spec_subLoopX {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (a b acc : List Bool) (br : Bool) (st : Reg → List Bool)
    (hx : st .aX = a) (hy : st .aY = b) (ht : st .t1 = acc) (hf : st .aFlag = flagBits br) :
    Spec c root (.whilePop .aX (subStepX false) (subStepX true)) st
      (Function.update
        (Function.update
          (Function.update (Function.update st .aX []) .aY (subLoopX br a b).2.1)
          .t1 ((subLoopX br a b).1.reverse ++ acc))
        .aFlag (flagBits (subLoopX br a b).2.2))
      (5 * a.length + 1) := by
  induction a generalizing b br acc st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := subStepX false) (pT := subStepX true) hx
    refine h.congr rfl ?_
    funext k
    by_cases hkf : k = .aFlag
    · subst hkf; simp [subLoopX, hf]
    · by_cases hkt : k = .t1
      · subst hkt; simp [subLoopX, ht]
      · by_cases hky : k = .aY
        · subst hky; simp [subLoopX, hy]
        · by_cases hkx : k = .aX
          · subst hkx; simp [hx]
          · simp [hkf, hkt, hky, hkx]
  | cons x xs ih =>
    let st₁ := Function.update st .aX xs
    have hbody := spec_subStepX (c := c) (root := root) x br b acc st₁
      (by simp [st₁, hy]) (by simp [st₁, ht]) (by simp [st₁, hf])
    let p := subBit x (b.headD false) br
    let st₂ := Function.update (Function.update (Function.update st₁ .aY b.tail)
      .t1 (p.1 :: acc)) .aFlag (flagBits p.2)
    have hrest := ih b.tail (p.1 :: acc) p.2 st₂
      (by simp [st₂, st₁]) (by simp [st₂]) (by simp [st₂]) (by simp [st₂])
    have hfin :
        Function.update
          (Function.update
            (Function.update (Function.update st₂ .aX []) .aY (subLoopX p.2 xs b.tail).2.1)
            .t1 ((subLoopX p.2 xs b.tail).1.reverse ++ p.1 :: acc))
          .aFlag (flagBits (subLoopX p.2 xs b.tail).2.2) =
        Function.update
          (Function.update
            (Function.update (Function.update st .aX []) .aY (subLoopX br (x :: xs) b).2.1)
            .t1 ((subLoopX br (x :: xs) b).1.reverse ++ acc))
          .aFlag (flagBits (subLoopX br (x :: xs) b).2.2) := by
      cases b with
      | nil =>
        simp only [subLoopX, List.headD_nil, List.tail_nil, List.reverse_cons, List.append_assoc,
          List.singleton_append, p]
        funext k
        by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂, st₁]
        · by_cases hkt : k = .t1
          · subst hkt; simp [st₂, st₁]
          · by_cases hky : k = .aY
            · subst hky; simp [st₂, st₁]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₂, st₁]
              · simp [st₂, st₁, hkf, hkt, hky, hkx]
      | cons y ys =>
        simp only [subLoopX, List.headD_cons, List.tail_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, p]
        funext k
        by_cases hkf : k = .aFlag
        · subst hkf; simp [st₂, st₁]
        · by_cases hkt : k = .t1
          · subst hkt; simp [st₂, st₁]
          · by_cases hky : k = .aY
            · subst hky; simp [st₂, st₁]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₂, st₁]
              · simp [st₂, st₁, hkf, hkt, hky, hkx]
    rw [hfin] at hrest
    cases x with
    | false => exact (Spec.whilePop_cons_false hx hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hx hbody hrest).weaken (by simp; omega)

private lemma spec_subProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l₁ l₂ : List Bool) (st : Reg → List Bool)
    (hx : st .aX = l₁) (hy : st .aY = l₂)
    (ho : st .aOut = []) (hf : st .aFlag = []) (ht : st .t1 = []) :
    Spec c root subProg st
      (if bitsToNat l₁ < bitsToNat l₂ then
        Function.update (Function.update (Function.update st .aX []) .aY []) .aFlag [true]
      else
        Function.update (Function.update (Function.update st .aX []) .aY [])
          .aOut (encodeNat (bitsToNat l₁ - bitsToNat l₂)))
      (10 * (l₁.length + l₂.length + 1)) := by
  have h1 := spec_subLoopX (c := c) (root := root) l₁ l₂ [] false st hx hy ht (by simpa [flagBits] using hf)
  let r1 := subLoopX false l₁ l₂
  let st₁ := Function.update
    (Function.update (Function.update (Function.update st .aX []) .aY r1.2.1)
      .t1 (r1.1.reverse ++ []))
    .aFlag (flagBits r1.2.2)
  have h2 := spec_subLoopY (c := c) (root := root) r1.2.1 (r1.1.reverse ++ []) r1.2.2 st₁
    (by simp [st₁]) (by simp [st₁]) (by simp [st₁])
  let r2 := subLoopY r1.2.2 r1.2.1
  let st₂ := Function.update
    (Function.update (Function.update st₁ .aY [])
      .t1 (r2.1.reverse ++ (r1.1.reverse ++ [])))
    .aFlag (flagBits r2.2)
  have hpair : (r1.1 ++ r2.1, r2.2) = subBitsAux false l₁ l₂ := subLoopX_eq false l₁ l₂
  have hfst : r1.1 ++ r2.1 = (subBitsAux false l₁ l₂).1 := congrArg Prod.fst hpair
  have hsnd : r2.2 = (subBitsAux false l₁ l₂).2 := by simpa using congrArg Prod.snd hpair
  have hrev : r2.1.reverse ++ r1.1.reverse = (subBitsAux false l₁ l₂).1.reverse := by
    rw [← hfst]
    simp [List.reverse_append]
  have hlen1 : r1.1.length = l₁.length ∧ r1.2.1.length ≤ l₂.length := subLoopX_len false l₁ l₂
  have hlen2 : r2.1.length = r1.2.1.length := subLoopY_len r1.2.2 r1.2.1
  have hdiff_len : (subBitsAux false l₁ l₂).1.length ≤ l₁.length + l₂.length := by
    rw [← hfst, List.length_append]
    omega
  by_cases hlt : bitsToNat l₁ < bitsToNat l₂
  · simp only [hlt, ↓reduceIte]
    have hbr : r2.2 = true := by rw [hsnd, subBitsAux_snd_eq_lt]; exact decide_eq_true hlt
    have hsf : st₂ .aFlag = [true] := by simp [st₂, flagBits, hbr]
    let st₂' := Function.update st₂ .aFlag []
    have hd := spec_drain (c := c) (root := root) .t1 st₂' (subBitsAux false l₁ l₂).1.reverse
      (by simpa [st₂', st₂] using hrev)
    let st₃ := Function.update st₂' .t1 []
    have hp := Spec.push1 (c := c) (root := root) .aFlag true st₃
    have h3 := Spec.popBranch_cons_true (p0 := trimRev .t1 .aOut .aFlag)
      (pF := trimRev .t1 .aOut .aFlag) hsf (hd.seq hp)
    have hfin : Function.update st₃ .aFlag (true :: st₃ .aFlag) =
        Function.update (Function.update (Function.update st .aX []) .aY []) .aFlag [true] := by
      funext k
      by_cases hkf : k = .aFlag
      · subst hkf; simp [st₃, st₂']
      · by_cases hkt : k = .t1
        · subst hkt; simp [st₃, ht]
        · by_cases hky : k = .aY
          · subst hky; simp [st₃, st₂', st₂]
          · by_cases hkx : k = .aX
            · subst hkx; simp [st₃, st₂', st₂, st₁]
            · simp [st₃, st₂', st₂, st₁, hkf, hkt, hky, hkx]
    exact ((h1.seq (h2.seq h3)).congr rfl hfin).weaken (by simp; omega)
  · simp only [hlt, ↓reduceIte]
    have hge : bitsToNat l₂ ≤ bitsToNat l₁ := Nat.le_of_not_lt hlt
    have hbr : r2.2 = false := by rw [hsnd, subBitsAux_snd_eq_lt]; exact decide_eq_false hlt
    have hsf : st₂ .aFlag = [] := by simp [st₂, flagBits, hbr]
    have htr := spec_trimRev (c := c) (root := root) .t1 .aOut .aFlag
      (by decide) (by decide) (by decide) st₂ (subBitsAux false l₁ l₂).1
      (by simpa [st₂] using hrev) (by simp [st₂, st₁, ho]) hsf
    have h3 := Spec.popBranch_nil (pF := trimRev .t1 .aOut .aFlag)
      (pT := .seq (drain .t1) (push1 .aFlag true)) hsf htr
    have htrim : trimTrailingFalse (subBitsAux false l₁ l₂).1 =
        encodeNat (bitsToNat l₁ - bitsToNat l₂) := by
      rw [trimTrailingFalse_eq_encodeNat, bitsToNat_subBitsAux_of_ge hge]
    have hfin : Function.update (Function.update st₂ .t1 []) .aOut
        (trimTrailingFalse (subBitsAux false l₁ l₂).1) =
        Function.update (Function.update (Function.update st .aX []) .aY [])
          .aOut (encodeNat (bitsToNat l₁ - bitsToNat l₂)) := by
      rw [htrim]
      funext k
      by_cases hko : k = .aOut
      · subst hko; simp
      · by_cases hkt : k = .t1
        · subst hkt; simp [ht]
        · by_cases hkf : k = .aFlag
          · subst hkf; simp [st₂, flagBits, hbr, hf]
          · by_cases hky : k = .aY
            · subst hky; simp [st₂]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₂, st₁]
              · simp [st₂, st₁, hko, hkt, hkf, hky, hkx]
    exact ((h1.seq (h2.seq h3)).congr rfl hfin).weaken (by omega)

/-! #### Binary multiplication (`mulProg`) -/

private def mulProg : SProg :=
  .seq
    (.whilePop .mA
      (push1 .mB false)
      (.seq (move .mAcc .aX .t2)
        (.seq (copy .mB .aY .t2)
          (.seq addProg
            (.seq (move .aOut .mAcc .t2)
              (push1 .mB false))))))
    (drain .mB)

private lemma spec_mulLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (B : ℕ) (a b : List Bool) (accVal : ℕ) (st : Reg → List Bool)
    (ha : st .mA = a) (hb : st .mB = b) (hacc : st .mAcc = encodeNat accVal)
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = [])
    (hB1 : (encodeNat accVal).length + a.length ≤ B) (hB2 : b.length + a.length ≤ B) :
    Spec c root
      (.whilePop .mA
        (push1 .mB false)
        (.seq (move .mAcc .aX .t2)
          (.seq (copy .mB .aY .t2)
            (.seq addProg
              (.seq (move .aOut .mAcc .t2)
                (push1 .mB false))))))
      st
      (Function.update
        (Function.update (Function.update st .mA []) .mB (List.replicate a.length false ++ b))
        .mAcc (encodeNat (accVal + bitsToNat a * bitsToNat b)))
      (a.length * (35 * (B + 1)) + 1) := by
  induction a generalizing b accVal st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := push1 .mB false)
      (pT := .seq (move .mAcc .aX .t2)
        (.seq (copy .mB .aY .t2)
          (.seq addProg (.seq (move .aOut .mAcc .t2) (push1 .mB false))))) ha
    refine (h.congr rfl ?_).weaken (by simp)
    funext k
    by_cases hkm : k = .mAcc
    · subst hkm; simp [bitsToNat, hacc]
    · by_cases hkb : k = .mB
      · subst hkb; simp [hb]
      · by_cases hka : k = .mA
        · subst hka; simp [ha]
        · simp [hkm, hkb, hka]
  | cons x xs ih =>
    let st₁ := Function.update st .mA xs
    cases x with
    | false =>
      have hp := Spec.push1 (c := c) (root := root) .mB false st₁
      have hst1b : st₁ .mB = b := by simp [st₁, hb]
      rw [hst1b] at hp
      let st₂ := Function.update st₁ .mB (false :: b)
      have hrest := ih (false :: b) accVal st₂
        (by simp [st₂, st₁]) (by simp [st₂]) (by simp [st₂, st₁, hacc])
        (by simp [st₂, st₁, hax]) (by simp [st₂, st₁, hay]) (by simp [st₂, st₁, hao])
        (by simp [st₂, st₁, haf]) (by simp [st₂, st₁, ht1]) (by simp [st₂, st₁, ht2])
        (by simp at hB1; omega) (by simp at hB2 ⊢; omega)
      have hfin :
          Function.update
            (Function.update (Function.update st₂ .mA []) .mB (List.replicate xs.length false ++ false :: b))
            .mAcc (encodeNat (accVal + bitsToNat xs * bitsToNat (false :: b))) =
          Function.update
            (Function.update (Function.update st .mA []) .mB (List.replicate (false :: xs).length false ++ b))
            .mAcc (encodeNat (accVal + bitsToNat (false :: xs) * bitsToNat b)) := by
        have hrep : List.replicate xs.length false ++ false :: b =
            List.replicate (xs.length + 1) false ++ b := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        have hmul : bitsToNat xs * bitsToNat (false :: b) = bitsToNat (false :: xs) * bitsToNat b := by
          simp only [bitsToNat_cons, Bool.toNat_false, zero_add]; ring
        rw [List.length_cons, hrep, hmul]
        funext k
        by_cases hkm : k = .mAcc
        · subst hkm; simp [st₂, st₁]
        · by_cases hkb : k = .mB
          · subst hkb; simp [st₂, st₁]
          · by_cases hka : k = .mA
            · subst hka; simp [st₂, st₁]
            · simp [st₂, st₁, hkm, hkb, hka]
      rw [hfin] at hrest
      refine (Spec.whilePop_cons_false ha hp hrest).weaken ?_
      simp only [List.length_cons]
      have hmul_step : (xs.length + 1) * (35 * (B + 1)) = xs.length * (35 * (B + 1)) + 35 * (B + 1) := by
        ring
      omega
    | true =>
      have s1 := spec_move (c := c) (root := root) .mAcc .aX .t2
        (by decide) (by decide) (by decide) st₁ (encodeNat accVal)
        (by simp [st₁, hacc]) (by simp [st₁, hax]) (by simp [st₁, ht2])
      let st₂ := Function.update (Function.update st₁ .mAcc []) .aX (encodeNat accVal)
      have s2 := spec_copy (c := c) (root := root) .mB .aY .t2
        (by decide) (by decide) (by decide) st₂ b
        (by simp [st₂, st₁, hb]) (by simp [st₂, st₁, hay]) (by simp [st₂, st₁, ht2])
      let st₃ := Function.update st₂ .aY b
      have s3 := spec_addProg (c := c) (root := root) (encodeNat accVal) b st₃
        (by simp [st₃, st₂]) (by simp [st₃])
        (by simp [st₃, st₂, st₁, hao]) (by simp [st₃, st₂, st₁, haf]) (by simp [st₃, st₂, st₁, ht1])
      let newVal := accVal + bitsToNat b
      have hnewVal : bitsToNat (encodeNat accVal) + bitsToNat b = newVal := by
        rw [bitsToNat_encodeNat]
      rw [hnewVal] at s3
      let st₄ := Function.update (Function.update (Function.update st₃ .aX []) .aY [])
        .aOut (encodeNat newVal)
      have s4 := spec_move (c := c) (root := root) .aOut .mAcc .t2
        (by decide) (by decide) (by decide) st₄ (encodeNat newVal)
        (by simp [st₄]) (by simp [st₄, st₃, st₂]) (by simp [st₄, st₃, st₂, st₁, ht2])
      let st₅ := Function.update (Function.update st₄ .aOut []) .mAcc (encodeNat newVal)
      have s5 := Spec.push1 (c := c) (root := root) .mB false st₅
      have hst5b : st₅ .mB = b := by simp [st₅, st₄, st₃, st₂, st₁, hb]
      rw [hst5b] at s5
      let st₆ := Function.update st₅ .mB (false :: b)
      have hnewLen : (encodeNat newVal).length + xs.length ≤ B := by
        have h1 := len_encodeNat_add_le accVal (bitsToNat b)
        have h2 : (encodeNat (bitsToNat b)).length ≤ b.length :=
          len_encodeNat_le_of_lt_pow (bitsToNat_lt_two_pow b)
        dsimp only [newVal]
        simp only [List.length_cons] at hB1 hB2
        omega
      have hrest := ih (false :: b) newVal st₆
        (by simp [st₆, st₅, st₄, st₃, st₂, st₁])
        (by simp [st₆])
        (by simp [st₆, st₅])
        (by simp [st₆, st₅, st₄])
        (by simp [st₆, st₅, st₄])
        (by simp [st₆, st₅])
        (by simp [st₆, st₅, st₄, st₃, st₂, st₁, haf])
        (by simp [st₆, st₅, st₄, st₃, st₂, st₁, ht1])
        (by simp [st₆, st₅, st₄, st₃, st₂, st₁, ht2])
        hnewLen (by simp at hB2 ⊢; omega)
      have hbody := s1.seq (s2.seq (s3.seq (s4.seq s5)))
      have hfin :
          Function.update
            (Function.update (Function.update st₆ .mA []) .mB (List.replicate xs.length false ++ false :: b))
            .mAcc (encodeNat (newVal + bitsToNat xs * bitsToNat (false :: b))) =
          Function.update
            (Function.update (Function.update st .mA []) .mB (List.replicate (true :: xs).length false ++ b))
            .mAcc (encodeNat (accVal + bitsToNat (true :: xs) * bitsToNat b)) := by
        have hrep : List.replicate xs.length false ++ false :: b =
            List.replicate (xs.length + 1) false ++ b := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        have hmul : newVal + bitsToNat xs * bitsToNat (false :: b) =
            accVal + bitsToNat (true :: xs) * bitsToNat b := by
          simp only [newVal, bitsToNat_cons, Bool.toNat_false, Bool.toNat_true, zero_add]; ring
        rw [List.length_cons, hrep, hmul]
        funext k
        by_cases hkm : k = .mAcc
        · subst hkm; simp [st₆, st₅, st₄, st₃, st₂, st₁]
        · by_cases hkb : k = .mB
          · subst hkb; simp [st₆, st₅, st₄, st₃, st₂, st₁]
          · by_cases hka : k = .mA
            · subst hka; simp [st₆, st₅, st₄, st₃, st₂, st₁]
            · by_cases hkx : k = .aX
              · subst hkx; simp [st₆, st₅, st₄, hax]
              · by_cases hky : k = .aY
                · subst hky; simp [st₆, st₅, st₄, hay]
                · by_cases hko : k = .aOut
                  · subst hko; simp [st₆, st₅, hao]
                  · simp [st₆, st₅, st₄, st₃, st₂, st₁, hkm, hkb, hka, hkx, hky, hko]
      rw [hfin] at hrest
      refine (Spec.whilePop_cons_true ha hbody hrest).weaken ?_
      simp only [List.length_cons] at hB1 hB2 ⊢
      have hmul_step : (xs.length + 1) * (35 * (B + 1)) = xs.length * (35 * (B + 1)) + 35 * (B + 1) := by
        ring
      omega

private lemma spec_mulProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l₁ l₂ : List Bool) (st : Reg → List Bool)
    (ha : st .mA = l₁) (hb : st .mB = l₂) (hacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root mulProg st
      (Function.update (Function.update (Function.update st .mA []) .mB [])
        .mAcc (encodeNat (bitsToNat l₁ * bitsToNat l₂)))
      (37 * (l₁.length + l₂.length + 1) ^ 2) := by
  have h0len : (encodeNat 0).length = 0 := rfl
  have h1 := spec_mulLoop (c := c) (root := root) (l₁.length + l₂.length) l₁ l₂ 0 st
    ha hb hacc hax hay hao haf ht1 ht2 (by rw [h0len]; omega) (by omega)
  let st₁ := Function.update
    (Function.update (Function.update st .mA []) .mB (List.replicate l₁.length false ++ l₂))
    .mAcc (encodeNat (0 + bitsToNat l₁ * bitsToNat l₂))
  have h2 := spec_drain (c := c) (root := root) .mB st₁ (List.replicate l₁.length false ++ l₂)
    (by simp [st₁])
  have hfin : Function.update st₁ .mB [] =
      Function.update (Function.update (Function.update st .mA []) .mB [])
        .mAcc (encodeNat (bitsToNat l₁ * bitsToNat l₂)) := by
    funext k
    by_cases hkb : k = .mB
    · subst hkb; simp
    · by_cases hkm : k = .mAcc
      · subst hkm; simp [st₁]
      · by_cases hka : k = .mA
        · subst hka; simp [st₁]
        · simp [st₁, hkb, hkm, hka]
  refine ((h1.seq h2).congr rfl hfin).weaken ?_
  simp only [List.length_append, List.length_replicate]
  set N := l₁.length + l₂.length + 1
  have hle1 : l₁.length * (35 * N) ≤ N * (35 * N) := Nat.mul_le_mul_right _ (by omega)
  have hsq : N * (35 * N) + N + 1 ≤ 37 * N ^ 2 := by
    have : N ^ 2 = N * N := sq N
    have : 1 ≤ N := by omega
    nlinarith
  omega

/-! ### Section 4: `sqrtProg`, `unpairProg`, `pairProg`, and `hornerProg` -/

private def bitStack : ℕ → List Bool
  | 0 => []
  | k + 1 => List.replicate k false ++ [true]

private lemma bitStack_succ (k : ℕ) : bitStack (k + 1) = encodeNat (2 ^ k) :=
  (encodeNat_pow_two k).symm

private lemma bitStack_tail (k : ℕ) : (bitStack (k + 1)).tail = bitStack k := by
  cases k with
  | zero => rfl
  | succ k => simp [bitStack, List.replicate_succ]

private lemma bitStack_len (k : ℕ) : (bitStack k).length = k := by
  cases k with
  | zero => rfl
  | succ k => simp [bitStack]

private def sqrtLoopVal (w : ℕ) : ℕ → ℕ → ℕ
  | 0, root => root
  | k + 1, root =>
    let cand := root + 2 ^ k
    sqrtLoopVal w k (if cand * cand ≤ w then cand else root)

private lemma sqrtLoopVal_spec (w : ℕ) :
    ∀ k root : ℕ, root * root ≤ w → w < (root + 2 ^ k) * (root + 2 ^ k) →
      sqrtLoopVal w k root = Nat.sqrt w := by
  intro k
  induction k with
  | zero =>
    intro root h1 h2
    simp only [sqrtLoopVal, pow_zero] at h2 ⊢
    exact (Nat.eq_sqrt.mpr ⟨h1, h2⟩)
  | succ k ih =>
    intro root h1 h2
    simp only [sqrtLoopVal]
    set cand := root + 2 ^ k
    have hcand2 : cand + 2 ^ k = root + 2 ^ (k + 1) := by
      simp only [cand, pow_succ']; omega
    by_cases hc : cand * cand ≤ w
    · simp only [hc, ↓reduceIte]
      apply ih cand hc
      rwa [hcand2]
    · simp only [hc, ↓reduceIte]
      apply ih root h1
      exact Nat.lt_of_not_ge hc

private lemma sqrtLoopVal_init (w : ℕ) :
    sqrtLoopVal w ((encodeNat w).length + 1) 0 = Nat.sqrt w := by
  apply sqrtLoopVal_spec w ((encodeNat w).length + 1) 0 (by simp)
  have hw := lt_two_pow_len_encodeNat w
  have h1 : 2 ^ (encodeNat w).length ≤ 2 ^ ((encodeNat w).length + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  have hpos : 1 ≤ 2 ^ ((encodeNat w).length + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ ((encodeNat w).length + 1) ≤
      2 ^ ((encodeNat w).length + 1) * 2 ^ ((encodeNat w).length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [zero_add]
  omega

private def sqrtIterProg : SProg :=
  .seq (copy .uRoot .aX .t2)
    (.seq (copy .uBit .aY .t2)
      (.seq addProg
        (.seq (move .aOut .uCand .t2)
          (.seq (copy .uCand .mA .t2)
            (.seq (copy .uCand .mB .t2)
              (.seq mulProg
                (.seq (copy .uW .aX .t2)
                  (.seq (move .mAcc .aY .t2)
                    (.seq subProg
                      (.seq
                        (.popBranch .aFlag
                          (.seq (drain .aOut) (.seq (drain .uRoot) (move .uCand .uRoot .t2)))
                          .skip
                          (drain .uCand))
                        (popDrop .uBit)))))))))))

private def sqrtInitProg : SProg :=
  .seq (push1 .uBit true)
    (.seq (push1 .uCnt false)
      (.seq
        (.whilePop .uW
          (.seq (push1 .t1 false) (.seq (push1 .uBit false) (push1 .uCnt false)))
          (.seq (push1 .t1 true) (.seq (push1 .uBit false) (push1 .uCnt false))))
        (moveRev .t1 .uW)))

private def sqrtProg : SProg :=
  .seq sqrtInitProg (.whilePop .uCnt sqrtIterProg .skip)

private lemma spec_sqrtInitLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l accT accB accC : List Bool) (st : Reg → List Bool)
    (hw : st .uW = l) (ht : st .t1 = accT) (hb : st .uBit = accB) (hc : st .uCnt = accC) :
    Spec c root
      (.whilePop .uW
        (.seq (push1 .t1 false) (.seq (push1 .uBit false) (push1 .uCnt false)))
        (.seq (push1 .t1 true) (.seq (push1 .uBit false) (push1 .uCnt false))))
      st
      (Function.update
        (Function.update
          (Function.update (Function.update st .uW []) .t1 (l.reverse ++ accT))
          .uBit (List.replicate l.length false ++ accB))
        .uCnt (List.replicate l.length false ++ accC))
      (4 * l.length + 1) := by
  induction l generalizing accT accB accC st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 .t1 false) (.seq (push1 .uBit false) (push1 .uCnt false)))
      (pT := .seq (push1 .t1 true) (.seq (push1 .uBit false) (push1 .uCnt false))) hw
    refine h.congr rfl ?_
    funext k
    by_cases hkc : k = .uCnt
    · subst hkc; simp [hc]
    · by_cases hkb : k = .uBit
      · subst hkb; simp [hb]
      · by_cases hkt : k = .t1
        · subst hkt; simp [ht]
        · by_cases hkw : k = .uW
          · subst hkw; simp [hw]
          · simp [hkc, hkb, hkt, hkw]
  | cons b tl ih =>
    let st₁ := Function.update st .uW tl
    have hp1 := Spec.push1 (c := c) (root := root) .t1 b st₁
    have hst1t : st₁ .t1 = accT := by simp [st₁, ht]
    rw [hst1t] at hp1
    let st₂ := Function.update st₁ .t1 (b :: accT)
    have hp2 := Spec.push1 (c := c) (root := root) .uBit false st₂
    have hst2b : st₂ .uBit = accB := by simp [st₂, st₁, hb]
    rw [hst2b] at hp2
    let st₃ := Function.update st₂ .uBit (false :: accB)
    have hp3 := Spec.push1 (c := c) (root := root) .uCnt false st₃
    have hst3c : st₃ .uCnt = accC := by simp [st₃, st₂, st₁, hc]
    rw [hst3c] at hp3
    let st₄ := Function.update st₃ .uCnt (false :: accC)
    have hrest := ih (b :: accT) (false :: accB) (false :: accC) st₄
      (by simp [st₄, st₃, st₂, st₁]) (by simp [st₄, st₃, st₂]) (by simp [st₄, st₃]) (by simp [st₄])
    have hfin :
        Function.update
          (Function.update
            (Function.update (Function.update st₄ .uW []) .t1 (tl.reverse ++ b :: accT))
            .uBit (List.replicate tl.length false ++ false :: accB))
          .uCnt (List.replicate tl.length false ++ false :: accC) =
        Function.update
          (Function.update
            (Function.update (Function.update st .uW []) .t1 ((b :: tl).reverse ++ accT))
            .uBit (List.replicate (b :: tl).length false ++ accB))
          .uCnt (List.replicate (b :: tl).length false ++ accC) := by
      have hrb : List.replicate tl.length false ++ false :: accB =
          List.replicate (tl.length + 1) false ++ accB := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      have hrc : List.replicate tl.length false ++ false :: accC =
          List.replicate (tl.length + 1) false ++ accC := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        hrb, hrc]
      funext k
      by_cases hkc : k = .uCnt
      · subst hkc; simp [st₄, st₃, st₂, st₁]
      · by_cases hkb : k = .uBit
        · subst hkb; simp [st₄, st₃, st₂, st₁]
        · by_cases hkt : k = .t1
          · subst hkt; simp [st₄, st₃, st₂, st₁]
          · by_cases hkw : k = .uW
            · subst hkw; simp [st₄, st₃, st₂, st₁]
            · simp [st₄, st₃, st₂, st₁, hkc, hkb, hkt, hkw]
    rw [hfin] at hrest
    have hbody := hp1.seq (hp2.seq hp3)
    cases b with
    | false => exact (Spec.whilePop_cons_false hw hbody hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hw hbody hrest).weaken (by simp; omega)

private lemma spec_sqrtInitProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (w : ℕ) (st : Reg → List Bool)
    (hw : st .uW = encodeNat w) (hb : st .uBit = []) (hc : st .uCnt = []) (ht : st .t1 = []) :
    Spec c root sqrtInitProg st
      (Function.update
        (Function.update st .uBit (bitStack ((encodeNat w).length + 1)))
        .uCnt (List.replicate ((encodeNat w).length + 1) false))
      (6 * (encodeNat w).length + 4) := by
  have p1 := Spec.push1 (c := c) (root := root) .uBit true st
  rw [hb] at p1
  let st₁ := Function.update st .uBit [true]
  have p2 := Spec.push1 (c := c) (root := root) .uCnt false st₁
  have hst1c : st₁ .uCnt = [] := by simp [st₁, hc]
  rw [hst1c] at p2
  let st₂ := Function.update st₁ .uCnt [false]
  have p3 := spec_sqrtInitLoop (c := c) (root := root) (encodeNat w) [] [true] [false] st₂
    (by simp [st₂, st₁, hw]) (by simp [st₂, st₁, ht]) (by simp [st₂, st₁]) (by simp [st₂])
  let st₃ := Function.update
    (Function.update
      (Function.update (Function.update st₂ .uW []) .t1 ((encodeNat w).reverse ++ []))
      .uBit (List.replicate (encodeNat w).length false ++ [true]))
    .uCnt (List.replicate (encodeNat w).length false ++ [false])
  have p4 := spec_moveRev (c := c) (root := root) .t1 .uW (by decide) st₃ (encodeNat w).reverse
    (by simp [st₃]) (by simp [st₃])
  have hfin : Function.update (Function.update st₃ .t1 []) .uW (encodeNat w).reverse.reverse =
      Function.update
        (Function.update st .uBit (bitStack ((encodeNat w).length + 1)))
        .uCnt (List.replicate ((encodeNat w).length + 1) false) := by
    have hrep : List.replicate (encodeNat w).length false ++ [false] =
        List.replicate ((encodeNat w).length + 1) false := List.replicate_succ'.symm
    funext k
    by_cases hkw : k = .uW
    · subst hkw; simp [hw]
    · by_cases hkt : k = .t1
      · subst hkt; simp [ht]
      · by_cases hkc : k = .uCnt
        · subst hkc; simp [st₃, hrep]
        · by_cases hkb : k = .uBit
          · subst hkb; simp [st₃, bitStack]
          · simp [st₃, st₂, st₁, hkw, hkt, hkc, hkb]
  exact ((p1.seq (p2.seq (p3.seq p4))).congr rfl hfin).weaken (by simp; omega)

private lemma spec_sqrtIterProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (w r k : ℕ) (st : Reg → List Bool)
    (hw : st .uW = encodeNat w) (hr : st .uRoot = encodeNat r)
    (hb : st .uBit = bitStack (k + 1)) (hca : st .uCand = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = [])
    (hrw : r * r ≤ w) (hkL : k ≤ (encodeNat w).length) :
    Spec c root sqrtIterProg st
      (Function.update
        (Function.update st .uRoot (encodeNat (if (r + 2 ^ k) * (r + 2 ^ k) ≤ w then r + 2 ^ k else r)))
        .uBit (bitStack k))
      (650 * ((encodeNat w).length + 1) ^ 2) := by
  set L := (encodeNat w).length
  have hr_le_w : r ≤ w := le_trans (Nat.le_mul_self r) hrw
  have hr_len : (encodeNat r).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hr_le_w
  set cand := r + 2 ^ k
  have hcand_len : (encodeNat cand).length ≤ L + 1 := by
    apply len_encodeNat_le_of_lt_pow
    have hw' : w < 2 ^ L := lt_two_pow_len_encodeNat w
    have hk' : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hkL
    rw [pow_succ']
    omega
  have hsq_len : (encodeNat (cand * cand)).length ≤ 2 * (L + 1) := by
    have := len_encodeNat_mul_le cand cand
    omega
  have s1 := spec_copy (c := c) (root := root) .uRoot .aX .t2
    (by decide) (by decide) (by decide) st (encodeNat r) hr hax ht2
  let st₁ := Function.update st .aX (encodeNat r)
  have s2 := spec_copy (c := c) (root := root) .uBit .aY .t2
    (by decide) (by decide) (by decide) st₁ (encodeNat (2 ^ k))
    (by simp [st₁, hb, bitStack_succ]) (by simp [st₁, hay]) (by simp [st₁, ht2])
  let st₂ := Function.update st₁ .aY (encodeNat (2 ^ k))
  have s3 := spec_addProg (c := c) (root := root) (encodeNat r) (encodeNat (2 ^ k)) st₂
    (by simp [st₂, st₁]) (by simp [st₂])
    (by simp [st₂, st₁, hao]) (by simp [st₂, st₁, haf]) (by simp [st₂, st₁, ht1])
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at s3
  let st₃ := Function.update (Function.update (Function.update st₂ .aX []) .aY [])
    .aOut (encodeNat cand)
  have s4 := spec_move (c := c) (root := root) .aOut .uCand .t2
    (by decide) (by decide) (by decide) st₃ (encodeNat cand)
    (by simp [st₃]) (by simp [st₃, st₂, st₁, hca]) (by simp [st₃, st₂, st₁, ht2])
  let st₄ := Function.update (Function.update st₃ .aOut []) .uCand (encodeNat cand)
  have s5 := spec_copy (c := c) (root := root) .uCand .mA .t2
    (by decide) (by decide) (by decide) st₄ (encodeNat cand)
    (by simp [st₄]) (by simp [st₄, st₃, st₂, st₁, hma]) (by simp [st₄, st₃, st₂, st₁, ht2])
  let st₅ := Function.update st₄ .mA (encodeNat cand)
  have s6 := spec_copy (c := c) (root := root) .uCand .mB .t2
    (by decide) (by decide) (by decide) st₅ (encodeNat cand)
    (by simp [st₅, st₄]) (by simp [st₅, st₄, st₃, st₂, st₁, hmb]) (by simp [st₅, st₄, st₃, st₂, st₁, ht2])
  let st₆ := Function.update st₅ .mB (encodeNat cand)
  have s7 := spec_mulProg (c := c) (root := root) (encodeNat cand) (encodeNat cand) st₆
    (by simp [st₆, st₅]) (by simp [st₆]) (by simp [st₆, st₅, st₄, st₃, st₂, st₁, hmacc])
    (by simp [st₆, st₅, st₄, st₃]) (by simp [st₆, st₅, st₄, st₃]) (by simp [st₆, st₅, st₄])
    (by simp [st₆, st₅, st₄, st₃, st₂, st₁, haf]) (by simp [st₆, st₅, st₄, st₃, st₂, st₁, ht1])
    (by simp [st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  rw [bitsToNat_encodeNat] at s7
  let st₇ := Function.update (Function.update (Function.update st₆ .mA []) .mB [])
    .mAcc (encodeNat (cand * cand))
  have s8 := spec_copy (c := c) (root := root) .uW .aX .t2
    (by decide) (by decide) (by decide) st₇ (encodeNat w)
    (by simp [st₇, st₆, st₅, st₄, st₃, st₂, st₁, hw]) (by simp [st₇, st₆, st₅, st₄, st₃])
    (by simp [st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  let st₈ := Function.update st₇ .aX (encodeNat w)
  have s9 := spec_move (c := c) (root := root) .mAcc .aY .t2
    (by decide) (by decide) (by decide) st₈ (encodeNat (cand * cand))
    (by simp [st₈, st₇]) (by simp [st₈, st₇, st₆, st₅, st₄, st₃])
    (by simp [st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  let st₉ := Function.update (Function.update st₈ .mAcc []) .aY (encodeNat (cand * cand))
  have s10 := spec_subProg (c := c) (root := root) (encodeNat w) (encodeNat (cand * cand)) st₉
    (by simp [st₉, st₈]) (by simp [st₉])
    (by simp [st₉, st₈, st₇, st₆, st₅, st₄]) (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, haf])
    (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht1])
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at s10
  have hbitLen : (encodeNat (2 ^ k)).length = k + 1 := by
    rw [encodeNat_pow_two]; simp
  by_cases hle : cand * cand ≤ w
  · have hnotlt : ¬ (w < cand * cand) := by omega
    simp only [hnotlt, ↓reduceIte] at s10
    simp only [hle, ↓reduceIte]
    let st₁₀ := Function.update (Function.update (Function.update st₉ .aX []) .aY [])
      .aOut (encodeNat (w - cand * cand))
    have d1 := spec_drain (c := c) (root := root) .aOut st₁₀ (encodeNat (w - cand * cand))
      (by simp [st₁₀])
    let st₁₁ := Function.update st₁₀ .aOut []
    have d2 := spec_drain (c := c) (root := root) .uRoot st₁₁ (encodeNat r)
      (by simp [st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hr])
    let st₁₂ := Function.update st₁₁ .uRoot []
    have d3 := spec_move (c := c) (root := root) .uCand .uRoot .t2
      (by decide) (by decide) (by decide) st₁₂ (encodeNat cand)
      (by simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄])
      (by simp [st₁₂])
      (by simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
    have s11 := Spec.popBranch_nil (r := .aFlag) (pF := .skip) (pT := drain .uCand)
      (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, haf]) (d1.seq (d2.seq d3))
    let st₁₃ := Function.update (Function.update st₁₂ .uCand []) .uRoot (encodeNat cand)
    have hbit_cons : ∃ b tl, bitStack (k + 1) = b :: tl ∧ tl = bitStack k := by
      cases k with
      | zero => exact ⟨true, [], rfl, rfl⟩
      | succ k' => exact ⟨false, bitStack (k' + 1), by simp [bitStack, List.replicate_succ], rfl⟩
    rcases hbit_cons with ⟨b0, tl0, hbc, htl0⟩
    have s12 := spec_popDrop_cons (c := c) (root := root) (r := .uBit) (st := st₁₃) (b := b0) (tl := tl0)
      (by simp [st₁₃, st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hb, hbc])
    rw [htl0] at s12
    have hfin : Function.update st₁₃ .uBit (bitStack k) =
        Function.update (Function.update st .uRoot (encodeNat cand)) .uBit (bitStack k) := by
      funext j
      by_cases hjb : j = .uBit
      · subst hjb; simp
      · by_cases hjr : j = .uRoot
        · subst hjr; simp [st₁₃]
        · by_cases hjc : j = .uCand
          · subst hjc; simp [st₁₃, hca]
          · by_cases hjo : j = .aOut
            · subst hjo; simp [st₁₃, st₁₂, st₁₁, hao]
            · by_cases hjy : j = .aY
              · subst hjy; simp [st₁₃, st₁₂, st₁₁, st₁₀, hay]
              · by_cases hjx : j = .aX
                · subst hjx; simp [st₁₃, st₁₂, st₁₁, st₁₀, hax]
                · by_cases hjma : j = .mAcc
                  · subst hjma; simp [st₁₃, st₁₂, st₁₁, st₁₀, st₉, hmacc]
                  · by_cases hjmb : j = .mB
                    · subst hjmb; simp [st₁₃, st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, hmb]
                    · by_cases hjmaa : j = .mA
                      · subst hjmaa; simp [st₁₃, st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, hma]
                      · simp [st₁₃, st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁,
                          hjb, hjr, hjc, hjo, hjy, hjx, hjma, hjmb, hjmaa]
    have hsub_len : (encodeNat (w - cand * cand)).length ≤ L :=
      OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (Nat.sub_le _ _)
    have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12))))))))))
    refine (hall.congr rfl hfin).weaken ?_
    have hsq_bnd : ((encodeNat cand).length + (encodeNat cand).length + 1) ^ 2 ≤ (3 * (L + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hlin : L + 1 ≤ (L + 1) ^ 2 := by
      have : 1 ≤ L + 1 := by omega
      nlinarith
    have h9 : (3 * (L + 1)) ^ 2 = 9 * (L + 1) ^ 2 := by ring
    omega
  · have hlt : w < cand * cand := Nat.lt_of_not_ge hle
    simp only [hlt, ↓reduceIte] at s10
    simp only [hle, ↓reduceIte]
    let st₁₀ := Function.update (Function.update (Function.update st₉ .aX []) .aY []) .aFlag [true]
    let st₁₀' := Function.update st₁₀ .aFlag []
    have d1 := spec_drain (c := c) (root := root) .uCand st₁₀' (encodeNat cand)
      (by simp [st₁₀', st₁₀, st₉, st₈, st₇, st₆, st₅, st₄])
    have s11 := Spec.popBranch_cons_true (r := .aFlag)
      (p0 := .seq (drain .aOut) (.seq (drain .uRoot) (move .uCand .uRoot .t2)))
      (pF := .skip) (by simp [st₁₀]) d1
    let st₁₁ := Function.update st₁₀' .uCand []
    have hbit_cons : ∃ b tl, bitStack (k + 1) = b :: tl ∧ tl = bitStack k := by
      cases k with
      | zero => exact ⟨true, [], rfl, rfl⟩
      | succ k' => exact ⟨false, bitStack (k' + 1), by simp [bitStack, List.replicate_succ], rfl⟩
    rcases hbit_cons with ⟨b0, tl0, hbc, htl0⟩
    have s12 := spec_popDrop_cons (c := c) (root := root) (r := .uBit) (st := st₁₁) (b := b0) (tl := tl0)
      (by simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hb, hbc])
    rw [htl0] at s12
    have hfin : Function.update st₁₁ .uBit (bitStack k) =
        Function.update (Function.update st .uRoot (encodeNat r)) .uBit (bitStack k) := by
      funext j
      by_cases hjb : j = .uBit
      · subst hjb; simp
      · by_cases hjr : j = .uRoot
        · subst hjr; simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hr]
        · by_cases hjc : j = .uCand
          · subst hjc; simp [st₁₁, hca]
          · by_cases hjf : j = .aFlag
            · subst hjf; simp [st₁₁, st₁₀', haf]
            · by_cases hjy : j = .aY
              · subst hjy; simp [st₁₁, st₁₀', st₁₀, hay]
              · by_cases hjx : j = .aX
                · subst hjx; simp [st₁₁, st₁₀', st₁₀, hax]
                · by_cases hjma : j = .mAcc
                  · subst hjma; simp [st₁₁, st₁₀', st₁₀, st₉, hmacc]
                  · by_cases hjmb : j = .mB
                    · subst hjmb; simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, hmb]
                    · by_cases hjmaa : j = .mA
                      · subst hjmaa; simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, hma]
                      · by_cases hjo : j = .aOut
                        · subst hjo; simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, hao]
                        · simp [st₁₁, st₁₀', st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁,
                            hjb, hjr, hjc, hjf, hjy, hjx, hjma, hjmb, hjmaa, hjo]
    have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12))))))))))
    refine (hall.congr rfl hfin).weaken ?_
    have hsq_bnd : ((encodeNat cand).length + (encodeNat cand).length + 1) ^ 2 ≤ (3 * (L + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hlin : L + 1 ≤ (L + 1) ^ 2 := by
      have : 1 ≤ L + 1 := by omega
      nlinarith
    have h9 : (3 * (L + 1)) ^ 2 = 9 * (L + 1) ^ 2 := by ring
    omega

private lemma spec_sqrtLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (w : ℕ) (k r : ℕ) (st : Reg → List Bool)
    (hw : st .uW = encodeNat w) (hr : st .uRoot = encodeNat r)
    (hb : st .uBit = bitStack k) (hcnt : st .uCnt = List.replicate k false)
    (hca : st .uCand = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = [])
    (hrw : r * r ≤ w) (hkL : k ≤ (encodeNat w).length + 1) :
    Spec c root (.whilePop .uCnt sqrtIterProg .skip) st
      (Function.update
        (Function.update (Function.update st .uCnt []) .uBit [])
        .uRoot (encodeNat (sqrtLoopVal w k r)))
      (k * (650 * ((encodeNat w).length + 1) ^ 2 + 1) + 1) := by
  induction k generalizing r st with
  | zero =>
    have h := Spec.whilePop_nil (c := c) (root := root) (pF := sqrtIterProg) (pT := .skip)
      (by simpa using hcnt)
    refine (h.congr rfl ?_).weaken (by simp)
    funext j
    by_cases hjr : j = .uRoot
    · subst hjr; simp [sqrtLoopVal, hr]
    · by_cases hjb : j = .uBit
      · subst hjb; simp [bitStack] at hb; simp [hb]
      · by_cases hjc : j = .uCnt
        · subst hjc; simp at hcnt; simp [hcnt]
        · simp [hjr, hjb, hjc]
  | succ k ih =>
    let st₁ := Function.update st .uCnt (List.replicate k false)
    have hbody := spec_sqrtIterProg (c := c) (root := root) w r k st₁
      (by simp [st₁, hw]) (by simp [st₁, hr]) (by simp [st₁, hb]) (by simp [st₁, hca])
      (by simp [st₁, hma]) (by simp [st₁, hmb]) (by simp [st₁, hmacc])
      (by simp [st₁, hax]) (by simp [st₁, hay]) (by simp [st₁, hao])
      (by simp [st₁, haf]) (by simp [st₁, ht1]) (by simp [st₁, ht2])
      hrw (by omega)
    set r' := if (r + 2 ^ k) * (r + 2 ^ k) ≤ w then r + 2 ^ k else r
    have hrw' : r' * r' ≤ w := by
      dsimp only [r']
      split_ifs with h
      · exact h
      · exact hrw
    let st₂ := Function.update (Function.update st₁ .uRoot (encodeNat r')) .uBit (bitStack k)
    have hrest := ih r' st₂
      (by simp [st₂, st₁, hw]) (by simp [st₂]) (by simp [st₂]) (by simp [st₂, st₁])
      (by simp [st₂, st₁, hca]) (by simp [st₂, st₁, hma]) (by simp [st₂, st₁, hmb])
      (by simp [st₂, st₁, hmacc]) (by simp [st₂, st₁, hax]) (by simp [st₂, st₁, hay])
      (by simp [st₂, st₁, hao]) (by simp [st₂, st₁, haf]) (by simp [st₂, st₁, ht1])
      (by simp [st₂, st₁, ht2]) hrw' (by omega)
    have hfin :
        Function.update (Function.update (Function.update st₂ .uCnt []) .uBit [])
          .uRoot (encodeNat (sqrtLoopVal w k r')) =
        Function.update (Function.update (Function.update st .uCnt []) .uBit [])
          .uRoot (encodeNat (sqrtLoopVal w (k + 1) r)) := by
      simp only [sqrtLoopVal]
      funext j
      by_cases hjr : j = .uRoot
      · subst hjr; simp [r']
      · by_cases hjb : j = .uBit
        · subst hjb; simp
        · by_cases hjc : j = .uCnt
          · subst hjc; simp
          · simp [st₂, st₁, hjr, hjb, hjc]
    rw [hfin] at hrest
    refine (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hcnt) hbody hrest).weaken ?_
    have : (k + 1) * (650 * ((encodeNat w).length + 1) ^ 2 + 1) =
        k * (650 * ((encodeNat w).length + 1) ^ 2 + 1) + (650 * ((encodeNat w).length + 1) ^ 2 + 1) := by
      ring
    omega

private lemma spec_sqrtProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (w : ℕ) (st : Reg → List Bool)
    (hw : st .uW = encodeNat w) (hr : st .uRoot = [])
    (hb : st .uBit = []) (hca : st .uCand = []) (hcnt : st .uCnt = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root sqrtProg st
      (Function.update st .uRoot (encodeNat (Nat.sqrt w)))
      (670 * ((encodeNat w).length + 1) ^ 3) := by
  have p1 := spec_sqrtInitProg (c := c) (root := root) w st hw hb hcnt ht1
  let st₁ := Function.update (Function.update st .uBit (bitStack ((encodeNat w).length + 1)))
    .uCnt (List.replicate ((encodeNat w).length + 1) false)
  have p2 := spec_sqrtLoop (c := c) (root := root) w ((encodeNat w).length + 1) 0 st₁
    (by simp [st₁, hw]) (by simp [st₁, hr]; rfl) (by simp [st₁]) (by simp [st₁])
    (by simp [st₁, hca]) (by simp [st₁, hma]) (by simp [st₁, hmb]) (by simp [st₁, hmacc])
    (by simp [st₁, hax]) (by simp [st₁, hay]) (by simp [st₁, hao])
    (by simp [st₁, haf]) (by simp [st₁, ht1]) (by simp [st₁, ht2]) (by simp) le_rfl
  rw [sqrtLoopVal_init] at p2
  have hfin : Function.update (Function.update (Function.update st₁ .uCnt []) .uBit [])
      .uRoot (encodeNat (Nat.sqrt w)) =
      Function.update st .uRoot (encodeNat (Nat.sqrt w)) := by
    funext j
    by_cases hjr : j = .uRoot
    · subst hjr; simp
    · by_cases hjb : j = .uBit
      · subst hjb; simp [hb]
      · by_cases hjc : j = .uCnt
        · subst hjc; simp [hcnt]
        · simp [st₁, hjr, hjb, hjc]
  refine ((p1.seq p2).congr rfl hfin).weaken ?_
  set N := (encodeNat w).length + 1
  have h1 : 1 ≤ N := by omega
  have hsq : N ≤ N ^ 2 := by nlinarith
  have hcube : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hexp : N * (650 * N ^ 2 + 1) = 650 * N ^ 3 + N := by ring
  omega

/-! #### `unpairProg` and `pairProg` -/

private def unpairProg : SProg :=
  .seq sqrtProg
    (.seq (copy .uRoot .mA .t2)
      (.seq (copy .uRoot .mB .t2)
        (.seq mulProg
          (.seq (move .uW .aX .t2)
            (.seq (move .mAcc .aY .t2)
              (.seq subProg
                (.seq (move .aOut .uBit .t2)
                  (.seq (copy .uBit .aX .t2)
                    (.seq (copy .uRoot .aY .t2)
                      (.seq subProg
                        (.popBranch .aFlag
                          (.seq (drain .uBit) (move .aOut .uBit .t2))
                          .skip
                          (.seq (move .uRoot .uCand .t2)
                            (.seq (move .uBit .uRoot .t2)
                              (move .uCand .uBit .t2))))))))))))))

private lemma spec_unpairProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (w : ℕ) (st : Reg → List Bool)
    (hw : st .uW = encodeNat w) (hr : st .uRoot = [])
    (hb : st .uBit = []) (hca : st .uCand = []) (hcnt : st .uCnt = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root unpairProg st
      (Function.update
        (Function.update (Function.update st .uW []) .uRoot (encodeNat w.unpair.1))
        .uBit (encodeNat w.unpair.2))
      (1200 * ((encodeNat w).length + 1) ^ 3) := by
  set L := (encodeNat w).length
  set s := Nat.sqrt w
  have hs_le : s * s ≤ w := Nat.sqrt_le w
  have hs_le_w : s ≤ w := le_trans (Nat.le_mul_self s) hs_le
  have hs_len : (encodeNat s).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hs_le_w
  have hsq_len : (encodeNat (s * s)).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hs_le
  set rem := w - s * s
  have hrem_len : (encodeNat rem).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (Nat.sub_le _ _)
  have s1 := spec_sqrtProg (c := c) (root := root) w st hw hr hb hca hcnt hma hmb hmacc
    hax hay hao haf ht1 ht2
  let st₁ := Function.update st .uRoot (encodeNat s)
  have s2 := spec_copy (c := c) (root := root) .uRoot .mA .t2
    (by decide) (by decide) (by decide) st₁ (encodeNat s)
    (by simp [st₁]) (by simp [st₁, hma]) (by simp [st₁, ht2])
  let st₂ := Function.update st₁ .mA (encodeNat s)
  have s3 := spec_copy (c := c) (root := root) .uRoot .mB .t2
    (by decide) (by decide) (by decide) st₂ (encodeNat s)
    (by simp [st₂, st₁]) (by simp [st₂, st₁, hmb]) (by simp [st₂, st₁, ht2])
  let st₃ := Function.update st₂ .mB (encodeNat s)
  have s4 := spec_mulProg (c := c) (root := root) (encodeNat s) (encodeNat s) st₃
    (by simp [st₃, st₂]) (by simp [st₃]) (by simp [st₃, st₂, st₁, hmacc])
    (by simp [st₃, st₂, st₁, hax]) (by simp [st₃, st₂, st₁, hay]) (by simp [st₃, st₂, st₁, hao])
    (by simp [st₃, st₂, st₁, haf]) (by simp [st₃, st₂, st₁, ht1]) (by simp [st₃, st₂, st₁, ht2])
  rw [bitsToNat_encodeNat] at s4
  let st₄ := Function.update (Function.update (Function.update st₃ .mA []) .mB [])
    .mAcc (encodeNat (s * s))
  have s5 := spec_move (c := c) (root := root) .uW .aX .t2
    (by decide) (by decide) (by decide) st₄ (encodeNat w)
    (by simp [st₄, st₃, st₂, st₁, hw]) (by simp [st₄, st₃, st₂, st₁, hax])
    (by simp [st₄, st₃, st₂, st₁, ht2])
  let st₅ := Function.update (Function.update st₄ .uW []) .aX (encodeNat w)
  have s6 := spec_move (c := c) (root := root) .mAcc .aY .t2
    (by decide) (by decide) (by decide) st₅ (encodeNat (s * s))
    (by simp [st₅, st₄]) (by simp [st₅, st₄, st₃, st₂, st₁, hay])
    (by simp [st₅, st₄, st₃, st₂, st₁, ht2])
  let st₆ := Function.update (Function.update st₅ .mAcc []) .aY (encodeNat (s * s))
  have s7 := spec_subProg (c := c) (root := root) (encodeNat w) (encodeNat (s * s)) st₆
    (by simp [st₆, st₅]) (by simp [st₆])
    (by simp [st₆, st₅, st₄, st₃, st₂, st₁, hao]) (by simp [st₆, st₅, st₄, st₃, st₂, st₁, haf])
    (by simp [st₆, st₅, st₄, st₃, st₂, st₁, ht1])
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at s7
  have hnotlt1 : ¬ (w < s * s) := by omega
  simp only [hnotlt1, ↓reduceIte] at s7
  let st₇ := Function.update (Function.update (Function.update st₆ .aX []) .aY [])
    .aOut (encodeNat rem)
  have s8 := spec_move (c := c) (root := root) .aOut .uBit .t2
    (by decide) (by decide) (by decide) st₇ (encodeNat rem)
    (by simp [st₇]) (by simp [st₇, st₆, st₅, st₄, st₃, st₂, st₁, hb])
    (by simp [st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  let st₈ := Function.update (Function.update st₇ .aOut []) .uBit (encodeNat rem)
  have s9 := spec_copy (c := c) (root := root) .uBit .aX .t2
    (by decide) (by decide) (by decide) st₈ (encodeNat rem)
    (by simp [st₈]) (by simp [st₈, st₇]) (by simp [st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  let st₉ := Function.update st₈ .aX (encodeNat rem)
  have s10 := spec_copy (c := c) (root := root) .uRoot .aY .t2
    (by decide) (by decide) (by decide) st₉ (encodeNat s)
    (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁]) (by simp [st₉, st₈, st₇])
    (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
  let st₁₀ := Function.update st₉ .aY (encodeNat s)
  have s11 := spec_subProg (c := c) (root := root) (encodeNat rem) (encodeNat s) st₁₀
    (by simp [st₁₀, st₉]) (by simp [st₁₀])
    (by simp [st₁₀, st₉, st₈]) (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, haf])
    (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht1])
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at s11
  by_cases hlt : rem < s
  · simp only [hlt, ↓reduceIte] at s11
    have hunp : w.unpair = (rem, s) := by
      unfold Nat.unpair; simp [s, rem, hlt]
    let st₁₁ := Function.update (Function.update (Function.update st₁₀ .aX []) .aY []) .aFlag [true]
    let st₁₁' := Function.update st₁₁ .aFlag []
    have sw1 := spec_move (c := c) (root := root) .uRoot .uCand .t2
      (by decide) (by decide) (by decide) st₁₁' (encodeNat s)
      (by simp [st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁])
      (by simp [st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hca])
      (by simp [st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
    let st₁₂ := Function.update (Function.update st₁₁' .uRoot []) .uCand (encodeNat s)
    have sw2 := spec_move (c := c) (root := root) .uBit .uRoot .t2
      (by decide) (by decide) (by decide) st₁₂ (encodeNat rem)
      (by simp [st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈]) (by simp [st₁₂])
      (by simp [st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
    let st₁₃ := Function.update (Function.update st₁₂ .uBit []) .uRoot (encodeNat rem)
    have sw3 := spec_move (c := c) (root := root) .uCand .uBit .t2
      (by decide) (by decide) (by decide) st₁₃ (encodeNat s)
      (by simp [st₁₃, st₁₂]) (by simp [st₁₃])
      (by simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
    have s12 := Spec.popBranch_cons_true (r := .aFlag)
      (p0 := .seq (drain .uBit) (move .aOut .uBit .t2)) (pF := .skip)
      (by simp [st₁₁]) (sw1.seq (sw2.seq sw3))
    have hfin : Function.update (Function.update st₁₃ .uCand []) .uBit (encodeNat s) =
        Function.update (Function.update (Function.update st .uW []) .uRoot (encodeNat w.unpair.1))
          .uBit (encodeNat w.unpair.2) := by
      rw [hunp]
      funext j
      by_cases hjb : j = .uBit
      · subst hjb; simp
      · by_cases hjr : j = .uRoot
        · subst hjr; simp [st₁₃]
        · by_cases hjw : j = .uW
          · subst hjw; simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅]
          · by_cases hjc : j = .uCand
            · subst hjc; simp [hca]
            · by_cases hjf : j = .aFlag
              · subst hjf; simp [st₁₃, st₁₂, st₁₁', haf]
              · by_cases hjo : j = .aOut
                · subst hjo; simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, hao]
                · by_cases hjy : j = .aY
                  · subst hjy; simp [st₁₃, st₁₂, st₁₁', st₁₁, hay]
                  · by_cases hjx : j = .aX
                    · subst hjx; simp [st₁₃, st₁₂, st₁₁', st₁₁, hax]
                    · by_cases hjma : j = .mAcc
                      · subst hjma; simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, hmacc]
                      · by_cases hjmb : j = .mB
                        · subst hjmb; simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, hmb]
                        · by_cases hjmaa : j = .mA
                          · subst hjmaa; simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, hma]
                          · simp [st₁₃, st₁₂, st₁₁', st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁,
                              hjb, hjr, hjw, hjc, hjf, hjo, hjy, hjx, hjma, hjmb, hjmaa]
    have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12))))))))))
    refine (hall.congr rfl hfin).weaken ?_
    set N := L + 1
    have h1 : 1 ≤ N := by omega
    have hsq : N ≤ N ^ 2 := by nlinarith
    have hcube : N ^ 2 ≤ N ^ 3 := by nlinarith
    have hmsq : ((encodeNat s).length + (encodeNat s).length + 1) ^ 2 ≤ (3 * N) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h9 : (3 * N) ^ 2 = 9 * N ^ 2 := by ring
    omega
  · simp only [hlt, ↓reduceIte] at s11
    have hunp : w.unpair = (s, rem - s) := by
      unfold Nat.unpair; simp [s, rem, hlt]
    let st₁₁ := Function.update (Function.update (Function.update st₁₀ .aX []) .aY [])
      .aOut (encodeNat (rem - s))
    have d1 := spec_drain (c := c) (root := root) .uBit st₁₁ (encodeNat rem)
      (by simp [st₁₁, st₁₀, st₉, st₈])
    let st₁₂ := Function.update st₁₁ .uBit []
    have m1 := spec_move (c := c) (root := root) .aOut .uBit .t2
      (by decide) (by decide) (by decide) st₁₂ (encodeNat (rem - s))
      (by simp [st₁₂, st₁₁]) (by simp [st₁₂])
      (by simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, ht2])
    have s12 := Spec.popBranch_nil (r := .aFlag) (pF := .skip)
      (pT := .seq (move .uRoot .uCand .t2) (.seq (move .uBit .uRoot .t2) (move .uCand .uBit .t2)))
      (by simp [st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, haf]) (d1.seq m1)
    have hfin : Function.update (Function.update st₁₂ .aOut []) .uBit (encodeNat (rem - s)) =
        Function.update (Function.update (Function.update st .uW []) .uRoot (encodeNat w.unpair.1))
          .uBit (encodeNat w.unpair.2) := by
      rw [hunp]
      funext j
      by_cases hjb : j = .uBit
      · subst hjb; simp
      · by_cases hjr : j = .uRoot
        · subst hjr; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁]
        · by_cases hjw : j = .uW
          · subst hjw; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅]
          · by_cases hjo : j = .aOut
            · subst hjo; simp [hao]
            · by_cases hjy : j = .aY
              · subst hjy; simp [st₁₂, st₁₁, hay]
              · by_cases hjx : j = .aX
                · subst hjx; simp [st₁₂, st₁₁, hax]
                · by_cases hjma : j = .mAcc
                  · subst hjma; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, hmacc]
                  · by_cases hjmb : j = .mB
                    · subst hjmb; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, hmb]
                    · by_cases hjmaa : j = .mA
                      · subst hjmaa; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, hma]
                      · simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁,
                          hjb, hjr, hjw, hjo, hjy, hjx, hjma, hjmb, hjmaa]
    have hsub_len : (encodeNat (rem - s)).length ≤ L :=
      OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
    have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12))))))))))
    refine (hall.congr rfl hfin).weaken ?_
    set N := L + 1
    have h1 : 1 ≤ N := by omega
    have hsq : N ≤ N ^ 2 := by nlinarith
    have hcube : N ^ 2 ≤ N ^ 3 := by nlinarith
    have hmsq : ((encodeNat s).length + (encodeNat s).length + 1) ^ 2 ≤ (3 * N) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h9 : (3 * N) ^ 2 = 9 * N ^ 2 := by ring
    omega

private def pairBranchGe : SProg :=
  .seq (drain .aOut)
    (.seq (copy .uW .mA .t2)
      (.seq (copy .uW .mB .t2)
        (.seq mulProg
          (.seq (move .mAcc .aX .t2)
            (.seq (move .uW .aY .t2)
              (.seq addProg
                (.seq (move .aOut .aX .t2)
                  (.seq (move .uCand .aY .t2)
                    (.seq addProg (moveRev .aOut .vArg))))))))))

private def pairBranchLt : SProg :=
  .seq (copy .uCand .mA .t2)
    (.seq (copy .uCand .mB .t2)
      (.seq mulProg
        (.seq (drain .uCand)
          (.seq (move .mAcc .aX .t2)
            (.seq (move .uW .aY .t2)
              (.seq addProg (moveRev .aOut .vArg)))))))

private def pairProg : SProg :=
  .seq (copy .uW .aX .t2)
    (.seq (copy .uCand .aY .t2)
      (.seq subProg
        (.popBranch .aFlag pairBranchGe .skip pairBranchLt)))

private lemma spec_pairProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (a b : ℕ) (st : Reg → List Bool)
    (ha : st .uW = encodeNat a) (hb : st .uCand = encodeNat b) (hv : st .vArg = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root pairProg st
      (Function.update
        (Function.update (Function.update st .uW []) .uCand [])
        .vArg (encodeNat (Nat.pair a b)).reverse)
      (400 * ((encodeNat a).length + (encodeNat b).length + 1) ^ 2) := by
  set M := (encodeNat a).length + (encodeNat b).length
  have s1 := spec_copy (c := c) (root := root) .uW .aX .t2
    (by decide) (by decide) (by decide) st (encodeNat a) ha hax ht2
  let st₁ := Function.update st .aX (encodeNat a)
  have s2 := spec_copy (c := c) (root := root) .uCand .aY .t2
    (by decide) (by decide) (by decide) st₁ (encodeNat b)
    (by simp [st₁, hb]) (by simp [st₁, hay]) (by simp [st₁, ht2])
  let st₂ := Function.update st₁ .aY (encodeNat b)
  have s3 := spec_subProg (c := c) (root := root) (encodeNat a) (encodeNat b) st₂
    (by simp [st₂, st₁]) (by simp [st₂])
    (by simp [st₂, st₁, hao]) (by simp [st₂, st₁, haf]) (by simp [st₂, st₁, ht1])
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at s3
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte] at s3
    have hpair : Nat.pair a b = b * b + a := by unfold Nat.pair; simp [hlt]
    let st₃ := Function.update (Function.update (Function.update st₂ .aX []) .aY []) .aFlag [true]
    let st₃' := Function.update st₃ .aFlag []
    have p1 := spec_copy (c := c) (root := root) .uCand .mA .t2
      (by decide) (by decide) (by decide) st₃' (encodeNat b)
      (by simp [st₃', st₃, st₂, st₁, hb]) (by simp [st₃', st₃, st₂, st₁, hma])
      (by simp [st₃', st₃, st₂, st₁, ht2])
    let st₄ := Function.update st₃' .mA (encodeNat b)
    have p2 := spec_copy (c := c) (root := root) .uCand .mB .t2
      (by decide) (by decide) (by decide) st₄ (encodeNat b)
      (by simp [st₄, st₃', st₃, st₂, st₁, hb]) (by simp [st₄, st₃', st₃, st₂, st₁, hmb])
      (by simp [st₄, st₃', st₃, st₂, st₁, ht2])
    let st₅ := Function.update st₄ .mB (encodeNat b)
    have p3 := spec_mulProg (c := c) (root := root) (encodeNat b) (encodeNat b) st₅
      (by simp [st₅, st₄]) (by simp [st₅]) (by simp [st₅, st₄, st₃', st₃, st₂, st₁, hmacc])
      (by simp [st₅, st₄, st₃', st₃]) (by simp [st₅, st₄, st₃', st₃])
      (by simp [st₅, st₄, st₃', st₃, st₂, st₁, hao]) (by simp [st₅, st₄, st₃'])
      (by simp [st₅, st₄, st₃', st₃, st₂, st₁, ht1]) (by simp [st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    rw [bitsToNat_encodeNat] at p3
    let st₆ := Function.update (Function.update (Function.update st₅ .mA []) .mB [])
      .mAcc (encodeNat (b * b))
    have p4 := spec_drain (c := c) (root := root) .uCand st₆ (encodeNat b)
      (by simp [st₆, st₅, st₄, st₃', st₃, st₂, st₁, hb])
    let st₇ := Function.update st₆ .uCand []
    have p5 := spec_move (c := c) (root := root) .mAcc .aX .t2
      (by decide) (by decide) (by decide) st₇ (encodeNat (b * b))
      (by simp [st₇, st₆]) (by simp [st₇, st₆, st₅, st₄, st₃', st₃])
      (by simp [st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₈ := Function.update (Function.update st₇ .mAcc []) .aX (encodeNat (b * b))
    have p6 := spec_move (c := c) (root := root) .uW .aY .t2
      (by decide) (by decide) (by decide) st₈ (encodeNat a)
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ha])
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃', st₃])
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₉ := Function.update (Function.update st₈ .uW []) .aY (encodeNat a)
    have p7 := spec_addProg (c := c) (root := root) (encodeNat (b * b)) (encodeNat a) st₉
      (by simp [st₉, st₈]) (by simp [st₉])
      (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, hao])
      (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃'])
      (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht1])
    rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at p7
    let st₁₀ := Function.update (Function.update (Function.update st₉ .aX []) .aY [])
      .aOut (encodeNat (b * b + a))
    have p8 := spec_moveRev (c := c) (root := root) .aOut .vArg (by decide) st₁₀
      (encodeNat (b * b + a)) (by simp [st₁₀])
      (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, hv])
    have s4 := Spec.popBranch_cons_true (r := .aFlag) (p0 := pairBranchGe) (pF := .skip)
      (by simp [st₃]) (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq p8)))))))
    have hfin : Function.update (Function.update st₁₀ .aOut []) .vArg (encodeNat (b * b + a)).reverse =
        Function.update (Function.update (Function.update st .uW []) .uCand [])
          .vArg (encodeNat (Nat.pair a b)).reverse := by
      rw [hpair]
      funext j
      by_cases hjv : j = .vArg
      · subst hjv; simp
      · by_cases hjo : j = .aOut
        · subst hjo; simp [hao]
        · by_cases hjc : j = .uCand
          · subst hjc; simp [st₁₀, st₉, st₈, st₇]
          · by_cases hjw : j = .uW
            · subst hjw; simp [st₁₀, st₉]
            · by_cases hjy : j = .aY
              · subst hjy; simp [st₁₀, hay]
              · by_cases hjx : j = .aX
                · subst hjx; simp [st₁₀, hax]
                · by_cases hjma : j = .mAcc
                  · subst hjma; simp [st₁₀, st₉, st₈, hmacc]
                  · by_cases hjmb : j = .mB
                    · subst hjmb; simp [st₁₀, st₉, st₈, st₇, st₆, hmb]
                    · by_cases hjmaa : j = .mA
                      · subst hjmaa; simp [st₁₀, st₉, st₈, st₇, st₆, hma]
                      · by_cases hjf : j = .aFlag
                        · subst hjf; simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', haf]
                        · simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁,
                            hjv, hjo, hjc, hjw, hjy, hjx, hjma, hjmb, hjmaa, hjf]
    have hbb_len : (encodeNat (b * b)).length ≤ 2 * (encodeNat b).length := by
      have := len_encodeNat_mul_le b b; omega
    have hpair_len : (encodeNat (b * b + a)).length ≤ 2 * M + 2 := by
      rw [← hpair]; exact len_encodeNat_pair_le a b
    refine ((s1.seq (s2.seq (s3.seq s4))).congr rfl hfin).weaken ?_
    set N := M + 1
    have h1 : 1 ≤ N := by omega
    have hlin : N ≤ N ^ 2 := by nlinarith
    have hmsq : ((encodeNat b).length + (encodeNat b).length + 1) ^ 2 ≤ (2 * N) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    omega
  · simp only [hlt, ↓reduceIte] at s3
    have hpair : Nat.pair a b = a * a + a + b := by unfold Nat.pair; simp [hlt]
    let st₃ := Function.update (Function.update (Function.update st₂ .aX []) .aY [])
      .aOut (encodeNat (a - b))
    have p0 := spec_drain (c := c) (root := root) .aOut st₃ (encodeNat (a - b)) (by simp [st₃])
    let st₃' := Function.update st₃ .aOut []
    have p1 := spec_copy (c := c) (root := root) .uW .mA .t2
      (by decide) (by decide) (by decide) st₃' (encodeNat a)
      (by simp [st₃', st₃, st₂, st₁, ha]) (by simp [st₃', st₃, st₂, st₁, hma])
      (by simp [st₃', st₃, st₂, st₁, ht2])
    let st₄ := Function.update st₃' .mA (encodeNat a)
    have p2 := spec_copy (c := c) (root := root) .uW .mB .t2
      (by decide) (by decide) (by decide) st₄ (encodeNat a)
      (by simp [st₄, st₃', st₃, st₂, st₁, ha]) (by simp [st₄, st₃', st₃, st₂, st₁, hmb])
      (by simp [st₄, st₃', st₃, st₂, st₁, ht2])
    let st₅ := Function.update st₄ .mB (encodeNat a)
    have p3 := spec_mulProg (c := c) (root := root) (encodeNat a) (encodeNat a) st₅
      (by simp [st₅, st₄]) (by simp [st₅]) (by simp [st₅, st₄, st₃', st₃, st₂, st₁, hmacc])
      (by simp [st₅, st₄, st₃', st₃]) (by simp [st₅, st₄, st₃', st₃])
      (by simp [st₅, st₄, st₃']) (by simp [st₅, st₄, st₃', st₃, st₂, st₁, haf])
      (by simp [st₅, st₄, st₃', st₃, st₂, st₁, ht1]) (by simp [st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    rw [bitsToNat_encodeNat] at p3
    let st₆ := Function.update (Function.update (Function.update st₅ .mA []) .mB [])
      .mAcc (encodeNat (a * a))
    have p4 := spec_move (c := c) (root := root) .mAcc .aX .t2
      (by decide) (by decide) (by decide) st₆ (encodeNat (a * a))
      (by simp [st₆]) (by simp [st₆, st₅, st₄, st₃', st₃])
      (by simp [st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₇ := Function.update (Function.update st₆ .mAcc []) .aX (encodeNat (a * a))
    have p5 := spec_move (c := c) (root := root) .uW .aY .t2
      (by decide) (by decide) (by decide) st₇ (encodeNat a)
      (by simp [st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ha])
      (by simp [st₇, st₆, st₅, st₄, st₃', st₃])
      (by simp [st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₈ := Function.update (Function.update st₇ .uW []) .aY (encodeNat a)
    have p6 := spec_addProg (c := c) (root := root) (encodeNat (a * a)) (encodeNat a) st₈
      (by simp [st₈, st₇]) (by simp [st₈])
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃'])
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, haf])
      (by simp [st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht1])
    rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at p6
    let st₉ := Function.update (Function.update (Function.update st₈ .aX []) .aY [])
      .aOut (encodeNat (a * a + a))
    have p7 := spec_move (c := c) (root := root) .aOut .aX .t2
      (by decide) (by decide) (by decide) st₉ (encodeNat (a * a + a))
      (by simp [st₉]) (by simp [st₉])
      (by simp [st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₁₀ := Function.update (Function.update st₉ .aOut []) .aX (encodeNat (a * a + a))
    have p8 := spec_move (c := c) (root := root) .uCand .aY .t2
      (by decide) (by decide) (by decide) st₁₀ (encodeNat b)
      (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, hb])
      (by simp [st₁₀, st₉])
      (by simp [st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht2])
    let st₁₁ := Function.update (Function.update st₁₀ .uCand []) .aY (encodeNat b)
    have p9 := spec_addProg (c := c) (root := root) (encodeNat (a * a + a)) (encodeNat b) st₁₁
      (by simp [st₁₁, st₁₀]) (by simp [st₁₁])
      (by simp [st₁₁, st₁₀])
      (by simp [st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, haf])
      (by simp [st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, ht1])
    rw [bitsToNat_encodeNat, bitsToNat_encodeNat] at p9
    let st₁₂ := Function.update (Function.update (Function.update st₁₁ .aX []) .aY [])
      .aOut (encodeNat (a * a + a + b))
    have p10 := spec_moveRev (c := c) (root := root) .aOut .vArg (by decide) st₁₂
      (encodeNat (a * a + a + b)) (by simp [st₁₂])
      (by simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁, hv])
    have s4 := Spec.popBranch_nil (r := .aFlag) (pF := .skip) (pT := pairBranchLt)
      (by simp [st₃, st₂, st₁, haf])
      (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq (p8.seq (p9.seq p10))))))))))
    have hfin : Function.update (Function.update st₁₂ .aOut []) .vArg (encodeNat (a * a + a + b)).reverse =
        Function.update (Function.update (Function.update st .uW []) .uCand [])
          .vArg (encodeNat (Nat.pair a b)).reverse := by
      rw [hpair]
      funext j
      by_cases hjv : j = .vArg
      · subst hjv; simp
      · by_cases hjo : j = .aOut
        · subst hjo; simp [hao]
        · by_cases hjc : j = .uCand
          · subst hjc; simp [st₁₂, st₁₁]
          · by_cases hjw : j = .uW
            · subst hjw; simp [st₁₂, st₁₁, st₁₀, st₉, st₈]
            · by_cases hjy : j = .aY
              · subst hjy; simp [st₁₂, hay]
              · by_cases hjx : j = .aX
                · subst hjx; simp [st₁₂, hax]
                · by_cases hjma : j = .mAcc
                  · subst hjma; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, hmacc]
                  · by_cases hjmb : j = .mB
                    · subst hjmb; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, hmb]
                    · by_cases hjmaa : j = .mA
                      · subst hjmaa; simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, hma]
                      · simp [st₁₂, st₁₁, st₁₀, st₉, st₈, st₇, st₆, st₅, st₄, st₃', st₃, st₂, st₁,
                          hjv, hjo, hjc, hjw, hjy, hjx, hjma, hjmb, hjmaa]
    have hsub_len : (encodeNat (a - b)).length ≤ M := by
      have := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono (Nat.sub_le a b); omega
    have haa_len : (encodeNat (a * a)).length ≤ 2 * (encodeNat a).length := by
      have := len_encodeNat_mul_le a a; omega
    have haaa_len : (encodeNat (a * a + a)).length ≤ 2 * M + 1 := by
      have := len_encodeNat_add_le (a * a) a; omega
    have hpair_len : (encodeNat (a * a + a + b)).length ≤ 2 * M + 2 := by
      rw [← hpair]; exact len_encodeNat_pair_le a b
    refine ((s1.seq (s2.seq (s3.seq s4))).congr rfl hfin).weaken ?_
    set N := M + 1
    have h1 : 1 ≤ N := by omega
    have hlin : N ≤ N ^ 2 := by nlinarith
    have hmsq : ((encodeNat a).length + (encodeNat a).length + 1) ^ 2 ≤ (2 * N) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    omega

/-! #### Unary Horner evaluator (`hornerProg`) -/

private def addUnary (src tmp dst : Reg) : SProg :=
  .seq (.whilePop src (.seq (push1 tmp false) (push1 dst false)) .skip)
    (moveRev tmp src)

private def hornerStepProg (coeff : ℕ) : SProg :=
  .seq (.whilePop .uLoop (addUnary .uCnt .t1 .t2) .skip)
    (.seq (.pushMany .t2 (List.replicate coeff false))
      (moveRev .t2 .uLoop))

private def hornerProg (p' : Polynomial ℕ) (D : ℕ) : ℕ → SProg
  | 0 => .skip
  | j + 1 => .seq (hornerProg p' D j) (hornerStepProg (p'.coeff (D - 1 - j)))

private lemma spec_addUnary_loop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src tmp dst : Reg)
    (h1 : src ≠ tmp) (h2 : src ≠ dst) (h3 : tmp ≠ dst)
    (n m k : ℕ) (st : Reg → List Bool)
    (hs : st src = List.replicate n false)
    (ht : st tmp = List.replicate m false)
    (hd : st dst = List.replicate k false) :
    Spec c root (.whilePop src (.seq (push1 tmp false) (push1 dst false)) .skip) st
      (Function.update
        (Function.update (Function.update st src []) tmp (List.replicate (n + m) false))
        dst (List.replicate (n + k) false))
      (3 * n + 1) := by
  induction n generalizing m k st with
  | zero =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 tmp false) (push1 dst false)) (pT := .skip) (by simpa using hs)
    refine h.congr rfl ?_
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [hd]
    · by_cases hjt : j = tmp
      · subst hjt; simp [hjd, ht]
      · by_cases hjs : j = src
        · subst hjs; simp at hs; simp [hjd, hjt, hs]
        · simp [hjd, hjt, hjs]
  | succ n ih =>
    let st₁ := Function.update st src (List.replicate n false)
    have hp1 := Spec.push1 (c := c) (root := root) tmp false st₁
    have hst1t : st₁ tmp = List.replicate m false := by simp [st₁, h1.symm, ht]
    rw [hst1t] at hp1
    let st₂ := Function.update st₁ tmp (false :: List.replicate m false)
    have hp2 := Spec.push1 (c := c) (root := root) dst false st₂
    have hst2d : st₂ dst = List.replicate k false := by simp [st₂, st₁, h2.symm, h3.symm, hd]
    rw [hst2d] at hp2
    let st₃ := Function.update st₂ dst (false :: List.replicate k false)
    have hrest := ih (m + 1) (k + 1) st₃
      (by simp [st₃, st₂, st₁, h1, h2])
      (by simp [st₃, st₂, h3, List.replicate_succ])
      (by simp [st₃, List.replicate_succ])
    have hfin :
        Function.update
          (Function.update (Function.update st₃ src []) tmp (List.replicate (n + (m + 1)) false))
          dst (List.replicate (n + (k + 1)) false) =
        Function.update
          (Function.update (Function.update st src []) tmp (List.replicate (n + 1 + m) false))
          dst (List.replicate (n + 1 + k) false) := by
      have hm : n + (m + 1) = n + 1 + m := by omega
      have hk : n + (k + 1) = n + 1 + k := by omega
      rw [hm, hk]
      funext j
      by_cases hjd : j = dst
      · subst hjd; simp [st₃, st₂, st₁]
      · by_cases hjt : j = tmp
        · subst hjt; simp [st₃, st₂, st₁, hjd]
        · by_cases hjs : j = src
          · subst hjs; simp [st₃, st₂, st₁, hjd, hjt]
          · simp [st₃, st₂, st₁, hjd, hjt, hjs]
    rw [hfin] at hrest
    exact (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hs)
      (hp1.seq hp2) hrest).weaken (by omega)

private lemma spec_addUnary {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (src tmp dst : Reg)
    (h1 : src ≠ tmp) (h2 : src ≠ dst) (h3 : tmp ≠ dst)
    (n k : ℕ) (st : Reg → List Bool)
    (hs : st src = List.replicate n false) (ht : st tmp = [])
    (hd : st dst = List.replicate k false) :
    Spec c root (addUnary src tmp dst) st
      (Function.update st dst (List.replicate (n + k) false))
      (5 * n + 2) := by
  have p1 := spec_addUnary_loop (c := c) (root := root) src tmp dst h1 h2 h3 n 0 k st hs
    (by simpa using ht) hd
  let st₁ := Function.update
    (Function.update (Function.update st src []) tmp (List.replicate (n + 0) false))
    dst (List.replicate (n + k) false)
  have p2 := spec_moveRev (c := c) (root := root) tmp src h1.symm st₁ (List.replicate n false)
    (by simp [st₁, h3]) (by simp [st₁, h2, h1])
  have hfin : Function.update (Function.update st₁ tmp []) src (List.replicate n false).reverse =
      Function.update st dst (List.replicate (n + k) false) := by
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [st₁, h2.symm, h3.symm]
    · by_cases hjs : j = src
      · subst hjs; simp [hjd, hs]
      · by_cases hjt : j = tmp
        · subst hjt; simp [hjd, hjs, ht]
        · simp [st₁, hjd, hjs, hjt]
  exact ((p1.seq p2).congr rfl hfin).weaken (by simp; omega)

private lemma spec_hornerMulLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (a n k : ℕ) (st : Reg → List Bool)
    (hl : st .uLoop = List.replicate a false)
    (hc : st .uCnt = List.replicate n false)
    (ht1 : st .t1 = []) (ht2 : st .t2 = List.replicate k false) :
    Spec c root (.whilePop .uLoop (addUnary .uCnt .t1 .t2) .skip) st
      (Function.update (Function.update st .uLoop []) .t2 (List.replicate (a * n + k) false))
      (a * (5 * n + 3) + 1) := by
  induction a generalizing k st with
  | zero =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := addUnary .uCnt .t1 .t2) (pT := .skip) (by simpa using hl)
    refine (h.congr rfl ?_).weaken (by simp)
    funext j
    by_cases hjt : j = .t2
    · subst hjt; simp [ht2]
    · by_cases hjl : j = .uLoop
      · subst hjl; simp at hl; simp [hl]
      · simp [hjt, hjl]
  | succ a ih =>
    let st₁ := Function.update st .uLoop (List.replicate a false)
    have hbody := spec_addUnary (c := c) (root := root) .uCnt .t1 .t2
      (by decide) (by decide) (by decide) n k st₁
      (by simp [st₁, hc]) (by simp [st₁, ht1]) (by simp [st₁, ht2])
    let st₂ := Function.update st₁ .t2 (List.replicate (n + k) false)
    have hrest := ih (n + k) st₂ (by simp [st₂, st₁]) (by simp [st₂, st₁, hc])
      (by simp [st₂, st₁, ht1]) (by simp [st₂])
    have hfin :
        Function.update (Function.update st₂ .uLoop []) .t2 (List.replicate (a * n + (n + k)) false) =
        Function.update (Function.update st .uLoop []) .t2 (List.replicate ((a + 1) * n + k) false) := by
      have har : a * n + (n + k) = (a + 1) * n + k := by ring
      rw [har]
      funext j
      by_cases hjt : j = .t2
      · subst hjt; simp [st₂, st₁]
      · by_cases hjl : j = .uLoop
        · subst hjl; simp [st₂, st₁]
        · simp [st₂, st₁, hjt, hjl]
    rw [hfin] at hrest
    refine (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hl) hbody hrest).weaken ?_
    have : (a + 1) * (5 * n + 3) = a * (5 * n + 3) + (5 * n + 3) := by ring
    omega

private lemma spec_hornerStepProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (coeff a n : ℕ) (st : Reg → List Bool)
    (hl : st .uLoop = List.replicate a false)
    (hc : st .uCnt = List.replicate n false)
    (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root (hornerStepProg coeff) st
      (Function.update st .uLoop (List.replicate (a * n + coeff) false))
      (a * (7 * n + 3) + 2 * coeff + 3) := by
  have p1 := spec_hornerMulLoop (c := c) (root := root) a n 0 st hl hc ht1 (by simpa using ht2)
  let st₁ := Function.update (Function.update st .uLoop []) .t2 (List.replicate (a * n + 0) false)
  have p2 := Spec.pushMany (c := c) (root := root) .t2 (List.replicate coeff false) st₁
  let st₂ := Function.update st₁ .t2 (List.replicate coeff false ++ st₁ .t2)
  have hst2t : st₂ .t2 = List.replicate (a * n + coeff) false := by
    simp only [st₂, st₁, Function.update_self, Nat.add_zero]
    rw [← List.replicate_add, Nat.add_comm]
  have p3 := spec_moveRev (c := c) (root := root) .t2 .uLoop (by decide) st₂
    (List.replicate (a * n + coeff) false) hst2t (by simp [st₂, st₁])
  have hfin : Function.update (Function.update st₂ .t2 []) .uLoop
      (List.replicate (a * n + coeff) false).reverse =
      Function.update st .uLoop (List.replicate (a * n + coeff) false) := by
    funext j
    by_cases hjl : j = .uLoop
    · subst hjl; simp
    · by_cases hjt : j = .t2
      · subst hjt; simp [ht2]
      · simp [st₂, st₁, hjl, hjt]
  refine ((p1.seq (p2.seq p3)).congr rfl hfin).weaken ?_
  simp only [List.length_replicate]
  have : a * (7 * n + 3) = a * (5 * n + 3) + 2 * (a * n) := by ring
  omega

private lemma spec_hornerProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (p' : Polynomial ℕ) (D : ℕ) (hD : p'.natDegree < D) (n j : ℕ) (hj : j ≤ D)
    (st : Reg → List Bool)
    (hl : st .uLoop = []) (hc : st .uCnt = List.replicate n false)
    (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root (hornerProg p' D j) st
      (Function.update st .uLoop (List.replicate (hornerPrefix p' D n j) false))
      (j * (p'.eval (n + 1) * (7 * n + 5) + 3)) := by
  induction j with
  | zero =>
    simp only [hornerProg, zero_mul]
    refine (Spec.skip (c := c) (root := root) st).congr rfl ?_
    funext k
    by_cases hkl : k = .uLoop
    · subst hkl; simp [hornerPrefix, hl]
    · simp [hkl]
  | succ j ih =>
    have p1 := ih (by omega)
    let st₁ := Function.update st .uLoop (List.replicate (hornerPrefix p' D n j) false)
    have p2 := spec_hornerStepProg (c := c) (root := root) (p'.coeff (D - 1 - j))
      (hornerPrefix p' D n j) n st₁ (by simp [st₁]) (by simp [st₁, hc])
      (by simp [st₁, ht1]) (by simp [st₁, ht2])
    have hfin : Function.update st₁ .uLoop
        (List.replicate (hornerPrefix p' D n j * n + p'.coeff (D - 1 - j)) false) =
        Function.update st .uLoop (List.replicate (hornerPrefix p' D n (j + 1)) false) := by
      simp [st₁, hornerPrefix]
    refine ((p1.seq p2).congr rfl hfin).weaken ?_
    have hpre_le := hornerPrefix_le_eval_succ p' hD n j (by omega)
    have hcoeff_le := coeff_le_eval_succ p' n (D - 1 - j)
    have hmul : hornerPrefix p' D n j * (7 * n + 3) ≤ p'.eval (n + 1) * (7 * n + 3) :=
      Nat.mul_le_mul_right _ hpre_le
    have hstep : p'.eval (n + 1) * (7 * n + 3) + 2 * p'.eval (n + 1) =
        p'.eval (n + 1) * (7 * n + 5) := by ring
    have hjmul : (j + 1) * (p'.eval (n + 1) * (7 * n + 5) + 3) =
        j * (p'.eval (n + 1) * (7 * n + 5) + 3) + (p'.eval (n + 1) * (7 * n + 5) + 3) := by ring
    omega

/-! ### Section 5: Shift-XOR loop, `mainProg`, polynomial time bound, and `OMA.solution` -/

private def lenCopyProg : SProg :=
  .seq
    (.whilePop .regX
      (.seq (push1 .t1 false) (push1 .uCnt false))
      (.seq (push1 .t1 true) (push1 .uCnt false)))
    (moveRev .t1 .regX)

private lemma spec_lenCopyLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l acc : List Bool) (m : ℕ) (st : Reg → List Bool)
    (hx : st .regX = l) (ht : st .t1 = acc) (hc : st .uCnt = List.replicate m false) :
    Spec c root
      (.whilePop .regX
        (.seq (push1 .t1 false) (push1 .uCnt false))
        (.seq (push1 .t1 true) (push1 .uCnt false)))
      st
      (Function.update
        (Function.update (Function.update st .regX []) .t1 (l.reverse ++ acc))
        .uCnt (List.replicate (l.length + m) false))
      (3 * l.length + 1) := by
  induction l generalizing acc m st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 .t1 false) (push1 .uCnt false))
      (pT := .seq (push1 .t1 true) (push1 .uCnt false)) hx
    refine h.congr rfl ?_
    funext j
    by_cases hjc : j = .uCnt
    · subst hjc; simp [hc]
    · by_cases hjt : j = .t1
      · subst hjt; simp [ht]
      · by_cases hjx : j = .regX
        · subst hjx; simp [hx]
        · simp [hjc, hjt, hjx]
  | cons b tl ih =>
    let st₁ := Function.update st .regX tl
    have hp1 := Spec.push1 (c := c) (root := root) .t1 b st₁
    have hst1t : st₁ .t1 = acc := by simp [st₁, ht]
    rw [hst1t] at hp1
    let st₂ := Function.update st₁ .t1 (b :: acc)
    have hp2 := Spec.push1 (c := c) (root := root) .uCnt false st₂
    have hst2c : st₂ .uCnt = List.replicate m false := by simp [st₂, st₁, hc]
    rw [hst2c] at hp2
    let st₃ := Function.update st₂ .uCnt (false :: List.replicate m false)
    have hrest := ih (b :: acc) (m + 1) st₃
      (by simp [st₃, st₂, st₁]) (by simp [st₃, st₂]) (by simp [st₃, List.replicate_succ])
    have hfin :
        Function.update
          (Function.update (Function.update st₃ .regX []) .t1 (tl.reverse ++ b :: acc))
          .uCnt (List.replicate (tl.length + (m + 1)) false) =
        Function.update
          (Function.update (Function.update st .regX []) .t1 ((b :: tl).reverse ++ acc))
          .uCnt (List.replicate ((b :: tl).length + m) false) := by
      have hm : tl.length + (m + 1) = (b :: tl).length + m := by simp; omega
      rw [hm]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext j
      by_cases hjc : j = .uCnt
      · subst hjc; simp [st₃, st₂, st₁]
      · by_cases hjt : j = .t1
        · subst hjt; simp [st₃, st₂, st₁]
        · by_cases hjx : j = .regX
          · subst hjx; simp [st₃, st₂, st₁]
          · simp [st₃, st₂, st₁, hjc, hjt, hjx]
    rw [hfin] at hrest
    cases b with
    | false => exact (Spec.whilePop_cons_false hx (hp1.seq hp2) hrest).weaken (by simp; omega)
    | true => exact (Spec.whilePop_cons_true hx (hp1.seq hp2) hrest).weaken (by simp; omega)

private lemma spec_lenCopyProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (l : List Bool) (st : Reg → List Bool)
    (hx : st .regX = l) (hc : st .uCnt = []) (ht : st .t1 = []) :
    Spec c root lenCopyProg st
      (Function.update st .uCnt (List.replicate l.length false))
      (5 * l.length + 2) := by
  have p1 := spec_lenCopyLoop (c := c) (root := root) l [] 0 st hx ht (by simpa using hc)
  let st₁ := Function.update
    (Function.update (Function.update st .regX []) .t1 (l.reverse ++ []))
    .uCnt (List.replicate (l.length + 0) false)
  have p2 := spec_moveRev (c := c) (root := root) .t1 .regX (by decide) st₁ l.reverse
    (by simp [st₁]) (by simp [st₁])
  have hfin : Function.update (Function.update st₁ .t1 []) .regX l.reverse.reverse =
      Function.update st .uCnt (List.replicate l.length false) := by
    funext j
    by_cases hjc : j = .uCnt
    · subst hjc; simp [st₁]
    · by_cases hjx : j = .regX
      · subst hjx; simp [hx]
      · by_cases hjt : j = .t1
        · subst hjt; simp [ht]
        · simp [st₁, hjc, hjx, hjt]
  exact ((p1.seq p2).congr rfl hfin).weaken (by simp; omega)

private def prepRkProg : SProg :=
  .seq
    (.whilePop .uLoop
      (.seq (push1 .uCnt false)
        (.popBranch .regR (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
      .skip)
    (.seq (drain .regR)
      (.seq (moveRev .t1 .regR)
        (.seq (push1 .uCnt false)
          (moveRev .uCnt .uLoop))))

private lemma spec_prepRkLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (k m : ℕ) (rList acc : List Bool) (st : Reg → List Bool)
    (hl : st .uLoop = List.replicate k false) (hr : st .regR = rList)
    (hc : st .uCnt = List.replicate m false) (ht : st .t1 = acc) :
    Spec c root
      (.whilePop .uLoop
        (.seq (push1 .uCnt false)
          (.popBranch .regR (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
        .skip)
      st
      (Function.update
        (Function.update
          (Function.update (Function.update st .uLoop []) .regR (rList.drop k))
          .uCnt (List.replicate (k + m) false))
        .t1 ((padTake k rList).reverse ++ acc))
      (4 * k + 1) := by
  induction k generalizing m rList acc st with
  | zero =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 .uCnt false)
        (.popBranch .regR (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
      (pT := .skip) (by simpa using hl)
    refine h.congr rfl ?_
    funext j
    by_cases hjt : j = .t1
    · subst hjt; simp [padTake, ht]
    · by_cases hjc : j = .uCnt
      · subst hjc; simp [hc]
      · by_cases hjr : j = .regR
        · subst hjr; simp [hr]
        · by_cases hjl : j = .uLoop
          · subst hjl; simp at hl; simp [hl]
          · simp [hjt, hjc, hjr, hjl]
  | succ k ih =>
    let st₁ := Function.update st .uLoop (List.replicate k false)
    have hp1 := Spec.push1 (c := c) (root := root) .uCnt false st₁
    have hst1c : st₁ .uCnt = List.replicate m false := by simp [st₁, hc]
    rw [hst1c] at hp1
    let st₂ := Function.update st₁ .uCnt (false :: List.replicate m false)
    cases rList with
    | nil =>
      have hp2 := Spec.push1 (c := c) (root := root) .t1 false st₂
      have hst2t : st₂ .t1 = acc := by simp [st₂, st₁, ht]
      rw [hst2t] at hp2
      have hbr := Spec.popBranch_nil (r := .regR) (pF := push1 .t1 false) (pT := push1 .t1 true)
        (by simp [st₂, st₁, hr]) hp2
      let st₃ := Function.update st₂ .t1 (false :: acc)
      have hrest := ih (m + 1) [] (false :: acc) st₃
        (by simp [st₃, st₂, st₁]) (by simp [st₃, st₂, st₁, hr])
        (by simp [st₃, st₂, List.replicate_succ]) (by simp [st₃])
      have hfin :
          Function.update
            (Function.update
              (Function.update (Function.update st₃ .uLoop []) .regR ([].drop k))
              .uCnt (List.replicate (k + (m + 1)) false))
            .t1 ((padTake k []).reverse ++ false :: acc) =
          Function.update
            (Function.update
              (Function.update (Function.update st .uLoop []) .regR ([].drop (k + 1)))
              .uCnt (List.replicate (k + 1 + m) false))
            .t1 ((padTake (k + 1) []).reverse ++ acc) := by
        have hm : k + (m + 1) = k + 1 + m := by omega
        rw [hm]
        simp only [padTake, List.drop_nil, List.reverse_cons, List.append_assoc, List.singleton_append]
        funext j
        by_cases hjt : j = .t1
        · subst hjt; simp [st₃, st₂, st₁]
        · by_cases hjc : j = .uCnt
          · subst hjc; simp [st₃, st₂, st₁]
          · by_cases hjr : j = .regR
            · subst hjr; simp [st₃, st₂, st₁]
            · by_cases hjl : j = .uLoop
              · subst hjl; simp [st₃, st₂, st₁]
              · simp [st₃, st₂, st₁, hjt, hjc, hjr, hjl]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hl)
        (hp1.seq hbr) hrest).weaken (by omega)
    | cons b tl =>
      let st₂' := Function.update st₂ .regR tl
      have hp2 := Spec.push1 (c := c) (root := root) .t1 b st₂'
      have hst2t : st₂' .t1 = acc := by simp [st₂', st₂, st₁, ht]
      rw [hst2t] at hp2
      have hbr : Spec c root (.popBranch .regR (push1 .t1 false) (push1 .t1 false) (push1 .t1 true))
          st₂ (Function.update st₂' .t1 (b :: acc)) 2 := by
        cases b with
        | false => exact Spec.popBranch_cons_false (by simp [st₂, st₁, hr]) hp2
        | true => exact Spec.popBranch_cons_true (by simp [st₂, st₁, hr]) hp2
      let st₃ := Function.update st₂' .t1 (b :: acc)
      have hrest := ih (m + 1) tl (b :: acc) st₃
        (by simp [st₃, st₂', st₂, st₁]) (by simp [st₃, st₂'])
        (by simp [st₃, st₂', st₂, List.replicate_succ]) (by simp [st₃])
      have hfin :
          Function.update
            (Function.update
              (Function.update (Function.update st₃ .uLoop []) .regR (tl.drop k))
              .uCnt (List.replicate (k + (m + 1)) false))
            .t1 ((padTake k tl).reverse ++ b :: acc) =
          Function.update
            (Function.update
              (Function.update (Function.update st .uLoop []) .regR ((b :: tl).drop (k + 1)))
              .uCnt (List.replicate (k + 1 + m) false))
            .t1 ((padTake (k + 1) (b :: tl)).reverse ++ acc) := by
        have hm : k + (m + 1) = k + 1 + m := by omega
        rw [hm]
        simp only [padTake, List.drop_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        funext j
        by_cases hjt : j = .t1
        · subst hjt; simp [st₃, st₂', st₂, st₁]
        · by_cases hjc : j = .uCnt
          · subst hjc; simp [st₃, st₂', st₂, st₁]
          · by_cases hjr : j = .regR
            · subst hjr; simp [st₃, st₂', st₂, st₁]
            · by_cases hjl : j = .uLoop
              · subst hjl; simp [st₃, st₂', st₂, st₁]
              · simp [st₃, st₂', st₂, st₁, hjt, hjc, hjr, hjl]
      rw [hfin] at hrest
      exact (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hl)
        (hp1.seq hbr) hrest).weaken (by omega)

private lemma spec_prepRkProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (k : ℕ) (rList : List Bool) (st : Reg → List Bool)
    (hl : st .uLoop = List.replicate k false) (hr : st .regR = rList)
    (hc : st .uCnt = []) (ht : st .t1 = []) :
    Spec c root prepRkProg st
      (Function.update (Function.update st .regR (padTake k rList))
        .uLoop (List.replicate (k + 1) false))
      (8 * k + rList.length + 7) := by
  have p1 := spec_prepRkLoop (c := c) (root := root) k 0 rList [] st hl hr (by simpa using hc) ht
  let st₁ := Function.update
    (Function.update
      (Function.update (Function.update st .uLoop []) .regR (rList.drop k))
      .uCnt (List.replicate (k + 0) false))
    .t1 ((padTake k rList).reverse ++ [])
  have p2 := spec_drain (c := c) (root := root) .regR st₁ (rList.drop k) (by simp [st₁])
  let st₂ := Function.update st₁ .regR []
  have p3 := spec_moveRev (c := c) (root := root) .t1 .regR (by decide) st₂ (padTake k rList).reverse
    (by simp [st₂, st₁]) (by simp [st₂])
  let st₃ := Function.update (Function.update st₂ .t1 []) .regR (padTake k rList).reverse.reverse
  have p4 := Spec.push1 (c := c) (root := root) .uCnt false st₃
  have hst3c : st₃ .uCnt = List.replicate k false := by simp [st₃, st₂, st₁]
  rw [hst3c] at p4
  let st₄ := Function.update st₃ .uCnt (false :: List.replicate k false)
  have p5 := spec_moveRev (c := c) (root := root) .uCnt .uLoop (by decide) st₄
    (List.replicate (k + 1) false) (by simp [st₄, List.replicate_succ])
    (by simp [st₄, st₃, st₂, st₁])
  have hfin : Function.update (Function.update st₄ .uCnt []) .uLoop
      (List.replicate (k + 1) false).reverse =
      Function.update (Function.update st .regR (padTake k rList))
        .uLoop (List.replicate (k + 1) false) := by
    funext j
    by_cases hjl : j = .uLoop
    · subst hjl; simp
    · by_cases hjc : j = .uCnt
      · subst hjc; simp [hc]
      · by_cases hjr : j = .regR
        · subst hjr; simp [st₄, st₃]
        · by_cases hjt : j = .t1
          · subst hjt; simp [st₄, st₃, ht]
          · simp [st₄, st₃, st₂, st₁, hjl, hjc, hjr, hjt]
  refine ((p1.seq (p2.seq (p3.seq (p4.seq p5)))).congr rfl hfin).weaken ?_
  simp only [List.length_drop, List.length_reverse, padTake_length, List.length_replicate]
  omega

private def xorStepProg : SProg :=
  .seq
    (.whilePop .regR
      (.seq (push1 .t2 false)
        (.popBranch .regS (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
      (.seq (push1 .t2 true)
        (.popBranch .regS (push1 .t1 true) (push1 .t1 true) (push1 .t1 false))))
    (.seq (moveRev .t2 .regR)
      (trimRev .t1 .uCand .aFlag))

private lemma spec_xorLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (z sCur acc2 acc1 : List Bool) (st : Reg → List Bool)
    (hr : st .regR = z) (hs : st .regS = sCur) (ht2 : st .t2 = acc2) (ht1 : st .t1 = acc1) :
    Spec c root
      (.whilePop .regR
        (.seq (push1 .t2 false)
          (.popBranch .regS (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
        (.seq (push1 .t2 true)
          (.popBranch .regS (push1 .t1 true) (push1 .t1 true) (push1 .t1 false))))
      st
      (Function.update
        (Function.update
          (Function.update (Function.update st .regR []) .regS (sCur.drop z.length))
          .t2 (z.reverse ++ acc2))
        .t1 ((xorPad z sCur).reverse ++ acc1))
      (4 * z.length + 1) := by
  induction z generalizing sCur acc2 acc1 st with
  | nil =>
    have h := Spec.whilePop_nil (c := c) (root := root)
      (pF := .seq (push1 .t2 false)
        (.popBranch .regS (push1 .t1 false) (push1 .t1 false) (push1 .t1 true)))
      (pT := .seq (push1 .t2 true)
        (.popBranch .regS (push1 .t1 true) (push1 .t1 true) (push1 .t1 false))) hr
    refine h.congr rfl ?_
    funext j
    by_cases hjt1 : j = .t1
    · subst hjt1; simp [xorPad, ht1]
    · by_cases hjt2 : j = .t2
      · subst hjt2; simp [ht2]
      · by_cases hjs : j = .regS
        · subst hjs; simp [hs]
        · by_cases hjr : j = .regR
          · subst hjr; simp [hr]
          · simp [hjt1, hjt2, hjs, hjr]
  | cons a as ih =>
    let st₁ := Function.update st .regR as
    have hp1 := Spec.push1 (c := c) (root := root) .t2 a st₁
    have hst1t2 : st₁ .t2 = acc2 := by simp [st₁, ht2]
    rw [hst1t2] at hp1
    let st₂ := Function.update st₁ .t2 (a :: acc2)
    have hstep_s :
        Spec c root
          (if a then .popBranch .regS (push1 .t1 true) (push1 .t1 true) (push1 .t1 false)
           else .popBranch .regS (push1 .t1 false) (push1 .t1 false) (push1 .t1 true))
          st₂
          (Function.update (Function.update st₂ .regS sCur.tail)
            .t1 (xor a (sCur.headD false) :: acc1))
          2 := by
      cases sCur with
      | nil =>
        have hp := Spec.push1 (c := c) (root := root) .t1 a st₂
        have hst2t1 : st₂ .t1 = acc1 := by simp [st₂, st₁, ht1]
        rw [hst2t1] at hp
        have heq : Function.update st₂ .t1 (a :: acc1) =
            Function.update (Function.update st₂ .regS []) .t1 (xor a false :: acc1) := by
          funext j
          by_cases hjt1 : j = .t1
          · subst hjt1; simp
          · by_cases hjs : j = .regS
            · subst hjs; simp [st₂, st₁, hs]
            · simp [hjt1, hjs]
        cases a with
        | false =>
          exact (Spec.popBranch_nil (r := .regS) (pF := push1 .t1 false) (pT := push1 .t1 true)
            (by simp [st₂, st₁, hs]) hp).congr rfl heq
        | true =>
          exact (Spec.popBranch_nil (r := .regS) (pF := push1 .t1 true) (pT := push1 .t1 false)
            (by simp [st₂, st₁, hs]) hp).congr rfl heq
      | cons b bs =>
        let st₂' := Function.update st₂ .regS bs
        have hp := Spec.push1 (c := c) (root := root) .t1 (xor a b) st₂'
        have hst2t1 : st₂' .t1 = acc1 := by simp [st₂', st₂, st₁, ht1]
        rw [hst2t1] at hp
        cases a with
        | false =>
          cases b with
          | false =>
            exact Spec.popBranch_cons_false (r := .regS) (p0 := push1 .t1 false)
              (pT := push1 .t1 true) (by simp [st₂, st₁, hs]) hp
          | true =>
            exact Spec.popBranch_cons_true (r := .regS) (p0 := push1 .t1 false)
              (pF := push1 .t1 false) (by simp [st₂, st₁, hs]) hp
        | true =>
          cases b with
          | false =>
            exact Spec.popBranch_cons_false (r := .regS) (p0 := push1 .t1 true)
              (pT := push1 .t1 false) (by simp [st₂, st₁, hs]) hp
          | true =>
            exact Spec.popBranch_cons_true (r := .regS) (p0 := push1 .t1 true)
              (pF := push1 .t1 true) (by simp [st₂, st₁, hs]) hp
    let st₃ := Function.update (Function.update st₂ .regS sCur.tail)
      .t1 (xor a (sCur.headD false) :: acc1)
    have hrest := ih sCur.tail (a :: acc2) (xor a (sCur.headD false) :: acc1) st₃
      (by simp [st₃, st₂, st₁]) (by simp [st₃]) (by simp [st₃, st₂]) (by simp [st₃])
    have hfin :
        Function.update
          (Function.update
            (Function.update (Function.update st₃ .regR []) .regS (sCur.tail.drop as.length))
            .t2 (as.reverse ++ a :: acc2))
          .t1 ((xorPad as sCur.tail).reverse ++ xor a (sCur.headD false) :: acc1) =
        Function.update
          (Function.update
            (Function.update (Function.update st .regR []) .regS (sCur.drop (a :: as).length))
            .t2 ((a :: as).reverse ++ acc2))
          .t1 ((xorPad (a :: as) sCur).reverse ++ acc1) := by
      have hdrop : sCur.tail.drop as.length = sCur.drop (a :: as).length := by
        cases sCur <;> simp
      have hxor : (xorPad as sCur.tail).reverse ++ xor a (sCur.headD false) :: acc1 =
          (xorPad (a :: as) sCur).reverse ++ acc1 := by
        cases sCur <;> simp [xorPad]
      rw [hdrop, hxor]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext j
      by_cases hjt1 : j = .t1
      · subst hjt1; simp [st₃, st₂, st₁]
      · by_cases hjt2 : j = .t2
        · subst hjt2; simp [st₃, st₂, st₁]
        · by_cases hjs : j = .regS
          · subst hjs; simp [st₃, st₂, st₁]
          · by_cases hjr : j = .regR
            · subst hjr; simp [st₃, st₂, st₁]
            · simp [st₃, st₂, st₁, hjt1, hjt2, hjs, hjr]
    rw [hfin] at hrest
    cases a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep_s
      exact (Spec.whilePop_cons_false hr (hp1.seq hstep_s) hrest).weaken (by simp; omega)
    | true =>
      simp only [↓reduceIte] at hstep_s
      exact (Spec.whilePop_cons_true hr (hp1.seq hstep_s) hrest).weaken (by simp; omega)

private lemma spec_xorStepProg {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (z sCur : List Bool) (st : Reg → List Bool)
    (hr : st .regR = z) (hs : st .regS = sCur)
    (hca : st .uCand = []) (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    Spec c root xorStepProg st
      (Function.update (Function.update st .regS (sCur.drop z.length))
        .uCand (trimTrailingFalse (xorPad z sCur)))
      (10 * z.length + 4) := by
  have p1 := spec_xorLoop (c := c) (root := root) z sCur [] [] st hr hs ht2 ht1
  let st₁ := Function.update
    (Function.update
      (Function.update (Function.update st .regR []) .regS (sCur.drop z.length))
      .t2 (z.reverse ++ []))
    .t1 ((xorPad z sCur).reverse ++ [])
  have p2 := spec_moveRev (c := c) (root := root) .t2 .regR (by decide) st₁ z.reverse
    (by simp [st₁]) (by simp [st₁])
  let st₂ := Function.update (Function.update st₁ .t2 []) .regR z.reverse.reverse
  have p3 := spec_trimRev (c := c) (root := root) .t1 .uCand .aFlag
    (by decide) (by decide) (by decide) st₂ (xorPad z sCur)
    (by simp [st₂, st₁]) (by simp [st₂, st₁, hca]) (by simp [st₂, st₁, haf])
  have hfin : Function.update (Function.update st₂ .t1 []) .uCand (trimTrailingFalse (xorPad z sCur)) =
      Function.update (Function.update st .regS (sCur.drop z.length))
        .uCand (trimTrailingFalse (xorPad z sCur)) := by
    funext j
    by_cases hjc : j = .uCand
    · subst hjc; simp
    · by_cases hjt1 : j = .t1
      · subst hjt1; simp [ht1]
      · by_cases hjr : j = .regR
        · subst hjr; simp [st₂, hr]
        · by_cases hjt2 : j = .t2
          · subst hjt2; simp [st₂, ht2]
          · by_cases hjs : j = .regS
            · subst hjs; simp [st₂, st₁]
            · simp [st₂, st₁, hjc, hjt1, hjr, hjt2, hjs]
  refine ((p1.seq (p2.seq p3)).congr rfl hfin).weaken ?_
  simp only [List.length_reverse, xorPad_length]
  omega

private def shiftPred (V' : ℕ → Bool) (x s r k j : ℕ) : Bool :=
  !V' (Nat.pair x ((r % 2 ^ k) ^^^ (s / (2 ^ k) ^ j % 2 ^ k)))

private def mainIterProg : SProg :=
  .seq xorStepProg
    (.seq (copy .regX .uW .t2)
      (.seq pairProg
        (.callV .vArg .skip (.seq (drain .regAns) (.seq (push1 .regAns false) (drain .uLoop))))))

private lemma spec_mainLoop {V' : ℕ → Bool}
    {c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V'}
    {root : SProg} (x s r k : ℕ) (rem j : ℕ) (st : Reg → List Bool)
    (hx : st .regX = encodeNat x)
    (hs : st .regS = (encodeNat s).drop (j * k))
    (hr : st .regR = padTake k (encodeNat r))
    (hl : st .uLoop = List.replicate rem false)
    (hans : st .regAns = [true])
    (hv : st .vArg = []) (huw : st .uW = []) (hca : st .uCand = [])
    (hma : st .mA = []) (hmb : st .mB = []) (hmacc : st .mAcc = [])
    (hax : st .aX = []) (hay : st .aY = []) (hao : st .aOut = [])
    (haf : st .aFlag = []) (ht1 : st .t1 = []) (ht2 : st .t2 = []) :
    ∃ sFinal : List Bool, sFinal.length ≤ (encodeNat s).length ∧
      Spec c root (.whilePop .uLoop mainIterProg .skip) st
        (Function.update
          (Function.update (Function.update st .uLoop []) .regS sFinal)
          .regAns [((List.range rem).map (fun t => j + t)).all (shiftPred V' x s r k)])
        (rem * (10 * k + 5 * (encodeNat x).length +
          400 * ((encodeNat x).length + k + 1) ^ 2 +
          (2 * ((encodeNat x).length + k) + 4) +
          c.time.eval (2 * ((encodeNat x).length + k) + 2) + rem + 20) + 1) := by
  induction rem generalizing j st with
  | zero =>
    refine ⟨(encodeNat s).drop (j * k), by simp, ?_⟩
    have h := Spec.whilePop_nil (c := c) (root := root) (pF := mainIterProg) (pT := .skip)
      (by simpa using hl)
    refine (h.congr rfl ?_).weaken (by simp)
    funext q
    by_cases hqa : q = .regAns
    · subst hqa; simp [hans]
    · by_cases hqs : q = .regS
      · subst hqs; simp [hs]
      · by_cases hql : q = .uLoop
        · subst hql; simp at hl; simp [hl]
        · simp [hqa, hqs, hql]
  | succ rem ih =>
    let st₁ := Function.update st .uLoop (List.replicate rem false)
    have s1 := spec_xorStepProg (c := c) (root := root)
      (padTake k (encodeNat r)) ((encodeNat s).drop (j * k)) st₁
      (by simp [st₁, hr]) (by simp [st₁, hs]) (by simp [st₁, hca])
      (by simp [st₁, haf]) (by simp [st₁, ht1]) (by simp [st₁, ht2])
    set mj := (r % 2 ^ k) ^^^ (s / (2 ^ k) ^ j % 2 ^ k)
    have hmj_bits : trimTrailingFalse (xorPad (padTake k (encodeNat r)) ((encodeNat s).drop (j * k))) =
        encodeNat mj := shiftXor_encodeNat r s k j
    have hdrop : ((encodeNat s).drop (j * k)).drop (padTake k (encodeNat r)).length =
        (encodeNat s).drop ((j + 1) * k) := by
      rw [padTake_length, List.drop_drop, show j * k + k = (j + 1) * k by ring]
    rw [hmj_bits, hdrop, padTake_length] at s1
    let st₂ := Function.update (Function.update st₁ .regS ((encodeNat s).drop ((j + 1) * k)))
      .uCand (encodeNat mj)
    have s2 := spec_copy (c := c) (root := root) .regX .uW .t2
      (by decide) (by decide) (by decide) st₂ (encodeNat x)
      (by simp [st₂, st₁, hx]) (by simp [st₂, st₁, huw]) (by simp [st₂, st₁, ht2])
    let st₃ := Function.update st₂ .uW (encodeNat x)
    have s3 := spec_pairProg (c := c) (root := root) x mj st₃
      (by simp [st₃]) (by simp [st₃, st₂]) (by simp [st₃, st₂, st₁, hv])
      (by simp [st₃, st₂, st₁, hma]) (by simp [st₃, st₂, st₁, hmb]) (by simp [st₃, st₂, st₁, hmacc])
      (by simp [st₃, st₂, st₁, hax]) (by simp [st₃, st₂, st₁, hay]) (by simp [st₃, st₂, st₁, hao])
      (by simp [st₃, st₂, st₁, haf]) (by simp [st₃, st₂, st₁, ht1]) (by simp [st₃, st₂, st₁, ht2])
    let st₄ := Function.update (Function.update (Function.update st₃ .uW []) .uCand [])
      .vArg (encodeNat (Nat.pair x mj)).reverse
    have hmj_len : (encodeNat mj).length ≤ k := by
      apply len_encodeNat_le_of_lt_pow
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    have hpair_len : (encodeNat (Nat.pair x mj)).length ≤ 2 * ((encodeNat x).length + k) + 2 := by
      have := len_encodeNat_pair_le x mj
      omega
    have htime_le : c.time.eval (encodeNat (Nat.pair x mj)).length ≤
        c.time.eval (2 * ((encodeNat x).length + k) + 2) :=
      OMA.R_opg_p_vs_bpp_R1_H2_R1.eval_mono_nat c.time hpair_len
    have hrange :
        ((List.range (rem + 1)).map (fun t => j + t)).all (shiftPred V' x s r k) =
          (shiftPred V' x s r k j &&
            ((List.range rem).map (fun t => (j + 1) + t)).all (shiftPred V' x s r k)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.all_cons, Nat.add_zero, List.map_map]
      congr 2
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply]
      omega
    cases hV : V' (Nat.pair x mj) with
    | false =>
      have hpred : shiftPred V' x s r k j = true := by simp [shiftPred, mj, hV]
      have s4 := Spec.callV (c := c) (root := root) (argReg := .vArg)
        (pF := .skip)
        (pT := .seq (drain .regAns) (.seq (push1 .regAns false) (drain .uLoop)))
        (st := st₄) (st' := Function.update st₄ .vArg []) (n := Nat.pair x mj) (b := 0)
        (by simp [st₄]) (by simp [hV]; exact Spec.skip _)
      let st₅ := Function.update st₄ .vArg []
      obtain ⟨sFinal, hsLen, hrest⟩ := ih (j + 1) st₅
        (by simp [st₅, st₄, st₃, st₂, st₁, hx])
        (by simp [st₅, st₄, st₃, st₂])
        (by simp [st₅, st₄, st₃, st₂, st₁, hr])
        (by simp [st₅, st₄, st₃, st₂, st₁])
        (by simp [st₅, st₄, st₃, st₂, st₁, hans])
        (by simp [st₅])
        (by simp [st₅, st₄])
        (by simp [st₅, st₄])
        (by simp [st₅, st₄, st₃, st₂, st₁, hma])
        (by simp [st₅, st₄, st₃, st₂, st₁, hmb])
        (by simp [st₅, st₄, st₃, st₂, st₁, hmacc])
        (by simp [st₅, st₄, st₃, st₂, st₁, hax])
        (by simp [st₅, st₄, st₃, st₂, st₁, hay])
        (by simp [st₅, st₄, st₃, st₂, st₁, hao])
        (by simp [st₅, st₄, st₃, st₂, st₁, haf])
        (by simp [st₅, st₄, st₃, st₂, st₁, ht1])
        (by simp [st₅, st₄, st₃, st₂, st₁, ht2])
      refine ⟨sFinal, hsLen, ?_⟩
      have hfin :
          Function.update (Function.update (Function.update st₅ .uLoop []) .regS sFinal)
            .regAns [((List.range rem).map (fun t => (j + 1) + t)).all (shiftPred V' x s r k)] =
          Function.update (Function.update (Function.update st .uLoop []) .regS sFinal)
            .regAns [((List.range (rem + 1)).map (fun t => j + t)).all (shiftPred V' x s r k)] := by
        rw [hrange, hpred, Bool.true_and]
        funext q
        by_cases hqa : q = .regAns
        · subst hqa; simp
        · by_cases hqs : q = .regS
          · subst hqs; simp
          · by_cases hql : q = .uLoop
            · subst hql; simp
            · by_cases hqv : q = .vArg
              · subst hqv; simp [st₅, hv]
              · by_cases hqc : q = .uCand
                · subst hqc; simp [st₅, st₄, hca]
                · by_cases hqw : q = .uW
                  · subst hqw; simp [st₅, st₄, huw]
                  · simp [st₅, st₄, st₃, st₂, st₁, hqa, hqs, hql, hqv, hqc, hqw]
      rw [hfin] at hrest
      have hbody := s1.seq (s2.seq (s3.seq s4))
      refine (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hl) hbody hrest).weaken ?_
      set C := 10 * k + 5 * (encodeNat x).length +
        400 * ((encodeNat x).length + k + 1) ^ 2 +
        (2 * ((encodeNat x).length + k) + 4) +
        c.time.eval (2 * ((encodeNat x).length + k) + 2) + 20
      have hpsq : ((encodeNat x).length + (encodeNat mj).length + 1) ^ 2 ≤
          ((encodeNat x).length + k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmono : rem * (C + rem) ≤ rem * (C + (rem + 1)) :=
        Nat.mul_le_mul_left rem (by omega)
      have hexp : (rem + 1) * (C + (rem + 1)) = rem * (C + (rem + 1)) + (C + (rem + 1)) := by ring
      have hnorm1 : 10 * k + 5 * (encodeNat x).length +
          400 * ((encodeNat x).length + k + 1) ^ 2 +
          (2 * ((encodeNat x).length + k) + 4) +
          c.time.eval (2 * ((encodeNat x).length + k) + 2) + rem + 20 = C + rem := by omega
      have hnorm2 : 10 * k + 5 * (encodeNat x).length +
          400 * ((encodeNat x).length + k + 1) ^ 2 +
          (2 * ((encodeNat x).length + k) + 4) +
          c.time.eval (2 * ((encodeNat x).length + k) + 2) + (rem + 1) + 20 = C + (rem + 1) := by omega
      rw [hnorm1, hnorm2]
      omega
    | true =>
      have hpred : shiftPred V' x s r k j = false := by simp [shiftPred, mj, hV]
      let st₅ := Function.update st₄ .vArg []
      have e1 := spec_drain (c := c) (root := root) .regAns st₅ [true]
        (by simp [st₅, st₄, st₃, st₂, st₁, hans])
      let st₆ := Function.update st₅ .regAns []
      have e2 := Spec.push1 (c := c) (root := root) .regAns false st₆
      have hst6a : st₆ .regAns = [] := by simp [st₆]
      rw [hst6a] at e2
      let st₇ := Function.update st₆ .regAns [false]
      have e3 := spec_drain (c := c) (root := root) .uLoop st₇ (List.replicate rem false)
        (by simp [st₇, st₆, st₅, st₄, st₃, st₂, st₁])
      let st₈ := Function.update st₇ .uLoop []
      have s4 := Spec.callV (c := c) (root := root) (argReg := .vArg)
        (pF := .skip)
        (pT := .seq (drain .regAns) (.seq (push1 .regAns false) (drain .uLoop)))
        (st := st₄) (st' := st₈) (n := Nat.pair x mj)
        (b := ([true].length + 1) + (1 + ((List.replicate rem false).length + 1)))
        (by simp [st₄]) (by simp only [hV, ↓reduceIte]; exact e1.seq (e2.seq e3))
      have hexit := Spec.whilePop_nil (c := c) (root := root)
        (pF := mainIterProg) (pT := .skip) (r := .uLoop) (st := st₈) (by simp [st₈])
      refine ⟨(encodeNat s).drop ((j + 1) * k), by simp, ?_⟩
      have hfin : st₈ =
          Function.update
            (Function.update (Function.update st .uLoop []) .regS ((encodeNat s).drop ((j + 1) * k)))
            .regAns [((List.range (rem + 1)).map (fun t => j + t)).all (shiftPred V' x s r k)] := by
        rw [hrange, hpred, Bool.false_and]
        funext q
        by_cases hqa : q = .regAns
        · subst hqa; simp [st₈, st₇]
        · by_cases hqs : q = .regS
          · subst hqs; simp [st₈, st₇, st₆, st₅, st₄, st₃, st₂]
          · by_cases hql : q = .uLoop
            · subst hql; simp [st₈]
            · by_cases hqv : q = .vArg
              · subst hqv; simp [st₈, st₇, st₆, st₅, hv]
              · by_cases hqc : q = .uCand
                · subst hqc; simp [st₈, st₇, st₆, st₅, st₄, hca]
                · by_cases hqw : q = .uW
                  · subst hqw; simp [st₈, st₇, st₆, st₅, st₄, huw]
                  · simp [st₈, st₇, st₆, st₅, st₄, st₃, st₂, st₁, hqa, hqs, hql, hqv, hqc, hqw]
      have hexit' := hexit.congr rfl hfin
      have hbody := s1.seq (s2.seq (s3.seq s4))
      refine (Spec.whilePop_cons_false (by simpa [List.replicate_succ] using hl) hbody hexit').weaken ?_
      simp only [List.length_singleton, List.length_replicate]
      set C := 10 * k + 5 * (encodeNat x).length +
        400 * ((encodeNat x).length + k + 1) ^ 2 +
        (2 * ((encodeNat x).length + k) + 4) +
        c.time.eval (2 * ((encodeNat x).length + k) + 2) + 20
      have hpsq : ((encodeNat x).length + (encodeNat mj).length + 1) ^ 2 ≤
          ((encodeNat x).length + k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hnorm : 10 * k + 5 * (encodeNat x).length +
          400 * ((encodeNat x).length + k + 1) ^ 2 +
          (2 * ((encodeNat x).length + k) + 4) +
          c.time.eval (2 * ((encodeNat x).length + k) + 2) + (rem + 1) + 20 = C + (rem + 1) := by omega
      have hle : C + (rem + 1) ≤ (rem + 1) * (C + (rem + 1)) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos rem)
      rw [hnorm]
      omega

private def mainUnpairProg : SProg :=
  .seq (move .wIn .uW .t2)
    (.seq unpairProg
      (.seq (move .uBit .regR .t2)
        (.seq (move .uRoot .uW .t2)
          (.seq unpairProg
            (.seq (move .uRoot .regX .t2)
              (move .uBit .regS .t2))))))

private def mainPrepProg (p' : Polynomial ℕ) : SProg :=
  .seq lenCopyProg
    (.seq (hornerProg p' (p'.natDegree + 1) (p'.natDegree + 1))
      (.seq (drain .uCnt)
        (.seq prepRkProg
          (push1 .regAns true))))

private def mainRunCleanProg : SProg :=
  .seq (.whilePop .uLoop mainIterProg .skip)
    (.seq (drain .regX)
      (.seq (drain .regS)
        (.seq (drain .regR)
          (moveRev .regAns .wIn))))

private def mainProg (p' : Polynomial ℕ) : SProg :=
  .seq mainUnpairProg (.seq (mainPrepProg p') mainRunCleanProg)

private def targetFun (p' : Polynomial ℕ) (V' : ℕ → Bool) (w : ℕ) : Bool :=
  (List.range (p'.eval (encodeNat w.unpair.1.unpair.1).length + 1)).all fun j =>
    !V' (Nat.pair w.unpair.1.unpair.1
      ((w.unpair.2 % 2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length) ^^^
        (w.unpair.1.unpair.2 / (2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length) ^ j %
          2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length)))

private def singleReg (r : Reg) (l : List Bool) : Reg → List Bool :=
  Function.update (fun _ => []) r l

private def stUnp (x s r : ℕ) : Reg → List Bool :=
  Function.update (Function.update (Function.update (fun _ => []) .regR (encodeNat r))
    .regX (encodeNat x)) .regS (encodeNat s)

private def stLoop0 (x s r k : ℕ) : Reg → List Bool :=
  Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update (fun _ => []) .regX (encodeNat x)) .regS (encodeNat s))
        .regR (padTake k (encodeNat r)))
      .uLoop (List.replicate (k + 1) false))
    .regAns [true]

private lemma spec_mainUnpairProg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (w : ℕ) :
    Spec c root mainUnpairProg
      (singleReg .wIn (encodeNat w))
      (stUnp w.unpair.1.unpair.1 w.unpair.1.unpair.2 w.unpair.2)
      (2400 * ((encodeNat w).length + 1) ^ 3 + 25 * (encodeNat w).length + 20) := by
  set L := (encodeNat w).length
  set xs := w.unpair.1
  set r := w.unpair.2
  set x := xs.unpair.1
  set s := xs.unpair.2
  have hxs_le : xs ≤ w := Nat.unpair_left_le w
  have hr_le : r ≤ w := Nat.unpair_right_le w
  have hx_le : x ≤ w := le_trans (Nat.unpair_left_le xs) hxs_le
  have hs_le : s ≤ w := le_trans (Nat.unpair_right_le xs) hxs_le
  have hxs_len : (encodeNat xs).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hxs_le
  have hr_len : (encodeNat r).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hr_le
  have hx_len : (encodeNat x).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hx_le
  have hs_len : (encodeNat s).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hs_le
  let st0 := singleReg .wIn (encodeNat w)
  have s1 := spec_move (c := c) (root := root) .wIn .uW .t2
    (by decide) (by decide) (by decide) st0 (encodeNat w)
    (by simp [st0, singleReg]) (by simp [st0, singleReg]) (by simp [st0, singleReg])
  let st1 := Function.update (Function.update st0 .wIn []) .uW (encodeNat w)
  have s2 := spec_unpairProg (c := c) (root := root) w st1
    (by simp [st1]) (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg])
    (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg])
    (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg])
    (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg])
    (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg]) (by simp [st1, st0, singleReg])
  let st2 := Function.update (Function.update (Function.update st1 .uW []) .uRoot (encodeNat xs))
    .uBit (encodeNat r)
  have s3 := spec_move (c := c) (root := root) .uBit .regR .t2
    (by decide) (by decide) (by decide) st2 (encodeNat r)
    (by simp [st2]) (by simp [st2, st1, st0, singleReg]) (by simp [st2, st1, st0, singleReg])
  let st3 := Function.update (Function.update st2 .uBit []) .regR (encodeNat r)
  have s4 := spec_move (c := c) (root := root) .uRoot .uW .t2
    (by decide) (by decide) (by decide) st3 (encodeNat xs)
    (by simp [st3, st2]) (by simp [st3, st2]) (by simp [st3, st2, st1, st0, singleReg])
  let st4 := Function.update (Function.update st3 .uRoot []) .uW (encodeNat xs)
  have s5 := spec_unpairProg (c := c) (root := root) xs st4
    (by simp [st4]) (by simp [st4]) (by simp [st4, st3])
    (by simp [st4, st3, st2, st1, st0, singleReg]) (by simp [st4, st3, st2, st1, st0, singleReg])
    (by simp [st4, st3, st2, st1, st0, singleReg]) (by simp [st4, st3, st2, st1, st0, singleReg])
    (by simp [st4, st3, st2, st1, st0, singleReg]) (by simp [st4, st3, st2, st1, st0, singleReg])
    (by simp [st4, st3, st2, st1, st0, singleReg]) (by simp [st4, st3, st2, st1, st0, singleReg])
    (by simp [st4, st3, st2, st1, st0, singleReg]) (by simp [st4, st3, st2, st1, st0, singleReg])
    (by simp [st4, st3, st2, st1, st0, singleReg])
  let st5 := Function.update (Function.update (Function.update st4 .uW []) .uRoot (encodeNat x))
    .uBit (encodeNat s)
  have s6 := spec_move (c := c) (root := root) .uRoot .regX .t2
    (by decide) (by decide) (by decide) st5 (encodeNat x)
    (by simp [st5]) (by simp [st5, st4, st3, st2, st1, st0, singleReg])
    (by simp [st5, st4, st3, st2, st1, st0, singleReg])
  let st6 := Function.update (Function.update st5 .uRoot []) .regX (encodeNat x)
  have s7 := spec_move (c := c) (root := root) .uBit .regS .t2
    (by decide) (by decide) (by decide) st6 (encodeNat s)
    (by simp [st6, st5]) (by simp [st6, st5, st4, st3, st2, st1, st0, singleReg])
    (by simp [st6, st5, st4, st3, st2, st1, st0, singleReg])
  have hfin : Function.update (Function.update st6 .uBit []) .regS (encodeNat s) = stUnp x s r := by
    funext q
    cases q <;> simp [st6, st5, st4, st3, st2, st1, st0, singleReg, stUnp]
  have hcube : ((encodeNat xs).length + 1) ^ 3 ≤ ((encodeNat w).length + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).congr rfl hfin).weaken ?_
  dsimp only [L]
  omega

private lemma spec_mainPrepProg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (p' : Polynomial ℕ) (x s r : ℕ) :
    Spec c root (mainPrepProg p')
      (stUnp x s r)
      (stLoop0 x s r (p'.eval (encodeNat x).length))
      ((p'.natDegree + 1) * (p'.eval ((encodeNat x).length + 1) * (7 * (encodeNat x).length + 5) + 3) +
        8 * p'.eval (encodeNat x).length + 6 * (encodeNat x).length + (encodeNat r).length + 15) := by
  set k := p'.eval (encodeNat x).length
  set D := p'.natDegree + 1
  have s8 := spec_lenCopyProg (c := c) (root := root) (encodeNat x) (stUnp x s r)
    (by simp [stUnp]) (by simp [stUnp]) (by simp [stUnp])
  let st8 := Function.update (stUnp x s r) .uCnt (List.replicate (encodeNat x).length false)
  have s9 := spec_hornerProg (c := c) (root := root) p' D (Nat.lt_succ_self _)
    (encodeNat x).length D le_rfl st8
    (by simp [st8, stUnp]) (by simp [st8]) (by simp [st8, stUnp]) (by simp [st8, stUnp])
  rw [hornerPrefix_D p' (Nat.lt_succ_self _)] at s9
  let st9 := Function.update st8 .uLoop (List.replicate k false)
  have s10 := spec_drain (c := c) (root := root) .uCnt st9
    (List.replicate (encodeNat x).length false) (by simp [st9, st8])
  let st10 := Function.update st9 .uCnt []
  have s11 := spec_prepRkProg (c := c) (root := root) k (encodeNat r) st10
    (by simp [st10, st9]) (by simp [st10, st9, st8, stUnp])
    (by simp [st10]) (by simp [st10, st9, st8, stUnp])
  let st11 := Function.update (Function.update st10 .regR (padTake k (encodeNat r)))
    .uLoop (List.replicate (k + 1) false)
  have s12 := Spec.push1 (c := c) (root := root) .regAns true st11
  have hst11a : st11 .regAns = [] := by simp [st11, st10, st9, st8, stUnp]
  rw [hst11a] at s12
  have hfin : Function.update st11 .regAns [true] = stLoop0 x s r k := by
    funext q
    cases q <;> simp [st11, st10, st9, st8, stUnp, stLoop0]
  refine ((s8.seq (s9.seq (s10.seq (s11.seq s12)))).congr rfl hfin).weaken ?_
  simp only [List.length_replicate]
  omega

private lemma spec_mainRunCleanProg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (p' : Polynomial ℕ) (w : ℕ) :
    let xs := w.unpair.1
    let r := w.unpair.2
    let x := xs.unpair.1
    let s := xs.unpair.2
    let k := p'.eval (encodeNat x).length
    Spec c root mainRunCleanProg
      (stLoop0 x s r k)
      (singleReg .wIn [targetFun p' V' w])
      ((k + 1) * (10 * k + 5 * (encodeNat x).length +
        400 * ((encodeNat x).length + k + 1) ^ 2 +
        (2 * ((encodeNat x).length + k) + 4) +
        c.time.eval (2 * ((encodeNat x).length + k) + 2) + (k + 1) + 20) +
        (encodeNat x).length + (encodeNat s).length + k + 10) := by
  set xs := w.unpair.1
  set r := w.unpair.2
  set x := xs.unpair.1
  set s := xs.unpair.2
  set k := p'.eval (encodeNat x).length
  obtain ⟨sFinal, hsFinalLen, s13⟩ := spec_mainLoop (c := c) (root := root) x s r k (k + 1) 0
    (stLoop0 x s r k)
    (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0])
    (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0])
    (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0])
    (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0]) (by simp [stLoop0])
    (by simp [stLoop0])
  have hres_eq : ((List.range (k + 1)).map (fun t => 0 + t)).all (shiftPred V' x s r k) =
      targetFun p' V' w := by
    simp only [Nat.zero_add, List.map_id']
    rfl
  rw [hres_eq] at s13
  let st13 := Function.update (Function.update (Function.update (stLoop0 x s r k) .uLoop [])
    .regS sFinal) .regAns [targetFun p' V' w]
  have s14 := spec_drain (c := c) (root := root) .regX st13 (encodeNat x) (by simp [st13, stLoop0])
  let st14 := Function.update st13 .regX []
  have s15 := spec_drain (c := c) (root := root) .regS st14 sFinal (by simp [st14, st13])
  let st15 := Function.update st14 .regS []
  have s16 := spec_drain (c := c) (root := root) .regR st15 (padTake k (encodeNat r))
    (by simp [st15, st14, st13, stLoop0])
  let st16 := Function.update st15 .regR []
  have s17 := spec_moveRev (c := c) (root := root) .regAns .wIn (by decide) st16
    [targetFun p' V' w] (by simp [st16, st15, st14, st13])
    (by simp [st16, st15, st14, st13, stLoop0])
  have hfin : Function.update (Function.update st16 .regAns []) .wIn [targetFun p' V' w].reverse =
      singleReg .wIn [targetFun p' V' w] := by
    funext q
    cases q <;> simp [st16, st15, st14, st13, stLoop0, singleReg]
  refine ((s13.seq (s14.seq (s15.seq (s16.seq s17)))).congr rfl hfin).weaken ?_
  simp only [padTake_length, List.length_singleton]
  dsimp only [x, s, k] at hsFinalLen ⊢
  omega

private noncomputable def timePoly {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (p' : Polynomial ℕ) : Polynomial ℕ :=
  let P1 := p'.comp (Polynomial.X + 1)
  let D := Polynomial.C (p'.natDegree + 1)
  let N := Polynomial.X + 1
  let innerArg := 2 * (Polynomial.X + P1) + 2
  2400 * N ^ 3 +
    D * (P1 * (7 * Polynomial.X + 5) + 3) +
    (P1 + 1) * (10 * P1 + 5 * Polynomial.X + 400 * (Polynomial.X + P1 + 1) ^ 2 +
      2 * (Polynomial.X + P1) + 4 + c.time.comp innerArg + (P1 + 1) + 20) +
    50 * Polynomial.X + 20 * P1 + 50

private lemma spec_mainProg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (p' : Polynomial ℕ) (w : ℕ) :
    Spec c (mainProg p') (mainProg p')
      (singleReg .wIn (encodeNat w))
      (singleReg .wIn [targetFun p' V' w])
      ((timePoly c p').eval (encodeNat w).length - 1) := by
  set L := (encodeNat w).length
  set xs := w.unpair.1
  set r := w.unpair.2
  set x := xs.unpair.1
  set s := xs.unpair.2
  set k := p'.eval (encodeNat x).length
  set K := p'.eval (L + 1)
  set D := p'.natDegree + 1
  have hxs_le : xs ≤ w := Nat.unpair_left_le w
  have hr_le : r ≤ w := Nat.unpair_right_le w
  have hx_le : x ≤ w := le_trans (Nat.unpair_left_le xs) hxs_le
  have hs_le : s ≤ w := le_trans (Nat.unpair_right_le xs) hxs_le
  have hr_len : (encodeNat r).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hr_le
  have hx_len : (encodeNat x).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hx_le
  have hs_len : (encodeNat s).length ≤ L := OMA.R_opg_p_vs_bpp_R1_H2_R1.len_mono hs_le
  have hk_le : k ≤ K := OMA.R_opg_p_vs_bpp_R1_H2_R1.eval_mono_nat p' (by omega)
  have hp1_le : p'.eval ((encodeNat x).length + 1) ≤ K :=
    OMA.R_opg_p_vs_bpp_R1_H2_R1.eval_mono_nat p' (by omega)
  have p1 := spec_mainUnpairProg c (mainProg p') w
  have p2 := spec_mainPrepProg c (mainProg p') p' x s r
  have p3 := spec_mainRunCleanProg c (mainProg p') p' w
  refine (p1.seq (p2.seq p3)).weaken ?_
  have hpoly : (timePoly c p').eval L =
      2400 * (L + 1) ^ 3 +
      D * (K * (7 * L + 5) + 3) +
      (K + 1) * (10 * K + 5 * L + 400 * (L + K + 1) ^ 2 +
        2 * (L + K) + 4 + c.time.eval (2 * (L + K) + 2) + (K + 1) + 20) +
      50 * L + 20 * K + 50 := by
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_comp, K, D]
  have hhorn : D * (p'.eval ((encodeNat x).length + 1) * (7 * (encodeNat x).length + 5) + 3) ≤
      D * (K * (7 * L + 5) + 3) :=
    Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.mul_le_mul hp1_le (by omega)) 3)
  have hsq : ((encodeNat x).length + k + 1) ^ 2 ≤ (L + K + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have htime : c.time.eval (2 * ((encodeNat x).length + k) + 2) ≤
      c.time.eval (2 * (L + K) + 2) :=
    OMA.R_opg_p_vs_bpp_R1_H2_R1.eval_mono_nat c.time (by omega)
  have hloop :
      (k + 1) * (10 * k + 5 * (encodeNat x).length + 400 * ((encodeNat x).length + k + 1) ^ 2 +
        (2 * ((encodeNat x).length + k) + 4) +
        c.time.eval (2 * ((encodeNat x).length + k) + 2) + (k + 1) + 20) ≤
      (K + 1) * (10 * K + 5 * L + 400 * (L + K + 1) ^ 2 +
        2 * (L + K) + 4 + c.time.eval (2 * (L + K) + 2) + (K + 1) + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  change (2400 * (L + 1) ^ 3 + 25 * L + 20) +
      ((D * (p'.eval ((encodeNat x).length + 1) * (7 * (encodeNat x).length + 5) + 3) +
        8 * k + 6 * (encodeNat x).length + (encodeNat r).length + 15) +
      ((k + 1) * (10 * k + 5 * (encodeNat x).length + 400 * ((encodeNat x).length + k + 1) ^ 2 +
        (2 * ((encodeNat x).length + k) + 4) +
        c.time.eval (2 * ((encodeNat x).length + k) + 2) + (k + 1) + 20) +
        (encodeNat x).length + (encodeNat s).length + k + 10)) ≤
      (timePoly c p').eval L - 1
  rw [hpoly]
  omega

private lemma initList_compileTM {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (w : List Bool) :
    initList (compileTM c root) w =
      progCfg c root (entry root id none) none none (fun _ => []) (singleReg .wIn w) := by
  simp only [initList, progCfg]
  congr 1
  funext s'
  rcases s' with j | r
  · rw [dif_neg (by simp)]; rfl
  · by_cases h : r = .wIn
    · subst h; rw [dif_pos rfl]; simp [mkStk, singleReg]
    · rw [dif_neg (by simp [h])]; simp [mkStk, singleReg, h]

private lemma haltList_compileTM {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (root : SProg) (w : List Bool) :
    haltList (compileTM c root) w =
      ⟨none, (c.tm.initialState, none, none), mkStk c.tm (fun _ => []) (singleReg .wIn w)⟩ := by
  simp only [haltList]
  congr 1
  funext s'
  rcases s' with j | r
  · rw [dif_neg (by simp)]; rfl
  · by_cases h : r = .wIn
    · subst h; rw [dif_pos rfl]; simp [mkStk, singleReg]
    · rw [dif_neg (by simp [h])]; simp [mkStk, singleReg, h]

private lemma runs_mainProg {V' : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V')
    (p' : Polynomial ℕ) (w : ℕ) :
    Runs (compileTM c (mainProg p'))
      (initList (compileTM c (mainProg p')) (encodeNat w))
      (haltList (compileTM c (mainProg p')) [targetFun p' V' w])
      ((timePoly c p').eval (encodeNat w).length) := by
  rw [initList_compileTM]
  have hspec := spec_mainProg c p' w
  have hemb : Embedded c (mainProg p') (mainProg p') id none := fun _ => rfl
  rcases hspec id none none none hemb with ⟨ob', ret', hrun⟩
  have hhalt : (compileTM c (mainProg p')).step
      (progCfg c (mainProg p') none ob' ret' (fun _ => [])
        (singleReg .wIn [targetFun p' V' w])) =
      some (haltList (compileTM c (mainProg p')) [targetFun p' V' w]) := by
    rw [haltList_compileTM]
    rfl
  have hpos : 1 ≤ (timePoly c p').eval (encodeNat w).length := by
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_comp]
    omega
  exact (hrun.trans (Runs.one hhalt)).weaken (by omega)

end OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1_H2_R1.H2 := by
  intro p' V' ⟨c⟩
  refine ⟨{
    tm := OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof.compileTM c (OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof.mainProg p')
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof.timePoly c p'
    outputsFun := fun w =>
      let h := OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof.runs_mainProg c p' w
      {
        steps := Classical.choose h
        evals_in_steps := by
          simpa [Computability.encodingNatBool, Computability.encodingBoolBool,
            Computability.encodeBool, List.map_id, OMA.R_opg_p_vs_bpp_R1_H2_R1.H2Proof.targetFun]
            using (Classical.choose_spec h).2
        steps_le_m := (Classical.choose_spec h).1
      }
  }⟩

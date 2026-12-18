import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1
import Mathlib

namespace WVerifier
open Computability Turing
def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
@[simp] lemma ofBitsLE_nil : ofBitsLE [] = 0 := rfl
@[simp] lemma ofBitsLE_cons (b : Bool) (bs : List Bool) :
    ofBitsLE (b :: bs) = b.toNat + 2 * ofBitsLE bs := rfl
lemma ofBitsLE_append (xs ys : List Bool) : ofBitsLE (xs ++ ys) = ofBitsLE xs + 2 ^ xs.length * ofBitsLE ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, ofBitsLE_cons, List.length_cons, Nat.pow_succ, ih]; ring
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm; simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm; simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]; exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]; exact ih
lemma encodeNat_canonical (n : ℕ) : encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) : 0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih => cases bs with
    | nil =>
      cases b
      · cases h
      · simp
    | cons c cs =>
      have h1 := ih h; simp only [ofBitsLE_cons] at h1 ⊢; omega
private lemma tail_canonical {b : Bool} {bs : List Bool} (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons _ _ => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool} (hx : xs = [] ∨ xs.getLast? = some true) (hy : ys = [] ∨ ys.getLast? = some true) (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · have := ofBitsLE_pos_of_getLast_true hyl
      simp only [ofBitsLE_nil] at heq; omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · have := ofBitsLE_pos_of_getLast_true hxl
      simp only [ofBitsLE_nil] at heq; omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        simp only [ofBitsLE_cons] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool} (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) : encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE_cons, List.length_cons, Nat.pow_succ]; omega
private lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) : 2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih => cases bs with
    | nil =>
      cases b
      · cases h
      · simp
    | cons _ _ =>
      have h1 := ih h; simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE_cons] at h1 ⊢; rw [Nat.pow_succ]; omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) : (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 := by
      intro hlen
      rw [List.length_eq_zero_iff.mp hlen] at hlast
      cases hlast
    have hlt : (encodeNat n).length - 1 < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
lemma encodeNat_length_mono {a b : ℕ} (h : a ≤ b) : (encodeNat a).length ≤ (encodeNat b).length :=
  encodeNat_length_le_of_lt_two_pow a (encodeNat b).length
    (lt_of_le_of_lt h (by
      have hb := ofBitsLE_lt_two_pow (encodeNat b)
      rwa [ofBitsLE_encodeNat] at hb))
def dropFalse : List Bool → List Bool
  | [] => []
  | false :: xs => dropFalse xs
  | true :: xs => true :: xs
def trimBits (xs : List Bool) : List Bool :=
  (dropFalse xs.reverse).reverse
private lemma ofBitsLE_rev_dropFalse (rs : List Bool) : ofBitsLE (dropFalse rs).reverse = ofBitsLE rs.reverse := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    cases b
    · simp only [dropFalse, List.reverse_cons, ofBitsLE_append, ofBitsLE_cons, ofBitsLE_nil, Bool.toNat_false, mul_zero, add_zero, ih]
    · rfl
private lemma dropFalse_canonical (rs : List Bool) : (dropFalse rs).reverse = [] ∨ (dropFalse rs).reverse.getLast? = some true := by
  induction rs with
  | nil => exact Or.inl rfl
  | cons b rs ih =>
    cases b
    · exact ih
    · right
      simp only [dropFalse, List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
lemma trimBits_eq_encodeNat (xs : List Bool) : trimBits xs = encodeNat (ofBitsLE xs) := by
  symm
  apply encodeNat_eq_of_ofBitsLE (dropFalse_canonical xs.reverse)
  rw [ofBitsLE_rev_dropFalse, List.reverse_reverse]
lemma dropFalse_length_le (rs : List Bool) : (dropFalse rs).length ≤ rs.length := by
  induction rs with
  | nil => simp [dropFalse]
  | cons b rs ih =>
    cases b
    · simp only [dropFalse, List.length_cons]; omega
    · simp only [dropFalse, List.length_cons, le_rfl]
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: incBits xs
lemma ofBitsLE_incBits (xs : List Bool) : ofBitsLE (incBits xs) = ofBitsLE xs + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [incBits, ih] <;> omega
lemma incBits_ne_nil (xs : List Bool) : incBits xs ≠ [] := by
  cases xs with
  | nil => simp [incBits]
  | cons b xs => cases b <;> simp [incBits]
lemma incBits_canonical {xs : List Bool} (h : xs = [] ∨ xs.getLast? = some true) : (incBits xs).getLast? = some true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hxl : (b :: xs).getLast? = some true := h.resolve_left (List.cons_ne_nil _ _)
    cases b
    · simp only [incBits]
      cases xs with
      | nil => rfl
      | cons c cs => exact hxl
    · simp only [incBits, getLast?_cons_nonempty _ (incBits_ne_nil xs)]
      exact ih (tail_canonical hxl)
lemma incBits_encodeNat (n : ℕ) : incBits (encodeNat n) = encodeNat (n + 1) := by
  symm
  apply encodeNat_eq_of_ofBitsLE (Or.inr (incBits_canonical (encodeNat_canonical n)))
  rw [ofBitsLE_incBits, ofBitsLE_encodeNat]
def addBit (a b c : Bool) : Bool := xor a (xor b c)
def addCarry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
private lemma addBit_spec (a b c : Bool) : (addBit a b c).toNat + 2 * (addCarry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide
def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, a :: as, [] => addBit a false c :: addBits (addCarry a false c) as []
  | c, [], b :: bs => addBit false b c :: addBits (addCarry false b c) [] bs
  | c, a :: as, b :: bs => addBit a b c :: addBits (addCarry a b c) as bs
lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) : ofBitsLE (addBits c xs ys) = ofBitsLE xs + ofBitsLE ys + c.toNat := by
  induction xs generalizing ys c with
  | nil => induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons b ys ihy =>
      simp only [addBits, ofBitsLE_cons, ofBitsLE_nil, ihy]; have h := addBit_spec false b c
      simp at h; omega
  | cons a xs ihx => cases ys with
    | nil =>
      simp only [addBits, ofBitsLE_cons, ofBitsLE_nil, ihx]; have h := addBit_spec a false c
      simp at h; omega
    | cons b ys =>
      simp only [addBits, ofBitsLE_cons, ihx]; have h := addBit_spec a b c; omega
lemma addBits_length_le (c : Bool) (xs ys : List Bool) : (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing ys c with
  | nil => induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons b ys ihy =>
      have := ihy (addCarry false b c); simp only [addBits, List.length_cons, List.length_nil] at this ⊢; omega
  | cons a xs ihx => cases ys with
    | nil =>
      have := ihx (addCarry a false c) []; simp only [addBits, List.length_cons, List.length_nil] at this ⊢; omega
    | cons b ys =>
      have := ihx (addCarry a b c) ys; simp only [addBits, List.length_cons] at this ⊢; omega
def leStep (tie a b : Bool) : Bool :=
  if a == b then tie else (!a && b)
def leBits : Bool → List Bool → List Bool → Bool
  | tie, [], [] => tie
  | tie, a :: as, [] => leBits (leStep tie a false) as []
  | tie, [], b :: bs => leBits (leStep tie false b) [] bs
  | tie, a :: as, b :: bs => leBits (leStep tie a b) as bs
private lemma leBits_spec_aux (tie : Bool) (xs ys : List Bool) : leBits tie xs ys = true ↔ (ofBitsLE xs < ofBitsLE ys ∨ (ofBitsLE xs = ofBitsLE ys ∧ tie = true)) := by
  induction xs generalizing ys tie with
  | nil => induction ys generalizing tie with
    | nil => simp [leBits]
    | cons b ys ihy =>
      simp only [leBits, ihy, ofBitsLE_nil, ofBitsLE_cons]
      cases b <;> cases tie <;> simp [leStep] <;> omega
  | cons a xs ihx => cases ys with
    | nil =>
      simp only [leBits, ihx, ofBitsLE_cons, ofBitsLE_nil]
      cases a <;> cases tie <;> simp [leStep]
    | cons b ys =>
      simp only [leBits, ihx, ofBitsLE_cons]
      cases a <;> cases b <;> cases tie <;> simp [leStep] <;> omega
lemma leBits_true (xs ys : List Bool) : leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) := by
  cases h : leBits true xs ys
  · symm; rw [decide_eq_false_iff_not]; intro hle
    have hor : ofBitsLE xs < ofBitsLE ys ∨ (ofBitsLE xs = ofBitsLE ys ∧ true = true) :=
      if hlt : ofBitsLE xs < ofBitsLE ys then Or.inl hlt else Or.inr ⟨by omega, rfl⟩
    have h1 := (leBits_spec_aux true xs ys).mpr hor; rw [h] at h1; cases h1
  · symm; rw [decide_eq_true_iff]
    have h1 := (leBits_spec_aux true xs ys).mp h; omega
def subBit (a b br : Bool) : Bool := xor a (xor b br)
def subBorrow (a b br : Bool) : Bool := (!a && (b || br)) || (a && b && br)
private lemma subBit_spec (a b br : Bool) : a.toNat + 2 * (subBorrow a b br).toNat = (subBit a b br).toNat + b.toNat + br.toNat := by
  cases a <;> cases b <;> cases br <;> decide
def subBits : Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | br, a :: as, [] => subBit a false br :: subBits (subBorrow a false br) as []
  | br, [], b :: bs => subBit false b br :: subBits (subBorrow false b br) [] bs
  | br, a :: as, b :: bs => subBit a b br :: subBits (subBorrow a b br) as bs
private lemma subBits_nil_zero : ∀ ys : List Bool, ofBitsLE ys = 0 → ofBitsLE (subBits false [] ys) = 0
  | [], _ => by simp [subBits]
  | b :: ys, hy => by
    simp only [ofBitsLE_cons] at hy
    have hbF : b = false := by cases b <;> simp at hy ⊢
    subst hbF
    have hys0 : ofBitsLE ys = 0 := by omega
    simpa [subBits, subBit, subBorrow] using subBits_nil_zero ys hys0
lemma ofBitsLE_subBits (br : Bool) (xs ys : List Bool) (hle : ofBitsLE ys + br.toNat ≤ ofBitsLE xs) : ofBitsLE (subBits br xs ys) = ofBitsLE xs - (ofBitsLE ys + br.toNat) := by
  induction xs generalizing ys br with
  | nil => cases ys with
    | nil =>
      simp only [ofBitsLE_nil] at hle ⊢; simp [subBits]
    | cons b ys =>
      simp only [ofBitsLE_nil, ofBitsLE_cons] at hle
      have hy0 : ofBitsLE (b :: ys) = 0 := by simp only [ofBitsLE_cons]; omega
      have hbrF : br = false := by cases br <;> simp at hle ⊢
      subst hbrF; simpa using subBits_nil_zero (b :: ys) hy0
  | cons a xs ihx => cases ys with
    | nil =>
      simp only [subBits, ofBitsLE_cons, ofBitsLE_nil] at hle ⊢; have h := subBit_spec a false br
      have hs : (subBit a false br).toNat ≤ 1 := by cases a <;> cases br <;> decide
      simp only [Bool.toNat_false, add_zero] at h
      have hle' : ofBitsLE ([] : List Bool) + (subBorrow a false br).toNat ≤ ofBitsLE xs := by
        simp only [ofBitsLE_nil, zero_add]; omega
      rw [ihx _ _ hle']; simp only [ofBitsLE_nil, zero_add]; omega
    | cons b ys =>
      simp only [subBits, ofBitsLE_cons] at hle ⊢; have h := subBit_spec a b br
      have hs : (subBit a b br).toNat ≤ 1 := by cases a <;> cases b <;> cases br <;> decide
      have hle' : ofBitsLE ys + (subBorrow a b br).toNat ≤ ofBitsLE xs := by omega
      rw [ihx _ _ hle']; omega
lemma subBits_length_le (br : Bool) (xs ys : List Bool) : (subBits br xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys br with
  | nil => induction ys generalizing br with
    | nil => simp [subBits]
    | cons b ys ihy =>
      have := ihy (subBorrow false b br); simp only [subBits, List.length_cons, List.length_nil] at this ⊢; omega
  | cons a xs ihx => cases ys with
    | nil =>
      have := ihx (subBorrow a false br) []; simp only [subBits, List.length_cons, List.length_nil] at this ⊢; omega
    | cons b ys =>
      have := ihx (subBorrow a b br) ys; simp only [subBits, List.length_cons] at this ⊢; omega
def mulFold (ys : List Bool) : List Bool → List Bool → List Bool
  | [], acc => acc
  | false :: rs, acc => mulFold ys rs (false :: acc)
  | true :: rs, acc => mulFold ys rs (addBits false (false :: acc) ys)
lemma ofBitsLE_mulFold (ys rs acc : List Bool) : ofBitsLE (mulFold ys rs acc) = 2 ^ rs.length * ofBitsLE acc + ofBitsLE rs.reverse * ofBitsLE ys := by
  induction rs generalizing acc with
  | nil => simp [mulFold]
  | cons b rs ih =>
    cases b
    · simp only [mulFold, ih, List.length_cons, Nat.pow_succ, ofBitsLE_cons, Bool.toNat_false, zero_add, List.reverse_cons, ofBitsLE_append, ofBitsLE_nil, mul_zero, add_zero]
      ring
    · simp only [mulFold, ih, List.length_cons, Nat.pow_succ, ofBitsLE_addBits, ofBitsLE_cons, Bool.toNat_false, zero_add, add_zero, List.reverse_cons, ofBitsLE_append, Bool.toNat_true, ofBitsLE_nil, mul_zero, List.length_reverse]
      ring
lemma mulFold_length_le (ys rs acc : List Bool) : (mulFold ys rs acc).length ≤ max acc.length ys.length + 2 * rs.length := by
  induction rs generalizing acc with
  | nil => simp [mulFold]
  | cons b rs ih =>
    cases b
    · have h := ih (false :: acc)
      simp only [mulFold, List.length_cons] at h ⊢; omega
    · have h := ih (addBits false (false :: acc) ys)
      have hadd := addBits_length_le false (false :: acc) ys; simp only [mulFold, List.length_cons] at h hadd ⊢; omega
def packPairs : List Bool → List Bool → List Bool
  | [], acc => acc
  | [b₀], acc => b₀ :: false :: acc
  | b₀ :: b₁ :: rest, acc => packPairs rest (b₀ :: b₁ :: acc)
lemma packPairs_length_le : ∀ (xs acc : List Bool), (packPairs xs acc).length ≤ xs.length + 1 + acc.length
  | [], acc => by simp [packPairs]
  | [_], acc => by simp [packPairs]; omega
  | b₀ :: b₁ :: rest, acc => by
    have h := packPairs_length_le rest (b₀ :: b₁ :: acc); simp only [packPairs, List.length_cons] at h ⊢; omega
def sqrtLoop : List Bool → List Bool → List Bool → List Bool × List Bool
  | b₀ :: b₁ :: ps, s, r =>
    let r1 := b₀ :: b₁ :: r; let cand := true :: false :: s
    if leBits true cand r1 then
      sqrtLoop ps (true :: s) (subBits false r1 cand)
    else
      sqrtLoop ps (false :: s) r1
  | _, s, r => (s, r)
private lemma sqrt_step_math (N d : ℕ) (hd : d < 4) : let S := N.sqrt
    let R := N - S * S; let N' := d + 4 * N
    if 4 * S + 1 ≤ d + 4 * R then
      N'.sqrt = 2 * S + 1 ∧ N' - N'.sqrt * N'.sqrt = (d + 4 * R) - (4 * S + 1)
    else
      N'.sqrt = 2 * S ∧ N' - N'.sqrt * N'.sqrt = d + 4 * R := by
  dsimp only
  set S := N.sqrt
  set R := N - S * S
  have hle : S * S ≤ N := Nat.sqrt_le N; have hNR : N = S * S + R := (Nat.add_sub_of_le hle).symm; have hlt : N < (S + 1) * (S + 1) := Nat.lt_succ_sqrt N
  split_ifs with h
  · have h1 : (2 * S + 1) * (2 * S + 1) ≤ d + 4 * N := by nlinarith
    have h2 : d + 4 * N < (2 * S + 1 + 1) * (2 * S + 1 + 1) := by nlinarith
    have hs : (d + 4 * N).sqrt = 2 * S + 1 :=
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
    have hsq : (2 * S + 1) * (2 * S + 1) = 4 * (S * S) + 4 * S + 1 := by ring
    exact ⟨hs, by rw [hs, hsq, hNR]; omega⟩
  · have h1 : (2 * S) * (2 * S) ≤ d + 4 * N := by nlinarith
    have h2 : d + 4 * N < (2 * S + 1) * (2 * S + 1) := by nlinarith
    have hs : (d + 4 * N).sqrt = 2 * S :=
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
    have hsq : (2 * S) * (2 * S) = 4 * (S * S) := by ring
    exact ⟨hs, by rw [hs, hsq, hNR]; omega⟩
def pairsVal : List Bool → ℕ → ℕ
  | b₀ :: b₁ :: ps, cur => pairsVal ps (b₀.toNat + 2 * b₁.toNat + 4 * cur)
  | _, cur => cur
def EvenLen : List Bool → Prop
  | [] => True
  | _ :: _ :: ps => EvenLen ps
  | [_] => False
lemma packPairs_even : ∀ (xs acc : List Bool), EvenLen acc → EvenLen (packPairs xs acc)
  | [], _, h => h
  | [_], _, h => h
  | b₀ :: b₁ :: rest, acc, h => packPairs_even rest (b₀ :: b₁ :: acc) h
private lemma pairsVal_append_pair : ∀ (ps : List Bool), EvenLen ps → ∀ (b₀ b₁ : Bool) (cur : ℕ), pairsVal (ps ++ [b₀, b₁]) cur = b₀.toNat + 2 * b₁.toNat + 4 * pairsVal ps cur
  | [], _, _, _, _ => rfl
  | [_], hps, _, _, _ => by cases hps
  | c₀ :: c₁ :: ps, hps, b₀, b₁, cur => pairsVal_append_pair ps hps b₀ b₁ (c₀.toNat + 2 * c₁.toNat + 4 * cur)
private lemma packPairs_eq_append : ∀ (xs acc : List Bool), packPairs xs acc = packPairs xs [] ++ acc
  | [], acc => by simp [packPairs]
  | [_], acc => by simp [packPairs]
  | b₀ :: b₁ :: rest, acc => by
    rw [packPairs, packPairs_eq_append rest (b₀ :: b₁ :: acc), packPairs, packPairs_eq_append rest [b₀, b₁], List.append_assoc]; rfl
private lemma pairsVal_packPairs_len : ∀ (n : ℕ) (xs : List Bool), xs.length ≤ n → pairsVal (packPairs xs []) 0 = ofBitsLE xs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | _ + 1, [b₀], _ => by simp [packPairs, pairsVal]
  | n + 1, b₀ :: b₁ :: rest, h => by
    rw [packPairs, packPairs_eq_append, pairsVal_append_pair _ (packPairs_even rest [] trivial), pairsVal_packPairs_len n rest (by simp at h; omega)]
    simp only [ofBitsLE_cons]; ring
lemma pairsVal_packPairs (xs : List Bool) : pairsVal (packPairs xs []) 0 = ofBitsLE xs :=
  pairsVal_packPairs_len xs.length xs le_rfl
lemma sqrtLoop_spec : ∀ (ps : List Bool), EvenLen ps → ∀ (N : ℕ) (s r : List Bool), ofBitsLE s = N.sqrt → ofBitsLE r = N - N.sqrt * N.sqrt → let res := sqrtLoop ps s r
      ofBitsLE res.1 = (pairsVal ps N).sqrt ∧
      ofBitsLE res.2 = pairsVal ps N - (pairsVal ps N).sqrt * (pairsVal ps N).sqrt ∧
      res.1.length ≤ s.length + ps.length ∧
      res.2.length ≤ max r.length s.length + ps.length
  | [], _, N, s, r, hs, hr => by
    dsimp [sqrtLoop, pairsVal]
    refine ⟨hs, hr, by omega, by omega⟩
  | [_], hps, _, _, _, _, _ => by cases hps
  | b₀ :: b₁ :: ps, hps, N, s, r, hs, hr => by
    have hd : b₀.toNat + 2 * b₁.toNat < 4 := by
      cases b₀ <;> cases b₁ <;> decide
    have hstep := sqrt_step_math N (b₀.toNat + 2 * b₁.toNat) hd; dsimp only at hstep
    have hr1 : ofBitsLE (b₀ :: b₁ :: r) = (b₀.toNat + 2 * b₁.toNat) + 4 * (N - N.sqrt * N.sqrt) := by
      simp only [ofBitsLE_cons, hr]; ring
    have hcand : ofBitsLE (true :: false :: s) = 4 * N.sqrt + 1 := by
      simp only [ofBitsLE_cons, Bool.toNat_true, Bool.toNat_false, hs]; ring
    have hle_eq : leBits true (true :: false :: s) (b₀ :: b₁ :: r) =
        decide (4 * N.sqrt + 1 ≤ (b₀.toNat + 2 * b₁.toNat) + 4 * (N - N.sqrt * N.sqrt)) := by
      rw [leBits_true, hcand, hr1]
    have hN' : b₀.toNat + 2 * b₁.toNat + 4 * N = (b₀.toNat + 2 * b₁.toNat) + 4 * N := by ring
    dsimp only [sqrtLoop, pairsVal]
    by_cases hcmp : 4 * N.sqrt + 1 ≤ (b₀.toNat + 2 * b₁.toNat) + 4 * (N - N.sqrt * N.sqrt)
    · rw [if_pos hcmp] at hstep
      have hleB : leBits true (true :: false :: s) (b₀ :: b₁ :: r) = true := by
        rw [hle_eq]; exact decide_eq_true hcmp
      rw [if_pos hleB]
      have hsub_le : ofBitsLE (true :: false :: s) + false.toNat ≤ ofBitsLE (b₀ :: b₁ :: r) := by
        rw [hcand, hr1, Bool.toNat_false, add_zero]; exact hcmp
      have hsub := ofBitsLE_subBits false (b₀ :: b₁ :: r) (true :: false :: s) hsub_le; rw [Bool.toNat_false, add_zero, hr1, hcand] at hsub; have hslen := subBits_length_le false (b₀ :: b₁ :: r) (true :: false :: s)
      simp only [List.length_cons] at hslen ⊢
      obtain ⟨ih1, ih2, ih3, ih4⟩ := sqrtLoop_spec ps hps (b₀.toNat + 2 * b₁.toNat + 4 * N)
        (true :: s) (subBits false (b₀ :: b₁ :: r) (true :: false :: s))
        (by rw [ofBitsLE_cons, Bool.toNat_true, hs, hN', hstep.1]; ring)
        (by rw [hsub, hN', hstep.2])
      simp only [List.length_cons] at ih3 ih4
      exact ⟨ih1, ih2, by omega, by omega⟩
    · rw [if_neg hcmp] at hstep
      have hleB : leBits true (true :: false :: s) (b₀ :: b₁ :: r) = false := by
        rw [hle_eq]; exact decide_eq_false hcmp
      rw [if_neg (by rw [hleB]; decide)]
      simp only [List.length_cons]
      obtain ⟨ih1, ih2, ih3, ih4⟩ := sqrtLoop_spec ps hps (b₀.toNat + 2 * b₁.toNat + 4 * N)
        (false :: s) (b₀ :: b₁ :: r)
        (by rw [ofBitsLE_cons, Bool.toNat_false, zero_add, hs, hN', hstep.1])
        (by rw [hr1, hN', hstep.2])
      simp only [List.length_cons] at ih3 ih4
      exact ⟨ih1, ih2, by omega, by omega⟩
lemma ofBitsLE_drop : ∀ (d : ℕ) (ys : List Bool), ofBitsLE (ys.drop d) = ofBitsLE ys / 2 ^ d
  | 0, ys => by simp
  | d + 1, [] => by simp
  | d + 1, b :: ys => by
    rw [List.drop_succ_cons, ofBitsLE_drop d ys, ofBitsLE_cons, pow_succ', ← Nat.div_div_eq_div_mul]
    have hb : b.toNat < 2 := by cases b <;> decide
    have hdiv : (b.toNat + 2 * ofBitsLE ys) / 2 = ofBitsLE ys := by omega
    rw [hdiv]
lemma ofBitsLE_take : ∀ (m : ℕ) (ys : List Bool), ofBitsLE (ys.take m) = ofBitsLE ys % 2 ^ m
  | 0, ys => by simp [Nat.mod_one]
  | m + 1, [] => by simp
  | m + 1, b :: ys => by
    rw [List.take_succ_cons, ofBitsLE_cons, ofBitsLE_take m ys, ofBitsLE_cons, pow_succ']
    have hb : b.toNat < 2 := by cases b <;> decide
    have hlt : b.toNat + 2 * (ofBitsLE ys % 2 ^ m) < 2 * 2 ^ m := by
      have := Nat.mod_lt (ofBitsLE ys) (show 0 < 2 ^ m by positivity)
      omega
    have hdecomp : b.toNat + 2 * ofBitsLE ys =
        (b.toNat + 2 * (ofBitsLE ys % 2 ^ m)) + (2 * 2 ^ m) * (ofBitsLE ys / 2 ^ m) := by
      have := Nat.div_add_mod (ofBitsLE ys) (2 ^ m); linarith
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
lemma ofBitsLE_map_range (f : ℕ → Bool) : ∀ m : ℕ, ofBitsLE ((List.range m).map f) = ∑ j ∈ Finset.range m, if f j = true then 2 ^ j else 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, ofBitsLE_append, List.length_map, List.length_range, ofBitsLE_map_range f m, Finset.sum_range_succ, ofBitsLE_cons, ofBitsLE_nil, mul_zero, add_zero]
    cases f m <;> simp [mul_comm]
lemma pair_lt_two_pow {a b r : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r) : Nat.pair a b < 2 ^ (2 * r) := by
  unfold Nat.pair
  have h2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
  rw [h2]
  split_ifs with h
  · nlinarith
  · nlinarith
lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
def polyCoeffsRev (q : Polynomial ℕ) : List ℕ :=
  ((List.range (q.natDegree + 1)).map q.coeff).reverse
def evalHorner (n : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc => evalHorner n cs (acc * n + c)
private lemma evalHorner_acc (n : ℕ) (cs : List ℕ) (acc : ℕ) : evalHorner n cs acc = acc * n ^ cs.length + evalHorner n cs 0 := by
  induction cs generalizing acc with
  | nil => simp [evalHorner]
  | cons c cs ih =>
    simp only [evalHorner, List.length_cons, pow_succ', zero_mul, zero_add]; rw [ih (acc * n + c), ih c]; ring
lemma evalHorner_polyCoeffsRev (q : Polynomial ℕ) (n : ℕ) : evalHorner n (polyCoeffsRev q) 0 = q.eval n := by
  unfold polyCoeffsRev
  rw [Polynomial.eval_eq_sum_range]
  have haux : ∀ d : ℕ,
      evalHorner n (((List.range d).map q.coeff).reverse) 0 =
        ∑ i ∈ Finset.range d, q.coeff i * n ^ i := by
    intro d
    induction d with
    | zero => simp [evalHorner]
    | succ d ih => rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append, evalHorner, zero_mul, zero_add, evalHorner_acc, List.length_reverse, List.length_map, List.length_range, ih, Finset.sum_range_succ, add_comm]
  exact haux (q.natDegree + 1)
inductive Reg
  | inp | rA | rB | rT1 | rT2 | rM1 | rM2 | rM3 | rP1 | rP2 | uN | uAcc | uT1
  | sX | sY | sZ | sK | sM | sI | sJ | sCoin | sDig
  deriving DecidableEq
def allRegs : List Reg :=
  [.inp, .rA, .rB, .rT1, .rT2, .rM1, .rM2, .rM3, .rP1, .rP2, .uN, .uAcc, .uT1, .sX, .sY, .sZ, .sK, .sM, .sI, .sJ, .sCoin, .sDig]
lemma mem_allRegs (r : Reg) : r ∈ allRegs := by cases r <;> decide
instance : Fintype Reg := ⟨⟨allRegs, by decide⟩, mem_allRegs⟩
inductive MainLbl (kLen pLen : ℕ)
  | start | afterMoveW | afterUnpairW | afterMoveX | afterMoveYZ | afterUnpairYZ
  | afterMoveY | afterMoveZ | buildUN
  | polyK (idx : Fin (kLen + 1)) | polyKMul (idx : Fin (kLen + 1))
  | kToBinLoop | afterCopyK | afterCopyZ1
  | shortCircuitDrain (idx : Fin (allRegs.length + 1))
  | polyP (idx : Fin (pLen + 1)) | polyPMul (idx : Fin (pLen + 1))
  | dropOuterCheck | dropOuterAfterZ | dropOuterBody | dropInnerPrep | dropInnerLoop
  | takePrep | takeLoop
  | coinLoop | coinAfterCopyZ | coinAfterCopyJ | coinAfterPairZJ
  | coinAfterCopyXPrep | coinAfterCopyX | coinAfterPairXZJ | coinLoadG2 | coinAfterG
  | finalAfterMoveCoin | finalAfterMoveDig | finalAfterPairCD | finalAfterMoveCD
  | finalAfterCopyX | finalAfterPairXCD
  | finalDrain (idx : Fin (allRegs.length + 1)) | finalLoadV2 | finalAfterV
  deriving DecidableEq, Fintype
inductive L2Lbl (kLen pLen : ℕ)
  | main (m : MainLbl kLen pLen)
  | pairStart (ret : MainLbl kLen pLen) | pairAfterA (ret : MainLbl kLen pLen)
  | pairAfterB (ret : MainLbl kLen pLen) | pairAfterCopyP2 (ret : MainLbl kLen pLen)
  | pairAfterCopyP1 (ret : MainLbl kLen pLen)
  | pairGeStart (ret : MainLbl kLen pLen) | pairGe1 (ret : MainLbl kLen pLen)
  | pairGe2 (ret : MainLbl kLen pLen) | pairGe3 (ret : MainLbl kLen pLen)
  | pairGe4 (ret : MainLbl kLen pLen) | pairGe5 (ret : MainLbl kLen pLen)
  | pairGe6 (ret : MainLbl kLen pLen)
  | pairLtStart (ret : MainLbl kLen pLen) | pairLt1 (ret : MainLbl kLen pLen)
  | pairLt2 (ret : MainLbl kLen pLen) | pairLt3 (ret : MainLbl kLen pLen)
  | pairLt4 (ret : MainLbl kLen pLen) | pairTrim (ret : MainLbl kLen pLen)
  deriving DecidableEq, Fintype
inductive L1Lbl (kLen pLen : ℕ)
  | l2 (l : L2Lbl kLen pLen)
  | mulStart (ret : L2Lbl kLen pLen) | mulAfterA (ret : L2Lbl kLen pLen)
  | mulStep (ret : L2Lbl kLen pLen) | mulDoAdd (ret : L2Lbl kLen pLen)
  | unpairStart (ret : L2Lbl kLen pLen) | unpairSqrt (ret : L2Lbl kLen pLen)
  | unpairSqrtCmp1 (ret : L2Lbl kLen pLen) | unpairSqrtCmp2 (ret : L2Lbl kLen pLen)
  | unpairSqrtSub1 (ret : L2Lbl kLen pLen) | unpairSqrtSub2 (ret : L2Lbl kLen pLen)
  | unpairSqrtSub3 (ret : L2Lbl kLen pLen) | unpairSqrtSub4 (ret : L2Lbl kLen pLen)
  | unpairSqrtNoSub (ret : L2Lbl kLen pLen)
  | unpairFin1 (ret : L2Lbl kLen pLen) | unpairFin2 (ret : L2Lbl kLen pLen)
  | unpairFinGe1 (ret : L2Lbl kLen pLen) | unpairFinGe2 (ret : L2Lbl kLen pLen)
  | unpairFinGe3 (ret : L2Lbl kLen pLen) | unpairFinGe4 (ret : L2Lbl kLen pLen)
  | unpairFinGe5 (ret : L2Lbl kLen pLen)
  | unpairFinLt1 (ret : L2Lbl kLen pLen) | unpairFinLt2 (ret : L2Lbl kLen pLen)
  | unpairFinTrimA (ret : L2Lbl kLen pLen) | unpairFinTrimB (ret : L2Lbl kLen pLen)
  deriving DecidableEq, Fintype
inductive L0Lbl (kLen pLen : ℕ)
  | l1 (l : L1Lbl kLen pLen)
  | moveRev (src dst : Reg) (ret : L1Lbl kLen pLen)
  | move1 (src dst : Reg) (ret : L1Lbl kLen pLen)
  | move2 (dst : Reg) (ret : L1Lbl kLen pLen)
  | copy1 (src dst : Reg) (ret : L1Lbl kLen pLen)
  | copy2 (src dst : Reg) (ret : L1Lbl kLen pLen)
  | clear (s : Reg) (ret : L1Lbl kLen pLen)
  | trim1 (s : Reg) (ret : L1Lbl kLen pLen)
  | trim2 (s : Reg) (ret : L1Lbl kLen pLen)
  | inc1 (s : Reg) (ret : L1Lbl kLen pLen)
  | addLoop (c : Bool) (ret : L1Lbl kLen pLen)
  | subLoop (br : Bool) (ret : L1Lbl kLen pLen)
  | leLoop (tie : Bool) (retT retF : L1Lbl kLen pLen)
  deriving DecidableEq, Fintype
structure MachineCtx where
  kPoly : Polynomial ℕ
  pPoly : Polynomial ℕ
  tmV : FinTM2
  inV : tmV.Γ tmV.k₀ ≃ Bool
  outV : tmV.Γ tmV.k₁ ≃ Bool
  tmG : FinTM2
  inG : tmG.Γ tmG.k₀ ≃ Bool
  outG : tmG.Γ tmG.k₁ ≃ Bool
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
namespace MachineCtx
def kCs (C : MachineCtx) : List ℕ := polyCoeffsRev C.kPoly
def pCs (C : MachineCtx) : List ℕ := polyCoeffsRev C.pPoly
abbrev kLen (C : MachineCtx) : ℕ := C.kCs.length
abbrev pLen (C : MachineCtx) : ℕ := C.pCs.length
abbrev WK (C : MachineCtx) : Type := Reg ⊕ C.tmG.K ⊕ C.tmV.K
abbrev WΛ (C : MachineCtx) : Type := L0Lbl C.kLen C.pLen ⊕ C.tmG.Λ ⊕ C.tmV.Λ
abbrev Wσ (C : MachineCtx) : Type := (Option Bool × Option Bool) × C.tmG.σ × C.tmV.σ
abbrev wΓ (C : MachineCtx) : C.WK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kg) => C.tmG.Γ kg
  | Sum.inr (Sum.inr kv) => C.tmV.Γ kv
abbrev WStmt (C : MachineCtx) : Type := TM2.Stmt C.wΓ C.WΛ C.Wσ
abbrev WCfg (C : MachineCtx) : Type := TM2.Cfg C.wΓ C.WΛ C.Wσ
def initVar (C : MachineCtx) : C.Wσ :=
  ((none, none), C.tmG.initialState, C.tmV.initialState)
def setO1 (C : MachineCtx) (v : C.Wσ) (o : Option Bool) : C.Wσ :=
  ((o, v.1.2), v.2)
def setO2 (C : MachineCtx) (v : C.Wσ) (o : Option Bool) : C.Wσ :=
  ((v.1.1, o), v.2)
def jump0 (C : MachineCtx) (l : L0Lbl C.kLen C.pLen) : C.WStmt :=
  .load (fun v => ((none, none), v.2)) (.goto (fun _ => Sum.inl l))
def jump1 (C : MachineCtx) (l : L1Lbl C.kLen C.pLen) : C.WStmt :=
  C.jump0 (.l1 l)
def jump2 (C : MachineCtx) (l : L2Lbl C.kLen C.pLen) : C.WStmt :=
  C.jump1 (.l2 l)
def jumpM (C : MachineCtx) (l : MainLbl C.kLen C.pLen) : C.WStmt :=
  C.jump2 (.main l)
def pushTrues (C : MachineCtx) (r : Reg) : ℕ → C.WStmt → C.WStmt
  | 0, q => q
  | c + 1, q => .push (Sum.inl r) (fun _ => true) (C.pushTrues r c q)
def liftG (C : MachineCtx) (next : C.WΛ) : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → C.WStmt
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftG next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftG next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftG next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftG next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftG next q₁) (C.liftG next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
def liftV (C : MachineCtx) (next : C.WΛ) : TM2.Stmt C.tmV.Γ C.tmV.Λ C.tmV.σ → C.WStmt
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftV next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftV next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftV next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftV next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftV next q₁) (C.liftV next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)
def stmtMain (C : MachineCtx) : MainLbl C.kLen C.pLen → C.WStmt
  | .start => C.jump0 (.move1 .inp .rA (.l2 (.main .afterMoveW)))
  | .afterMoveW => C.jump1 (.unpairStart (.main .afterUnpairW))
  | .afterUnpairW => C.jump0 (.move1 .rA .sX (.l2 (.main .afterMoveX)))
  | .afterMoveX => C.jump0 (.move1 .rB .rA (.l2 (.main .afterMoveYZ)))
  | .afterMoveYZ => C.jump1 (.unpairStart (.main .afterUnpairYZ))
  | .afterUnpairYZ => C.jump0 (.move1 .rA .sY (.l2 (.main .afterMoveY)))
  | .afterMoveY => C.jump0 (.move1 .rB .sZ (.l2 (.main .afterMoveZ)))
  | .afterMoveZ => C.jump0 (.copy1 .sX .rA (.l2 (.main .buildUN)))
  | .buildUN =>
    .pop (Sum.inl .rA) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl .uN) (fun _ => true) (C.jumpM .buildUN)) (C.jumpM (.polyK ⟨0, Nat.zero_lt_succ _⟩)))
  | .polyK idx =>
    if _ : idx.val < C.kLen then
      C.jump0 (.moveRev .uAcc .uT1 (.l2 (.main (.polyKMul idx))))
    else
      C.jumpM .kToBinLoop
  | .polyKMul idx =>
    if h : idx.val < C.kLen then
      .pop (Sum.inl .uT1) C.setO1
        (.branch (fun v => v.1.1.isSome) (C.jump0 (.copy1 .uN .uAcc (.l2 (.main (.polyKMul idx))))) (C.pushTrues .uAcc (C.kCs[idx.val]'h) (C.jumpM (.polyK ⟨idx.val + 1, Nat.succ_lt_succ h⟩))))
    else
      C.jumpM .kToBinLoop
  | .kToBinLoop =>
    .pop (Sum.inl .uAcc) C.setO1
      (.branch (fun v => v.1.1.isSome) (C.jump0 (.inc1 .sK (.l2 (.main .kToBinLoop)))) (C.jump0 (.copy1 .sK .rA (.l2 (.main .afterCopyK)))))
  | .afterCopyK => C.jump0 (.copy1 .sZ .rB (.l2 (.main .afterCopyZ1)))
  | .afterCopyZ1 => C.jump0 (.leLoop true (.l2 (.main (.shortCircuitDrain ⟨0, Nat.zero_lt_succ _⟩))) (.l2 (.main (.polyP ⟨0, Nat.zero_lt_succ _⟩))))
  | .shortCircuitDrain idx =>
    if h : idx.val < allRegs.length then
      C.jump0 (.clear (allRegs[idx.val]'h) (.l2 (.main (.shortCircuitDrain ⟨idx.val + 1, Nat.succ_lt_succ h⟩))))
    else
      .push (Sum.inl .inp) (fun _ => true) (.load (fun _ => C.initVar) .halt)
  | .polyP idx =>
    if _ : idx.val < C.pLen then
      C.jump0 (.moveRev .uAcc .uT1 (.l2 (.main (.polyPMul idx))))
    else
      C.jump0 (.moveRev .uAcc .sM (.l2 (.main .dropOuterCheck)))
  | .polyPMul idx =>
    if h : idx.val < C.pLen then
      .pop (Sum.inl .uT1) C.setO1
        (.branch (fun v => v.1.1.isSome) (C.jump0 (.copy1 .uN .uAcc (.l2 (.main (.polyPMul idx))))) (C.pushTrues .uAcc (C.pCs[idx.val]'h) (C.jumpM (.polyP ⟨idx.val + 1, Nat.succ_lt_succ h⟩))))
    else
      C.jump0 (.moveRev .uAcc .sM (.l2 (.main .dropOuterCheck)))
  | .dropOuterCheck => C.jump0 (.copy1 .sZ .rA (.l2 (.main .dropOuterAfterZ)))
  | .dropOuterAfterZ => C.jump0 (.copy1 .sI .rB (.l2 (.main .dropOuterBody)))
  | .dropOuterBody => C.jump0 (.leLoop true (.l2 (.main .takePrep)) (.l2 (.main .dropInnerPrep)))
  | .dropInnerPrep => C.jump0 (.copy1 .sM .uT1 (.l2 (.main .dropInnerLoop)))
  | .dropInnerLoop =>
    .pop (Sum.inl .uT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.pop (Sum.inl .sY) (fun v _ => v) (C.jumpM .dropInnerLoop)) (C.jump0 (.inc1 .sI (.l2 (.main .dropOuterCheck)))))
  | .takePrep => C.jump0 (.copy1 .sM .uT1 (.l2 (.main .takeLoop)))
  | .takeLoop =>
    .pop (Sum.inl .uT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.pop (Sum.inl .sY) C.setO2 (.branch (fun v => v.1.2.isSome) (.push (Sum.inl .rT1) (fun v => v.1.2.getD false) (C.jumpM .takeLoop)) (C.jumpM .takeLoop))) (C.jump0 (.moveRev .rT1 .sDig (.l2 (.main .coinLoop)))))
  | .coinLoop =>
    .pop (Sum.inl .sM) C.setO1
      (.branch (fun v => v.1.1.isSome) (C.jump0 (.copy1 .sZ .rA (.l2 (.main .coinAfterCopyZ)))) (C.jump0 (.moveRev .sCoin .rA (.l2 (.main .finalAfterMoveCoin)))))
  | .coinAfterCopyZ => C.jump0 (.copy1 .sJ .rB (.l2 (.main .coinAfterCopyJ)))
  | .coinAfterCopyJ => C.jump2 (.pairStart .coinAfterPairZJ)
  | .coinAfterPairZJ => C.jump0 (.move1 .rA .rB (.l2 (.main .coinAfterCopyXPrep)))
  | .coinAfterCopyXPrep => C.jump0 (.copy1 .sX .rA (.l2 (.main .coinAfterCopyX)))
  | .coinAfterCopyX => C.jump2 (.pairStart .coinAfterPairXZJ)
  | .coinAfterPairXZJ => C.jump0 (.moveRev .rA .rT1 (.l2 (.main .coinLoadG2)))
  | .coinLoadG2 =>
    .pop (Sum.inl .rT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inr (Sum.inl C.tmG.k₀)) (fun v => C.inG.invFun (v.1.1.getD false)) (C.jumpM .coinLoadG2)) (.load (fun v => ((none, none), v.2)) (.goto (fun _ => Sum.inr (Sum.inl C.tmG.main)))))
  | .coinAfterG =>
    .pop (Sum.inr (Sum.inl C.tmG.k₁)) (fun v o => ((o.map C.outG.toFun, none), v.2))
      (.push (Sum.inl .sCoin) (fun v => v.1.1.getD false) (C.jump0 (.inc1 .sJ (.l2 (.main .coinLoop)))))
  | .finalAfterMoveCoin => C.jump0 (.move1 .sDig .rB (.l2 (.main .finalAfterMoveDig)))
  | .finalAfterMoveDig => C.jump2 (.pairStart .finalAfterPairCD)
  | .finalAfterPairCD => C.jump0 (.move1 .rA .rB (.l2 (.main .finalAfterMoveCD)))
  | .finalAfterMoveCD => C.jump0 (.copy1 .sX .rA (.l2 (.main .finalAfterCopyX)))
  | .finalAfterCopyX => C.jump2 (.pairStart .finalAfterPairXCD)
  | .finalAfterPairXCD => C.jump0 (.moveRev .rA .rT1 (.l2 (.main (.finalDrain ⟨0, Nat.zero_lt_succ _⟩))))
  | .finalDrain idx =>
    if h : idx.val < allRegs.length then
      if (allRegs[idx.val]'h) == .rT1 then
        C.jumpM (.finalDrain ⟨idx.val + 1, Nat.succ_lt_succ h⟩)
      else
        C.jump0 (.clear (allRegs[idx.val]'h) (.l2 (.main (.finalDrain ⟨idx.val + 1, Nat.succ_lt_succ h⟩))))
    else
      C.jumpM .finalLoadV2
  | .finalLoadV2 =>
    .pop (Sum.inl .rT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inr (Sum.inr C.tmV.k₀)) (fun v => C.inV.invFun (v.1.1.getD false)) (C.jumpM .finalLoadV2)) (.load (fun v => ((none, none), v.2)) (.goto (fun _ => Sum.inr (Sum.inr C.tmV.main)))))
  | .finalAfterV =>
    .pop (Sum.inr (Sum.inr C.tmV.k₁)) (fun v o => ((o.map C.outV.toFun, none), v.2))
      (.push (Sum.inl .inp) (fun v => v.1.1.getD false) (.load (fun _ => C.initVar) .halt))
def stmtL2 (C : MachineCtx) : L2Lbl C.kLen C.pLen → C.WStmt
  | .main m => C.stmtMain m
  | .pairStart ret => C.jump0 (.move1 .rA .rP1 (.l2 (.pairAfterA ret)))
  | .pairAfterA ret => C.jump0 (.move1 .rB .rP2 (.l2 (.pairAfterB ret)))
  | .pairAfterB ret => C.jump0 (.copy1 .rP2 .rA (.l2 (.pairAfterCopyP2 ret)))
  | .pairAfterCopyP2 ret => C.jump0 (.copy1 .rP1 .rB (.l2 (.pairAfterCopyP1 ret)))
  | .pairAfterCopyP1 ret => C.jump0 (.leLoop true (.l2 (.pairGeStart ret)) (.l2 (.pairLtStart ret)))
  | .pairGeStart ret => C.jump0 (.copy1 .rP1 .rA (.l2 (.pairGe1 ret)))
  | .pairGe1 ret => C.jump0 (.copy1 .rP1 .rB (.l2 (.pairGe2 ret)))
  | .pairGe2 ret => C.jump1 (.mulStart (.pairGe3 ret))
  | .pairGe3 ret => C.jump0 (.move1 .rP1 .rB (.l2 (.pairGe4 ret)))
  | .pairGe4 ret => C.jump0 (.addLoop false (.l2 (.pairGe5 ret)))
  | .pairGe5 ret => C.jump0 (.move1 .rP2 .rB (.l2 (.pairGe6 ret)))
  | .pairGe6 ret => C.jump0 (.addLoop false (.l2 (.pairTrim ret)))
  | .pairLtStart ret => C.jump0 (.copy1 .rP2 .rA (.l2 (.pairLt1 ret)))
  | .pairLt1 ret => C.jump0 (.move1 .rP2 .rB (.l2 (.pairLt2 ret)))
  | .pairLt2 ret => C.jump1 (.mulStart (.pairLt3 ret))
  | .pairLt3 ret => C.jump0 (.move1 .rP1 .rB (.l2 (.pairLt4 ret)))
  | .pairLt4 ret => C.jump0 (.addLoop false (.l2 (.pairTrim ret)))
  | .pairTrim ret => C.jump0 (.trim1 .rA (.l2 (.main ret)))
def stmtL1 (C : MachineCtx) : L1Lbl C.kLen C.pLen → C.WStmt
  | .l2 l => C.stmtL2 l
  | .mulStart ret => C.jump0 (.moveRev .rA .rM1 (.mulAfterA ret))
  | .mulAfterA ret => C.jump0 (.move1 .rB .rM2 (.mulStep ret))
  | .mulStep ret =>
    .pop (Sum.inl .rM1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.branch (fun v => v.1.1.getD false) (.push (Sum.inl .rA) (fun _ => false) (C.jump0 (.copy1 .rM2 .rB (.mulDoAdd ret)))) (.push (Sum.inl .rA) (fun _ => false) (C.jump1 (.mulStep ret)))) (C.jump0 (.clear .rM2 (.l2 ret))))
  | .mulDoAdd ret => C.jump0 (.addLoop false (.mulStep ret))
  | .unpairStart ret =>
    .pop (Sum.inl .rA) C.setO1
      (.branch (fun v => v.1.1.isSome) (.pop (Sum.inl .rA) C.setO2 (.push (Sum.inl .rM1) (fun v => v.1.2.getD false) (.push (Sum.inl .rM1) (fun v => v.1.1.getD false) (C.jump1 (.unpairStart ret))))) (C.jump1 (.unpairSqrt ret)))
  | .unpairSqrt ret =>
    .pop (Sum.inl .rM1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.pop (Sum.inl .rM1) C.setO2 (.push (Sum.inl .rM3) (fun v => v.1.2.getD false) (.push (Sum.inl .rM3) (fun v => v.1.1.getD false) (C.jump0 (.copy1 .rM2 .rA (.unpairSqrtCmp1 ret)))))) (C.jump0 (.copy1 .rM2 .rA (.unpairFin1 ret))))
  | .unpairSqrtCmp1 ret =>
    .push (Sum.inl .rA) (fun _ => false)
      (.push (Sum.inl .rA) (fun _ => true) (C.jump0 (.copy1 .rM3 .rB (.unpairSqrtCmp2 ret))))
  | .unpairSqrtCmp2 ret => C.jump0 (.leLoop true (.unpairSqrtSub1 ret) (.unpairSqrtNoSub ret))
  | .unpairSqrtSub1 ret => C.jump0 (.move1 .rM3 .rA (.unpairSqrtSub2 ret))
  | .unpairSqrtSub2 ret => C.jump0 (.copy1 .rM2 .rB (.unpairSqrtSub3 ret))
  | .unpairSqrtSub3 ret =>
    .push (Sum.inl .rB) (fun _ => false)
      (.push (Sum.inl .rB) (fun _ => true) (C.jump0 (.subLoop false (.unpairSqrtSub4 ret))))
  | .unpairSqrtSub4 ret =>
    .push (Sum.inl .rM2) (fun _ => true)
      (C.jump0 (.move1 .rA .rM3 (.unpairSqrt ret)))
  | .unpairSqrtNoSub ret =>
    .push (Sum.inl .rM2) (fun _ => false)
      (C.jump1 (.unpairSqrt ret))
  | .unpairFin1 ret => C.jump0 (.copy1 .rM3 .rB (.unpairFin2 ret))
  | .unpairFin2 ret => C.jump0 (.leLoop true (.unpairFinGe1 ret) (.unpairFinLt1 ret))
  | .unpairFinGe1 ret => C.jump0 (.move1 .rM3 .rA (.unpairFinGe2 ret))
  | .unpairFinGe2 ret => C.jump0 (.copy1 .rM2 .rB (.unpairFinGe3 ret))
  | .unpairFinGe3 ret => C.jump0 (.subLoop false (.unpairFinGe4 ret))
  | .unpairFinGe4 ret => C.jump0 (.move1 .rA .rB (.unpairFinGe5 ret))
  | .unpairFinGe5 ret => C.jump0 (.move1 .rM2 .rA (.unpairFinTrimA ret))
  | .unpairFinLt1 ret => C.jump0 (.move1 .rM3 .rA (.unpairFinLt2 ret))
  | .unpairFinLt2 ret => C.jump0 (.move1 .rM2 .rB (.unpairFinTrimA ret))
  | .unpairFinTrimA ret => C.jump0 (.trim1 .rA (.unpairFinTrimB ret))
  | .unpairFinTrimB ret => C.jump0 (.trim1 .rB (.l2 ret))
def stmtL0 (C : MachineCtx) : L0Lbl C.kLen C.pLen → C.WStmt
  | .l1 l => C.stmtL1 l
  | .moveRev src dst ret =>
    .pop (Sum.inl src) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl dst) (fun v => v.1.1.getD false) (C.jump0 (.moveRev src dst ret))) (C.jump1 ret))
  | .move1 src dst ret =>
    .pop (Sum.inl src) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl .rT1) (fun v => v.1.1.getD false) (C.jump0 (.move1 src dst ret))) (C.jump0 (.move2 dst ret)))
  | .move2 dst ret =>
    .pop (Sum.inl .rT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl dst) (fun v => v.1.1.getD false) (C.jump0 (.move2 dst ret))) (C.jump1 ret))
  | .copy1 src dst ret =>
    .pop (Sum.inl src) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl .rT1) (fun v => v.1.1.getD false) (C.jump0 (.copy1 src dst ret))) (C.jump0 (.copy2 src dst ret)))
  | .copy2 src dst ret =>
    .pop (Sum.inl .rT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl src) (fun v => v.1.1.getD false) (.push (Sum.inl dst) (fun v => v.1.1.getD false) (C.jump0 (.copy2 src dst ret)))) (C.jump1 ret))
  | .clear s ret =>
    .pop (Sum.inl s) C.setO1
      (.branch (fun v => v.1.1.isSome) (C.jump0 (.clear s ret)) (C.jump1 ret))
  | .trim1 s ret =>
    .pop (Sum.inl s) C.setO1
      (.branch (fun v => v.1.1.isSome) (.push (Sum.inl .rT1) (fun v => v.1.1.getD false) (C.jump0 (.trim1 s ret))) (C.jump0 (.trim2 s ret)))
  | .trim2 s ret =>
    .pop (Sum.inl .rT1) C.setO1
      (.branch (fun v => v.1.1.isSome) (.branch (fun v => v.1.1.getD false) (.push (Sum.inl s) (fun _ => true) (C.jump0 (.moveRev .rT1 s ret))) (C.jump0 (.trim2 s ret))) (C.jump1 ret))
  | .inc1 s ret =>
    .pop (Sum.inl s) C.setO1
      (.branch (fun v => v.1.1.isSome) (.branch (fun v => v.1.1.getD false) (.push (Sum.inl .rT1) (fun _ => false) (C.jump0 (.inc1 s ret))) (.push (Sum.inl s) (fun _ => true) (C.jump0 (.moveRev .rT1 s ret)))) (.push (Sum.inl s) (fun _ => true) (C.jump0 (.moveRev .rT1 s ret))))
  | .addLoop c ret =>
    .pop (Sum.inl .rA) C.setO1
      (.pop (Sum.inl .rB) C.setO2 (.branch (fun v => v.1.1.isSome || v.1.2.isSome) (.push (Sum.inl .rT1) (fun v => addBit (v.1.1.getD false) (v.1.2.getD false) c) (.branch (fun v => addCarry (v.1.1.getD false) (v.1.2.getD false) c) (C.jump0 (.addLoop true ret)) (C.jump0 (.addLoop false ret)))) (if c then
            .push (Sum.inl .rT1) (fun _ => true) (C.jump0 (.moveRev .rT1 .rA ret))
          else
            C.jump0 (.moveRev .rT1 .rA ret))))
  | .subLoop br ret =>
    .pop (Sum.inl .rA) C.setO1
      (.pop (Sum.inl .rB) C.setO2 (.branch (fun v => v.1.1.isSome || v.1.2.isSome) (.push (Sum.inl .rT1) (fun v => subBit (v.1.1.getD false) (v.1.2.getD false) br) (.branch (fun v => subBorrow (v.1.1.getD false) (v.1.2.getD false) br) (C.jump0 (.subLoop true ret)) (C.jump0 (.subLoop false ret)))) (C.jump0 (.moveRev .rT1 .rA ret))))
  | .leLoop tie retT retF =>
    .pop (Sum.inl .rA) C.setO1
      (.pop (Sum.inl .rB) C.setO2 (.branch (fun v => v.1.1.isSome || v.1.2.isSome) (.branch (fun v => leStep tie (v.1.1.getD false) (v.1.2.getD false)) (C.jump0 (.leLoop true retT retF)) (C.jump0 (.leLoop false retT retF))) (if tie then C.jump1 retT else C.jump1 retF)))
def wStmt (C : MachineCtx) : C.WΛ → C.WStmt
  | Sum.inl l0 => C.stmtL0 l0
  | Sum.inr (Sum.inl lg) => C.liftG (Sum.inl (.l1 (.l2 (.main .coinAfterG)))) (C.tmG.m lg)
  | Sum.inr (Sum.inr lv) => C.liftV (Sum.inl (.l1 (.l2 (.main .finalAfterV)))) (C.tmV.m lv)
abbrev wTM (C : MachineCtx) : FinTM2 where
  K := C.WK
  k₀ := Sum.inl .inp
  k₁ := Sum.inl .inp
  Γ := C.wΓ
  Λ := C.WΛ
  main := Sum.inl (.l1 (.l2 (.main .start)))
  σ := C.Wσ
  initialState := C.initVar
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.wStmt
def Run (C : MachineCtx) (a b : C.WCfg) (bound : ℕ) : Prop :=
  ∃ s ≤ bound, (flip bind (TM2.step C.wStmt))^[s] (some a) = some b
lemma Run.refl (C : MachineCtx) (a : C.WCfg) : C.Run a a 0 :=
  ⟨0, le_rfl, rfl⟩
lemma Run.next {C : MachineCtx} {a b c : C.WCfg} {m : ℕ} (hstep : TM2.step C.wStmt a = some b) (hrun : C.Run b c m) : C.Run a c (m + 1) := by
  obtain ⟨s, hs, he⟩ := hrun
  refine ⟨s + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  change (flip bind (TM2.step C.wStmt))^[s] (TM2.step C.wStmt a) = some c
  rw [hstep]; exact he
lemma Run.once {C : MachineCtx} {a b : C.WCfg} (hstep : TM2.step C.wStmt a = some b) : C.Run a b 1 :=
  Run.next hstep (Run.refl C b)
lemma Run.chain {C : MachineCtx} {a b c : C.WCfg} {n m : ℕ} (h1 : C.Run a b n) (h2 : C.Run b c m) : C.Run a c (n + m) := by
  obtain ⟨s1, hs1, he1⟩ := h1
  obtain ⟨s2, hs2, he2⟩ := h2
  refine ⟨s2 + s1, by omega, ?_⟩
  rw [Function.iterate_add_apply, he1, he2]
lemma Run.widen {C : MachineCtx} {a b : C.WCfg} {n m : ℕ} (h : C.Run a b n) (hle : n ≤ m) : C.Run a b m := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨s, hs.trans hle, he⟩
@[simp] def mergeReg (C : MachineCtx) (R : Reg → List Bool) : ∀ k : C.WK, List (C.wΓ k)
  | Sum.inl r => R r
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr _) => []
@[simp] lemma update_mergeReg (C : MachineCtx) (R : Reg → List Bool) (r : Reg) (val : List Bool) :
    Function.update (C.mergeReg R) (Sum.inl r) val = C.mergeReg (Function.update R r val) := by
  funext k; rcases k with (r' | _ | _)
  · by_cases h : r' = r
    · subst h; simp
    · simp [h]
  · simp
  · simp
def rcfg0 (C : MachineCtx) (l : L0Lbl C.kLen C.pLen) (R : Reg → List Bool) : C.WCfg :=
  ⟨some (Sum.inl l), C.initVar, C.mergeReg R⟩
def rcfg1 (C : MachineCtx) (l : L1Lbl C.kLen C.pLen) (R : Reg → List Bool) : C.WCfg :=
  C.rcfg0 (.l1 l) R
def rcfg2 (C : MachineCtx) (l : L2Lbl C.kLen C.pLen) (R : Reg → List Bool) : C.WCfg :=
  C.rcfg1 (.l2 l) R
def rcfgM (C : MachineCtx) (l : MainLbl C.kLen C.pLen) (R : Reg → List Bool) : C.WCfg :=
  C.rcfg2 (.main l) R
@[simp] def mergeG (C : MachineCtx) (R : Reg → List Bool)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.WK, List (C.wΓ k)
  | Sum.inl r => R r
  | Sum.inr (Sum.inl kg) => Sg kg
  | Sum.inr (Sum.inr _) => []
def embedG (C : MachineCtx) (R : Reg → List Bool) (c : C.tmG.Cfg) : C.WCfg :=
  ⟨match c.l with
    | some lg => some (Sum.inr (Sum.inl lg))
    | none => some (Sum.inl (.l1 (.l2 (.main .coinAfterG)))),
   ((none, none), c.var, C.tmV.initialState),
   C.mergeG R c.stk⟩
private lemma iterate_bind_none {α : Type*} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply]; exact iterate_bind_none f t
private lemma stepAux_liftG (C : MachineCtx) (R : Reg → List Bool) (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) : TM2.stepAux (C.liftG (Sum.inl (.l1 (.l2 (.main .coinAfterG)))) q) ((none, none), vg, C.tmV.initialState) (C.mergeG R Sg) = C.embedG R (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG R Sg) (Sum.inr (Sum.inl kg))
        (f vg :: C.mergeG R Sg (Sum.inr (Sum.inl kg))) =
        C.mergeG R (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [liftG, TM2.stepAux, mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG R Sg) (Sum.inr (Sum.inl kg))
        (C.mergeG R Sg (Sum.inr (Sum.inl kg))).tail =
        C.mergeG R (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
lemma sim_tmG (C : MachineCtx) (R : Reg → List Bool) (s : ℕ) (c c' : C.tmG.Cfg) (heval : (flip bind C.tmG.step)^[s] (some c) = some c') : (flip bind (TM2.step C.wStmt))^[s] (some (C.embedG R c)) = some (C.embedG R c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢; rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : TM2.step C.wStmt (C.embedG R ⟨some lg, vg, Sg⟩) =
          some (C.embedG R (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (stepAux_liftG C R (C.tmG.m lg) vg Sg)
      change (flip bind (TM2.step C.wStmt))^[s] (TM2.step C.wStmt (C.embedG R ⟨some lg, vg, Sg⟩)) = _
      rw [hstep]; exact ih _ heval
@[simp] def mergeV (C : MachineCtx) (R : Reg → List Bool)
    (Sv : ∀ kv, List (C.tmV.Γ kv)) : ∀ k : C.WK, List (C.wΓ k)
  | Sum.inl r => R r
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr kv) => Sv kv
def embedV (C : MachineCtx) (R : Reg → List Bool) (c : C.tmV.Cfg) : C.WCfg :=
  ⟨match c.l with
    | some lv => some (Sum.inr (Sum.inr lv))
    | none => some (Sum.inl (.l1 (.l2 (.main .finalAfterV)))),
   ((none, none), C.tmG.initialState, c.var),
   C.mergeV R c.stk⟩
private lemma stepAux_liftV (C : MachineCtx) (R : Reg → List Bool) (q : TM2.Stmt C.tmV.Γ C.tmV.Λ C.tmV.σ) (vv : C.tmV.σ) (Sv : ∀ kv, List (C.tmV.Γ kv)) : TM2.stepAux (C.liftV (Sum.inl (.l1 (.l2 (.main .finalAfterV)))) q) ((none, none), C.tmG.initialState, vv) (C.mergeV R Sv) = C.embedV R (TM2.stepAux q vv Sv) := by
  induction q generalizing vv Sv with
  | push kv f q ih =>
    simp only [liftV, TM2.stepAux]
    have hupd : Function.update (C.mergeV R Sv) (Sum.inr (Sum.inr kv))
        (f vv :: C.mergeV R Sv (Sum.inr (Sum.inr kv))) =
        C.mergeV R (Function.update Sv kv (f vv :: Sv kv)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kv
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vv _
  | peek _ _ _ ih => simp only [liftV, TM2.stepAux, mergeV]; exact ih _ Sv
  | pop kv f q ih =>
    simp only [liftV, TM2.stepAux]
    have hupd : Function.update (C.mergeV R Sv) (Sum.inr (Sum.inr kv))
        (C.mergeV R Sv (Sum.inr (Sum.inr kv))).tail =
        C.mergeV R (Function.update Sv kv (Sv kv).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kv
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftV, TM2.stepAux]; exact ih _ Sv
  | branch p _ _ ih₁ ih₂ =>
    simp only [liftV, TM2.stepAux]
    cases p vv
    · simp only [Bool.cond_false]; exact ih₂ vv Sv
    · simp only [Bool.cond_true]; exact ih₁ vv Sv
  | goto _ => rfl
  | halt => rfl
lemma sim_tmV (C : MachineCtx) (R : Reg → List Bool) (s : ℕ) (c c' : C.tmV.Cfg) (heval : (flip bind C.tmV.step)^[s] (some c) = some c') : (flip bind (TM2.step C.wStmt))^[s] (some (C.embedV R c)) = some (C.embedV R c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢; rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    rcases c with ⟨_ | lv, vv, Sv⟩
    · change (flip bind C.tmV.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmV.step)^[s] (some (TM2.stepAux (C.tmV.m lv) vv Sv)) = some c' at heval
      have hstep : TM2.step C.wStmt (C.embedV R ⟨some lv, vv, Sv⟩) =
          some (C.embedV R (TM2.stepAux (C.tmV.m lv) vv Sv)) :=
        congrArg some (stepAux_liftV C R (C.tmV.m lv) vv Sv)
      change (flip bind (TM2.step C.wStmt))^[s] (TM2.step C.wStmt (C.embedV R ⟨some lv, vv, Sv⟩)) = _
      rw [hstep]; exact ih _ heval
open Function (update update_self update_of_ne)
lemma run_moveRev (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hne : src ≠ dst) : ∀ (xs : List Bool) (R : Reg → List Bool), R src = xs → C.Run (C.rcfg0 (.moveRev src dst ret) R) (C.rcfg1 ret (update (update R src []) dst (xs.reverse ++ R dst))) (xs.length + 1)
  | [], R, hxs => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.moveRev src dst ret) R) =
        some (C.rcfg1 ret (update R src [])) := by
      simp [rcfg0, rcfg1, wStmt, stmtL0, hxs, setO1, jump1, jump0, initVar]
    have heq : update (update R src []) dst ([].reverse ++ R dst) = update R src [] := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> simp_all
    rw [heq]; exact Run.once hstep
  | b :: xs, R, hxs => by
    let R' := update (update R src xs) dst (b :: R dst)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.moveRev src dst ret) R) =
        some (C.rcfg0 (.moveRev src dst ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hxs, hne.symm, setO1, jump0, initVar, R']
    have hR'src : R' src = xs := by simp [R', hne]
    have ih := C.run_moveRev src dst ret hne xs R' hR'src
    have heq : update (update R' src []) dst (xs.reverse ++ R' dst) =
        update (update R src []) dst ((b :: xs).reverse ++ R dst) := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
private lemma run_move1_aux (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : src ≠ .rT1) : ∀ (xs : List Bool) (R : Reg → List Bool), R src = xs → C.Run (C.rcfg0 (.move1 src dst ret) R) (C.rcfg0 (.move2 dst ret) (update (update R src []) .rT1 (xs.reverse ++ R .rT1))) (xs.length + 1)
  | [], R, hxs => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.move1 src dst ret) R) =
        some (C.rcfg0 (.move2 dst ret) (update R src [])) := by
      simp [rcfg0, wStmt, stmtL0, hxs, setO1, jump0, initVar]
    have heq : update (update R src []) .rT1 ([].reverse ++ R .rT1) = update R src [] := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = .rT1 <;> simp_all
    rw [heq]; exact Run.once hstep
  | b :: xs, R, hxs => by
    let R' := update (update R src xs) .rT1 (b :: R .rT1)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.move1 src dst ret) R) =
        some (C.rcfg0 (.move1 src dst ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hxs, hs.symm, setO1, jump0, initVar, R']
    have ih := C.run_move1_aux src dst ret hs xs R' (by simp [R', hs])
    have heq : update (update R' src []) .rT1 (xs.reverse ++ R' .rT1) =
        update (update R src []) .rT1 ((b :: xs).reverse ++ R .rT1) := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = .rT1 <;> simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
private lemma run_move2_aux (C : MachineCtx) (dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hd : dst ≠ .rT1) : ∀ (ys : List Bool) (R : Reg → List Bool), R .rT1 = ys → C.Run (C.rcfg0 (.move2 dst ret) R) (C.rcfg1 ret (update (update R .rT1 []) dst (ys.reverse ++ R dst))) (ys.length + 1)
  | [], R, hys => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.move2 dst ret) R) =
        some (C.rcfg1 ret (update R .rT1 [])) := by
      simp [rcfg0, rcfg1, wStmt, stmtL0, hys, setO1, jump1, jump0, initVar]
    have heq : update (update R .rT1 []) dst ([].reverse ++ R dst) = update R .rT1 [] := by
      funext r; by_cases h1 : r = .rT1 <;> by_cases h2 : r = dst <;> simp_all
    rw [heq]; exact Run.once hstep
  | b :: ys, R, hys => by
    let R' := update (update R .rT1 ys) dst (b :: R dst)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.move2 dst ret) R) =
        some (C.rcfg0 (.move2 dst ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hys, hd, setO1, jump0, initVar, R']
    have ih := C.run_move2_aux dst ret hd ys R' (by simp [R', hd.symm])
    have heq : update (update R' .rT1 []) dst (ys.reverse ++ R' dst) =
        update (update R .rT1 []) dst ((b :: ys).reverse ++ R dst) := by
      funext r; by_cases h1 : r = .rT1 <;> by_cases h2 : r = dst <;> simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
lemma run_move1 (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hsd : src ≠ dst) (hs : src ≠ .rT1) (hd : dst ≠ .rT1) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.move1 src dst ret) R) (C.rcfg1 ret (update (update R src []) dst (R src ++ R dst))) (2 * (R src).length + 2) := by
  have p1 := C.run_move1_aux src dst ret hs (R src) R rfl; rw [hT, List.append_nil] at p1; let R1 := update (update R src []) .rT1 (R src).reverse
  have p2 := C.run_move2_aux dst ret hd (R src).reverse R1 (by simp [R1])
  have heq : update (update R1 .rT1 []) dst ((R src).reverse.reverse ++ R1 dst) =
      update (update R src []) dst (R src ++ R dst) := by
    funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> by_cases h3 : r = .rT1 <;>
      simp_all [R1]
  rw [heq] at p2
  exact Run.widen (Run.chain p1 p2) (by simp; omega)
private lemma run_copy1_aux (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : src ≠ .rT1) : ∀ (xs : List Bool) (R : Reg → List Bool), R src = xs → C.Run (C.rcfg0 (.copy1 src dst ret) R) (C.rcfg0 (.copy2 src dst ret) (update (update R src []) .rT1 (xs.reverse ++ R .rT1))) (xs.length + 1)
  | [], R, hxs => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.copy1 src dst ret) R) =
        some (C.rcfg0 (.copy2 src dst ret) (update R src [])) := by
      simp [rcfg0, wStmt, stmtL0, hxs, setO1, jump0, initVar]
    have heq : update (update R src []) .rT1 ([].reverse ++ R .rT1) = update R src [] := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = .rT1 <;> simp_all
    rw [heq]; exact Run.once hstep
  | b :: xs, R, hxs => by
    let R' := update (update R src xs) .rT1 (b :: R .rT1)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.copy1 src dst ret) R) =
        some (C.rcfg0 (.copy1 src dst ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hxs, hs.symm, setO1, jump0, initVar, R']
    have ih := C.run_copy1_aux src dst ret hs xs R' (by simp [R', hs])
    have heq : update (update R' src []) .rT1 (xs.reverse ++ R' .rT1) =
        update (update R src []) .rT1 ((b :: xs).reverse ++ R .rT1) := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = .rT1 <;> simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
private lemma run_copy2_aux (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hsd : src ≠ dst) (hs : src ≠ .rT1) (hd : dst ≠ .rT1) : ∀ (ys : List Bool) (R : Reg → List Bool), R .rT1 = ys → C.Run (C.rcfg0 (.copy2 src dst ret) R) (C.rcfg1 ret (update (update (update R .rT1 []) src (ys.reverse ++ R src)) dst (ys.reverse ++ R dst))) (ys.length + 1)
  | [], R, hys => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.copy2 src dst ret) R) =
        some (C.rcfg1 ret (update R .rT1 [])) := by
      simp [rcfg0, rcfg1, wStmt, stmtL0, hys, setO1, jump1, jump0, initVar]
    have heq : update (update (update R .rT1 []) src ([].reverse ++ R src))
        dst ([].reverse ++ R dst) = update R .rT1 [] := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> by_cases h3 : r = .rT1 <;>
        simp_all
    rw [heq]; exact Run.once hstep
  | b :: ys, R, hys => by
    let R' := update (update (update R .rT1 ys) src (b :: R src)) dst (b :: R dst)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.copy2 src dst ret) R) =
        some (C.rcfg0 (.copy2 src dst ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hys, hs, hd, hsd.symm, setO1, jump0, initVar, R']
    have ih := C.run_copy2_aux src dst ret hsd hs hd ys R' (by simp [R', hs.symm, hd.symm])
    have heq : update (update (update R' .rT1 []) src (ys.reverse ++ R' src))
        dst (ys.reverse ++ R' dst) =
        update (update (update R .rT1 []) src ((b :: ys).reverse ++ R src))
          dst ((b :: ys).reverse ++ R dst) := by
      funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> by_cases h3 : r = .rT1 <;>
        simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
lemma run_copy1 (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hsd : src ≠ dst) (hs : src ≠ .rT1) (hd : dst ≠ .rT1) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.copy1 src dst ret) R) (C.rcfg1 ret (update R dst (R src ++ R dst))) (2 * (R src).length + 2) := by
  have p1 := C.run_copy1_aux src dst ret hs (R src) R rfl; rw [hT, List.append_nil] at p1; let R1 := update (update R src []) .rT1 (R src).reverse
  have p2 := C.run_copy2_aux src dst ret hsd hs hd (R src).reverse R1 (by simp [R1])
  have heq : update (update (update R1 .rT1 []) src ((R src).reverse.reverse ++ R1 src))
      dst ((R src).reverse.reverse ++ R1 dst) = update R dst (R src ++ R dst) := by
    funext r; by_cases h1 : r = src <;> by_cases h2 : r = dst <;> by_cases h3 : r = .rT1 <;>
      simp_all [R1]
  rw [heq] at p2
  exact Run.widen (Run.chain p1 p2) (by simp; omega)
lemma run_clear (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) : ∀ (xs : List Bool) (R : Reg → List Bool), R s = xs → C.Run (C.rcfg0 (.clear s ret) R) (C.rcfg1 ret (update R s [])) (xs.length + 1)
  | [], R, hxs => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.clear s ret) R) =
        some (C.rcfg1 ret (update R s [])) := by
      simp [rcfg0, rcfg1, wStmt, stmtL0, hxs, setO1, jump1, jump0, initVar]
    exact Run.once hstep
  | _ :: xs, R, hxs => by
    let R' := update R s xs
    have hstep : TM2.step C.wStmt (C.rcfg0 (.clear s ret) R) =
        some (C.rcfg0 (.clear s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hxs, setO1, jump0, initVar, R']
    have ih := C.run_clear s ret xs R' (by simp [R'])
    have heq : update R' s [] = update R s [] := by
      funext r; by_cases h : r = s <;> simp_all [R']
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
private lemma run_trim1_aux (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) : ∀ (xs : List Bool) (R : Reg → List Bool), R s = xs → C.Run (C.rcfg0 (.trim1 s ret) R) (C.rcfg0 (.trim2 s ret) (update (update R s []) .rT1 (xs.reverse ++ R .rT1))) (xs.length + 1)
  | [], R, hxs => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.trim1 s ret) R) =
        some (C.rcfg0 (.trim2 s ret) (update R s [])) := by
      simp [rcfg0, wStmt, stmtL0, hxs, setO1, jump0, initVar]
    have heq : update (update R s []) .rT1 ([].reverse ++ R .rT1) = update R s [] := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all
    rw [heq]; exact Run.once hstep
  | b :: xs, R, hxs => by
    let R' := update (update R s xs) .rT1 (b :: R .rT1)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.trim1 s ret) R) =
        some (C.rcfg0 (.trim1 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hxs, hs.symm, setO1, jump0, initVar, R']
    have ih := C.run_trim1_aux s ret hs xs R' (by simp [R', hs])
    have heq : update (update R' s []) .rT1 (xs.reverse ++ R' .rT1) =
        update (update R s []) .rT1 ((b :: xs).reverse ++ R .rT1) := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R', List.append_assoc]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
private lemma run_trim2_aux (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) : ∀ (rs : List Bool) (R : Reg → List Bool), R .rT1 = rs → R s = [] → C.Run (C.rcfg0 (.trim2 s ret) R) (C.rcfg1 ret (update (update R .rT1 []) s (dropFalse rs).reverse)) (rs.length + 2)
  | [], R, hrs, hs0 => by
    have hstep : TM2.step C.wStmt (C.rcfg0 (.trim2 s ret) R) =
        some (C.rcfg1 ret (update R .rT1 [])) := by
      simp [rcfg0, rcfg1, wStmt, stmtL0, hrs, setO1, jump1, jump0, initVar]
    have heq : update (update R .rT1 []) s (dropFalse []).reverse = update R .rT1 [] := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [dropFalse]
    rw [heq]
    exact Run.widen (Run.once hstep) (by omega)
  | false :: rs, R, hrs, hs0 => by
    let R' := update R .rT1 rs
    have hstep : TM2.step C.wStmt (C.rcfg0 (.trim2 s ret) R) =
        some (C.rcfg0 (.trim2 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hrs, setO1, jump0, initVar, R']
    have ih := C.run_trim2_aux s ret hs rs R' (by simp [R']) (by simp [R', hs, hs0])
    have heq : update (update R' .rT1 []) s (dropFalse rs).reverse =
        update (update R .rT1 []) s (dropFalse (false :: rs)).reverse := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R', dropFalse]
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hstep ih
  | true :: rs, R, hrs, hs0 => by
    let R' := update (update R .rT1 rs) s [true]
    have hstep : TM2.step C.wStmt (C.rcfg0 (.trim2 s ret) R) =
        some (C.rcfg0 (.moveRev .rT1 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hrs, hs0, hs, setO1, jump0, initVar, R']
    have hm := C.run_moveRev .rT1 s ret hs.symm rs R' (by simp [R', hs.symm])
    have heq : update (update R' .rT1 []) s (rs.reverse ++ R' s) =
        update (update R .rT1 []) s (dropFalse (true :: rs)).reverse := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R', dropFalse]
    rw [heq] at hm
    exact Run.widen (Run.next hstep hm) (by simp)
lemma run_trim1 (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.trim1 s ret) R) (C.rcfg1 ret (update R s (encodeNat (ofBitsLE (R s))))) (2 * (R s).length + 3) := by
  have p1 := C.run_trim1_aux s ret hs (R s) R rfl; rw [hT, List.append_nil] at p1; let R1 := update (update R s []) .rT1 (R s).reverse
  have p2 := C.run_trim2_aux s ret hs (R s).reverse R1 (by simp [R1]) (by simp [R1, hs])
  have heq : update (update R1 .rT1 []) s (dropFalse (R s).reverse).reverse =
      update R s (encodeNat (ofBitsLE (R s))) := by
    rw [← trimBits, trimBits_eq_encodeNat]; funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R1]
  rw [heq] at p2
  exact Run.widen (Run.chain p1 p2) (by simp; omega)
private lemma run_inc1_aux (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) : ∀ (ys : List Bool) (k : ℕ) (R : Reg → List Bool), R s = ys → R .rT1 = List.replicate k false → C.Run (C.rcfg0 (.inc1 s ret) R) (C.rcfg1 ret (update (update R .rT1 []) s (List.replicate k false ++ incBits ys))) (2 * ys.length + k + 2)
  | [], k, R, hys, hk => by
    let R' := update (update R s []) s [true]
    have hstep : TM2.step C.wStmt (C.rcfg0 (.inc1 s ret) R) =
        some (C.rcfg0 (.moveRev .rT1 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hys, setO1, jump0, initVar, R']
    have hm := C.run_moveRev .rT1 s ret hs.symm (List.replicate k false) R' (by simp [R', hs.symm, hk])
    have heq : update (update R' .rT1 []) s ((List.replicate k false).reverse ++ R' s) =
        update (update R .rT1 []) s (List.replicate k false ++ incBits []) := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R', incBits]
    rw [heq] at hm
    exact Run.widen (Run.next hstep hm) (by simp)
  | false :: ys, k, R, hys, hk => by
    let R' := update (update R s ys) s (true :: ys)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.inc1 s ret) R) =
        some (C.rcfg0 (.moveRev .rT1 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hys, setO1, jump0, initVar, R']
    have hm := C.run_moveRev .rT1 s ret hs.symm (List.replicate k false) R' (by simp [R', hs.symm, hk])
    have heq : update (update R' .rT1 []) s ((List.replicate k false).reverse ++ R' s) =
        update (update R .rT1 []) s (List.replicate k false ++ incBits (false :: ys)) := by
      funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R', incBits]
    rw [heq] at hm
    exact Run.widen (Run.next hstep hm) (by simp)
  | true :: ys, k, R, hys, hk => by
    let R' := update (update R s ys) .rT1 (false :: List.replicate k false)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.inc1 s ret) R) =
        some (C.rcfg0 (.inc1 s ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hys, hk, hs.symm, setO1, jump0, initVar, R']
    have ih := C.run_inc1_aux s ret hs ys (k + 1) R' (by simp [R', hs]) (by simp [R', List.replicate_succ])
    have hrep : List.replicate (k + 1) false ++ incBits ys =
        List.replicate k false ++ incBits (true :: ys) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have heq : update (update R' .rT1 []) s (List.replicate (k + 1) false ++ incBits ys) =
        update (update R .rT1 []) s (List.replicate k false ++ incBits (true :: ys)) := by
      rw [hrep]; funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all [R']
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
lemma run_inc1 (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.inc1 s ret) R) (C.rcfg1 ret (update R s (incBits (R s)))) (2 * (R s).length + 2) := by
  have p := C.run_inc1_aux s ret hs (R s) 0 R rfl (by simp [hT])
  have heq : update (update R .rT1 []) s (List.replicate 0 false ++ incBits (R s)) =
      update R s (incBits (R s)) := by
    funext r; by_cases h1 : r = s <;> by_cases h2 : r = .rT1 <;> simp_all
  rw [heq] at p; simpa using p
private lemma run_addLoop_aux (C : MachineCtx) (ret : L1Lbl C.kLen C.pLen) : ∀ (xs ys : List Bool) (c : Bool) (acc : List Bool) (R : Reg → List Bool), R .rA = xs → R .rB = ys → R .rT1 = acc → C.Run (C.rcfg0 (.addLoop c ret) R) (C.rcfg1 ret (update (update (update R .rT1 []) .rB []) .rA (acc.reverse ++ addBits c xs ys))) (2 * xs.length + 2 * ys.length + acc.length + 4)
  | [], [], c, acc, R, hA, hB, hT => by
    cases c
    · let R' := update (update R .rA []) .rB []
      have hstep : TM2.step C.wStmt (C.rcfg0 (.addLoop false ret) R) =
          some (C.rcfg0 (.moveRev .rT1 .rA ret) R') := by
        simp [rcfg0, wStmt, stmtL0, hA, hB, setO1, setO2, jump0, initVar, R']
      have hm := C.run_moveRev .rT1 .rA ret (by decide) acc R' (by simp [R', hT])
      have heq : update (update R' .rT1 []) .rA (acc.reverse ++ R' .rA) =
          update (update (update R .rT1 []) .rB []) .rA (acc.reverse ++ addBits false [] []) := by
        funext r; cases r <;> simp [R', addBits]
      rw [heq] at hm
      exact Run.widen (Run.next hstep hm) (by omega)
    · let R' := update (update (update R .rA []) .rB []) .rT1 (true :: acc)
      have hstep : TM2.step C.wStmt (C.rcfg0 (.addLoop true ret) R) =
          some (C.rcfg0 (.moveRev .rT1 .rA ret) R') := by
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, setO1, setO2, jump0, initVar, R']
      have hm := C.run_moveRev .rT1 .rA ret (by decide) (true :: acc) R' (by simp [R'])
      have heq : update (update R' .rT1 []) .rA ((true :: acc).reverse ++ R' .rA) =
          update (update (update R .rT1 []) .rB []) .rA (acc.reverse ++ addBits true [] []) := by
        funext r; cases r <;> simp [R', addBits]
      rw [heq] at hm
      exact Run.widen (Run.next hstep hm) (by simp)
  | a :: xs, [], c, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA xs) .rB []) .rT1 (addBit a false c :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.addLoop c ret) R) =
        some (C.rcfg0 (.addLoop (addCarry a false c) ret) R') := by
      cases hcar : addCarry a false c <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hcar, setO1, setO2, jump0, initVar, R']
    have ih := C.run_addLoop_aux ret xs [] (addCarry a false c) (addBit a false c :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((addBit a false c :: acc).reverse ++ addBits (addCarry a false c) xs []) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ addBits c (a :: xs) []) := by
      funext r; cases r <;> simp [R', addBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
  | [], b :: ys, c, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA []) .rB ys) .rT1 (addBit false b c :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.addLoop c ret) R) =
        some (C.rcfg0 (.addLoop (addCarry false b c) ret) R') := by
      cases hcar : addCarry false b c <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hcar, setO1, setO2, jump0, initVar, R']
    have ih := C.run_addLoop_aux ret [] ys (addCarry false b c) (addBit false b c :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((addBit false b c :: acc).reverse ++ addBits (addCarry false b c) [] ys) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ addBits c [] (b :: ys)) := by
      funext r; cases r <;> simp [R', addBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
  | a :: xs, b :: ys, c, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA xs) .rB ys) .rT1 (addBit a b c :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.addLoop c ret) R) =
        some (C.rcfg0 (.addLoop (addCarry a b c) ret) R') := by
      cases hcar : addCarry a b c <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hcar, setO1, setO2, jump0, initVar, R']
    have ih := C.run_addLoop_aux ret xs ys (addCarry a b c) (addBit a b c :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((addBit a b c :: acc).reverse ++ addBits (addCarry a b c) xs ys) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ addBits c (a :: xs) (b :: ys)) := by
      funext r; cases r <;> simp [R', addBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
lemma run_addLoop (C : MachineCtx) (c : Bool) (ret : L1Lbl C.kLen C.pLen) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.addLoop c ret) R) (C.rcfg1 ret (update (update R .rB []) .rA (addBits c (R .rA) (R .rB)))) (2 * (R .rA).length + 2 * (R .rB).length + 4) := by
  have p := C.run_addLoop_aux ret (R .rA) (R .rB) c [] R rfl rfl hT
  have heq : update (update (update R .rT1 []) .rB []) .rA ([].reverse ++ addBits c (R .rA) (R .rB)) =
      update (update R .rB []) .rA (addBits c (R .rA) (R .rB)) := by
    funext r; cases r <;> simp [hT]
  rw [heq] at p; simpa using p
private lemma run_subLoop_aux (C : MachineCtx) (ret : L1Lbl C.kLen C.pLen) : ∀ (xs ys : List Bool) (br : Bool) (acc : List Bool) (R : Reg → List Bool), R .rA = xs → R .rB = ys → R .rT1 = acc → C.Run (C.rcfg0 (.subLoop br ret) R) (C.rcfg1 ret (update (update (update R .rT1 []) .rB []) .rA (acc.reverse ++ subBits br xs ys))) (2 * xs.length + 2 * ys.length + acc.length + 3)
  | [], [], br, acc, R, hA, hB, hT => by
    let R' := update (update R .rA []) .rB []
    have hstep : TM2.step C.wStmt (C.rcfg0 (.subLoop br ret) R) =
        some (C.rcfg0 (.moveRev .rT1 .rA ret) R') := by
      simp [rcfg0, wStmt, stmtL0, hA, hB, setO1, setO2, jump0, initVar, R']
    have hm := C.run_moveRev .rT1 .rA ret (by decide) acc R' (by simp [R', hT])
    have heq : update (update R' .rT1 []) .rA (acc.reverse ++ R' .rA) =
        update (update (update R .rT1 []) .rB []) .rA (acc.reverse ++ subBits br [] []) := by
      funext r; cases r <;> simp [R', subBits]
    rw [heq] at hm
    exact Run.widen (Run.next hstep hm) (by simp)
  | a :: xs, [], br, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA xs) .rB []) .rT1 (subBit a false br :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.subLoop br ret) R) =
        some (C.rcfg0 (.subLoop (subBorrow a false br) ret) R') := by
      cases hbr : subBorrow a false br <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hbr, setO1, setO2, jump0, initVar, R']
    have ih := C.run_subLoop_aux ret xs [] (subBorrow a false br) (subBit a false br :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((subBit a false br :: acc).reverse ++ subBits (subBorrow a false br) xs []) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ subBits br (a :: xs) []) := by
      funext r; cases r <;> simp [R', subBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
  | [], b :: ys, br, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA []) .rB ys) .rT1 (subBit false b br :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.subLoop br ret) R) =
        some (C.rcfg0 (.subLoop (subBorrow false b br) ret) R') := by
      cases hbr : subBorrow false b br <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hbr, setO1, setO2, jump0, initVar, R']
    have ih := C.run_subLoop_aux ret [] ys (subBorrow false b br) (subBit false b br :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((subBit false b br :: acc).reverse ++ subBits (subBorrow false b br) [] ys) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ subBits br [] (b :: ys)) := by
      funext r; cases r <;> simp [R', subBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
  | a :: xs, b :: ys, br, acc, R, hA, hB, hT => by
    let R' := update (update (update R .rA xs) .rB ys) .rT1 (subBit a b br :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg0 (.subLoop br ret) R) =
        some (C.rcfg0 (.subLoop (subBorrow a b br) ret) R') := by
      cases hbr : subBorrow a b br <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hT, hbr, setO1, setO2, jump0, initVar, R']
    have ih := C.run_subLoop_aux ret xs ys (subBorrow a b br) (subBit a b br :: acc) R' (by simp [R']) (by simp [R']) (by simp [R'])
    have heq : update (update (update R' .rT1 []) .rB []) .rA
        ((subBit a b br :: acc).reverse ++ subBits (subBorrow a b br) xs ys) =
        update (update (update R .rT1 []) .rB []) .rA
          (acc.reverse ++ subBits br (a :: xs) (b :: ys)) := by
      funext r; cases r <;> simp [R', subBits, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hstep ih) (by simp; omega)
lemma run_subLoop (C : MachineCtx) (br : Bool) (ret : L1Lbl C.kLen C.pLen) (R : Reg → List Bool) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.subLoop br ret) R) (C.rcfg1 ret (update (update R .rB []) .rA (subBits br (R .rA) (R .rB)))) (2 * (R .rA).length + 2 * (R .rB).length + 3) := by
  have p := C.run_subLoop_aux ret (R .rA) (R .rB) br [] R rfl rfl hT
  have heq : update (update (update R .rT1 []) .rB []) .rA ([].reverse ++ subBits br (R .rA) (R .rB)) =
      update (update R .rB []) .rA (subBits br (R .rA) (R .rB)) := by
    funext r; cases r <;> simp [hT]
  rw [heq] at p; simpa using p
lemma run_leLoop (C : MachineCtx) (retT retF : L1Lbl C.kLen C.pLen) : ∀ (xs ys : List Bool) (tie : Bool) (R : Reg → List Bool), R .rA = xs → R .rB = ys → C.Run (C.rcfg0 (.leLoop tie retT retF) R) (C.rcfg1 (if leBits tie xs ys then retT else retF) (update (update R .rA []) .rB [])) (xs.length + ys.length + 1)
  | [], [], tie, R, hA, hB => by
    cases tie
    · have hstep : TM2.step C.wStmt (C.rcfg0 (.leLoop false retT retF) R) =
          some (C.rcfg1 retF (update (update R .rA []) .rB [])) := by
        simp [rcfg0, rcfg1, wStmt, stmtL0, hA, hB, setO1, setO2, jump1, jump0, initVar]
      simpa [leBits] using Run.once hstep
    · have hstep : TM2.step C.wStmt (C.rcfg0 (.leLoop true retT retF) R) =
          some (C.rcfg1 retT (update (update R .rA []) .rB [])) := by
        simp [rcfg0, rcfg1, wStmt, stmtL0, hA, hB, setO1, setO2, jump1, jump0, initVar]
      simpa [leBits] using Run.once hstep
  | a :: xs, [], tie, R, hA, hB => by
    let R' := update (update R .rA xs) .rB []
    have hstep : TM2.step C.wStmt (C.rcfg0 (.leLoop tie retT retF) R) =
        some (C.rcfg0 (.leLoop (leStep tie a false) retT retF) R') := by
      cases hs : leStep tie a false <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hs, setO1, setO2, jump0, initVar, R']
    have ih := C.run_leLoop retT retF xs [] (leStep tie a false) R' (by simp [R']) (by simp [R'])
    have heq : update (update R' .rA []) .rB [] = update (update R .rA []) .rB [] := by
      funext r; cases r <;> simp [R']
    rw [heq] at ih; simpa only [leBits, List.length_cons, List.length_nil] using Run.next hstep ih
  | [], b :: ys, tie, R, hA, hB => by
    let R' := update (update R .rA []) .rB ys
    have hstep : TM2.step C.wStmt (C.rcfg0 (.leLoop tie retT retF) R) =
        some (C.rcfg0 (.leLoop (leStep tie false b) retT retF) R') := by
      cases hs : leStep tie false b <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hs, setO1, setO2, jump0, initVar, R']
    have ih := C.run_leLoop retT retF [] ys (leStep tie false b) R' (by simp [R']) (by simp [R'])
    have heq : update (update R' .rA []) .rB [] = update (update R .rA []) .rB [] := by
      funext r; cases r <;> simp [R']
    rw [heq] at ih
    exact Run.widen (by simpa only [leBits] using Run.next hstep ih) (by simp)
  | a :: xs, b :: ys, tie, R, hA, hB => by
    let R' := update (update R .rA xs) .rB ys
    have hstep : TM2.step C.wStmt (C.rcfg0 (.leLoop tie retT retF) R) =
        some (C.rcfg0 (.leLoop (leStep tie a b) retT retF) R') := by
      cases hs : leStep tie a b <;>
        simp [rcfg0, wStmt, stmtL0, hA, hB, hs, setO1, setO2, jump0, initVar, R']
    have ih := C.run_leLoop retT retF xs ys (leStep tie a b) R' (by simp [R']) (by simp [R'])
    have heq : update (update R' .rA []) .rB [] = update (update R .rA []) .rB [] := by
      funext r; cases r <;> simp [R']
    rw [heq] at ih
    exact Run.widen (by simpa only [leBits] using Run.next hstep ih) (by simp; omega)
private lemma run_mulStep (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) (B : ℕ) : ∀ (rs ys acc : List Bool) (R : Reg → List Bool), max acc.length ys.length + 2 * rs.length ≤ B → R .rM1 = rs → R .rM2 = ys → R .rA = acc → R .rB = [] → R .rT1 = [] → C.Run (C.rcfg1 (.mulStep ret) R) (C.rcfg2 ret (update (update (update R .rM1 []) .rM2 []) .rA (mulFold ys rs acc))) ((rs.length + 1) * (6 * B + 12))
  | [], ys, acc, R, hBnd, hM1, hM2, hA, _, _ => by
    let R' := update R .rM1 []
    have hstep : TM2.step C.wStmt (C.rcfg1 (.mulStep ret) R) =
        some (C.rcfg0 (.clear .rM2 (.l2 ret)) R') := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hM1, setO1, jump0, initVar, R']
    have hcl := C.run_clear .rM2 (.l2 ret) ys R' (by simp [R', hM2])
    have heq : update R' .rM2 [] =
        update (update (update R .rM1 []) .rM2 []) .rA (mulFold ys [] acc) := by
      funext r; cases r <;> simp [R', mulFold, hA]
    rw [heq] at hcl
    refine Run.widen (Run.next hstep hcl) ?_
    simp only [List.length_nil, zero_add, one_mul, mul_zero, add_zero] at hBnd ⊢; omega
  | false :: rs, ys, acc, R, hBnd, hM1, hM2, hA, hB, hT => by
    let R' := update (update R .rM1 rs) .rA (false :: acc)
    have hstep : TM2.step C.wStmt (C.rcfg1 (.mulStep ret) R) =
        some (C.rcfg1 (.mulStep ret) R') := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hM1, hA, setO1, jump1, jump0, initVar, R']
    have hBnd' : max (false :: acc).length ys.length + 2 * rs.length ≤ B := by
      simp only [List.length_cons] at hBnd ⊢; omega
    have ih := C.run_mulStep ret B rs ys (false :: acc) R' hBnd' (by simp [R']) (by simp [R', hM2]) (by simp [R']) (by simp [R', hB]) (by simp [R', hT])
    have heq : update (update (update R' .rM1 []) .rM2 []) .rA (mulFold ys rs (false :: acc)) =
        update (update (update R .rM1 []) .rM2 []) .rA (mulFold ys (false :: rs) acc) := by
      funext r; cases r <;> simp [R', mulFold]
    rw [heq] at ih
    refine Run.widen (Run.next hstep ih) ?_
    simp only [List.length_cons, Nat.add_mul, one_mul]; omega
  | true :: rs, ys, acc, R, hBnd, hM1, hM2, hA, hB, hT => by
    let R1 := update (update R .rM1 rs) .rA (false :: acc)
    have hs1 : TM2.step C.wStmt (C.rcfg1 (.mulStep ret) R) =
        some (C.rcfg0 (.copy1 .rM2 .rB (.mulDoAdd ret)) R1) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hM1, hA, setO1, jump0, initVar, R1]
    have hcp := C.run_copy1 .rM2 .rB (.mulDoAdd ret) (by decide) (by decide) (by decide) R1 (by simp [R1, hT])
    let R2 := update R1 .rB (R1 .rM2 ++ R1 .rB)
    have hs2 : TM2.step C.wStmt (C.rcfg1 (.mulDoAdd ret) R2) =
        some (C.rcfg0 (.addLoop false (.mulStep ret)) R2) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have had := C.run_addLoop false (.mulStep ret) R2 (by simp [R2, R1, hT])
    let R3 := update (update R2 .rB []) .rA (addBits false (R2 .rA) (R2 .rB))
    have hR2A : R2 .rA = false :: acc := by simp [R2, R1]
    have hR2B : R2 .rB = ys := by simp [R2, R1, hM2, hB]
    have hadd_len := addBits_length_le false (false :: acc) ys
    have hBnd' : max (addBits false (false :: acc) ys).length ys.length + 2 * rs.length ≤ B := by
      simp only [List.length_cons] at hBnd hadd_len ⊢; omega
    have ih := C.run_mulStep ret B rs ys (addBits false (false :: acc) ys) R3 hBnd' (by simp [R3, R2, R1]) (by simp [R3, R2, R1, hM2]) (by simp [R3, hR2A, hR2B]) (by simp [R3]) (by simp [R3, R2, R1, hT])
    have heq : update (update (update R3 .rM1 []) .rM2 []) .rA
        (mulFold ys rs (addBits false (false :: acc) ys)) =
        update (update (update R .rM1 []) .rM2 []) .rA (mulFold ys (true :: rs) acc) := by
      funext r; cases r <;> simp [R3, R2, R1, mulFold, hM2, hB]
    rw [heq] at ih; have htot := Run.chain (Run.next hs1 hcp) (Run.chain (Run.next hs2 had) ih)
    refine Run.widen htot ?_
    have hM2' : (R1 .rM2).length = ys.length := by simp [R1, hM2]
    rw [hM2', hR2A, hR2B]; simp only [List.length_cons, Nat.add_mul, one_mul] at hBnd ⊢; omega
lemma run_mulStart (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) (R : Reg → List Bool) (hT : R .rT1 = []) (hM1 : R .rM1 = []) (hM2 : R .rM2 = []) : let prod := mulFold (R .rB) (R .rA).reverse []
    C.Run (C.rcfg1 (.mulStart ret) R)
      (C.rcfg2 ret (update (update R .rB []) .rA prod))
      (((R .rA).length + 2) * (12 * ((R .rA).length + (R .rB).length) + 20)) := by
  intro prod
  have hs1 : TM2.step C.wStmt (C.rcfg1 (.mulStart ret) R) =
      some (C.rcfg0 (.moveRev .rA .rM1 (.mulAfterA ret)) R) := by
    simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
  have hm1 := C.run_moveRev .rA .rM1 (.mulAfterA ret) (by decide) (R .rA) R rfl
  let R1 := update (update R .rA []) .rM1 ((R .rA).reverse ++ R .rM1)
  have hs2 : TM2.step C.wStmt (C.rcfg1 (.mulAfterA ret) R1) =
      some (C.rcfg0 (.move1 .rB .rM2 (.mulStep ret)) R1) := by
    simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
  have hm2 := C.run_move1 .rB .rM2 (.mulStep ret) (by decide) (by decide) (by decide) R1 (by simp [R1, hT])
  let R2 := update (update R1 .rB []) .rM2 (R1 .rB ++ R1 .rM2); let B := 2 * (R .rA).length + (R .rB).length
  have hBnd : max ([] : List Bool).length (R .rB).length + 2 * (R .rA).reverse.length ≤ B := by
    simp [B]; omega
  have hms := C.run_mulStep ret B (R .rA).reverse (R .rB) [] R2 hBnd (by simp [R2, R1, hM1]) (by simp [R2, R1, hM2]) (by simp [R2, R1]) (by simp [R2]) (by simp [R2, R1, hT])
  have heq : update (update (update R2 .rM1 []) .rM2 []) .rA prod =
      update (update R .rB []) .rA prod := by
    funext r; cases r <;> simp [R2, R1, hM1, hM2]
  rw [heq] at hms; have htot := Run.chain (Run.next hs1 hm1) (Run.chain (Run.next hs2 hm2) hms)
  refine Run.widen htot ?_
  have hRB : (R1 .rB).length = (R .rB).length := by simp [R1]
  rw [hRB]; simp only [List.length_reverse, B]
  nlinarith
lemma run_move0 (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hsd : src ≠ dst) (hs : src ≠ .rT1) (hd : dst ≠ .rT1) (xs : List Bool) (R : Reg → List Bool) (hsrc : R src = xs) (hdst : R dst = []) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.move1 src dst ret) R) (C.rcfg1 ret (update (update R src []) dst xs)) (2 * xs.length + 2) := by
  have h := C.run_move1 src dst ret hsd hs hd R hT; simpa only [hsrc, hdst, List.append_nil] using h
lemma run_copy0 (C : MachineCtx) (src dst : Reg) (ret : L1Lbl C.kLen C.pLen) (hsd : src ≠ dst) (hs : src ≠ .rT1) (hd : dst ≠ .rT1) (xs : List Bool) (R : Reg → List Bool) (hsrc : R src = xs) (hdst : R dst = []) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.copy1 src dst ret) R) (C.rcfg1 ret (update R dst xs)) (2 * xs.length + 2) := by
  have h := C.run_copy1 src dst ret hsd hs hd R hT; simpa only [hsrc, hdst, List.append_nil] using h
lemma run_trim0 (C : MachineCtx) (s : Reg) (ret : L1Lbl C.kLen C.pLen) (hs : s ≠ .rT1) (xs : List Bool) (R : Reg → List Bool) (hxs : R s = xs) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.trim1 s ret) R) (C.rcfg1 ret (update R s (encodeNat (ofBitsLE xs)))) (2 * xs.length + 3) := by
  have h := C.run_trim1 s ret hs R hT; simpa only [hxs] using h
lemma run_add0 (C : MachineCtx) (c : Bool) (ret : L1Lbl C.kLen C.pLen) (xs ys : List Bool) (R : Reg → List Bool) (hA : R .rA = xs) (hB : R .rB = ys) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.addLoop c ret) R) (C.rcfg1 ret (update (update R .rB []) .rA (addBits c xs ys))) (2 * xs.length + 2 * ys.length + 4) := by
  have h := C.run_addLoop c ret R hT; simpa only [hA, hB] using h
lemma run_sub0 (C : MachineCtx) (br : Bool) (ret : L1Lbl C.kLen C.pLen) (xs ys : List Bool) (R : Reg → List Bool) (hA : R .rA = xs) (hB : R .rB = ys) (hT : R .rT1 = []) : C.Run (C.rcfg0 (.subLoop br ret) R) (C.rcfg1 ret (update (update R .rB []) .rA (subBits br xs ys))) (2 * xs.length + 2 * ys.length + 3) := by
  have h := C.run_subLoop br ret R hT; simpa only [hA, hB] using h
lemma run_mul0 (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) (xs ys : List Bool) (R : Reg → List Bool) (hA : R .rA = xs) (hB : R .rB = ys) (hT : R .rT1 = []) (hM1 : R .rM1 = []) (hM2 : R .rM2 = []) : C.Run (C.rcfg1 (.mulStart ret) R) (C.rcfg2 ret (update (update R .rB []) .rA (mulFold ys xs.reverse []))) ((xs.length + 2) * (12 * (xs.length + ys.length) + 20)) := by
  have h := C.run_mulStart ret R hT hM1 hM2; simpa only [hA, hB] using h
private lemma run_unpairPack (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) : ∀ (n : ℕ) (xs acc : List Bool) (R : Reg → List Bool), xs.length ≤ n → R .rA = xs → R .rM1 = acc → C.Run (C.rcfg1 (.unpairStart ret) R) (C.rcfg1 (.unpairSqrt ret) (update (update R .rA []) .rM1 (packPairs xs acc))) (n + 2)
  | _, [], acc, R, _, hA, hM1 => by
    have hs : TM2.step C.wStmt (C.rcfg1 (.unpairStart ret) R) =
        some (C.rcfg1 (.unpairSqrt ret) (update R .rA [])) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hA, setO1, jump1, jump0, initVar]
    have heq : update (update R .rA []) .rM1 (packPairs [] acc) = update R .rA [] := by
      funext r; cases r <;> simp [packPairs, hM1]
    rw [heq]
    exact Run.widen (Run.once hs) (by omega)
  | 0, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | n + 1, [b₀], acc, R, _, hA, hM1 => by
    let R1 := update (update R .rA []) .rM1 (b₀ :: false :: acc)
    have hs1 : TM2.step C.wStmt (C.rcfg1 (.unpairStart ret) R) =
        some (C.rcfg1 (.unpairStart ret) R1) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hA, hM1, setO1, setO2, jump1, jump0, initVar, R1]
    have hs2 : TM2.step C.wStmt (C.rcfg1 (.unpairStart ret) R1) =
        some (C.rcfg1 (.unpairSqrt ret) (update R1 .rA [])) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, setO1, jump1, jump0, initVar, R1]
    have heq : update R1 .rA [] = update (update R .rA []) .rM1 (packPairs [b₀] acc) := by
      funext r; cases r <;> simp [R1, packPairs]
    rw [heq] at hs2
    exact Run.widen (Run.next hs1 (Run.once hs2)) (by omega)
  | n + 1, b₀ :: b₁ :: rest, acc, R, hlen, hA, hM1 => by
    let R1 := update (update R .rA rest) .rM1 (b₀ :: b₁ :: acc)
    have hs1 : TM2.step C.wStmt (C.rcfg1 (.unpairStart ret) R) =
        some (C.rcfg1 (.unpairStart ret) R1) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hA, hM1, setO1, setO2, jump1, jump0, initVar, R1]
    have ih := C.run_unpairPack ret n rest (b₀ :: b₁ :: acc) R1 (by simp at hlen; omega) (by simp [R1]) (by simp [R1])
    have heq : update (update R1 .rA []) .rM1 (packPairs rest (b₀ :: b₁ :: acc)) =
        update (update R .rA []) .rM1 (packPairs (b₀ :: b₁ :: rest) acc) := by
      funext r; cases r <;> simp [R1, packPairs]
    rw [heq] at ih
    exact Run.widen (Run.next hs1 ih) (by omega)
private lemma run_unpairSqrt (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) (B : ℕ) : ∀ (ps : List Bool), EvenLen ps → ∀ (s r : List Bool) (R : Reg → List Bool), max r.length s.length + ps.length ≤ B → R .rM1 = ps → R .rM2 = s → R .rM3 = r → R .rA = [] → R .rB = [] → R .rT1 = [] → let res := sqrtLoop ps s r
        C.Run (C.rcfg1 (.unpairSqrt ret) R)
          (C.rcfg1 (.unpairFin1 ret) (update (update (update (update R .rM1 []) .rM2 res.1) .rM3 res.2) .rA res.1))
          ((ps.length + 1) * (16 * B + 50))
  | [], _, s, r, R, hB, hM1, hM2, hM3, hA, _, hT => by
    let R1 := update R .rM1 []
    have hs1 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrt ret) R) =
        some (C.rcfg0 (.copy1 .rM2 .rA (.unpairFin1 ret)) R1) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hM1, setO1, jump0, initVar, R1]
    have hcp := C.run_copy0 .rM2 .rA (.unpairFin1 ret) (by decide) (by decide) (by decide) s R1 (by simp [R1, hM2]) (by simp [R1, hA]) (by simp [R1, hT])
    have heq : update R1 .rA s =
        update (update (update (update R .rM1 []) .rM2 (sqrtLoop [] s r).1) .rM3 (sqrtLoop [] s r).2) .rA (sqrtLoop [] s r).1 := by
      funext k; cases k <;> simp [R1, sqrtLoop, hM2, hM3]
    rw [heq] at hcp
    refine Run.widen (Run.next hs1 hcp) ?_
    simp only [List.length_nil, add_zero, zero_add, one_mul] at hB ⊢; omega
  | [_], hps, _, _, _, _, _, _, _, _, _, _ => by cases hps
  | b₀ :: b₁ :: ps, hps, s, r, R, hB, hM1, hM2, hM3, hA, hRB, hT => by
    let r1 := b₀ :: b₁ :: r; let cand := true :: false :: s; let R1 := update (update R .rM1 ps) .rM3 r1
    have hs1 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrt ret) R) =
        some (C.rcfg0 (.copy1 .rM2 .rA (.unpairSqrtCmp1 ret)) R1) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, hM1, hM3, setO1, setO2, jump0, initVar, R1, r1]
    have hcp1 := C.run_copy0 .rM2 .rA (.unpairSqrtCmp1 ret) (by decide) (by decide) (by decide) s R1 (by simp [R1, hM2]) (by simp [R1, hA]) (by simp [R1, hT])
    let R2 := update R1 .rA s; let R3 := update R2 .rA cand
    have hs2 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtCmp1 ret) R2) =
        some (C.rcfg0 (.copy1 .rM3 .rB (.unpairSqrtCmp2 ret)) R3) := by
      have he : update (update R2 .rA (false :: R2 .rA)) .rA (true :: false :: R2 .rA) = R3 := by
        funext k; cases k <;> simp [R3, R2, cand]
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar, he]
    have hcp2 := C.run_copy0 .rM3 .rB (.unpairSqrtCmp2 ret) (by decide) (by decide) (by decide) r1 R3 (by simp [R3, R2, R1]) (by simp [R3, R2, R1, hRB]) (by simp [R3, R2, R1, hT])
    let R4 := update R3 .rB r1
    have hs3 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtCmp2 ret) R4) =
        some (C.rcfg0 (.leLoop true (.unpairSqrtSub1 ret) (.unpairSqrtNoSub ret)) R4) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hle := C.run_leLoop (.unpairSqrtSub1 ret) (.unpairSqrtNoSub ret) cand r1 true R4 (by simp [R4, R3]) (by simp [R4])
    let R5 := update (update R4 .rA []) .rB []; have hpre := Run.chain (Run.next hs1 hcp1) (Run.chain (Run.next hs2 hcp2) (Run.next hs3 hle)); dsimp only [sqrtLoop]
    by_cases hcmp : leBits true cand r1 = true
    · rw [if_pos hcmp] at hpre ⊢
      let df := subBits false r1 cand
      have hs4 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtSub1 ret) R5) =
          some (C.rcfg0 (.move1 .rM3 .rA (.unpairSqrtSub2 ret)) R5) := by
        simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
      have hmv1 := C.run_move0 .rM3 .rA (.unpairSqrtSub2 ret) (by decide) (by decide) (by decide) r1 R5 (by simp [R5, R4, R3, R2, R1]) (by simp [R5]) (by simp [R5, R4, R3, R2, R1, hT])
      let R6 := update (update R5 .rM3 []) .rA r1
      have hs5 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtSub2 ret) R6) =
          some (C.rcfg0 (.copy1 .rM2 .rB (.unpairSqrtSub3 ret)) R6) := by
        simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
      have hcp3 := C.run_copy0 .rM2 .rB (.unpairSqrtSub3 ret) (by decide) (by decide) (by decide) s R6 (by simp [R6, R5, R4, R3, R2, R1, hM2]) (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, hT])
      let R7 := update R6 .rB s; let R8 := update R7 .rB cand
      have hs6 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtSub3 ret) R7) =
          some (C.rcfg0 (.subLoop false (.unpairSqrtSub4 ret)) R8) := by
        have he : update (update R7 .rB (false :: R7 .rB)) .rB (true :: false :: R7 .rB) = R8 := by
          funext k; cases k <;> simp [R8, R7, cand]
        simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar, he]
      have hsb := C.run_sub0 false (.unpairSqrtSub4 ret) r1 cand R8 (by simp [R8, R7, R6]) (by simp [R8]) (by simp [R8, R7, R6, R5, R4, R3, R2, R1, hT])
      let R9 := update (update R8 .rB []) .rA df; let R10 := update R9 .rM2 (true :: s)
      have hs7 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtSub4 ret) R9) =
          some (C.rcfg0 (.move1 .rA .rM3 (.unpairSqrt ret)) R10) := by
        have he : update R9 .rM2 (true :: R9 .rM2) = R10 := by
          funext k; cases k <;> simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hM2]
        simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar, he]
      have hmv2 := C.run_move0 .rA .rM3 (.unpairSqrt ret) (by decide) (by decide) (by decide) df R10 (by simp [R10, R9]) (by simp [R10, R9, R8, R7, R6]) (by simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
      let R11 := update (update R10 .rA []) .rM3 df; have hslen : df.length ≤ max r1.length cand.length := subBits_length_le false r1 cand
      have hB' : max df.length (true :: s).length + ps.length ≤ B := by
        simp only [r1, cand, List.length_cons] at hB hslen ⊢; omega
      have ih := C.run_unpairSqrt ret B ps hps (true :: s) df R11 hB' (by simp [R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1]) (by simp [R11, R10]) (by simp [R11]) (by simp [R11]) (by simp [R11, R10, R9]) (by simp [R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
      have heq : update (update (update (update R11 .rM1 []) .rM2 (sqrtLoop ps (true :: s) df).1) .rM3 (sqrtLoop ps (true :: s) df).2)
          .rA (sqrtLoop ps (true :: s) df).1 =
          update (update (update (update R .rM1 []) .rM2 (sqrtLoop ps (true :: s) df).1) .rM3 (sqrtLoop ps (true :: s) df).2)
            .rA (sqrtLoop ps (true :: s) df).1 := by
        funext k; cases k <;> simp [R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hRB]
      dsimp only at ih; rw [heq] at ih; have hmid := Run.chain (Run.next hs4 hmv1) (Run.chain (Run.next hs5 hcp3) (Run.chain (Run.next hs6 hsb) (Run.next hs7 hmv2)))
      refine Run.widen (Run.chain hpre (Run.chain hmid ih)) ?_
      simp only [r1, cand, List.length_cons, Nat.add_mul, one_mul] at hB hslen ⊢; omega
    · rw [if_neg hcmp] at hpre ⊢
      let R6 := update R5 .rM2 (false :: s)
      have hs4 : TM2.step C.wStmt (C.rcfg1 (.unpairSqrtNoSub ret) R5) =
          some (C.rcfg1 (.unpairSqrt ret) R6) := by
        have he : update R5 .rM2 (false :: R5 .rM2) = R6 := by
          funext k; cases k <;> simp [R6, R5, R4, R3, R2, R1, hM2]
        simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump1, jump0, initVar, he]
      have hB' : max r1.length (false :: s).length + ps.length ≤ B := by
        simp only [r1, List.length_cons] at hB ⊢; omega
      have ih := C.run_unpairSqrt ret B ps hps (false :: s) r1 R6 hB' (by simp [R6, R5, R4, R3, R2, R1]) (by simp [R6]) (by simp [R6, R5, R4, R3, R2, R1]) (by simp [R6, R5]) (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, hT])
      have heq : update (update (update (update R6 .rM1 []) .rM2 (sqrtLoop ps (false :: s) r1).1) .rM3 (sqrtLoop ps (false :: s) r1).2) .rA (sqrtLoop ps (false :: s) r1).1 =
          update (update (update (update R .rM1 []) .rM2 (sqrtLoop ps (false :: s) r1).1) .rM3 (sqrtLoop ps (false :: s) r1).2) .rA (sqrtLoop ps (false :: s) r1).1 := by
        funext k; cases k <;> simp [R6, R5, R4, R3, R2, R1, hRB]
      dsimp only at ih; rw [heq] at ih
      refine Run.widen (Run.chain hpre (Run.next hs4 ih)) ?_
      simp only [cand, r1, List.length_cons, Nat.add_mul, one_mul] at hB ⊢; omega
private lemma unpair_bound_ge (L p s r d : ℕ) (hp : p ≤ L + 1) (hs : s ≤ p) (hr : r ≤ p) (hd : d ≤ p) : L + 2 + ((p + 1) * (16 * (L + 1) + 50) + (2 * r + 2 + 1 + (s + r + 1 + 1))) + (2 * r + 2 + 1 + (2 * s + 2 + 1 + (2 * r + 2 * s + 3 + 1 + (2 * d + 2 + 1 + (2 * s + 2 + 1 + (2 * s + 3 + 1 + (2 * d + 3 + 1))))))) ≤ 30 * (L + 5) ^ 2 := by
  nlinarith
private lemma unpair_bound_lt (L p s r : ℕ) (hp : p ≤ L + 1) (hs : s ≤ p) (hr : r ≤ p) : L + 2 + ((p + 1) * (16 * (L + 1) + 50) + (2 * r + 2 + 1 + (s + r + 1 + 1))) + (2 * r + 2 + 1 + (2 * s + 2 + 1 + (2 * r + 3 + 1 + (2 * s + 3 + 1)))) ≤ 30 * (L + 5) ^ 2 := by
  nlinarith
lemma run_unpairStart (C : MachineCtx) (ret : L2Lbl C.kLen C.pLen) (R : Reg → List Bool) (hB : R .rB = []) (hT : R .rT1 = []) (hM1 : R .rM1 = []) (hM2 : R .rM2 = []) (hM3 : R .rM3 = []) : let n := ofBitsLE (R .rA)
    C.Run (C.rcfg1 (.unpairStart ret) R)
      (C.rcfg2 ret (update (update R .rA (encodeNat n.unpair.1)) .rB (encodeNat n.unpair.2)))
      (30 * ((R .rA).length + 5) ^ 2) := by
  intro n
  let xs := R .rA; let ps := packPairs xs []; have hpack := C.run_unpairPack ret xs.length xs [] R le_rfl rfl hM1; let R1 := update (update R .rA []) .rM1 ps; have hps_even : EvenLen ps := packPairs_even xs [] trivial
  have hps_len : ps.length ≤ xs.length + 1 := by
    have := packPairs_length_le xs []; simpa using this
  let B := xs.length + 1
  have hBnd : max ([] : List Bool).length ([] : List Bool).length + ps.length ≤ B := by
    simpa [B] using hps_len
  have hsq := C.run_unpairSqrt ret B ps hps_even [] [] R1 hBnd (by simp [R1]) (by simp [R1, hM2]) (by simp [R1, hM3]) (by simp [R1]) (by simp [R1, hB]) (by simp [R1, hT])
  let sBits := (sqrtLoop ps [] []).1; let rBits := (sqrtLoop ps [] []).2
  obtain ⟨hs_val, hr_val, hs_len, hr_len⟩ := sqrtLoop_spec ps hps_even 0 [] [] rfl rfl
  rw [pairsVal_packPairs xs] at hs_val hr_val
  change ofBitsLE sBits = n.sqrt at hs_val
  change ofBitsLE rBits = n - n.sqrt * n.sqrt at hr_val
  change sBits.length ≤ ([] : List Bool).length + ps.length at hs_len
  change rBits.length ≤ max ([] : List Bool).length ([] : List Bool).length + ps.length at hr_len
  let R2 := update (update (update (update R1 .rM1 []) .rM2 sBits) .rM3 rBits) .rA sBits
  have hf1 : TM2.step C.wStmt (C.rcfg1 (.unpairFin1 ret) R2) =
      some (C.rcfg0 (.copy1 .rM3 .rB (.unpairFin2 ret)) R2) := by
    simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
  have hcp := C.run_copy0 .rM3 .rB (.unpairFin2 ret) (by decide) (by decide) (by decide) rBits R2 (by simp [R2]) (by simp [R2, R1, hB]) (by simp [R2, R1, hT])
  let R3 := update R2 .rB rBits
  have hf2 : TM2.step C.wStmt (C.rcfg1 (.unpairFin2 ret) R3) =
      some (C.rcfg0 (.leLoop true (.unpairFinGe1 ret) (.unpairFinLt1 ret)) R3) := by
    simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
  have hle := C.run_leLoop (.unpairFinGe1 ret) (.unpairFinLt1 ret) sBits rBits true R3 (by simp [R3, R2]) (by simp [R3])
  let R4 := update (update R3 .rA []) .rB []; have hpre := Run.chain hpack (Run.chain hsq (Run.chain (Run.next hf1 hcp) (Run.next hf2 hle)))
  by_cases hcmp : n.sqrt ≤ n - n.sqrt * n.sqrt
  · have hleB : leBits true sBits rBits = true := by
      rw [leBits_true, hs_val, hr_val]; exact decide_eq_true hcmp
    rw [if_pos hleB] at hpre
    have hunp : n.unpair = (n.sqrt, n - n.sqrt * n.sqrt - n.sqrt) := by
      unfold Nat.unpair; dsimp only; rw [if_neg (by omega)]
    let df := subBits false rBits sBits
    have hg1 : TM2.step C.wStmt (C.rcfg1 (.unpairFinGe1 ret) R4) =
        some (C.rcfg0 (.move1 .rM3 .rA (.unpairFinGe2 ret)) R4) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hm1 := C.run_move0 .rM3 .rA (.unpairFinGe2 ret) (by decide) (by decide) (by decide) rBits R4 (by simp [R4, R3, R2]) (by simp [R4]) (by simp [R4, R3, R2, R1, hT])
    let R5 := update (update R4 .rM3 []) .rA rBits
    have hg2 : TM2.step C.wStmt (C.rcfg1 (.unpairFinGe2 ret) R5) =
        some (C.rcfg0 (.copy1 .rM2 .rB (.unpairFinGe3 ret)) R5) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hcp2 := C.run_copy0 .rM2 .rB (.unpairFinGe3 ret) (by decide) (by decide) (by decide) sBits R5 (by simp [R5, R4, R3, R2]) (by simp [R5, R4]) (by simp [R5, R4, R3, R2, R1, hT])
    let R6 := update R5 .rB sBits
    have hg3 : TM2.step C.wStmt (C.rcfg1 (.unpairFinGe3 ret) R6) =
        some (C.rcfg0 (.subLoop false (.unpairFinGe4 ret)) R6) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hsb := C.run_sub0 false (.unpairFinGe4 ret) rBits sBits R6 (by simp [R6, R5]) (by simp [R6]) (by simp [R6, R5, R4, R3, R2, R1, hT])
    let R7 := update (update R6 .rB []) .rA df
    have hg4 : TM2.step C.wStmt (C.rcfg1 (.unpairFinGe4 ret) R7) =
        some (C.rcfg0 (.move1 .rA .rB (.unpairFinGe5 ret)) R7) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hm2 := C.run_move0 .rA .rB (.unpairFinGe5 ret) (by decide) (by decide) (by decide) df R7 (by simp [R7]) (by simp [R7]) (by simp [R7, R6, R5, R4, R3, R2, R1, hT])
    let R8 := update (update R7 .rA []) .rB df
    have hg5 : TM2.step C.wStmt (C.rcfg1 (.unpairFinGe5 ret) R8) =
        some (C.rcfg0 (.move1 .rM2 .rA (.unpairFinTrimA ret)) R8) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hm3 := C.run_move0 .rM2 .rA (.unpairFinTrimA ret) (by decide) (by decide) (by decide) sBits R8 (by simp [R8, R7, R6, R5, R4, R3, R2]) (by simp [R8]) (by simp [R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R9 := update (update R8 .rM2 []) .rA sBits
    have hta : TM2.step C.wStmt (C.rcfg1 (.unpairFinTrimA ret) R9) =
        some (C.rcfg0 (.trim1 .rA (.unpairFinTrimB ret)) R9) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have htrA := C.run_trim0 .rA (.unpairFinTrimB ret) (by decide) sBits R9 (by simp [R9]) (by simp [R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R10 := update R9 .rA (encodeNat (ofBitsLE sBits))
    have htb : TM2.step C.wStmt (C.rcfg1 (.unpairFinTrimB ret) R10) =
        some (C.rcfg0 (.trim1 .rB (.l2 ret)) R10) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have htrB := C.run_trim0 .rB (.l2 ret) (by decide) df R10 (by simp [R10, R9, R8]) (by simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    have hsub_val : ofBitsLE df = n - n.sqrt * n.sqrt - n.sqrt := by
      rw [ofBitsLE_subBits false rBits sBits (by rw [hs_val, hr_val]; simp; exact hcmp),
        hr_val, hs_val, Bool.toNat_false, add_zero]
    have heq : update R10 .rB (encodeNat (ofBitsLE df)) =
        update (update R .rA (encodeNat n.unpair.1)) .rB (encodeNat n.unpair.2) := by
      rw [hsub_val, hunp]; funext k; cases k <;> simp [R10, hs_val, R9, R8, R7, R6, R5, R4, R3, R2, R1, hM1, hM2, hM3]
    rw [heq] at htrB
    have hpost := Run.chain (Run.next hg1 hm1) (Run.chain (Run.next hg2 hcp2) (Run.chain (Run.next hg3 hsb) (Run.chain (Run.next hg4 hm2) (Run.chain (Run.next hg5 hm3) (Run.chain (Run.next hta htrA) (Run.next htb htrB))))))
    refine Run.widen (Run.chain hpre hpost) ?_
    have hdf_len : df.length ≤ max rBits.length sBits.length := subBits_length_le false rBits sBits; simp only [List.length_nil, zero_add, max_self, B] at hs_len hr_len ⊢
    exact unpair_bound_ge xs.length ps.length sBits.length rBits.length df.length
      hps_len hs_len hr_len (by omega)
  · have hleB : leBits true sBits rBits = false := by
      rw [leBits_true, hs_val, hr_val]; exact decide_eq_false hcmp
    rw [if_neg (by rw [hleB]; decide)] at hpre
    have hunp : n.unpair = (n - n.sqrt * n.sqrt, n.sqrt) := by
      unfold Nat.unpair; dsimp only; rw [if_pos (by omega)]
    have hl1 : TM2.step C.wStmt (C.rcfg1 (.unpairFinLt1 ret) R4) =
        some (C.rcfg0 (.move1 .rM3 .rA (.unpairFinLt2 ret)) R4) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hm1 := C.run_move0 .rM3 .rA (.unpairFinLt2 ret) (by decide) (by decide) (by decide) rBits R4 (by simp [R4, R3, R2]) (by simp [R4]) (by simp [R4, R3, R2, R1, hT])
    let R5 := update (update R4 .rM3 []) .rA rBits
    have hl2 : TM2.step C.wStmt (C.rcfg1 (.unpairFinLt2 ret) R5) =
        some (C.rcfg0 (.move1 .rM2 .rB (.unpairFinTrimA ret)) R5) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have hm2 := C.run_move0 .rM2 .rB (.unpairFinTrimA ret) (by decide) (by decide) (by decide) sBits R5 (by simp [R5, R4, R3, R2]) (by simp [R5, R4]) (by simp [R5, R4, R3, R2, R1, hT])
    let R6 := update (update R5 .rM2 []) .rB sBits
    have hta : TM2.step C.wStmt (C.rcfg1 (.unpairFinTrimA ret) R6) =
        some (C.rcfg0 (.trim1 .rA (.unpairFinTrimB ret)) R6) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have htrA := C.run_trim0 .rA (.unpairFinTrimB ret) (by decide) rBits R6 (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, hT])
    let R7 := update R6 .rA (encodeNat (ofBitsLE rBits))
    have htb : TM2.step C.wStmt (C.rcfg1 (.unpairFinTrimB ret) R7) =
        some (C.rcfg0 (.trim1 .rB (.l2 ret)) R7) := by
      simp [rcfg1, rcfg0, wStmt, stmtL0, stmtL1, jump0, initVar]
    have htrB := C.run_trim0 .rB (.l2 ret) (by decide) sBits R7 (by simp [R7, R6]) (by simp [R7, R6, R5, R4, R3, R2, R1, hT])
    have heq : update R7 .rB (encodeNat (ofBitsLE sBits)) =
        update (update R .rA (encodeNat n.unpair.1)) .rB (encodeNat n.unpair.2) := by
      rw [hs_val, hunp]; funext k; cases k <;> simp [R7, hr_val, R6, R5, R4, R3, R2, R1, hM1, hM2, hM3]
    rw [heq] at htrB; have hpost := Run.chain (Run.next hl1 hm1) (Run.chain (Run.next hl2 hm2) (Run.chain (Run.next hta htrA) (Run.next htb htrB)))
    refine Run.widen (Run.chain hpre hpost) ?_
    simp only [List.length_nil, zero_add, max_self, B] at hs_len hr_len ⊢; exact unpair_bound_lt xs.length ps.length sBits.length rBits.length hps_len hs_len hr_len
private lemma pair_bound_ge (x y m a1 a2 : ℕ) (hm : m ≤ 3 * x) (ha1 : a1 ≤ 3 * x + 1) (ha2 : a2 ≤ 3 * x + y + 2) : 2 * x + 2 + 1 + (2 * y + 2 + 1 + (2 * y + 2 + 1 + (2 * x + 2 + 1 + (y + x + 1 + 1)))) + (2 * x + 2 + 1 + (2 * x + 2 + 1 + ((x + 2) * (12 * (x + x) + 20) + 1 + (2 * x + 2 + 1 + (2 * m + 2 * x + 4 + 1 + (2 * y + 2 + 1 + (2 * a1 + 2 * y + 4 + 1 + (2 * a2 + 3 + 1)))))))) ≤ 55 * (x + y + 4) ^ 2 := by
  nlinarith
private lemma pair_bound_lt (x y m a1 : ℕ) (hm : m ≤ 3 * y) (ha1 : a1 ≤ 3 * y + x + 1) : 2 * x + 2 + 1 + (2 * y + 2 + 1 + (2 * y + 2 + 1 + (2 * x + 2 + 1 + (y + x + 1 + 1)))) + (2 * y + 2 + 1 + (2 * y + 2 + 1 + ((y + 2) * (12 * (y + y) + 20) + 1 + (2 * x + 2 + 1 + (2 * m + 2 * x + 4 + 1 + (2 * a1 + 3 + 1)))))) ≤ 55 * (x + y + 4) ^ 2 := by
  nlinarith
lemma run_pairStart (C : MachineCtx) (ret : MainLbl C.kLen C.pLen) (R : Reg → List Bool) (hT : R .rT1 = []) (hM1 : R .rM1 = []) (hM2 : R .rM2 = []) (hP1 : R .rP1 = []) (hP2 : R .rP2 = []) : let a := ofBitsLE (R .rA)
    let b := ofBitsLE (R .rB)
    C.Run (C.rcfg2 (.pairStart ret) R)
      (C.rcfgM ret (update (update R .rB []) .rA (encodeNat (Nat.pair a b))))
      (55 * ((R .rA).length + (R .rB).length + 4) ^ 2) := by
  intro a b
  let xs := R .rA; let ys := R .rB
  have hs1 : TM2.step C.wStmt (C.rcfg2 (.pairStart ret) R) =
      some (C.rcfg0 (.move1 .rA .rP1 (.l2 (.pairAfterA ret))) R) := by
    simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
  have hm1 := C.run_move0 .rA .rP1 (.l2 (.pairAfterA ret)) (by decide) (by decide) (by decide) xs R
    rfl hP1 hT
  let R1 := update (update R .rA []) .rP1 xs
  have hs2 : TM2.step C.wStmt (C.rcfg2 (.pairAfterA ret) R1) =
      some (C.rcfg0 (.move1 .rB .rP2 (.l2 (.pairAfterB ret))) R1) := by
    simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
  have hm2 := C.run_move0 .rB .rP2 (.l2 (.pairAfterB ret)) (by decide) (by decide) (by decide) ys R1 (by simp [R1, ys]) (by simp [R1, hP2]) (by simp [R1, hT])
  let R2 := update (update R1 .rB []) .rP2 ys
  have hs3 : TM2.step C.wStmt (C.rcfg2 (.pairAfterB ret) R2) =
      some (C.rcfg0 (.copy1 .rP2 .rA (.l2 (.pairAfterCopyP2 ret))) R2) := by
    simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
  have hcp1 := C.run_copy0 .rP2 .rA (.l2 (.pairAfterCopyP2 ret)) (by decide) (by decide) (by decide) ys R2 (by simp [R2]) (by simp [R2, R1]) (by simp [R2, R1, hT])
  let R3 := update R2 .rA ys
  have hs4 : TM2.step C.wStmt (C.rcfg2 (.pairAfterCopyP2 ret) R3) =
      some (C.rcfg0 (.copy1 .rP1 .rB (.l2 (.pairAfterCopyP1 ret))) R3) := by
    simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
  have hcp2 := C.run_copy0 .rP1 .rB (.l2 (.pairAfterCopyP1 ret)) (by decide) (by decide) (by decide) xs R3 (by simp [R3, R2, R1]) (by simp [R3, R2]) (by simp [R3, R2, R1, hT])
  let R4 := update R3 .rB xs
  have hs5 : TM2.step C.wStmt (C.rcfg2 (.pairAfterCopyP1 ret) R4) =
      some (C.rcfg0 (.leLoop true (.l2 (.pairGeStart ret)) (.l2 (.pairLtStart ret))) R4) := by
    simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
  have hle := C.run_leLoop (.l2 (.pairGeStart ret)) (.l2 (.pairLtStart ret)) ys xs true R4 (by simp [R4, R3]) (by simp [R4])
  let R5 := update (update R4 .rA []) .rB []; have hpre := Run.chain (Run.next hs1 hm1) (Run.chain (Run.next hs2 hm2) (Run.chain (Run.next hs3 hcp1) (Run.chain (Run.next hs4 hcp2) (Run.next hs5 hle))))
  by_cases hcmp : b ≤ a
  · have hleB : leBits true ys xs = true := by
      rw [leBits_true]; exact decide_eq_true hcmp
    rw [if_pos hleB] at hpre
    have hpair : Nat.pair a b = a * a + a + b := by
      unfold Nat.pair; rw [if_neg (by omega)]
    let sq := mulFold xs xs.reverse []; let s1 := addBits false sq xs; let s2 := addBits false s1 ys
    have hg0 : TM2.step C.wStmt (C.rcfg2 (.pairGeStart ret) R5) =
        some (C.rcfg0 (.copy1 .rP1 .rA (.l2 (.pairGe1 ret))) R5) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hcpA := C.run_copy0 .rP1 .rA (.l2 (.pairGe1 ret)) (by decide) (by decide) (by decide) xs R5 (by simp [R5, R4, R3, R2, R1]) (by simp [R5]) (by simp [R5, R4, R3, R2, R1, hT])
    let R6 := update R5 .rA xs
    have hg1 : TM2.step C.wStmt (C.rcfg2 (.pairGe1 ret) R6) =
        some (C.rcfg0 (.copy1 .rP1 .rB (.l2 (.pairGe2 ret))) R6) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hcpB := C.run_copy0 .rP1 .rB (.l2 (.pairGe2 ret)) (by decide) (by decide) (by decide) xs R6 (by simp [R6, R5, R4, R3, R2, R1]) (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, hT])
    let R7 := update R6 .rB xs
    have hg2 : TM2.step C.wStmt (C.rcfg2 (.pairGe2 ret) R7) =
        some (C.rcfg1 (.mulStart (.pairGe3 ret)) R7) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump1, jump0, initVar]
    have hmul := C.run_mul0 (.pairGe3 ret) xs xs R7 (by simp [R7, R6]) (by simp [R7]) (by simp [R7, R6, R5, R4, R3, R2, R1, hT]) (by simp [R7, R6, R5, R4, R3, R2, R1, hM1]) (by simp [R7, R6, R5, R4, R3, R2, R1, hM2])
    let R8 := update (update R7 .rB []) .rA sq
    have hg3 : TM2.step C.wStmt (C.rcfg2 (.pairGe3 ret) R8) =
        some (C.rcfg0 (.move1 .rP1 .rB (.l2 (.pairGe4 ret))) R8) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hmA := C.run_move0 .rP1 .rB (.l2 (.pairGe4 ret)) (by decide) (by decide) (by decide) xs R8 (by simp [R8, R7, R6, R5, R4, R3, R2, R1]) (by simp [R8]) (by simp [R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R9 := update (update R8 .rP1 []) .rB xs
    have hg4 : TM2.step C.wStmt (C.rcfg2 (.pairGe4 ret) R9) =
        some (C.rcfg0 (.addLoop false (.l2 (.pairGe5 ret))) R9) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have had1 := C.run_add0 false (.l2 (.pairGe5 ret)) sq xs R9 (by simp [R9, R8]) (by simp [R9]) (by simp [R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R10 := update (update R9 .rB []) .rA s1
    have hg5 : TM2.step C.wStmt (C.rcfg2 (.pairGe5 ret) R10) =
        some (C.rcfg0 (.move1 .rP2 .rB (.l2 (.pairGe6 ret))) R10) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hmB := C.run_move0 .rP2 .rB (.l2 (.pairGe6 ret)) (by decide) (by decide) (by decide) ys R10 (by simp [R10, R9, R8, R7, R6, R5, R4, R3, R2]) (by simp [R10]) (by simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R11 := update (update R10 .rP2 []) .rB ys
    have hg6 : TM2.step C.wStmt (C.rcfg2 (.pairGe6 ret) R11) =
        some (C.rcfg0 (.addLoop false (.l2 (.pairTrim ret))) R11) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have had2 := C.run_add0 false (.l2 (.pairTrim ret)) s1 ys R11 (by simp [R11, R10]) (by simp [R11]) (by simp [R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R12 := update (update R11 .rB []) .rA s2
    have hgt : TM2.step C.wStmt (C.rcfg2 (.pairTrim ret) R12) =
        some (C.rcfg0 (.trim1 .rA (.l2 (.main ret))) R12) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have htr := C.run_trim0 .rA (.l2 (.main ret)) (by decide) s2 R12 (by simp [R12]) (by simp [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    have hval12 : ofBitsLE s2 = Nat.pair a b := by
      simp only [s2, s1, sq]; rw [ofBitsLE_addBits, ofBitsLE_addBits, ofBitsLE_mulFold, List.reverse_reverse, ofBitsLE_nil, mul_zero, zero_add, Bool.toNat_false, add_zero, add_zero, hpair]
    have heq : update R12 .rA (encodeNat (ofBitsLE s2)) =
        update (update R .rB []) .rA (encodeNat (Nat.pair a b)) := by
      rw [hval12]; funext k; cases k <;> simp [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hP1, hP2]
    rw [heq] at htr
    have hpost := Run.chain (Run.next hg0 hcpA) (Run.chain (Run.next hg1 hcpB) (Run.chain (Run.next hg2 hmul) (Run.chain (Run.next hg3 hmA) (Run.chain (Run.next hg4 had1) (Run.chain (Run.next hg5 hmB) (Run.chain (Run.next hg6 had2) (Run.next hgt htr)))))))
    refine Run.widen (Run.chain hpre hpost) ?_
    have hm_len : sq.length ≤ 3 * xs.length := by
      dsimp only [sq]; have := mulFold_length_le xs xs.reverse []
      simp at this; omega
    have ha1_len : s1.length ≤ 3 * xs.length + 1 := by
      dsimp only [s1]; have := addBits_length_le false sq xs; omega
    have ha2_len : s2.length ≤ 3 * xs.length + ys.length + 2 := by
      dsimp only [s2]; have := addBits_length_le false s1 ys; omega
    exact pair_bound_ge xs.length ys.length sq.length s1.length s2.length hm_len ha1_len ha2_len
  · have hleB : leBits true ys xs = false := by
      rw [leBits_true]; exact decide_eq_false hcmp
    rw [if_neg (by rw [hleB]; decide)] at hpre
    have hpair : Nat.pair a b = b * b + a := by
      unfold Nat.pair; rw [if_pos (by omega)]
    let sq := mulFold ys ys.reverse []; let s1 := addBits false sq xs
    have hl0 : TM2.step C.wStmt (C.rcfg2 (.pairLtStart ret) R5) =
        some (C.rcfg0 (.copy1 .rP2 .rA (.l2 (.pairLt1 ret))) R5) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hcpB := C.run_copy0 .rP2 .rA (.l2 (.pairLt1 ret)) (by decide) (by decide) (by decide) ys R5 (by simp [R5, R4, R3, R2]) (by simp [R5]) (by simp [R5, R4, R3, R2, R1, hT])
    let R6 := update R5 .rA ys
    have hl1 : TM2.step C.wStmt (C.rcfg2 (.pairLt1 ret) R6) =
        some (C.rcfg0 (.move1 .rP2 .rB (.l2 (.pairLt2 ret))) R6) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hmB := C.run_move0 .rP2 .rB (.l2 (.pairLt2 ret)) (by decide) (by decide) (by decide) ys R6 (by simp [R6, R5, R4, R3, R2]) (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, hT])
    let R7 := update (update R6 .rP2 []) .rB ys
    have hl2 : TM2.step C.wStmt (C.rcfg2 (.pairLt2 ret) R7) =
        some (C.rcfg1 (.mulStart (.pairLt3 ret)) R7) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump1, jump0, initVar]
    have hmul := C.run_mul0 (.pairLt3 ret) ys ys R7 (by simp [R7, R6]) (by simp [R7]) (by simp [R7, R6, R5, R4, R3, R2, R1, hT]) (by simp [R7, R6, R5, R4, R3, R2, R1, hM1]) (by simp [R7, R6, R5, R4, R3, R2, R1, hM2])
    let R8 := update (update R7 .rB []) .rA sq
    have hl3 : TM2.step C.wStmt (C.rcfg2 (.pairLt3 ret) R8) =
        some (C.rcfg0 (.move1 .rP1 .rB (.l2 (.pairLt4 ret))) R8) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have hmA := C.run_move0 .rP1 .rB (.l2 (.pairLt4 ret)) (by decide) (by decide) (by decide) xs R8 (by simp [R8, R7, R6, R5, R4, R3, R2, R1]) (by simp [R8]) (by simp [R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R9 := update (update R8 .rP1 []) .rB xs
    have hl4 : TM2.step C.wStmt (C.rcfg2 (.pairLt4 ret) R9) =
        some (C.rcfg0 (.addLoop false (.l2 (.pairTrim ret))) R9) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have had := C.run_add0 false (.l2 (.pairTrim ret)) sq xs R9 (by simp [R9, R8]) (by simp [R9]) (by simp [R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    let R10 := update (update R9 .rB []) .rA s1
    have hlt : TM2.step C.wStmt (C.rcfg2 (.pairTrim ret) R10) =
        some (C.rcfg0 (.trim1 .rA (.l2 (.main ret))) R10) := by
      simp [rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, jump0, initVar]
    have htr := C.run_trim0 .rA (.l2 (.main ret)) (by decide) s1 R10 (by simp [R10]) (by simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hT])
    have hval10 : ofBitsLE s1 = Nat.pair a b := by
      simp only [s1, sq]; rw [ofBitsLE_addBits, ofBitsLE_mulFold, List.reverse_reverse, ofBitsLE_nil, mul_zero, zero_add, Bool.toNat_false, add_zero, hpair]
    have heq : update R10 .rA (encodeNat (ofBitsLE s1)) =
        update (update R .rB []) .rA (encodeNat (Nat.pair a b)) := by
      rw [hval10]; funext k; cases k <;> simp [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, hP1, hP2]
    rw [heq] at htr; have hpost := Run.chain (Run.next hl0 hcpB) (Run.chain (Run.next hl1 hmB) (Run.chain (Run.next hl2 hmul) (Run.chain (Run.next hl3 hmA) (Run.chain (Run.next hl4 had) (Run.next hlt htr)))))
    refine Run.widen (Run.chain hpre hpost) ?_
    have hm_len : sq.length ≤ 3 * ys.length := by
      dsimp only [sq]; have := mulFold_length_le ys ys.reverse []
      simp at this; omega
    have ha_len : s1.length ≤ 3 * ys.length + xs.length + 1 := by
      dsimp only [s1]; have := addBits_length_le false sq xs; omega
    exact pair_bound_lt xs.length ys.length sq.length s1.length hm_len ha_len
private lemma evalHorner_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : ∀ (cs : List ℕ) {a₁ a₂ : ℕ}, a₁ ≤ a₂ → evalHorner n₁ cs a₁ ≤ evalHorner n₂ cs a₂
  | [], _, _, ha => ha
  | c :: cs, _, _, ha => evalHorner_mono hn cs (Nat.add_le_add_right (Nat.mul_le_mul ha hn) c)
private lemma le_evalHorner_pos {m : ℕ} (hm : 1 ≤ m) : ∀ (cs : List ℕ) (a : ℕ), a ≤ evalHorner m cs a
  | [], a => le_rfl
  | c :: cs, a =>
    le_trans (by nlinarith) (le_evalHorner_pos hm cs (a * m + c))
private lemma stepAux_pushTrues (C : MachineCtx) (r : Reg) : ∀ (c : ℕ) (q : C.WStmt) (v : C.Wσ) (R : Reg → List Bool), TM2.stepAux (C.pushTrues r c q) v (C.mergeReg R) = TM2.stepAux q v (C.mergeReg (update R r (List.replicate c true ++ R r)))
  | 0, q, v, R => by
    have he : update R r (List.replicate 0 true ++ R r) = R := by
      funext k; by_cases h : k = r <;> simp_all
    rw [he]; rfl
  | c + 1, q, v, R => by
    simp only [pushTrues, TM2.stepAux, update_mergeReg, mergeReg]; rw [C.stepAux_pushTrues r c q v (update R r (true :: R r))]
    congr 2
    funext k; by_cases h : k = r
    · subst h; simp [List.replicate_succ', List.append_assoc]
    · simp [h]
lemma run_buildUN (C : MachineCtx) : ∀ (xs : List Bool) (k : ℕ) (R : Reg → List Bool), R .rA = xs → R .uN = List.replicate k true → C.Run (C.rcfgM .buildUN R) (C.rcfgM (.polyK ⟨0, Nat.zero_lt_succ _⟩) (update (update R .rA []) .uN (List.replicate (xs.length + k) true))) (xs.length + 1)
  | [], k, R, hA, hN => by
    have hs : TM2.step C.wStmt (C.rcfgM .buildUN R) =
        some (C.rcfgM (.polyK ⟨0, Nat.zero_lt_succ _⟩) (update R .rA [])) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hA, setO1, jumpM, jump2, jump1, jump0, initVar]
    have heq : update (update R .rA []) .uN (List.replicate (([] : List Bool).length + k) true) =
        update R .rA [] := by
      funext r; cases r <;> simp [hN]
    rw [heq]; exact Run.once hs
  | _ :: xs, k, R, hA, hN => by
    let R' := update (update R .rA xs) .uN (List.replicate (k + 1) true)
    have hs : TM2.step C.wStmt (C.rcfgM .buildUN R) = some (C.rcfgM .buildUN R') := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hA, hN, setO1, jumpM, jump2, jump1, jump0, initVar, R', List.replicate_succ]
    have ih := C.run_buildUN xs (k + 1) R' (by simp [R']) (by simp [R'])
    have heq : update (update R' .rA []) .uN (List.replicate (xs.length + (k + 1)) true) =
        update (update R .rA []) .uN (List.replicate ((xs.length + 1) + k) true) := by
      have hlen : xs.length + (k + 1) = xs.length + 1 + k := by omega
      rw [hlen]; funext r; cases r <;> simp [R']
    rw [heq] at ih; simpa only [List.length_cons] using Run.next hs ih
private lemma run_polyKMul (C : MachineCtx) (idx : Fin (C.kLen + 1)) (h : idx.val < C.kLen) (n : ℕ) : ∀ (t a : ℕ) (R : Reg → List Bool), R .uT1 = List.replicate t true → R .uN = List.replicate n true → R .uAcc = List.replicate a true → R .rT1 = [] → C.Run (C.rcfgM (.polyKMul idx) R) (C.rcfgM (.polyK ⟨idx.val + 1, Nat.succ_lt_succ h⟩) (update (update R .uT1 []) .uAcc (List.replicate (t * n + a + (C.kCs[idx.val]'h)) true))) ((t + 1) * (2 * n + 4))
  | 0, a, R, hT1, _, hAcc, _ => by
    let c := C.kCs[idx.val]'h; let R' := update (update R .uT1 []) .uAcc (List.replicate (c + a) true)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyKMul idx) R) =
        some (C.rcfgM (.polyK ⟨idx.val + 1, Nat.succ_lt_succ h⟩) R') := by
      simp only [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, h, ↓reduceDIte, TM2.step, TM2.stepAux, mergeReg, hT1, List.replicate_zero, List.head?_nil, List.tail_nil, setO1, Option.isSome_none, Bool.cond_false, update_mergeReg]
      rw [C.stepAux_pushTrues]
      have he : update (update R .uT1 []) .uAcc
          (List.replicate c true ++ update R .uT1 [] .uAcc) = R' := by
        funext r; cases r <;> simp [R', hAcc]
      rw [he]; rfl
    have heq : R' = update (update R .uT1 []) .uAcc (List.replicate (0 * n + a + c) true) := by
      have hc : c + a = 0 * n + a + c := by omega
      dsimp only [R']; rw [hc]
    rw [heq] at hs
    exact Run.widen (Run.once hs) (by omega)
  | t + 1, a, R, hT1, hN, hAcc, hRT => by
    let R1 := update R .uT1 (List.replicate t true)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyKMul idx) R) =
        some (C.rcfg0 (.copy1 .uN .uAcc (.l2 (.main (.polyKMul idx)))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, h, hT1, List.replicate_succ, setO1, jump0, initVar, R1]
    have hcp := C.run_copy1 .uN .uAcc (.l2 (.main (.polyKMul idx))) (by decide) (by decide) (by decide) R1 (by simp [R1, hRT])
    let R2 := update R1 .uAcc (R1 .uN ++ R1 .uAcc)
    have hR2Acc : R2 .uAcc = List.replicate (n + a) true := by
      simp [R2, R1, hN, hAcc]
    have ih := C.run_polyKMul idx h n t (n + a) R2 (by simp [R2, R1]) (by simp [R2, R1, hN]) hR2Acc (by simp [R2, R1, hRT])
    have heq : update (update R2 .uT1 []) .uAcc (List.replicate (t * n + (n + a) + (C.kCs[idx.val]'h)) true) =
        update (update R .uT1 []) .uAcc (List.replicate ((t + 1) * n + a + (C.kCs[idx.val]'h)) true) := by
      have hm : t * n + (n + a) = (t + 1) * n + a := by ring
      rw [hm]; funext r; cases r <;> simp [R2, R1]
    rw [heq] at ih
    refine Run.widen (Run.chain (Run.next hs hcp) ih) ?_
    have hR1N : (R1 .uN).length = n := by simp [R1, hN]
    rw [hR1N]; nlinarith
private lemma run_polyK_from (C : MachineCtx) (n B : ℕ) : ∀ (rem : ℕ) (idx : Fin (C.kLen + 1)) (a : ℕ) (R : Reg → List Bool), idx.val + rem = C.kLen → evalHorner (n + 1) (C.kCs.drop idx.val) a ≤ B → a ≤ evalHorner (n + 1) (C.kCs.drop idx.val) a → R .uN = List.replicate n true → R .uAcc = List.replicate a true → R .uT1 = [] → R .rT1 = [] → C.Run (C.rcfgM (.polyK idx) R) (C.rcfgM .kToBinLoop (update R .uAcc (List.replicate (evalHorner n (C.kCs.drop idx.val) a) true))) ((rem + 1) * ((B + 2) * (2 * n + 6)))
  | 0, idx, a, R, hrem, _, _, _, hAcc, _, _ => by
    have hge : ¬ (idx.val < C.kLen) := by omega
    have hdrop : C.kCs.drop idx.val = [] := List.drop_eq_nil_of_le (by dsimp [kLen] at hrem; omega)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyK idx) R) = some (C.rcfgM .kToBinLoop R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hge, jumpM, jump2, jump1, jump0, initVar]
    have heq : update R .uAcc (List.replicate (evalHorner n (C.kCs.drop idx.val) a) true) = R := by
      rw [hdrop]; funext r; cases r <;> simp [evalHorner, hAcc]
    rw [heq]
    exact Run.widen (Run.once hs) (by nlinarith)
  | rem + 1, idx, a, R, hrem, hB, haB, hN, hAcc, hUT, hRT => by
    have hlt : idx.val < C.kLen := by omega
    have hs1 : TM2.step C.wStmt (C.rcfgM (.polyK idx) R) =
        some (C.rcfg0 (.moveRev .uAcc .uT1 (.l2 (.main (.polyKMul idx)))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hlt, jump0, initVar]
    have hmv := C.run_moveRev .uAcc .uT1 (.l2 (.main (.polyKMul idx))) (by decide) (List.replicate a true) R hAcc
    let R1 := update (update R .uAcc []) .uT1 ((List.replicate a true).reverse ++ R .uT1)
    have hmul := C.run_polyKMul idx hlt n a 0 R1 (by simp [R1, hUT]) (by simp [R1, hN]) (by simp [R1]) (by simp [R1, hRT])
    let c := C.kCs[idx.val]'hlt; let a' := a * n + 0 + c; let R2 := update (update R1 .uT1 []) .uAcc (List.replicate a' true); have hdrop_eq : C.kCs.drop idx.val = c :: C.kCs.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hlt
    have hB' : evalHorner (n + 1) (C.kCs.drop (idx.val + 1)) a' ≤ B := by
      rw [hdrop_eq, evalHorner] at hB
      exact le_trans (evalHorner_mono le_rfl _ (by dsimp [a']; nlinarith)) hB
    have haB' : a' ≤ evalHorner (n + 1) (C.kCs.drop (idx.val + 1)) a' :=
      le_evalHorner_pos (by omega) _ a'
    have ih := C.run_polyK_from n B rem ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ a' R2 (by simp; omega) hB' haB' (by simp [R2, R1, hN]) (by simp [R2]) (by simp [R2]) (by simp [R2, R1, hRT])
    have heq : update R2 .uAcc (List.replicate (evalHorner n (C.kCs.drop (idx.val + 1)) a') true) =
        update R .uAcc (List.replicate (evalHorner n (C.kCs.drop idx.val) a) true) := by
      have hev : evalHorner n (C.kCs.drop idx.val) a = evalHorner n (C.kCs.drop (idx.val + 1)) a' := by
        rw [hdrop_eq, evalHorner]; dsimp [a']
      rw [hev]; funext r; cases r <;> simp [R2, R1, hUT]
    rw [heq] at ih; have ha_le_B : a ≤ B := le_trans haB hB
    refine Run.widen (Run.chain (Run.next hs1 hmv) (Run.chain hmul ih)) ?_
    simp only [List.length_replicate]
    nlinarith
lemma run_polyK (C : MachineCtx) (n : ℕ) (R : Reg → List Bool) (hN : R .uN = List.replicate n true) (hAcc : R .uAcc = []) (hUT : R .uT1 = []) (hRT : R .rT1 = []) : C.Run (C.rcfgM (.polyK ⟨0, Nat.zero_lt_succ _⟩) R) (C.rcfgM .kToBinLoop (update R .uAcc (List.replicate (C.kPoly.eval n) true))) ((C.kLen + 1) * ((C.kPoly.eval (n + 1) + 2) * (2 * n + 6))) := by
  have hB : evalHorner (n + 1) (C.kCs.drop 0) 0 ≤ C.kPoly.eval (n + 1) := by
    simp [kCs, evalHorner_polyCoeffsRev]
  have h := C.run_polyK_from n (C.kPoly.eval (n + 1)) C.kLen ⟨0, Nat.zero_lt_succ _⟩ 0 R (by simp) hB (Nat.zero_le _) hN (by simp [hAcc]) hUT hRT
  simpa only [List.drop_zero, kCs, evalHorner_polyCoeffsRev] using h
private lemma run_polyPMul (C : MachineCtx) (idx : Fin (C.pLen + 1)) (h : idx.val < C.pLen) (n : ℕ) : ∀ (t a : ℕ) (R : Reg → List Bool), R .uT1 = List.replicate t true → R .uN = List.replicate n true → R .uAcc = List.replicate a true → R .rT1 = [] → C.Run (C.rcfgM (.polyPMul idx) R) (C.rcfgM (.polyP ⟨idx.val + 1, Nat.succ_lt_succ h⟩) (update (update R .uT1 []) .uAcc (List.replicate (t * n + a + (C.pCs[idx.val]'h)) true))) ((t + 1) * (2 * n + 4))
  | 0, a, R, hT1, _, hAcc, _ => by
    let c := C.pCs[idx.val]'h; let R' := update (update R .uT1 []) .uAcc (List.replicate (c + a) true)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyPMul idx) R) =
        some (C.rcfgM (.polyP ⟨idx.val + 1, Nat.succ_lt_succ h⟩) R') := by
      simp only [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, h, ↓reduceDIte, TM2.step, TM2.stepAux, mergeReg, hT1, List.replicate_zero, List.head?_nil, List.tail_nil, setO1, Option.isSome_none, Bool.cond_false, update_mergeReg]
      rw [C.stepAux_pushTrues]
      have he : update (update R .uT1 []) .uAcc
          (List.replicate c true ++ update R .uT1 [] .uAcc) = R' := by
        funext r; cases r <;> simp [R', hAcc]
      rw [he]; rfl
    have heq : R' = update (update R .uT1 []) .uAcc (List.replicate (0 * n + a + c) true) := by
      have hc : c + a = 0 * n + a + c := by omega
      dsimp only [R']; rw [hc]
    rw [heq] at hs
    exact Run.widen (Run.once hs) (by omega)
  | t + 1, a, R, hT1, hN, hAcc, hRT => by
    let R1 := update R .uT1 (List.replicate t true)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyPMul idx) R) =
        some (C.rcfg0 (.copy1 .uN .uAcc (.l2 (.main (.polyPMul idx)))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, h, hT1, List.replicate_succ, setO1, jump0, initVar, R1]
    have hcp := C.run_copy1 .uN .uAcc (.l2 (.main (.polyPMul idx))) (by decide) (by decide) (by decide) R1 (by simp [R1, hRT])
    let R2 := update R1 .uAcc (R1 .uN ++ R1 .uAcc)
    have hR2Acc : R2 .uAcc = List.replicate (n + a) true := by
      simp [R2, R1, hN, hAcc]
    have ih := C.run_polyPMul idx h n t (n + a) R2 (by simp [R2, R1]) (by simp [R2, R1, hN]) hR2Acc (by simp [R2, R1, hRT])
    have heq : update (update R2 .uT1 []) .uAcc (List.replicate (t * n + (n + a) + (C.pCs[idx.val]'h)) true) =
        update (update R .uT1 []) .uAcc (List.replicate ((t + 1) * n + a + (C.pCs[idx.val]'h)) true) := by
      have hm : t * n + (n + a) = (t + 1) * n + a := by ring
      rw [hm]; funext r; cases r <;> simp [R2, R1]
    rw [heq] at ih
    refine Run.widen (Run.chain (Run.next hs hcp) ih) ?_
    have hR1N : (R1 .uN).length = n := by simp [R1, hN]
    rw [hR1N]; nlinarith
private lemma run_polyP_from (C : MachineCtx) (n B : ℕ) : ∀ (rem : ℕ) (idx : Fin (C.pLen + 1)) (a : ℕ) (R : Reg → List Bool), idx.val + rem = C.pLen → evalHorner (n + 1) (C.pCs.drop idx.val) a ≤ B → a ≤ evalHorner (n + 1) (C.pCs.drop idx.val) a → R .uN = List.replicate n true → R .uAcc = List.replicate a true → R .uT1 = [] → R .rT1 = [] → R .sM = [] → C.Run (C.rcfgM (.polyP idx) R) (C.rcfgM .dropOuterCheck (update (update R .uAcc []) .sM (List.replicate (evalHorner n (C.pCs.drop idx.val) a) true))) ((rem + 1) * ((B + 2) * (2 * n + 6)))
  | 0, idx, a, R, hrem, hB, haB, _, hAcc, _, _, hsM => by
    have hge : ¬ (idx.val < C.pLen) := by omega
    have hdrop : C.pCs.drop idx.val = [] := List.drop_eq_nil_of_le (by dsimp [pLen] at hrem; omega)
    have hs : TM2.step C.wStmt (C.rcfgM (.polyP idx) R) =
        some (C.rcfg0 (.moveRev .uAcc .sM (.l2 (.main .dropOuterCheck))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hge, jump0, initVar]
    have hmv := C.run_moveRev .uAcc .sM (.l2 (.main .dropOuterCheck)) (by decide) (List.replicate a true) R hAcc
    have heq : update (update R .uAcc []) .sM ((List.replicate a true).reverse ++ R .sM) =
        update (update R .uAcc []) .sM (List.replicate (evalHorner n (C.pCs.drop idx.val) a) true) := by
      rw [hdrop]; funext r; cases r <;> simp [evalHorner, hsM]
    rw [heq] at hmv; have ha_le_B : a ≤ B := le_trans haB hB
    refine Run.widen (Run.next hs hmv) ?_
    simp only [List.length_replicate]; nlinarith
  | rem + 1, idx, a, R, hrem, hB, haB, hN, hAcc, hUT, hRT, hsM => by
    have hlt : idx.val < C.pLen := by omega
    have hs1 : TM2.step C.wStmt (C.rcfgM (.polyP idx) R) =
        some (C.rcfg0 (.moveRev .uAcc .uT1 (.l2 (.main (.polyPMul idx)))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hlt, jump0, initVar]
    have hmv := C.run_moveRev .uAcc .uT1 (.l2 (.main (.polyPMul idx))) (by decide) (List.replicate a true) R hAcc
    let R1 := update (update R .uAcc []) .uT1 ((List.replicate a true).reverse ++ R .uT1)
    have hmul := C.run_polyPMul idx hlt n a 0 R1 (by simp [R1, hUT]) (by simp [R1, hN]) (by simp [R1]) (by simp [R1, hRT])
    let c := C.pCs[idx.val]'hlt; let a' := a * n + 0 + c; let R2 := update (update R1 .uT1 []) .uAcc (List.replicate a' true); have hdrop_eq : C.pCs.drop idx.val = c :: C.pCs.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hlt
    have hB' : evalHorner (n + 1) (C.pCs.drop (idx.val + 1)) a' ≤ B := by
      rw [hdrop_eq, evalHorner] at hB
      exact le_trans (evalHorner_mono le_rfl _ (by dsimp [a']; nlinarith)) hB
    have haB' : a' ≤ evalHorner (n + 1) (C.pCs.drop (idx.val + 1)) a' :=
      le_evalHorner_pos (by omega) _ a'
    have ih := C.run_polyP_from n B rem ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ a' R2 (by simp; omega) hB' haB' (by simp [R2, R1, hN]) (by simp [R2]) (by simp [R2]) (by simp [R2, R1, hRT]) (by simp [R2, R1, hsM])
    have heq : update (update R2 .uAcc []) .sM
        (List.replicate (evalHorner n (C.pCs.drop (idx.val + 1)) a') true) =
        update (update R .uAcc []) .sM
          (List.replicate (evalHorner n (C.pCs.drop idx.val) a) true) := by
      have hev : evalHorner n (C.pCs.drop idx.val) a = evalHorner n (C.pCs.drop (idx.val + 1)) a' := by
        rw [hdrop_eq, evalHorner]; dsimp [a']
      rw [hev]; funext r; cases r <;> simp [R2, R1, hUT]
    rw [heq] at ih; have ha_le_B : a ≤ B := le_trans haB hB
    refine Run.widen (Run.chain (Run.next hs1 hmv) (Run.chain hmul ih)) ?_
    simp only [List.length_replicate]; nlinarith
lemma run_polyP (C : MachineCtx) (n : ℕ) (R : Reg → List Bool) (hN : R .uN = List.replicate n true) (hAcc : R .uAcc = []) (hUT : R .uT1 = []) (hRT : R .rT1 = []) (hsM : R .sM = []) : C.Run (C.rcfgM (.polyP ⟨0, Nat.zero_lt_succ _⟩) R) (C.rcfgM .dropOuterCheck (update (update R .uAcc []) .sM (List.replicate (C.pPoly.eval n) true))) ((C.pLen + 1) * ((C.pPoly.eval (n + 1) + 2) * (2 * n + 6))) := by
  have hB : evalHorner (n + 1) (C.pCs.drop 0) 0 ≤ C.pPoly.eval (n + 1) := by
    simp [pCs, evalHorner_polyCoeffsRev]
  have h := C.run_polyP_from n (C.pPoly.eval (n + 1)) C.pLen ⟨0, Nat.zero_lt_succ _⟩ 0 R (by simp) hB (Nat.zero_le _) hN (by simp [hAcc]) hUT hRT hsM
  simpa only [List.drop_zero, pCs, evalHorner_polyCoeffsRev] using h
private lemma encodeNat_length_le_self (n : ℕ) : (encodeNat n).length ≤ n :=
  encodeNat_length_le_of_lt_two_pow n n Nat.lt_two_pow_self
lemma run_kToBin (C : MachineCtx) (K : ℕ) : ∀ (rem cur : ℕ) (R : Reg → List Bool), cur + rem = K → R .uAcc = List.replicate rem true → R .sK = encodeNat cur → R .rA = [] → R .rT1 = [] → C.Run (C.rcfgM .kToBinLoop R) (C.rcfgM .afterCopyK (update (update (update R .uAcc []) .sK (encodeNat K)) .rA (encodeNat K))) ((rem + 1) * (2 * K + 4))
  | 0, cur, R, hK, hAcc, hsK, hA, hT => by
    subst hK; let R1 := update R .uAcc []
    have hs : TM2.step C.wStmt (C.rcfgM .kToBinLoop R) =
        some (C.rcfg0 (.copy1 .sK .rA (.l2 (.main .afterCopyK))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hAcc, setO1, jump0, initVar, R1]
    have hcp := C.run_copy0 .sK .rA (.l2 (.main .afterCopyK)) (by decide) (by decide) (by decide) (encodeNat cur) R1 (by simp [R1, hsK]) (by simp [R1, hA]) (by simp [R1, hT])
    have heq : update R1 .rA (encodeNat cur) =
        update (update (update R .uAcc []) .sK (encodeNat (cur + 0))) .rA (encodeNat (cur + 0)) := by
      funext r; cases r <;> simp [R1, hsK]
    rw [heq] at hcp; have hlen := encodeNat_length_le_self cur
    exact Run.widen (Run.next hs hcp) (by omega)
  | rem + 1, cur, R, hK, hAcc, hsK, hA, hT => by
    let R1 := update R .uAcc (List.replicate rem true)
    have hs : TM2.step C.wStmt (C.rcfgM .kToBinLoop R) =
        some (C.rcfg0 (.inc1 .sK (.l2 (.main .kToBinLoop))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hAcc, List.replicate_succ, setO1, jump0, initVar, R1]
    have hinc := C.run_inc1 .sK (.l2 (.main .kToBinLoop)) (by decide) R1 (by simp [R1, hT])
    have hR1K : R1 .sK = encodeNat cur := by simp [R1, hsK]
    rw [hR1K, incBits_encodeNat] at hinc; let R2 := update R1 .sK (encodeNat (cur + 1))
    have ih := C.run_kToBin K rem (cur + 1) R2 (by omega) (by simp [R2, R1]) (by simp [R2]) (by simp [R2, R1, hA]) (by simp [R2, R1, hT])
    have heq : update (update (update R2 .uAcc []) .sK (encodeNat K)) .rA (encodeNat K) =
        update (update (update R .uAcc []) .sK (encodeNat K)) .rA (encodeNat K) := by
      funext r; cases r <;> simp [R2, R1]
    rw [heq] at ih
    have hlen : (encodeNat cur).length ≤ K := le_trans (encodeNat_length_le_self cur) (by omega)
    refine Run.widen (Run.chain (Run.next hs hinc) ih) ?_
    simp only [Nat.add_mul, one_mul]; omega
lemma run_shortCircuitDrain (C : MachineCtx) (B : ℕ) : ∀ (rem : ℕ) (idx : Fin (allRegs.length + 1)) (R : Reg → List Bool), idx.val + rem = allRegs.length → (∀ j < idx.val, ∀ h : j < allRegs.length, R (allRegs[j]'h) = []) → (∀ r, (R r).length ≤ B) → C.Run (C.rcfgM (.shortCircuitDrain idx) R) (haltList C.wTM [true]) ((rem + 1) * (B + 3))
  | 0, idx, R, hrem, hprev, _ => by
    have hge : ¬ (idx.val < allRegs.length) := by omega
    have hR0 : R = fun _ => [] := by
      funext r
      obtain ⟨j, hj, hr⟩ := List.mem_iff_getElem.mp (mem_allRegs r)
      rw [← hr]; exact hprev j (by omega) hj
    subst hR0
    have hs : TM2.step C.wStmt (C.rcfgM (.shortCircuitDrain idx) (fun _ => [])) =
        some (haltList C.wTM [true]) := by
      simp only [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hge, ↓reduceDIte, TM2.step, TM2.stepAux, update_mergeReg, mergeReg]
      congr 1; unfold haltList; dsimp [wTM]; congr 1
      funext k; rcases k with (r | _ | _)
      · cases r <;> rfl
      · rfl
      · rfl
    exact Run.widen (Run.once hs) (by omega)
  | rem + 1, idx, R, hrem, hprev, hB => by
    have hlt : idx.val < allRegs.length := by omega
    let r0 := allRegs[idx.val]'hlt
    have hs : TM2.step C.wStmt (C.rcfgM (.shortCircuitDrain idx) R) =
        some (C.rcfg0 (.clear r0 (.l2 (.main (.shortCircuitDrain ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩)))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hlt, jump0, initVar, r0]
    have hcl := C.run_clear r0 (.l2 (.main (.shortCircuitDrain ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩))) (R r0) R rfl; let R1 := update R r0 []
    have ih := C.run_shortCircuitDrain B rem ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ R1 (by simp; omega)
      (fun j hj hja => by
        by_cases he : allRegs[j]'hja = r0
        · simp [R1, he]
        · have hjne : j ≠ idx.val := fun e => he (by subst e; rfl)
          simp [R1, he, hprev j (by simp at hj; omega) hja])
      (fun r => by by_cases he : r = r0 <;> simp [R1, he, hB r])
    have hr0 : (R r0).length ≤ B := hB r0
    refine Run.widen (Run.chain (Run.next hs hcl) ih) ?_
    simp only [Nat.add_mul, one_mul]; omega
private lemma run_dropInner (C : MachineCtx) : ∀ (rem : ℕ) (ys : List Bool) (i : ℕ) (R : Reg → List Bool), R .uT1 = List.replicate rem true → R .sY = ys → R .sI = encodeNat i → R .rT1 = [] → C.Run (C.rcfgM .dropInnerLoop R) (C.rcfgM .dropOuterCheck (update (update (update R .uT1 []) .sY (ys.drop rem)) .sI (encodeNat (i + 1)))) (rem + 2 * i + 4)
  | 0, ys, i, R, hUT, hY, hI, hRT => by
    let R1 := update R .uT1 []
    have hs : TM2.step C.wStmt (C.rcfgM .dropInnerLoop R) =
        some (C.rcfg0 (.inc1 .sI (.l2 (.main .dropOuterCheck))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hUT, setO1, jump0, initVar, R1]
    have hinc := C.run_inc1 .sI (.l2 (.main .dropOuterCheck)) (by decide) R1 (by simp [R1, hRT])
    have hR1I : R1 .sI = encodeNat i := by simp [R1, hI]
    rw [hR1I, incBits_encodeNat] at hinc
    have heq : update R1 .sI (encodeNat (i + 1)) =
        update (update (update R .uT1 []) .sY (ys.drop 0)) .sI (encodeNat (i + 1)) := by
      funext r; cases r <;> simp [R1, hY]
    rw [heq] at hinc; have hlen := encodeNat_length_le_self i
    exact Run.widen (Run.next hs hinc) (by omega)
  | rem + 1, ys, i, R, hUT, hY, hI, hRT => by
    let R1 := update (update R .uT1 (List.replicate rem true)) .sY ys.tail
    have hs : TM2.step C.wStmt (C.rcfgM .dropInnerLoop R) =
        some (C.rcfgM .dropInnerLoop R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hUT, hY, List.replicate_succ, setO1, jumpM, jump2, jump1, jump0, initVar, R1]
    have ih := C.run_dropInner rem ys.tail i R1 (by simp [R1]) (by simp [R1]) (by simp [R1, hI]) (by simp [R1, hRT])
    have htail_drop : ys.tail.drop rem = ys.drop (rem + 1) := by
      cases ys <;> simp
    have heq : update (update (update R1 .uT1 []) .sY (ys.tail.drop rem)) .sI (encodeNat (i + 1)) =
        update (update (update R .uT1 []) .sY (ys.drop (rem + 1))) .sI (encodeNat (i + 1)) := by
      rw [htail_drop]; funext r; cases r <;> simp [R1]
    rw [heq] at ih
    exact Run.widen (Run.next hs ih) (by omega)
lemma run_dropOuter (C : MachineCtx) (Y m z : ℕ) : ∀ (rem i : ℕ) (R : Reg → List Bool), i + rem = z → R .sZ = encodeNat z → R .sI = encodeNat i → R .sY = (encodeNat Y).drop (m * i) → R .sM = List.replicate m true → R .rA = [] → R .rB = [] → R .rT1 = [] → R .uT1 = [] → C.Run (C.rcfgM .dropOuterCheck R) (C.rcfgM .takePrep (update (update R .sI (encodeNat z)) .sY ((encodeNat Y).drop (m * z)))) ((rem + 1) * (8 * z + 3 * m + 20))
  | 0, i, R, hiz, hZ, hI, hY, _, hA, hB, hT, _ => by
    have hzi : i = z := by omega
    subst hzi
    have hs1 : TM2.step C.wStmt (C.rcfgM .dropOuterCheck R) =
        some (C.rcfg0 (.copy1 .sZ .rA (.l2 (.main .dropOuterAfterZ))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpZ := C.run_copy0 .sZ .rA (.l2 (.main .dropOuterAfterZ)) (by decide) (by decide) (by decide) (encodeNat i) R hZ hA hT
    let R1 := update R .rA (encodeNat i)
    have hs2 : TM2.step C.wStmt (C.rcfgM .dropOuterAfterZ R1) =
        some (C.rcfg0 (.copy1 .sI .rB (.l2 (.main .dropOuterBody))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpI := C.run_copy0 .sI .rB (.l2 (.main .dropOuterBody)) (by decide) (by decide) (by decide) (encodeNat i) R1 (by simp [R1, hI]) (by simp [R1, hB]) (by simp [R1, hT])
    let R2 := update R1 .rB (encodeNat i)
    have hs3 : TM2.step C.wStmt (C.rcfgM .dropOuterBody R2) =
        some (C.rcfg0 (.leLoop true (.l2 (.main .takePrep)) (.l2 (.main .dropInnerPrep))) R2) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hle := C.run_leLoop (.l2 (.main .takePrep)) (.l2 (.main .dropInnerPrep)) (encodeNat i) (encodeNat i) true R2 (by simp [R2, R1]) (by simp [R2])
    have hleB : leBits true (encodeNat i) (encodeNat i) = true := by
      rw [leBits_true]; exact decide_eq_true le_rfl
    rw [if_pos hleB] at hle
    have heq : update (update R2 .rA []) .rB [] =
        update (update R .sI (encodeNat i)) .sY ((encodeNat Y).drop (m * i)) := by
      funext r; cases r <;> simp [R2, R1, hA, hB, hI, hY]
    rw [heq] at hle; have hlen := encodeNat_length_le_self i
    refine Run.widen (Run.chain (Run.next hs1 hcpZ) (Run.chain (Run.next hs2 hcpI) (Run.next hs3 hle))) ?_
    simp only [zero_add, one_mul]; omega
  | rem + 1, i, R, hiz, hZ, hI, hY, hM, hA, hB, hT, hUT => by
    have hs1 : TM2.step C.wStmt (C.rcfgM .dropOuterCheck R) =
        some (C.rcfg0 (.copy1 .sZ .rA (.l2 (.main .dropOuterAfterZ))) R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpZ := C.run_copy0 .sZ .rA (.l2 (.main .dropOuterAfterZ)) (by decide) (by decide) (by decide) (encodeNat z) R hZ hA hT
    let R1 := update R .rA (encodeNat z)
    have hs2 : TM2.step C.wStmt (C.rcfgM .dropOuterAfterZ R1) =
        some (C.rcfg0 (.copy1 .sI .rB (.l2 (.main .dropOuterBody))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpI := C.run_copy0 .sI .rB (.l2 (.main .dropOuterBody)) (by decide) (by decide) (by decide) (encodeNat i) R1 (by simp [R1, hI]) (by simp [R1, hB]) (by simp [R1, hT])
    let R2 := update R1 .rB (encodeNat i)
    have hs3 : TM2.step C.wStmt (C.rcfgM .dropOuterBody R2) =
        some (C.rcfg0 (.leLoop true (.l2 (.main .takePrep)) (.l2 (.main .dropInnerPrep))) R2) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hle := C.run_leLoop (.l2 (.main .takePrep)) (.l2 (.main .dropInnerPrep)) (encodeNat z) (encodeNat i) true R2 (by simp [R2, R1]) (by simp [R2])
    have hleB : leBits true (encodeNat z) (encodeNat i) = false := by
      rw [leBits_true, ofBitsLE_encodeNat, ofBitsLE_encodeNat]; exact decide_eq_false (by omega)
    rw [if_neg (by rw [hleB]; decide)] at hle
    let R3 := update (update R2 .rA []) .rB []
    have hs4 : TM2.step C.wStmt (C.rcfgM .dropInnerPrep R3) =
        some (C.rcfg0 (.copy1 .sM .uT1 (.l2 (.main .dropInnerLoop))) R3) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpM := C.run_copy0 .sM .uT1 (.l2 (.main .dropInnerLoop)) (by decide) (by decide) (by decide) (List.replicate m true) R3 (by simp [R3, R2, R1, hM]) (by simp [R3, R2, R1, hUT]) (by simp [R3, R2, R1, hT])
    let R4 := update R3 .uT1 (List.replicate m true)
    have hdin := C.run_dropInner m ((encodeNat Y).drop (m * i)) i R4 (by simp [R4]) (by simp [R4, R3, R2, R1, hY]) (by simp [R4, R3, R2, R1, hI]) (by simp [R4, R3, R2, R1, hT])
    have hdrop_mul : ((encodeNat Y).drop (m * i)).drop m = (encodeNat Y).drop (m * (i + 1)) := by
      rw [List.drop_drop, Nat.mul_succ, add_comm]
    rw [hdrop_mul] at hdin; let R5 := update (update (update R4 .uT1 []) .sY ((encodeNat Y).drop (m * (i + 1))))
      .sI (encodeNat (i + 1))
    have ih := C.run_dropOuter Y m z rem (i + 1) R5 (by omega) (by simp [R5, R4, R3, R2, R1, hZ]) (by simp [R5]) (by simp [R5]) (by simp [R5, R4, R3, R2, R1, hM]) (by simp [R5, R4, R3]) (by simp [R5, R4, R3]) (by simp [R5, R4, R3, R2, R1, hT]) (by simp [R5])
    have heq : update (update R5 .sI (encodeNat z)) .sY ((encodeNat Y).drop (m * z)) =
        update (update R .sI (encodeNat z)) .sY ((encodeNat Y).drop (m * z)) := by
      funext r; cases r <;> simp [R5, R4, R3, R2, R1, hA, hB, hUT]
    rw [heq] at ih; have hlenZ := encodeNat_length_le_self z
    have hlenI : (encodeNat i).length ≤ z := le_trans (encodeNat_length_le_self i) (by omega)
    have hstep1 := Run.chain (Run.next hs1 hcpZ) (Run.chain (Run.next hs2 hcpI) (Run.chain (Run.next hs3 hle) (Run.chain (Run.next hs4 hcpM) hdin)))
    refine Run.widen (Run.chain hstep1 ih) ?_
    simp only [List.length_replicate, Nat.add_mul, one_mul]; omega
private lemma run_takeLoop_aux (C : MachineCtx) : ∀ (rem : ℕ) (ys acc : List Bool) (R : Reg → List Bool), R .uT1 = List.replicate rem true → R .sY = ys → R .rT1 = acc → R .sDig = [] → C.Run (C.rcfgM .takeLoop R) (C.rcfgM .coinLoop (update (update (update (update R .uT1 []) .sY (ys.drop rem)) .rT1 []) .sDig (acc.reverse ++ ys.take rem))) (2 * rem + acc.length + 3)
  | 0, ys, acc, R, hUT, hY, hRT, hDig => by
    let R1 := update R .uT1 []
    have hs : TM2.step C.wStmt (C.rcfgM .takeLoop R) =
        some (C.rcfg0 (.moveRev .rT1 .sDig (.l2 (.main .coinLoop))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hUT, setO1, jump0, initVar, R1]
    have hmv := C.run_moveRev .rT1 .sDig (.l2 (.main .coinLoop)) (by decide) acc R1 (by simp [R1, hRT])
    have heq : update (update R1 .rT1 []) .sDig (acc.reverse ++ R1 .sDig) =
        update (update (update (update R .uT1 []) .sY (ys.drop 0)) .rT1 [])
          .sDig (acc.reverse ++ ys.take 0) := by
      funext r; cases r <;> simp [R1, hY, hDig]
    rw [heq] at hmv
    exact Run.widen (Run.next hs hmv) (by omega)
  | rem + 1, [], acc, R, hUT, hY, hRT, hDig => by
    let R1 := update (update R .uT1 (List.replicate rem true)) .sY []
    have hs : TM2.step C.wStmt (C.rcfgM .takeLoop R) = some (C.rcfgM .takeLoop R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hUT, hY, List.replicate_succ, setO1, setO2, jumpM, jump2, jump1, jump0, initVar, R1]
    have ih := C.run_takeLoop_aux rem [] acc R1 (by simp [R1]) (by simp [R1]) (by simp [R1, hRT]) (by simp [R1, hDig])
    have heq : update (update (update (update R1 .uT1 []) .sY ([].drop rem)) .rT1 [])
        .sDig (acc.reverse ++ [].take rem) =
        update (update (update (update R .uT1 []) .sY ([].drop (rem + 1))) .rT1 [])
          .sDig (acc.reverse ++ [].take (rem + 1)) := by
      funext r; cases r <;> simp [R1]
    rw [heq] at ih
    exact Run.widen (Run.next hs ih) (by omega)
  | rem + 1, b :: ys, acc, R, hUT, hY, hRT, hDig => by
    let R1 := update (update (update R .uT1 (List.replicate rem true)) .sY ys) .rT1 (b :: acc)
    have hs : TM2.step C.wStmt (C.rcfgM .takeLoop R) = some (C.rcfgM .takeLoop R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hUT, hY, hRT, List.replicate_succ, setO1, setO2, jumpM, jump2, jump1, jump0, initVar, R1]
    have ih := C.run_takeLoop_aux rem ys (b :: acc) R1 (by simp [R1]) (by simp [R1]) (by simp [R1]) (by simp [R1, hDig])
    have heq : update (update (update (update R1 .uT1 []) .sY (ys.drop rem)) .rT1 [])
        .sDig ((b :: acc).reverse ++ ys.take rem) =
        update (update (update (update R .uT1 []) .sY ((b :: ys).drop (rem + 1))) .rT1 [])
          .sDig (acc.reverse ++ (b :: ys).take (rem + 1)) := by
      funext r; cases r <;> simp [R1, List.append_assoc]
    rw [heq] at ih
    exact Run.widen (Run.next hs ih) (by simp; omega)
lemma run_takePrep (C : MachineCtx) (m : ℕ) (ys : List Bool) (R : Reg → List Bool) (hM : R .sM = List.replicate m true) (hY : R .sY = ys) (hUT : R .uT1 = []) (hRT : R .rT1 = []) (hDig : R .sDig = []) : C.Run (C.rcfgM .takePrep R) (C.rcfgM .coinLoop (update (update R .sY (ys.drop m)) .sDig (ys.take m))) (4 * m + 8) := by
  have hs : TM2.step C.wStmt (C.rcfgM .takePrep R) =
      some (C.rcfg0 (.copy1 .sM .uT1 (.l2 (.main .takeLoop))) R) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hcp := C.run_copy0 .sM .uT1 (.l2 (.main .takeLoop)) (by decide) (by decide) (by decide) (List.replicate m true) R hM hUT hRT
  let R1 := update R .uT1 (List.replicate m true)
  have htk := C.run_takeLoop_aux m ys [] R1 (by simp [R1]) (by simp [R1, hY]) (by simp [R1, hRT]) (by simp [R1, hDig])
  have heq : update (update (update (update R1 .uT1 []) .sY (ys.drop m)) .rT1 [])
      .sDig ([].reverse ++ ys.take m) =
      update (update R .sY (ys.drop m)) .sDig (ys.take m) := by
    funext r; cases r <;> simp [R1, hUT, hRT]
  rw [heq] at htk
  refine Run.widen (Run.chain (Run.next hs hcp) htk) ?_
  simp only [List.length_replicate, List.length_nil]; omega
def gLoadCfg (C : MachineCtx) (R : Reg → List Bool) (rs : List Bool) (acc : List (C.tmG.Γ C.tmG.k₀)) : C.WCfg :=
  ⟨some (Sum.inl (.l1 (.l2 (.main .coinLoadG2)))), C.initVar, C.mergeG (update R .rT1 rs) (update (fun _ => []) C.tmG.k₀ acc)⟩
private lemma run_coinLoadG2_aux (C : MachineCtx) (R : Reg → List Bool) (hRT : R .rT1 = []) : ∀ (rs : List Bool) (acc : List (C.tmG.Γ C.tmG.k₀)), C.Run (C.gLoadCfg R rs acc) (C.embedG R (initList C.tmG ((rs.reverse.map C.inG.invFun) ++ acc))) (rs.length + 1)
  | [], acc => by
    have hs : TM2.step C.wStmt (C.gLoadCfg R [] acc) =
        some (C.embedG R (initList C.tmG acc)) := by
      simp only [gLoadCfg, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeG, update_self, List.head?_nil, List.tail_nil, setO1, Option.isSome_none, Bool.cond_false, embedG, initList, initVar]
      congr 2; funext k; rcases k with (r | kg | _)
      · by_cases hr : r = .rT1 <;> simp_all
      · by_cases hk : kg = C.tmG.k₀
        · subst hk; simp
        · simp [hk]
      · rfl
    simpa using Run.once hs
  | b :: rs, acc => by
    have hs : TM2.step C.wStmt (C.gLoadCfg R (b :: rs) acc) =
        some (C.gLoadCfg R rs (C.inG.invFun b :: acc)) := by
      simp only [gLoadCfg, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeG, update_self, List.head?_cons, List.tail_cons, setO1, Option.isSome_some, Option.getD_some, Bool.cond_true, jumpM, jump2, jump1, jump0, initVar]
      congr 2; funext k; rcases k with (r | kg | _)
      · by_cases hr : r = .rT1 <;> simp [hr]
      · by_cases hk : kg = C.tmG.k₀ <;> simp [hk]
      · rfl
    have ih := C.run_coinLoadG2_aux R hRT rs (C.inG.invFun b :: acc)
    have hmap : (rs.reverse.map C.inG.invFun) ++ (C.inG.invFun b :: acc) =
        ((b :: rs).reverse.map C.inG.invFun) ++ acc := by
      simp [List.append_assoc]
    rw [hmap] at ih; simpa only [List.length_cons] using Run.next hs ih
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) : (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
lemma run_callG (C : MachineCtx) {G : ℕ → Bool} (Mg : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode G) (hTM : C.tmG = Mg.tm) (hIn : HEq C.inG Mg.inputAlphabet) (hOut : HEq C.outG Mg.outputAlphabet) (arg : ℕ) (R : Reg → List Bool) (hRT : R .rT1 = []) : C.Run (C.rcfgM .coinLoadG2 (update R .rT1 (encodeNat arg).reverse)) (C.rcfg0 (.inc1 .sJ (.l2 (.main .coinLoop))) (update R .sCoin (G arg :: R .sCoin))) ((encodeNat arg).length + Mg.time.eval (encodeNat arg).length + 2) := by
  cases Mg with | mk aux time outputsFun =>
  cases aux with | mk tmG inG outG =>
  dsimp only at hTM hIn hOut outputsFun ⊢; subst hTM; cases eq_of_heq hIn; cases eq_of_heq hOut
  have hstart : C.rcfgM .coinLoadG2 (update R .rT1 (encodeNat arg).reverse) =
      C.gLoadCfg R (encodeNat arg).reverse [] := by
    unfold rcfgM rcfg2 rcfg1 rcfg0 gLoadCfg
    congr 1; funext k; rcases k with (r | kg | _)
    · rfl
    · by_cases hk : kg = C.tmG.k₀ <;> simp [hk]
    · rfl
  have hld := C.run_coinLoadG2_aux R hRT (encodeNat arg).reverse []; rw [← hstart, List.reverse_reverse, List.append_nil] at hld; have hout := outputsFun arg
  have hsim : C.Run (C.embedG R (initList C.tmG ((encodeNat arg).map C.inG.invFun)))
      (C.embedG R (haltList C.tmG [C.outG.invFun (G arg)]))
      (time.eval (encodeNat arg).length) :=
    ⟨hout.steps, hout.steps_le_m, C.sim_tmG R hout.steps _ _ hout.evals_in_steps⟩
  have hk1 := haltList_stk_k1 C.tmG [C.outG.invFun (G arg)]
  have hafter : TM2.step C.wStmt (C.embedG R (haltList C.tmG [C.outG.invFun (G arg)])) =
      some (C.rcfg0 (.inc1 .sJ (.l2 (.main .coinLoop))) (update R .sCoin (G arg :: R .sCoin))) := by
    change TM2.step C.wStmt
      ⟨some (Sum.inl (.l1 (.l2 (.main .coinAfterG)))), C.initVar, C.mergeG R (haltList C.tmG [C.outG.invFun (G arg)]).stk⟩ = _
    simp only [wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeG, hk1, List.head?_cons, List.tail_cons, Option.map_some, Option.getD_some, jump0, initVar, rcfg0]
    congr 2; funext k; rcases k with (r | kg | _)
    · by_cases hr : r = .sCoin <;> simp [hr]
    · by_cases hk : kg = C.tmG.k₁
      · subst hk; simp
      · simp [haltList, hk]
    · rfl
  refine Run.widen (Run.chain hld (Run.chain hsim (Run.once hafter))) ?_
  simp only [List.length_reverse]; omega
lemma run_coinLoop (C : MachineCtx) {G : ℕ → Bool} (Mg : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode G) (hTM : C.tmG = Mg.tm) (hIn : HEq C.inG Mg.inputAlphabet) (hOut : HEq C.outG Mg.outputAlphabet) (x z m B : ℕ) (hxB : (encodeNat x).length ≤ B) (hzB : (encodeNat z).length ≤ B) (hmB : m ≤ B) : ∀ (rem j : ℕ) (R : Reg → List Bool), j + rem = m → R .sX = encodeNat x → R .sZ = encodeNat z → R .sM = List.replicate rem true → R .sJ = encodeNat j → R .sCoin = ((List.range j).map (fun t => G (Nat.pair x (Nat.pair z t)))).reverse → R .rA = [] → R .rB = [] → R .rT1 = [] → R .rM1 = [] → R .rM2 = [] → R .rP1 = [] → R .rP2 = [] → C.Run (C.rcfgM .coinLoop R) (C.rcfgM .finalAfterMoveCoin (update (update (update (update R .sM []) .sJ (encodeNat m)) .sCoin []) .rA ((List.range m).map (fun t => G (Nat.pair x (Nat.pair z t)))))) ((rem + 1) * (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)))
  | 0, j, R, hjm, _, _, hsM, hsJ, hsCoin, hA, _, _, _, _, _, _ => by
    have hjm' : j = m := by omega
    subst hjm'; let R1 := update R .sM []
    have hs : TM2.step C.wStmt (C.rcfgM .coinLoop R) =
        some (C.rcfg0 (.moveRev .sCoin .rA (.l2 (.main .finalAfterMoveCoin))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hsM, setO1, jump0, initVar, R1]
    have hmv := C.run_moveRev .sCoin .rA (.l2 (.main .finalAfterMoveCoin)) (by decide) (((List.range j).map (fun t => G (Nat.pair x (Nat.pair z t)))).reverse) R1 (by simp [R1, hsCoin])
    have heq : update (update R1 .sCoin []) .rA
        ((((List.range j).map (fun t => G (Nat.pair x (Nat.pair z t)))).reverse).reverse ++ R1 .rA) =
        update (update (update (update R .sM []) .sJ (encodeNat j)) .sCoin [])
          .rA ((List.range j).map (fun t => G (Nat.pair x (Nat.pair z t)))) := by
      funext r; cases r <;> simp [R1, hA, hsJ]
    rw [heq] at hmv
    refine Run.widen (Run.next hs hmv) ?_
    simp only [List.length_reverse, List.length_map, List.length_range, zero_add, one_mul]
    nlinarith
  | rem + 1, j, R, hjm, hsX, hsZ, hsM, hsJ, hsCoin, hA, hB, hRT, hM1, hM2, hP1, hP2 => by
    let p1 := Nat.pair z j; let argG := Nat.pair x p1
    have hjB : (encodeNat j).length ≤ B := le_trans (encodeNat_length_le_self j) (by omega)
    have hx_lt : x < 2 ^ B := by
      have h := ofBitsLE_lt_two_pow (encodeNat x); rw [ofBitsLE_encodeNat] at h
      exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hxB)
    have hz_lt : z < 2 ^ B := by
      have h := ofBitsLE_lt_two_pow (encodeNat z); rw [ofBitsLE_encodeNat] at h
      exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hzB)
    have hj_lt : j < 2 ^ B :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have hp1_lt : p1 < 2 ^ (2 * B) := pair_lt_two_pow hz_lt hj_lt; have hp1_len : (encodeNat p1).length ≤ 2 * B := encodeNat_length_le_of_lt_two_pow _ _ hp1_lt; have hx_lt2 : x < 2 ^ (2 * B) :=
      lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have harg_lt : argG < 2 ^ (4 * B) := by
      have h := pair_lt_two_pow hx_lt2 hp1_lt
      rwa [show 2 * (2 * B) = 4 * B by ring] at h
    have harg_len : (encodeNat argG).length ≤ 4 * B :=
      encodeNat_length_le_of_lt_two_pow _ _ harg_lt
    let R1 := update R .sM (List.replicate rem true)
    have hs1 : TM2.step C.wStmt (C.rcfgM .coinLoop R) =
        some (C.rcfg0 (.copy1 .sZ .rA (.l2 (.main .coinAfterCopyZ))) R1) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hsM, List.replicate_succ, setO1, jump0, initVar, R1]
    have hcpZ := C.run_copy0 .sZ .rA (.l2 (.main .coinAfterCopyZ)) (by decide) (by decide) (by decide) (encodeNat z) R1 (by simp [R1, hsZ]) (by simp [R1, hA]) (by simp [R1, hRT])
    let R2 := update R1 .rA (encodeNat z)
    have hs2 : TM2.step C.wStmt (C.rcfgM .coinAfterCopyZ R2) =
        some (C.rcfg0 (.copy1 .sJ .rB (.l2 (.main .coinAfterCopyJ))) R2) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpJ := C.run_copy0 .sJ .rB (.l2 (.main .coinAfterCopyJ)) (by decide) (by decide) (by decide) (encodeNat j) R2 (by simp [R2, R1, hsJ]) (by simp [R2, R1, hB]) (by simp [R2, R1, hRT])
    let R3 := update R2 .rB (encodeNat j)
    have hs3 : TM2.step C.wStmt (C.rcfgM .coinAfterCopyJ R3) =
        some (C.rcfg2 (.pairStart .coinAfterPairZJ) R3) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump2, jump1, jump0, initVar]
    have hpr1 := C.run_pairStart .coinAfterPairZJ R3 (by simp [R3, R2, R1, hRT]) (by simp [R3, R2, R1, hM1]) (by simp [R3, R2, R1, hM2]) (by simp [R3, R2, R1, hP1]) (by simp [R3, R2, R1, hP2])
    have hR3A : R3 .rA = encodeNat z := by simp [R3, R2]
    have hR3B : R3 .rB = encodeNat j := by simp [R3]
    dsimp only at hpr1; rw [hR3A, hR3B, ofBitsLE_encodeNat, ofBitsLE_encodeNat] at hpr1; let R4 := update (update R3 .rB []) .rA (encodeNat p1)
    have hs4 : TM2.step C.wStmt (C.rcfgM .coinAfterPairZJ R4) =
        some (C.rcfg0 (.move1 .rA .rB (.l2 (.main .coinAfterCopyXPrep))) R4) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hmv1 := C.run_move0 .rA .rB (.l2 (.main .coinAfterCopyXPrep)) (by decide) (by decide) (by decide) (encodeNat p1) R4 (by simp [R4]) (by simp [R4]) (by simp [R4, R3, R2, R1, hRT])
    let R5 := update (update R4 .rA []) .rB (encodeNat p1)
    have hs5 : TM2.step C.wStmt (C.rcfgM .coinAfterCopyXPrep R5) =
        some (C.rcfg0 (.copy1 .sX .rA (.l2 (.main .coinAfterCopyX))) R5) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hcpX := C.run_copy0 .sX .rA (.l2 (.main .coinAfterCopyX)) (by decide) (by decide) (by decide) (encodeNat x) R5 (by simp [R5, R4, R3, R2, R1, hsX]) (by simp [R5]) (by simp [R5, R4, R3, R2, R1, hRT])
    let R6 := update R5 .rA (encodeNat x)
    have hs6 : TM2.step C.wStmt (C.rcfgM .coinAfterCopyX R6) =
        some (C.rcfg2 (.pairStart .coinAfterPairXZJ) R6) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump2, jump1, jump0, initVar]
    have hpr2 := C.run_pairStart .coinAfterPairXZJ R6 (by simp [R6, R5, R4, R3, R2, R1, hRT]) (by simp [R6, R5, R4, R3, R2, R1, hM1]) (by simp [R6, R5, R4, R3, R2, R1, hM2]) (by simp [R6, R5, R4, R3, R2, R1, hP1]) (by simp [R6, R5, R4, R3, R2, R1, hP2])
    have hR6A : R6 .rA = encodeNat x := by simp [R6]
    have hR6B : R6 .rB = encodeNat p1 := by simp [R6, R5]
    dsimp only at hpr2; rw [hR6A, hR6B, ofBitsLE_encodeNat, ofBitsLE_encodeNat] at hpr2; let R7 := update (update R6 .rB []) .rA (encodeNat argG)
    have hs7 : TM2.step C.wStmt (C.rcfgM .coinAfterPairXZJ R7) =
        some (C.rcfg0 (.moveRev .rA .rT1 (.l2 (.main .coinLoadG2))) R7) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
    have hmv2 := C.run_moveRev .rA .rT1 (.l2 (.main .coinLoadG2)) (by decide) (encodeNat argG) R7 (by simp [R7])
    have hR7T : R7 .rT1 = [] := by simp [R7, R6, R5, R4, R3, R2, R1, hRT]
    rw [hR7T, List.append_nil] at hmv2; let R_base := update R7 .rA []
    have hcg := C.run_callG Mg hTM hIn hOut argG R_base (by simp [R_base, hR7T])
    let R8 := update R_base .sCoin (G argG :: R_base .sCoin)
    have hinc := C.run_inc1 .sJ (.l2 (.main .coinLoop)) (by decide) R8 (by simp [R8, R_base, hR7T])
    have hR8J : R8 .sJ = encodeNat j := by simp [R8, R_base, R7, R6, R5, R4, R3, R2, R1, hsJ]
    rw [hR8J, incBits_encodeNat] at hinc; let R9 := update R8 .sJ (encodeNat (j + 1))
    have hR9Coin : R9 .sCoin =
        ((List.range (j + 1)).map (fun t => G (Nat.pair x (Nat.pair z t)))).reverse := by
      simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hsCoin, List.range_succ, argG, p1]
    have ih := C.run_coinLoop Mg hTM hIn hOut x z m B hxB hzB hmB rem (j + 1) R9 (by omega) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hsX]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hsZ]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1]) (by simp [R9]) hR9Coin (by simp [R9, R8, R_base]) (by simp [R9, R8, R_base, R7]) (by simp [R9, R8, R_base, hR7T]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hM1]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hM2]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hP1]) (by simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hP2])
    have heq : update (update (update (update R9 .sM []) .sJ (encodeNat m)) .sCoin [])
        .rA ((List.range m).map (fun t => G (Nat.pair x (Nat.pair z t)))) =
        update (update (update (update R .sM []) .sJ (encodeNat m)) .sCoin [])
          .rA ((List.range m).map (fun t => G (Nat.pair x (Nat.pair z t)))) := by
      funext r; cases r <;> simp [R9, R8, R_base, R7, R6, R5, R4, R3, R2, R1, hB, hRT]
    rw [heq] at ih; have htimeG : Mg.time.eval (encodeNat argG).length ≤ Mg.time.eval (4 * B) :=
      poly_eval_mono Mg.time harg_len
    have hiter := Run.chain (Run.next hs1 hcpZ) (Run.chain (Run.next hs2 hcpJ) (Run.chain (Run.next hs3 hpr1) (Run.chain (Run.next hs4 hmv1) (Run.chain (Run.next hs5 hcpX) (Run.chain (Run.next hs6 hpr2) (Run.chain (Run.next hs7 hmv2) (Run.chain hcg hinc)))))))
    have hiter_w : C.Run (C.rcfgM .coinLoop R) (C.rcfgM .coinLoop R9)
        (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)) := by
      refine Run.widen hiter ?_
      have hcost : 2 * (encodeNat z).length + 2 + 1 +
          (2 * (encodeNat j).length + 2 + 1 + (55 * ((encodeNat z).length + (encodeNat j).length + 4) ^ 2 + 1 + (2 * (encodeNat p1).length + 2 + 1 + (2 * (encodeNat x).length + 2 + 1 + (55 * ((encodeNat x).length + (encodeNat p1).length + 4) ^ 2 + 1 + ((encodeNat argG).length + 1 + 1 + ((encodeNat argG).length + Mg.time.eval (encodeNat argG).length + 2 + (2 * (encodeNat j).length + 2)))))))) ≤
          800 * (B + 4) ^ 2 + Mg.time.eval (4 * B) := by
        have h1 : (encodeNat z).length + (encodeNat j).length + 4 ≤ 2 * B + 4 := by omega
        have h2 : (encodeNat x).length + (encodeNat p1).length + 4 ≤ 3 * B + 4 := by omega
        have hsq1 : ((encodeNat z).length + (encodeNat j).length + 4) ^ 2 ≤ (2 * B + 4) ^ 2 :=
          Nat.pow_le_pow_left h1 2
        have hsq2 : ((encodeNat x).length + (encodeNat p1).length + 4) ^ 2 ≤ (3 * B + 4) ^ 2 :=
          Nat.pow_le_pow_left h2 2
        have hring : 55 * (2 * B + 4) ^ 2 + 55 * (3 * B + 4) ^ 2 + 24 * B + 30 ≤
            800 * (B + 4) ^ 2 := by nlinarith
        omega
      exact hcost
    refine Run.widen (Run.chain hiter_w ih) ?_
    simp only [Nat.add_mul, one_mul]; omega
lemma run_finalDrain (C : MachineCtx) (B : ℕ) (vs : List Bool) : ∀ (rem : ℕ) (idx : Fin (allRegs.length + 1)) (R : Reg → List Bool), idx.val + rem = allRegs.length → R .rT1 = vs → (∀ j < idx.val, ∀ h : j < allRegs.length, allRegs[j]'h ≠ .rT1 → R (allRegs[j]'h) = []) → (∀ r, (R r).length ≤ B) → C.Run (C.rcfgM (.finalDrain idx) R) (C.rcfgM .finalLoadV2 (update (fun _ => []) .rT1 vs)) ((rem + 1) * (B + 3))
  | 0, idx, R, hrem, hvs, hprev, _ => by
    have hge : ¬ (idx.val < allRegs.length) := by omega
    have hReq : R = update (fun _ => []) .rT1 vs := by
      funext r
      by_cases hr : r = .rT1
      · subst hr; simp [hvs]
      · rw [update_of_ne hr]
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (mem_allRegs r)
        rw [← hget]
        exact hprev j (by omega) hj (by rwa [hget])
    rw [← hReq]
    have hs : TM2.step C.wStmt (C.rcfgM (.finalDrain idx) R) =
        some (C.rcfgM .finalLoadV2 R) := by
      simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hge, jumpM, jump2, jump1, jump0, initVar]
    exact Run.widen (Run.once hs) (by omega)
  | rem + 1, idx, R, hrem, hvs, hprev, hB => by
    have hlt : idx.val < allRegs.length := by omega
    let r0 := allRegs[idx.val]'hlt
    by_cases hr0 : r0 = .rT1
    · have hs : TM2.step C.wStmt (C.rcfgM (.finalDrain idx) R) =
          some (C.rcfgM (.finalDrain ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩) R) := by
        have hbeq : (allRegs[idx.val]'hlt == .rT1) = true := beq_iff_eq.mpr hr0; simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hlt, hbeq, jumpM, jump2, jump1, jump0, initVar]
      have ih := C.run_finalDrain B vs rem ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ R (by simp; omega) hvs
        (fun j hj hja hne => by
          have hjne : j ≠ idx.val := fun e => hne (by subst e; exact hr0)
          exact hprev j (by simp at hj; omega) hja hne)
        hB
      refine Run.widen (Run.next hs ih) ?_
      simp only [Nat.add_mul, one_mul]; omega
    · have hs : TM2.step C.wStmt (C.rcfgM (.finalDrain idx) R) =
          some (C.rcfg0 (.clear r0 (.l2 (.main (.finalDrain ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩)))) R) := by
        have hbeq : (allRegs[idx.val]'hlt == .rT1) = false := beq_eq_false_iff_ne.mpr hr0; simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, hlt, hbeq, jump0, initVar, r0]
      have hcl := C.run_clear r0 (.l2 (.main (.finalDrain ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩))) (R r0) R rfl; let R1 := update R r0 []
      have ih := C.run_finalDrain B vs rem ⟨idx.val + 1, Nat.succ_lt_succ hlt⟩ R1 (by simp; omega) (by simp [R1, Ne.symm hr0, hvs])
        (fun j hj hja hne => by
          by_cases he : allRegs[j]'hja = r0
          · simp [R1, he]
          · have hjne : j ≠ idx.val := fun e => he (by subst e; rfl)
            simp [R1, he, hprev j (by simp at hj; omega) hja hne])
        (fun r => by by_cases he : r = r0 <;> simp [R1, he, hB r])
      have hr0_len : (R r0).length ≤ B := hB r0
      refine Run.widen (Run.chain (Run.next hs hcl) ih) ?_
      simp only [Nat.add_mul, one_mul]; omega
def vLoadCfg (C : MachineCtx) (rs : List Bool) (acc : List (C.tmV.Γ C.tmV.k₀)) : C.WCfg :=
  ⟨some (Sum.inl (.l1 (.l2 (.main .finalLoadV2)))), C.initVar, C.mergeV (update (fun _ => []) .rT1 rs) (update (fun _ => []) C.tmV.k₀ acc)⟩
private lemma run_finalLoadV2_aux (C : MachineCtx) : ∀ (rs : List Bool) (acc : List (C.tmV.Γ C.tmV.k₀)), C.Run (C.vLoadCfg rs acc) (C.embedV (fun _ => []) (initList C.tmV ((rs.reverse.map C.inV.invFun) ++ acc))) (rs.length + 1)
  | [], acc => by
    have hs : TM2.step C.wStmt (C.vLoadCfg [] acc) =
        some (C.embedV (fun _ => []) (initList C.tmV acc)) := by
      simp only [vLoadCfg, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeV, update_self, List.head?_nil, List.tail_nil, setO1, Option.isSome_none, Bool.cond_false, embedV, initList, initVar]
      congr 2; funext k; rcases k with (r | _ | kv)
      · by_cases hr : r = .rT1 <;> simp [hr]
      · rfl
      · by_cases hk : kv = C.tmV.k₀
        · subst hk; simp
        · simp [hk]
    simpa using Run.once hs
  | b :: rs, acc => by
    have hs : TM2.step C.wStmt (C.vLoadCfg (b :: rs) acc) =
        some (C.vLoadCfg rs (C.inV.invFun b :: acc)) := by
      simp only [vLoadCfg, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeV, update_self, List.head?_cons, List.tail_cons, setO1, Option.isSome_some, Option.getD_some, Bool.cond_true, jumpM, jump2, jump1, jump0, initVar]
      congr 2; funext k; rcases k with (r | _ | kv)
      · by_cases hr : r = .rT1 <;> simp [hr]
      · rfl
      · by_cases hk : kv = C.tmV.k₀
        · subst hk; simp
        · simp [hk]
    have ih := C.run_finalLoadV2_aux rs (C.inV.invFun b :: acc)
    have hmap : (rs.reverse.map C.inV.invFun) ++ (C.inV.invFun b :: acc) =
        ((b :: rs).reverse.map C.inV.invFun) ++ acc := by
      simp [List.append_assoc]
    rw [hmap] at ih; simpa only [List.length_cons] using Run.next hs ih
lemma run_callV (C : MachineCtx) {V : ℕ → Bool} (Mv : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) (hTM : C.tmV = Mv.tm) (hIn : HEq C.inV Mv.inputAlphabet) (hOut : HEq C.outV Mv.outputAlphabet) (arg : ℕ) : C.Run (C.rcfgM .finalLoadV2 (update (fun _ => []) .rT1 (encodeNat arg).reverse)) (haltList C.wTM [V arg]) ((encodeNat arg).length + Mv.time.eval (encodeNat arg).length + 2) := by
  cases Mv with | mk aux time outputsFun =>
  cases aux with | mk tmV inV outV =>
  dsimp only at hTM hIn hOut outputsFun ⊢; subst hTM; cases eq_of_heq hIn; cases eq_of_heq hOut
  have hstart : C.rcfgM .finalLoadV2 (update (fun _ => []) .rT1 (encodeNat arg).reverse) =
      C.vLoadCfg (encodeNat arg).reverse [] := by
    unfold rcfgM rcfg2 rcfg1 rcfg0 vLoadCfg
    congr 1; funext k; rcases k with (r | _ | kv)
    · rfl
    · rfl
    · by_cases hk : kv = C.tmV.k₀ <;> simp [hk]
  have hld := C.run_finalLoadV2_aux (encodeNat arg).reverse []; rw [← hstart, List.reverse_reverse, List.append_nil] at hld; have hout := outputsFun arg
  have hsim : C.Run (C.embedV (fun _ => []) (initList C.tmV ((encodeNat arg).map C.inV.invFun)))
      (C.embedV (fun _ => []) (haltList C.tmV [C.outV.invFun (V arg)]))
      (time.eval (encodeNat arg).length) :=
    ⟨hout.steps, hout.steps_le_m, C.sim_tmV (fun _ => []) hout.steps _ _ hout.evals_in_steps⟩
  have hk1 := haltList_stk_k1 C.tmV [C.outV.invFun (V arg)]
  have hafter : TM2.step C.wStmt
      (C.embedV (fun _ => []) (haltList C.tmV [C.outV.invFun (V arg)])) =
      some (haltList C.wTM [V arg]) := by
    change TM2.step C.wStmt
      ⟨some (Sum.inl (.l1 (.l2 (.main .finalAfterV)))), C.initVar, C.mergeV (fun _ => []) (haltList C.tmV [C.outV.invFun (V arg)]).stk⟩ = _
    simp only [wStmt, stmtL0, stmtL1, stmtL2, stmtMain, TM2.step, TM2.stepAux, mergeV, hk1, List.head?_cons, List.tail_cons, Option.map_some, Option.getD_some, initVar]
    congr 1; unfold haltList; dsimp [wTM]; congr 1
    funext k; rcases k with (r | _ | kv)
    · cases r <;> simp
    · rfl
    · by_cases hk : kv = C.tmV.k₁
      · subst hk; simp
      · simp [hk]
  refine Run.widen (Run.chain hld (Run.chain hsim (Run.once hafter))) ?_
  simp only [List.length_reverse]; omega
private lemma quad_le_cube (B : ℕ) : (B + 2) * (2 * B + 6) ≤ (B + 6) ^ 3 := by
  calc (B + 2) * (2 * B + 6)
      ≤ 6 * (B + 6) ^ 2 := by nlinarith
    _ ≤ (B + 6) * (B + 6) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (B + 6) ^ 3 := by ring
private lemma sq_le_cube (B : ℕ) : (B + 6) ^ 2 ≤ (B + 6) ^ 3 := by
  calc (B + 6) ^ 2 = 1 * (B + 6) ^ 2 := by ring
    _ ≤ (B + 6) * (B + 6) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (B + 6) ^ 3 := by ring
private lemma drain23_le_cube (B : ℕ) : 23 * (B + 3) ≤ 100 * (B + 6) ^ 3 := by
  calc 23 * (B + 3) ≤ 100 * (B + 6) ^ 2 := by nlinarith
    _ ≤ 100 * (B + 6) ^ 3 := Nat.mul_le_mul_left _ (sq_le_cube B)
private lemma drop_le_sq (z m B : ℕ) (hz : z ≤ B) (hm : m ≤ B) : (z + 1) * (8 * z + 3 * m + 20) ≤ 12 * (B + 6) ^ 2 := by
  calc (z + 1) * (8 * z + 3 * m + 20)
      ≤ (B + 1) * (11 * B + 20) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 12 * (B + 6) ^ 2 := by nlinarith
private lemma coin800_le_cube (B : ℕ) : (B + 1) * 800 * (B + 4) ^ 2 ≤ 800 * (B + 6) ^ 3 := by
  have h1 : (B + 4) ^ 2 ≤ (B + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc (B + 1) * 800 * (B + 4) ^ 2
      = 800 * ((B + 1) * (B + 4) ^ 2) := by ring
    _ ≤ 800 * ((B + 6) * (B + 6) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) h1)
    _ = 800 * (B + 6) ^ 3 := by ring
def unpairReg (x Y z : ℕ) : Reg → List Bool
  | .sX => encodeNat x | .sY => encodeNat Y | .sZ => encodeNat z
  | .rA => encodeNat x | _ => []
def prefixReg (x Y z n K : ℕ) : Reg → List Bool
  | .sX => encodeNat x | .sY => encodeNat Y | .sZ => encodeNat z
  | .uN => List.replicate n true | .sK => encodeNat K | _ => []
private lemma run_prefix_unpair (C : MachineCtx) (w B : ℕ) (hL_B : (encodeNat w).length ≤ B) : let x := w.unpair.1
    let Y := w.unpair.2.unpair.1; let z := w.unpair.2.unpair.2
    C.Run (initList C.wTM (encodeNat w))
      (C.rcfgM .buildUN (unpairReg x Y z))
      (75 * (B + 6) ^ 2) := by
  intro x Y z
  let yz := w.unpair.2; have hn_B : (encodeNat x).length ≤ B := le_trans (encodeNat_length_mono (Nat.unpair_left_le w)) hL_B
  have hYZ_B : (encodeNat yz).length ≤ B := le_trans (encodeNat_length_mono (Nat.unpair_right_le w)) hL_B; have hY_B : (encodeNat Y).length ≤ B :=
    le_trans (encodeNat_length_mono (le_trans (Nat.unpair_left_le yz) (Nat.unpair_right_le w))) hL_B
  have hZ_B : (encodeNat z).length ≤ B :=
    le_trans (encodeNat_length_mono (le_trans (Nat.unpair_right_le yz) (Nat.unpair_right_le w))) hL_B
  let R0 : Reg → List Bool := update (fun _ => []) .inp (encodeNat w)
  have hinit : initList C.wTM (encodeNat w) = C.rcfgM .start R0 := by
    unfold initList rcfgM rcfg2 rcfg1 rcfg0
    congr 1; funext k; rcases k with (r | _ | _); (cases r <;> rfl); rfl; rfl
  rw [hinit]
  have hs0 : TM2.step C.wStmt (C.rcfgM .start R0) =
      some (C.rcfg0 (.move1 .inp .rA (.l2 (.main .afterMoveW))) R0) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hm0 := C.run_move0 .inp .rA (.l2 (.main .afterMoveW)) (by decide) (by decide) (by decide) (encodeNat w) R0 (by simp [R0]) (by simp [R0]) (by simp [R0])
  let R1 := update (update R0 .inp []) .rA (encodeNat w)
  have hs1 : TM2.step C.wStmt (C.rcfgM .afterMoveW R1) =
      some (C.rcfg1 (.unpairStart (.main .afterUnpairW)) R1) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump1, jump0, initVar]
  have hunp1 := C.run_unpairStart (.main .afterUnpairW) R1 (by simp [R1, R0]) (by simp [R1, R0]) (by simp [R1, R0]) (by simp [R1, R0]) (by simp [R1, R0])
  have hR1A : R1 .rA = encodeNat w := by simp [R1]
  dsimp only at hunp1; rw [hR1A, ofBitsLE_encodeNat] at hunp1; let R2 := update (update R1 .rA (encodeNat x)) .rB (encodeNat yz)
  have hs2 : TM2.step C.wStmt (C.rcfgM .afterUnpairW R2) =
      some (C.rcfg0 (.move1 .rA .sX (.l2 (.main .afterMoveX))) R2) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hm2 := C.run_move0 .rA .sX (.l2 (.main .afterMoveX)) (by decide) (by decide) (by decide) (encodeNat x) R2 (by simp [R2]) (by simp [R2, R1, R0]) (by simp [R2, R1, R0])
  let R3 := update (update R2 .rA []) .sX (encodeNat x)
  have hs3 : TM2.step C.wStmt (C.rcfgM .afterMoveX R3) =
      some (C.rcfg0 (.move1 .rB .rA (.l2 (.main .afterMoveYZ))) R3) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hm3 := C.run_move0 .rB .rA (.l2 (.main .afterMoveYZ)) (by decide) (by decide) (by decide) (encodeNat yz) R3 (by simp [R3, R2]) (by simp [R3]) (by simp [R3, R2, R1, R0])
  let R4 := update (update R3 .rB []) .rA (encodeNat yz)
  have hs4 : TM2.step C.wStmt (C.rcfgM .afterMoveYZ R4) =
      some (C.rcfg1 (.unpairStart (.main .afterUnpairYZ)) R4) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump1, jump0, initVar]
  have hunp2 := C.run_unpairStart (.main .afterUnpairYZ) R4 (by simp [R4]) (by simp [R4, R3, R2, R1, R0]) (by simp [R4, R3, R2, R1, R0]) (by simp [R4, R3, R2, R1, R0]) (by simp [R4, R3, R2, R1, R0])
  have hR4A : R4 .rA = encodeNat yz := by simp [R4]
  dsimp only at hunp2; rw [hR4A, ofBitsLE_encodeNat] at hunp2; let R5 := update (update R4 .rA (encodeNat Y)) .rB (encodeNat z)
  have hs5 : TM2.step C.wStmt (C.rcfgM .afterUnpairYZ R5) =
      some (C.rcfg0 (.move1 .rA .sY (.l2 (.main .afterMoveY))) R5) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hm5 := C.run_move0 .rA .sY (.l2 (.main .afterMoveY)) (by decide) (by decide) (by decide) (encodeNat Y) R5 (by simp [R5]) (by simp [R5, R4, R3, R2, R1, R0]) (by simp [R5, R4, R3, R2, R1, R0])
  let R6 := update (update R5 .rA []) .sY (encodeNat Y)
  have hs6 : TM2.step C.wStmt (C.rcfgM .afterMoveY R6) =
      some (C.rcfg0 (.move1 .rB .sZ (.l2 (.main .afterMoveZ))) R6) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hm6 := C.run_move0 .rB .sZ (.l2 (.main .afterMoveZ)) (by decide) (by decide) (by decide) (encodeNat z) R6 (by simp [R6, R5]) (by simp [R6, R5, R4, R3, R2, R1, R0]) (by simp [R6, R5, R4, R3, R2, R1, R0])
  let R7 := update (update R6 .rB []) .sZ (encodeNat z)
  have hs7 : TM2.step C.wStmt (C.rcfgM .afterMoveZ R7) =
      some (C.rcfg0 (.copy1 .sX .rA (.l2 (.main .buildUN))) R7) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hcp7 := C.run_copy0 .sX .rA (.l2 (.main .buildUN)) (by decide) (by decide) (by decide) (encodeNat x) R7 (by simp [R7, R6, R5, R4, R3]) (by simp [R7, R6]) (by simp [R7, R6, R5, R4, R3, R2, R1, R0])
  have hR8 : update R7 .rA (encodeNat x) = unpairReg x Y z := by
    funext r; cases r <;> simp [unpairReg, R7, R6, R5, R4, R3, R2, R1, R0]
  rw [hR8] at hcp7
  have hch := Run.chain (Run.next hs0 hm0) (Run.chain (Run.next hs1 hunp1) (Run.chain (Run.next hs2 hm2) (Run.chain (Run.next hs3 hm3) (Run.chain (Run.next hs4 hunp2) (Run.chain (Run.next hs5 hm5) (Run.chain (Run.next hs6 hm6) (Run.next hs7 hcp7)))))))
  refine Run.widen hch ?_
  have hsq1 : ((encodeNat w).length + 5) ^ 2 ≤ (B + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : ((encodeNat yz).length + 5) ^ 2 ≤ (B + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : 14 * B + 30 ≤ 15 * (B + 6) ^ 2 := by
    calc 14 * B + 30 ≤ 15 * (B + 6) := by omega
      _ ≤ 15 * ((B + 6) * (B + 6)) := Nat.mul_le_mul_left 15 (Nat.le_mul_self _)
      _ = 15 * (B + 6) ^ 2 := by ring
  omega
lemma run_prefix (C : MachineCtx) (w B : ℕ) (hL_B : (encodeNat w).length ≤ B) (hK1_B : C.kPoly.eval ((encodeNat w.unpair.1).length + 1) ≤ B) (hK_B : C.kPoly.eval (encodeNat w.unpair.1).length ≤ B) : let x := w.unpair.1
    let Y := w.unpair.2.unpair.1; let z := w.unpair.2.unpair.2; let n := (encodeNat x).length; let K := C.kPoly.eval n
    C.Run (initList C.wTM (encodeNat w))
      (C.rcfg1 (if leBits true (encodeNat K) (encodeNat z) then
          .l2 (.main (.shortCircuitDrain ⟨0, Nat.zero_lt_succ _⟩))
        else .l2 (.main (.polyP ⟨0, Nat.zero_lt_succ _⟩))) (prefixReg x Y z n K))
      ((C.kLen + 100) * (B + 6) ^ 3) := by
  intro x Y z n K
  have hn_B : (encodeNat x).length ≤ B := le_trans (encodeNat_length_mono (Nat.unpair_left_le w)) hL_B; have hZ_B : (encodeNat z).length ≤ B :=
    le_trans (encodeNat_length_mono (le_trans (Nat.unpair_right_le w.unpair.2) (Nat.unpair_right_le w))) hL_B
  have hlenK_B : (encodeNat K).length ≤ B := le_trans (encodeNat_length_le_self K) hK_B; have h1 := C.run_prefix_unpair w B hL_B; dsimp only at h1; let R8 := unpairReg x Y z
  have hbUN := C.run_buildUN (encodeNat x) 0 R8 rfl rfl; let R9 := update (update R8 .rA []) .uN (List.replicate n true)
  have hpK := C.run_polyK n R9 (by simp [R9]) rfl rfl rfl
  let R10 := update R9 .uAcc (List.replicate K true)
  have hkB := C.run_kToBin K K 0 R10 (by omega) (by simp [R10]) rfl (by simp [R10, R9]) rfl
  let R11 := update (update (update R10 .uAcc []) .sK (encodeNat K)) .rA (encodeNat K)
  have hs11 : TM2.step C.wStmt (C.rcfgM .afterCopyK R11) =
      some (C.rcfg0 (.copy1 .sZ .rB (.l2 (.main .afterCopyZ1))) R11) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hcp11 := C.run_copy0 .sZ .rB (.l2 (.main .afterCopyZ1)) (by decide) (by decide) (by decide) (encodeNat z) R11 rfl rfl rfl
  let R12 := update R11 .rB (encodeNat z)
  have hs12 : TM2.step C.wStmt (C.rcfgM .afterCopyZ1 R12) =
      some (C.rcfg0 (.leLoop true (.l2 (.main (.shortCircuitDrain ⟨0, Nat.zero_lt_succ _⟩))) (.l2 (.main (.polyP ⟨0, Nat.zero_lt_succ _⟩)))) R12) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hle12 := C.run_leLoop (.l2 (.main (.shortCircuitDrain ⟨0, Nat.zero_lt_succ _⟩))) (.l2 (.main (.polyP ⟨0, Nat.zero_lt_succ _⟩))) (encodeNat K) (encodeNat z) true R12 (by simp [R12, R11]) (by simp [R12])
  have hR13 : update (update R12 .rA []) .rB [] = prefixReg x Y z n K := by
    funext r; cases r <;> simp [prefixReg, unpairReg, R12, R11, R10, R9, R8]
  rw [hR13] at hle12; have hch := Run.chain h1 (Run.chain hbUN (Run.chain hpK (Run.chain hkB (Run.chain (Run.next hs11 hcp11) (Run.next hs12 hle12)))))
  refine Run.widen hch ?_
  have hK1_B' : C.kPoly.eval (n + 1) ≤ B := hK1_B; have hK_B' : K ≤ B := hK_B
  have hpk_le : (C.kLen + 1) * ((C.kPoly.eval (n + 1) + 2) * (2 * n + 6)) ≤
      (C.kLen + 1) * (B + 6) ^ 3 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (quad_le_cube B))
  have hkbin_le : (K + 1) * (2 * K + 4) ≤ 2 * (B + 6) ^ 2 := by
    calc (K + 1) * (2 * K + 4) ≤ (B + 6) * (2 * (B + 6)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (B + 6) ^ 2 := by ring
  have hlin_le : 5 * B + 10 ≤ 5 * (B + 6) ^ 2 := by
    calc 5 * B + 10 ≤ 5 * (B + 6) := by omega
      _ ≤ 5 * ((B + 6) * (B + 6)) := Nat.mul_le_mul_left 5 (Nat.le_mul_self _)
      _ = 5 * (B + 6) ^ 2 := by ring
  have h99 : 85 * (B + 6) ^ 2 ≤ 99 * (B + 6) ^ 3 :=
    le_trans (Nat.mul_le_mul_right _ (by decide : 85 ≤ 99)) (Nat.mul_le_mul_left 99 (sq_le_cube B))
  have hsplit : (C.kLen + 100) * (B + 6) ^ 3 =
      (C.kLen + 1) * (B + 6) ^ 3 + 99 * (B + 6) ^ 3 := by ring
  omega
lemma run_finalV_phase (C : MachineCtx) {V : ℕ → Bool} (Mv : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) (hTMV : C.tmV = Mv.tm) (hInV : HEq C.inV Mv.inputAlphabet) (hOutV : HEq C.outV Mv.outputAlphabet) (x B : ℕ) (coinBits digBits : List Bool) (R : Reg → List Bool) (hxB : (encodeNat x).length ≤ B) (hcB : coinBits.length ≤ B) (hdB : digBits.length ≤ B) (hsX : R .sX = encodeNat x) (hA : R .rA = coinBits) (hDig : R .sDig = digBits) (hB0 : R .rB = []) (hRT : R .rT1 = []) (hM1 : R .rM1 = []) (hM2 : R .rM2 = []) (hP1 : R .rP1 = []) (hP2 : R .rP2 = []) (hAllB : ∀ r, (R r).length ≤ B) : let argV := Nat.pair x (Nat.pair (ofBitsLE coinBits) (ofBitsLE digBits))
    C.Run (C.rcfgM .finalAfterMoveCoin R) (haltList C.wTM [V argV])
      (900 * (B + 6) ^ 2 + Mv.time.eval (4 * B)) := by
  intro argV
  let pCD := Nat.pair (ofBitsLE coinBits) (ofBitsLE digBits)
  have hf1 : TM2.step C.wStmt (C.rcfgM .finalAfterMoveCoin R) =
      some (C.rcfg0 (.move1 .sDig .rB (.l2 (.main .finalAfterMoveDig))) R) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hmvD := C.run_move0 .sDig .rB (.l2 (.main .finalAfterMoveDig)) (by decide) (by decide) (by decide) digBits R hDig hB0 hRT
  let R1 := update (update R .sDig []) .rB digBits
  have hf2 : TM2.step C.wStmt (C.rcfgM .finalAfterMoveDig R1) =
      some (C.rcfg2 (.pairStart .finalAfterPairCD) R1) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump2, jump1, jump0, initVar]
  have hprCD := C.run_pairStart .finalAfterPairCD R1 (by simp [R1, hRT]) (by simp [R1, hM1]) (by simp [R1, hM2]) (by simp [R1, hP1]) (by simp [R1, hP2])
  have hR1A : R1 .rA = coinBits := by simp [R1, hA]
  have hR1B : R1 .rB = digBits := by simp [R1]
  dsimp only at hprCD; rw [hR1A, hR1B] at hprCD; let R2 := update (update R1 .rB []) .rA (encodeNat pCD)
  have hf3 : TM2.step C.wStmt (C.rcfgM .finalAfterPairCD R2) =
      some (C.rcfg0 (.move1 .rA .rB (.l2 (.main .finalAfterMoveCD))) R2) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hmvCD := C.run_move0 .rA .rB (.l2 (.main .finalAfterMoveCD)) (by decide) (by decide) (by decide) (encodeNat pCD) R2 (by simp [R2]) (by simp [R2]) (by simp [R2, R1, hRT])
  let R3 := update (update R2 .rA []) .rB (encodeNat pCD)
  have hf4 : TM2.step C.wStmt (C.rcfgM .finalAfterMoveCD R3) =
      some (C.rcfg0 (.copy1 .sX .rA (.l2 (.main .finalAfterCopyX))) R3) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hcpX := C.run_copy0 .sX .rA (.l2 (.main .finalAfterCopyX)) (by decide) (by decide) (by decide) (encodeNat x) R3 (by simp [R3, R2, R1, hsX]) (by simp [R3]) (by simp [R3, R2, R1, hRT])
  let R4 := update R3 .rA (encodeNat x)
  have hf5 : TM2.step C.wStmt (C.rcfgM .finalAfterCopyX R4) =
      some (C.rcfg2 (.pairStart .finalAfterPairXCD) R4) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump2, jump1, jump0, initVar]
  have hprXCD := C.run_pairStart .finalAfterPairXCD R4 (by simp [R4, R3, R2, R1, hRT]) (by simp [R4, R3, R2, R1, hM1]) (by simp [R4, R3, R2, R1, hM2]) (by simp [R4, R3, R2, R1, hP1]) (by simp [R4, R3, R2, R1, hP2])
  have hR4A : R4 .rA = encodeNat x := by simp [R4]
  have hR4B : R4 .rB = encodeNat pCD := by simp [R4, R3]
  dsimp only at hprXCD; rw [hR4A, hR4B, ofBitsLE_encodeNat, ofBitsLE_encodeNat] at hprXCD; let R5 := update (update R4 .rB []) .rA (encodeNat argV)
  have hf6 : TM2.step C.wStmt (C.rcfgM .finalAfterPairXCD R5) =
      some (C.rcfg0 (.moveRev .rA .rT1 (.l2 (.main (.finalDrain ⟨0, Nat.zero_lt_succ _⟩)))) R5) := by
    simp [rcfgM, rcfg2, rcfg1, rcfg0, wStmt, stmtL0, stmtL1, stmtL2, stmtMain, jump0, initVar]
  have hmvV := C.run_moveRev .rA .rT1 (.l2 (.main (.finalDrain ⟨0, Nat.zero_lt_succ _⟩))) (by decide) (encodeNat argV) R5 (by simp [R5])
  have hR5T : R5 .rT1 = [] := by simp [R5, R4, R3, R2, R1, hRT]
  rw [hR5T, List.append_nil] at hmvV; let R6 := update (update R5 .rA []) .rT1 (encodeNat argV).reverse; have hcoin_lt : ofBitsLE coinBits < 2 ^ B :=
    lt_of_lt_of_le (ofBitsLE_lt_two_pow coinBits) (Nat.pow_le_pow_right (by decide) hcB)
  have hdig_lt : ofBitsLE digBits < 2 ^ B :=
    lt_of_lt_of_le (ofBitsLE_lt_two_pow digBits) (Nat.pow_le_pow_right (by decide) hdB)
  have hpCD_lt : pCD < 2 ^ (2 * B) := pair_lt_two_pow hcoin_lt hdig_lt; have hpCD_len : (encodeNat pCD).length ≤ 2 * B := encodeNat_length_le_of_lt_two_pow _ _ hpCD_lt
  have hx_lt2 : x < 2 ^ (2 * B) := by
    have h := ofBitsLE_lt_two_pow (encodeNat x); rw [ofBitsLE_encodeNat] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  have hargV_lt : argV < 2 ^ (4 * B) := by
    have h := pair_lt_two_pow hx_lt2 hpCD_lt
    rwa [show 2 * (2 * B) = 4 * B by ring] at h
  have hargV_len : (encodeNat argV).length ≤ 4 * B :=
    encodeNat_length_le_of_lt_two_pow _ _ hargV_lt
  have hR6_bnd : ∀ r, (R6 r).length ≤ 4 * B := by
    intro r
    have hr := hAllB r
    cases r <;> simp [R6, R5, R4, R3, R2, R1] <;> omega
  have hfdr := C.run_finalDrain (4 * B) (encodeNat argV).reverse allRegs.length
    ⟨0, Nat.zero_lt_succ _⟩ R6 (by simp) (by simp [R6])
    (fun j hj => absurd hj (Nat.not_lt_zero j)) hR6_bnd
  have hcv := C.run_callV Mv hTMV hInV hOutV argV; have htimeV : Mv.time.eval (encodeNat argV).length ≤ Mv.time.eval (4 * B) :=
    poly_eval_mono Mv.time hargV_len
  have hfin := Run.chain (Run.next hf1 hmvD) (Run.chain (Run.next hf2 hprCD) (Run.chain (Run.next hf3 hmvCD) (Run.chain (Run.next hf4 hcpX) (Run.chain (Run.next hf5 hprXCD) (Run.chain (Run.next hf6 hmvV) (Run.chain hfdr hcv))))))
  refine Run.widen hfin ?_
  have hal : allRegs.length = 22 := rfl; rw [hal]; have hs1 : (coinBits.length + digBits.length + 4) ^ 2 ≤ (2 * B + 4) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hs2 : ((encodeNat x).length + (encodeNat pCD).length + 4) ^ 2 ≤ (3 * B + 4) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hquad : 55 * (2 * B + 4) ^ 2 + 55 * (3 * B + 4) ^ 2 + 120 * B + 120 ≤
      900 * (B + 6) ^ 2 := by nlinarith
  omega
lemma run_full (C : MachineCtx) {V G : ℕ → Bool} (Mv : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) (Mg : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode G) (hTMV : C.tmV = Mv.tm) (hInV : HEq C.inV Mv.inputAlphabet) (hOutV : HEq C.outV Mv.outputAlphabet) (hTMG : C.tmG = Mg.tm) (hInG : HEq C.inG Mg.inputAlphabet) (hOutG : HEq C.outG Mg.outputAlphabet) (w : ℕ) :
    let L := (encodeNat w).length
    let B := L + C.kPoly.eval (L + 1) + C.pPoly.eval (L + 1) + 1
    let x := w.unpair.1; let Y := w.unpair.2.unpair.1; let z := w.unpair.2.unpair.2; let n := (encodeNat x).length
    let ans := decide (C.kPoly.eval n ≤ z) || V (Nat.pair x (Nat.pair (∑ j ∈ Finset.range (C.pPoly.eval n), if G (Nat.pair x (Nat.pair z j)) = true then 2 ^ j else 0) (Y / 2 ^ (C.pPoly.eval n * z) % 2 ^ C.pPoly.eval n)))
    C.Run (initList C.wTM (encodeNat w)) (haltList C.wTM [ans])
      ((C.kLen + C.pLen + 2000) * (B + 6) ^ 3 + (B + 1) * Mg.time.eval (4 * B) + Mv.time.eval (4 * B)) := by
  intro L B x Y z n ans
  let K := C.kPoly.eval n; let m := C.pPoly.eval n; have hn_L : n ≤ L := encodeNat_length_mono (Nat.unpair_left_le w); have hY_L : (encodeNat Y).length ≤ L :=
    encodeNat_length_mono (le_trans (Nat.unpair_left_le w.unpair.2) (Nat.unpair_right_le w))
  have hZ_L : (encodeNat z).length ≤ L :=
    encodeNat_length_mono (le_trans (Nat.unpair_right_le w.unpair.2) (Nat.unpair_right_le w))
  have hL_B : L ≤ B := by dsimp [B]; omega
  have hK1_B : C.kPoly.eval (n + 1) ≤ B :=
    le_trans (poly_eval_mono C.kPoly (by omega : n + 1 ≤ L + 1)) (by dsimp [B]; omega)
  have hP1_B : C.pPoly.eval (n + 1) ≤ B :=
    le_trans (poly_eval_mono C.pPoly (by omega : n + 1 ≤ L + 1)) (by dsimp [B]; omega)
  have hK_B : K ≤ B :=
    le_trans (poly_eval_mono C.kPoly (by omega : n ≤ L + 1)) (by dsimp [B]; omega)
  have hm_B : m ≤ B :=
    le_trans (poly_eval_mono C.pPoly (by omega : n ≤ L + 1)) (by dsimp [B]; omega)
  have hlenK_B : (encodeNat K).length ≤ B := le_trans (encodeNat_length_le_self K) hK_B; have hpref := C.run_prefix w B hL_B hK1_B hK_B; dsimp only at hpref; let R13 := prefixReg x Y z n K
  by_cases hKz : K ≤ z
  · have hleB : leBits true (encodeNat K) (encodeNat z) = true := by
      rw [leBits_true, ofBitsLE_encodeNat, ofBitsLE_encodeNat]; exact decide_eq_true hKz
    rw [if_pos hleB] at hpref
    have hans : ans = true := by dsimp [ans]; rw [decide_eq_true hKz, Bool.true_or]
    rw [hans]
    have hdr := C.run_shortCircuitDrain B allRegs.length ⟨0, Nat.zero_lt_succ _⟩ R13 (by simp) (fun j hj => absurd hj (Nat.not_lt_zero j))
      (fun r => by cases r <;> simp [R13, prefixReg] <;> omega)
    refine Run.widen (Run.chain hpref hdr) ?_
    have hal : allRegs.length = 22 := rfl; rw [hal]; have h1 := drain23_le_cube B
    have h2 : (C.kLen + 100) * (B + 6) ^ 3 + 100 * (B + 6) ^ 3 ≤
        (C.kLen + C.pLen + 2000) * (B + 6) ^ 3 := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have hleB : leBits true (encodeNat K) (encodeNat z) = false := by
      rw [leBits_true, ofBitsLE_encodeNat, ofBitsLE_encodeNat]; exact decide_eq_false hKz
    rw [if_neg (by rw [hleB]; decide)] at hpref
    have hz_B : z ≤ B := by omega
    let coinBits := (List.range m).map (fun t => G (Nat.pair x (Nat.pair z t)))
    let digBits := ((encodeNat Y).drop (m * z)).take m
    have hans : ans = V (Nat.pair x (Nat.pair (ofBitsLE coinBits) (ofBitsLE digBits))) := by
      dsimp [ans, coinBits, digBits]; rw [decide_eq_false hKz, Bool.false_or, ofBitsLE_map_range, ofBitsLE_take, ofBitsLE_drop, ofBitsLE_encodeNat]
    rw [hans]; have hpP := C.run_polyP n R13 rfl rfl rfl rfl rfl; let R14 := update (update R13 .uAcc []) .sM (List.replicate m true)
    have hdrop := C.run_dropOuter Y m z z 0 R14 (by omega)
      rfl rfl (by simp [R14, R13, prefixReg]) (by simp [R14]) rfl rfl rfl rfl
    let R15 := update (update R14 .sI (encodeNat z)) .sY ((encodeNat Y).drop (m * z))
    have htake := C.run_takePrep m ((encodeNat Y).drop (m * z)) R15 (by simp [R15, R14]) (by simp [R15]) rfl rfl rfl
    let R16 := update (update R15 .sY (((encodeNat Y).drop (m * z)).drop m)) .sDig digBits
    have hcoin := C.run_coinLoop Mg hTMG hInG hOutG x z m B (by omega) (by omega) hm_B m 0 R16 (by omega)
      rfl rfl (by simp [R16, R15, R14]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    let R17 := update (update (update (update R16 .sM []) .sJ (encodeNat m)) .sCoin []) .rA coinBits; have hdig_len : digBits.length ≤ B := le_trans (List.length_take_le m _) hm_B
    have hR17_bnd : ∀ r, (R17 r).length ≤ B := by
      intro r
      have hlenI_B : (encodeNat z).length ≤ B := le_trans (encodeNat_length_le_self z) hz_B; have hlenJ_B : (encodeNat m).length ≤ B := le_trans (encodeNat_length_le_self m) hm_B
      have hlenY_drop : (((encodeNat Y).drop (m * z)).drop m).length ≤ B := by
        simp only [List.length_drop]; omega
      cases r <;> simp [R17, R16, R15, R14, R13, prefixReg, coinBits] <;> omega
    have hfin := C.run_finalV_phase Mv hTMV hInV hOutV x B coinBits digBits R17 (by omega) (by simp [coinBits, hm_B]) hdig_len
      rfl (by simp [R17]) (by simp [R17, R16])
      rfl rfl rfl rfl rfl rfl hR17_bnd
    have hbranch := Run.chain hpref (Run.chain hpP (Run.chain hdrop (Run.chain htake (Run.chain hcoin hfin))))
    refine Run.widen hbranch ?_
    have hpp_le : (C.pLen + 1) * ((C.pPoly.eval (n + 1) + 2) * (2 * n + 6)) ≤
        (C.pLen + 1) * (B + 6) ^ 3 :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
        (Nat.mul_le_mul_left _ (quad_le_cube B))
    have hdrop_le : (z + 1) * (8 * z + 3 * m + 20) ≤ 12 * (B + 6) ^ 2 :=
      drop_le_sq z m B hz_B hm_B
    have htk_le : 4 * m + 8 ≤ 4 * (B + 6) ^ 2 := by
      calc 4 * m + 8 ≤ 4 * B + 8 := by omega
        _ ≤ 4 * (B + 6) ^ 2 := by
          have : B + 2 ≤ (B + 6) ^ 2 := by
            calc B + 2 ≤ 1 * (B + 6) := by omega
              _ ≤ (B + 6) * (B + 6) := Nat.mul_le_mul_right _ (by omega)
              _ = (B + 6) ^ 2 := by ring
          omega
    have hcoin_le : (m + 1) * (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)) ≤
        800 * (B + 6) ^ 3 + (B + 1) * Mg.time.eval (4 * B) := by
      have hm1 : (m + 1) * (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)) ≤
          (B + 1) * (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hm2 := coin800_le_cube B
      have hm3 : (B + 1) * (800 * (B + 4) ^ 2 + Mg.time.eval (4 * B)) =
          (B + 1) * 800 * (B + 4) ^ 2 + (B + 1) * Mg.time.eval (4 * B) := by ring
      omega
    have h916 : 916 * (B + 6) ^ 2 ≤ 916 * (B + 6) ^ 3 :=
      Nat.mul_le_mul_left _ (sq_le_cube B)
    have hsum_cube : (C.kLen + 100) * (B + 6) ^ 3 + (C.pLen + 1) * (B + 6) ^ 3 +
        1800 * (B + 6) ^ 3 ≤ (C.kLen + C.pLen + 2000) * (B + 6) ^ 3 := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
end MachineCtx
end WVerifier

theorem OMA.solution : OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1.H2 := by
  intro k p V G ⟨Mv⟩ ⟨Mg⟩
  let C : WVerifier.MachineCtx := { kPoly := k, pPoly := p, tmV := Mv.tm, inV := Mv.inputAlphabet, outV := Mv.outputAlphabet, tmG := Mg.tm, inG := Mg.inputAlphabet, outG := Mg.outputAlphabet }
  let pX1 : Polynomial ℕ := Polynomial.X + 1; let bPoly : Polynomial ℕ := Polynomial.X + k.comp pX1 + p.comp pX1 + 1; let totalTime : Polynomial ℕ :=
    Polynomial.C (C.kLen + C.pLen + 2000) * (bPoly + Polynomial.C 6) ^ 3 +
      (bPoly + 1) * Mg.time.comp (Polynomial.C 4 * bPoly) +
      Mv.time.comp (Polynomial.C 4 * bPoly)
  refine ⟨{ tm := C.wTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool, time := totalTime, outputsFun := fun w => ?_ }⟩
  have hrun := C.run_full Mv Mg rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl w; dsimp only at hrun; let s := Classical.choose hrun; have hs_le := (Classical.choose_spec hrun).1; have hs_ev := (Classical.choose_spec hrun).2
  have hmap_in : List.map (Equiv.refl Bool).invFun (Computability.encodingNatBool.encode w) =
      Computability.encodeNat w := List.map_id _
  refine ⟨⟨s, ?_⟩, ?_⟩
  · change (flip bind C.wTM.step)^[s]
        (some (Turing.initList C.wTM (List.map (Equiv.refl Bool).invFun (Computability.encodingNatBool.encode w)))) =
      Option.map (Turing.haltList C.wTM)
        (some (List.map (Equiv.refl Bool).invFun (Computability.encodingBoolBool.encode _)))
    rw [hmap_in, Option.map_some]; exact hs_ev
  · change s ≤ totalTime.eval (Computability.encodeNat w).length
    have hev : totalTime.eval (Computability.encodeNat w).length =
        (C.kLen + C.pLen + 2000) *
          (((Computability.encodeNat w).length + k.eval ((Computability.encodeNat w).length + 1) + p.eval ((Computability.encodeNat w).length + 1) + 1) + 6) ^ 3 +
        (((Computability.encodeNat w).length + k.eval ((Computability.encodeNat w).length + 1) + p.eval ((Computability.encodeNat w).length + 1) + 1) + 1) *
          Mg.time.eval (4 * ((Computability.encodeNat w).length + k.eval ((Computability.encodeNat w).length + 1) + p.eval ((Computability.encodeNat w).length + 1) + 1)) +
        Mv.time.eval (4 * ((Computability.encodeNat w).length + k.eval ((Computability.encodeNat w).length + 1) + p.eval ((Computability.encodeNat w).length + 1) + 1)) := by
      simp only [totalTime, bPoly, pX1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [hev]; exact hs_le

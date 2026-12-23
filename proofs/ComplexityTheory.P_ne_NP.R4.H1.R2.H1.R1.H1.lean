import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1
import Mathlib

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H1`

We prove that the map `f : List Bool → List Bool`, defined for `n = bs.length / 2` and
`m = (2^n + value (bs.take n)) * (2^n + value ((bs.drop n).take n))` (where `value` reads a
bitstring MSB-first) by
`f bs = bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode m) ++ [false]`,
is computable in polynomial time by an 8-stack `Turing.FinTM2` (`TM2ComputableInPolyTime id id f`).

The machine executes four clean phases in quadratic time `≤ 12 * |bs|^2 + 50 * |bs| + 50`:
1. **Halving split with leading `1` bit**: Pop pairs from `inp`, recording `|bs|` ticks on `lenS`,
   `n = |bs| / 2` ticks on `aS`, and `(bs.take (2 * n)).reverse` on `tmp`. Reversing each half
   onto `[true]` yields LSB-first `aS = (bs.take n).reverse ++ [true]` (representing `2^n + value a`)
   and `bS = ((bs.drop n).take n).reverse ++ [true]` (representing `2^n + value b`).
2. **Grade-school LSB-first binary multiplication**: Loop over bits of `aS`, adding `bS` into `acc`
   when the bit is `true` and shifting `bS` left by pushing `false`, maintaining
   `val acc + val aS * val bS = (2^n + value a) * (2^n + value b) = m`.
3. **Canonical binary normalization**: Clear `bS`, reverse `acc` onto `tmp`, and strip leading
   `false` bits to obtain `(Computability.encodeNat m).reverse = (bitEncode m).reverse`.
4. **Delimited output assembly**: Push `[false]` to `out`, emit `[true, b, false]` for each bit `b`
   popped from `tmp` (producing `bitEncode (bitEncode m) ++ [false]`), push separator `false`, and
   emit `[true, false, false]` for each of the `|bs|` ticks on `lenS`, yielding `f bs`.
-/

namespace PNeNPR1BinaryMult

open Turing Turing.TM2.Stmt Computability BitstringEncoding

/- ### Part 1: Binary value, bitEncode, and arithmetic lemmas -/

private def value (bs : List Bool) : ℕ :=
  bs.foldl (fun j b => 2 * j + cond b 1 0) 0

private def val (l : List Bool) : ℕ :=
  List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 l

@[simp] private lemma val_nil : val [] = 0 := rfl

@[simp] private lemma val_cons (b : Bool) (l : List Bool) :
    val (b :: l) = 2 * val l + cond b 1 0 := rfl

private lemma foldl_val_eq (acc : ℕ) (bs : List Bool) :
    bs.foldl (fun j b => 2 * j + cond b 1 0) acc = acc * 2 ^ bs.length + val bs.reverse := by
  induction bs generalizing acc with
  | nil => simp
  | cons b ts ih =>
    simp only [List.foldl_cons, List.length_cons, List.reverse_cons]
    rw [ih]
    have happ : ∀ (r : List Bool) (c : Bool), val (r ++ [c]) = val r + cond c 1 0 * 2 ^ r.length := by
      intro r c
      induction r with
      | nil => cases c <;> simp
      | cons x xs ihr =>
        simp only [List.cons_append, val_cons, ihr, List.length_cons, pow_succ]
        ring
    rw [happ, List.length_reverse, pow_succ]
    ring

private lemma value_eq_val_reverse (bs : List Bool) : value bs = val bs.reverse := by
  simpa [value] using foldl_val_eq 0 bs

private lemma val_append_true (r : List Bool) : val (r ++ [true]) = 2 ^ r.length + val r := by
  induction r with
  | nil => simp
  | cons b rs ih =>
    simp only [List.cons_append, val_cons, ih, List.length_cons, pow_succ]
    ring

private lemma val_reverse_append_true (bs : List Bool) :
    val (bs.reverse ++ [true]) = 2 ^ bs.length + value bs := by
  rw [val_append_true, List.length_reverse, value_eq_val_reverse]

private def addBits : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | a :: as, [], c => xor a c :: addBits as [] (a && c)
  | [], b :: bs, c => xor b c :: addBits [] bs (b && c)
  | a :: as, b :: bs, c => xor (xor a b) c :: addBits as bs ((a && b) || (c && (a || b)))

private lemma val_addBits (a b : List Bool) (c : Bool) :
    val (addBits a b c) = val a + val b + cond c 1 0 := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      cases y <;> cases c <;> simp only [addBits, ihy, val_nil, val_cons, Bool.xor_false,
        Bool.xor_true, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
        cond_false, cond_true] <;> omega
  | cons x xs ihx =>
    cases b with
    | nil =>
      cases x <;> cases c <;> simp only [addBits, ihx, val_nil, val_cons, Bool.xor_false,
        Bool.xor_true, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
        cond_false, cond_true] <;> omega
    | cons y ys =>
      cases x <;> cases y <;> cases c <;> simp only [addBits, ihx, val_cons, Bool.xor_false,
        Bool.xor_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
        Bool.not_false, Bool.not_true, cond_false, cond_true] <;> omega

private lemma length_addBits_le (a b : List Bool) (c : Bool) :
    (addBits a b c).length ≤ max a.length b.length + 1 := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      simp only [addBits, List.length_cons, List.length_nil, max_eq_right (Nat.zero_le _)]
      have h := ihy (y && c)
      simp only [List.length_nil, max_eq_right (Nat.zero_le _)] at h
      omega
  | cons x xs ihx =>
    cases b with
    | nil =>
      simp only [addBits, List.length_cons, List.length_nil, max_eq_left (Nat.zero_le _)]
      have h := ihx [] (x && c)
      simp only [List.length_nil, max_eq_left (Nat.zero_le _)] at h
      omega
    | cons y ys =>
      simp only [addBits, List.length_cons]
      have h := ihx ys ((x && y) || (c && (x || y)))
      omega

private def stripLeadFalse : List Bool → List Bool
  | [] => []
  | false :: t => stripLeadFalse t
  | true :: t => true :: t

private lemma val_reverse_stripLeadFalse (r : List Bool) :
    val (stripLeadFalse r).reverse = val r.reverse := by
  induction r with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true => rfl
    | false =>
      simp only [stripLeadFalse, List.reverse_cons]
      have hval_append_false : ∀ l : List Bool, val (l ++ [false]) = val l := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ihl => simp [val_cons, ihl]
      rw [ih, hval_append_false]

private lemma encodeNat_two_mul_add (k : ℕ) (hk : 0 < k) (b : Bool) :
    Computability.encodeNat (2 * k + cond b 1 0) = b :: Computability.encodeNat k := by
  have hcoe : ∀ n : ℕ, (n : Num) = Num.ofNat' n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [Nat.cast_succ, ih, Num.ofNat'_succ]
  have hbit : 2 * k + cond b 1 0 = Nat.bit b k := by
    cases b <;> simp [Nat.bit]
  unfold Computability.encodeNat
  rw [hbit, hcoe, hcoe, Num.ofNat'_bit]
  cases hk_num : Num.ofNat' k with
  | zero =>
    have h0 : k = 0 := by
      have h1 : ((k : Num) : ℕ) = 0 := by rw [hcoe, hk_num]; rfl
      rwa [Num.to_of_nat] at h1
    omega
  | pos p =>
    cases b <;> rfl

private lemma eq_encodeNat_of_val_of_last_true :
    ∀ (l : List Bool), (∀ h : l ≠ [], l.getLast h = true) →
      l = Computability.encodeNat (val l)
  | [], _ => rfl
  | b :: t, hlast => by
    cases t with
    | nil =>
      have hb : b = true := by simpa using hlast (List.cons_ne_nil _ _)
      subst hb
      rfl
    | cons c cs =>
      have htlast : ∀ h : (c :: cs) ≠ [], (c :: cs).getLast h = true := by
        intro h
        have h1 := hlast (List.cons_ne_nil b (c :: cs))
        simpa [List.getLast_cons h] using h1
      have iht := eq_encodeNat_of_val_of_last_true (c :: cs) htlast
      have hpos : 0 < val (c :: cs) := by
        have hmem_true : ∀ r : List Bool, true ∈ r → 0 < val r := by
          intro r hr
          induction r with
          | nil => cases hr
          | cons d ds ihr =>
            rcases List.mem_cons.mp hr with rfl | hds
            · simp [val_cons]
            · have := ihr hds; simp [val_cons]; omega
        exact hmem_true (c :: cs) (htlast (List.cons_ne_nil c cs) ▸ List.getLast_mem (List.cons_ne_nil c cs))
      rw [val_cons, encodeNat_two_mul_add _ hpos b, ← iht]

private lemma reverse_stripLeadFalse_eq_encodeNat (l : List Bool) :
    (stripLeadFalse l.reverse).reverse = Computability.encodeNat (val l) := by
  have hlast : ∀ h : (stripLeadFalse l.reverse).reverse ≠ [],
      (stripLeadFalse l.reverse).reverse.getLast h = true := by
    cases hst : stripLeadFalse l.reverse with
    | nil =>
      intro h
      exact (h (by simp)).elim
    | cons b t =>
      have hb : b = true := by
        have hhead : ∀ r : List Bool, ∀ x xs, stripLeadFalse r = x :: xs → x = true := by
          intro r
          induction r with
          | nil => intro _ _ h; cases h
          | cons d ds ih =>
            cases d with
            | true => intro x xs h; simp [stripLeadFalse] at h; exact h.1
            | false => intro x xs h; exact ih x xs h
        exact hhead l.reverse b t hst
      subst hb
      intro h
      simp [List.reverse_cons]
  have heq := eq_encodeNat_of_val_of_last_true (stripLeadFalse l.reverse).reverse hlast
  rw [val_reverse_stripLeadFalse, List.reverse_reverse] at heq
  exact heq

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih => simp [bitEncode_list_cons, ih]

private lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = Computability.encodeNat n := rfl

private lemma take_two_mul_eq_append (x : List Bool) :
    x.take (2 * (x.length / 2)) = x.take (x.length / 2) ++ (x.drop (x.length / 2)).take (x.length / 2) := by
  have hm : x.length / 2 + x.length / 2 = 2 * (x.length / 2) := by omega
  rw [← hm, List.take_add]

/- ### Part 2: 8-stack FinTM2 definition -/

private inductive Stack
  | inp | lenS | tmp | aS | bS | acc | sumRev | out
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.inp, .lenS, .tmp, .aS, .bS, .acc, .sumRev, .out}
  complete s := by cases s <;> simp

private inductive Label
  | splitCount | splitB | initB | splitA | initA
  | mulLoop | addLoop | restoreAcc | restoreBShift
  | clearB | revAcc | normStrip | emitBits | emitLen | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.splitCount, .splitB, .initB, .splitA, .initA,
    .mulLoop, .addLoop, .restoreAcc, .restoreBShift,
    .clearB, .revAcc, .normStrip, .emitBits, .emitLen, .finish}
  complete l := by cases l <;> simp

private abbrev Reg := Bool × Option Bool × Option Bool

private def reg0 : Reg := (false, none, none)

private def prog : Label → Turing.TM2.Stmt (fun _ : Stack => Bool) Label Reg
  | .splitCount =>
    pop .inp (fun s o => (s.1, o, none)) <|
      pop .inp (fun s o => (s.1, s.2.1, o)) <|
        branch (fun s => s.2.1.isSome && s.2.2.isSome)
          (push .lenS (fun _ => false) <|
            push .lenS (fun _ => false) <|
              push .tmp (fun s => s.2.1.getD false) <|
                push .tmp (fun s => s.2.2.getD false) <|
                  push .aS (fun _ => true) <|
                    goto fun _ => .splitCount)
          (branch (fun s => s.2.1.isSome)
            (push .lenS (fun _ => false) <| goto fun _ => .splitB)
            (goto fun _ => .splitB))
  | .splitB =>
    pop .aS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (pop .tmp (fun s o => (s.1, o, none)) <|
          push .sumRev (fun s => s.2.1.getD false) <|
            goto fun _ => .splitB)
        (push .bS (fun _ => true) <| goto fun _ => .initB)
  | .initB =>
    pop .sumRev (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .bS (fun s => s.2.1.getD false) <| goto fun _ => .initB)
        (goto fun _ => .splitA)
  | .splitA =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .sumRev (fun s => s.2.1.getD false) <| goto fun _ => .splitA)
        (push .aS (fun _ => true) <| goto fun _ => .initA)
  | .initA =>
    pop .sumRev (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .aS (fun s => s.2.1.getD false) <| goto fun _ => .initA)
        (goto fun _ => .mulLoop)
  | .mulLoop =>
    pop .aS (fun _ o => (false, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (branch (fun s => s.2.1.getD false)
          (load (fun _ => reg0) <| goto fun _ => .addLoop)
          (push .bS (fun _ => false) <| goto fun _ => .mulLoop))
        (goto fun _ => .clearB)
  | .addLoop =>
    pop .acc (fun s o => (s.1, o, none)) <|
      pop .bS (fun s o => (s.1, s.2.1, o)) <|
        branch (fun s => s.2.1.isSome || s.2.2.isSome)
          (branch (fun s => s.2.2.isSome)
            (push .tmp (fun s => s.2.2.getD false) <|
              push .sumRev (fun s => xor (xor (s.2.1.getD false) (s.2.2.getD false)) s.1) <|
                load (fun s =>
                  let da := s.2.1.getD false
                  let db := s.2.2.getD false
                  ((da && db) || (s.1 && (da || db)), none, none)) <|
                  goto fun _ => .addLoop)
            (push .sumRev (fun s => xor (s.2.1.getD false) s.1) <|
              load (fun s => ((s.2.1.getD false) && s.1, none, none)) <|
                goto fun _ => .addLoop))
          (branch (fun s => s.1)
            (push .sumRev (fun _ => true) <| load (fun _ => reg0) <| goto fun _ => .restoreAcc)
            (load (fun _ => reg0) <| goto fun _ => .restoreAcc))
  | .restoreAcc =>
    pop .sumRev (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .acc (fun s => s.2.1.getD false) <| goto fun _ => .restoreAcc)
        (goto fun _ => .restoreBShift)
  | .restoreBShift =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .bS (fun s => s.2.1.getD false) <| goto fun _ => .restoreBShift)
        (push .bS (fun _ => false) <| goto fun _ => .mulLoop)
  | .clearB =>
    pop .bS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (goto fun _ => .clearB)
        (goto fun _ => .revAcc)
  | .revAcc =>
    pop .acc (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .tmp (fun s => s.2.1.getD false) <| goto fun _ => .revAcc)
        (push .out (fun _ => false) <| goto fun _ => .normStrip)
  | .normStrip =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (branch (fun s => s.2.1.getD false)
          (push .out (fun _ => false) <|
            push .out (fun _ => true) <|
              push .out (fun _ => true) <|
                goto fun _ => .emitBits)
          (goto fun _ => .normStrip))
        (push .out (fun _ => false) <| goto fun _ => .emitLen)
  | .emitBits =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .out (fun _ => false) <|
          push .out (fun s => s.2.1.getD false) <|
            push .out (fun _ => true) <|
              goto fun _ => .emitBits)
        (push .out (fun _ => false) <| goto fun _ => .emitLen)
  | .emitLen =>
    pop .lenS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .out (fun _ => false) <|
          push .out (fun _ => false) <|
            push .out (fun _ => true) <|
              goto fun _ => .emitLen)
        (goto fun _ => .finish)
  | .finish =>
    load (fun _ => reg0) halt

private def multTM : FinTM2 where
  K := Stack
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := Label
  main := .splitCount
  σ := Reg
  initialState := reg0
  m := prog

/- ### Part 3: Configuration helpers and step composition -/

private def mkStk (i l t a b c s o : List Bool) : Stack → List Bool
  | .inp => i
  | .lenS => l
  | .tmp => t
  | .aS => a
  | .bS => b
  | .acc => c
  | .sumRev => s
  | .out => o

private abbrev mkCfg (lbl : Option Label) (v : Reg) (i l t a b c s o : List Bool) : multTM.Cfg :=
  ⟨lbl, v, mkStk i l t a b c s o⟩

@[simp] private lemma mkStk_inp (i l t a b c s o : List Bool) : mkStk i l t a b c s o .inp = i := rfl
@[simp] private lemma mkStk_lenS (i l t a b c s o : List Bool) : mkStk i l t a b c s o .lenS = l := rfl
@[simp] private lemma mkStk_tmp (i l t a b c s o : List Bool) : mkStk i l t a b c s o .tmp = t := rfl
@[simp] private lemma mkStk_aS (i l t a b c s o : List Bool) : mkStk i l t a b c s o .aS = a := rfl
@[simp] private lemma mkStk_bS (i l t a b c s o : List Bool) : mkStk i l t a b c s o .bS = b := rfl
@[simp] private lemma mkStk_acc (i l t a b c s o : List Bool) : mkStk i l t a b c s o .acc = c := rfl
@[simp] private lemma mkStk_sumRev (i l t a b c s o : List Bool) : mkStk i l t a b c s o .sumRev = s := rfl
@[simp] private lemma mkStk_out (i l t a b c s o : List Bool) : mkStk i l t a b c s o .out = o := rfl

@[simp] private lemma update_inp {inst : DecidableEq Stack} (i l t a b c s o i' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .inp i' =
      mkStk i' l t a b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_lenS {inst : DecidableEq Stack} (i l t a b c s o l' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .lenS l' =
      mkStk i l' t a b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_tmp {inst : DecidableEq Stack} (i l t a b c s o t' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .tmp t' =
      mkStk i l t' a b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_aS {inst : DecidableEq Stack} (i l t a b c s o a' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .aS a' =
      mkStk i l t a' b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_bS {inst : DecidableEq Stack} (i l t a b c s o b' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .bS b' =
      mkStk i l t a b' c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_acc {inst : DecidableEq Stack} (i l t a b c s o c' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .acc c' =
      mkStk i l t a b c' s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_sumRev {inst : DecidableEq Stack} (i l t a b c s o s' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .sumRev s' =
      mkStk i l t a b c s' o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_out {inst : DecidableEq Stack} (i l t a b c s o o' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i l t a b c s o) .out o' =
      mkStk i l t a b c s o' := by
  funext k; cases k <;> simp [Function.update, mkStk]

private def Steps (c₁ c₂ : multTM.Cfg) (k : ℕ) : Prop :=
  (flip bind multTM.step)^[k] (some c₁) = some c₂

private lemma Steps.single {c₁ c₂ : multTM.Cfg} (h : multTM.step c₁ = some c₂) :
    Steps c₁ c₂ 1 :=
  h

private lemma Steps.trans {c₁ c₂ c₃ : multTM.Cfg} {k₁ k₂ : ℕ}
    (h₁ : Steps c₁ c₂ k₁) (h₂ : Steps c₂ c₃ k₂) : Steps c₁ c₃ (k₁ + k₂) := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private lemma Steps.head {c₁ c₂ c₃ : multTM.Cfg} {k : ℕ}
    (h₁ : multTM.step c₁ = some c₂) (h₂ : Steps c₂ c₃ k) : Steps c₁ c₃ (k + 1) := by
  simpa [Nat.add_comm] using (Steps.single h₁).trans h₂

private lemma initList_multTM (x : List Bool) :
    initList multTM x = mkCfg (some .splitCount) reg0 x [] [] [] [] [] [] [] := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_multTM (o : List Bool) :
    haltList multTM o = mkCfg none reg0 [] [] [] [] [] [] [] o := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private lemma step_eq_aux {lbl : Label} {v : Reg} {i l t a b c s o : List Bool} {cfg' : multTM.Cfg}
    (h : Turing.TM2.stepAux (prog lbl) v (mkStk i l t a b c s o) = cfg') :
    multTM.step (mkCfg (some lbl) v i l t a b c s o) = some cfg' :=
  congrArg some h

/- ### Part 4: Phase verification lemmas -/

private lemma run_splitCount : ∀ (x l t a : List Bool) (v : Reg),
    ∃ v', Steps
      (mkCfg (some .splitCount) v x l t a [] [] [] [])
      (mkCfg (some .splitB) v' [] (List.replicate x.length false ++ l)
        ((x.take (2 * (x.length / 2))).reverse ++ t)
        (List.replicate (x.length / 2) true ++ a) [] [] [] [])
      (x.length / 2 + 1)
  | [], l, t, a, v => by
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | [u], l, t, a, v => by
    refine ⟨(v.1, some u, none), ?_⟩
    simpa using Steps.single (c₁ := mkCfg (some .splitCount) v [u] l t a [] [] [] [])
      (c₂ := mkCfg (some .splitB) (v.1, some u, none) [] (false :: l) t a [] [] [] [])
      (by apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | u :: w :: xs, l, t, a, v => by
      have hlen : (u :: w :: xs).length / 2 = xs.length / 2 + 1 := by simp; omega
      have hstep : multTM.step (mkCfg (some .splitCount) v (u :: w :: xs) l t a [] [] [] []) =
          some (mkCfg (some .splitCount) (v.1, some u, some w) xs (false :: false :: l)
            (w :: u :: t) (true :: a) [] [] [] []) := by
        apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
      obtain ⟨v', hrest⟩ := run_splitCount xs (false :: false :: l) (w :: u :: t) (true :: a) (v.1, some u, some w)
      refine ⟨v', ?_⟩
      have h2 := Steps.head hstep hrest
      have hrev : ((u :: w :: xs).take (2 * ((u :: w :: xs).length / 2))).reverse ++ t =
          (xs.take (2 * (xs.length / 2))).reverse ++ (w :: u :: t) := by
        rw [hlen, show 2 * (xs.length / 2 + 1) = 2 * (xs.length / 2) + 2 by omega]
        simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
      have hrep : List.replicate ((u :: w :: xs).length / 2) true ++ a =
          List.replicate (xs.length / 2) true ++ (true :: a) := by
        rw [hlen, List.replicate_succ', List.append_assoc]
        rfl
      have hlrep : List.replicate (u :: w :: xs).length false ++ l =
          List.replicate xs.length false ++ (false :: false :: l) := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc]
        rfl
      rw [hrev, hrep, hlrep, hlen]
      exact h2
termination_by x _ _ _ _ => x.length

private lemma run_splitB : ∀ (m : ℕ) (l p q s : List Bool) (v : Reg), p.length = m →
    ∃ v', Steps
      (mkCfg (some .splitB) v [] l (p ++ q) (List.replicate m true) [] [] s [])
      (mkCfg (some .initB) v' [] l q [] [true] [] (p.reverse ++ s) [])
      (m + 1)
  | 0, l, [], q, s, v, _ => by
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | 0, _, _ :: _, _, _, _, h => by simp at h
  | m + 1, _, [], _, _, _, h => by simp at h
  | m + 1, l, c :: ps, q, s, v, h => by
    have hps : ps.length = m := by simpa using h
    have hstep : multTM.step (mkCfg (some .splitB) v [] l ((c :: ps) ++ q)
        (List.replicate (m + 1) true) [] [] s []) =
        some (mkCfg (some .splitB) (v.1, some c, none) [] l (ps ++ q)
          (List.replicate m true) [] [] (c :: s) []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, List.replicate_succ]; rfl
    obtain ⟨v', hrest⟩ := run_splitB m l ps q (c :: s) (v.1, some c, none) hps
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_initB (l t b s : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .initB) v [] l t [] b [] s [])
      (mkCfg (some .splitA) v' [] l t [] (s.reverse ++ b) [] [] [])
      (s.length + 1) := by
  induction s generalizing b v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons c cs ih =>
    have hstep : multTM.step (mkCfg (some .initB) v [] l t [] b [] (c :: cs) []) =
        some (mkCfg (some .initB) (v.1, some c, none) [] l t [] (c :: b) [] cs []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (c :: b) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_splitA (l t b s : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .splitA) v [] l t [] b [] s [])
      (mkCfg (some .initA) v' [] l [] [true] b [] (t.reverse ++ s) [])
      (t.length + 1) := by
  induction t generalizing s v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons c ts ih =>
    have hstep : multTM.step (mkCfg (some .splitA) v [] l (c :: ts) [] b [] s []) =
        some (mkCfg (some .splitA) (v.1, some c, none) [] l ts [] b [] (c :: s) []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (c :: s) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_initA (l a b s : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .initA) v [] l [] a b [] s [])
      (mkCfg (some .mulLoop) v' [] l [] (s.reverse ++ a) b [] [] [])
      (s.length + 1) := by
  induction s generalizing a v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons c cs ih =>
    have hstep : multTM.step (mkCfg (some .initA) v [] l [] a b [] (c :: cs) []) =
        some (mkCfg (some .initA) (v.1, some c, none) [] l [] (c :: a) b [] cs []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (c :: a) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_addLoop (l t a b c s : List Bool) (carry : Bool) (r1 r2 : Option Bool) :
    Steps
      (mkCfg (some .addLoop) (carry, r1, r2) [] l t a b c s [])
      (mkCfg (some .restoreAcc) reg0 [] l (b.reverse ++ t) a [] [] ((addBits c b carry).reverse ++ s) [])
      (max c.length b.length + 1) := by
  induction c generalizing t b s carry r1 r2 with
  | nil =>
    induction b generalizing t s carry r1 r2 with
    | nil =>
      cases carry with
      | false =>
        exact Steps.single (by apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, addBits, reg0]; rfl)
      | true =>
        exact Steps.single (by apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, addBits, reg0]; rfl)
    | cons db bs ihb =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] l t a (db :: bs) [] s []) =
          some (mkCfg (some .addLoop) (carry && db, none, none)
            [] l (db :: t) a bs [] (xor db carry :: s) []) := by
        cases db <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihb (db :: t) (xor db carry :: s) (carry && db) none none
      have h2 := Steps.head hstep hrest
      have hcomm : (carry && db) = (db && carry) := Bool.and_comm carry db
      rw [hcomm] at h2
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2
  | cons da cs ihc =>
    cases b with
    | nil =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] l t a [] (da :: cs) s []) =
          some (mkCfg (some .addLoop) (da && carry, none, none)
            [] l t a [] cs (xor da carry :: s) []) := by
        cases da <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihc t [] (xor da carry :: s) (da && carry) none none
      have h2 := Steps.head hstep hrest
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2
    | cons db bs =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] l t a (db :: bs) (da :: cs) s []) =
          some (mkCfg (some .addLoop) ((da && db) || (carry && (da || db)), none, none)
            [] l (db :: t) a bs cs (xor (xor da db) carry :: s) []) := by
        cases da <;> cases db <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihc (db :: t) bs (xor (xor da db) carry :: s) ((da && db) || (carry && (da || db))) none none
      have h2 := Steps.head hstep hrest
      have hmax : max (da :: cs).length (db :: bs).length + 1 = max cs.length bs.length + 1 + 1 := by
        simp only [List.length_cons]; omega
      rw [hmax]
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2

private lemma run_restoreAcc (l t a c s : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreAcc) v [] l t a [] c s [])
      (mkCfg (some .restoreBShift) v' [] l t a [] (s.reverse ++ c) [] [])
      (s.length + 1) := by
  induction s generalizing c v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .restoreAcc) v [] l t a [] c (x :: xs) []) =
        some (mkCfg (some .restoreAcc) (v.1, some x, none) [] l t a [] (x :: c) xs []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (x :: c) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_restoreBShift (l t a b c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreBShift) v [] l t a b c [] [])
      (mkCfg (some .mulLoop) v' [] l [] a (false :: (t.reverse ++ b)) c [] [])
      (t.length + 1) := by
  induction t generalizing b v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .restoreBShift) v [] l (x :: xs) a b c [] []) =
        some (mkCfg (some .restoreBShift) (v.1, some x, none) [] l xs a (x :: b) c [] []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (x :: b) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_mulLoop (l a b c : List Bool) (v : Reg) :
    ∃ (b' c' : List Bool) (v' : Reg) (k : ℕ),
      val c' = val c + val a * val b ∧
      b'.length = b.length + a.length ∧
      c'.length ≤ max c.length (b.length + a.length) + a.length ∧
      k ≤ a.length * (2 * max c.length (b.length + a.length) + 2 * a.length + b.length + 6) + 1 ∧
      Steps (mkCfg (some .mulLoop) v [] l [] a b c [] [])
        (mkCfg (some .clearB) v' [] l [] [] b' c' [] []) k := by
  induction a generalizing b c v with
  | nil =>
    refine ⟨b, c, (false, none, none), 1, by simp, by simp, by omega, by omega, Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons bit as ih =>
    cases bit with
    | false =>
      have hstep : multTM.step (mkCfg (some .mulLoop) v [] l [] (false :: as) b c [] []) =
          some (mkCfg (some .mulLoop) (false, some false, none) [] l [] as (false :: b) c [] []) := by
        apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
      obtain ⟨b', c', v', k, hval, hblen, hclen, hk, hrun⟩ := ih (false :: b) c (false, some false, none)
      refine ⟨b', c', v', k + 1, ?_, ?_, ?_, ?_, Steps.head hstep hrun⟩
      · rw [hval, val_cons, val_cons]; simp; ring
      · simp at hblen ⊢; omega
      · simp at hclen ⊢; omega
      · simp only [List.length_cons] at hk ⊢
        set M := max c.length (b.length + (as.length + 1))
        have hM : max c.length (b.length + 1 + as.length) = M := by
          dsimp [M]; congr 1; omega
        rw [hM] at hk
        nlinarith only [hk]
    | true =>
      have hstep : multTM.step (mkCfg (some .mulLoop) v [] l [] (true :: as) b c [] []) =
          some (mkCfg (some .addLoop) reg0 [] l [] as b c [] []) := by
        apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, reg0]; rfl
      have hadd := run_addLoop l [] as b c [] false none none
      obtain ⟨v1, hacc⟩ := run_restoreAcc l b.reverse as [] (addBits c b false).reverse reg0
      obtain ⟨v2, hbsh⟩ := run_restoreBShift l b.reverse as [] (addBits c b false) v1
      have hacc' : Steps (mkCfg (some .restoreAcc) reg0 [] l b.reverse as [] [] (addBits c b false).reverse [])
          (mkCfg (some .restoreBShift) v1 [] l b.reverse as [] (addBits c b false) [] [])
          ((addBits c b false).length + 1) := by
        simpa using hacc
      have hbsh' : Steps (mkCfg (some .restoreBShift) v1 [] l b.reverse as [] (addBits c b false) [] [])
          (mkCfg (some .mulLoop) v2 [] l [] as (false :: b) (addBits c b false) [] [])
          (b.length + 1) := by
        simpa using hbsh
      have hadd' : Steps (mkCfg (some .addLoop) reg0 [] l [] as b c [] [])
          (mkCfg (some .restoreAcc) reg0 [] l b.reverse as [] [] (addBits c b false).reverse [])
          (max c.length b.length + 1) := by
        simpa [reg0] using hadd
      obtain ⟨b', c', v', k, hval, hblen, hclen, hk, hrun⟩ := ih (false :: b) (addBits c b false) v2
      have hcomb := (Steps.head hstep (hadd'.trans (hacc'.trans hbsh'))).trans hrun
      refine ⟨b', c', v', _, ?_, ?_, ?_, ?_, hcomb⟩
      · rw [hval, val_addBits, val_cons, val_cons]; simp; ring
      · simp at hblen ⊢; omega
      · have hlen_add := length_addBits_le c b false
        simp only [List.length_cons] at hclen ⊢
        omega
      · have hlen_add := length_addBits_le c b false
        simp only [List.length_cons] at hk ⊢
        set M := max c.length (b.length + (as.length + 1))
        have hM1 : max (addBits c b false).length (b.length + 1 + as.length) ≤ M + 1 := by
          dsimp [M]; omega
        have hM2 : max c.length b.length ≤ M := by
          dsimp [M]; omega
        nlinarith only [hk, hlen_add, hM1, hM2]

private lemma run_clearB (l b c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .clearB) v [] l [] [] b c [] [])
      (mkCfg (some .revAcc) v' [] l [] [] [] c [] [])
      (b.length + 1) := by
  induction b generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .clearB) v [] l [] [] (x :: xs) c [] []) =
        some (mkCfg (some .clearB) (v.1, some x, none) [] l [] [] xs c [] []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (v.1, some x, none)
    exact ⟨v', Steps.head hstep hrest⟩

private lemma run_revAcc (l t c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .revAcc) v [] l t [] [] c [] [])
      (mkCfg (some .normStrip) v' [] l (c.reverse ++ t) [] [] [] [] [false])
      (c.length + 1) := by
  induction c generalizing t v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .revAcc) v [] l t [] [] (x :: xs) [] []) =
        some (mkCfg (some .revAcc) (v.1, some x, none) [] l (x :: t) [] [] xs [] []) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (x :: t) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_emitBits (l t o : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .emitBits) v [] l t [] [] [] [] o)
      (mkCfg (some .emitLen) v' [] l [] [] [] [] [] (false :: bitEncode t.reverse ++ o))
      (t.length + 1) := by
  induction t generalizing o v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, bitEncode_list_nil]; rfl
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .emitBits) v [] l (x :: xs) [] [] [] [] o) =
        some (mkCfg (some .emitBits) (v.1, some x, none) [] l xs [] [] [] [] (true :: x :: false :: o)) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
    obtain ⟨v', hrest⟩ := ih (true :: x :: false :: o) (v.1, some x, none)
    refine ⟨v', ?_⟩
    have hbe : false :: bitEncode (x :: xs).reverse ++ o =
        false :: bitEncode xs.reverse ++ (true :: x :: false :: o) := by
      simp only [List.cons_append, List.reverse_cons, bitEncode_list_append, List.append_assoc]
      rfl
    rw [hbe]
    exact Steps.head hstep hrest

private lemma run_normStrip (l t : List Bool) (v : Reg) :
    ∃ v' k, k ≤ t.length + 1 ∧
      Steps
        (mkCfg (some .normStrip) v [] l t [] [] [] [] [false])
        (mkCfg (some .emitLen) v' [] l [] [] [] [] []
          (false :: bitEncode (stripLeadFalse t).reverse ++ [false])) k := by
  induction t generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), 1, le_rfl, Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, stripLeadFalse, bitEncode_list_nil]; rfl
  | cons x xs ih =>
    cases x with
    | false =>
      have hstep : multTM.step (mkCfg (some .normStrip) v [] l (false :: xs) [] [] [] [] [false]) =
          some (mkCfg (some .normStrip) (v.1, some false, none) [] l xs [] [] [] [] [false]) := by
        apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
      obtain ⟨v', k, hk, hrest⟩ := ih (v.1, some false, none)
      refine ⟨v', k + 1, by simp; omega, ?_⟩
      simpa [stripLeadFalse] using Steps.head hstep hrest
    | true =>
      have hstep : multTM.step (mkCfg (some .normStrip) v [] l (true :: xs) [] [] [] [] [false]) =
          some (mkCfg (some .emitBits) (v.1, some true, none) [] l xs [] [] [] [] [true, true, false, false]) := by
        apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl
      obtain ⟨v', hrest⟩ := run_emitBits l xs [true, true, false, false] (v.1, some true, none)
      refine ⟨v', xs.length + 1 + 1, by simp, ?_⟩
      have hbe : false :: bitEncode (stripLeadFalse (true :: xs)).reverse ++ [false] =
          false :: bitEncode xs.reverse ++ [true, true, false, false] := by
        simp only [stripLeadFalse, List.cons_append, List.reverse_cons, bitEncode_list_append,
          List.append_assoc]
        rfl
      rw [hbe]
      exact Steps.head hstep hrest

private lemma run_emitLen (n : ℕ) (o : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .emitLen) v [] (List.replicate n false) [] [] [] [] [] o)
      (mkCfg (some .finish) v' [] [] [] [] [] [] [] (bitEncode (List.replicate n false) ++ o))
      (n + 1) := by
  induction n generalizing o v with
  | zero =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, bitEncode_list_nil]; rfl
  | succ m ih =>
    have hstep : multTM.step (mkCfg (some .emitLen) v [] (List.replicate (m + 1) false) [] [] [] [] [] o) =
        some (mkCfg (some .emitLen) (v.1, some false, none) [] (List.replicate m false) [] [] [] [] []
          (true :: false :: false :: o)) := by
      apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, List.replicate_succ]; rfl
    obtain ⟨v', hrest⟩ := ih (true :: false :: false :: o) (v.1, some false, none)
    refine ⟨v', ?_⟩
    have hbe : bitEncode (List.replicate (m + 1) false) ++ o =
        bitEncode (List.replicate m false) ++ (true :: false :: false :: o) := by
      rw [List.replicate_succ', bitEncode_list_append, List.append_assoc]
      rfl
    rw [hbe]
    exact Steps.head hstep hrest

private lemma run_finish (o : List Bool) (v : Reg) :
    Steps (mkCfg (some .finish) v [] [] [] [] [] [] [] o) (haltList multTM o) 1 := by
  rw [haltList_multTM]
  exact Steps.single (by apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, reg0]; rfl)

/- ### Part 5: End-to-end execution and polynomial time bound -/

private def fTarget (bs : List Bool) : List Bool :=
  let n := bs.length / 2
  let m := (2 ^ n + value (bs.take n)) * (2 ^ n + value ((bs.drop n).take n))
  bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode m) ++ [false]

private lemma multTM_runs (bs : List Bool) :
    ∃ k ≤ 12 * bs.length ^ 2 + 40 * bs.length + 40,
      Steps (initList multTM bs) (haltList multTM (fTarget bs)) k := by
  rw [initList_multTM]
  let n := bs.length / 2
  let aL := bs.take n
  let bL := (bs.drop n).take n
  let lenL := List.replicate bs.length false
  have haL_len : aL.length = n := by
    dsimp [aL, n]; rw [List.length_take]; omega
  have hbL_len : bL.length = n := by
    dsimp [bL, n]; rw [List.length_take, List.length_drop]; omega
  have hn_le : n ≤ bs.length := Nat.div_le_self _ _
  -- Phase 1: Split and prepend leading 1 bits
  obtain ⟨v1, hsc⟩ := run_splitCount bs [] [] [] reg0
  have hrev_split : (bs.take (2 * n)).reverse = bL.reverse ++ aL.reverse := by
    rw [take_two_mul_eq_append, List.reverse_append]
  have hsc' : Steps (mkCfg (some .splitCount) reg0 bs [] [] [] [] [] [] [])
      (mkCfg (some .splitB) v1 [] lenL (bL.reverse ++ aL.reverse) (List.replicate n true) [] [] [] [])
      (n + 1) := by
    simpa [n, lenL, hrev_split] using hsc
  obtain ⟨v2, hsb⟩ := run_splitB n lenL bL.reverse aL.reverse [] v1 (by simp [hbL_len])
  have hsb' : Steps
      (mkCfg (some .splitB) v1 [] lenL (bL.reverse ++ aL.reverse) (List.replicate n true) [] [] [] [])
      (mkCfg (some .initB) v2 [] lenL aL.reverse [] [true] [] bL [])
      (n + 1) := by
    simpa using hsb
  obtain ⟨v3, hib⟩ := run_initB lenL aL.reverse [true] bL v2
  have hib' : Steps
      (mkCfg (some .initB) v2 [] lenL aL.reverse [] [true] [] bL [])
      (mkCfg (some .splitA) v3 [] lenL aL.reverse [] (bL.reverse ++ [true]) [] [] [])
      (n + 1) := by
    simpa [hbL_len] using hib
  obtain ⟨v4, hsa⟩ := run_splitA lenL aL.reverse (bL.reverse ++ [true]) [] v3
  have hsa' : Steps
      (mkCfg (some .splitA) v3 [] lenL aL.reverse [] (bL.reverse ++ [true]) [] [] [])
      (mkCfg (some .initA) v4 [] lenL [] [true] (bL.reverse ++ [true]) [] aL [])
      (n + 1) := by
    simpa [haL_len] using hsa
  obtain ⟨v5, hia⟩ := run_initA lenL [true] (bL.reverse ++ [true]) aL v4
  have hia' : Steps
      (mkCfg (some .initA) v4 [] lenL [] [true] (bL.reverse ++ [true]) [] aL [])
      (mkCfg (some .mulLoop) v5 [] lenL [] (aL.reverse ++ [true]) (bL.reverse ++ [true]) [] [] [])
      (n + 1) := by
    simpa [haL_len] using hia
  -- Phase 2: Multiplication
  obtain ⟨b', c', v6, kmul, hval, hblen, hclen, hkmul, hmul⟩ :=
    run_mulLoop lenL (aL.reverse ++ [true]) (bL.reverse ++ [true]) [] v5
  -- Phase 3: Clear bS, reverse acc, strip leading zeros, emit bits
  obtain ⟨v7, hcb⟩ := run_clearB lenL b' c' v6
  obtain ⟨v8, hracc⟩ := run_revAcc lenL [] c' v7
  have hracc' : Steps
      (mkCfg (some .revAcc) v7 [] lenL [] [] [] c' [] [])
      (mkCfg (some .normStrip) v8 [] lenL c'.reverse [] [] [] [] [false])
      (c'.length + 1) := by
    simpa using hracc
  obtain ⟨v9, knorm, hknorm, hnorm⟩ := run_normStrip lenL c'.reverse v8
  -- Phase 4: Emit length prefix and finish
  obtain ⟨v10, helen⟩ := run_emitLen bs.length (false :: bitEncode (stripLeadFalse c'.reverse).reverse ++ [false]) v9
  have hfin := run_finish
    (bitEncode (List.replicate bs.length false) ++ (false :: bitEncode (stripLeadFalse c'.reverse).reverse ++ [false])) v10
  have hout_eq :
      bitEncode (List.replicate bs.length false) ++ (false :: bitEncode (stripLeadFalse c'.reverse).reverse ++ [false]) =
      fTarget bs := by
    have hval_m : val c' = (2 ^ n + value aL) * (2 ^ n + value bL) := by
      rw [hval, val_nil, zero_add, val_reverse_append_true, val_reverse_append_true, haL_len, hbL_len]
    rw [reverse_stripLeadFalse_eq_encodeNat, hval_m]
    simp only [fTarget, bitEncode_nat_eq, List.cons_append, List.append_assoc, aL, bL, n]
  rw [hout_eq] at hfin
  have helen' : Steps
      (mkCfg (some .emitLen) v9 [] lenL [] [] [] [] []
        (false :: bitEncode (stripLeadFalse c'.reverse).reverse ++ [false]))
      (mkCfg (some .finish) v10 [] [] [] [] [] [] [] (fTarget bs))
      (bs.length + 1) := by
    simpa only [lenL, hout_eq] using helen
  have hfull := (((((((((hsc'.trans hsb').trans hib').trans hsa').trans hia').trans hmul).trans hcb).trans hracc').trans hnorm).trans helen').trans hfin
  refine ⟨_, ?_, hfull⟩
  simp only [List.length_nil, List.length_append, List.length_reverse, List.length_singleton,
    haL_len, hbL_len] at hblen hclen hkmul hknorm ⊢
  have hmax0 : max 0 (n + 1 + (n + 1)) = 2 * n + 2 := by omega
  rw [hmax0] at hclen hkmul
  nlinarith only [hn_le, hblen, hclen, hkmul, hknorm]

private def eIn : multTM.Γ multTM.k₀ ≃ Bool := Equiv.refl Bool

private def eOut : multTM.Γ multTM.k₁ ≃ Bool := Equiv.refl Bool

private lemma map_eIn (y : List Bool) : List.map eIn.invFun y = y := by
  induction y with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons b) ih

private lemma map_eOut (y : List Bool) : List.map eOut.invFun y = y := by
  induction y with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons b) ih

private lemma multTM_runs_for_tm (bs : List Bool) :
    ∃ k ≤ 12 * bs.length ^ 2 + 40 * bs.length + 40,
      (flip bind multTM.step)^[k] (some (initList multTM (List.map eIn.invFun (id bs)))) =
        Option.map (haltList multTM) (some (List.map eOut.invFun (id (fTarget bs)))) := by
  obtain ⟨k, hk, hrun⟩ := multTM_runs bs
  refine ⟨k, hk, ?_⟩
  rw [id_eq, id_eq, map_eIn, map_eOut]
  exact hrun

private noncomputable def multComputable :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) fTarget where
  tm := multTM
  inputAlphabet := eIn
  outputAlphabet := eOut
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 40
  outputsFun bs :=
    let hrun := multTM_runs_for_tm bs
    { steps := Classical.choose hrun
      evals_in_steps := (Classical.choose_spec hrun).2
      steps_le_m := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, id_eq] using (Classical.choose_spec hrun).1 }

theorem h1_proof : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1.H1 :=
  ⟨multComputable⟩

end PNeNPR1BinaryMult

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1.H1 :=
  PNeNPR1BinaryMult.h1_proof

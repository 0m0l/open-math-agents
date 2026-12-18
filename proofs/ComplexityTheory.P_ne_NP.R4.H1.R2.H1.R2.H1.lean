import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2
import Mathlib

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H1`

We prove that the binary multiplication map `fMult : List Bool → List Bool`, which splits its input
`x` into two `m`-bit little-endian halves `a = val (x.take m)` and `b = val ((x.drop m).take m)`
(with `m = x.length / 2`) and outputs `Computability.encodeNat (a * b)` when `2 ≤ a ∧ 2 ≤ b` (and
`[]` otherwise), is computable in polynomial time by a bundled multi-stack Turing machine
(`Turing.TM2ComputableInPolyTime id id fMult`).

The machine uses 7 boolean stacks (`inp`, `tmp`, `aS`, `bS`, `acc`, `sumRev`, `out`) and executes
four simple phases in quadratic time `≤ 5 * |x|^2 + 30 * |x| + 30`:
1. **Halving split**: Pop pairs of bits from `inp` onto `tmp` while tallying `m = |x| / 2` ticks on
   `aS` (discarding the trailing bit if `|x|` is odd), then pop `m` bits to `bS` and the rest to
   `aS`, leaving `aS = x.take m` and `bS = (x.drop m).take m`.
2. **Threshold check (`2 ≤ a ∧ 2 ≤ b`)**: Verify `aS.tail.any id = true` and `bS.tail.any id = true`
   (which is equivalent to `2 ≤ val aS ∧ 2 ≤ val bS`); if either fails, clear all stacks and halt
   with `out = []`.
3. **Grade-school binary multiplication**: Loop over LSB-first bits of `aS`, adding `bS` into `acc`
   whenever the bit is `true` and shifting `bS` left by pushing `false` on each iteration,
   preserving `val acc + val aS * val bS = a * b`.
4. **Canonical normalization**: Clear `bS`, reverse `acc` onto `tmp`, strip leading `false` bits,
   and reverse the remainder onto `out`, producing `Computability.encodeNat (a * b)`.
-/

namespace PNeNPBinaryMult

open Turing Turing.TM2.Stmt Computability

/- ### Part 1: Pure binary arithmetic lemmas -/

private def val (l : List Bool) : ℕ :=
  List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 l

@[simp] private lemma val_nil : val [] = 0 := rfl

@[simp] private lemma val_cons (b : Bool) (l : List Bool) :
    val (b :: l) = 2 * val l + cond b 1 0 := rfl

private lemma val_ge_two_iff (l : List Bool) :
    2 ≤ val l ↔ ∃ b t, l = b :: t ∧ t.any id = true := by
  cases l with
  | nil => simp
  | cons b t =>
    have hpos : 1 ≤ val t ↔ t.any id = true := by
      induction t with
      | nil => simp
      | cons c cs ih =>
        cases c with
        | true => simp [val_cons]
        | false =>
          simp only [val_cons, cond_false, add_zero, List.any_cons, id_eq, Bool.false_or, ← ih]
          omega
    constructor
    · intro h
      refine ⟨b, t, rfl, hpos.mp ?_⟩
      cases b <;> simp [val_cons] at h <;> omega
    · rintro ⟨_, _, h, hany⟩
      cases h
      have h1 := hpos.mpr hany
      cases b <;> simp [val_cons] <;> omega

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

private lemma encodeNat_zero : Computability.encodeNat 0 = [] := rfl

private lemma encodeNat_one : Computability.encodeNat 1 = [true] := rfl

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
        have htrue : (c :: cs).any id = true := by
          rw [List.any_eq_true]
          exact ⟨(c :: cs).getLast (List.cons_ne_nil c cs),
            List.getLast_mem (List.cons_ne_nil c cs), htlast (List.cons_ne_nil c cs)⟩
        have h1 : 2 ≤ val (false :: c :: cs) := (val_ge_two_iff _).mpr ⟨false, c :: cs, rfl, htrue⟩
        have h2 : val (false :: c :: cs) = 2 * val (c :: cs) := by
          rw [val_cons, cond_false, add_zero]
        omega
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

private lemma take_two_mul_eq_append (x : List Bool) :
    x.take (2 * (x.length / 2)) = x.take (x.length / 2) ++ (x.drop (x.length / 2)).take (x.length / 2) := by
  have hm : x.length / 2 + x.length / 2 = 2 * (x.length / 2) := by omega
  rw [← hm, List.take_add]

/- ### Part 2: 7-stack FinTM2 definition -/

private inductive Stack
  | inp | tmp | aS | bS | acc | sumRev | out
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.inp, .tmp, .aS, .bS, .acc, .sumRev, .out}
  complete s := by cases s <;> simp

private inductive Label
  | splitCount | splitB | splitA
  | checkAHead | checkATail | restoreA
  | checkBHead | checkBTail | restoreB0
  | mulLoop | addLoop | restoreAcc | restoreBShift
  | clearB | revAcc | normStrip | normCopy
  | cleanTmp | cleanA | cleanB | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.splitCount, .splitB, .splitA,
    .checkAHead, .checkATail, .restoreA,
    .checkBHead, .checkBTail, .restoreB0,
    .mulLoop, .addLoop, .restoreAcc, .restoreBShift,
    .clearB, .revAcc, .normStrip, .normCopy,
    .cleanTmp, .cleanA, .cleanB, .finish}
  complete l := by cases l <;> simp

private abbrev Reg := Bool × Option Bool × Option Bool

private def reg0 : Reg := (false, none, none)

private def prog : Label → Turing.TM2.Stmt (fun _ : Stack => Bool) Label Reg
  | .splitCount =>
    pop .inp (fun s o => (s.1, o, none)) <|
      pop .inp (fun s o => (s.1, s.2.1, o)) <|
        branch (fun s => s.2.1.isSome && s.2.2.isSome)
          (push .tmp (fun s => s.2.1.getD false) <|
            push .tmp (fun s => s.2.2.getD false) <|
              push .aS (fun _ => true) <|
                goto fun _ => .splitCount)
          (goto fun _ => .splitB)
  | .splitB =>
    pop .aS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (pop .tmp (fun s o => (s.1, o, none)) <|
          push .bS (fun s => s.2.1.getD false) <|
            goto fun _ => .splitB)
        (goto fun _ => .splitA)
  | .splitA =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .aS (fun s => s.2.1.getD false) <|
          goto fun _ => .splitA)
        (goto fun _ => .checkAHead)
  | .checkAHead =>
    pop .aS (fun _ o => (false, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .tmp (fun s => s.2.1.getD false) <|
          goto fun _ => .checkATail)
        (goto fun _ => .cleanTmp)
  | .checkATail =>
    pop .aS (fun s o => (s.1 || o.getD false, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .tmp (fun s => s.2.1.getD false) <|
          goto fun _ => .checkATail)
        (branch (fun s => s.1)
          (goto fun _ => .restoreA)
          (goto fun _ => .cleanTmp))
  | .restoreA =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .aS (fun s => s.2.1.getD false) <|
          goto fun _ => .restoreA)
        (goto fun _ => .checkBHead)
  | .checkBHead =>
    pop .bS (fun _ o => (false, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .tmp (fun s => s.2.1.getD false) <|
          goto fun _ => .checkBTail)
        (goto fun _ => .cleanTmp)
  | .checkBTail =>
    pop .bS (fun s o => (s.1 || o.getD false, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .tmp (fun s => s.2.1.getD false) <|
          goto fun _ => .checkBTail)
        (branch (fun s => s.1)
          (goto fun _ => .restoreB0)
          (goto fun _ => .cleanTmp))
  | .restoreB0 =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .bS (fun s => s.2.1.getD false) <|
          goto fun _ => .restoreB0)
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
        (goto fun _ => .normStrip)
  | .normStrip =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (branch (fun s => s.2.1.getD false)
          (push .out (fun _ => true) <| goto fun _ => .normCopy)
          (goto fun _ => .normStrip))
        (goto fun _ => .finish)
  | .normCopy =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (push .out (fun s => s.2.1.getD false) <| goto fun _ => .normCopy)
        (goto fun _ => .finish)
  | .cleanTmp =>
    pop .tmp (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (goto fun _ => .cleanTmp)
        (goto fun _ => .cleanA)
  | .cleanA =>
    pop .aS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (goto fun _ => .cleanA)
        (goto fun _ => .cleanB)
  | .cleanB =>
    pop .bS (fun s o => (s.1, o, none)) <|
      branch (fun s => s.2.1.isSome)
        (goto fun _ => .cleanB)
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

private def mkStk (i t a b c s o : List Bool) : Stack → List Bool
  | .inp => i
  | .tmp => t
  | .aS => a
  | .bS => b
  | .acc => c
  | .sumRev => s
  | .out => o

private abbrev mkCfg (l : Option Label) (v : Reg) (i t a b c s o : List Bool) : multTM.Cfg :=
  ⟨l, v, mkStk i t a b c s o⟩

@[simp] private lemma mkStk_inp (i t a b c s o : List Bool) : mkStk i t a b c s o .inp = i := rfl
@[simp] private lemma mkStk_tmp (i t a b c s o : List Bool) : mkStk i t a b c s o .tmp = t := rfl
@[simp] private lemma mkStk_aS (i t a b c s o : List Bool) : mkStk i t a b c s o .aS = a := rfl
@[simp] private lemma mkStk_bS (i t a b c s o : List Bool) : mkStk i t a b c s o .bS = b := rfl
@[simp] private lemma mkStk_acc (i t a b c s o : List Bool) : mkStk i t a b c s o .acc = c := rfl
@[simp] private lemma mkStk_sumRev (i t a b c s o : List Bool) : mkStk i t a b c s o .sumRev = s := rfl
@[simp] private lemma mkStk_out (i t a b c s o : List Bool) : mkStk i t a b c s o .out = o := rfl

@[simp] private lemma update_inp {inst : DecidableEq Stack} (i t a b c s o i' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .inp i' =
      mkStk i' t a b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_tmp {inst : DecidableEq Stack} (i t a b c s o t' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .tmp t' =
      mkStk i t' a b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_aS {inst : DecidableEq Stack} (i t a b c s o a' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .aS a' =
      mkStk i t a' b c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_bS {inst : DecidableEq Stack} (i t a b c s o b' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .bS b' =
      mkStk i t a b' c s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_acc {inst : DecidableEq Stack} (i t a b c s o c' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .acc c' =
      mkStk i t a b c' s o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_sumRev {inst : DecidableEq Stack} (i t a b c s o s' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .sumRev s' =
      mkStk i t a b c s' o := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[simp] private lemma update_out {inst : DecidableEq Stack} (i t a b c s o o' : List Bool) :
    @Function.update Stack (fun _ => List Bool) inst (mkStk i t a b c s o) .out o' =
      mkStk i t a b c s o' := by
  funext k; cases k <;> simp [Function.update, mkStk]

private def Steps (c₁ c₂ : multTM.Cfg) (k : ℕ) : Prop :=
  (flip bind multTM.step)^[k] (some c₁) = some c₂

private lemma Steps.refl (c : multTM.Cfg) : Steps c c 0 := rfl

private lemma Steps.single {c₁ c₂ : multTM.Cfg} (h : multTM.step c₁ = some c₂) :
    Steps c₁ c₂ 1 := by
  exact h

private lemma Steps.trans {c₁ c₂ c₃ : multTM.Cfg} {k₁ k₂ : ℕ}
    (h₁ : Steps c₁ c₂ k₁) (h₂ : Steps c₂ c₃ k₂) : Steps c₁ c₃ (k₁ + k₂) := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private lemma Steps.head {c₁ c₂ c₃ : multTM.Cfg} {k : ℕ}
    (h₁ : multTM.step c₁ = some c₂) (h₂ : Steps c₂ c₃ k) : Steps c₁ c₃ (k + 1) := by
  simpa [Nat.add_comm] using (Steps.single h₁).trans h₂

private lemma initList_multTM (x : List Bool) :
    initList multTM x = mkCfg (some .splitCount) reg0 x [] [] [] [] [] [] := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_multTM (o : List Bool) :
    haltList multTM o = mkCfg none reg0 [] [] [] [] [] [] o := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private lemma step_eq_aux {l : Label} {v : Reg} {i t a b c s o : List Bool} {cfg' : multTM.Cfg}
    (h : Turing.TM2.stepAux (prog l) v (mkStk i t a b c s o) = cfg') :
    multTM.step (mkCfg (some l) v i t a b c s o) = some cfg' :=
  congrArg some h

/- ### Part 4: Phase verification lemmas -/

private lemma run_splitCount : ∀ (x t a : List Bool) (v : Reg),
    ∃ v', Steps
      (mkCfg (some .splitCount) v x t a [] [] [] [])
      (mkCfg (some .splitB) v' [] ((x.take (2 * (x.length / 2))).reverse ++ t)
        (List.replicate (x.length / 2) true ++ a) [] [] [] [])
      (x.length / 2 + 1)
  | [], t, a, v => by
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | [u], t, a, v => by
    refine ⟨(v.1, some u, none), ?_⟩
    simpa using Steps.single (c₁ := mkCfg (some .splitCount) v [u] t a [] [] [] [])
      (c₂ := mkCfg (some .splitB) (v.1, some u, none) [] t a [] [] [] [])
      (by (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl))
  | u :: w :: xs, t, a, v => by
      have hlen : (u :: w :: xs).length / 2 = xs.length / 2 + 1 := by simp; omega
      have hstep : multTM.step (mkCfg (some .splitCount) v (u :: w :: xs) t a [] [] [] []) =
          some (mkCfg (some .splitCount) (v.1, some u, some w) xs (w :: u :: t) (true :: a) [] [] [] []) := by
        (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      obtain ⟨v', hrest⟩ := run_splitCount xs (w :: u :: t) (true :: a) (v.1, some u, some w)
      refine ⟨v', ?_⟩
      have h2 : Steps (mkCfg (some .splitCount) v (u :: w :: xs) t a [] [] [] [])
          (mkCfg (some .splitB) v' []
            ((xs.take (2 * (xs.length / 2))).reverse ++ (w :: u :: t))
            (List.replicate (xs.length / 2) true ++ (true :: a)) [] [] [] [])
          (xs.length / 2 + 1 + 1) :=
        Steps.head hstep hrest
      have hrev : ((u :: w :: xs).take (2 * ((u :: w :: xs).length / 2))).reverse ++ t =
          (xs.take (2 * (xs.length / 2))).reverse ++ (w :: u :: t) := by
        rw [hlen, show 2 * (xs.length / 2 + 1) = 2 * (xs.length / 2) + 2 by omega]
        simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
      have hrep : List.replicate ((u :: w :: xs).length / 2) true ++ a =
          List.replicate (xs.length / 2) true ++ (true :: a) := by
        rw [hlen, List.replicate_succ', List.append_assoc]
        rfl
      rw [hrev, hrep, hlen]
      exact h2
termination_by x _ _ _ => x.length

private lemma run_splitB : ∀ (m : ℕ) (p q b : List Bool) (v : Reg), p.length = m →
    ∃ v', Steps
      (mkCfg (some .splitB) v [] (p ++ q) (List.replicate m true) b [] [] [])
      (mkCfg (some .splitA) v' [] q [] (p.reverse ++ b) [] [] [])
      (m + 1)
  | 0, [], q, b, v, _ => by
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | 0, _ :: _, _, _, _, h => by simp at h
  | m + 1, [], _, _, _, h => by simp at h
  | m + 1, c :: ps, q, b, v, h => by
    have hps : ps.length = m := by simpa using h
    have hstep : multTM.step (mkCfg (some .splitB) v [] ((c :: ps) ++ q)
        (List.replicate (m + 1) true) b [] [] []) =
        some (mkCfg (some .splitB) (v.1, some c, none) [] (ps ++ q)
          (List.replicate m true) (c :: b) [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, List.replicate_succ]; rfl)
    obtain ⟨v', hrest⟩ := run_splitB m ps q (c :: b) (v.1, some c, none) hps
    refine ⟨v', ?_⟩
    have h2 := Steps.head hstep hrest
    simpa [List.reverse_cons, List.append_assoc] using h2

private lemma run_splitA (t a b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .splitA) v [] t a b [] [] [])
      (mkCfg (some .checkAHead) v' [] [] (t.reverse ++ a) b [] [] [])
      (t.length + 1) := by
  induction t generalizing a v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons c ts ih =>
    have hstep : multTM.step (mkCfg (some .splitA) v [] (c :: ts) a b [] [] []) =
        some (mkCfg (some .splitA) (v.1, some c, none) [] ts (c :: a) b [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (c :: a) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_checkATail (t a b : List Bool) (flag : Bool) (r1 r2 : Option Bool) :
    ∃ v', Steps
      (mkCfg (some .checkATail) (flag, r1, r2) [] t a b [] [] [])
      (mkCfg (some (if flag || a.any id then .restoreA else .cleanTmp)) v'
        [] (a.reverse ++ t) [] b [] [] [])
      (a.length + 1) := by
  induction a generalizing t flag r1 r2 with
  | nil =>
    refine ⟨(flag, none, none), Steps.single ?_⟩
    cases flag <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons c cs ih =>
    have hstep : multTM.step (mkCfg (some .checkATail) (flag, r1, r2) [] t (c :: cs) b [] [] []) =
        some (mkCfg (some .checkATail) (flag || c, some c, none) [] (c :: t) cs b [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (c :: t) (flag || c) (some c) none
    refine ⟨v', ?_⟩
    have hbool : (flag || (c :: cs).any id) = ((flag || c) || cs.any id) := by
      cases flag <;> cases c <;> simp
    rw [hbool]
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_restoreA (t a b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreA) v [] t a b [] [] [])
      (mkCfg (some .checkBHead) v' [] [] (t.reverse ++ a) b [] [] [])
      (t.length + 1) := by
  induction t generalizing a v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons c ts ih =>
    have hstep : multTM.step (mkCfg (some .restoreA) v [] (c :: ts) a b [] [] []) =
        some (mkCfg (some .restoreA) (v.1, some c, none) [] ts (c :: a) b [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (c :: a) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_checkBTail (t a b : List Bool) (flag : Bool) (r1 r2 : Option Bool) :
    ∃ v', Steps
      (mkCfg (some .checkBTail) (flag, r1, r2) [] t a b [] [] [])
      (mkCfg (some (if flag || b.any id then .restoreB0 else .cleanTmp)) v'
        [] (b.reverse ++ t) a [] [] [] [])
      (b.length + 1) := by
  induction b generalizing t flag r1 r2 with
  | nil =>
    refine ⟨(flag, none, none), Steps.single ?_⟩
    cases flag <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons c cs ih =>
    have hstep : multTM.step (mkCfg (some .checkBTail) (flag, r1, r2) [] t a (c :: cs) [] [] []) =
        some (mkCfg (some .checkBTail) (flag || c, some c, none) [] (c :: t) a cs [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (c :: t) (flag || c) (some c) none
    refine ⟨v', ?_⟩
    have hbool : (flag || (c :: cs).any id) = ((flag || c) || cs.any id) := by
      cases flag <;> cases c <;> simp
    rw [hbool]
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_restoreB0 (t a b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreB0) v [] t a b [] [] [])
      (mkCfg (some .mulLoop) v' [] [] a (t.reverse ++ b) [] [] [])
      (t.length + 1) := by
  induction t generalizing b v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons c ts ih =>
    have hstep : multTM.step (mkCfg (some .restoreB0) v [] (c :: ts) a b [] [] []) =
        some (mkCfg (some .restoreB0) (v.1, some c, none) [] ts a (c :: b) [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (c :: b) (v.1, some c, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_addLoop (t a b c s : List Bool) (carry : Bool) (r1 r2 : Option Bool) :
    Steps
      (mkCfg (some .addLoop) (carry, r1, r2) [] t a b c s [])
      (mkCfg (some .restoreAcc) reg0 [] (b.reverse ++ t) a [] [] ((addBits c b carry).reverse ++ s) [])
      (max c.length b.length + 1) := by
  induction c generalizing t b s carry r1 r2 with
  | nil =>
    induction b generalizing t s carry r1 r2 with
    | nil =>
      cases carry with
      | false =>
        exact Steps.single (by (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, addBits, reg0]; rfl))
      | true =>
        exact Steps.single (by (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, addBits, reg0]; rfl))
    | cons db bs ihb =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] t a (db :: bs) [] s []) =
          some (mkCfg (some .addLoop) (carry && db, none, none)
            [] (db :: t) a bs [] (xor db carry :: s) []) := by
        cases db <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihb (db :: t) (xor db carry :: s) (carry && db) none none
      have h2 := Steps.head hstep hrest
      have hcomm : (carry && db) = (db && carry) := Bool.and_comm carry db
      rw [hcomm] at h2
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2
  | cons da cs ihc =>
    cases b with
    | nil =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] t a [] (da :: cs) s []) =
          some (mkCfg (some .addLoop) (da && carry, none, none)
            [] t a [] cs (xor da carry :: s) []) := by
        cases da <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihc t [] (xor da carry :: s) (da && carry) none none
      have h2 := Steps.head hstep hrest
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2
    | cons db bs =>
      have hstep : multTM.step (mkCfg (some .addLoop) (carry, r1, r2) [] t a (db :: bs) (da :: cs) s []) =
          some (mkCfg (some .addLoop) ((da && db) || (carry && (da || db)), none, none)
            [] (db :: t) a bs cs (xor (xor da db) carry :: s) []) := by
        cases da <;> cases db <;> cases carry <;> (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      have hrest := ihc (db :: t) bs (xor (xor da db) carry :: s) ((da && db) || (carry && (da || db))) none none
      have h2 := Steps.head hstep hrest
      have hmax : max (da :: cs).length (db :: bs).length + 1 = max cs.length bs.length + 1 + 1 := by
        simp only [List.length_cons]; omega
      rw [hmax]
      simpa [addBits, List.reverse_cons, List.append_assoc] using h2

private lemma run_restoreAcc (t a c s : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreAcc) v [] t a [] c s [])
      (mkCfg (some .restoreBShift) v' [] t a [] (s.reverse ++ c) [] [])
      (s.length + 1) := by
  induction s generalizing c v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .restoreAcc) v [] t a [] c (x :: xs) []) =
        some (mkCfg (some .restoreAcc) (v.1, some x, none) [] t a [] (x :: c) xs []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (x :: c) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_restoreBShift (t a b c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .restoreBShift) v [] t a b c [] [])
      (mkCfg (some .mulLoop) v' [] [] a (false :: (t.reverse ++ b)) c [] [])
      (t.length + 1) := by
  induction t generalizing b v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .restoreBShift) v [] (x :: xs) a b c [] []) =
        some (mkCfg (some .restoreBShift) (v.1, some x, none) [] xs a (x :: b) c [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (x :: b) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_mulLoop (a b c : List Bool) (v : Reg) :
    ∃ (b' c' : List Bool) (v' : Reg) (k : ℕ),
      val c' = val c + val a * val b ∧
      b'.length = b.length + a.length ∧
      c'.length ≤ max c.length (b.length + a.length) + a.length ∧
      k ≤ a.length * (2 * max c.length (b.length + a.length) + 2 * a.length + b.length + 6) + 1 ∧
      Steps (mkCfg (some .mulLoop) v [] [] a b c [] [])
        (mkCfg (some .clearB) v' [] [] [] b' c' [] []) k := by
  induction a generalizing b c v with
  | nil =>
    refine ⟨b, c, (false, none, none), 1, by simp, by simp, by omega, by omega, Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons bit as ih =>
    cases bit with
    | false =>
      have hstep : multTM.step (mkCfg (some .mulLoop) v [] [] (false :: as) b c [] []) =
          some (mkCfg (some .mulLoop) (false, some false, none) [] [] as (false :: b) c [] []) := by
        (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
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
        nlinarith
    | true =>
      have hstep : multTM.step (mkCfg (some .mulLoop) v [] [] (true :: as) b c [] []) =
          some (mkCfg (some .addLoop) reg0 [] [] as b c [] []) := by
        (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, reg0]; rfl)
      have hadd := run_addLoop [] as b c [] false none none
      obtain ⟨v1, hacc⟩ := run_restoreAcc b.reverse as [] (addBits c b false).reverse reg0
      obtain ⟨v2, hbsh⟩ := run_restoreBShift b.reverse as [] (addBits c b false) v1
      have hacc' : Steps (mkCfg (some .restoreAcc) reg0 [] b.reverse as [] [] (addBits c b false).reverse [])
          (mkCfg (some .restoreBShift) v1 [] b.reverse as [] (addBits c b false) [] [])
          ((addBits c b false).length + 1) := by
        simpa using hacc
      have hbsh' : Steps (mkCfg (some .restoreBShift) v1 [] b.reverse as [] (addBits c b false) [] [])
          (mkCfg (some .mulLoop) v2 [] [] as (false :: b) (addBits c b false) [] [])
          (b.length + 1) := by
        simpa using hbsh
      have hadd' : Steps (mkCfg (some .addLoop) reg0 [] [] as b c [] [])
          (mkCfg (some .restoreAcc) reg0 [] b.reverse as [] [] (addBits c b false).reverse [])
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
        have hM1 : max (addBits c b false).length (b.length + 1 + as.length) ≤
            max c.length (b.length + (as.length + 1)) + 1 := by omega
        have hM2 : max c.length b.length ≤ max c.length (b.length + (as.length + 1)) := by omega
        nlinarith

private lemma run_clearB (b c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .clearB) v [] [] [] b c [] [])
      (mkCfg (some .revAcc) v' [] [] [] [] c [] [])
      (b.length + 1) := by
  induction b generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .clearB) v [] [] [] (x :: xs) c [] []) =
        some (mkCfg (some .clearB) (v.1, some x, none) [] [] [] xs c [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (v.1, some x, none)
    exact ⟨v', Steps.head hstep hrest⟩

private lemma run_revAcc (t c : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .revAcc) v [] t [] [] c [] [])
      (mkCfg (some .normStrip) v' [] (c.reverse ++ t) [] [] [] [] [])
      (c.length + 1) := by
  induction c generalizing t v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .revAcc) v [] t [] [] (x :: xs) [] []) =
        some (mkCfg (some .revAcc) (v.1, some x, none) [] (x :: t) [] [] xs [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (x :: t) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_normCopy (t o : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .normCopy) v [] t [] [] [] [] o)
      (mkCfg (some .finish) v' [] [] [] [] [] [] (t.reverse ++ o))
      (t.length + 1) := by
  induction t generalizing o v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .normCopy) v [] (x :: xs) [] [] [] [] o) =
        some (mkCfg (some .normCopy) (v.1, some x, none) [] xs [] [] [] [] (x :: o)) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (x :: o) (v.1, some x, none)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using Steps.head hstep hrest

private lemma run_normStrip (t : List Bool) (v : Reg) :
    ∃ v' k, k ≤ t.length + 1 ∧
      Steps
        (mkCfg (some .normStrip) v [] t [] [] [] [] [])
        (mkCfg (some .finish) v' [] [] [] [] [] [] (stripLeadFalse t).reverse) k := by
  induction t generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), 1, le_rfl, Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, stripLeadFalse]; rfl)
  | cons x xs ih =>
    cases x with
    | false =>
      have hstep : multTM.step (mkCfg (some .normStrip) v [] (false :: xs) [] [] [] [] []) =
          some (mkCfg (some .normStrip) (v.1, some false, none) [] xs [] [] [] [] []) := by
        (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      obtain ⟨v', k, hk, hrest⟩ := ih (v.1, some false, none)
      refine ⟨v', k + 1, by simp; omega, ?_⟩
      simpa [stripLeadFalse] using Steps.head hstep hrest
    | true =>
      have hstep : multTM.step (mkCfg (some .normStrip) v [] (true :: xs) [] [] [] [] []) =
          some (mkCfg (some .normCopy) (v.1, some true, none) [] xs [] [] [] [] [true]) := by
        (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
      obtain ⟨v', hrest⟩ := run_normCopy xs [true] (v.1, some true, none)
      refine ⟨v', xs.length + 1 + 1, by simp, ?_⟩
      simpa [stripLeadFalse, List.reverse_cons] using Steps.head hstep hrest

private lemma run_cleanTmp (t a b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .cleanTmp) v [] t a b [] [] [])
      (mkCfg (some .cleanA) v' [] [] a b [] [] [])
      (t.length + 1) := by
  induction t generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .cleanTmp) v [] (x :: xs) a b [] [] []) =
        some (mkCfg (some .cleanTmp) (v.1, some x, none) [] xs a b [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (v.1, some x, none)
    exact ⟨v', Steps.head hstep hrest⟩

private lemma run_cleanA (a b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .cleanA) v [] [] a b [] [] [])
      (mkCfg (some .cleanB) v' [] [] [] b [] [] [])
      (a.length + 1) := by
  induction a generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .cleanA) v [] [] (x :: xs) b [] [] []) =
        some (mkCfg (some .cleanA) (v.1, some x, none) [] [] xs b [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (v.1, some x, none)
    exact ⟨v', Steps.head hstep hrest⟩

private lemma run_cleanB (b : List Bool) (v : Reg) :
    ∃ v', Steps
      (mkCfg (some .cleanB) v [] [] [] b [] [] [])
      (mkCfg (some .finish) v' [] [] [] [] [] [] [])
      (b.length + 1) := by
  induction b generalizing v with
  | nil =>
    refine ⟨(v.1, none, none), Steps.single ?_⟩
    (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
  | cons x xs ih =>
    have hstep : multTM.step (mkCfg (some .cleanB) v [] [] [] (x :: xs) [] [] []) =
        some (mkCfg (some .cleanB) (v.1, some x, none) [] [] [] xs [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v', hrest⟩ := ih (v.1, some x, none)
    exact ⟨v', Steps.head hstep hrest⟩

private lemma run_finish (o : List Bool) (v : Reg) :
    Steps (mkCfg (some .finish) v [] [] [] [] [] [] o) (haltList multTM o) 1 := by
  rw [haltList_multTM]
  exact Steps.single (by (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg, reg0]; rfl))

/- ### Part 5: End-to-end execution and polynomial time bound -/

private def fMult (x : List Bool) : List Bool :=
  let m := x.length / 2
  let a := val (x.take m)
  let b := val ((x.drop m).take m)
  if 2 ≤ a ∧ 2 ≤ b then Computability.encodeNat (a * b) else []

private lemma run_cleanup_all (t a b : List Bool) (v : Reg) :
    Steps (mkCfg (some .cleanTmp) v [] t a b [] [] [])
      (haltList multTM [])
      (t.length + 1 + (a.length + 1) + (b.length + 1) + 1) := by
  obtain ⟨v1, h1⟩ := run_cleanTmp t a b v
  obtain ⟨v2, h2⟩ := run_cleanA a b v1
  obtain ⟨v3, h3⟩ := run_cleanB b v2
  exact ((h1.trans h2).trans h3).trans (run_finish [] v3)

private lemma multTM_runs (x : List Bool) :
    ∃ k ≤ 8 * x.length ^ 2 + 30 * x.length + 30,
      Steps (initList multTM x) (haltList multTM (fMult x)) k := by
  rw [initList_multTM]
  let m := x.length / 2
  let aL := x.take m
  let bL := (x.drop m).take m
  have haL_len : aL.length = m := by
    dsimp [aL, m]; rw [List.length_take]; omega
  have hbL_len : bL.length = m := by
    dsimp [bL, m]; rw [List.length_take, List.length_drop]; omega
  have hm_le : m ≤ x.length := Nat.div_le_self _ _
  -- Phase 1: Split x into aL and bL
  obtain ⟨v1, hsc⟩ := run_splitCount x [] [] reg0
  have hrev_split : (x.take (2 * m)).reverse = bL.reverse ++ aL.reverse := by
    rw [take_two_mul_eq_append, List.reverse_append]
  have hsc' : Steps (mkCfg (some .splitCount) reg0 x [] [] [] [] [] [])
      (mkCfg (some .splitB) v1 [] (bL.reverse ++ aL.reverse) (List.replicate m true) [] [] [] [])
      (m + 1) := by
    simpa [m, hrev_split] using hsc
  obtain ⟨v2, hsb⟩ := run_splitB m bL.reverse aL.reverse [] v1 (by simp [hbL_len])
  have hsb' : Steps
      (mkCfg (some .splitB) v1 [] (bL.reverse ++ aL.reverse) (List.replicate m true) [] [] [] [])
      (mkCfg (some .splitA) v2 [] aL.reverse [] bL [] [] [])
      (m + 1) := by
    simpa using hsb
  obtain ⟨v3, hsa⟩ := run_splitA aL.reverse [] bL v2
  have hsa' : Steps
      (mkCfg (some .splitA) v2 [] aL.reverse [] bL [] [] [])
      (mkCfg (some .checkAHead) v3 [] [] aL bL [] [] [])
      (m + 1) := by
    simpa [haL_len] using hsa
  have hphase1 : Steps (mkCfg (some .splitCount) reg0 x [] [] [] [] [] [])
      (mkCfg (some .checkAHead) v3 [] [] aL bL [] [] [])
      (m + 1 + (m + 1) + (m + 1)) :=
    (hsc'.trans hsb').trans hsa'
  -- Phase 2: Check 2 ≤ val aL and 2 ≤ val bL
  cases ha_cases : aL with
  | nil =>
    have hge : ¬ (2 ≤ val aL ∧ 2 ≤ val bL) := by simp [ha_cases]
    have hf : fMult x = [] := by dsimp [fMult]; rw [if_neg hge]
    rw [hf]
    rw [ha_cases] at hphase1
    have hstep : multTM.step (mkCfg (some .checkAHead) v3 [] [] [] bL [] [] []) =
        some (mkCfg (some .cleanTmp) (false, none, none) [] [] [] bL [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    have hcl := run_cleanup_all [] [] bL (false, none, none)
    refine ⟨_, ?_, hphase1.trans (Steps.head hstep hcl)⟩
    simp only [List.length_nil, hbL_len]
    nlinarith only [hm_le]
  | cons ah atail =>
    rw [ha_cases] at hphase1
    have hstep_ah : multTM.step (mkCfg (some .checkAHead) v3 [] [] (ah :: atail) bL [] [] []) =
        some (mkCfg (some .checkATail) (false, some ah, none) [] [ah] atail bL [] [] []) := by
      (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
    obtain ⟨v4, hcat⟩ := run_checkATail [ah] atail bL false (some ah) none
    by_cases ha_ok : atail.any id = true
    · have ha_ge2 : 2 ≤ val aL := (val_ge_two_iff aL).mpr ⟨ah, atail, ha_cases, ha_ok⟩
      have hcat' : Steps
          (mkCfg (some .checkATail) (false, some ah, none) [] [ah] atail bL [] [] [])
          (mkCfg (some .restoreA) v4 [] (atail.reverse ++ [ah]) [] bL [] [] [])
          (atail.length + 1) := by
        simpa [ha_ok] using hcat
      obtain ⟨v5, hra⟩ := run_restoreA (atail.reverse ++ [ah]) [] bL v4
      have hra' : Steps
          (mkCfg (some .restoreA) v4 [] (atail.reverse ++ [ah]) [] bL [] [] [])
          (mkCfg (some .checkBHead) v5 [] [] (ah :: atail) bL [] [] [])
          (atail.length + 1 + 1) := by
        simpa [List.reverse_append] using hra
      have htoB := (hphase1.trans (Steps.head hstep_ah hcat')).trans hra'
      cases hb_cases : bL with
      | nil =>
        have hge : ¬ (2 ≤ val aL ∧ 2 ≤ val bL) := by simp [hb_cases]
        have hf : fMult x = [] := by dsimp [fMult]; rw [if_neg hge]
        rw [hf]
        rw [hb_cases] at htoB
        have hstep_bh : multTM.step (mkCfg (some .checkBHead) v5 [] [] (ah :: atail) [] [] [] []) =
            some (mkCfg (some .cleanTmp) (false, none, none) [] [] (ah :: atail) [] [] [] []) := by
          (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
        have hcl := run_cleanup_all [] (ah :: atail) [] (false, none, none)
        refine ⟨_, ?_, htoB.trans (Steps.head hstep_bh hcl)⟩
        have hat : atail.length + 1 = m := by rw [← haL_len, ha_cases]; rfl
        simp only [List.length_nil, List.length_cons]
        nlinarith only [hm_le, hat]
      | cons bh btail =>
        rw [hb_cases] at htoB
        have hstep_bh : multTM.step (mkCfg (some .checkBHead) v5 [] [] (ah :: atail) (bh :: btail) [] [] []) =
            some (mkCfg (some .checkBTail) (false, some bh, none) [] [bh] (ah :: atail) btail [] [] []) := by
          (apply step_eq_aux; simp [prog, Turing.TM2.stepAux, mkCfg]; rfl)
        obtain ⟨v6, hcbt⟩ := run_checkBTail [bh] (ah :: atail) btail false (some bh) none
        by_cases hb_ok : btail.any id = true
        · have hb_ge2 : 2 ≤ val bL := (val_ge_two_iff bL).mpr ⟨bh, btail, hb_cases, hb_ok⟩
          have hf : fMult x = Computability.encodeNat (val aL * val bL) := by
            dsimp [fMult]; rw [if_pos ⟨ha_ge2, hb_ge2⟩]
          rw [hf]
          have hcbt' : Steps
              (mkCfg (some .checkBTail) (false, some bh, none) [] [bh] (ah :: atail) btail [] [] [])
              (mkCfg (some .restoreB0) v6 [] (btail.reverse ++ [bh]) (ah :: atail) [] [] [] [])
              (btail.length + 1) := by
            simpa [hb_ok] using hcbt
          obtain ⟨v7, hrb⟩ := run_restoreB0 (btail.reverse ++ [bh]) (ah :: atail) [] v6
          have hrb' : Steps
              (mkCfg (some .restoreB0) v6 [] (btail.reverse ++ [bh]) (ah :: atail) [] [] [] [])
              (mkCfg (some .mulLoop) v7 [] [] (ah :: atail) (bh :: btail) [] [] [])
              (btail.length + 1 + 1) := by
            simpa [List.reverse_append] using hrb
          -- Phase 3: Multiplication
          obtain ⟨b', c', v8, kmul, hval, hblen, hclen, hkmul, hmul⟩ :=
            run_mulLoop (ah :: atail) (bh :: btail) [] v7
          -- Phase 4: Normalization
          obtain ⟨v9, hcb⟩ := run_clearB b' c' v8
          obtain ⟨v10, hracc⟩ := run_revAcc [] c' v9
          obtain ⟨v11, knorm, hknorm, hnorm⟩ := run_normStrip c'.reverse v10
          have hfin := run_finish (stripLeadFalse c'.reverse).reverse v11
          have hout : (stripLeadFalse c'.reverse).reverse = Computability.encodeNat (val aL * val bL) := by
            rw [reverse_stripLeadFalse_eq_encodeNat, hval, ha_cases, hb_cases, val_nil, zero_add]
          rw [hout] at hfin
          have hnorm' : Steps (mkCfg (some .normStrip) v10 [] c'.reverse [] [] [] [] [])
              (mkCfg (some .finish) v11 [] [] [] [] [] [] (Computability.encodeNat (val aL * val bL))) knorm := by
            rwa [hout] at hnorm
          have hracc' : Steps (mkCfg (some .revAcc) v9 [] [] [] [] c' [] [])
              (mkCfg (some .normStrip) v10 [] c'.reverse [] [] [] [] []) (c'.length + 1) := by
            simpa using hracc
          have hfull := ((((((htoB.trans (Steps.head hstep_bh hcbt')).trans hrb').trans hmul).trans hcb).trans hracc').trans hnorm').trans hfin
          refine ⟨_, ?_, hfull⟩
          have hat : atail.length + 1 = m := by rw [← haL_len, ha_cases]; rfl
          have hbt : btail.length + 1 = m := by rw [← hbL_len, hb_cases]; rfl
          simp only [List.length_nil, List.length_cons, List.length_reverse] at hblen hclen hkmul hknorm ⊢
          have hmax0 : max 0 (btail.length + 1 + (atail.length + 1)) = 2 * m := by omega
          rw [hmax0] at hclen hkmul
          nlinarith only [hm_le, hat, hbt, hblen, hclen, hkmul, hknorm]
        · have hb_lt2 : ¬ 2 ≤ val bL := by
            intro h
            obtain ⟨b0, t0, heq, hany⟩ := (val_ge_two_iff bL).mp h
            rw [hb_cases] at heq
            cases heq
            exact hb_ok hany
          have hf : fMult x = [] := by
            dsimp [fMult]; rw [if_neg (fun h => hb_lt2 h.2)]
          rw [hf]
          have hcbt' : Steps
              (mkCfg (some .checkBTail) (false, some bh, none) [] [bh] (ah :: atail) btail [] [] [])
              (mkCfg (some .cleanTmp) v6 [] (btail.reverse ++ [bh]) (ah :: atail) [] [] [] [])
              (btail.length + 1) := by
            simpa [hb_ok] using hcbt
          have hcl := run_cleanup_all (btail.reverse ++ [bh]) (ah :: atail) [] v6
          refine ⟨_, ?_, (htoB.trans (Steps.head hstep_bh hcbt')).trans hcl⟩
          have hat : atail.length + 1 = m := by rw [← haL_len, ha_cases]; rfl
          have hbt : btail.length + 1 = m := by rw [← hbL_len, hb_cases]; rfl
          simp only [List.length_nil, List.length_cons, List.length_append, List.length_reverse]
          nlinarith only [hm_le, hat, hbt]
    · have ha_lt2 : ¬ 2 ≤ val aL := by
        intro h
        obtain ⟨a0, t0, heq, hany⟩ := (val_ge_two_iff aL).mp h
        rw [ha_cases] at heq
        cases heq
        exact ha_ok hany
      have hf : fMult x = [] := by
        dsimp [fMult]; rw [if_neg (fun h => ha_lt2 h.1)]
      rw [hf]
      have hcat' : Steps
          (mkCfg (some .checkATail) (false, some ah, none) [] [ah] atail bL [] [] [])
          (mkCfg (some .cleanTmp) v4 [] (atail.reverse ++ [ah]) [] bL [] [] [])
          (atail.length + 1) := by
        simpa [ha_ok] using hcat
      have hcl := run_cleanup_all (atail.reverse ++ [ah]) [] bL v4
      refine ⟨_, ?_, (hphase1.trans (Steps.head hstep_ah hcat')).trans hcl⟩
      have hat : atail.length + 1 = m := by rw [← haL_len, ha_cases]; rfl
      simp only [List.length_nil, List.length_cons, List.length_append, List.length_reverse, hbL_len]
      nlinarith only [hm_le, hat]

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

private lemma multTM_runs_for_tm (x : List Bool) :
    ∃ k ≤ 8 * x.length ^ 2 + 30 * x.length + 30,
      (flip bind multTM.step)^[k] (some (initList multTM (List.map eIn.invFun (id x)))) =
        Option.map (haltList multTM) (some (List.map eOut.invFun (id (fMult x)))) := by
  obtain ⟨k, hk, hrun⟩ := multTM_runs x
  refine ⟨k, hk, ?_⟩
  rw [id_eq, id_eq, map_eIn, map_eOut]
  exact hrun

private noncomputable def multComputable :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) fMult where
  tm := multTM
  inputAlphabet := eIn
  outputAlphabet := eOut
  time := Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 30
  outputsFun x :=
    let hrun := multTM_runs_for_tm x
    { steps := Classical.choose hrun
      evals_in_steps := (Classical.choose_spec hrun).2
      steps_le_m := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, id_eq] using (Classical.choose_spec hrun).1 }

theorem h1_proof : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H1 :=
  ⟨multComputable⟩

end PNeNPBinaryMult

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H1 :=
  PNeNPBinaryMult.h1_proof

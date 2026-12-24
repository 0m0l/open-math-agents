import OMAReductions.R_opg_p_vs_np_R7
import Mathlib

open Computability Turing StateTransition OMA.S_opg_p_vs_np

namespace OMA.R_opg_p_vs_np_R7.H2Proof

/-! ### Section 1: Pure list, bit-slicing, and Horner arithmetic helpers -/

private def parsePrefix : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: [] => none
  | true :: b :: rest => (parsePrefix rest).map fun p => (b :: p.1, p.2)

private lemma parsePrefix_encodeBitsWithEnd (x S : List Bool) :
    parsePrefix (encodeBitsWithEnd x ++ S) = some (x, S) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp [encodeBitsWithEnd, parsePrefix, ih]

private lemma parsePrefix_eq_some {u x S : List Bool} (h : parsePrefix u = some (x, S)) :
    u = encodeBitsWithEnd x ++ S := by
  match u with
  | [] => simp [parsePrefix] at h
  | false :: rest =>
    simp only [parsePrefix, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: [] => simp [parsePrefix] at h
  | true :: b :: rest =>
    simp only [parsePrefix, Option.map_eq_some_iff, Prod.exists] at h
    rcases h with ⟨x', S', hrec, hpair⟩
    cases hpair
    simp only [encodeBitsWithEnd, List.cons_append]
    rw [parsePrefix_eq_some hrec]

private def bitsToNat (l : List Bool) : ℕ :=
  l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0

private lemma testBit_bitsToNat (l : List Bool) (i : ℕ) :
    (bitsToNat l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    cases i with
    | zero =>
      simp only [bitsToNat, List.foldr_cons, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    | succ i =>
      simp only [bitsToNat, List.foldr_cons, Nat.testBit_succ, List.getD_cons_succ]
      change ((b.toNat + 2 * bitsToNat tl) / 2).testBit i = tl.getD i false
      have hdiv : (b.toNat + 2 * bitsToNat tl) / 2 = bitsToNat tl := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
      exact ih i

private def xorPad : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, [] => a :: xorPad as []
  | a :: as, b :: bs => xor a b :: xorPad as bs

private lemma xorPad_length (z s : List Bool) : (xorPad z s).length = z.length := by
  induction z generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases s with
    | nil => simp [xorPad, ih]
    | cons b bs => simp [xorPad, ih]

private lemma xorPad_getD (z s : List Bool) (k : ℕ) :
    (xorPad z s).getD k false =
      if k < z.length then xor (z.getD k false) (s.getD k false) else false := by
  induction z generalizing s k with
  | nil => simp [xorPad]
  | cons a as ih =>
    cases k with
    | zero =>
      cases s with
      | nil => simp [xorPad]
      | cons b bs => simp [xorPad]
    | succ k =>
      cases s with
      | nil =>
        simp only [xorPad, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, ih]
        simp
      | cons b bs =>
        simp only [xorPad, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, ih]

private lemma getD_drop (l : List Bool) (d k : ℕ) :
    (l.drop d).getD k false = l.getD (d + k) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma xor_block_eq (y S : List Bool) (m j : ℕ) (hm : m ≤ y.length) :
    (List.range m).map
        (((y.take m).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
          (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
            (2 ^ m) ^ j % 2 ^ m)).testBit) =
      xorPad (y.take m) (S.drop (j * m)) := by
  apply List.ext_getElem
  · simp [xorPad_length, hm]
  · intro k hk1 hk2
    have hkm : k < m := by simpa using hk1
    have hLHS :
        ((List.range m).map
          (((y.take m).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
            (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
              (2 ^ m) ^ j % 2 ^ m)).testBit))[k]'hk1 =
        ((bitsToNat (y.take m) ^^^ (bitsToNat S / (2 ^ m) ^ j % 2 ^ m)).testBit k) := by
      simp [bitsToNat]
    have hRHS : (xorPad (y.take m) (S.drop (j * m)))[k]'hk2 =
        (xorPad (y.take m) (S.drop (j * m))).getD k false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hLHS, hRHS, xorPad_getD, List.length_take, Nat.min_eq_left hm, if_pos hkm,
      Nat.testBit_xor, testBit_bitsToNat, Nat.testBit_mod_two_pow, decide_eq_true hkm,
      Bool.true_and, ← pow_mul, Nat.testBit_div_two_pow, testBit_bitsToNat, getD_drop]
    have hidx : k + m * j = j * m + k := by ring
    rw [hidx]

private def targetT (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (uy : List Bool × List Bool) : Bool :=
  match parsePrefix uy.1 with
  | none => false
  | some (x, S) =>
      let m := p.eval x.length
      let Q := q.eval x.length
      decide (m + (m + 1) * Q ≤ uy.2.length) &&
        (List.range (m + 1)).all fun j =>
          V (encodeBitsWithEnd x ++ (List.range m).map
              (((uy.2.take m).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
                  (2 ^ m) ^ j % 2 ^ m)).testBit),
            (uy.2.drop (m + j * Q)).take Q)

private lemma targetT_encodeBitsWithEnd (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (x S y : List Bool) :
    targetT p q V (encodeBitsWithEnd x ++ S, y) =
      (decide (p.eval x.length + (p.eval x.length + 1) * q.eval x.length ≤ y.length) &&
        (List.range (p.eval x.length + 1)).all fun j =>
          V (encodeBitsWithEnd x ++ (List.range (p.eval x.length)).map
              (((y.take (p.eval x.length)).foldr
                  (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
                  (2 ^ p.eval x.length) ^ j % 2 ^ p.eval x.length)).testBit),
            (y.drop (p.eval x.length + j * q.eval x.length)).take (q.eval x.length))) := by
  simp [targetT, parsePrefix_encodeBitsWithEnd]

private def polyDeg (p q : Polynomial ℕ) : ℕ :=
  max p.natDegree q.natDegree + 1

private def polyOf (p q : Polynomial ℕ) (which : Bool) : Polynomial ℕ :=
  if which then q else p

private lemma natDegree_lt_polyDeg (p q : Polynomial ℕ) (which : Bool) :
    (polyOf p q which).natDegree < polyDeg p q := by
  cases which <;> simp [polyOf, polyDeg]

private def coeffAt (P : Polynomial ℕ) (D : ℕ) (j : ℕ) : ℕ :=
  P.coeff (D - 1 - j)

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

private lemma hornerStep_eval (P : Polynomial ℕ) {D : ℕ} (hD : P.natDegree < D) (n : ℕ) :
    hornerStep P D n D 0 = P.eval n := by
  rw [hornerStep_eq, zero_mul, zero_add, ← Polynomial.eval_eq_sum_range' hD]

private def hornerPrefix (P : Polynomial ℕ) (D n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => hornerPrefix P D n j * n + P.coeff (D - 1 - j)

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
  simpa [hornerPrefix, hornerStep_eval P hD n] using h.symm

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

private def pushRev {α : Type*} (f : Bool → α) : List Bool → List α → List α
  | [], w => w
  | b :: l, w => pushRev f l (f b :: w)

private lemma pushRev_eq {α : Type*} (f : Bool → α) (l : List Bool) (w : List α) :
    pushRev f l w = l.reverse.map f ++ w := by
  induction l generalizing w with
  | nil => rfl
  | cons b l ih =>
    simp [pushRev, ih, List.reverse_cons, List.append_assoc]

private def encPush {α : Type*} (f : Bool → α) : List Bool → List α → List α
  | [], w => w
  | b :: l, w => encPush f l (f true :: f b :: w)

private lemma encPush_append {α : Type*} (f : Bool → α) (r₁ r₂ : List Bool) (w : List α) :
    encPush f (r₁ ++ r₂) w = encPush f r₂ (encPush f r₁ w) := by
  induction r₁ generalizing w with
  | nil => rfl
  | cons b r₁ ih => exact ih (f true :: f b :: w)

private lemma encPush_reverse {α : Type*} (f : Bool → α) (z rest : List Bool) :
    encPush f z.reverse (f false :: rest.map f) = (encodeBitsWithEnd z ++ rest).map f := by
  induction z with
  | nil => rfl
  | cons b zs ih =>
    rw [List.reverse_cons, encPush_append, ih]
    rfl

private def encPushX {α : Type*} (f : Bool → α) : List Bool → List α → List α
  | [], w => w
  | b :: l, w => encPushX f l (f true :: f true :: f true :: f b :: w)

private lemma encPushX_append {α : Type*} (f : Bool → α) (r₁ r₂ : List Bool) (w : List α) :
    encPushX f (r₁ ++ r₂) w = encPushX f r₂ (encPushX f r₁ w) := by
  induction r₁ generalizing w with
  | nil => rfl
  | cons b r₁ ih => exact ih (f true :: f true :: f true :: f b :: w)

private lemma encPushX_reverse {α : Type*} (f : Bool → α) (x z rest : List Bool) :
    encPushX f x.reverse (f true :: f false :: (encodeBitsWithEnd z ++ rest).map f) =
      (encodeBitPair (encodeBitsWithEnd x ++ z, rest)).map f := by
  induction x with
  | nil =>
    simp [encPushX, encodeBitPair, encodeBitsWithEnd]
  | cons b xs ih =>
    rw [List.reverse_cons, encPushX_append, ih]
    rfl

private lemma take_add_eq {α : Type*} (l : List α) (a b : ℕ) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons hd tl =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih tl

private lemma length_encodeBitPair_inner (x z w : List Bool) :
    (encodeBitPair (encodeBitsWithEnd x ++ z, w)).length =
      4 * x.length + 2 * z.length + w.length + 3 := by
  simp only [encodeBitPair, List.length_append, OMA.R_opg_p_vs_np_R7.length_encodeBitsWithEnd]
  ring

/-! ### Section 2: `RunTo` combinators and `FinTM2` construction -/

private structure RunTo (tm : FinTM2) (c₁ c₂ : tm.Cfg) (bound : ℕ) where
  steps : ℕ
  eval : (flip bind tm.step)^[steps] (some c₁) = some c₂
  le : steps ≤ bound

private def RunTo.refl {tm : FinTM2} (c : tm.Cfg) : RunTo tm c c 0 :=
  ⟨0, rfl, Nat.le_refl 0⟩

private def RunTo.one {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    RunTo tm c₁ c₂ 1 :=
  ⟨1, h, Nat.le_refl 1⟩

private def RunTo.trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {b₁ b₂ : ℕ}
    (r₁ : RunTo tm c₁ c₂ b₁) (r₂ : RunTo tm c₂ c₃ b₂) :
    RunTo tm c₁ c₃ (b₁ + b₂) where
  steps := r₁.steps + r₂.steps
  eval := by
    rw [Nat.add_comm, Function.iterate_add_apply, r₁.eval, r₂.eval]
  le := Nat.add_le_add r₁.le r₂.le

private def RunTo.weaken {tm : FinTM2} {c₁ c₂ : tm.Cfg} {b₁ b₂ : ℕ}
    (r : RunTo tm c₁ c₂ b₁) (h : b₁ ≤ b₂) : RunTo tm c₁ c₂ b₂ :=
  ⟨r.steps, r.eval, le_trans r.le h⟩

private def RunTo.step {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {b : ℕ}
    (h : tm.step c₁ = some c₂) (r : RunTo tm c₂ c₃ b) :
    RunTo tm c₁ c₃ (b + 1) :=
  ((RunTo.one h).trans r).weaken (by omega)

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

private inductive AuxK
  | rawIn
  | xRev
  | sStk
  | uM
  | uQ
  | zStk
  | cnt
  | t1
  | t2
  | t3
  | t4
  deriving DecidableEq

private def auxKEquivFin : AuxK ≃ Fin 11 where
  toFun
    | .rawIn => 0
    | .xRev => 1
    | .sStk => 2
    | .uM => 3
    | .uQ => 4
    | .zStk => 5
    | .cnt => 6
    | .t1 => 7
    | .t2 => 8
    | .t3 => 9
    | .t4 => 10
  invFun
    | ⟨0, _⟩ => .rawIn
    | ⟨1, _⟩ => .xRev
    | ⟨2, _⟩ => .sStk
    | ⟨3, _⟩ => .uM
    | ⟨4, _⟩ => .uQ
    | ⟨5, _⟩ => .zStk
    | ⟨6, _⟩ => .cnt
    | ⟨7, _⟩ => .t1
    | ⟨8, _⟩ => .t2
    | ⟨9, _⟩ => .t3
    | ⟨10, _⟩ => .t4
    | ⟨_ + 11, h⟩ => absurd h (by omega)
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxK := Fintype.ofEquiv (Fin 11) auxKEquivFin.symm

private structure AuxSt where
  rawIn : List Bool := []
  xRev : List Bool := []
  sStk : List Bool := []
  uM : List Bool := []
  uQ : List Bool := []
  zStk : List Bool := []
  cnt : List Bool := []
  t1 : List Bool := []
  t2 : List Bool := []
  t3 : List Bool := []
  t4 : List Bool := []

private def AuxSt.get (st : AuxSt) : AuxK → List Bool
  | .rawIn => st.rawIn
  | .xRev => st.xRev
  | .sStk => st.sStk
  | .uM => st.uM
  | .uQ => st.uQ
  | .zStk => st.zStk
  | .cnt => st.cnt
  | .t1 => st.t1
  | .t2 => st.t2
  | .t3 => st.t3
  | .t4 => st.t4

private def AuxSt.set (st : AuxSt) (k : AuxK) (l : List Bool) : AuxSt :=
  match k with
  | .rawIn => { st with rawIn := l }
  | .xRev => { st with xRev := l }
  | .sStk => { st with sStk := l }
  | .uM => { st with uM := l }
  | .uQ => { st with uQ := l }
  | .zStk => { st with zStk := l }
  | .cnt => { st with cnt := l }
  | .t1 => { st with t1 := l }
  | .t2 => { st with t2 := l }
  | .t3 => { st with t3 := l }
  | .t4 => { st with t4 := l }

private lemma AuxSt.get_set_self (st : AuxSt) (k : AuxK) (l : List Bool) :
    (st.set k l).get k = l := by
  cases k <;> rfl

private lemma AuxSt.set_set_self (st : AuxSt) (k : AuxK) (l₁ l₂ : List Bool) :
    (st.set k l₁).set k l₂ = st.set k l₂ := by
  cases k <;> rfl

private lemma AuxSt.set_get_self (st : AuxSt) (k : AuxK) :
    st.set k (st.get k) = st := by
  cases k <;> cases st <;> rfl

private def AuxSt.sumLen (st : AuxSt) : ℕ :=
  st.rawIn.length + st.xRev.length + st.sStk.length + st.uM.length + st.uQ.length +
    st.zStk.length + st.cnt.length + st.t1.length + st.t2.length + st.t3.length + st.t4.length

private inductive AuxL (D : ℕ)
  | parseU_tag
  | parseU_bit
  | readS
  | revS
  | moveM
  | moveQ
  | drainN
  | splitZ
  | revZ
  | checkOuter
  | checkInner
  | checkRestoreQ
  | checkRestoreCnt
  | checkRestoreY
  | loopHead
  | xorStep
  | restoreZ
  | popW
  | restoreQ
  | emitW
  | emitXor
  | emitX
  | restoreX
  | postV
  | hMulPop (which : Bool) (j : Fin D)
  | hMulAdd (which : Bool) (j : Fin D)
  | hMulRestore (which : Bool) (j : Fin D)
  | hMulMove (which : Bool) (j : Fin D)
  | drain (res : Bool) (i : Fin 11)

private def auxLEquiv (D : ℕ) :
    AuxL D ≃ Fin 24 ⊕ (Bool × Fin 4 × Fin D) ⊕ (Bool × Fin 11) where
  toFun
    | .parseU_tag => .inl 0
    | .parseU_bit => .inl 1
    | .readS => .inl 2
    | .revS => .inl 3
    | .moveM => .inl 4
    | .moveQ => .inl 5
    | .drainN => .inl 6
    | .splitZ => .inl 7
    | .revZ => .inl 8
    | .checkOuter => .inl 9
    | .checkInner => .inl 10
    | .checkRestoreQ => .inl 11
    | .checkRestoreCnt => .inl 12
    | .checkRestoreY => .inl 13
    | .loopHead => .inl 14
    | .xorStep => .inl 15
    | .restoreZ => .inl 16
    | .popW => .inl 17
    | .restoreQ => .inl 18
    | .emitW => .inl 19
    | .emitXor => .inl 20
    | .emitX => .inl 21
    | .restoreX => .inl 22
    | .postV => .inl 23
    | .hMulPop w j => .inr (.inl (w, 0, j))
    | .hMulAdd w j => .inr (.inl (w, 1, j))
    | .hMulRestore w j => .inr (.inl (w, 2, j))
    | .hMulMove w j => .inr (.inl (w, 3, j))
    | .drain r i => .inr (.inr (r, i))
  invFun
    | .inl ⟨0, _⟩ => .parseU_tag
    | .inl ⟨1, _⟩ => .parseU_bit
    | .inl ⟨2, _⟩ => .readS
    | .inl ⟨3, _⟩ => .revS
    | .inl ⟨4, _⟩ => .moveM
    | .inl ⟨5, _⟩ => .moveQ
    | .inl ⟨6, _⟩ => .drainN
    | .inl ⟨7, _⟩ => .splitZ
    | .inl ⟨8, _⟩ => .revZ
    | .inl ⟨9, _⟩ => .checkOuter
    | .inl ⟨10, _⟩ => .checkInner
    | .inl ⟨11, _⟩ => .checkRestoreQ
    | .inl ⟨12, _⟩ => .checkRestoreCnt
    | .inl ⟨13, _⟩ => .checkRestoreY
    | .inl ⟨14, _⟩ => .loopHead
    | .inl ⟨15, _⟩ => .xorStep
    | .inl ⟨16, _⟩ => .restoreZ
    | .inl ⟨17, _⟩ => .popW
    | .inl ⟨18, _⟩ => .restoreQ
    | .inl ⟨19, _⟩ => .emitW
    | .inl ⟨20, _⟩ => .emitXor
    | .inl ⟨21, _⟩ => .emitX
    | .inl ⟨22, _⟩ => .restoreX
    | .inl ⟨23, _⟩ => .postV
    | .inl ⟨_ + 24, h⟩ => absurd h (by omega)
    | .inr (.inl (w, ⟨0, _⟩, j)) => .hMulPop w j
    | .inr (.inl (w, ⟨1, _⟩, j)) => .hMulAdd w j
    | .inr (.inl (w, ⟨2, _⟩, j)) => .hMulRestore w j
    | .inr (.inl (w, ⟨3, _⟩, j)) => .hMulMove w j
    | .inr (.inl (_, ⟨_ + 4, h⟩, _)) => absurd h (by omega)
    | .inr (.inr (r, i)) => .drain r i
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with i | (⟨w, i, j⟩ | ⟨r, i⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl

private instance (D : ℕ) : Fintype (AuxL D) := Fintype.ofEquiv _ (auxLEquiv D).symm

private def hornerStart (D : ℕ) (which : Bool) (j : ℕ) : AuxL D :=
  if h : j < D then .hMulPop which ⟨j, h⟩ else if which then .moveQ else .moveM

private abbrev liftΓ (tm : FinTM2) : tm.K ⊕ AuxK → Type :=
  Sum.rec tm.Γ (fun _ => Bool)

private abbrev Liftσ (tm : FinTM2) : Type :=
  tm.σ × Option Bool × Option Bool

private def liftStmt (tm : FinTM2) (D : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (tm.Λ ⊕ AuxL D) (Liftσ tm)
  | .push s f q => .push (.inl s) (fun v => f v.1) (liftStmt tm D q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm D q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (liftStmt tm D q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm D q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm D q₁) (liftStmt tm D q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .postV)

private def auxStmt {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V)
    (p q : Polynomial ℕ) :
    AuxL (polyDeg p q) →
      TM2.Stmt (liftΓ c.tm) (c.tm.Λ ⊕ AuxL (polyDeg p q)) (Liftσ c.tm)
  | .parseU_tag =>
    .pop (.inr .rawIn) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1 == some true)
        (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2 == some true)
            (.goto (fun _ => .inr .parseU_bit))
            (.goto (fun _ => .inr .readS))))
        (.goto (fun _ => .inr (.drain false 0))))
  | .parseU_bit =>
    .pop (.inr .rawIn) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1 == some true)
        (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
          (.push (.inr .xRev) (fun v => v.2.2.getD false)
            (.push (.inr .t1) (fun _ => false)
              (.goto (fun _ => .inr .parseU_tag)))))
        (.goto (fun _ => .inr (.drain false 0))))
  | .readS =>
    .pop (.inr .rawIn) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1 == some true)
        (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
          (.push (.inr .t2) (fun v => v.2.2.getD false)
            (.goto (fun _ => .inr .readS))))
        (.goto (fun _ => .inr .revS)))
  | .revS =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .sStk) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .revS)))
        (.goto (fun _ => .inr (hornerStart (polyDeg p q) false 0))))
  | .hMulPop which j =>
    .pop (.inr .cnt) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr (.hMulAdd which j)))
        (pushList (.inr .t3)
          (List.replicate (coeffAt (polyOf p q which) (polyDeg p q) j.val) false)
          (.goto (fun _ => .inr (.hMulMove which j)))))
  | .hMulAdd which j =>
    .pop (.inr .t1) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t2) (fun _ => false)
          (.push (.inr .t3) (fun _ => false)
            (.goto (fun _ => .inr (.hMulAdd which j)))))
        (.goto (fun _ => .inr (.hMulRestore which j))))
  | .hMulRestore which j =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t1) (fun _ => false)
          (.goto (fun _ => .inr (.hMulRestore which j))))
        (.goto (fun _ => .inr (.hMulPop which j))))
  | .hMulMove which j =>
    .pop (.inr .t3) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .cnt) (fun _ => false)
          (.goto (fun _ => .inr (.hMulMove which j))))
        (.goto (fun _ => .inr (hornerStart (polyDeg p q) which (j.val + 1)))))
  | .moveM =>
    .pop (.inr .cnt) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .uM) (fun _ => false)
          (.goto (fun _ => .inr .moveM)))
        (.goto (fun _ => .inr (hornerStart (polyDeg p q) true 0))))
  | .moveQ =>
    .pop (.inr .cnt) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .uQ) (fun _ => false)
          (.goto (fun _ => .inr .moveQ)))
        (.goto (fun _ => .inr .drainN)))
  | .drainN =>
    .pop (.inr .t1) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .drainN))
        (.goto (fun _ => .inr .splitZ)))
  | .splitZ =>
    .pop (.inr .uM) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2.isSome)
            (.push (.inr .t2) (fun v => v.2.2.getD false)
              (.push (.inr .cnt) (fun _ => false)
                (.goto (fun _ => .inr .splitZ))))
            (.goto (fun _ => .inr (.drain false 0)))))
        (.push (.inr .cnt) (fun _ => false)
          (.goto (fun _ => .inr .revZ))))
  | .revZ =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .zStk) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .revZ)))
        (.goto (fun _ => .inr .checkOuter)))
  | .checkOuter =>
    .pop (.inr .cnt) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t1) (fun _ => false)
          (.goto (fun _ => .inr .checkInner)))
        (.goto (fun _ => .inr .checkRestoreCnt)))
  | .checkInner =>
    .pop (.inr .uQ) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t3) (fun _ => false)
          (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (.inr .t2) (fun v => v.2.2.getD false)
                (.goto (fun _ => .inr .checkInner)))
              (.goto (fun _ => .inr (.drain false 0))))))
        (.goto (fun _ => .inr .checkRestoreQ)))
  | .checkRestoreQ =>
    .pop (.inr .t3) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .uQ) (fun _ => false)
          (.goto (fun _ => .inr .checkRestoreQ)))
        (.goto (fun _ => .inr .checkOuter)))
  | .checkRestoreCnt =>
    .pop (.inr .t1) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .cnt) (fun _ => false)
          (.goto (fun _ => .inr .checkRestoreCnt)))
        (.goto (fun _ => .inr .checkRestoreY)))
  | .checkRestoreY =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .rawIn) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .checkRestoreY)))
        (.goto (fun _ => .inr .loopHead)))
  | .loopHead =>
    .pop (.inr .cnt) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr .xorStep))
        (.goto (fun _ => .inr (.drain true 0))))
  | .xorStep =>
    .pop (.inr .zStk) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t2) (fun v => v.2.1.getD false)
          (.pop (.inr .sStk) (fun v o => (v.1, v.2.1, o))
            (.push (.inr .t1) (fun v => xor (v.2.1.getD false) (v.2.2.getD false))
              (.goto (fun _ => .inr .xorStep)))))
        (.goto (fun _ => .inr .restoreZ)))
  | .restoreZ =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .zStk) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .restoreZ)))
        (.goto (fun _ => .inr .popW)))
  | .popW =>
    .pop (.inr .uQ) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t3) (fun _ => false)
          (.pop (.inr .rawIn) (fun v o => (v.1, v.2.1, o))
            (.push (.inr .t4) (fun v => v.2.2.getD false)
              (.goto (fun _ => .inr .popW)))))
        (.goto (fun _ => .inr .restoreQ)))
  | .restoreQ =>
    .pop (.inr .t3) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .uQ) (fun _ => false)
          (.goto (fun _ => .inr .restoreQ)))
        (.goto (fun _ => .inr .emitW)))
  | .emitW =>
    .pop (.inr .t4) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inl c.tm.k₀) (fun v => c.inputAlphabet.invFun (v.2.1.getD false))
          (.goto (fun _ => .inr .emitW)))
        (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun false)
          (.goto (fun _ => .inr .emitXor))))
  | .emitXor =>
    .pop (.inr .t1) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inl c.tm.k₀) (fun v => c.inputAlphabet.invFun (v.2.1.getD false))
          (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
            (.goto (fun _ => .inr .emitXor))))
        (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun false)
          (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
            (.goto (fun _ => .inr .emitX)))))
  | .emitX =>
    .pop (.inr .xRev) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .t2) (fun v => v.2.1.getD false)
          (.push (.inl c.tm.k₀) (fun v => c.inputAlphabet.invFun (v.2.1.getD false))
            (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
              (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
                (.push (.inl c.tm.k₀) (fun _ => c.inputAlphabet.invFun true)
                  (.goto (fun _ => .inr .emitX)))))))
        (.goto (fun _ => .inr .restoreX)))
  | .restoreX =>
    .pop (.inr .t2) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.push (.inr .xRev) (fun v => v.2.1.getD false)
          (.goto (fun _ => .inr .restoreX)))
        (.load (fun _ => (c.tm.initialState, none, none))
          (.goto (fun _ => .inl c.tm.main))))
  | .postV =>
    .pop (.inl c.tm.k₁) (fun v o => (v.1, o.map c.outputAlphabet, none))
      (.branch (fun v => v.2.1 == some true)
        (.goto (fun _ => .inr .loopHead))
        (.goto (fun _ => .inr (.drain false 0))))
  | .drain res i =>
    .pop (.inr (auxKEquivFin.symm i)) (fun v o => (v.1, o, none))
      (.branch (fun v => v.2.1.isSome)
        (.goto (fun _ => .inr (.drain res i)))
        (if h : i.val + 1 < 11 then
          .goto (fun _ => .inr (.drain res ⟨i.val + 1, h⟩))
        else
          .push (.inr .rawIn) (fun _ => res)
            (.load (fun _ => (c.tm.initialState, none, none)) .halt)))

private abbrev wrapTM {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V)
    (p q : Polynomial ℕ) : FinTM2 where
  K := c.tm.K ⊕ AuxK
  kDecidableEq := inferInstance
  kFin := @instFintypeSum c.tm.K AuxK c.tm.kFin inferInstance
  k₀ := .inr .rawIn
  k₁ := .inr .rawIn
  Γ := liftΓ c.tm
  Λ := c.tm.Λ ⊕ AuxL (polyDeg p q)
  main := .inr .parseU_tag
  ΛFin := @instFintypeSum c.tm.Λ (AuxL (polyDeg p q)) c.tm.ΛFin inferInstance
  σ := Liftσ c.tm
  initialState := (c.tm.initialState, none, none)
  σFin := @instFintypeProd c.tm.σ (Option Bool × Option Bool) c.tm.σFin inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => liftStmt c.tm (polyDeg p q) (c.tm.m l)
    | .inr l => auxStmt c p q l

private def mkStk (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : AuxSt) :
    ∀ s', List (liftΓ tm s')
  | .inl s => S s
  | .inr k => st.get k

private def singleK₀ (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ s, List (tm.Γ s) :=
  Function.update (fun _ => []) tm.k₀ w

private lemma singleK₀_self (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w tm.k₀ = w := by
  simp [singleK₀]

private lemma singleK₀_nil (tm : FinTM2) :
    singleK₀ tm [] = fun _ => [] := by
  funext s
  by_cases h : s = tm.k₀
  · subst h; simp [singleK₀]
  · simp [singleK₀, h]

private lemma update_singleK₀ (tm : FinTM2) (w w' : List (tm.Γ tm.k₀)) :
    Function.update (singleK₀ tm w) tm.k₀ w' = singleK₀ tm w' := by
  simp [singleK₀]

private lemma singleK₀_eq_initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK₀ tm w = (initList tm w).stk := by
  funext s
  dsimp only [singleK₀, initList]
  by_cases h : s = tm.k₀
  · subst h; rw [Function.update_self, dif_pos rfl]; rfl
  · rw [Function.update_of_ne h, dif_neg h]

private lemma update_mkStk_inl (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : AuxSt)
    (s : tm.K) (xs : List (tm.Γ s)) :
    Function.update (mkStk tm S st) (.inl s) xs = mkStk tm (Function.update S s xs) st := by
  funext s'
  rcases s' with j | k
  · by_cases h : j = s
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]

private lemma update_mkStk_inr (tm : FinTM2) (S : ∀ s, List (tm.Γ s)) (st : AuxSt)
    (k : AuxK) (l : List Bool) :
    Function.update (mkStk tm S st) (.inr k) l = mkStk tm S (st.set k l) := by
  funext s'
  rcases s' with j | b
  · simp [mkStk]
  · by_cases h : b = k
    · subst h
      rw [Function.update_self]
      cases b <;> rfl
    · rw [Function.update_of_ne (by simp [h])]
      cases k <;> cases b <;> first | rfl | exact absurd rfl h

private def auxCfg {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (l : AuxL (polyDeg p q)) (ob : Option Bool × Option Bool)
    (S : ∀ s, List (c.tm.Γ s)) (st : AuxSt) : (wrapTM c p q).Cfg where
  l := some (.inr l)
  var := (c.tm.initialState, ob)
  stk := mkStk c.tm S st

private def liftCfg {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (cfg : c.tm.Cfg) : (wrapTM c p q).Cfg where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr .postV)
  var := (cfg.var, none, none)
  stk := mkStk c.tm cfg.stk st

private lemma stepAux_liftStmt {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (stmt : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (v : c.tm.σ) (S : ∀ s, List (c.tm.Γ s)) :
    TM2.stepAux (liftStmt c.tm (polyDeg p q) stmt) (v, none, none) (mkStk c.tm S st) =
      liftCfg c p q st (TM2.stepAux stmt v S) := by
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

private lemma step_liftCfg {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (wrapTM c p q).step (liftCfg c p q st cfg) = some (liftCfg c p q st cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c p q st (c.tm.m l) v S)

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_liftCfg {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM c p q).step)^[n] (some (liftCfg c p q st cfg)) =
      some (liftCfg c p q st cfg') := by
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
      change (flip bind (wrapTM c p q).step)^[n]
        ((wrapTM c p q).step (liftCfg c p q st cfg)) = _
      rw [step_liftCfg c p q st hstep]
      exact ih h

private lemma initList_wrapTM {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (w : List Bool) :
    initList (wrapTM c p q) w =
      auxCfg c p q .parseU_tag (none, none) (fun _ => []) { rawIn := w } := by
  simp only [initList, auxCfg]
  congr 1
  funext s'
  rcases s' with j | b
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [mkStk, AuxSt.get]

private lemma haltList_wrapTM {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (res : Bool) :
    haltList (wrapTM c p q) [res] =
      ⟨none, (c.tm.initialState, none, none), mkStk c.tm (fun _ => []) { rawIn := [res] }⟩ := by
  simp only [haltList]
  congr 1
  funext s'
  rcases s' with j | b
  · rw [dif_neg (by simp)]; rfl
  · cases b <;> simp [mkStk, AuxSt.get]

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]; rw [dif_pos rfl]; rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]; rw [dif_neg hk]

/-! ### Section 3: Phase execution lemmas -/

/-! #### Phase 5: Drain all auxiliary stacks and halt -/

private def run_drain_step {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (res : Bool) (i : Fin 11) (hi : i.val + 1 < 11)
    (st : AuxSt) (l : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.drain res i) ob (fun _ => []) (st.set (auxKEquivFin.symm i) l))
      (auxCfg c p q (.drain res ⟨i.val + 1, hi⟩) (none, none) (fun _ => [])
        (st.set (auxKEquivFin.symm i) []))
      (l.length + 1) := by
  induction l generalizing ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get_set_self, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set_set_self, dif_pos hi]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.drain res i) ob (fun _ => []) (st.set (auxKEquivFin.symm i) (b :: tl))) =
        some (auxCfg c p q (.drain res i) (some b, none) (fun _ => [])
          (st.set (auxKEquivFin.symm i) tl)) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get_set_self, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        update_mkStk_inr, AuxSt.set_set_self]
      rfl
    exact (RunTo.step hstep (ih (some b, none))).weaken (by simp)

private lemma auxKEquivFin_symm_10 : auxKEquivFin.symm 10 = .t4 := rfl

private def run_drain_last {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (res : Bool) (l : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.drain res 10) ob (fun _ => []) { t4 := l })
      (haltList (wrapTM c p q) [res])
      (l.length + 1) := by
  induction l generalizing ob with
  | nil =>
    refine RunTo.one ?_
    rw [haltList_wrapTM]
    have hnot : ¬ ((10 : Fin 11).val + 1 < 11) := by decide
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      auxKEquivFin_symm_10, AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, dif_neg hnot]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.drain res 10) ob (fun _ => []) { t4 := b :: tl }) =
        some (auxCfg c p q (.drain res 10) (some b, none) (fun _ => []) { t4 := tl }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        auxKEquivFin_symm_10, AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    exact (RunTo.step hstep (ih (some b, none))).weaken (by simp)

private def run_drain {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (res : Bool) (st : AuxSt) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.drain res 0) ob (fun _ => []) st)
      (haltList (wrapTM c p q) [res])
      (st.sumLen + 11) := by
  let s0 := st
  have h0 := run_drain_step c p q res 0 (by omega) s0 s0.rawIn ob
  have e0 : s0.set (auxKEquivFin.symm 0) s0.rawIn = s0 := s0.set_get_self .rawIn
  rw [e0] at h0
  let s1 := s0.set .rawIn []
  have h1 := run_drain_step c p q res 1 (by omega) s1 s0.xRev (none, none)
  have e1 : s1.set (auxKEquivFin.symm 1) s0.xRev = s1 := s1.set_get_self .xRev
  rw [e1] at h1
  let s2 := s1.set .xRev []
  have h2 := run_drain_step c p q res 2 (by omega) s2 s0.sStk (none, none)
  have e2 : s2.set (auxKEquivFin.symm 2) s0.sStk = s2 := s2.set_get_self .sStk
  rw [e2] at h2
  let s3 := s2.set .sStk []
  have h3 := run_drain_step c p q res 3 (by omega) s3 s0.uM (none, none)
  have e3 : s3.set (auxKEquivFin.symm 3) s0.uM = s3 := s3.set_get_self .uM
  rw [e3] at h3
  let s4 := s3.set .uM []
  have h4 := run_drain_step c p q res 4 (by omega) s4 s0.uQ (none, none)
  have e4 : s4.set (auxKEquivFin.symm 4) s0.uQ = s4 := s4.set_get_self .uQ
  rw [e4] at h4
  let s5 := s4.set .uQ []
  have h5 := run_drain_step c p q res 5 (by omega) s5 s0.zStk (none, none)
  have e5 : s5.set (auxKEquivFin.symm 5) s0.zStk = s5 := s5.set_get_self .zStk
  rw [e5] at h5
  let s6 := s5.set .zStk []
  have h6 := run_drain_step c p q res 6 (by omega) s6 s0.cnt (none, none)
  have e6 : s6.set (auxKEquivFin.symm 6) s0.cnt = s6 := s6.set_get_self .cnt
  rw [e6] at h6
  let s7 := s6.set .cnt []
  have h7 := run_drain_step c p q res 7 (by omega) s7 s0.t1 (none, none)
  have e7 : s7.set (auxKEquivFin.symm 7) s0.t1 = s7 := s7.set_get_self .t1
  rw [e7] at h7
  let s8 := s7.set .t1 []
  have h8 := run_drain_step c p q res 8 (by omega) s8 s0.t2 (none, none)
  have e8 : s8.set (auxKEquivFin.symm 8) s0.t2 = s8 := s8.set_get_self .t2
  rw [e8] at h8
  let s9 := s8.set .t2 []
  have h9 := run_drain_step c p q res 9 (by omega) s9 s0.t3 (none, none)
  have e9 : s9.set (auxKEquivFin.symm 9) s0.t3 = s9 := s9.set_get_self .t3
  rw [e9] at h9
  have h10 := run_drain_last c p q res s0.t4 (none, none)
  exact ((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
    h7).trans h8).trans h9).trans h10).weaken (by dsimp [AuxSt.sumLen, s0]; omega)

/-! #### Phase 1: Parse `encodeBitPair (u, y)` into `(x, S, y)` -/

private def run_revS {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l acc : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .revS ob (fun _ => []) { st with t2 := l, sStk := acc })
      (auxCfg c p q (hornerStart (polyDeg p q) false 0) (none, none) (fun _ => [])
        { st with t2 := [], sStk := l.reverse ++ acc })
      (l.length + 1) := by
  induction l generalizing acc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .revS ob (fun _ => []) { st with t2 := b :: tl, sStk := acc }) =
        some (auxCfg c p q .revS (some b, none) (fun _ => [])
          { st with t2 := tl, sStk := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: acc) (some b, none)
    rw [show tl.reverse ++ b :: acc = (b :: tl).reverse ++ acc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private def run_readS {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (S y acc : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .readS ob (fun _ => [])
        { st with rawIn := encodeBitsWithEnd S ++ y, t2 := acc })
      (auxCfg c p q .revS (some false, none) (fun _ => [])
        { st with rawIn := y, t2 := S.reverse ++ acc })
      (S.length + 1) := by
  induction S generalizing acc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, encodeBitsWithEnd, List.singleton_append, List.head?_cons, List.tail_cons,
      update_mkStk_inr, AuxSt.set, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .readS ob (fun _ => [])
          { st with rawIn := encodeBitsWithEnd (b :: tl) ++ y, t2 := acc }) =
        some (auxCfg c p q .readS (some true, some b) (fun _ => [])
          { st with rawIn := encodeBitsWithEnd tl ++ y, t2 := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: acc) (some true, some b)
    rw [show tl.reverse ++ b :: acc = (b :: tl).reverse ++ acc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private def run_parseU_none {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (u y xacc : List Bool) (n : ℕ) (ob : Option Bool × Option Bool)
    (hu : parsePrefix u = none) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .parseU_tag ob (fun _ => [])
        { rawIn := encodeBitsWithEnd u ++ y, xRev := xacc, t1 := List.replicate n false })
      (haltList (wrapTM c p q) [false])
      (3 * u.length + y.length + xacc.length + n + 13) := by
  match u with
  | [] =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .parseU_tag ob (fun _ => [])
          { rawIn := encodeBitsWithEnd [] ++ y, xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q (.drain false 0) (some false, none) (fun _ => [])
          { rawIn := y, xRev := xacc, t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.singleton_append, List.head?_cons, List.tail_cons,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hd := run_drain c p q false { rawIn := y, xRev := xacc, t1 := List.replicate n false }
      (some false, none)
    exact (RunTo.step hstep hd).weaken (by simp [AuxSt.sumLen])
  | false :: rest =>
    simp [parsePrefix] at hu
  | true :: [] =>
    have hstep1 : (wrapTM c p q).step
        (auxCfg c p q .parseU_tag ob (fun _ => [])
          { rawIn := encodeBitsWithEnd [true] ++ y, xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd [] ++ y, xRev := xacc, t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hstep2 : (wrapTM c p q).step
        (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd [] ++ y, xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q (.drain false 0) (some false, none) (fun _ => [])
          { rawIn := y, xRev := xacc, t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.singleton_append, List.head?_cons, List.tail_cons,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hd := run_drain c p q false { rawIn := y, xRev := xacc, t1 := List.replicate n false }
      (some false, none)
    exact (RunTo.step hstep1 (RunTo.step hstep2 hd)).weaken (by simp [AuxSt.sumLen])
  | true :: b :: rest =>
    have hrec : parsePrefix rest = none := by
      simpa [parsePrefix] using hu
    have hstep1 : (wrapTM c p q).step
        (auxCfg c p q .parseU_tag ob (fun _ => [])
          { rawIn := encodeBitsWithEnd (true :: b :: rest) ++ y, xRev := xacc,
            t1 := List.replicate n false }) =
        some (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd (b :: rest) ++ y, xRev := xacc,
            t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hstep2 : (wrapTM c p q).step
        (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd (b :: rest) ++ y, xRev := xacc,
            t1 := List.replicate n false }) =
        some (auxCfg c p q .parseU_tag (some true, some b) (fun _ => [])
          { rawIn := encodeBitsWithEnd rest ++ y, xRev := b :: xacc,
            t1 := List.replicate (n + 1) false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, update_mkStk_inr, AuxSt.set, List.replicate_succ]
      rfl
    have hnext := run_parseU_none c p q rest y (b :: xacc) (n + 1) (some true, some b) hrec
    exact (RunTo.step hstep1 (RunTo.step hstep2 hnext)).weaken (by simp; omega)

private def run_parseU_some {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (x S y xacc : List Bool) (n : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .parseU_tag ob (fun _ => [])
        { rawIn := encodeBitsWithEnd (encodeBitsWithEnd x ++ S) ++ y,
          xRev := xacc, t1 := List.replicate n false })
      (auxCfg c p q (hornerStart (polyDeg p q) false 0) (none, none) (fun _ => [])
        { rawIn := y, xRev := x.reverse ++ xacc, sStk := S,
          t1 := List.replicate (x.length + n) false })
      (2 * (encodeBitsWithEnd x ++ S).length + 2) := by
  induction x generalizing xacc n ob with
  | nil =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .parseU_tag ob (fun _ => [])
          { rawIn := encodeBitsWithEnd (encodeBitsWithEnd [] ++ S) ++ y,
            xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q .readS (some true, some false) (fun _ => [])
          { rawIn := encodeBitsWithEnd S ++ y,
            xRev := xacc, t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append,
        List.head?_cons, List.tail_cons, update_mkStk_inr, AuxSt.set]
      rfl
    have hr := run_readS c p q { xRev := xacc, t1 := List.replicate n false }
      S y [] (some true, some false)
    have hv := run_revS c p q { rawIn := y, xRev := xacc, t1 := List.replicate n false }
      S.reverse [] (some false, none)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr hv
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine (RunTo.step hstep (hr.trans hv)).weaken ?_
    simp only [encodeBitsWithEnd, List.singleton_append, List.length_cons]
    omega
  | cons b xs ih =>
    have hstep1 : (wrapTM c p q).step
        (auxCfg c p q .parseU_tag ob (fun _ => [])
          { rawIn := encodeBitsWithEnd (encodeBitsWithEnd (b :: xs) ++ S) ++ y,
            xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd (b :: encodeBitsWithEnd xs ++ S) ++ y,
            xRev := xacc, t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hstep2 : (wrapTM c p q).step
        (auxCfg c p q .parseU_bit (some true, some true) (fun _ => [])
          { rawIn := encodeBitsWithEnd (b :: encodeBitsWithEnd xs ++ S) ++ y,
            xRev := xacc, t1 := List.replicate n false }) =
        some (auxCfg c p q .parseU_tag (some true, some b) (fun _ => [])
          { rawIn := encodeBitsWithEnd (encodeBitsWithEnd xs ++ S) ++ y,
            xRev := b :: xacc, t1 := List.replicate (n + 1) false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, encodeBitsWithEnd, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, update_mkStk_inr, AuxSt.set, List.replicate_succ]
      rfl
    have hnext := ih (b :: xacc) (n + 1) (some true, some b)
    rw [show xs.reverse ++ b :: xacc = (b :: xs).reverse ++ xacc by simp,
        show xs.length + (n + 1) = (b :: xs).length + n by simp; omega] at hnext
    exact (RunTo.step hstep1 (RunTo.step hstep2 hnext)).weaken
      (by simp [encodeBitsWithEnd]; omega)

/-! #### Phase 2: Horner evaluation of `p.eval |x|` and `q.eval |x|` -/

private def run_hMulAdd {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (which : Bool) (j : Fin (polyDeg p q)) (st : AuxSt)
    (n t na : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.hMulAdd which j) ob (fun _ => [])
        { st with
          t1 := List.replicate n false, t2 := List.replicate t false,
          t3 := List.replicate na false })
      (auxCfg c p q (.hMulRestore which j) (none, none) (fun _ => [])
        { st with
          t1 := [], t2 := List.replicate (n + t) false,
          t3 := List.replicate (n + na) false })
      (n + 1) := by
  induction n generalizing t na ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ n ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.hMulAdd which j) ob (fun _ => [])
          { st with
            t1 := List.replicate (n + 1) false, t2 := List.replicate t false,
            t3 := List.replicate na false }) =
        some (auxCfg c p q (.hMulAdd which j) (some false, none) (fun _ => [])
          { st with
            t1 := List.replicate n false, t2 := List.replicate (t + 1) false,
            t3 := List.replicate (na + 1) false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (t + 1) (na + 1) (some false, none)
    rw [show n + (t + 1) = n + 1 + t by omega, show n + (na + 1) = n + 1 + na by omega] at hnext
    exact RunTo.step hstep hnext

private def run_hMulRestore {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (which : Bool) (j : Fin (polyDeg p q)) (st : AuxSt)
    (n t : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.hMulRestore which j) ob (fun _ => [])
        { st with t1 := List.replicate n false, t2 := List.replicate t false })
      (auxCfg c p q (.hMulPop which j) (none, none) (fun _ => [])
        { st with t1 := List.replicate (t + n) false, t2 := [] })
      (t + 1) := by
  induction t generalizing n ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ t ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.hMulRestore which j) ob (fun _ => [])
          { st with t1 := List.replicate n false, t2 := List.replicate (t + 1) false }) =
        some (auxCfg c p q (.hMulRestore which j) (some false, none) (fun _ => [])
          { st with t1 := List.replicate (n + 1) false, t2 := List.replicate t false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (n + 1) (some false, none)
    rw [show t + (n + 1) = t + 1 + n by omega] at hnext
    exact RunTo.step hstep hnext

private def run_hMulPop {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (which : Bool) (j : Fin (polyDeg p q)) (st : AuxSt)
    (n a na : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.hMulPop which j) ob (fun _ => [])
        { st with
          cnt := List.replicate a false, t1 := List.replicate n false,
          t2 := [], t3 := List.replicate na false })
      (auxCfg c p q (.hMulMove which j) (none, none) (fun _ => [])
        { st with
          cnt := [], t1 := List.replicate n false, t2 := [],
          t3 := List.replicate
            (coeffAt (polyOf p q which) (polyDeg p q) j.val + (a * n + na)) false })
      (a * (2 * n + 3) + 1) := by
  induction a generalizing na ob with
  | zero =>
    refine (RunTo.one ?_).weaken (by simp)
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, stepAux_pushList, List.reverse_replicate,
      Nat.zero_mul, Nat.zero_add]
    rw [← List.replicate_add]
    rfl
  | succ a ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.hMulPop which j) ob (fun _ => [])
          { st with
            cnt := List.replicate (a + 1) false, t1 := List.replicate n false,
            t2 := [], t3 := List.replicate na false }) =
        some (auxCfg c p q (.hMulAdd which j) (some false, none) (fun _ => [])
          { st with
            cnt := List.replicate a false, t1 := List.replicate n false,
            t2 := [], t3 := List.replicate na false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hadd := run_hMulAdd c p q which j { st with cnt := List.replicate a false }
      n 0 na (some false, none)
    have hres := run_hMulRestore c p q which j
      { st with cnt := List.replicate a false, t3 := List.replicate (n + na) false }
      0 n (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hadd hres
    have hnext := ih (n + na) (none, none)
    rw [show a * n + (n + na) = (a + 1) * n + na by ring] at hnext
    exact (RunTo.step hstep ((hadd.trans hres).trans hnext)).weaken (by ring_nf; omega)

private def run_hMulMove {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (which : Bool) (j : Fin (polyDeg p q)) (st : AuxSt)
    (a na : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q (.hMulMove which j) ob (fun _ => [])
        { st with cnt := List.replicate a false, t3 := List.replicate na false })
      (auxCfg c p q (hornerStart (polyDeg p q) which (j.val + 1)) (none, none) (fun _ => [])
        { st with cnt := List.replicate (na + a) false, t3 := [] })
      (na + 1) := by
  induction na generalizing a ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ na ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q (.hMulMove which j) ob (fun _ => [])
          { st with cnt := List.replicate a false, t3 := List.replicate (na + 1) false }) =
        some (auxCfg c p q (.hMulMove which j) (some false, none) (fun _ => [])
          { st with cnt := List.replicate (a + 1) false, t3 := List.replicate na false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (a + 1) (some false, none)
    rw [show na + (a + 1) = na + 1 + a by omega] at hnext
    exact RunTo.step hstep hnext

private def run_hornerLoop {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (which : Bool) (st : AuxSt) (n : ℕ) :
    ∀ d j : ℕ, j + d = polyDeg p q →
      RunTo (wrapTM c p q)
        (auxCfg c p q (hornerStart (polyDeg p q) which j) (none, none) (fun _ => [])
          { st with
            cnt := List.replicate (hornerPrefix (polyOf p q which) (polyDeg p q) n j) false,
            t1 := List.replicate n false, t2 := [], t3 := [] })
        (auxCfg c p q (if which then .moveQ else .moveM) (none, none) (fun _ => [])
          { st with
            cnt := List.replicate ((polyOf p q which).eval n) false,
            t1 := List.replicate n false, t2 := [], t3 := [] })
        (d * ((polyOf p q which).eval (n + 1) * (3 * n + 4) + 2)) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hjeq : j = polyDeg p q := by omega
    subst hjeq
    have hstart : hornerStart (polyDeg p q) which (polyDeg p q) = if which then .moveQ else .moveM := by
      simp [hornerStart]
    rw [hstart, hornerPrefix_D (polyOf p q which) (natDegree_lt_polyDeg p q which) n]
    exact (RunTo.refl _).weaken (Nat.zero_le _)
  | succ d ih =>
    intro j hj
    have hlt : j < polyDeg p q := by omega
    have hstart : hornerStart (polyDeg p q) which j = .hMulPop which ⟨j, hlt⟩ := by
      simp [hornerStart, hlt]
    rw [hstart]
    set P := polyOf p q which
    set D := polyDeg p q
    set a := hornerPrefix P D n j
    set cj := coeffAt P D j
    have hpop := run_hMulPop c p q which ⟨j, hlt⟩ st n a 0 (none, none)
    have hmove := run_hMulMove c p q which ⟨j, hlt⟩
      { st with t1 := List.replicate n false, t2 := [] } 0 (cj + (a * n + 0)) (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hpop hmove
    have hnext_val : cj + a * n = hornerPrefix P D n (j + 1) := by
      simp only [cj, coeffAt, a, hornerPrefix]
      omega
    rw [hnext_val] at hpop hmove
    have hrest := ih (j + 1) (by omega)
    have ha_le : a ≤ P.eval (n + 1) :=
      hornerPrefix_le_eval_succ P (natDegree_lt_polyDeg p q which) n j (by omega)
    have hcj_le : cj ≤ P.eval (n + 1) := coeff_le_eval_succ P n (D - 1 - j)
    refine ((hpop.trans hmove).trans hrest).weaken ?_
    have hstep_le : (a * (2 * n + 3) + 1) + ((cj + a * n) + 1) ≤
        P.eval (n + 1) * (3 * n + 4) + 2 := by
      have h1 : (a * (2 * n + 3) + 1) + ((cj + a * n) + 1) = a * (3 * n + 3) + cj + 2 := by ring
      have h2 : P.eval (n + 1) * (3 * n + 4) + 2 =
          P.eval (n + 1) * (3 * n + 3) + P.eval (n + 1) + 2 := by ring
      rw [h1, h2]
      have hmul := Nat.mul_le_mul_right (3 * n + 3) ha_le
      omega
    have hstep_le' : (a * (2 * n + 3) + 1) + (hornerPrefix P D n (j + 1) + 1) ≤
        P.eval (n + 1) * (3 * n + 4) + 2 := by
      rw [← hnext_val]; exact hstep_le
    have hmul_succ : (d + 1) * (P.eval (n + 1) * (3 * n + 4) + 2) =
        (P.eval (n + 1) * (3 * n + 4) + 2) + d * (P.eval (n + 1) * (3 * n + 4) + 2) := by ring
    rw [hmul_succ]
    omega

private def run_moveM {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (m u : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .moveM ob (fun _ => [])
        { st with cnt := List.replicate m false, uM := List.replicate u false })
      (auxCfg c p q (hornerStart (polyDeg p q) true 0) (none, none) (fun _ => [])
        { st with cnt := [], uM := List.replicate (m + u) false })
      (m + 1) := by
  induction m generalizing u ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ m ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .moveM ob (fun _ => [])
          { st with cnt := List.replicate (m + 1) false, uM := List.replicate u false }) =
        some (auxCfg c p q .moveM (some false, none) (fun _ => [])
          { st with cnt := List.replicate m false, uM := List.replicate (u + 1) false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (u + 1) (some false, none)
    rw [show m + (u + 1) = m + 1 + u by omega] at hnext
    exact RunTo.step hstep hnext

private def run_moveQ {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (Q u : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .moveQ ob (fun _ => [])
        { st with cnt := List.replicate Q false, uQ := List.replicate u false })
      (auxCfg c p q .drainN (none, none) (fun _ => [])
        { st with cnt := [], uQ := List.replicate (Q + u) false })
      (Q + 1) := by
  induction Q generalizing u ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ Q ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .moveQ ob (fun _ => [])
          { st with cnt := List.replicate (Q + 1) false, uQ := List.replicate u false }) =
        some (auxCfg c p q .moveQ (some false, none) (fun _ => [])
          { st with cnt := List.replicate Q false, uQ := List.replicate (u + 1) false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (u + 1) (some false, none)
    rw [show Q + (u + 1) = Q + 1 + u by omega] at hnext
    exact RunTo.step hstep hnext

private def run_drainN {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (n : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .drainN ob (fun _ => []) { st with t1 := List.replicate n false })
      (auxCfg c p q .splitZ (none, none) (fun _ => []) { st with t1 := [] })
      (n + 1) := by
  induction n generalizing ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set]
    rfl
  | succ n ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .drainN ob (fun _ => []) { st with t1 := List.replicate (n + 1) false }) =
        some (auxCfg c p q .drainN (some false, none) (fun _ => [])
          { st with t1 := List.replicate n false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    exact RunTo.step hstep (ih (some false, none))

/-! #### Phase 3: Split `z := y.take m` and verify `m + (m + 1) * Q ≤ y.length` -/

private def run_splitZ_short {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (y zacc : List Bool) (m k : ℕ) (ob : Option Bool × Option Bool)
    (hshort : y.length < m) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .splitZ ob (fun _ => [])
        { st with
          rawIn := y, uM := List.replicate m false, t2 := zacc,
          cnt := List.replicate k false })
      (haltList (wrapTM c p q) [false])
      (m + 1 + ({ st with
        rawIn := y, uM := List.replicate m false, t2 := zacc,
        cnt := List.replicate k false }).sumLen + 11) := by
  induction y generalizing m zacc k ob with
  | nil =>
    cases m with
    | zero => omega
    | succ m =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .splitZ ob (fun _ => [])
            { st with
              rawIn := [], uM := List.replicate (m + 1) false, t2 := zacc,
              cnt := List.replicate k false }) =
          some (auxCfg c p q (.drain false 0) (some false, none) (fun _ => [])
            { st with
              rawIn := [], uM := List.replicate m false, t2 := zacc,
              cnt := List.replicate k false }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil,
          List.tail_nil, Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
          update_mkStk_inr, AuxSt.set]
        rfl
      have hd := run_drain c p q false
        { st with
          rawIn := [], uM := List.replicate m false, t2 := zacc,
          cnt := List.replicate k false } (some false, none)
      exact (RunTo.step hstep hd).weaken (by simp [AuxSt.sumLen]; omega)
  | cons b ys ih =>
    cases m with
    | zero => simp at hshort
    | succ m =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .splitZ ob (fun _ => [])
            { st with
              rawIn := b :: ys, uM := List.replicate (m + 1) false, t2 := zacc,
              cnt := List.replicate k false }) =
          some (auxCfg c p q .splitZ (some false, some b) (fun _ => [])
            { st with
              rawIn := ys, uM := List.replicate m false, t2 := b :: zacc,
              cnt := List.replicate (k + 1) false }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih (b :: zacc) m (k + 1) (some false, some b) (by simp at hshort; omega)
      exact (RunTo.step hstep hnext).weaken (by simp [AuxSt.sumLen]; omega)

private def run_splitZ_ok {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (y zacc : List Bool) (m k : ℕ) (ob : Option Bool × Option Bool)
    (hok : m ≤ y.length) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .splitZ ob (fun _ => [])
        { st with
          rawIn := y, uM := List.replicate m false, t2 := zacc,
          cnt := List.replicate k false })
      (auxCfg c p q .revZ (none, none) (fun _ => [])
        { st with
          rawIn := y.drop m, uM := [], t2 := (y.take m).reverse ++ zacc,
          cnt := List.replicate (m + 1 + k) false })
      (m + 1) := by
  induction m generalizing y zacc k ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, List.drop_zero, List.take_zero,
      List.reverse_nil, List.nil_append, Nat.zero_add]
    rw [show 1 + k = k + 1 by omega, List.replicate_succ]
    rfl
  | succ m ih =>
    cases y with
    | nil => simp at hok
    | cons b ys =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .splitZ ob (fun _ => [])
            { st with
              rawIn := b :: ys, uM := List.replicate (m + 1) false, t2 := zacc,
              cnt := List.replicate k false }) =
          some (auxCfg c p q .splitZ (some false, some b) (fun _ => [])
            { st with
              rawIn := ys, uM := List.replicate m false, t2 := b :: zacc,
              cnt := List.replicate (k + 1) false }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih ys (b :: zacc) (k + 1) (some false, some b) (by simp at hok; omega)
      rw [show (ys.take m).reverse ++ b :: zacc = ((b :: ys).take (m + 1)).reverse ++ zacc by
            simp [List.take_succ_cons, List.reverse_cons, List.append_assoc],
          show m + 1 + (k + 1) = m + 1 + 1 + k by omega] at hnext
      simpa [List.drop_succ_cons] using RunTo.step hstep hnext

private def run_revZ {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l acc : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .revZ ob (fun _ => []) { st with t2 := l, zStk := acc })
      (auxCfg c p q .checkOuter (none, none) (fun _ => [])
        { st with t2 := [], zStk := l.reverse ++ acc })
      (l.length + 1) := by
  induction l generalizing acc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .revZ ob (fun _ => []) { st with t2 := b :: tl, zStk := acc }) =
        some (auxCfg c p q .revZ (some b, none) (fun _ => [])
          { st with t2 := tl, zStk := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: acc) (some b, none)
    rw [show tl.reverse ++ b :: acc = (b :: tl).reverse ++ acc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private def run_checkInner_ok {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (Q r : ℕ) (yrem yacc : List Bool) (ob : Option Bool × Option Bool)
    (hok : Q ≤ yrem.length) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkInner ob (fun _ => [])
        { st with
          uQ := List.replicate Q false, t3 := List.replicate r false,
          rawIn := yrem, t2 := yacc })
      (auxCfg c p q .checkRestoreQ (none, none) (fun _ => [])
        { st with
          uQ := [], t3 := List.replicate (Q + r) false,
          rawIn := yrem.drop Q, t2 := (yrem.take Q).reverse ++ yacc })
      (Q + 1) := by
  induction Q generalizing r yrem yacc ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add, List.drop_zero,
      List.take_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ Q ih =>
    cases yrem with
    | nil => simp at hok
    | cons b ys =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .checkInner ob (fun _ => [])
            { st with
              uQ := List.replicate (Q + 1) false, t3 := List.replicate r false,
              rawIn := b :: ys, t2 := yacc }) =
          some (auxCfg c p q .checkInner (some false, some b) (fun _ => [])
            { st with
              uQ := List.replicate Q false, t3 := List.replicate (r + 1) false,
              rawIn := ys, t2 := b :: yacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih (r + 1) ys (b :: yacc) (some false, some b) (by simp at hok; omega)
      rw [show Q + (r + 1) = Q + 1 + r by omega,
          show (ys.take Q).reverse ++ b :: yacc = ((b :: ys).take (Q + 1)).reverse ++ yacc by
            simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]] at hnext
      simpa [List.drop_succ_cons] using RunTo.step hstep hnext

private def run_checkInner_short {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (Q r : ℕ) (yrem yacc : List Bool) (ob : Option Bool × Option Bool)
    (hshort : yrem.length < Q) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkInner ob (fun _ => [])
        { st with
          uQ := List.replicate Q false, t3 := List.replicate r false,
          rawIn := yrem, t2 := yacc })
      (haltList (wrapTM c p q) [false])
      (Q + 1 + ({ st with
        uQ := List.replicate Q false, t3 := List.replicate r false,
        rawIn := yrem, t2 := yacc }).sumLen + 11) := by
  induction yrem generalizing Q r yacc ob with
  | nil =>
    cases Q with
    | zero => omega
    | succ Q =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .checkInner ob (fun _ => [])
            { st with
              uQ := List.replicate (Q + 1) false, t3 := List.replicate r false,
              rawIn := [], t2 := yacc }) =
          some (auxCfg c p q (.drain false 0) (some false, none) (fun _ => [])
            { st with
              uQ := List.replicate Q false, t3 := List.replicate (r + 1) false,
              rawIn := [], t2 := yacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil,
          List.tail_nil, Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
          update_mkStk_inr, AuxSt.set]
        rfl
      have hd := run_drain c p q false
        { st with
          uQ := List.replicate Q false, t3 := List.replicate (r + 1) false,
          rawIn := [], t2 := yacc } (some false, none)
      exact (RunTo.step hstep hd).weaken (by simp [AuxSt.sumLen]; omega)
  | cons b ys ih =>
    cases Q with
    | zero => simp at hshort
    | succ Q =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .checkInner ob (fun _ => [])
            { st with
              uQ := List.replicate (Q + 1) false, t3 := List.replicate r false,
              rawIn := b :: ys, t2 := yacc }) =
          some (auxCfg c p q .checkInner (some false, some b) (fun _ => [])
            { st with
              uQ := List.replicate Q false, t3 := List.replicate (r + 1) false,
              rawIn := ys, t2 := b :: yacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih Q (r + 1) (b :: yacc) (some false, some b) (by simp at hshort; omega)
      exact (RunTo.step hstep hnext).weaken (by simp [AuxSt.sumLen]; omega)

private def run_checkRestoreQ {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (u r : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkRestoreQ ob (fun _ => [])
        { st with uQ := List.replicate u false, t3 := List.replicate r false })
      (auxCfg c p q .checkOuter (none, none) (fun _ => [])
        { st with uQ := List.replicate (r + u) false, t3 := [] })
      (r + 1) := by
  induction r generalizing u ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ r ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .checkRestoreQ ob (fun _ => [])
          { st with uQ := List.replicate u false, t3 := List.replicate (r + 1) false }) =
        some (auxCfg c p q .checkRestoreQ (some false, none) (fun _ => [])
          { st with uQ := List.replicate (u + 1) false, t3 := List.replicate r false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (u + 1) (some false, none)
    rw [show r + (u + 1) = r + 1 + u by omega] at hnext
    exact RunTo.step hstep hnext

private def run_checkOuter_ok {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (k d Q : ℕ) (yrem yacc : List Bool) (ob : Option Bool × Option Bool)
    (hok : k * Q ≤ yrem.length) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkOuter ob (fun _ => [])
        { st with
          cnt := List.replicate k false, t1 := List.replicate d false,
          uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc })
      (auxCfg c p q .checkRestoreCnt (none, none) (fun _ => [])
        { st with
          cnt := [], t1 := List.replicate (k + d) false,
          uQ := List.replicate Q false, t3 := [],
          rawIn := yrem.drop (k * Q), t2 := (yrem.take (k * Q)).reverse ++ yacc })
      (k * (2 * Q + 3) + 1) := by
  induction k generalizing d yrem yacc ob with
  | zero =>
    refine (RunTo.one ?_).weaken (by simp)
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add, Nat.zero_mul,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ k ih =>
    have hQle : Q ≤ yrem.length := by
      have : Q ≤ (k + 1) * Q := by rw [Nat.succ_mul]; omega
      omega
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .checkOuter ob (fun _ => [])
          { st with
            cnt := List.replicate (k + 1) false, t1 := List.replicate d false,
            uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc }) =
        some (auxCfg c p q .checkInner (some false, none) (fun _ => [])
          { st with
            cnt := List.replicate k false, t1 := List.replicate (d + 1) false,
            uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hin := run_checkInner_ok c p q
      { st with cnt := List.replicate k false, t1 := List.replicate (d + 1) false }
      Q 0 yrem yacc (some false, none) hQle
    have hres := run_checkRestoreQ c p q
      { st with
        cnt := List.replicate k false, t1 := List.replicate (d + 1) false,
        rawIn := yrem.drop Q, t2 := (yrem.take Q).reverse ++ yacc }
      0 Q (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hin hres
    have hrem : k * Q ≤ (yrem.drop Q).length := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hok
      omega
    have hnext := ih (d + 1) (yrem.drop Q) ((yrem.take Q).reverse ++ yacc) (none, none) hrem
    have hdrop : (yrem.drop Q).drop (k * Q) = yrem.drop ((k + 1) * Q) := by
      rw [List.drop_drop, show Q + k * Q = (k + 1) * Q by ring]
    have htake : ((yrem.drop Q).take (k * Q)).reverse ++ ((yrem.take Q).reverse ++ yacc) =
        (yrem.take ((k + 1) * Q)).reverse ++ yacc := by
      rw [← List.append_assoc, ← List.reverse_append, ← take_add_eq,
          show Q + k * Q = (k + 1) * Q by ring]
    rw [hdrop, htake, show k + (d + 1) = k + 1 + d by omega] at hnext
    exact (RunTo.step hstep ((hin.trans hres).trans hnext)).weaken (by ring_nf; omega)

private def run_checkOuter_short {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (k d Q : ℕ) (yrem yacc : List Bool) (ob : Option Bool × Option Bool)
    (hshort : yrem.length < k * Q) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkOuter ob (fun _ => [])
        { st with
          cnt := List.replicate k false, t1 := List.replicate d false,
          uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc })
      (haltList (wrapTM c p q) [false])
      (k * (2 * Q + 3) + 1 + ({ st with
        cnt := List.replicate k false, t1 := List.replicate d false,
        uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc }).sumLen + 11) := by
  induction k generalizing d yrem yacc ob with
  | zero => simp at hshort
  | succ k ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .checkOuter ob (fun _ => [])
          { st with
            cnt := List.replicate (k + 1) false, t1 := List.replicate d false,
            uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc }) =
        some (auxCfg c p q .checkInner (some false, none) (fun _ => [])
          { st with
            cnt := List.replicate k false, t1 := List.replicate (d + 1) false,
            uQ := List.replicate Q false, t3 := [], rawIn := yrem, t2 := yacc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    by_cases hQ : yrem.length < Q
    · have hin := run_checkInner_short c p q
        { st with cnt := List.replicate k false, t1 := List.replicate (d + 1) false }
        Q 0 yrem yacc (some false, none) hQ
      simp only [List.replicate_zero] at hin
      refine (RunTo.step hstep hin).weaken ?_
      simp only [AuxSt.sumLen, List.length_replicate, List.length_nil]
      have : Q + 1 + 1 ≤ (k + 1) * (2 * Q + 3) + 1 := by
        rw [Nat.succ_mul]; omega
      omega
    · have hQle : Q ≤ yrem.length := Nat.le_of_not_lt hQ
      have hin := run_checkInner_ok c p q
        { st with cnt := List.replicate k false, t1 := List.replicate (d + 1) false }
        Q 0 yrem yacc (some false, none) hQle
      have hres := run_checkRestoreQ c p q
        { st with
          cnt := List.replicate k false, t1 := List.replicate (d + 1) false,
          rawIn := yrem.drop Q, t2 := (yrem.take Q).reverse ++ yacc }
        0 Q (none, none)
      simp only [List.replicate_zero, Nat.add_zero] at hin hres
      have hrem : (yrem.drop Q).length < k * Q := by
        rw [List.length_drop]
        rw [Nat.succ_mul] at hshort
        omega
      have hnext := ih (d + 1) (yrem.drop Q) ((yrem.take Q).reverse ++ yacc) (none, none) hrem
      refine (RunTo.step hstep ((hin.trans hres).trans hnext)).weaken ?_
      simp only [AuxSt.sumLen, List.length_replicate, List.length_nil, List.length_drop,
        List.length_append, List.length_reverse, List.length_take, Nat.min_eq_left hQle]
      have hmul : (k + 1) * (2 * Q + 3) = k * (2 * Q + 3) + (2 * Q + 3) := by ring
      omega

private def run_checkRestoreCnt {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (k d : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkRestoreCnt ob (fun _ => [])
        { st with cnt := List.replicate k false, t1 := List.replicate d false })
      (auxCfg c p q .checkRestoreY (none, none) (fun _ => [])
        { st with cnt := List.replicate (d + k) false, t1 := [] })
      (d + 1) := by
  induction d generalizing k ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ d ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .checkRestoreCnt ob (fun _ => [])
          { st with cnt := List.replicate k false, t1 := List.replicate (d + 1) false }) =
        some (auxCfg c p q .checkRestoreCnt (some false, none) (fun _ => [])
          { st with cnt := List.replicate (k + 1) false, t1 := List.replicate d false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (k + 1) (some false, none)
    rw [show d + (k + 1) = d + 1 + k by omega] at hnext
    exact RunTo.step hstep hnext

private def run_checkRestoreY {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l r : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .checkRestoreY ob (fun _ => []) { st with t2 := l, rawIn := r })
      (auxCfg c p q .loopHead (none, none) (fun _ => [])
        { st with t2 := [], rawIn := l.reverse ++ r })
      (l.length + 1) := by
  induction l generalizing r ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .checkRestoreY ob (fun _ => []) { st with t2 := b :: tl, rawIn := r }) =
        some (auxCfg c p q .checkRestoreY (some b, none) (fun _ => [])
          { st with t2 := tl, rawIn := b :: r }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: r) (some b, none)
    rw [show tl.reverse ++ b :: r = (b :: tl).reverse ++ r by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

/-! #### Phase 4: Main loop (`j = 0, ..., m`) -/

private def run_xorStep {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (z s zacc xacc : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .xorStep ob (fun _ => [])
        { st with zStk := z, sStk := s, t2 := zacc, t1 := xacc })
      (auxCfg c p q .restoreZ (none, none) (fun _ => [])
        { st with
          zStk := [], sStk := s.drop z.length,
          t2 := z.reverse ++ zacc, t1 := (xorPad z s).reverse ++ xacc })
      (z.length + 1) := by
  induction z generalizing s zacc xacc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, List.length_nil, List.drop_zero, List.reverse_nil,
      List.nil_append, xorPad]
    rfl
  | cons a as ih =>
    cases s with
    | nil =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .xorStep ob (fun _ => [])
            { st with zStk := a :: as, sStk := [], t2 := zacc, t1 := xacc }) =
          some (auxCfg c p q .xorStep (some a, none) (fun _ => [])
            { st with zStk := as, sStk := [], t2 := a :: zacc, t1 := a :: xacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
          Option.isSome_some, Bool.cond_true, Option.getD_some, Option.getD_none,
          Bool.xor_false, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih [] (a :: zacc) (a :: xacc) (some a, none)
      rw [show as.reverse ++ a :: zacc = (a :: as).reverse ++ zacc by simp,
          show (xorPad as []).reverse ++ a :: xacc = (xorPad (a :: as) []).reverse ++ xacc by
            simp [xorPad]] at hnext
      simpa [List.drop_nil] using (RunTo.step hstep hnext).weaken (by simp)
    | cons b bs =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .xorStep ob (fun _ => [])
            { st with zStk := a :: as, sStk := b :: bs, t2 := zacc, t1 := xacc }) =
          some (auxCfg c p q .xorStep (some a, some b) (fun _ => [])
            { st with zStk := as, sStk := bs, t2 := a :: zacc, t1 := xor a b :: xacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
          Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih bs (a :: zacc) (xor a b :: xacc) (some a, some b)
      rw [show as.reverse ++ a :: zacc = (a :: as).reverse ++ zacc by simp,
          show (xorPad as bs).reverse ++ xor a b :: xacc =
            (xorPad (a :: as) (b :: bs)).reverse ++ xacc by simp [xorPad]] at hnext
      simpa [List.drop_succ_cons] using (RunTo.step hstep hnext).weaken (by simp)

private def run_restoreZ {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l acc : List Bool) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .restoreZ ob (fun _ => []) { st with t2 := l, zStk := acc })
      (auxCfg c p q .popW (none, none) (fun _ => [])
        { st with t2 := [], zStk := l.reverse ++ acc })
      (l.length + 1) := by
  induction l generalizing acc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .restoreZ ob (fun _ => []) { st with t2 := b :: tl, zStk := acc }) =
        some (auxCfg c p q .restoreZ (some b, none) (fun _ => [])
          { st with t2 := tl, zStk := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: acc) (some b, none)
    rw [show tl.reverse ++ b :: acc = (b :: tl).reverse ++ acc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private def run_popW {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (Q r : ℕ) (yrem wacc : List Bool) (ob : Option Bool × Option Bool)
    (hok : Q ≤ yrem.length) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .popW ob (fun _ => [])
        { st with
          uQ := List.replicate Q false, t3 := List.replicate r false,
          rawIn := yrem, t4 := wacc })
      (auxCfg c p q .restoreQ (none, none) (fun _ => [])
        { st with
          uQ := [], t3 := List.replicate (Q + r) false,
          rawIn := yrem.drop Q, t4 := (yrem.take Q).reverse ++ wacc })
      (Q + 1) := by
  induction Q generalizing r yrem wacc ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add, List.drop_zero,
      List.take_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ Q ih =>
    cases yrem with
    | nil => simp at hok
    | cons b ys =>
      have hstep : (wrapTM c p q).step
          (auxCfg c p q .popW ob (fun _ => [])
            { st with
              uQ := List.replicate (Q + 1) false, t3 := List.replicate r false,
              rawIn := b :: ys, t4 := wacc }) =
          some (auxCfg c p q .popW (some false, some b) (fun _ => [])
            { st with
              uQ := List.replicate Q false, t3 := List.replicate (r + 1) false,
              rawIn := ys, t4 := b :: wacc }) := by
        simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
          AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, update_mkStk_inr, AuxSt.set]
        rfl
      have hnext := ih (r + 1) ys (b :: wacc) (some false, some b) (by simp at hok; omega)
      rw [show Q + (r + 1) = Q + 1 + r by omega,
          show (ys.take Q).reverse ++ b :: wacc = ((b :: ys).take (Q + 1)).reverse ++ wacc by
            simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]] at hnext
      simpa [List.drop_succ_cons] using RunTo.step hstep hnext

private def run_restoreQ {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (u r : ℕ) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .restoreQ ob (fun _ => [])
        { st with uQ := List.replicate u false, t3 := List.replicate r false })
      (auxCfg c p q .emitW (none, none) (fun _ => [])
        { st with uQ := List.replicate (r + u) false, t3 := [] })
      (r + 1) := by
  induction r generalizing u ob with
  | zero =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_inr, AuxSt.set, Nat.zero_add]
    rfl
  | succ r ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .restoreQ ob (fun _ => [])
          { st with uQ := List.replicate u false, t3 := List.replicate (r + 1) false }) =
        some (auxCfg c p q .restoreQ (some false, none) (fun _ => [])
          { st with uQ := List.replicate (u + 1) false, t3 := List.replicate r false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (u + 1) (some false, none)
    rw [show r + (u + 1) = r + 1 + u by omega] at hnext
    exact RunTo.step hstep hnext

private def run_emitW {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l : List Bool) (w : List (c.tm.Γ c.tm.k₀)) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .emitW ob (singleK₀ c.tm w) { st with t4 := l })
      (auxCfg c p q .emitXor (none, none)
        (singleK₀ c.tm (c.inputAlphabet.invFun false :: pushRev c.inputAlphabet.invFun l w))
        { st with t4 := [] })
      (l.length + 1) := by
  induction l generalizing w ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, singleK₀_self, update_mkStk_inl, update_singleK₀, pushRev]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .emitW ob (singleK₀ c.tm w) { st with t4 := b :: tl }) =
        some (auxCfg c p q .emitW (some b, none)
          (singleK₀ c.tm (c.inputAlphabet.invFun b :: w)) { st with t4 := tl }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set, singleK₀_self, update_mkStk_inl,
        update_singleK₀]
      rfl
    exact (RunTo.step hstep (ih (c.inputAlphabet.invFun b :: w) (some b, none))).weaken (by simp)

private def run_emitXor {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l : List Bool) (w : List (c.tm.Γ c.tm.k₀)) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .emitXor ob (singleK₀ c.tm w) { st with t1 := l })
      (auxCfg c p q .emitX (none, none)
        (singleK₀ c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun false ::
          encPush c.inputAlphabet.invFun l w))
        { st with t1 := [] })
      (l.length + 1) := by
  induction l generalizing w ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, singleK₀_self, update_mkStk_inl, update_singleK₀, encPush]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .emitXor ob (singleK₀ c.tm w) { st with t1 := b :: tl }) =
        some (auxCfg c p q .emitXor (some b, none)
          (singleK₀ c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w))
          { st with t1 := tl }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set, singleK₀_self, update_mkStk_inl,
        update_singleK₀]
      rfl
    exact (RunTo.step hstep
      (ih (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w) (some b, none))).weaken
      (by simp)

private def run_emitX {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l xacc : List Bool) (w : List (c.tm.Γ c.tm.k₀)) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .emitX ob (singleK₀ c.tm w) { st with xRev := l, t2 := xacc })
      (auxCfg c p q .restoreX (none, none)
        (singleK₀ c.tm (encPushX c.inputAlphabet.invFun l w))
        { st with xRev := [], t2 := l.reverse ++ xacc })
      (l.length + 1) := by
  induction l generalizing xacc w ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, encPushX, List.reverse_nil, List.nil_append]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .emitX ob (singleK₀ c.tm w) { st with xRev := b :: tl, t2 := xacc }) =
        some (auxCfg c p q .emitX (some b, none)
          (singleK₀ c.tm (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun true ::
            c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w))
          { st with xRev := tl, t2 := b :: xacc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set, singleK₀_self, update_mkStk_inl,
        update_singleK₀]
      rfl
    have hnext := ih (b :: xacc)
      (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun true ::
        c.inputAlphabet.invFun true :: c.inputAlphabet.invFun b :: w)
      (some b, none)
    rw [show tl.reverse ++ b :: xacc = (b :: tl).reverse ++ xacc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private def run_restoreX {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (l acc : List Bool) (w : List (c.tm.Γ c.tm.k₀)) (ob : Option Bool × Option Bool) :
    RunTo (wrapTM c p q)
      (auxCfg c p q .restoreX ob (singleK₀ c.tm w) { st with t2 := l, xRev := acc })
      (liftCfg c p q { st with t2 := [], xRev := l.reverse ++ acc } (initList c.tm w))
      (l.length + 1) := by
  induction l generalizing acc ob with
  | nil =>
    refine RunTo.one ?_
    simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
      AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      update_mkStk_inr, AuxSt.set, liftCfg, initList, List.reverse_nil, List.nil_append]
    congr 1
    rw [singleK₀_eq_initList_stk]
    rfl
  | cons b tl ih =>
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .restoreX ob (singleK₀ c.tm w) { st with t2 := b :: tl, xRev := acc }) =
        some (auxCfg c p q .restoreX (some b, none) (singleK₀ c.tm w)
          { st with t2 := tl, xRev := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_mkStk_inr, AuxSt.set]
      rfl
    have hnext := ih (b :: acc) (some b, none)
    rw [show tl.reverse ++ b :: acc = (b :: tl).reverse ++ acc by simp] at hnext
    exact (RunTo.step hstep hnext).weaken (by simp)

private lemma step_postV {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (st : AuxSt) (res : Bool) :
    (wrapTM c p q).step (liftCfg c p q st (haltList c.tm [c.outputAlphabet.invFun res])) =
      some (auxCfg c p q (if res then .loopHead else .drain false 0) (some res, none)
        (fun _ => []) st) := by
  change some (TM2.stepAux (auxStmt c p q .postV) (c.tm.initialState, none, none)
    (mkStk c.tm (haltList c.tm [c.outputAlphabet.invFun res]).stk st)) = _
  congr 1
  simp only [auxStmt, TM2.stepAux, mkStk, haltList_stk_self, List.head?_cons, Option.map_some,
    List.tail_cons, update_mkStk_inl]
  have hr : c.outputAlphabet (c.outputAlphabet.invFun res) = res := c.outputAlphabet.right_inv res
  rw [hr]
  have hempty : Function.update (haltList c.tm [c.outputAlphabet.invFun res]).stk c.tm.k₁ [] =
      fun _ => [] := by
    funext k
    by_cases hk : k = c.tm.k₁
    · subst hk; rw [Function.update_self]
    · rw [Function.update_of_ne hk]; exact haltList_stk_ne c.tm _ hk
  rw [hempty]
  cases res <;> rfl

private def loopPred (V : List Bool × List Bool → Bool) (x S y : List Bool) (m Q j : ℕ) : Bool :=
  V (encodeBitsWithEnd x ++ xorPad (y.take m) (S.drop (j * m)), (y.drop (m + j * Q)).take Q)

private def run_loop {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V) (p q : Polynomial ℕ)
    (x S y : List Bool) (m Q : ℕ)
    (hy : m + (m + 1) * Q ≤ y.length) :
    ∀ r j : ℕ, j + r = m + 1 → ∀ ob : Option Bool × Option Bool,
      RunTo (wrapTM c p q)
        (auxCfg c p q .loopHead ob (fun _ => [])
          { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
            uQ := List.replicate Q false, zStk := y.take m, cnt := List.replicate r false })
        (haltList (wrapTM c p q) [((List.range r).map (fun t => j + t)).all (loopPred V x S y m Q)])
        (r * (2 * x.length + 3 * m + 3 * Q + 10 + c.time.eval (4 * x.length + 2 * m + Q + 3)) +
          1 + (y.length + x.length + S.length + Q + m + r + 11)) := by
  intro r
  induction r with
  | zero =>
    intro j _ ob
    have hstep : (wrapTM c p q).step
        (auxCfg c p q .loopHead ob (fun _ => [])
          { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
            uQ := List.replicate Q false, zStk := y.take m, cnt := [] }) =
        some (auxCfg c p q (.drain true 0) (none, none) (fun _ => [])
          { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
            uQ := List.replicate Q false, zStk := y.take m, cnt := [] }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        update_mkStk_inr, AuxSt.set]
      rfl
    have hd := run_drain c p q true
      { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
        uQ := List.replicate Q false, zStk := y.take m, cnt := [] } (none, none)
    refine (RunTo.step hstep hd).weaken ?_
    simp only [AuxSt.sumLen, List.length_drop, List.length_reverse, List.length_replicate,
      List.length_take, List.length_nil]
    omega
  | succ r ih =>
    intro j hj ob
    have hmy : m ≤ y.length := by omega
    have hQle : Q ≤ (y.drop (m + j * Q)).length := by
      rw [List.length_drop]
      have h1 : (j + 1) * Q ≤ (m + 1) * Q := Nat.mul_le_mul_right Q (by omega)
      have h2 : j * Q + Q = (j + 1) * Q := by ring
      omega
    have hhead : (wrapTM c p q).step
        (auxCfg c p q .loopHead ob (fun _ => [])
          { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
            uQ := List.replicate Q false, zStk := y.take m, cnt := List.replicate (r + 1) false }) =
        some (auxCfg c p q .xorStep (some false, none) (fun _ => [])
          { rawIn := y.drop (m + j * Q), xRev := x.reverse, sStk := S.drop (j * m),
            uQ := List.replicate Q false, zStk := y.take m, cnt := List.replicate r false }) := by
      simp only [FinTM2.step, TM2.step, wrapTM, auxCfg, auxStmt, TM2.stepAux, mkStk,
        AuxSt.get, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, update_mkStk_inr, AuxSt.set]
      rfl
    let z := y.take m
    have hzlen : z.length = m := by simp [z, hmy]
    let sCur := S.drop (j * m)
    let zXor := xorPad z sCur
    have hzxor_len : zXor.length = m := by rw [xorPad_length, hzlen]
    let yCur := y.drop (m + j * Q)
    let wj := yCur.take Q
    have hwlen : wj.length = Q := by
      rw [List.length_take]
      exact Nat.min_eq_left hQle
    have hsdrop : sCur.drop z.length = S.drop ((j + 1) * m) := by
      simp only [sCur, hzlen, List.drop_drop]
      rw [show j * m + m = (j + 1) * m by ring]
    have hydrop : yCur.drop Q = y.drop (m + (j + 1) * Q) := by
      simp only [yCur, List.drop_drop]
      rw [show m + j * Q + Q = m + (j + 1) * Q by ring]
    let stBase : AuxSt :=
      { rawIn := yCur, xRev := x.reverse, uQ := List.replicate Q false,
        cnt := List.replicate r false }
    have hxor := run_xorStep c p q stBase z sCur [] [] (some false, none)
    simp only [List.append_nil, hsdrop] at hxor
    have hresZ := run_restoreZ c p q
      { stBase with sStk := S.drop ((j + 1) * m), t1 := zXor.reverse }
      z.reverse [] (none, none)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse, hzlen] at hresZ
    have hpopW := run_popW c p q
      { xRev := x.reverse, sStk := S.drop ((j + 1) * m), zStk := z,
        cnt := List.replicate r false, t1 := zXor.reverse }
      Q 0 yCur [] (none, none) hQle
    simp only [List.replicate_zero, Nat.add_zero, List.append_nil, hydrop] at hpopW
    let stMid : AuxSt :=
      { rawIn := y.drop (m + (j + 1) * Q), xRev := x.reverse, sStk := S.drop ((j + 1) * m),
        zStk := z, cnt := List.replicate r false, t1 := zXor.reverse, t4 := wj.reverse }
    have hresQ := run_restoreQ c p q stMid 0 Q (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hresQ
    let stPost : AuxSt :=
      { rawIn := y.drop (m + (j + 1) * Q), xRev := x.reverse, sStk := S.drop ((j + 1) * m),
        uQ := List.replicate Q false, zStk := z, cnt := List.replicate r false }
    have hemitW := run_emitW c p q { stPost with t1 := zXor.reverse } wj.reverse [] (none, none)
    rw [singleK₀_nil, pushRev_eq, List.reverse_reverse, List.append_nil,
        List.length_reverse, hwlen] at hemitW
    have hemitXor := run_emitXor c p q stPost zXor.reverse
      (c.inputAlphabet.invFun false :: wj.map c.inputAlphabet.invFun) (none, none)
    rw [encPush_reverse, List.length_reverse, hzxor_len] at hemitXor
    have hemitX := run_emitX c p q stPost x.reverse []
      (c.inputAlphabet.invFun true :: c.inputAlphabet.invFun false ::
        (encodeBitsWithEnd zXor ++ wj).map c.inputAlphabet.invFun) (none, none)
    rw [encPushX_reverse, List.reverse_reverse, List.append_nil, List.length_reverse] at hemitX
    let inp := encodeBitPair (encodeBitsWithEnd x ++ zXor, wj)
    have hresX := run_restoreX c p q stPost x [] (inp.map c.inputAlphabet.invFun) (none, none)
    simp only [List.append_nil] at hresX
    have hrun := c.outputsFun (encodeBitsWithEnd x ++ zXor, wj)
    have hsim : RunTo (wrapTM c p q)
        (liftCfg c p q stPost (initList c.tm (inp.map c.inputAlphabet.invFun)))
        (liftCfg c p q stPost
          (haltList c.tm [c.outputAlphabet.invFun (loopPred V x S y m Q j)]))
        (c.time.eval (4 * x.length + 2 * m + Q + 3)) := by
      refine ⟨hrun.steps, ?_, ?_⟩
      · exact iterate_liftCfg c p q stPost hrun.steps hrun.evals_in_steps
      · have hlen : inp.length = 4 * x.length + 2 * m + Q + 3 := by
          simp only [inp, length_encodeBitPair_inner, hzxor_len, hwlen]
        rw [← hlen]
        exact hrun.steps_le_m
    have hpost := RunTo.one (step_postV c p q stPost (loopPred V x S y m Q j))
    have hprep :=
      (((((((((RunTo.one hhead).trans hxor).trans hresZ).trans hpopW).trans hresQ).trans
        hemitW).trans hemitXor).trans hemitX).trans hresX).trans hsim |>.trans hpost
    have hrange :
        ((List.range (r + 1)).map (fun t => j + t)).all (loopPred V x S y m Q) =
          (loopPred V x S y m Q j &&
            ((List.range r).map (fun t => (j + 1) + t)).all (loopPred V x S y m Q)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.all_cons, Nat.add_zero, List.map_map]
      congr 2
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply]
      omega
    rw [hrange]
    cases hres : loopPred V x S y m Q j with
    | false =>
      simp only [hres, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hprep ⊢
      have hd := run_drain c p q false stPost (some false, none)
      refine (hprep.trans hd).weaken ?_
      simp only [stPost, AuxSt.sumLen, List.length_drop, List.length_reverse,
        List.length_replicate, List.length_nil]
      have hmul : (r + 1) * (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) =
          r * (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) +
          (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) := by ring
      omega
    | true =>
      simp only [hres, Bool.true_and, ↓reduceIte] at hprep ⊢
      have hrest := ih (j + 1) (by omega) (some true, none)
      refine (hprep.trans hrest).weaken ?_
      have hmul : (r + 1) * (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) =
          r * (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) +
          (2 * x.length + 3 * m + 3 * Q + 10 +
          c.time.eval (4 * x.length + 2 * m + Q + 3)) := by ring
      omega

/-! ### Section 4: Polynomial time bound and main theorem -/

private noncomputable def timePoly {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V)
    (p q : Polynomial ℕ) : Polynomial ℕ :=
  let P1 := p.comp (Polynomial.X + 1)
  let Q1 := q.comp (Polynomial.X + 1)
  let D := Polynomial.C (polyDeg p q)
  let innerLen := 4 * Polynomial.X + 2 * P1 + Q1 + 3
  let drainBnd := 12 * (Polynomial.X + P1 + Q1 + 2)
  (3 * Polynomial.X + 20) +
    D * (P1 * (3 * Polynomial.X + 4) + 2) +
    D * (Q1 * (3 * Polynomial.X + 4) + 2) +
    (Polynomial.X + 3 * P1 + Q1 + 10) +
    ((P1 + 1) * (3 * Q1 + 4) + 5 + drainBnd) +
    ((P1 + 1) * (2 * Polynomial.X + 3 * P1 + 3 * Q1 + 10 + c.time.comp innerLen) + 1 + drainBnd)

private def run_all {V : List Bool × List Bool → Bool}
    (c : TM2ComputableInPolyTime encodeBitPair encodeBool V)
    (p q : Polynomial ℕ) (uy : List Bool × List Bool) :
    RunTo (wrapTM c p q)
      (initList (wrapTM c p q) (encodeBitPair uy))
      (haltList (wrapTM c p q) [targetT p q V uy])
      ((timePoly c p q).eval (encodeBitPair uy).length) := by
  rcases uy with ⟨u, y⟩
  set L := (encodeBitPair (u, y)).length with hLdef
  have hL : L = 2 * u.length + 1 + y.length := by
    simp [hLdef, encodeBitPair, OMA.R_opg_p_vs_np_R7.length_encodeBitsWithEnd]
  set M := p.eval (L + 1)
  set QQ := q.eval (L + 1)
  set D := polyDeg p q
  set innerL := 4 * L + 2 * M + QQ + 3
  set drainB := 12 * (L + M + QQ + 2)
  have hpoly : (timePoly c p q).eval L =
      (3 * L + 20) +
      D * (M * (3 * L + 4) + 2) +
      D * (QQ * (3 * L + 4) + 2) +
      (L + 3 * M + QQ + 10) +
      ((M + 1) * (3 * QQ + 4) + 5 + drainB) +
      ((M + 1) * (2 * L + 3 * M + 3 * QQ + 10 + c.time.eval innerL) + 1 + drainB) := by
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_comp,
      M, QQ, D, innerL, drainB]
  rw [initList_wrapTM, hpoly]
  cases hp : parsePrefix u with
  | none =>
    have hT : targetT p q V (u, y) = false := by simp [targetT, hp]
    rw [hT]
    have h1 := run_parseU_none c p q u y [] 0 (none, none) hp
    simp only [List.replicate_zero, List.length_nil, Nat.add_zero] at h1
    exact h1.weaken (by omega)
  | some xS =>
    rcases xS with ⟨x, S⟩
    have hu : u = encodeBitsWithEnd x ++ S := parsePrefix_eq_some hp
    have hxL : x.length ≤ L := by
      have : u.length = 2 * x.length + 1 + S.length := by
        rw [hu, List.length_append, OMA.R_opg_p_vs_np_R7.length_encodeBitsWithEnd]
      omega
    have hSL : S.length ≤ L := by
      have : u.length = 2 * x.length + 1 + S.length := by
        rw [hu, List.length_append, OMA.R_opg_p_vs_np_R7.length_encodeBitsWithEnd]
      omega
    have hyL : y.length ≤ L := by omega
    set m := p.eval x.length
    set Q := q.eval x.length
    have hmM : m ≤ M := OMA.R_opg_p_vs_np_R7.eval_mono_nat p (by omega)
    have hQQ : Q ≤ QQ := OMA.R_opg_p_vs_np_R7.eval_mono_nat q (by omega)
    have hp1_le : p.eval (x.length + 1) ≤ M := OMA.R_opg_p_vs_np_R7.eval_mono_nat p (by omega)
    have hq1_le : q.eval (x.length + 1) ≤ QQ := OMA.R_opg_p_vs_np_R7.eval_mono_nat q (by omega)
    have hPhase1 := run_parseU_some c p q x S y [] 0 (none, none)
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero, ← hu] at hPhase1
    have hHornerP := run_hornerLoop c p q false
      { rawIn := y, xRev := x.reverse, sStk := S } x.length D 0 (Nat.zero_add D)
    simp only [hornerPrefix, List.replicate_zero, polyOf, Bool.false_eq_true, ↓reduceIte] at hHornerP
    have hMoveM := run_moveM c p q
      { rawIn := y, xRev := x.reverse, sStk := S, t1 := List.replicate x.length false }
      m 0 (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hMoveM
    have hHornerQ := run_hornerLoop c p q true
      { rawIn := y, xRev := x.reverse, sStk := S, uM := List.replicate m false }
      x.length D 0 (Nat.zero_add D)
    simp only [hornerPrefix, List.replicate_zero, polyOf, ↓reduceIte] at hHornerQ
    have hMoveQ := run_moveQ c p q
      { rawIn := y, xRev := x.reverse, sStk := S, uM := List.replicate m false,
        t1 := List.replicate x.length false }
      Q 0 (none, none)
    simp only [List.replicate_zero, Nat.add_zero] at hMoveQ
    have hDrainN := run_drainN c p q
      { rawIn := y, xRev := x.reverse, sStk := S, uM := List.replicate m false,
        uQ := List.replicate Q false }
      x.length (none, none)
    have hP12 := ((((hPhase1.trans hHornerP).trans hMoveM).trans hHornerQ).trans hMoveQ).trans hDrainN
    have hP12_le :
        (2 * u.length + 2) + D * (p.eval (x.length + 1) * (3 * x.length + 4) + 2) +
          (m + 1) + D * (q.eval (x.length + 1) * (3 * x.length + 4) + 2) +
          (Q + 1) + (x.length + 1) ≤
        (3 * L + 20) + D * (M * (3 * L + 4) + 2) + D * (QQ * (3 * L + 4) + 2) +
          (L + 3 * M + QQ + 10) := by
      have hp_mul : p.eval (x.length + 1) * (3 * x.length + 4) ≤ M * (3 * L + 4) :=
        Nat.mul_le_mul hp1_le (by omega)
      have hq_mul : q.eval (x.length + 1) * (3 * x.length + 4) ≤ QQ * (3 * L + 4) :=
        Nat.mul_le_mul hq1_le (by omega)
      have hDp := Nat.mul_le_mul_left D (Nat.add_le_add_right hp_mul 2)
      have hDq := Nat.mul_le_mul_left D (Nat.add_le_add_right hq_mul 2)
      omega
    have hT_eq : targetT p q V (u, y) =
        (decide (m + (m + 1) * Q ≤ y.length) &&
          (List.range (m + 1)).all (loopPred V x S y m Q)) := by
      simp only [targetT, hp]
      change (decide (m + (m + 1) * Q ≤ y.length) && _) = _
      by_cases hlen : m + (m + 1) * Q ≤ y.length
      · simp only [decide_eq_true hlen, Bool.true_and]
        refine List.all_congr rfl fun j => ?_
        simp only [loopPred]
        rw [xor_block_eq y S m j (by omega)]
      · simp [decide_eq_false hlen]
    rw [hT_eq]
    by_cases hmy : y.length < m
    · have hnot : ¬ (m + (m + 1) * Q ≤ y.length) := by omega
      simp only [decide_eq_false hnot, Bool.false_and]
      have hSplit := run_splitZ_short c p q
        { xRev := x.reverse, sStk := S, uQ := List.replicate Q false }
        y [] m 0 (none, none) hmy
      simp only [List.replicate_zero] at hSplit
      refine (hP12.trans hSplit).weaken ?_
      simp only [AuxSt.sumLen, List.length_reverse, List.length_replicate, List.length_nil]
      omega
    · have hmy' : m ≤ y.length := Nat.le_of_not_lt hmy
      have hSplit := run_splitZ_ok c p q
        { xRev := x.reverse, sStk := S, uQ := List.replicate Q false }
        y [] m 0 (none, none) hmy'
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at hSplit
      have hRevZ := run_revZ c p q
        { rawIn := y.drop m, xRev := x.reverse, sStk := S,
          uQ := List.replicate Q false, cnt := List.replicate (m + 1) false }
        (y.take m).reverse [] (none, none)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_take,
        Nat.min_eq_left hmy'] at hRevZ
      have hP123a := (hP12.trans hSplit).trans hRevZ
      by_cases hshort : (y.drop m).length < (m + 1) * Q
      · have hnot : ¬ (m + (m + 1) * Q ≤ y.length) := by
          rw [List.length_drop] at hshort; omega
        simp only [decide_eq_false hnot, Bool.false_and]
        have hChk := run_checkOuter_short c p q
          { xRev := x.reverse, sStk := S, zStk := y.take m }
          (m + 1) 0 Q (y.drop m) [] (none, none) hshort
        simp only [List.replicate_zero] at hChk
        refine (hP123a.trans hChk).weaken ?_
        simp only [AuxSt.sumLen, List.length_drop, List.length_reverse, List.length_replicate,
          List.length_take, List.length_nil]
        have hchk_mul : (m + 1) * (2 * Q + 3) ≤ (M + 1) * (3 * QQ + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hok : (m + 1) * Q ≤ (y.drop m).length := Nat.le_of_not_lt hshort
        have hy_ok : m + (m + 1) * Q ≤ y.length := by
          rw [List.length_drop] at hok; omega
        simp only [decide_eq_true hy_ok, Bool.true_and]
        have hChk := run_checkOuter_ok c p q
          { xRev := x.reverse, sStk := S, zStk := y.take m }
          (m + 1) 0 Q (y.drop m) [] (none, none) hok
        simp only [List.replicate_zero, Nat.add_zero, List.append_nil] at hChk
        have hResCnt := run_checkRestoreCnt c p q
          { rawIn := (y.drop m).drop ((m + 1) * Q), xRev := x.reverse, sStk := S,
            uQ := List.replicate Q false, zStk := y.take m,
            t2 := ((y.drop m).take ((m + 1) * Q)).reverse }
          0 (m + 1) (none, none)
        simp only [List.replicate_zero, Nat.add_zero] at hResCnt
        have hResY := run_checkRestoreY c p q
          { xRev := x.reverse, sStk := S, uQ := List.replicate Q false,
            zStk := y.take m, cnt := List.replicate (m + 1) false }
          ((y.drop m).take ((m + 1) * Q)).reverse ((y.drop m).drop ((m + 1) * Q)) (none, none)
        rw [List.reverse_reverse, List.take_append_drop, List.length_reverse,
            List.length_take, Nat.min_eq_left hok] at hResY
        have hLoop := run_loop c p q x S y m Q hy_ok (m + 1) 0 (Nat.zero_add (m + 1)) (none, none)
        simp only [Nat.zero_mul, Nat.add_zero, List.drop_zero,
          show (List.range (m + 1)).map (fun t => 0 + t) = List.range (m + 1) by simp] at hLoop
        refine ((((hP123a.trans hChk).trans hResCnt).trans hResY).trans hLoop).weaken ?_
        have hchk_le : (m + 1) * (2 * Q + 3) + 1 + (m + 1 + 1) + ((m + 1) * Q + 1) ≤
            (M + 1) * (3 * QQ + 4) + 5 := by
          have h1 : (m + 1) * (2 * Q + 3) + 1 + (m + 1 + 1) + ((m + 1) * Q + 1) =
              (m + 1) * (3 * Q + 4) + 3 := by ring
          rw [h1]
          have h2 : (m + 1) * (3 * Q + 4) ≤ (M + 1) * (3 * QQ + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        have htime_le : c.time.eval (4 * x.length + 2 * m + Q + 3) ≤ c.time.eval innerL :=
          OMA.R_opg_p_vs_np_R7.eval_mono_nat c.time (by omega)
        have hloop_mul :
            (m + 1) * (2 * x.length + 3 * m + 3 * Q + 10 +
              c.time.eval (4 * x.length + 2 * m + Q + 3)) ≤
            (M + 1) * (2 * L + 3 * M + 3 * QQ + 10 + c.time.eval innerL) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega

end OMA.R_opg_p_vs_np_R7.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R7.H2 := by
  intro p q V ⟨c⟩
  refine ⟨OMA.R_opg_p_vs_np_R7.H2Proof.targetT p q V, ⟨{
    tm := OMA.R_opg_p_vs_np_R7.H2Proof.wrapTM c p q
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := OMA.R_opg_p_vs_np_R7.H2Proof.timePoly c p q
    outputsFun := fun uy =>
      let r := OMA.R_opg_p_vs_np_R7.H2Proof.run_all c p q uy
      {
        steps := r.steps
        evals_in_steps := by
          simpa [encodeBool, List.map_id] using r.eval
        steps_le_m := r.le
      }
  }⟩, fun x S y => OMA.R_opg_p_vs_np_R7.H2Proof.targetT_encodeBitsWithEnd p q V x S y⟩

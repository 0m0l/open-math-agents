import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R1

/-!
# Step ComplexityTheory.P_eq_BPP.R3.H2.R1.H2

Polynomial-time closure under iterating a polynomial-time function with bounded appends.
-/

-- Step ComplexityTheory.P_eq_BPP.R3.H2.R1.H2: polynomial-time iterative append closure
-- Credit: @GusEllerm

namespace OMA.P_ComplexityTheory_P_eq_BPP_R3_H2_R1_H2

open ComplexityTheory BitstringEncoding Turing Computability StateTransition

/- ### 1. Polynomial bounds and pure functional specification -/

private lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma poly_le_const_pow (r : Polynomial ℕ) (n : ℕ) :
    r.eval n ≤ r.eval 1 * (n + 1) ^ r.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (by
    calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
      _ ≤ (n + 1) ^ r.natDegree := Nat.pow_le_pow_right (Nat.succ_pos n) hi')

private def capOf (C d : ℕ) (x : List Bool) : ℕ := C * (3 * x.length + 1) ^ d

private def iterLoop (F : List Bool × List Bool → List Bool) (x : List Bool) (M : ℕ) :
    ℕ → ℕ → List Bool → List Bool
  | 0, _, _ => []
  | _ + 1, 0, hist => F (x, hist)
  | fuel + 1, i + 1, hist => iterLoop F x M fuel i (hist ++ (F (x, hist)).take M)

private def iterFn (F : List Bool × List Bool → List Bool) (C d : ℕ) :
    List Bool × ℕ → List Bool
  | (x, i) => iterLoop F x (capOf C d x) (capOf C d x) i []

private lemma flatten_ofFn_succ {α : Type*} (f : ℕ → List α) (m : ℕ) :
    (List.ofFn fun j : Fin (m + 1) => f j.val).flatten =
      (List.ofFn fun j : Fin m => f j.val).flatten ++ f m := by
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp

private lemma iterLoop_spec (p q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
    (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool)
    (hF : ∀ n i, i < q.eval n →
      F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
        List.ofFn (s n i))
    (n M : ℕ) (hMp : p.eval n ≤ M) :
    ∀ (k j fuel : ℕ), j + k < q.eval n → k < fuel →
      iterLoop F (List.replicate n true) M fuel k
        ((List.ofFn fun u : Fin j => List.ofFn (s n u.val)).flatten) =
      List.ofFn (s n (j + k)) := by
  intro k
  induction k with
  | zero =>
    intro j fuel hlt hkf
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simpa [iterLoop] using hF n j (by omega)
  | succ k ih =>
    intro j fuel hlt hkf
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [iterLoop]
      have hFj : F (List.replicate n true,
          (List.ofFn fun u : Fin j => List.ofFn (s n u.val)).flatten) =
          List.ofFn (s n j) := hF n j (by omega)
      rw [hFj, List.take_of_length_le (by simp [hMp])]
      rw [← flatten_ofFn_succ (fun u => List.ofFn (s n u)) j]
      have hres := ih (j + 1) fuel' (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma iterFn_spec (p q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
    (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool)
    (hF : ∀ n i, i < q.eval n →
      F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
        List.ofFn (s n i))
    (C d : ℕ)
    (hMq : ∀ n, q.eval n ≤ C * (3 * n + 1) ^ d)
    (hMp : ∀ n, p.eval n ≤ C * (3 * n + 1) ^ d)
    (n i : ℕ) (hi : i < q.eval n) :
    iterFn F C d (List.replicate n true, i) = List.ofFn (s n i) := by
  unfold iterFn capOf
  simp only [List.length_replicate]
  have h0 := iterLoop_spec p q F s hF n (C * (3 * n + 1) ^ d) (hMp n) i 0
    (C * (3 * n + 1) ^ d) (by omega) (lt_of_lt_of_le hi (hMq n))
  simpa using h0

/- ### 2. BitstringEncoding and binary decrement helpers -/

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_append (u v : List Bool) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  change (((u ++ v).map bitEncode).map delimit).flatten =
    ((u.map bitEncode).map delimit).flatten ++ ((v.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

private lemma bitEncode_list_len (w : List Bool) : (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp [ih]; omega

private lemma delimit_nil : delimit [] = [false] := rfl

private lemma delimit_cons (b : Bool) (t : List Bool) :
    delimit (b :: t) = true :: b :: delimit t := rfl

private lemma delimit_len (bs : List Bool) : (delimit bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b t ih => rw [delimit_cons]; simp [ih]; omega

private lemma bitEncode_pair_nat (x : List Bool) (i : ℕ) :
    bitEncode (x, i) = delimit (bitEncode x) ++ encodeNat i := rfl

private lemma bitEncode_pair_list (x h : List Bool) :
    bitEncode (x, h) = delimit (bitEncode x) ++ bitEncode h := rfl

private def decBits : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: t => false :: b :: t
  | false :: t => true :: decBits t

private lemma decBits_length_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons a t ih =>
    cases a
    · simp only [decBits, List.length_cons]; omega
    · cases t with
      | nil => simp [decBits]
      | cons b t' => simp [decBits]

private lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil {i : ℕ} (hi : 0 < i) : encodeNat i ≠ [] := by
  intro h
  have hd := decode_encodeNat i
  rw [h] at hd
  change 0 = i at hd
  omega

private lemma decBits_encodePosNum (p : PosNum) :
    decBits (encodePosNum p) = encodeNum (PosNum.pred' p) := by
  induction p with
  | one => rfl
  | bit1 m =>
    change decBits (true :: encodePosNum m) = encodePosNum (PosNum.bit0 m)
    cases hm : encodePosNum m with
    | nil => exact absurd hm (encodePosNum_nonempty m)
    | cons b t =>
      simp only [decBits, encodePosNum, hm]
  | bit0 m ih =>
    change true :: decBits (encodePosNum m) = encodeNum (PosNum.pred' (PosNum.bit0 m))
    rw [ih]
    cases hm : PosNum.pred' m with
    | zero =>
      have h1 : m = PosNum.one := by
        cases m <;> simp [PosNum.pred'] at hm ⊢
      subst h1
      rfl
    | pos q =>
      have h2 : PosNum.pred' (PosNum.bit0 m) = Num.pos (PosNum.bit1 q) := by
        cases m with
        | one => simp [PosNum.pred'] at hm
        | bit1 k => simp [PosNum.pred'] at hm; cases hm; rfl
        | bit0 k => simp [PosNum.pred'] at hm ⊢; rw [hm]
      rw [h2]
      rfl

private lemma posNum_pred'_nat (q : PosNum) : ((PosNum.pred' q : Num) : ℕ) + 1 = (q : ℕ) := by
  induction q with
  | one => rfl
  | bit1 k =>
    change (PosNum.bit0 k : ℕ) + 1 = (PosNum.bit1 k : ℕ)
    rw [PosNum.cast_bit0, PosNum.cast_bit1]
  | bit0 k ihk =>
    cases hk : PosNum.pred' k with
    | zero =>
      have hkeq : k = PosNum.one := by cases k <;> simp [PosNum.pred'] at hk ⊢
      subst hkeq; rfl
    | pos r =>
      rw [hk] at ihk
      have h2 : PosNum.pred' (PosNum.bit0 k) = Num.pos (PosNum.bit1 r) := by
        cases k with
        | one => simp [PosNum.pred'] at hk
        | bit1 u => simp [PosNum.pred'] at hk; cases hk; rfl
        | bit0 u => simp [PosNum.pred'] at hk ⊢; rw [hk]
      rw [h2]
      have h1 : ((Num.pos (PosNum.bit1 r) : Num) : ℕ) = (PosNum.bit1 r : ℕ) := rfl
      have h3 : ((Num.pos r : Num) : ℕ) = (r : ℕ) := rfl
      rw [h1, PosNum.cast_bit1, PosNum.cast_bit0]
      rw [h3] at ihk
      omega

private lemma decBits_encodeNat_succ (i : ℕ) : decBits (encodeNat (i + 1)) = encodeNat i := by
  change decBits (encodeNum ((i + 1 : ℕ) : Num)) = encodeNum (i : Num)
  cases h : ((i + 1 : ℕ) : Num) with
  | zero =>
    have h0 := Num.to_of_nat (i + 1)
    rw [h] at h0
    change 0 = i + 1 at h0
    omega
  | pos p =>
    change decBits (encodePosNum p) = encodeNum (i : Num)
    rw [decBits_encodePosNum]
    congr 1
    have hp : (p : ℕ) = i + 1 := by
      have h0 := Num.to_of_nat (i + 1)
      rw [h] at h0
      exact h0
    have h1 : ((PosNum.pred' p : Num) : ℕ) = i := by
      have := posNum_pred'_nat p
      omega
    rw [← h1, Num.of_to_nat]

/- ### 3. General TM2 step helpers and output length bound -/

private lemma rIn_single {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = c) (hle : m₁ ≤ m₂) :
    ∃ n ≤ m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hle, e⟩

private lemma iterate_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact iterate_none f n

private def pushBoundStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBoundStmt q + 1
  | .peek _ _ q => pushBoundStmt q
  | .pop _ _ q => pushBoundStmt q
  | .load _ q => pushBoundStmt q
  | .branch _ q₁ q₂ => max (pushBoundStmt q₁) (pushBoundStmt q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k : K, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushBoundStmt q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBoundStmt]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushBoundStmt]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBoundStmt]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | load a q ih =>
    simp only [TM2.stepAux, pushBoundStmt]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBoundStmt]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushBoundStmt]
  | halt => simp [TM2.stepAux, pushBoundStmt]

private def tmPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => pushBoundStmt (tm.m l))

private lemma tm_step_stk_len_le (tm : FinTM2) (c d : tm.Cfg) (h : tm.step c = some d) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + tmPushBound tm := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  rcases c with ⟨_ | l, v, S⟩
  · change none = some d at h; cases h
  · change some (@TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq (tm.m l) v S) = some d at h
    injection h with h'
    subst h'
    have h1 := @stepAux_stk_len_le tm.K tm.kDecidableEq tm.Γ tm.Λ tm.σ (tm.m l) v S k
    have h2 : pushBoundStmt (tm.m l) ≤ tmPushBound tm :=
      Finset.le_sup (f := fun l' : tm.Λ => pushBoundStmt (tm.m l')) (Finset.mem_univ l)
    exact le_trans h1 (Nat.add_le_add_left h2 _)

private lemma tm_iterate_stk_len_le (tm : FinTM2) (k : tm.K) :
    ∀ (t : ℕ) (c d : tm.Cfg), (flip bind tm.step)^[t] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + t * tmPushBound tm
  | 0, c, d, h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | t + 1, c, d, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[t] (tm.step c) = some d at h
    cases hs : tm.step c with
    | none => rw [hs, iterate_none] at h; cases h
    | some c' =>
      rw [hs] at h
      have h1 := tm_step_stk_len_le tm c c' hs k
      have h2 := tm_iterate_stk_len_le tm k t c' d h
      calc (d.stk k).length ≤ (c'.stk k).length + t * tmPushBound tm := h2
        _ ≤ ((c.stk k).length + tmPushBound tm) + t * tmPushBound tm := Nat.add_le_add_right h1 _
        _ = (c.stk k).length + (t + 1) * tmPushBound tm := by ring

private lemma initList_stk_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm l).stk k).length ≤ l.length := by
  let _ := tm.kDecidableEq
  by_cases hk : k = tm.k₀
  · subst hk; simp [Turing.initList]
  · simp [Turing.initList, hk]

private lemma tm_output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁))
    (t : ℕ) (h : TM2OutputsInTime tm l (some out) t) :
    out.length ≤ l.length + t * tmPushBound tm := by
  let _ := tm.kDecidableEq
  have hrun := h.1.evals_in_steps
  have hsteps := h.2
  have hle := tm_iterate_stk_len_le tm tm.k₁ h.1.steps (Turing.initList tm l)
    (Turing.haltList tm out) hrun
  have hout : ((Turing.haltList tm out).stk tm.k₁).length = out.length := by
    simp [Turing.haltList]
  have hin := initList_stk_len_le tm l tm.k₁
  rw [hout] at hle
  have hmul : h.1.steps * tmPushBound tm ≤ t * tmPushBound tm := Nat.mul_le_mul_right _ hsteps
  omega

/- ### 4. The iterative-append TM2 machine -/

private inductive AuxK
  | sX | sXtmp | sN | sNtmp | sI | sItmp | sCap | sCapTmp | sRem | sH | sHtmp
  deriving DecidableEq

private instance : Fintype AuxK :=
  Fintype.ofEquiv (Fin 11)
    { toFun := fun ⟨k, hk⟩ => match k with
        | 0 => .sX | 1 => .sXtmp | 2 => .sN | 3 => .sNtmp
        | 4 => .sI | 5 => .sItmp | 6 => .sCap | 7 => .sCapTmp
        | 8 => .sRem | 9 => .sH | 10 => .sHtmp | _ + 11 => absurd hk (by omega)
      invFun := fun a => match a with
        | .sX => ⟨0, by decide⟩ | .sXtmp => ⟨1, by decide⟩ | .sN => ⟨2, by decide⟩
        | .sNtmp => ⟨3, by decide⟩ | .sI => ⟨4, by decide⟩ | .sItmp => ⟨5, by decide⟩
        | .sCap => ⟨6, by decide⟩ | .sCapTmp => ⟨7, by decide⟩ | .sRem => ⟨8, by decide⟩
        | .sH => ⟨9, by decide⟩ | .sHtmp => ⟨10, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun a => by cases a <;> rfl }

private inductive Ctrl (d : ℕ)
  | parseX | parseI | revI
  | powOuter (r : Fin d) | powInner (r : Fin d) | powRestoreN (r : Fin d) | powSwap (r : Fin d)
  | copyCap | restoreCapInit
  | loopCheck | loadH | restoreH | loadX | restoreX
  | afterTM | decSeek | decRestore
  | appendChunk | drainOut | restoreCapLoop
  | clearX | clearN | clearI | clearCap | clearRem | clearH
  deriving DecidableEq

private instance (d : ℕ) : Fintype (Ctrl d) :=
  Fintype.ofEquiv (Fin 22 ⊕ Fin 4 × Fin d)
    { toFun := fun s => match s with
        | Sum.inl ⟨k, hk⟩ => match k with
          | 0 => .parseX | 1 => .parseI | 2 => .revI
          | 3 => .copyCap | 4 => .restoreCapInit
          | 5 => .loopCheck | 6 => .loadH | 7 => .restoreH
          | 8 => .loadX | 9 => .restoreX
          | 10 => .afterTM | 11 => .decSeek | 12 => .decRestore
          | 13 => .appendChunk | 14 => .drainOut
          | 15 => .restoreCapLoop
          | 16 => .clearX | 17 => .clearN | 18 => .clearI
          | 19 => .clearCap | 20 => .clearRem | 21 => .clearH
          | _ + 22 => absurd hk (by omega)
        | Sum.inr (⟨j, hj⟩, r) => match j with
          | 0 => .powOuter r | 1 => .powInner r
          | 2 => .powRestoreN r | 3 => .powSwap r
          | _ + 4 => absurd hj (by omega)
      invFun := fun c => match c with
        | .parseX => Sum.inl ⟨0, by decide⟩ | .parseI => Sum.inl ⟨1, by decide⟩
        | .revI => Sum.inl ⟨2, by decide⟩ | .copyCap => Sum.inl ⟨3, by decide⟩
        | .restoreCapInit => Sum.inl ⟨4, by decide⟩ | .loopCheck => Sum.inl ⟨5, by decide⟩
        | .loadH => Sum.inl ⟨6, by decide⟩ | .restoreH => Sum.inl ⟨7, by decide⟩
        | .loadX => Sum.inl ⟨8, by decide⟩ | .restoreX => Sum.inl ⟨9, by decide⟩
        | .afterTM => Sum.inl ⟨10, by decide⟩ | .decSeek => Sum.inl ⟨11, by decide⟩
        | .decRestore => Sum.inl ⟨12, by decide⟩ | .appendChunk => Sum.inl ⟨13, by decide⟩
        | .drainOut => Sum.inl ⟨14, by decide⟩ | .restoreCapLoop => Sum.inl ⟨15, by decide⟩
        | .clearX => Sum.inl ⟨16, by decide⟩ | .clearN => Sum.inl ⟨17, by decide⟩
        | .clearI => Sum.inl ⟨18, by decide⟩ | .clearCap => Sum.inl ⟨19, by decide⟩
        | .clearRem => Sum.inl ⟨20, by decide⟩ | .clearH => Sum.inl ⟨21, by decide⟩
        | .powOuter r => Sum.inr (⟨0, by decide⟩, r) | .powInner r => Sum.inr (⟨1, by decide⟩, r)
        | .powRestoreN r => Sum.inr (⟨2, by decide⟩, r) | .powSwap r => Sum.inr (⟨3, by decide⟩, r)
      left_inv := fun s => by
        rcases s with i | ⟨j, r⟩
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl
      right_inv := fun c => by cases c <;> rfl }

private abbrev liftΓ (tm : FinTM2) : tm.K ⊕ AuxK → Type
  | Sum.inl k => tm.Γ k
  | Sum.inr _ => Bool

private def liftStmt (tm : FinTM2) (d : ℕ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
      TM2.Stmt (liftΓ tm) (Ctrl d ⊕ tm.Λ) (tm.σ × Option Bool × Option Bool)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmt tm d q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt tm d q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt tm d q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm d q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm d q₁) (liftStmt tm d q₂)
  | .goto f => .goto (fun v => Sum.inr (f v.1))
  | .halt => .goto (fun _ => Sum.inl .afterTM)

private def pushN {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (c : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | n + 1, q => .push k (fun _ => c) (pushN k c n q)

private abbrev iterTM (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) : FinTM2 where
  K := tm.K ⊕ AuxK
  kDecidableEq := letI := tm.kDecidableEq; inferInstance
  kFin := letI := tm.kFin; inferInstance
  k₀ := Sum.inl tm.k₀
  k₁ := Sum.inl tm.k₁
  Γ := liftΓ tm
  Λ := Ctrl d ⊕ tm.Λ
  main := Sum.inl .parseX
  ΛFin := letI := tm.ΛFin; inferInstance
  σ := tm.σ × Option Bool × Option Bool
  initialState := (tm.initialState, none, none)
  σFin := letI := tm.σFin; inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m
    | Sum.inr l => liftStmt tm d (tm.m l)
    | Sum.inl .parseX =>
        .pop (Sum.inl tm.k₀) (fun v o => (v.1, o.map e₀, none)) <|
        .branch (fun v => v.2.1 == some true)
          (.pop (Sum.inl tm.k₀) (fun v o => (v.1, o.map e₀, none)) <|
           .push (Sum.inr .sX) (fun _ => true) <|
           .push (Sum.inr .sX) (fun v => v.2.1.getD false) <|
           .push (Sum.inr .sN) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .parseX))
          (.push (Sum.inr .sX) (fun _ => false) <|
           .push (Sum.inr .sN) (fun _ => true) <|
           pushN (Sum.inr .sCap) true C <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .parseI))
    | Sum.inl .parseI =>
        .pop (Sum.inl tm.k₀) (fun v o => (v.1, o.map e₀, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sItmp) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .parseI))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .revI))
    | Sum.inl .revI =>
        .pop (Sum.inr .sItmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sI) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .revI))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ =>
             if h : 0 < d then Sum.inl (.powOuter ⟨0, h⟩) else Sum.inl .copyCap))
    | Sum.inl (.powOuter r) =>
        .pop (Sum.inr .sCap) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powInner r)))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powSwap r)))
    | Sum.inl (.powInner r) =>
        .pop (Sum.inr .sN) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sNtmp) (fun _ => true) <|
           .push (Sum.inr .sCapTmp) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powInner r)))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powRestoreN r)))
    | Sum.inl (.powRestoreN r) =>
        .pop (Sum.inr .sNtmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sN) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powRestoreN r)))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powOuter r)))
    | Sum.inl (.powSwap r) =>
        .pop (Sum.inr .sCapTmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sCap) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl (.powSwap r)))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ =>
             if h : r.val + 1 < d then Sum.inl (.powOuter ⟨r.val + 1, h⟩) else Sum.inl .copyCap))
    | Sum.inl .copyCap =>
        .pop (Sum.inr .sCap) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sCapTmp) (fun _ => true) <|
           .push (Sum.inr .sRem) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .copyCap))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreCapInit))
    | Sum.inl .restoreCapInit =>
        .pop (Sum.inr .sCapTmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sCap) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreCapInit))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loopCheck))
    | Sum.inl .loopCheck =>
        .pop (Sum.inr .sRem) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loadH))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .clearX))
    | Sum.inl .loadH =>
        .pop (Sum.inr .sH) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inl tm.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
           .push (Sum.inr .sHtmp) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loadH))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreH))
    | Sum.inl .restoreH =>
        .pop (Sum.inr .sHtmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sH) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreH))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loadX))
    | Sum.inl .loadX =>
        .pop (Sum.inr .sX) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inl tm.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
           .push (Sum.inr .sXtmp) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loadX))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreX))
    | Sum.inl .restoreX =>
        .pop (Sum.inr .sXtmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sX) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreX))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inr tm.main))
    | Sum.inl .afterTM =>
        .peek (Sum.inr .sI) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .decSeek))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearX))
    | Sum.inl .decSeek =>
        .pop (Sum.inr .sI) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1 == some false)
          (.push (Sum.inr .sItmp) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .decSeek))
          (.branch (fun v => v.2.1 == some true)
            (.peek (Sum.inr .sI) (fun v o => (v.1, v.2.1, o)) <|
             .branch (fun v => v.2.2.isSome)
               (.push (Sum.inr .sI) (fun _ => false) <|
                .load (fun v => (v.1, none, none)) <|
                .goto (fun _ => Sum.inl .decRestore))
               (.load (fun v => (v.1, none, none)) <|
                .goto (fun _ => Sum.inl .decRestore)))
            (.load (fun v => (v.1, none, none)) <|
             .goto (fun _ => Sum.inl .decRestore)))
    | Sum.inl .decRestore =>
        .pop (Sum.inr .sItmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sI) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .decRestore))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .appendChunk))
    | Sum.inl .appendChunk =>
        .pop (Sum.inr .sCap) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sCapTmp) (fun _ => true) <|
           .pop (Sum.inl tm.k₁) (fun v o => (v.1, o.map e₁, none)) <|
           .branch (fun v => v.2.1.isSome)
             (.pop (Sum.inl tm.k₁) (fun v o => (v.1, v.2.1, o.map e₁)) <|
              .pop (Sum.inl tm.k₁) (fun v _ => v) <|
              .push (Sum.inr .sH) (fun _ => true) <|
              .push (Sum.inr .sH) (fun v => v.2.2.getD false) <|
              .push (Sum.inr .sH) (fun _ => false) <|
              .load (fun v => (v.1, none, none)) <|
              .goto (fun _ => Sum.inl .appendChunk))
             (.load (fun v => (v.1, none, none)) <|
              .goto (fun _ => Sum.inl .restoreCapLoop)))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .drainOut))
    | Sum.inl .drainOut =>
        .pop (Sum.inl tm.k₁) (fun v o => (v.1, o.map e₁, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .drainOut))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreCapLoop))
    | Sum.inl .restoreCapLoop =>
        .pop (Sum.inr .sCapTmp) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .sCap) (fun _ => true) <|
           .load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .restoreCapLoop))
          (.load (fun v => (v.1, none, none)) <|
           .goto (fun _ => Sum.inl .loopCheck))
    | Sum.inl .clearX =>
        .pop (Sum.inr .sX) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearX))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearN))
    | Sum.inl .clearN =>
        .pop (Sum.inr .sN) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearN))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearI))
    | Sum.inl .clearI =>
        .pop (Sum.inr .sI) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearI))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearCap))
    | Sum.inl .clearCap =>
        .pop (Sum.inr .sCap) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearCap))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearRem))
    | Sum.inl .clearRem =>
        .pop (Sum.inr .sRem) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearRem))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearH))
    | Sum.inl .clearH =>
        .pop (Sum.inr .sH) (fun v o => (v.1, o, none)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun _ => (tm.initialState, none, none)) <|
           .goto (fun _ => Sum.inl .clearH))
          (.load (fun _ => (tm.initialState, none, none)) <|
           .halt)

/- ### 5. Stack packaging and step helpers -/

private def mkAux (x xt n nt i it cap capt rem h ht : List Bool) : AuxK → List Bool
  | .sX => x
  | .sXtmp => xt
  | .sN => n
  | .sNtmp => nt
  | .sI => i
  | .sItmp => it
  | .sCap => cap
  | .sCapTmp => capt
  | .sRem => rem
  | .sH => h
  | .sHtmp => ht

private def mkStk (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) (A : AuxK → List Bool) :
    ∀ k : tm.K ⊕ AuxK, List (liftΓ tm k)
  | Sum.inl k => S k
  | Sum.inr k => A k

private def emptyTMStk (tm : FinTM2) : ∀ k : tm.K, List (tm.Γ k) := fun _ => []

private def singleTMStk (tm : FinTM2) (l : List (tm.Γ tm.k₀)) : ∀ k : tm.K, List (tm.Γ k) :=
  let _ := tm.kDecidableEq
  Function.update (emptyTMStk tm) tm.k₀ l

private def outTMStk (tm : FinTM2) (l : List (tm.Γ tm.k₁)) : ∀ k : tm.K, List (tm.Γ k) :=
  let _ := tm.kDecidableEq
  Function.update (emptyTMStk tm) tm.k₁ l

private lemma singleTMStk_nil (tm : FinTM2) : singleTMStk tm [] = emptyTMStk tm := by
  let _ := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [singleTMStk, emptyTMStk]
  · simp [singleTMStk, emptyTMStk, h]

private lemma outTMStk_nil (tm : FinTM2) : outTMStk tm [] = emptyTMStk tm := by
  let _ := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp [outTMStk, emptyTMStk]
  · simp [outTMStk, emptyTMStk, h]

private def mkCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (l : Option (Ctrl d ⊕ tm.Λ)) (v : tm.σ)
    (S : ∀ k : tm.K, List (tm.Γ k)) (A : AuxK → List Bool) :
    (iterTM tm e₀ e₁ C d).Cfg where
  l := l
  var := (v, none, none)
  stk := mkStk tm S A

private lemma cfg_ext {tm : FinTM2} {e₀ : tm.Γ tm.k₀ ≃ Bool} {e₁ : tm.Γ tm.k₁ ≃ Bool}
    {C d : ℕ} {c₁ c₂ : (iterTM tm e₀ e₁ C d).Cfg}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  rcases c₁ with ⟨l₁, v₁, s₁⟩
  rcases c₂ with ⟨l₂, v₂, s₂⟩
  simp only at hl hv hs
  subst hl; subst hv; congr; funext k; exact hs k

private lemma mkStk_upd_inl (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) (A : AuxK → List Bool)
    (k : tm.K) (l : List (tm.Γ k)) :
    @Function.update (tm.K ⊕ AuxK) (fun j => List (liftΓ tm j))
      (letI := tm.kDecidableEq; inferInstance) (mkStk tm S A) (Sum.inl k) l =
    mkStk tm (@Function.update tm.K (fun j => List (tm.Γ j)) tm.kDecidableEq S k l) A := by
  let _ := tm.kDecidableEq
  funext x
  cases x with
  | inr a => simp [Function.update, mkStk]
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private lemma mkStk_upd_inr (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) (A : AuxK → List Bool)
    (a : AuxK) (l : List Bool) :
    @Function.update (tm.K ⊕ AuxK) (fun j => List (liftΓ tm j))
      (letI := tm.kDecidableEq; inferInstance) (mkStk tm S A) (Sum.inr a) l =
    mkStk tm S (Function.update A a l) := by
  let _ := tm.kDecidableEq
  funext x
  cases x with
  | inl k' => simp [Function.update, mkStk]
  | inr a' =>
    by_cases h : a' = a
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private lemma stepAux_pushN {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (c : Γ k) (n : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j : K, List (Γ j)) :
    TM2.stepAux (pushN k c n q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate n c ++ S k)) := by
  induction n generalizing S with
  | zero =>
    simp only [pushN, List.replicate_zero, List.nil_append, Function.update_eq_self]
  | succ n ih =>
    simp only [pushN, TM2.stepAux]
    rw [ih]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      calc List.replicate n c ++ c :: S j
          = (List.replicate n c ++ [c]) ++ S j := by simp [List.append_assoc]
        _ = List.replicate (n + 1) c ++ S j := by rw [← List.replicate_succ']
    · simp [Function.update_of_ne hj]

/- ### 6. Embedded simulation of `tm` -/

private lemma stepAux_liftStmt (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k))
    (A : AuxK → List Bool) :
    @TM2.stepAux (tm.K ⊕ AuxK) (liftΓ tm) (Ctrl d ⊕ tm.Λ) (tm.σ × Option Bool × Option Bool)
      (letI := tm.kDecidableEq; inferInstance) (liftStmt tm d q) (v, none, none) (mkStk tm S A) =
    let res := @TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq q v S
    mkCfg tm e₀ e₁ C d
      (match res.l with | some l' => some (Sum.inr l') | none => some (Sum.inl .afterTM))
      res.var res.stk A := by
  let _ := tm.kDecidableEq
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [mkStk_upd_inl]
    exact ih v _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih _ S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    rw [mkStk_upd_inl]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma run_tm_embedded (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (A : AuxK → List Bool) :
    ∀ (n : ℕ) (c dst : tm.Cfg),
      c.l.isSome →
      (flip bind tm.step)^[n] (some c) = some dst →
      dst.l = none →
      (flip bind (iterTM tm e₀ e₁ C d).step)^[n]
        (some (mkCfg tm e₀ e₁ C d (c.l.map Sum.inr) c.var c.stk A)) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM)) dst.var dst.stk A)
  | 0, c, dst, hc, h, hd => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    rw [hd] at hc
    simp at hc
  | n + 1, c, dst, hc, h, hd => by
    rcases c with ⟨_ | l, v, S⟩
    · simp at hc
    · rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind tm.step)^[n] (tm.step ⟨some l, v, S⟩) = some dst at h
      let c' : tm.Cfg := @TM2.stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq (tm.m l) v S
      have hstep_lift : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inr l)) v S A) =
          some (mkCfg tm e₀ e₁ C d
            (match c'.l with | some l' => some (Sum.inr l') | none => some (Sum.inl .afterTM))
            c'.var c'.stk A) :=
        congrArg some (stepAux_liftStmt tm e₀ e₁ C d (tm.m l) v S A)
      change (flip bind (iterTM tm e₀ e₁ C d).step)^[n]
        ((iterTM tm e₀ e₁ C d).step (mkCfg tm e₀ e₁ C d (some (Sum.inr l)) v S A)) = _
      rw [hstep_lift]
      change (flip bind tm.step)^[n] (some c') = some dst at h
      cases hl' : c'.l with
      | none =>
        cases n with
        | zero =>
          simp only [Function.iterate_zero, id, Option.some.injEq] at h ⊢
          subst h; rfl
        | succ n' =>
          rw [Function.iterate_succ_apply] at h
          have hnone : tm.step c' = none := by
            rcases c' with ⟨l', v', S'⟩; simp only at hl'; subst hl'; rfl
          change (flip bind tm.step)^[n'] (tm.step c') = some dst at h
          rw [hnone, iterate_none] at h
          cases h
      | some l' =>
        have hc' : c'.l.isSome := by simp [hl']
        have ih := run_tm_embedded tm e₀ e₁ C d A n c' dst hc' h hd
        simpa [hl'] using ih

/- ### 7. Phase execution lemmas -/

private lemma run_parseX (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) :
    ∀ (bs rest accX accN : List Bool),
      ∃ n ≤ bs.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[n]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseX)) v
            (singleTMStk tm ((delimit bs ++ rest).map e₀.symm))
            (mkAux accX [] accN [] [] [] [] [] [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseI)) v
          (singleTMStk tm (rest.map e₀.symm))
          (mkAux ((delimit bs).reverse ++ accX) [] (List.replicate (bs.length + 1) true ++ accN)
            [] [] [] (List.replicate C true) [] [] [] [])) := by
  intro bs
  induction bs with
  | nil =>
    intro rest accX accN
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .parseX))
      (v, none, none) (mkStk tm (singleTMStk tm ((false :: rest).map e₀.symm))
        (mkAux accX [] accN [] [] [] [] [] [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, singleTMStk, Function.update_self, List.map_cons,
      List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply, beq_iff_eq,
      Option.some.injEq, Bool.false_eq_true, ↓reduceIte, mkStk_upd_inl, mkStk_upd_inr,
      Function.update_idem, stepAux_pushN]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' =>
      by_cases hk : k' = tm.k₀ <;> simp [mkCfg, mkStk, singleTMStk, emptyTMStk, hk]
    | inr a' =>
      cases a' <;> simp [mkCfg, mkStk, mkAux, delimit_nil]
  | cons b t ih =>
    intro rest accX accN
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseX)) v
          (singleTMStk tm ((delimit (b :: t) ++ rest).map e₀.symm))
          (mkAux accX [] accN [] [] [] [] [] [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseX)) v
          (singleTMStk tm ((delimit t ++ rest).map e₀.symm))
          (mkAux (b :: true :: accX) [] (true :: accN) [] [] [] [] [] [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .parseX))
        (v, none, none) (mkStk tm (singleTMStk tm ((true :: b :: (delimit t ++ rest)).map e₀.symm))
          (mkAux accX [] accN [] [] [] [] [] [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, singleTMStk, Function.update_self, List.map_cons,
        List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply, beq_self_eq_true,
        ↓reduceIte, Option.getD_some, mkStk_upd_inl, mkStk_upd_inr, Function.update_idem]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₀ <;> simp [mkCfg, mkStk, singleTMStk, emptyTMStk, hk]
      | inr a' =>
        cases a' <;> simp [mkCfg, mkStk, mkAux]
    have hrest := ih rest (b :: true :: accX) (true :: accN)
    have h1 := rIn_trans (rIn_single hstep) hrest
    have hrev : (delimit t).reverse ++ (b :: true :: accX) = (delimit (b :: t)).reverse ++ accX := by
      simp [delimit_cons, List.append_assoc]
    have hrep : List.replicate (t.length + 1) true ++ (true :: accN) =
        List.replicate ((b :: t).length + 1) true ++ accN := by
      simp only [List.length_cons]
      calc List.replicate (t.length + 1) true ++ true :: accN
          = (List.replicate (t.length + 1) true ++ [true]) ++ accN := by simp [List.append_assoc]
        _ = List.replicate (t.length + 1 + 1) true ++ accN := by rw [← List.replicate_succ']
    rw [hrev, hrep] at h1
    exact rIn_mono h1 (by simp only [List.length_cons]; omega)

private lemma run_parseI (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n cap : List Bool) :
    ∀ (bs acc : List Bool),
      ∃ k ≤ bs.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseI)) v
            (singleTMStk tm (bs.map e₀.symm))
            (mkAux x [] n [] [] acc cap [] [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .revI)) v
          (emptyTMStk tm)
          (mkAux x [] n [] [] (bs.reverse ++ acc) cap [] [] [] [])) := by
  intro bs
  induction bs with
  | nil =>
    intro acc
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .parseI))
      (v, none, none) (mkStk tm (singleTMStk tm [])
        (mkAux x [] n [] [] acc cap [] [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, singleTMStk, Function.update_self, List.head?_nil,
      List.tail_nil, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      mkStk_upd_inl, Function.update_idem]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' =>
      by_cases hk : k' = tm.k₀
      · subst hk; simp [mkCfg, mkStk, emptyTMStk]
      · simp [mkCfg, mkStk, emptyTMStk, hk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro acc
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseI)) v
          (singleTMStk tm ((b :: t).map e₀.symm))
          (mkAux x [] n [] [] acc cap [] [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .parseI)) v
          (singleTMStk tm (t.map e₀.symm))
          (mkAux x [] n [] [] (b :: acc) cap [] [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .parseI))
        (v, none, none) (mkStk tm (singleTMStk tm ((b :: t).map e₀.symm))
          (mkAux x [] n [] [] acc cap [] [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, singleTMStk, Function.update_self, List.map_cons,
        List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some,
        ↓reduceIte, Option.getD_some, mkStk_upd_inl, mkStk_upd_inr, Function.update_idem]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₀ <;> simp [mkCfg, mkStk, singleTMStk, emptyTMStk, hk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: acc))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_revI (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n cap : List Bool) :
    ∀ (it acc : List Bool),
      ∃ k ≤ it.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .revI)) v
            (emptyTMStk tm)
            (mkAux x [] n [] acc it cap [] [] [] []))) =
        some (mkCfg tm e₀ e₁ C d
          (some (if h : 0 < d then Sum.inl (.powOuter ⟨0, h⟩) else Sum.inl .copyCap)) v
          (emptyTMStk tm)
          (mkAux x [] n [] (it.reverse ++ acc) [] cap [] [] [] [])) := by
  intro it
  induction it with
  | nil =>
    intro acc
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .revI))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] n [] acc [] cap [] [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro acc
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .revI)) v
          (emptyTMStk tm)
          (mkAux x [] n [] acc (b :: t) cap [] [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .revI)) v
          (emptyTMStk tm)
          (mkAux x [] n [] (b :: acc) t cap [] [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .revI))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] n [] acc (b :: t) cap [] [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: acc))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

/- ### 8. Unary power-cap computation (`C * N ^ d`) -/

private lemma run_powInner (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (r : Fin d) (v : tm.σ) (x i cap : List Bool) :
    ∀ (m a b : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powInner r))) v
            (emptyTMStk tm)
            (mkAux x [] (List.replicate m true) (List.replicate a true) i [] cap
              (List.replicate b true) [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powRestoreN r))) v
          (emptyTMStk tm)
          (mkAux x [] [] (List.replicate (m + a) true) i [] cap
            (List.replicate (m + b) true) [] [] [])) := by
  intro m
  induction m with
  | zero =>
    intro a b
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powInner r)))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] [] (List.replicate a true) i [] cap (List.replicate b true) [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a b
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powInner r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate (m + 1) true) (List.replicate a true) i [] cap
            (List.replicate b true) [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powInner r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate m true) (List.replicate (a + 1) true) i [] cap
            (List.replicate (b + 1) true) [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powInner r)))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] (true :: List.replicate m true) (List.replicate a true) i [] cap
            (List.replicate b true) [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1) (b + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    have hb : m + (b + 1) = m + 1 + b := by omega
    rw [ha, hb] at h1
    exact rIn_mono h1 (by omega)

private lemma run_powRestoreN (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (r : Fin d) (v : tm.σ) (x i cap capt : List Bool) :
    ∀ (m a : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powRestoreN r))) v
            (emptyTMStk tm)
            (mkAux x [] (List.replicate a true) (List.replicate m true) i [] cap capt [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powOuter r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate (m + a) true) [] i [] cap capt [] [] [])) := by
  intro m
  induction m with
  | zero =>
    intro a
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powRestoreN r)))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] (List.replicate a true) [] i [] cap capt [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powRestoreN r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate a true) (List.replicate (m + 1) true) i [] cap capt [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powRestoreN r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate (a + 1) true) (List.replicate m true) i [] cap capt [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powRestoreN r)))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] (List.replicate a true) (true :: List.replicate m true) i [] cap capt [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    rw [ha] at h1
    exact rIn_mono h1 (by omega)

private lemma run_powOuter (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (r : Fin d) (v : tm.σ) (x i : List Bool) (N : ℕ) :
    ∀ (m b : ℕ),
      ∃ k ≤ m * (2 * N + 3) + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powOuter r))) v
            (emptyTMStk tm)
            (mkAux x [] (List.replicate N true) [] i [] (List.replicate m true)
              (List.replicate b true) [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powSwap r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate N true) [] i [] []
            (List.replicate (m * N + b) true) [] [] [])) := by
  intro m
  induction m with
  | zero =>
    intro b
    refine rIn_mono (rIn_single ?_) (by omega)
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powOuter r)))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] (List.replicate N true) [] i [] [] (List.replicate b true) [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro b
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powOuter r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate N true) [] i [] (List.replicate (m + 1) true)
            (List.replicate b true) [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powInner r))) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate N true) [] i [] (List.replicate m true)
            (List.replicate b true) [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powOuter r)))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] (List.replicate N true) [] i [] (true :: List.replicate m true)
            (List.replicate b true) [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h2 := run_powInner tm e₀ e₁ C d r v x i (List.replicate m true) N 0 b
    simp only [Nat.add_zero] at h2
    have h3 := run_powRestoreN tm e₀ e₁ C d r v x i (List.replicate m true)
      (List.replicate (N + b) true) N 0
    simp only [Nat.add_zero] at h3
    have h4 := ih (N + b)
    have hcomb := rIn_trans (rIn_single hstep) (rIn_trans h2 (rIn_trans h3 h4))
    have heq : m * N + (N + b) = (m + 1) * N + b := by ring
    rw [heq] at hcomb
    exact rIn_mono hcomb (by ring_nf; omega)

private lemma run_powSwap (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (r : Fin d) (v : tm.σ) (x n i : List Bool) :
    ∀ (m a : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powSwap r))) v
            (emptyTMStk tm)
            (mkAux x [] n [] i [] (List.replicate a true) (List.replicate m true) [] [] []))) =
        some (mkCfg tm e₀ e₁ C d
          (some (if h : r.val + 1 < d then Sum.inl (.powOuter ⟨r.val + 1, h⟩) else Sum.inl .copyCap)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (m + a) true) [] [] [] [])) := by
  intro m
  induction m with
  | zero =>
    intro a
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powSwap r)))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] n [] i [] (List.replicate a true) [] [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powSwap r))) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (List.replicate (m + 1) true) [] [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl (.powSwap r))) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (a + 1) true) (List.replicate m true) [] [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl (.powSwap r)))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (true :: List.replicate m true) [] [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    rw [ha] at h1
    exact rIn_mono h1 (by omega)

private lemma run_powStages (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x i : List Bool) (N : ℕ) (hN : 1 ≤ N) :
    ∀ (rem : ℕ) (hrem : rem ≤ d),
      ∃ k ≤ rem * (C * N ^ d * (3 * N + 3) + 2),
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d
            (some (if h : d - rem < d then Sum.inl (.powOuter ⟨d - rem, h⟩) else Sum.inl .copyCap)) v
            (emptyTMStk tm)
            (mkAux x [] (List.replicate N true) [] i [] (List.replicate (C * N ^ (d - rem)) true)
              [] [] [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .copyCap)) v
          (emptyTMStk tm)
          (mkAux x [] (List.replicate N true) [] i [] (List.replicate (C * N ^ d) true)
            [] [] [] [])) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp
  | succ rem ih =>
    intro hrem
    have hlt : d - (rem + 1) < d := by omega
    rw [dif_pos hlt]
    let r : Fin d := ⟨d - (rem + 1), hlt⟩
    have h1 := run_powOuter tm e₀ e₁ C d r v x i N (C * N ^ (d - (rem + 1))) 0
    simp only [Nat.add_zero] at h1
    have h2 := run_powSwap tm e₀ e₁ C d r v x (List.replicate N true) i
      (C * N ^ (d - (rem + 1)) * N) 0
    simp only [Nat.add_zero] at h2
    have hnext_val : r.val + 1 = d - rem := by dsimp only [r]; omega
    have hpow_eq : C * N ^ (d - (rem + 1)) * N = C * N ^ (d - rem) := by
      have hexp : d - (rem + 1) + 1 = d - rem := by omega
      rw [mul_assoc, ← pow_succ, hexp]
    have h3 := ih (by omega)
    have hdif :
        (if h : r.val + 1 < d then (Sum.inl (Ctrl.powOuter ⟨r.val + 1, h⟩) : Ctrl d ⊕ tm.Λ)
          else Sum.inl Ctrl.copyCap) =
        (if h : d - rem < d then Sum.inl (Ctrl.powOuter ⟨d - rem, h⟩) else Sum.inl Ctrl.copyCap) := by
      by_cases hc : d - rem < d
      · have hc' : r.val + 1 < d := by omega
        rw [dif_pos hc', dif_pos hc]
        congr 2; ext; exact hnext_val
      · have hc' : ¬ r.val + 1 < d := by omega
        rw [dif_neg hc', dif_neg hc]
    rw [hdif] at h2
    rw [hpow_eq] at h1 h2
    have hcomb := rIn_trans h1 (rIn_trans h2 h3)
    have hle1 : C * N ^ (d - (rem + 1)) ≤ C * N ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN (by omega))
    have hle2 : C * N ^ (d - rem) ≤ C * N ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN (by omega))
    have hstage : C * N ^ (d - (rem + 1)) * (2 * N + 3) + 1 + (C * N ^ (d - rem) + 1) ≤
        C * N ^ d * (3 * N + 3) + 2 := by
      have ha : C * N ^ (d - (rem + 1)) * (2 * N + 3) ≤ C * N ^ d * (2 * N + 3) :=
        Nat.mul_le_mul_right _ hle1
      have hb : C * N ^ d ≤ C * N ^ d * N := Nat.le_mul_of_pos_right _ hN
      nlinarith
    exact rIn_mono hcomb (by
      calc _ ≤ (C * N ^ d * (3 * N + 3) + 2) + rem * (C * N ^ d * (3 * N + 3) + 2) := by omega
        _ = (rem + 1) * (C * N ^ d * (3 * N + 3) + 2) := by ring)

private lemma run_copyCap (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i : List Bool) :
    ∀ (m a : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .copyCap)) v
            (emptyTMStk tm)
            (mkAux x [] n [] i [] (List.replicate m true) (List.replicate a true)
              (List.replicate a true) [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapInit)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] [] (List.replicate (m + a) true)
            (List.replicate (m + a) true) [] [])) := by
  intro m
  induction m with
  | zero =>
    intro a
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .copyCap))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] n [] i [] [] (List.replicate a true) (List.replicate a true) [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .copyCap)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (m + 1) true) (List.replicate a true)
            (List.replicate a true) [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .copyCap)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate m true) (List.replicate (a + 1) true)
            (List.replicate (a + 1) true) [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .copyCap))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] n [] i [] (true :: List.replicate m true) (List.replicate a true)
            (List.replicate a true) [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    rw [ha] at h1
    exact rIn_mono h1 (by omega)

private lemma run_restoreCapInit (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i rem : List Bool) :
    ∀ (m a : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapInit)) v
            (emptyTMStk tm)
            (mkAux x [] n [] i [] (List.replicate a true) (List.replicate m true) rem [] []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (m + a) true) [] rem [] [])) := by
  intro m
  induction m with
  | zero =>
    intro a
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreCapInit))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] n [] i [] (List.replicate a true) [] rem [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapInit)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (List.replicate (m + 1) true) rem [] [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapInit)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (a + 1) true) (List.replicate m true) rem [] [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreCapInit))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (true :: List.replicate m true) rem [] []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    rw [ha] at h1
    exact rIn_mono h1 (by omega)

/- ### 9. Loop body and cleanup helpers -/

private lemma run_loadH (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i cap rem : List Bool) :
    ∀ (h ht acc : List Bool),
      ∃ k ≤ h.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadH)) v
            (singleTMStk tm (acc.map e₀.symm))
            (mkAux x [] n [] i [] cap [] rem h ht))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreH)) v
          (singleTMStk tm ((h.reverse ++ acc).map e₀.symm))
          (mkAux x [] n [] i [] cap [] rem [] (h.reverse ++ ht))) := by
  intro h
  induction h with
  | nil =>
    intro ht acc
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loadH))
      (v, none, none) (mkStk tm (singleTMStk tm (acc.map e₀.symm))
        (mkAux x [] n [] i [] cap [] rem [] ht))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro ht acc
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadH)) v
          (singleTMStk tm (acc.map e₀.symm))
          (mkAux x [] n [] i [] cap [] rem (b :: t) ht)) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadH)) v
          (singleTMStk tm ((b :: acc).map e₀.symm))
          (mkAux x [] n [] i [] cap [] rem t (b :: ht))) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loadH))
        (v, none, none) (mkStk tm (singleTMStk tm (acc.map e₀.symm))
          (mkAux x [] n [] i [] cap [] rem (b :: t) ht))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inl, mkStk_upd_inr,
        singleTMStk, Function.update_self, Function.update_idem]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₀ <;> simp [mkCfg, mkStk, singleTMStk, emptyTMStk, hk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: ht) (b :: acc))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_restoreH (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i cap rem : List Bool) (k0 : List (tm.Γ tm.k₀)) :
    ∀ (ht h : List Bool),
      ∃ k ≤ ht.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreH)) v
            (singleTMStk tm k0)
            (mkAux x [] n [] i [] cap [] rem h ht))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadX)) v
          (singleTMStk tm k0)
          (mkAux x [] n [] i [] cap [] rem (ht.reverse ++ h) [])) := by
  intro ht
  induction ht with
  | nil =>
    intro h
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreH))
      (v, none, none) (mkStk tm (singleTMStk tm k0)
        (mkAux x [] n [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro h
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreH)) v
          (singleTMStk tm k0)
          (mkAux x [] n [] i [] cap [] rem h (b :: t))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreH)) v
          (singleTMStk tm k0)
          (mkAux x [] n [] i [] cap [] rem (b :: h) t)) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreH))
        (v, none, none) (mkStk tm (singleTMStk tm k0)
          (mkAux x [] n [] i [] cap [] rem h (b :: t)))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: h))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_loadX (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (n i cap rem h : List Bool) :
    ∀ (x xt acc : List Bool),
      ∃ k ≤ x.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadX)) v
            (singleTMStk tm (acc.map e₀.symm))
            (mkAux x xt n [] i [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreX)) v
          (singleTMStk tm ((x.reverse ++ acc).map e₀.symm))
          (mkAux [] (x.reverse ++ xt) n [] i [] cap [] rem h [])) := by
  intro x
  induction x with
  | nil =>
    intro xt acc
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loadX))
      (v, none, none) (mkStk tm (singleTMStk tm (acc.map e₀.symm))
        (mkAux [] xt n [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro xt acc
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadX)) v
          (singleTMStk tm (acc.map e₀.symm))
          (mkAux (b :: t) xt n [] i [] cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadX)) v
          (singleTMStk tm ((b :: acc).map e₀.symm))
          (mkAux t (b :: xt) n [] i [] cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loadX))
        (v, none, none) (mkStk tm (singleTMStk tm (acc.map e₀.symm))
          (mkAux (b :: t) xt n [] i [] cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inl, mkStk_upd_inr,
        singleTMStk, Function.update_self, Function.update_idem]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₀ <;> simp [mkCfg, mkStk, singleTMStk, emptyTMStk, hk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: xt) (b :: acc))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_restoreX (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (n i cap rem h : List Bool) (k0 : List (tm.Γ tm.k₀)) :
    ∀ (xt x : List Bool),
      ∃ k ≤ xt.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreX)) v
            (singleTMStk tm k0)
            (mkAux x xt n [] i [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inr tm.main)) tm.initialState
          (singleTMStk tm k0)
          (mkAux (xt.reverse ++ x) [] n [] i [] cap [] rem h [])) := by
  intro xt
  induction xt with
  | nil =>
    intro x
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreX))
      (v, none, none) (mkStk tm (singleTMStk tm k0)
        (mkAux x [] n [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro x
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreX)) v
          (singleTMStk tm k0)
          (mkAux x (b :: t) n [] i [] cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreX)) v
          (singleTMStk tm k0)
          (mkAux (b :: x) t n [] i [] cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreX))
        (v, none, none) (mkStk tm (singleTMStk tm k0)
          (mkAux x (b :: t) n [] i [] cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: x))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_decRestore (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) (x n cap rem h : List Bool) :
    ∀ (it i : List Bool),
      ∃ k ≤ it.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
            (mkAux x [] n [] i it cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v S
          (mkAux x [] n [] (it.reverse ++ i) [] cap [] rem h [])) := by
  intro it
  induction it with
  | nil =>
    intro i
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decRestore))
      (v, none, none) (mkStk tm S (mkAux x [] n [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    intro i
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
          (mkAux x [] n [] i (b :: t) cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
          (mkAux x [] n [] (b :: i) t cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decRestore))
        (v, none, none) (mkStk tm S (mkAux x [] n [] i (b :: t) cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, Option.getD_some, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h1 := rIn_trans (rIn_single hstep) (ih (b :: i))
    simpa [List.reverse_cons, List.append_assoc] using rIn_mono h1 (by omega)

private lemma run_decFull (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) (x n cap rem h : List Bool) :
    ∀ (i it : List Bool),
      ∃ k ≤ 2 * i.length + it.length + 2,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
            (mkAux x [] n [] i it cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v S
          (mkAux x [] n [] (it.reverse ++ decBits i) [] cap [] rem h [])) := by
  intro i
  induction i with
  | nil =>
    intro it
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
          (mkAux x [] n [] [] it cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
          (mkAux x [] n [] [] it cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decSeek))
        (v, none, none) (mkStk tm S (mkAux x [] n [] [] it cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, beq_iff_eq,
        reduceCtorEq, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h2 := run_decRestore tm e₀ e₁ C d v S x n cap rem h it []
    simpa [decBits] using rIn_mono (rIn_trans (rIn_single hstep) h2) (by omega)
  | cons a t ih =>
    intro it
    cases a with
    | false =>
      have hstep : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
            (mkAux x [] n [] (false :: t) it cap [] rem h [])) =
          some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
            (mkAux x [] n [] t (true :: it) cap [] rem h [])) := by
        let _ := tm.kDecidableEq
        change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decSeek))
          (v, none, none) (mkStk tm S (mkAux x [] n [] (false :: t) it cap [] rem h []))) = _
        congr 1
        simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
          beq_self_eq_true, ↓reduceIte, mkStk_upd_inr]
        refine cfg_ext rfl rfl fun k => ?_
        cases k with
        | inl k' => simp [mkCfg, mkStk]
        | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
      have h2 := ih (true :: it)
      have h1 := rIn_trans (rIn_single hstep) h2
      simpa [decBits, List.reverse_cons, List.append_assoc] using
        rIn_mono h1 (by simp only [List.length_cons]; omega)
    | true =>
      cases t with
      | nil =>
        have hstep : (iterTM tm e₀ e₁ C d).step
            (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
              (mkAux x [] n [] [true] it cap [] rem h [])) =
            some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
              (mkAux x [] n [] [] it cap [] rem h [])) := by
          let _ := tm.kDecidableEq
          change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decSeek))
            (v, none, none) (mkStk tm S (mkAux x [] n [] [true] it cap [] rem h []))) = _
          congr 1
          simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
            beq_iff_eq, Option.some.injEq, Bool.true_eq_false, ↓reduceIte, beq_self_eq_true,
            mkStk_upd_inr, Function.update_self, List.head?_nil, Option.isSome_none,
            Bool.false_eq_true]
          refine cfg_ext rfl rfl fun k => ?_
          cases k with
          | inl k' => simp [mkCfg, mkStk]
          | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
        have h2 := run_decRestore tm e₀ e₁ C d v S x n cap rem h it []
        simpa [decBits] using rIn_mono (rIn_trans (rIn_single hstep) h2) (by omega)
      | cons b t' =>
        have hstep : (iterTM tm e₀ e₁ C d).step
            (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) v S
              (mkAux x [] n [] (true :: b :: t') it cap [] rem h [])) =
            some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decRestore)) v S
              (mkAux x [] n [] (false :: b :: t') it cap [] rem h [])) := by
          let _ := tm.kDecidableEq
          change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .decSeek))
            (v, none, none) (mkStk tm S (mkAux x [] n [] (true :: b :: t') it cap [] rem h []))) = _
          congr 1
          simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
            beq_iff_eq, Option.some.injEq, Bool.true_eq_false, ↓reduceIte, beq_self_eq_true,
            mkStk_upd_inr, Function.update_self, Option.isSome_some, Function.update_idem]
          refine cfg_ext rfl rfl fun k => ?_
          cases k with
          | inl k' => simp [mkCfg, mkStk]
          | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
        have h2 := run_decRestore tm e₀ e₁ C d v S x n cap rem h it (false :: b :: t')
        simpa [decBits] using rIn_mono (rIn_trans (rIn_single hstep) h2) (by omega)

private lemma run_drainOut (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i cap capt rem h : List Bool) :
    ∀ (bs : List Bool),
      ∃ k ≤ bs.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .drainOut)) v
            (outTMStk tm (bs.map e₁.symm))
            (mkAux x [] n [] i [] cap capt rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapLoop)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] cap capt rem h [])) := by
  intro bs
  induction bs with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .drainOut))
      (v, none, none) (mkStk tm (outTMStk tm [])
        (mkAux x [] n [] i [] cap capt rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, outTMStk, Function.update_self, List.head?_nil,
      List.tail_nil, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      mkStk_upd_inl, Function.update_idem]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' =>
      by_cases hk : k' = tm.k₁
      · subst hk; simp [mkCfg, mkStk, emptyTMStk]
      · simp [mkCfg, mkStk, emptyTMStk, hk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .drainOut)) v
          (outTMStk tm ((b :: t).map e₁.symm))
          (mkAux x [] n [] i [] cap capt rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .drainOut)) v
          (outTMStk tm (t.map e₁.symm))
          (mkAux x [] n [] i [] cap capt rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .drainOut))
        (v, none, none) (mkStk tm (outTMStk tm ((b :: t).map e₁.symm))
          (mkAux x [] n [] i [] cap capt rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, outTMStk, Function.update_self, List.map_cons,
        List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some,
        ↓reduceIte, mkStk_upd_inl, Function.update_idem]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₁ <;> simp [mkCfg, mkStk, outTMStk, emptyTMStk, hk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_restoreCapLoop (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i rem h : List Bool) :
    ∀ (m a : ℕ),
      ∃ k ≤ m + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapLoop)) v
            (emptyTMStk tm)
            (mkAux x [] n [] i [] (List.replicate a true) (List.replicate m true) rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (m + a) true) [] rem h [])) := by
  intro m
  induction m with
  | zero =>
    intro a
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreCapLoop))
      (v, none, none) (mkStk tm (emptyTMStk tm)
        (mkAux x [] n [] i [] (List.replicate a true) [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | succ m ih =>
    intro a
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapLoop)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (List.replicate (m + 1) true) rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapLoop)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (a + 1) true) (List.replicate m true) rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .restoreCapLoop))
        (v, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate a true) (true :: List.replicate m true) rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
    have h1 := rIn_trans (rIn_single hstep) (ih (a + 1))
    have ha : m + (a + 1) = m + 1 + a := by omega
    rw [ha] at h1
    exact rIn_mono h1 (by omega)

private lemma run_appendAndRestore (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (v : tm.σ) (x n i rem : List Bool) :
    ∀ (m a : ℕ) (y h : List Bool),
      ∃ k ≤ 3 * y.length + m + a + 4,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v
            (outTMStk tm ((bitEncode y).map e₁.symm))
            (mkAux x [] n [] i [] (List.replicate m true) (List.replicate a true) rem
              (bitEncode h).reverse []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) v
          (emptyTMStk tm)
          (mkAux x [] n [] i [] (List.replicate (m + a) true) [] rem
            (bitEncode (h ++ y.take m)).reverse [])) := by
  intro m
  induction m with
  | zero =>
    intro a y h
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v
          (outTMStk tm ((bitEncode y).map e₁.symm))
          (mkAux x [] n [] i [] [] (List.replicate a true) rem (bitEncode h).reverse [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .drainOut)) v
          (outTMStk tm ((bitEncode y).map e₁.symm))
          (mkAux x [] n [] i [] [] (List.replicate a true) rem (bitEncode h).reverse [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .appendChunk))
        (v, none, none) (mkStk tm (outTMStk tm ((bitEncode y).map e₁.symm))
          (mkAux x [] n [] i [] [] (List.replicate a true) rem (bitEncode h).reverse []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h2 := run_drainOut tm e₀ e₁ C d v x n i [] (List.replicate a true) rem
      (bitEncode h).reverse (bitEncode y)
    have h3 := run_restoreCapLoop tm e₀ e₁ C d v x n i rem (bitEncode h).reverse a 0
    simp only [Nat.add_zero] at h3
    have hcomb := rIn_trans (rIn_single hstep) (rIn_trans h2 h3)
    have hlen : (bitEncode y).length = 3 * y.length := bitEncode_list_len y
    simpa [List.take_zero, List.append_nil] using rIn_mono hcomb (by omega)
  | succ m ih =>
    intro a y h
    cases y with
    | nil =>
      have hstep : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v
            (outTMStk tm [])
            (mkAux x [] n [] i [] (List.replicate (m + 1) true) (List.replicate a true) rem
              (bitEncode h).reverse [])) =
          some (mkCfg tm e₀ e₁ C d (some (Sum.inl .restoreCapLoop)) v
            (emptyTMStk tm)
            (mkAux x [] n [] i [] (List.replicate m true) (List.replicate (a + 1) true) rem
              (bitEncode h).reverse [])) := by
        let _ := tm.kDecidableEq
        change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .appendChunk))
          (v, none, none) (mkStk tm (outTMStk tm [])
            (mkAux x [] n [] i [] (true :: List.replicate m true) (List.replicate a true) rem
              (bitEncode h).reverse []))) = _
        congr 1
        simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
          Option.isSome_some, ↓reduceIte, mkStk_upd_inr, mkStk_upd_inl, outTMStk,
          Function.update_self, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
          Bool.false_eq_true, Function.update_idem]
        refine cfg_ext rfl rfl fun k => ?_
        cases k with
        | inl k' =>
          by_cases hk : k' = tm.k₁
          · subst hk; simp [mkCfg, mkStk, emptyTMStk]
          · simp [mkCfg, mkStk, emptyTMStk, hk]
        | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ]
      have h2 := run_restoreCapLoop tm e₀ e₁ C d v x n i rem (bitEncode h).reverse (a + 1) m
      have hcomb := rIn_trans (rIn_single hstep) h2
      have ha : a + 1 + m = m + 1 + a := by omega
      rw [ha] at hcomb
      simpa [bitEncode_list_nil, List.take_nil, List.append_nil] using rIn_mono hcomb (by omega)
    | cons b t =>
      have hstep : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v
            (outTMStk tm ((bitEncode (b :: t)).map e₁.symm))
            (mkAux x [] n [] i [] (List.replicate (m + 1) true) (List.replicate a true) rem
              (bitEncode h).reverse [])) =
          some (mkCfg tm e₀ e₁ C d (some (Sum.inl .appendChunk)) v
            (outTMStk tm ((bitEncode t).map e₁.symm))
            (mkAux x [] n [] i [] (List.replicate m true) (List.replicate (a + 1) true) rem
              (bitEncode (h ++ [b])).reverse [])) := by
        let _ := tm.kDecidableEq
        change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .appendChunk))
          (v, none, none) (mkStk tm (outTMStk tm ((true :: b :: false :: bitEncode t).map e₁.symm))
            (mkAux x [] n [] i [] (true :: List.replicate m true) (List.replicate a true) rem
              (bitEncode h).reverse []))) = _
        congr 1
        simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
          Option.isSome_some, ↓reduceIte, mkStk_upd_inr, mkStk_upd_inl, outTMStk,
          Function.update_self, List.map_cons, Option.map_some, Equiv.apply_symm_apply,
          Option.getD_some, Function.update_idem]
        refine cfg_ext rfl rfl fun k => ?_
        cases k with
        | inl k' =>
          by_cases hk : k' = tm.k₁ <;> simp [mkCfg, mkStk, outTMStk, emptyTMStk, hk]
        | inr a' =>
          cases a' <;> simp [mkCfg, mkStk, mkAux, List.replicate_succ, bitEncode_list_append,
            bitEncode_list_cons, bitEncode_list_nil]
      have h2 := ih (a + 1) t (h ++ [b])
      have hcomb := rIn_trans (rIn_single hstep) h2
      have ha : m + (a + 1) = m + 1 + a := by omega
      have htake : h ++ [b] ++ t.take m = h ++ (b :: t).take (m + 1) := by
        simp [List.take_succ_cons, List.append_assoc]
      rw [ha, htake] at hcomb
      exact rIn_mono hcomb (by simp; omega)

/- ### 10. Cleanup chain (`clearX` → `clearH` → halt) -/

private lemma run_clearX (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (S : ∀ k : tm.K, List (tm.Γ k)) (n i cap rem h : List Bool) :
    ∀ (x : List Bool),
      ∃ k ≤ x.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState S
            (mkAux x [] n [] i [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearN)) tm.initialState S
          (mkAux [] [] n [] i [] cap [] rem h [])) := by
  intro x
  induction x with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearX))
      (tm.initialState, none, none) (mkStk tm S (mkAux [] [] n [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState S
          (mkAux (b :: t) [] n [] i [] cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState S
          (mkAux t [] n [] i [] cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearX))
        (tm.initialState, none, none) (mkStk tm S (mkAux (b :: t) [] n [] i [] cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearN (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (S : ∀ k : tm.K, List (tm.Γ k)) (i cap rem h : List Bool) :
    ∀ (n : List Bool),
      ∃ k ≤ n.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearN)) tm.initialState S
            (mkAux [] [] n [] i [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearI)) tm.initialState S
          (mkAux [] [] [] [] i [] cap [] rem h [])) := by
  intro n
  induction n with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearN))
      (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] i [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearN)) tm.initialState S
          (mkAux [] [] (b :: t) [] i [] cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearN)) tm.initialState S
          (mkAux [] [] t [] i [] cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearN))
        (tm.initialState, none, none) (mkStk tm S (mkAux [] [] (b :: t) [] i [] cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearI (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (S : ∀ k : tm.K, List (tm.Γ k)) (cap rem h : List Bool) :
    ∀ (i : List Bool),
      ∃ k ≤ i.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearI)) tm.initialState S
            (mkAux [] [] [] [] i [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearCap)) tm.initialState S
          (mkAux [] [] [] [] [] [] cap [] rem h [])) := by
  intro i
  induction i with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearI))
      (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] [] [] cap [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearI)) tm.initialState S
          (mkAux [] [] [] [] (b :: t) [] cap [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearI)) tm.initialState S
          (mkAux [] [] [] [] t [] cap [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearI))
        (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] (b :: t) [] cap [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearCap (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (S : ∀ k : tm.K, List (tm.Γ k)) (rem h : List Bool) :
    ∀ (cap : List Bool),
      ∃ k ≤ cap.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearCap)) tm.initialState S
            (mkAux [] [] [] [] [] [] cap [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearRem)) tm.initialState S
          (mkAux [] [] [] [] [] [] [] [] rem h [])) := by
  intro cap
  induction cap with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearCap))
      (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] [] [] [] [] rem h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearCap)) tm.initialState S
          (mkAux [] [] [] [] [] [] (b :: t) [] rem h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearCap)) tm.initialState S
          (mkAux [] [] [] [] [] [] t [] rem h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearCap))
        (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] [] [] (b :: t) [] rem h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearRem (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (S : ∀ k : tm.K, List (tm.Γ k)) (h : List Bool) :
    ∀ (rem : List Bool),
      ∃ k ≤ rem.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearRem)) tm.initialState S
            (mkAux [] [] [] [] [] [] [] [] rem h []))) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearH)) tm.initialState S
          (mkAux [] [] [] [] [] [] [] [] [] h [])) := by
  intro rem
  induction rem with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearRem))
      (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] [] [] [] [] [] h []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' => simp [mkCfg, mkStk]
    | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearRem)) tm.initialState S
          (mkAux [] [] [] [] [] [] [] [] (b :: t) h [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearRem)) tm.initialState S
          (mkAux [] [] [] [] [] [] [] [] t h [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearRem))
        (tm.initialState, none, none) (mkStk tm S (mkAux [] [] [] [] [] [] [] [] (b :: t) h []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearH (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (out : List (tm.Γ tm.k₁)) :
    ∀ (h : List Bool),
      ∃ k ≤ h.length + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearH)) tm.initialState
            (outTMStk tm out) (mkAux [] [] [] [] [] [] [] [] [] h []))) =
        some (Turing.haltList (iterTM tm e₀ e₁ C d) out) := by
  intro h
  induction h with
  | nil =>
    refine rIn_single ?_
    let _ := tm.kDecidableEq
    change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearH))
      (tm.initialState, none, none) (mkStk tm (outTMStk tm out)
        (mkAux [] [] [] [] [] [] [] [] [] [] []))) = _
    congr 1
    simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr]
    refine cfg_ext rfl rfl fun k => ?_
    cases k with
    | inl k' =>
      by_cases hk : k' = tm.k₁
      · subst hk; simp [mkCfg, mkStk, outTMStk, Turing.haltList]
      · have hne : (Sum.inl k' : tm.K ⊕ AuxK) ≠ Sum.inl tm.k₁ := fun h => hk (Sum.inl.inj h)
        simp [mkCfg, mkStk, outTMStk, emptyTMStk, Turing.haltList, hk, hne]
    | inr a' =>
      have hne : (Sum.inr a' : tm.K ⊕ AuxK) ≠ Sum.inl tm.k₁ := Sum.inr_ne_inl
      cases a' <;> simp [mkCfg, mkStk, mkAux, Turing.haltList, hne]
  | cons b t ih =>
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearH)) tm.initialState
          (outTMStk tm out) (mkAux [] [] [] [] [] [] [] [] [] (b :: t) [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearH)) tm.initialState
          (outTMStk tm out) (mkAux [] [] [] [] [] [] [] [] [] t [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .clearH))
        (tm.initialState, none, none) (mkStk tm (outTMStk tm out)
          (mkAux [] [] [] [] [] [] [] [] [] (b :: t) []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    exact rIn_mono (rIn_trans (rIn_single hstep) ih) (by simp; omega)

private lemma run_clearAll (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (out : List (tm.Γ tm.k₁)) (x n i cap rem h : List Bool) :
    ∃ k ≤ x.length + n.length + i.length + cap.length + rem.length + h.length + 6,
      (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
        (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState
          (outTMStk tm out) (mkAux x [] n [] i [] cap [] rem h []))) =
      some (Turing.haltList (iterTM tm e₀ e₁ C d) out) := by
  have h1 := run_clearX tm e₀ e₁ C d (outTMStk tm out) n i cap rem h x
  have h2 := run_clearN tm e₀ e₁ C d (outTMStk tm out) i cap rem h n
  have h3 := run_clearI tm e₀ e₁ C d (outTMStk tm out) cap rem h i
  have h4 := run_clearCap tm e₀ e₁ C d (outTMStk tm out) rem h cap
  have h5 := run_clearRem tm e₀ e₁ C d (outTMStk tm out) h rem
  have h6 := run_clearH tm e₀ e₁ C d out h
  exact rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_trans h3 (rIn_trans h4 (rIn_trans h5 h6)))))
    (by omega)

/- ### 11. Main loop induction -/

private lemma run_loop (F : List Bool × List Bool → List Bool)
    (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (time : Polynomial ℕ)
    (hF : ∀ q : List Bool × List Bool,
      TM2OutputsInTime tm ((bitEncode q).map e₀.symm) (some ((bitEncode (F q)).map e₁.symm))
        (time.eval (bitEncode q).length))
    (x : List Bool) (L M : ℕ)
    (hxL : (delimit (bitEncode x)).length ≤ L)
    (hNL : 3 * x.length + 1 ≤ L) :
    let B := L + 3 * M * M
    let stepB := 1 + (6 * M * M + 2) + (2 * L + 2) + time.eval B + 1 +
      (2 * L + 2) + (B + time.eval B * tmPushBound tm + M + 4)
    let clearB := L + L + L + M + M + 3 * M * M + 6
    ∀ (fuel i : ℕ) (hist : List Bool),
      fuel ≤ M →
      (encodeNat i).length ≤ L →
      hist.length + fuel * M ≤ M * M →
      ∃ k ≤ fuel * stepB + clearB + 1,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) tm.initialState
            (emptyTMStk tm)
            (mkAux (delimit (bitEncode x)).reverse []
              (List.replicate (3 * x.length + 1) true) []
              (encodeNat i) [] (List.replicate M true) []
              (List.replicate fuel true) (bitEncode hist).reverse []))) =
        some (Turing.haltList (iterTM tm e₀ e₁ C d)
          ((bitEncode (iterLoop F x M fuel i hist)).map e₁.symm)) := by
  intro B stepB clearB fuel
  induction fuel with
  | zero =>
    intro i hist hfuelM hiL hhistM
    have hstep : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) tm.initialState
          (emptyTMStk tm)
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) [] [] (bitEncode hist).reverse [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState
          (outTMStk tm [])
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) [] [] (bitEncode hist).reverse [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loopCheck))
        (tm.initialState, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) [] [] (bitEncode hist).reverse []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, mkStk_upd_inr, outTMStk_nil]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have hclr := run_clearAll tm e₀ e₁ C d [] (delimit (bitEncode x)).reverse
      (List.replicate (3 * x.length + 1) true) (encodeNat i) (List.replicate M true) []
      (bitEncode hist).reverse
    have hcomb := rIn_trans (rIn_single hstep) hclr
    have hlen_h : (bitEncode hist).reverse.length ≤ 3 * M * M := by
      rw [List.length_reverse, bitEncode_list_len]
      simp only [Nat.zero_mul, Nat.add_zero] at hhistM
      nlinarith
    simp only [iterLoop, bitEncode_list_nil, List.map_nil]
    refine rIn_mono hcomb ?_
    simp only [List.length_reverse, List.length_replicate, List.length_nil] at hclr ⊢
    rw [List.length_reverse] at hlen_h
    dsimp only [clearB]
    nlinarith
  | succ fuel ih =>
    intro i hist hfuelM hiL hhistM
    have hhist_le : hist.length ≤ M * M := by nlinarith
    have hlen_bh : (bitEncode hist).length ≤ 3 * M * M := by
      rw [bitEncode_list_len]; nlinarith
    have h1 : (iterTM tm e₀ e₁ C d).step
        (mkCfg tm e₀ e₁ C d (some (Sum.inl .loopCheck)) tm.initialState
          (emptyTMStk tm)
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) []
            (List.replicate (fuel + 1) true) (bitEncode hist).reverse [])) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .loadH)) tm.initialState
          (singleTMStk tm [])
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) []
            (List.replicate fuel true) (bitEncode hist).reverse [])) := by
      let _ := tm.kDecidableEq
      change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .loopCheck))
        (tm.initialState, none, none) (mkStk tm (emptyTMStk tm)
          (mkAux (delimit (bitEncode x)).reverse []
            (List.replicate (3 * x.length + 1) true) []
            (encodeNat i) [] (List.replicate M true) []
            (true :: List.replicate fuel true) (bitEncode hist).reverse []))) = _
      congr 1
      simp only [iterTM, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons,
        Option.isSome_some, ↓reduceIte, mkStk_upd_inr, singleTMStk_nil]
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' => simp [mkCfg, mkStk]
      | inr a' => cases a' <;> simp [mkCfg, mkStk, mkAux]
    have h2 := run_loadH tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
      (List.replicate (3 * x.length + 1) true) (encodeNat i) (List.replicate M true)
      (List.replicate fuel true) (bitEncode hist).reverse [] []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
    have h3 := run_restoreH tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
      (List.replicate (3 * x.length + 1) true) (encodeNat i) (List.replicate M true)
      (List.replicate fuel true) ((bitEncode hist).map e₀.symm) (bitEncode hist) []
    simp only [List.append_nil] at h3
    have h4 := run_loadX tm e₀ e₁ C d tm.initialState (List.replicate (3 * x.length + 1) true)
      (encodeNat i) (List.replicate M true) (List.replicate fuel true) (bitEncode hist).reverse
      (delimit (bitEncode x)).reverse [] (bitEncode hist)
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
    have h5 := run_restoreX tm e₀ e₁ C d tm.initialState (List.replicate (3 * x.length + 1) true)
      (encodeNat i) (List.replicate M true) (List.replicate fuel true) (bitEncode hist).reverse
      ((delimit (bitEncode x) ++ bitEncode hist).map e₀.symm) (delimit (bitEncode x)) []
    simp only [List.append_nil] at h5
    -- Embedded run of `tm` on `(x, hist)`
    let inp : List Bool × List Bool := (x, hist)
    let out : List Bool := F inp
    have htm_in : TM2OutputsInTime tm ((bitEncode inp).map e₀.symm)
        (some ((bitEncode out).map e₁.symm)) (time.eval (bitEncode inp).length) := hF inp
    have hinp_len : (bitEncode inp).length ≤ B := by
      change (delimit (bitEncode x) ++ bitEncode hist).length ≤ L + 3 * M * M
      rw [List.length_append]
      omega
    have htm_steps_le : htm_in.1.steps ≤ time.eval B :=
      htm_in.2.trans (eval_mono time hinp_len)
    have hout_len : (bitEncode out).length ≤ B + time.eval B * tmPushBound tm := by
      have ho := tm_output_len_le tm ((bitEncode inp).map e₀.symm)
        ((bitEncode out).map e₁.symm) (time.eval (bitEncode inp).length) htm_in
      simp only [List.length_map] at ho
      have hmt : time.eval (bitEncode inp).length * tmPushBound tm ≤
          time.eval B * tmPushBound tm := Nat.mul_le_mul_right _ (eval_mono time hinp_len)
      omega
    let auxMid := mkAux (delimit (bitEncode x)).reverse []
      (List.replicate (3 * x.length + 1) true) []
      (encodeNat i) [] (List.replicate M true) []
      (List.replicate fuel true) (bitEncode hist).reverse []
    have h6_raw := run_tm_embedded tm e₀ e₁ C d auxMid htm_in.1.steps
      (Turing.initList tm ((bitEncode inp).map e₀.symm))
      (Turing.haltList tm ((bitEncode out).map e₁.symm))
      (by simp [Turing.initList]) htm_in.1.evals_in_steps (by simp [Turing.haltList])
    have hinit_eq : mkCfg tm e₀ e₁ C d ((Turing.initList tm ((bitEncode inp).map e₀.symm)).l.map Sum.inr)
        (Turing.initList tm ((bitEncode inp).map e₀.symm)).var
        (Turing.initList tm ((bitEncode inp).map e₀.symm)).stk auxMid =
        mkCfg tm e₀ e₁ C d (some (Sum.inr tm.main)) tm.initialState
          (singleTMStk tm ((delimit (bitEncode x) ++ bitEncode hist).map e₀.symm)) auxMid := by
      let _ := tm.kDecidableEq
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₀
        · subst hk; simp [mkCfg, mkStk, Turing.initList, singleTMStk, bitEncode_pair_list, inp]
        · simp [mkCfg, mkStk, Turing.initList, singleTMStk, emptyTMStk, hk]
      | inr a' => rfl
    have hhalt_eq : mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM))
        (Turing.haltList tm ((bitEncode out).map e₁.symm)).var
        (Turing.haltList tm ((bitEncode out).map e₁.symm)).stk auxMid =
        mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM)) tm.initialState
          (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid := by
      let _ := tm.kDecidableEq
      refine cfg_ext rfl rfl fun k => ?_
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₁
        · subst hk; simp [mkCfg, mkStk, Turing.haltList, outTMStk]
        · simp [mkCfg, mkStk, Turing.haltList, outTMStk, emptyTMStk, hk]
      | inr a' => rfl
    rw [hinit_eq, hhalt_eq] at h6_raw
    have h6 : ∃ k ≤ time.eval B,
        (flip bind (iterTM tm e₀ e₁ C d).step)^[k]
          (some (mkCfg tm e₀ e₁ C d (some (Sum.inr tm.main)) tm.initialState
            (singleTMStk tm ((delimit (bitEncode x) ++ bitEncode hist).map e₀.symm)) auxMid)) =
        some (mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM)) tm.initialState
          (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid) :=
      ⟨htm_in.1.steps, htm_steps_le, h6_raw⟩
    have hpre := rIn_trans (rIn_single h1)
      (rIn_trans h2 (rIn_trans h3 (rIn_trans h4 (rIn_trans h5 h6))))
    -- Case split on `i = 0` vs `i = i' + 1`
    cases i with
    | zero =>
      have h7 : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM)) tm.initialState
            (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid) =
          some (mkCfg tm e₀ e₁ C d (some (Sum.inl .clearX)) tm.initialState
            (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid) := rfl
      have hclr := run_clearAll tm e₀ e₁ C d ((bitEncode out).map e₁.symm)
        (delimit (bitEncode x)).reverse (List.replicate (3 * x.length + 1) true)
        [] (List.replicate M true) (List.replicate fuel true) (bitEncode hist).reverse
      simp only [List.length_reverse, List.length_replicate, List.length_nil] at hclr
      simp only [encodeNat_zero] at h7 hpre
      have hcomb := rIn_trans hpre (rIn_trans (rIn_single h7) hclr)
      simp only [iterLoop]
      refine rIn_mono hcomb ?_
      have hstep1 : stepB ≤ (fuel + 1) * stepB := Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
      have hpre_step :
          1 + ((bitEncode hist).length + 1) + ((bitEncode hist).length + 1) +
            ((delimit (bitEncode x)).length + 1) + ((delimit (bitEncode x)).length + 1) +
            time.eval B + 1 ≤ stepB := by
        dsimp only [stepB]; nlinarith
      have hclr_le :
          (delimit (bitEncode x)).length + (3 * x.length + 1) + 0 + M + fuel +
            (bitEncode hist).length + 6 ≤ clearB := by
        dsimp only [clearB]; nlinarith
      omega
    | succ i' =>
      have hne : encodeNat (i' + 1) ≠ [] := encodeNat_ne_nil (Nat.succ_pos i')
      have hsome : (encodeNat (i' + 1)).head?.isSome = true := by
        cases h' : encodeNat (i' + 1) with
        | nil => exact absurd h' hne
        | cons b t => rfl
      have h7 : (iterTM tm e₀ e₁ C d).step
          (mkCfg tm e₀ e₁ C d (some (Sum.inl .afterTM)) tm.initialState
            (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid) =
          some (mkCfg tm e₀ e₁ C d (some (Sum.inl .decSeek)) tm.initialState
            (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid) := by
        let _ := tm.kDecidableEq
        change some (TM2.stepAux ((iterTM tm e₀ e₁ C d).m (Sum.inl .afterTM))
          (tm.initialState, none, none) (mkStk tm (outTMStk tm ((bitEncode out).map e₁.symm)) auxMid)) = _
        congr 1
        simp only [iterTM, TM2.stepAux, mkStk, auxMid, mkAux, hsome, ↓reduceIte]
        refine cfg_ext rfl rfl fun k => ?_
        cases k <;> rfl
      have h8 := run_decFull tm e₀ e₁ C d tm.initialState
        (outTMStk tm ((bitEncode out).map e₁.symm))
        (delimit (bitEncode x)).reverse (List.replicate (3 * x.length + 1) true)
        (List.replicate M true) (List.replicate fuel true) (bitEncode hist).reverse
        (encodeNat (i' + 1)) []
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero,
        decBits_encodeNat_succ] at h8
      have h9 := run_appendAndRestore tm e₀ e₁ C d tm.initialState
        (delimit (bitEncode x)).reverse (List.replicate (3 * x.length + 1) true)
        (encodeNat i') (List.replicate fuel true) M 0 out hist
      simp only [Nat.add_zero] at h9
      have hi'L : (encodeNat i').length ≤ L := by
        rw [← decBits_encodeNat_succ]
        exact (decBits_length_le _).trans hiL
      have hhist' : (hist ++ out.take M).length + fuel * M ≤ M * M := by
        rw [List.length_append]
        have htk : (out.take M).length ≤ M := List.length_take_le M out
        nlinarith
      have hrec := ih i' (hist ++ out.take M) (by omega) hi'L hhist'
      have hcomb := rIn_trans hpre (rIn_trans (rIn_single h7) (rIn_trans h8 (rIn_trans h9 hrec)))
      have hout3 : 3 * out.length ≤ B + time.eval B * tmPushBound tm := by
        rw [← bitEncode_list_len]; exact hout_len
      simp only [iterLoop]
      refine rIn_mono hcomb ?_
      have hstep_le :
          1 + ((bitEncode hist).length + 1) + ((bitEncode hist).length + 1) +
            ((delimit (bitEncode x)).length + 1) + ((delimit (bitEncode x)).length + 1) +
            time.eval B + 1 + (2 * (encodeNat (i' + 1)).length + 2) +
            (3 * out.length + M + 4) ≤ stepB := by
        dsimp only [stepB]
        nlinarith
      calc _ ≤ stepB + (fuel * stepB + clearB + 1) := by omega
        _ = (fuel + 1) * stepB + clearB + 1 := by ring

/- ### 12. Main theorem -/

private lemma init_eq_initList (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (C d : ℕ) (x : List Bool) (i : ℕ) :
    mkCfg tm e₀ e₁ C d (some (Sum.inl .parseX)) tm.initialState
      (singleTMStk tm ((delimit (bitEncode x) ++ encodeNat i).map e₀.symm))
      (mkAux [] [] [] [] [] [] [] [] [] [] []) =
    Turing.initList (iterTM tm e₀ e₁ C d) ((bitEncode (x, i)).map e₀.symm) := by
  let _ := tm.kDecidableEq
  refine cfg_ext rfl rfl fun k => ?_
  cases k with
  | inl k' =>
    by_cases hk : k' = tm.k₀
    · subst hk
      change singleTMStk tm ((delimit (bitEncode x) ++ encodeNat i).map e₀.symm) tm.k₀ =
        (Turing.initList (iterTM tm e₀ e₁ C d) ((bitEncode (x, i)).map e₀.symm)).stk (Sum.inl tm.k₀)
      simp only [singleTMStk, Function.update_self, Turing.initList, dite_true]
      rfl
    · have hne : (Sum.inl k' : tm.K ⊕ AuxK) ≠ Sum.inl tm.k₀ := fun h => hk (Sum.inl.inj h)
      change singleTMStk tm ((delimit (bitEncode x) ++ encodeNat i).map e₀.symm) k' =
        (Turing.initList (iterTM tm e₀ e₁ C d) ((bitEncode (x, i)).map e₀.symm)).stk (Sum.inl k')
      simp only [singleTMStk, emptyTMStk, Function.update_of_ne hk, Turing.initList, dif_neg hne]
  | inr a' =>
    have hne : (Sum.inr a' : tm.K ⊕ AuxK) ≠ Sum.inl tm.k₀ := Sum.inr_ne_inl
    change mkAux [] [] [] [] [] [] [] [] [] [] [] a' =
      (Turing.initList (iterTM tm e₀ e₁ C d) ((bitEncode (x, i)).map e₀.symm)).stk (Sum.inr a')
    simp only [Turing.initList, dif_neg hne]
    cases a' <;> rfl

theorem main_proof : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1.H2 := by
  intro p q F s ⟨M⟩ hF
  let d : ℕ := max p.natDegree q.natDegree + 1
  let C : ℕ := p.eval 1 + q.eval 1 + 1
  have hMq : ∀ n, q.eval n ≤ C * (3 * n + 1) ^ d := fun n => by
    calc q.eval n ≤ q.eval 1 * (n + 1) ^ q.natDegree := poly_le_const_pow q n
      _ ≤ C * (3 * n + 1) ^ d := Nat.mul_le_mul (by dsimp only [C]; omega) (by
          calc (n + 1) ^ q.natDegree ≤ (3 * n + 1) ^ q.natDegree :=
                Nat.pow_le_pow_left (by omega) _
            _ ≤ (3 * n + 1) ^ d := Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega))
  have hMp : ∀ n, p.eval n ≤ C * (3 * n + 1) ^ d := fun n => by
    calc p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := poly_le_const_pow p n
      _ ≤ C * (3 * n + 1) ^ d := Nat.mul_le_mul (by dsimp only [C]; omega) (by
          calc (n + 1) ^ p.natDegree ≤ (3 * n + 1) ^ p.natDegree :=
                Nat.pow_le_pow_left (by omega) _
            _ ≤ (3 * n + 1) ^ d := Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega))
  refine ⟨iterFn F C d, ?_, fun n i hi => iterFn_spec p q F s hF C d hMq hMp n i hi⟩
  let tm := M.tm
  let e₀ := M.inputAlphabet
  let e₁ := M.outputAlphabet
  let time := M.time
  -- Construct a polynomial upper bound on total steps in terms of L = (bitEncode (x, i)).length
  let capPoly : Polynomial ℕ := Polynomial.C C * (Polynomial.X + Polynomial.C 1) ^ d
  let BPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 3 * capPoly * capPoly
  let timeBPoly : Polynomial ℕ := time.comp BPoly
  let stepPoly : Polynomial ℕ :=
    Polynomial.C 1 + (Polynomial.C 6 * capPoly * capPoly + Polynomial.C 2) +
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) + timeBPoly + Polynomial.C 1 +
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) +
    (BPoly + timeBPoly * Polynomial.C (tmPushBound tm) + capPoly + Polynomial.C 4)
  let clearPoly : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * capPoly +
    Polynomial.C 3 * capPoly * capPoly + Polynomial.C 6
  let prePoly : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 3 +
    Polynomial.C d * (capPoly * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C 2) +
    Polynomial.C 2 * capPoly + Polynomial.C 2
  let totalPoly : Polynomial ℕ := prePoly + capPoly * stepPoly + clearPoly + Polynomial.C 1
  refine ⟨{
    tm := iterTM tm e₀ e₁ C d
    inputAlphabet := e₀
    outputAlphabet := e₁
    time := totalPoly
    outputsFun := fun inp => ?_ }⟩
  rcases inp with ⟨x, i⟩
  let L := (bitEncode (x, i)).length
  have hL_eq : L = (delimit (bitEncode x)).length + (encodeNat i).length := by
    simp only [L, bitEncode_pair_nat, List.length_append]
  have hxL : (delimit (bitEncode x)).length ≤ L := by omega
  have hiL : (encodeNat i).length ≤ L := by omega
  have hbxL : (bitEncode x).length ≤ L := by
    rw [hL_eq, delimit_len]; omega
  have hNL : 3 * x.length + 1 ≤ L := by
    rw [hL_eq, delimit_len, bitEncode_list_len]; omega
  let N := 3 * x.length + 1
  let M_cap := C * N ^ d
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hM_le : M_cap ≤ capPoly.eval L := by
    simp only [capPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, M_cap]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  -- Phase 1: parseX, parseI, revI
  have hp1 := run_parseX tm e₀ e₁ C d tm.initialState (bitEncode x) (encodeNat i) [] []
  simp only [List.append_nil, bitEncode_list_len] at hp1
  have hp2 := run_parseI tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
    (List.replicate N true) (List.replicate C true) (encodeNat i) []
  simp only [List.append_nil] at hp2
  have hp3 := run_revI tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
    (List.replicate N true) (List.replicate C true) (encodeNat i).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
  -- Phase 2: powStages, copyCap, restoreCapInit
  have hp4 := run_powStages tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
    (encodeNat i) N hN1 d le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hp4
  have hp5 := run_copyCap tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
    (List.replicate N true) (encodeNat i) M_cap 0
  simp only [Nat.add_zero] at hp5
  have hp6 := run_restoreCapInit tm e₀ e₁ C d tm.initialState (delimit (bitEncode x)).reverse
    (List.replicate N true) (encodeNat i) (List.replicate M_cap true) M_cap 0
  simp only [Nat.add_zero] at hp6
  -- Phase 3: main loop
  have hF_tm : ∀ q' : List Bool × List Bool,
      TM2OutputsInTime tm ((bitEncode q').map e₀.symm)
        (some ((bitEncode (F q')).map e₁.symm)) (time.eval (bitEncode q').length) :=
    fun q' => M.outputsFun q'
  have hloop := run_loop F tm e₀ e₁ C d time hF_tm x L M_cap hxL hNL M_cap i [] le_rfl hiL
    (by simp)
  have hfull := rIn_trans hp1 (rIn_trans hp2 (rIn_trans hp3 (rIn_trans hp4
    (rIn_trans hp5 (rIn_trans hp6 hloop)))))
  rw [init_eq_initList tm e₀ e₁ C d x i] at hfull
  have hfull_bound : ∃ steps ≤ totalPoly.eval L,
      (flip bind (iterTM tm e₀ e₁ C d).step)^[steps]
        (some (Turing.initList (iterTM tm e₀ e₁ C d) ((bitEncode (x, i)).map e₀.symm))) =
      Option.map (Turing.haltList (iterTM tm e₀ e₁ C d))
        (some ((bitEncode (iterFn F C d (x, i))).map e₁.symm)) := by
    obtain ⟨steps, hsteps_le, heval⟩ := hfull
    have hB_le : L + 3 * M_cap * M_cap ≤ BPoly.eval L := by
      simp only [BPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hMM : M_cap * M_cap ≤ capPoly.eval L * capPoly.eval L :=
        Nat.mul_le_mul hM_le hM_le
      nlinarith
    have htB_le : time.eval (L + 3 * M_cap * M_cap) ≤ timeBPoly.eval L := by
      simp only [timeBPoly, Polynomial.eval_comp]
      exact eval_mono time hB_le
    have hMM_le : M_cap * M_cap ≤ capPoly.eval L * capPoly.eval L := Nat.mul_le_mul hM_le hM_le
    have hstepB_le :
        1 + (6 * M_cap * M_cap + 2) + (2 * L + 2) + time.eval (L + 3 * M_cap * M_cap) + 1 +
          (2 * L + 2) + (L + 3 * M_cap * M_cap +
            time.eval (L + 3 * M_cap * M_cap) * tmPushBound tm + M_cap + 4) ≤
        stepPoly.eval L := by
      simp only [stepPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hmt : time.eval (L + 3 * M_cap * M_cap) * tmPushBound tm ≤
          timeBPoly.eval L * tmPushBound tm := Nat.mul_le_mul_right _ htB_le
      nlinarith
    have hloop_le :
        M_cap * (1 + (6 * M_cap * M_cap + 2) + (2 * L + 2) + time.eval (L + 3 * M_cap * M_cap) +
          1 + (2 * L + 2) + (L + 3 * M_cap * M_cap +
            time.eval (L + 3 * M_cap * M_cap) * tmPushBound tm + M_cap + 4)) ≤
        capPoly.eval L * stepPoly.eval L :=
      Nat.mul_le_mul hM_le hstepB_le
    have hclear_le : L + L + L + M_cap + M_cap + 3 * M_cap * M_cap + 6 ≤ clearPoly.eval L := by
      simp only [clearPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      nlinarith
    have hpre_le :
        (3 * x.length + 1) + ((encodeNat i).length + 1) + ((encodeNat i).length + 1) +
          d * (M_cap * (3 * N + 3) + 2) + (M_cap + 1) + (M_cap + 1) ≤ prePoly.eval L := by
      simp only [prePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have h1 : M_cap * (3 * N + 3) ≤ capPoly.eval L * (3 * L + 3) :=
        Nat.mul_le_mul hM_le (by dsimp only [N]; omega)
      have h2 : d * (M_cap * (3 * N + 3) + 2) ≤ d * (capPoly.eval L * (3 * L + 3) + 2) :=
        Nat.mul_le_mul_left d (by omega)
      nlinarith
    have htot_eq : totalPoly.eval L =
        prePoly.eval L + capPoly.eval L * stepPoly.eval L + clearPoly.eval L + 1 := by
      simp only [totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    refine ⟨steps, ?_, ?_⟩
    · rw [htot_eq]; dsimp only [M_cap] at hsteps_le hloop_le hclear_le hpre_le; omega
    · rw [Option.map_some]
      exact heval
  exact ⟨⟨Classical.choose hfull_bound, (Classical.choose_spec hfull_bound).2⟩,
    (Classical.choose_spec hfull_bound).1⟩

end OMA.P_ComplexityTheory_P_eq_BPP_R3_H2_R1_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1.H2 :=
  OMA.P_ComplexityTheory_P_eq_BPP_R3_H2_R1_H2.main_proof

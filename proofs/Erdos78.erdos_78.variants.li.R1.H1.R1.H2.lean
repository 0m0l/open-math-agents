import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Step `Erdos78.erdos_78.variants.li.R1.H1.R1.H2`:
adapts any raw `List Bool -> Bool` polynomial-time Turing machine `F`
to a polynomial-time function under `BitstringEncoding (List Bool × ℕ × ℕ)`
that extracts `w = s.length` and feeds the `w`-bit truncations of `u` and `v`.
-/

open Turing Computability ComplexityTheory

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H2

/-! Bounded-step reachability and polynomial monotonicity. -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-! Bitwise padding and `encodeNat` equivalence. -/

def takePad : ℕ → List Bool → List Bool
  | 0, _ => []
  | w + 1, [] => false :: takePad w []
  | w + 1, b :: bs => b :: takePad w bs

@[simp] lemma takePad_zero (l : List Bool) : takePad 0 l = [] := rfl
@[simp] lemma takePad_succ_nil (w : ℕ) : takePad (w + 1) [] = false :: takePad w [] := rfl
@[simp] lemma takePad_succ_cons (w : ℕ) (b : Bool) (bs : List Bool) :
    takePad (w + 1) (b :: bs) = b :: takePad w bs := rfl

lemma encodePosNum_eq_cons (p : PosNum) :
    encodePosNum p = decide ((p : ℕ) % 2 = 1) :: encodeNat ((p : ℕ) / 2) := by
  cases p with
  | one => rfl
  | bit0 q =>
    have hq : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by simp [PosNum.cast_bit0]; omega
    rw [hq]
    have hmod : (2 * (q : ℕ)) % 2 = 0 := by omega
    have hdiv : (2 * (q : ℕ)) / 2 = (q : ℕ) := by omega
    simp [encodePosNum, encodeNat, encodeNum, hmod, hdiv]
  | bit1 q =>
    have hq : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by simp [PosNum.cast_bit1]; omega
    rw [hq]
    have hmod : (2 * (q : ℕ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
    simp [encodePosNum, encodeNat, encodeNum, hmod, hdiv]

lemma encodeNat_eq_cons {n : ℕ} (hn : 0 < n) :
    encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) := by
  unfold encodeNat
  cases hnum : (n : Num) with
  | zero =>
    have := congrArg (fun x : Num => (x : ℕ)) hnum
    simp at this
    omega
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hnum
      simpa using this.symm
    simp only [encodeNum]
    have h1 := encodePosNum_eq_cons p
    rw [hp] at h1
    exact h1

lemma takePad_encodeNat (w n : ℕ) :
    takePad w (encodeNat n) = (List.range w).map n.testBit := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : ((List.range w).map (n.testBit ∘ Nat.succ)) =
        (List.range w).map (n / 2).testBit := by
      apply List.map_congr_left
      intro i _
      simp [Nat.testBit_succ]
    rw [hmap, ← ih (n / 2)]
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [encodeNat, encodeNum]
    · rw [encodeNat_eq_cons hn, takePad_succ_cons]
      congr 1
      rw [Nat.testBit_zero]

/-! Encoding structure of `List Bool`. -/

lemma delimit_bitEncode_cons (b : Bool) (s rest : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: s)) ++ rest =
      true :: true :: true :: b :: true :: false ::
        (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest) := rfl

lemma delimit_bitEncode_nil (rest : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode ([] : List Bool)) ++ rest =
      false :: rest := rfl

lemma length_bitEncode_list_bool (s : List Bool) :
    (BitstringEncoding.bitEncode s).length = 3 * s.length := by
  change (((s.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length =
    3 * s.length
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rw [ih]
    have hb : (BitstringEncoding.delimit (BitstringEncoding.bitEncode b)).length = 3 := rfl
    rw [hb, List.length_cons]
    omega

/-! Wrapper Turing Machine `N M e`. -/

inductive Aux
  | inp | cnt1 | cnt2 | revU | revV
  deriving DecidableEq

instance : Fintype Aux :=
  ⟨{.inp, .cnt1, .cnt2, .revU, .revV}, by intro k; cases k <;> simp⟩

inductive Ph
  | readS | readU | skipU | padU | readV | clearInp | emitV | emitU
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.readS, .readU, .skipU, .padU, .readV, .clearInp, .emitV, .emitU},
    by intro x; cases x <;> simp⟩

abbrev Reg := Option Bool × Option Bool

def defaultReg : Reg := (none, none)

section Machine
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def resetGoto (t : M.Λ ⊕ Ph) : TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg) :=
  .load (fun v => (v.1, defaultReg)) (.goto fun _ => t)

def popDiscard5 (q : TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)) :
    TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg) :=
  .pop (Sum.inl .inp) (fun v _ => v) <|
  .pop (Sum.inl .inp) (fun v _ => v) <|
  .pop (Sum.inl .inp) (fun v _ => v) <|
  .pop (Sum.inl .inp) (fun v _ => v) <|
  .pop (Sum.inl .inp) (fun v _ => v) q

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .readS =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (popDiscard5 M
          (.push (Sum.inl .cnt1) (fun _ => true) <|
           .push (Sum.inl .cnt2) (fun _ => true) <|
           resetGoto M (Sum.inr .readS)))
        (resetGoto M (Sum.inr .readU))
  | Sum.inr .readU =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (Sum.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (Sum.inl .cnt1) (fun v o => (v.1, v.2.1, o)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inl .revU) (fun v => v.2.1.getD false) (resetGoto M (Sum.inr .readU)))
            (resetGoto M (Sum.inr .skipU)))
        (resetGoto M (Sum.inr .padU))
  | Sum.inr .skipU =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (Sum.inl .inp) (fun v _ => v) (resetGoto M (Sum.inr .skipU)))
        (resetGoto M (Sum.inr .readV))
  | Sum.inr .padU =>
    .pop (Sum.inl .cnt1) (fun v o => (v.1, none, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl .revU) (fun _ => false) (resetGoto M (Sum.inr .padU)))
        (resetGoto M (Sum.inr .readV))
  | Sum.inr .readV =>
    .pop (Sum.inl .cnt2) (fun v o => (v.1, none, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.pop (Sum.inl .inp) (fun v o => (v.1, o, v.2.2)) <|
         .push (Sum.inl .revV) (fun v => v.2.1.getD false) (resetGoto M (Sum.inr .readV)))
        (resetGoto M (Sum.inr .clearInp))
  | Sum.inr .clearInp =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (resetGoto M (Sum.inr .clearInp))
        (resetGoto M (Sum.inr .emitV))
  | Sum.inr .emitV =>
    .pop (Sum.inl .revV) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.1.getD false)) (resetGoto M (Sum.inr .emitV)))
        (resetGoto M (Sum.inr .emitU))
  | Sum.inr .emitU =>
    .pop (Sum.inl .revU) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.1.getD false)) (resetGoto M (Sum.inr .emitU)))
        (resetGoto M (Sum.inl M.main))

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := Sum.inl .inp
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .readS
    σ := M.σ × Reg
    initialState := (M.initialState, defaultReg)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i c1 c2 ru rv : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | Sum.inl .inp => i
  | Sum.inl .cnt1 => c1
  | Sum.inl .cnt2 => c2
  | Sum.inl .revU => ru
  | Sum.inl .revV => rv
  | Sum.inr k => S k

variable {M} {e}

@[simp] lemma upd_inp (i c1 c2 ru rv i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inl .inp) i' = mk M i' c1 c2 ru rv S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_cnt1 (i c1 c2 ru rv c1' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inl .cnt1) c1' = mk M i c1' c2 ru rv S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_cnt2 (i c1 c2 ru rv c2' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inl .cnt2) c2' = mk M i c1 c2' ru rv S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_revU (i c1 c2 ru rv ru' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inl .revU) ru' = mk M i c1 c2 ru' rv S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_revV (i c1 c2 ru rv rv' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inl .revV) rv' = mk M i c1 c2 ru rv' S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_inr (i c1 c2 ru rv : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (G M (Sum.inr k))) :
    Function.update (mk M i c1 c2 ru rv S) (Sum.inr k) v =
      mk M i c1 c2 ru rv (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _ | _ | _ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h; simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, defaultReg), mk M [] [] [] [] [] c.stk⟩

def cfg (l : Ph) (i c1 c2 ru rv : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, defaultReg), mk M i c1 c2 ru rv S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, defaultReg) (mk M [] [] [] [] [] S) =
      liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, defaultReg) (mk M [] [] [] [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

lemma liftCfg_haltList (out : List (M.Γ M.k₁)) :
    liftCfg (e := e) (haltList M out) = haltList (N M e) out := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _) | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne; exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq; exact absurd (Sum.inr.inj heq) h
      · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  change (flip bind (N M e).step)^[n] (Option.map (liftCfg (M := M) (e := e)) (some (initList M s))) =
    some (haltList (N M e) out)
  rw [iterate_lift]
  erw [hn]
  exact congrArg some (liftCfg_haltList out)

lemma initList_N (inp : List Bool) :
    initList (N M e) inp = cfg (M := M) (e := e) .readS inp [] [] [] [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _) | k <;> rfl

lemma liftCfg_initList (inp : List (M.Γ M.k₀)) :
    liftCfg (e := e) (initList M inp) =
      ⟨some (Sum.inl M.main), (M.initialState, defaultReg),
        mk M [] [] [] [] [] (fun k => if h : k = M.k₀ then h ▸ inp else [])⟩ := by
  simp only [liftCfg, initList]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _) | k
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp [mk]
  · simp only [mk]
    split
    · rename_i h; subst h; rfl
    · rfl

/-! Phase simulation lemmas. -/

def emptyStk (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

lemma readS_run (s rest c1 c2 : List Bool) :
    RIn (N M e).step
      (cfg .readS (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest)
        c1 c2 [] [] (emptyStk M))
      (some (cfg .readU rest (List.replicate s.length true ++ c1)
        (List.replicate s.length true ++ c2) [] [] (emptyStk M)))
      (s.length + 1) := by
  induction s generalizing c1 c2 with
  | nil =>
    rw [delimit_bitEncode_nil]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .readS)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b s ih =>
    rw [delimit_bitEncode_cons]
    have hstep : (N M e).step
        (cfg .readS (true :: true :: true :: b :: true :: false ::
          (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest))
          c1 c2 [] [] (emptyStk M)) =
        some (cfg .readS (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest)
          (true :: c1) (true :: c2) [] [] (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .readS)) _ _) = _
      simp [prog, popDiscard5, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have hrest := ih (true :: c1) (true :: c2)
    have hlen : List.replicate (b :: s).length true ++ c1 =
        List.replicate s.length true ++ (true :: c1) := by
      simp [List.replicate_succ']
    have hlen2 : List.replicate (b :: s).length true ++ c2 =
        List.replicate s.length true ++ (true :: c2) := by
      simp [List.replicate_succ']
    rw [hlen, hlen2]
    exact ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)

lemma skipU_run (x rest c2 ru : List Bool) :
    RIn (N M e).step
      (cfg .skipU (BitstringEncoding.delimit x ++ rest) [] c2 ru [] (emptyStk M))
      (some (cfg .readV rest [] c2 ru [] (emptyStk M)))
      (x.length + 1) := by
  induction x with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .skipU)) _ _) = _
    simp [BitstringEncoding.delimit, prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b x ih =>
    have hstep : (N M e).step
        (cfg .skipU (true :: b :: (BitstringEncoding.delimit x ++ rest))
          [] c2 ru [] (emptyStk M)) =
        some (cfg .skipU (BitstringEncoding.delimit x ++ rest) [] c2 ru [] (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .skipU)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have h1 := ((RIn.single hstep).trans ih).mono (by simp only [List.length_cons]; omega : 1 + (x.length + 1) ≤ (b :: x).length + 1)
    simpa [BitstringEncoding.delimit] using h1

lemma padU_run (k : ℕ) (rest c2 ru : List Bool) :
    RIn (N M e).step
      (cfg .padU rest (List.replicate k true) c2 ru [] (emptyStk M))
      (some (cfg .readV rest [] c2 (List.replicate k false ++ ru) [] (emptyStk M)))
      (k + 1) := by
  induction k generalizing ru with
  | zero =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .padU)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | succ k ih =>
    have hstep : (N M e).step
        (cfg .padU rest (true :: List.replicate k true) c2 ru [] (emptyStk M)) =
        some (cfg .padU rest (List.replicate k true) c2 (false :: ru) [] (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .padU)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have hrep : List.replicate (k + 1) false ++ ru = List.replicate k false ++ (false :: ru) := by
      simp [List.replicate_succ']
    rw [hrep]
    exact ((RIn.single hstep).trans (ih (false :: ru))).mono (by omega)

lemma takePad_nil_reverse (w : ℕ) : (takePad w []).reverse = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => rw [takePad_succ_nil, List.reverse_cons, ih, List.replicate_succ']

lemma readU_run (w : ℕ) (x rest c2 ru : List Bool) :
    RIn (N M e).step
      (cfg .readU (BitstringEncoding.delimit x ++ rest)
        (List.replicate w true) c2 ru [] (emptyStk M))
      (some (cfg .readV rest [] c2 ((takePad w x).reverse ++ ru) [] (emptyStk M)))
      (w + x.length + 2) := by
  induction w generalizing x ru with
  | zero =>
    cases x with
    | nil =>
      have hstep : (N M e).step
          (cfg .readU (false :: rest) [] c2 ru [] (emptyStk M)) =
          some (cfg .padU rest [] c2 ru [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readU)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hpad := padU_run (M := M) (e := e) 0 rest c2 ru
      simpa [BitstringEncoding.delimit] using ((RIn.single hstep).trans hpad).mono (by omega)
    | cons b x =>
      have hstep : (N M e).step
          (cfg .readU (true :: b :: (BitstringEncoding.delimit x ++ rest))
            [] c2 ru [] (emptyStk M)) =
          some (cfg .skipU (BitstringEncoding.delimit x ++ rest) [] c2 ru [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readU)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hskip := skipU_run (M := M) (e := e) x rest c2 ru
      have h1 := ((RIn.single hstep).trans hskip).mono (by simp only [List.length_cons]; omega : 1 + (x.length + 1) ≤ 0 + (b :: x).length + 2)
      simpa [BitstringEncoding.delimit] using h1
  | succ w ih =>
    cases x with
    | nil =>
      have hstep : (N M e).step
          (cfg .readU (false :: rest) (List.replicate (w + 1) true) c2 ru [] (emptyStk M)) =
          some (cfg .padU rest (List.replicate (w + 1) true) c2 ru [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readU)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hpad := padU_run (M := M) (e := e) (w + 1) rest c2 ru
      rw [takePad_nil_reverse (w + 1)]
      simpa [BitstringEncoding.delimit] using ((RIn.single hstep).trans hpad).mono (by omega)
    | cons b x =>
      have hstep : (N M e).step
          (cfg .readU (true :: b :: (BitstringEncoding.delimit x ++ rest))
            (true :: List.replicate w true) c2 ru [] (emptyStk M)) =
          some (cfg .readU (BitstringEncoding.delimit x ++ rest)
            (List.replicate w true) c2 (b :: ru) [] (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readU)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih x (b :: ru)
      have htake : (takePad (w + 1) (b :: x)).reverse ++ ru =
          (takePad w x).reverse ++ (b :: ru) := by
        simp [takePad_succ_cons]
      rw [htake]
      have h1 : RIn (N M e).step
          (cfg .readU (true :: b :: (BitstringEncoding.delimit x ++ rest))
            (true :: List.replicate w true) c2 ru [] (emptyStk M))
          (some (cfg .readV rest [] c2 ((takePad w x).reverse ++ (b :: ru)) [] (emptyStk M)))
          ((w + 1) + (b :: x).length + 2) :=
        ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)
      simpa only [BitstringEncoding.delimit, List.replicate_succ, List.cons_append] using h1

lemma readV_run (w : ℕ) (y ru rv : List Bool) :
    RIn (N M e).step
      (cfg .readV y [] (List.replicate w true) ru rv (emptyStk M))
      (some (cfg .clearInp (y.drop w) [] [] ru ((takePad w y).reverse ++ rv) (emptyStk M)))
      (w + 1) := by
  induction w generalizing y rv with
  | zero =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .readV)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | succ w ih =>
    cases y with
    | nil =>
      have hstep : (N M e).step
          (cfg .readV [] [] (true :: List.replicate w true) ru rv (emptyStk M)) =
          some (cfg .readV [] [] (List.replicate w true) ru (false :: rv) (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readV)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih [] (false :: rv)
      have htake : (takePad (w + 1) []).reverse ++ rv =
          (takePad w []).reverse ++ (false :: rv) := by
        rw [takePad_nil_reverse w, takePad_nil_reverse (w + 1), List.replicate_succ']
        simp [List.append_assoc]
      rw [htake]
      simpa only [List.replicate_succ, List.drop_nil] using
        ((RIn.single hstep).trans hrest).mono (by omega : 1 + (w + 1) ≤ w + 1 + 1)
    | cons b y =>
      have hstep : (N M e).step
          (cfg .readV (b :: y) [] (true :: List.replicate w true) ru rv (emptyStk M)) =
          some (cfg .readV y [] (List.replicate w true) ru (b :: rv) (emptyStk M)) := by
        show some (TM2.stepAux (prog M e (Sum.inr .readV)) _ _) = _
        simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
        rfl
      have hrest := ih y (b :: rv)
      have htake : (takePad (w + 1) (b :: y)).reverse ++ rv =
          (takePad w y).reverse ++ (b :: rv) := by
        simp [takePad_succ_cons]
      rw [htake]
      simpa only [List.replicate_succ, List.drop_succ_cons] using
        ((RIn.single hstep).trans hrest).mono (by omega : 1 + (w + 1) ≤ w + 1 + 1)

lemma clearInp_run (z ru rv : List Bool) :
    RIn (N M e).step
      (cfg .clearInp z [] [] ru rv (emptyStk M))
      (some (cfg .emitV [] [] [] ru rv (emptyStk M)))
      (z.length + 1) := by
  induction z with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .clearInp)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b z ih =>
    have hstep : (N M e).step
        (cfg .clearInp (b :: z) [] [] ru rv (emptyStk M)) =
        some (cfg .clearInp z [] [] ru rv (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .clearInp)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    exact ((RIn.single hstep).trans ih).mono (by simp only [List.length_cons]; omega)

lemma emitV_run (ru rv acc : List Bool) :
    RIn (N M e).step
      ⟨some (Sum.inr .emitV), (M.initialState, defaultReg),
        mk M [] [] [] ru rv (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
      (some ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
        mk M [] [] [] ru [] (fun k => if h : k = M.k₀ then h ▸ (rv.reverse ++ acc).map e.symm else [])⟩)
      (rv.length + 1) := by
  induction rv generalizing acc with
  | nil =>
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .emitV)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
    rfl
  | cons b rv ih =>
    have hstep : (N M e).step
        ⟨some (Sum.inr .emitV), (M.initialState, defaultReg),
          mk M [] [] [] ru (b :: rv) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩ =
        some ⟨some (Sum.inr .emitV), (M.initialState, defaultReg),
          mk M [] [] [] ru rv (fun k => if h : k = M.k₀ then h ▸ (b :: acc).map e.symm else [])⟩ := by
      show some (TM2.stepAux (prog M e (Sum.inr .emitV)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
      congr 2
      funext k
      rcases k with (_ | _ | _ | _ | _) | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · by_cases h : k = M.k₀
        · subst h; simp [Function.update, mk]
        · simp [Function.update, mk, h]
    have hrest := ih (b :: acc)
    have h1 : RIn (N M e).step
        ⟨some (Sum.inr .emitV), (M.initialState, defaultReg),
          mk M [] [] [] ru (b :: rv) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
        (some ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
          mk M [] [] [] ru [] (fun k => if h : k = M.k₀ then h ▸ (rv.reverse ++ (b :: acc)).map e.symm else [])⟩)
        ((b :: rv).length + 1) :=
      ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h1

lemma emitU_run (ru acc : List Bool) :
    RIn (N M e).step
      ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
        mk M [] [] [] ru [] (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
      (some (liftCfg (e := e) (initList M ((ru.reverse ++ acc).map e.symm))))
      (ru.length + 1) := by
  induction ru generalizing acc with
  | nil =>
    rw [liftCfg_initList]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .emitU)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
    rfl
  | cons b ru ih =>
    have hstep : (N M e).step
        ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
          mk M [] [] [] (b :: ru) [] (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩ =
        some ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
          mk M [] [] [] ru [] (fun k => if h : k = M.k₀ then h ▸ (b :: acc).map e.symm else [])⟩ := by
      show some (TM2.stepAux (prog M e (Sum.inr .emitU)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk]
      congr 2
      funext k
      rcases k with (_ | _ | _ | _ | _) | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · by_cases h : k = M.k₀
        · subst h; simp [Function.update, mk]
        · simp [Function.update, mk, h]
    have hrest := ih (b :: acc)
    have h1 : RIn (N M e).step
        ⟨some (Sum.inr .emitU), (M.initialState, defaultReg),
          mk M [] [] [] (b :: ru) [] (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
        (some (liftCfg (e := e) (initList M ((ru.reverse ++ (b :: acc)).map e.symm))))
        ((b :: ru).length + 1) :=
      ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h1

lemma preprocess_run (s : List Bool) (u v : ℕ) :
    let inp := BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++
      (BitstringEncoding.delimit (encodeNat u) ++ encodeNat v)
    let bitsU := (List.range s.length).map u.testBit
    let bitsV := (List.range s.length).map v.testBit
    RIn (N M e).step
      (initList (N M e) inp)
      (some (liftCfg (e := e) (initList M ((bitsU ++ bitsV).map e.symm))))
      (10 * inp.length + 10) := by
  intro inp bitsU bitsV
  rw [initList_N]
  have h1 := readS_run (M := M) (e := e) s (BitstringEncoding.delimit (encodeNat u) ++ encodeNat v) [] []
  simp only [List.append_nil] at h1
  have h2 := readU_run (M := M) (e := e) s.length (encodeNat u) (encodeNat v)
    (List.replicate s.length true) []
  simp only [List.append_nil] at h2
  have h3 := readV_run (M := M) (e := e) s.length (encodeNat v)
    (takePad s.length (encodeNat u)).reverse []
  simp only [List.append_nil] at h3
  have h4 := clearInp_run (M := M) (e := e) ((encodeNat v).drop s.length)
    (takePad s.length (encodeNat u)).reverse (takePad s.length (encodeNat v)).reverse
  have h5 := emitV_run (M := M) (e := e)
    (takePad s.length (encodeNat u)).reverse (takePad s.length (encodeNat v)).reverse []
  simp only [List.map_nil, List.reverse_reverse, List.append_nil] at h5
  have h6 := emitU_run (M := M) (e := e)
    (takePad s.length (encodeNat u)).reverse (takePad s.length (encodeNat v))
  simp only [List.reverse_reverse] at h6
  have h5' : cfg (M := M) (e := e) .emitV [] [] []
      (takePad s.length (encodeNat u)).reverse (takePad s.length (encodeNat v)).reverse
      (emptyStk M) =
      ⟨some (Sum.inr .emitV), (M.initialState, defaultReg),
        mk M [] [] [] (takePad s.length (encodeNat u)).reverse
          (takePad s.length (encodeNat v)).reverse
          (fun k => if h : k = M.k₀ then h ▸ ([] : List Bool).map e.symm else [])⟩ := by
    simp only [cfg]
    congr 1
    funext k
    rcases k with (_ | _ | _ | _ | _) | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [mk, emptyStk]
      split
      · rename_i h; subst h; rfl
      · rfl
  rw [h5'] at h4
  have hcomb := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  rw [takePad_encodeNat, takePad_encodeNat] at hcomb
  change RIn (N M e).step _ (some (liftCfg (e := e) (initList M ((bitsU ++ bitsV).map e.symm)))) _ at hcomb
  have hlen_inp : inp.length =
      6 * s.length + 2 * (encodeNat u).length + (encodeNat v).length + 2 := by
    simp [inp, BitstringEncoding.length_delimit, length_bitEncode_list_bool]
    omega
  have hlen_u : ((List.range s.length).map u.testBit).length = s.length := by simp
  have hlen_v : ((List.range s.length).map v.testBit).length = s.length := by simp
  have hlen_drop : ((encodeNat v).drop s.length).length ≤ (encodeNat v).length := by simp
  exact hcomb.mono (by simp only [List.length_reverse]; omega)

end Machine

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H2

open OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H2 Turing Computability ComplexityTheory in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1.H2 := by
  intro F hF
  obtain ⟨M⟩ := hF
  let P : Polynomial ℕ := Polynomial.C 10 * Polynomial.X + Polynomial.C 10 + M.time
  refine ⟨{
    tm := N M.tm M.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := P
    outputsFun := ?_ }⟩
  rintro ⟨s, u, v⟩
  set bitsU := (List.range s.length).map u.testBit
  set bitsV := (List.range s.length).map v.testBit
  set inp := BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++
    (BitstringEncoding.delimit (encodeNat u) ++ encodeNat v)
  have henc_in : (BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (s, u, v) = inp :=
    rfl
  have hmap_in : List.map ((Equiv.refl Bool :
      (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (s, u, v)) = inp := by
    rw [henc_in]; exact List.map_id _
  have hpre := preprocess_run (M := M.tm) (e := M.inputAlphabet) s u v
  have hM := M.outputsFun (bitsU ++ bitsV)
  change TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (bitsU ++ bitsV)) _ _ at hM
  have hrun := hpre.trans (run_M (M := M.tm) (e := M.inputAlphabet) hM)
  have hlen_inp : inp.length =
      6 * s.length + 2 * (encodeNat u).length + (encodeNat v).length + 2 := by
    simp [inp, BitstringEncoding.length_delimit, length_bitEncode_list_bool]
    omega
  have hlen_bits : (bitsU ++ bitsV).length ≤ inp.length := by
    simp [bitsU, bitsV]
    omega
  have htime : 10 * inp.length + 10 + M.time.eval (bitsU ++ bitsV).length ≤ P.eval inp.length := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hm := eval_mono M.time hlen_bits
    omega
  have hrun' := hrun.mono htime
  have key : ∀ l : List Bool, l = inp →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := Bool)).encode (F (bitsU ++ bitsV)))))
        (P.eval ((BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (s, u, v)).length) := by
    rintro l rfl
    rw [henc_in]
    exact Classical.choice (by
      obtain ⟨n, hn, hexec⟩ := hrun'
      exact ⟨⟨⟨n, hexec⟩, hn⟩⟩)
  exact key _ hmap_in

import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1_H2_R1

-- Step PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H2.R1.H2.R1.H4
-- Credit: @derek1403

open Turing Computability ComplexityTheory
open Function BitstringEncoding TM2 List
open Polynomial hiding update

namespace OMA.P_PolyTime_H4

abbrev LB := List Bool
abbrev OB := Option Bool

/- ### Little-endian binary comparison -/

def valBits : LB → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valBits bs

def leBits : LB → LB → Bool → Bool
  | [], [], acc => acc
  | [], b :: bs, acc => leBits [] bs (if b then true else acc)
  | a :: as, [], acc => leBits as [] (if a then false else acc)
  | a :: as, b :: bs, acc => leBits as bs (if a == b then acc else b)

lemma valBits_encodePosNum (n : PosNum) : valBits (encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit1 m ih => simp [encodePosNum, valBits, ih]; omega
  | bit0 m ih => simp [encodePosNum, valBits, ih]; omega

lemma valBits_encodeNum (n : Num) : valBits (encodeNum n) = (n : ℕ) := by
  cases n with
  | zero => rfl
  | pos m => exact valBits_encodePosNum m

lemma valBits_encodeNat (n : ℕ) : valBits (encodeNat n) = n := by
  unfold encodeNat
  rw [valBits_encodeNum]
  exact Num.to_of_nat n

lemma leBits_iff (as bs : LB) (acc : Bool) :
    leBits as bs acc = true ↔ (if acc then valBits as ≤ valBits bs else valBits as < valBits bs) := by
  induction as generalizing bs acc with
  | nil =>
    induction bs generalizing acc with
    | nil => cases acc <;> simp [leBits, valBits]
    | cons b bs ih =>
      cases b <;> cases acc <;> simp [leBits, valBits, ih]
  | cons a as ih =>
    cases bs with
    | nil =>
      cases a <;> cases acc <;> simp [leBits, valBits, ih]
    | cons b bs =>
      cases a <;> cases b <;> cases acc <;> simp [leBits, valBits, ih] <;> omega

lemma leBits_encodeNat (x y : ℕ) : leBits (encodeNat x) (encodeNat y) true = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  rw [leBits_iff, if_pos rfl, valBits_encodeNat, valBits_encodeNat, decide_eq_true_eq]

/- ### Output length bound for FinTM2 -/

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [stepAux, pushCount]
    have h := ih v (update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [update_self, length_cons] at h; omega
    · simp only [update_of_ne hk] at h; omega
  | peek k' f q ih =>
    simp only [stepAux, pushCount]; exact ih _ _
  | pop k' f q ih =>
    simp only [stepAux, pushCount]
    have h := ih (f v (S k').head?) (update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [update_self, length_tail] at h; omega
    · simp only [update_of_ne hk] at h; omega
  | load a q ih =>
    simp only [stepAux, pushCount]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [stepAux, pushCount]
  | halt => simp [stepAux, pushCount]

def cM (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun l => pushCount (M.m l)

lemma iterate_bind_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

lemma iterate_step_len_le (M : FinTM2) (k : M.K) (n : ℕ) (c c' : M.Cfg)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (c'.stk k).length ≤ (c.stk k).length + n * cM M := by
  induction n generalizing c with
  | zero =>
    simp only [iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    rw [iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have : M.step ⟨none, v, S⟩ = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have hstep : M.step ⟨some l, v, S⟩ = some (stepAux (M.m l) v S) := rfl
      rw [hstep] at h
      have h1 := stepAux_len_le (M.m l) v S k
      have h2 : pushCount (M.m l) ≤ cM M := by
        let _ := M.ΛFin
        exact Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)
      have h3 := ih (stepAux (M.m l) v S) h
      have h4 : (n + 1) * cM M = cM M + n * cM M := by ring
      linarith

/- ### Reachability relation -/

def R {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma R.tr {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : R f a (some b) m₁) (h₂ : R f b c m₂) : R f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁
  let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [iterate_add_apply, e₁, e₂]⟩

lemma R.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m₁ m₂ : ℕ}
    (h : R f a b m₁) (hle : m₁ ≤ m₂) : R f a b m₂ :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn.trans hle, he⟩

/- ### Wrapper FinTM2 construction -/

inductive AuxK
  | inp | tmp | bFwd | bRev | out
  deriving DecidableEq

instance : Fintype AuxK :=
  ⟨{.inp, .tmp, .bFwd, .bRev, .out}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

inductive Ph
  | unpack1 | unpack2 | revB | move1
  | nextBlock | cmpBlock | drainB | restoreB | clearB
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.unpack1, .unpack2, .revB, .move1, .nextBlock, .cmpBlock, .drainB, .restoreB, .clearB},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

section Machine

variable (M : FinTM2) (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)

abbrev G : AuxK ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev St := ∀ k, List (M.Γ k)
abbrev V := M.σ × OB × Bool × Bool

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Ph) (V M)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr .nextBlock

def cmpBranchA (a : Bool) : Stmt (G M) (M.Λ ⊕ Ph) (V M) :=
  .pop (.inl .bFwd) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
    .branch (fun v => v.2.1 == some true)
      (.push (.inl .bRev) (fun _ => true) <|
        .load (fun v => (v.1, v.2.1, if a then v.2.2.1 else true, v.2.2.2)) <|
          .goto fun _ => .inr .cmpBlock)
      (.branch (fun v => v.2.1.isSome)
        (.push (.inl .bRev) (fun _ => false) <|
          .load (fun v => (v.1, v.2.1, if a then false else v.2.2.1, v.2.2.2)) <|
            .goto fun _ => .inr .cmpBlock)
        (.load (fun v => (v.1, v.2.1, if a then false else v.2.2.1, v.2.2.2)) <|
          .goto fun _ => .inr .cmpBlock))

def prg : M.Λ ⊕ Ph → Stmt (G M) (M.Λ ⊕ Ph) (V M)
  | .inl l => lS M (M.m l)
  | .inr .unpack1 =>
    .pop (.inl .inp) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
          .push (.inl .tmp) (fun v => v.2.1.getD false) <|
            .goto fun _ => .inr .unpack1)
        (.goto fun _ => .inr .unpack2)
  | .inr .unpack2 =>
    .pop (.inl .inp) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bRev) (fun v => v.2.1.getD false) <|
          .goto fun _ => .inr .unpack2)
        (.goto fun _ => .inr .revB)
  | .inr .revB =>
    .pop (.inl .bRev) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bFwd) (fun v => v.2.1.getD false) <|
          .goto fun _ => .inr .revB)
        (.goto fun _ => .inr .move1)
  | .inr .move1 =>
    .pop (.inl .tmp) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr M.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
          .goto fun _ => .inr .move1)
        (.load (fun v => (v.1, none, false, false)) <|
          .goto fun _ => .inl M.main)
  | .inr .nextBlock =>
    .peek (.inr M.k₁) (fun v x => (v.1, x.map e₁, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, true, v.2.2.2)) <|
          .goto fun _ => .inr .cmpBlock)
        (.goto fun _ => .inr .clearB)
  | .inr .cmpBlock =>
    .pop (.inr M.k₁) (fun v x => (v.1, x.map e₁, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inr M.k₁) (fun v x => (v.1, x.map e₁, v.2.2.1, v.2.2.2)) <|
          .branch (fun v => v.2.1 == some true)
            (cmpBranchA M true)
            (cmpBranchA M false))
        (.goto fun _ => .inr .drainB)
  | .inr .drainB =>
    .pop (.inl .bFwd) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bRev) (fun v => v.2.1.getD false) <|
          .load (fun v => (v.1, v.2.1, if v.2.1.getD false then true else v.2.2.1, v.2.2.2)) <|
            .goto fun _ => .inr .drainB)
        (.load (fun v => (v.1, none, v.2.2.1, v.2.2.2 || v.2.2.1)) <|
          .goto fun _ => .inr .restoreB)
  | .inr .restoreB =>
    .pop (.inl .bRev) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bFwd) (fun v => v.2.1.getD false) <|
          .goto fun _ => .inr .restoreB)
        (.goto fun _ => .inr .nextBlock)
  | .inr .clearB =>
    .pop (.inl .bFwd) (fun v x => (v.1, x, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.goto fun _ => .inr .clearB)
        (.push (.inl .out) (fun v => v.2.2.2) <|
          .load (fun v => (v.1, none, false, false)) <|
            .halt)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := AuxK ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .unpack1
    σ := V M
    initialState := (M.initialState, none, false, false)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M e₀ e₁ }

def mk (i t bf br o : LB) (S : St M) : ∀ k : AuxK ⊕ M.K, List (G M k)
  | .inl .inp => i
  | .inl .tmp => t
  | .inl .bFwd => bf
  | .inl .bRev => br
  | .inl .out => o
  | .inr k => S k

variable {M e₀ e₁}

@[simp] lemma u_inp (i t bf br o : LB) (v : List (G M (.inl .inp))) (S : St M) :
    update (mk M i t bf br o S) (.inl .inp) v = mk M v t bf br o S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | _ <;> simp [update, mk]

@[simp] lemma u_tmp (i t bf br o : LB) (v : List (G M (.inl .tmp))) (S : St M) :
    update (mk M i t bf br o S) (.inl .tmp) v = mk M i v bf br o S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | _ <;> simp [update, mk]

@[simp] lemma u_bFwd (i t bf br o : LB) (v : List (G M (.inl .bFwd))) (S : St M) :
    update (mk M i t bf br o S) (.inl .bFwd) v = mk M i t v br o S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | _ <;> simp [update, mk]

@[simp] lemma u_bRev (i t bf br o : LB) (v : List (G M (.inl .bRev))) (S : St M) :
    update (mk M i t bf br o S) (.inl .bRev) v = mk M i t bf v o S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | _ <;> simp [update, mk]

@[simp] lemma u_out (i t bf br o : LB) (v : List (G M (.inl .out))) (S : St M) :
    update (mk M i t bf br o S) (.inl .out) v = mk M i t bf br v S := by
  funext k; rcases k with (_ | _ | _ | _ | _) | _ <;> simp [update, mk]

@[simp] lemma u_inr (i t bf br o : LB) (S : St M) (k : M.K) (v : List (G M (.inr k))) :
    update (mk M i t bf br o S) (.inr k) v = mk M i t bf br o (update S k v) := by
  funext k'
  rcases k' with (_ | _ | _ | _ | _) | k' <;> simp [update, mk]
  split <;> subst_vars <;> rfl

def lC (bf : LB) (c : Cfg M.Γ M.Λ M.σ) : (N M e₀ e₁).Cfg :=
  ⟨some (c.l.elim (.inr .nextBlock) .inl), (c.var, none, false, false), mk M [] [] bf [] [] c.stk⟩

def cf (l : Ph) (o : OB) (le ans : Bool) (i t bf br out : LB) (S : St M) : (N M e₀ e₁).Cfg :=
  ⟨some (.inr l), (M.initialState, o, le, ans), mk M i t bf br out S⟩

lemma sA (bf : LB) (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : St M) :
    stepAux (lS M q) (v, none, false, false) (mk M [] [] bf [] [] S) =
      lC (e₀ := e₀) (e₁ := e₁) bf (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, u_inr]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma sim_M (bf : LB) (n : ℕ) (c c' : M.Cfg)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (N M e₀ e₁).step)^[n] (some (lC bf c)) = some (lC bf c') := by
  induction n generalizing c with
  | zero =>
    simp only [iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have : M.step ⟨none, v, S⟩ = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have hM : M.step ⟨some l, v, S⟩ = some (stepAux (M.m l) v S) := rfl
      have hN : (N M e₀ e₁).step (lC bf ⟨some l, v, S⟩) =
          some (lC bf (stepAux (M.m l) v S)) := by
        change some (stepAux (lS M (M.m l)) (v, none, false, false) (mk M [] [] bf [] [] S)) = _
        exact congrArg some (sA bf (M.m l) v S)
      rw [hM] at h
      change (flip bind (N M e₀ e₁).step)^[n] ((N M e₀ e₁).step (lC bf ⟨some l, v, S⟩)) = _
      rw [hN]
      exact ih (stepAux (M.m l) v S) h

lemma st1 (l : Ph) (o : OB) (le ans : Bool) (i t bf br out : LB) (S : St M)
    {d : (N M e₀ e₁).Cfg}
    (h : stepAux (prg M e₀ e₁ (.inr l)) (M.initialState, o, le, ans) (mk M i t bf br out S) = d) :
    R (N M e₀ e₁).step (cf l o le ans i t bf br out S) (some d) 1 :=
  ⟨1, le_rfl, congrArg some h⟩

lemma r_unpack1 (s r t : LB) (o : OB) (S : St M) :
    R (N M e₀ e₁).step (cf .unpack1 o false false (delimit s ++ r) t [] [] [] S)
      (some (cf .unpack2 (some false) false false r (s.reverse ++ t) [] [] [] S))
      (s.length + 1) := by
  induction s generalizing t o with
  | nil => exact st1 .unpack1 o false false _ t [] [] [] S (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .unpack1 o false false _ t [] [] [] S
        (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (c :: t) (some c))

lemma r_unpack2 (r t br : LB) (o : OB) (S : St M) :
    R (N M e₀ e₁).step (cf .unpack2 o false false r t [] br [] S)
      (some (cf .revB none false false [] t [] (r.reverse ++ br) [] S))
      (r.length + 1) := by
  induction r generalizing br o with
  | nil => exact st1 .unpack2 o false false [] t [] br [] S (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c r ih =>
    simpa [reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .unpack2 o false false (c :: r) t [] br [] S
        (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (c :: br) (some c))

lemma r_revB (t bf br : LB) (o : OB) (S : St M) :
    R (N M e₀ e₁).step (cf .revB o false false [] t bf br [] S)
      (some (cf .move1 none false false [] t (br.reverse ++ bf) [] [] S))
      (br.length + 1) := by
  induction br generalizing bf o with
  | nil => exact st1 .revB o false false [] t bf [] [] S (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c br ih =>
    simpa [reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .revB o false false [] t bf (c :: br) [] S
        (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (c :: bf) (some c))

lemma r_move1 (t bf : LB) (o : OB) (S : St M) :
    R (N M e₀ e₁).step (cf .move1 o false false [] t bf [] [] S)
      (some (lC bf ⟨some M.main, M.initialState,
        update S M.k₀ ((t.map e₀.symm).reverse ++ S M.k₀)⟩))
      (t.length + 1) := by
  induction t generalizing o S with
  | nil => simpa using st1 .move1 o false false [] [] bf [] [] S (by simp [prg, stepAux, mk, lC]; rfl)
  | cons c t ih =>
    have := (st1 .move1 o false false [] (c :: t) bf [] [] S
      (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (some c) _)
    simpa [update_idem, reverse_cons, append_assoc, Nat.add_comm] using this

lemma r_drainB (bs rev : LB) (o : OB) (le ans : Bool) (S : St M) :
    R (N M e₀ e₁).step (cf .drainB o le ans [] [] bs rev [] S)
      (some (cf .restoreB none (leBits [] bs le) (ans || leBits [] bs le)
        [] [] [] (bs.reverse ++ rev) [] S))
      (bs.length + 1) := by
  induction bs generalizing rev o le with
  | nil =>
    exact st1 .drainB o le ans [] [] [] rev [] S
      (by simp [prg, stepAux, mk, cf, leBits]; rfl)
  | cons b bs ih =>
    cases b
    · simpa [leBits, reverse_cons, append_assoc, Nat.add_comm] using
        (st1 .drainB o le ans [] [] (false :: bs) rev [] S
          (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (false :: rev) (some false) le)
    · simpa [leBits, reverse_cons, append_assoc, Nat.add_comm] using
        (st1 .drainB o le ans [] [] (true :: bs) rev [] S
          (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (true :: rev) (some true) true)

lemma r_cmpBlock (as bs rev : LB) (rest : List (M.Γ M.k₁)) (o : OB) (le ans : Bool) (S : St M) :
    R (N M e₀ e₁).step
      (cf .cmpBlock o le ans [] [] bs rev [] (update S M.k₁ ((delimit as).map e₁.symm ++ rest)))
      (some (cf .restoreB none (leBits as bs le) (ans || leBits as bs le)
        [] [] [] (bs.reverse ++ rev) [] (update S M.k₁ rest)))
      (as.length + bs.length + 2) := by
  induction as generalizing bs rev o le with
  | nil =>
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (st1 .cmpBlock o le ans [] [] bs rev []
        (update S M.k₁ ((delimit []).map e₁.symm ++ rest))
        (by simp [prg, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
          (r_drainB bs rev (some false) le ans (update S M.k₁ rest))
  | cons a as ih =>
    cases bs with
    | nil =>
      cases a
      · simpa [leBits] using ((st1 .cmpBlock o le ans [] [] [] rev []
          (update S M.k₁ ((delimit (false :: as)).map e₁.symm ++ rest))
          (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
            (ih [] rev none le)).mono (m₂ := (false :: as).length + 0 + 2) (by simp; omega)
      · simpa [leBits] using ((st1 .cmpBlock o le ans [] [] [] rev []
          (update S M.k₁ ((delimit (true :: as)).map e₁.symm ++ rest))
          (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
            (ih [] rev none false)).mono (m₂ := (true :: as).length + 0 + 2) (by simp; omega)
    | cons b bs =>
      cases a <;> cases b
      · refine ((st1 .cmpBlock o le ans [] [] (false :: bs) rev []
            (update S M.k₁ ((delimit (false :: as)).map e₁.symm ++ rest))
            (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
              (ih bs (false :: rev) (some false) le)).mono
                (m₂ := (false :: as).length + (false :: bs).length + 2) (by simp; omega)
          |> fun h => by simpa [leBits, reverse_cons, append_assoc] using h
      · refine ((st1 .cmpBlock o le ans [] [] (true :: bs) rev []
            (update S M.k₁ ((delimit (false :: as)).map e₁.symm ++ rest))
            (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
              (ih bs (true :: rev) (some true) true)).mono
                (m₂ := (false :: as).length + (true :: bs).length + 2) (by simp; omega)
          |> fun h => by simpa [leBits, reverse_cons, append_assoc] using h
      · refine ((st1 .cmpBlock o le ans [] [] (false :: bs) rev []
            (update S M.k₁ ((delimit (true :: as)).map e₁.symm ++ rest))
            (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
              (ih bs (false :: rev) (some false) false)).mono
                (m₂ := (true :: as).length + (false :: bs).length + 2) (by simp; omega)
          |> fun h => by simpa [leBits, reverse_cons, append_assoc] using h
      · refine ((st1 .cmpBlock o le ans [] [] (true :: bs) rev []
            (update S M.k₁ ((delimit (true :: as)).map e₁.symm ++ rest))
            (by simp [prg, cmpBranchA, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
              (ih bs (true :: rev) (some true) le)).mono
                (m₂ := (true :: as).length + (true :: bs).length + 2) (by simp; omega)
          |> fun h => by simpa [leBits, reverse_cons, append_assoc] using h

lemma r_restoreB (bf br : LB) (o : OB) (le ans : Bool) (S : St M) :
    R (N M e₀ e₁).step (cf .restoreB o le ans [] [] bf br [] S)
      (some (cf .nextBlock none le ans [] [] (br.reverse ++ bf) [] [] S))
      (br.length + 1) := by
  induction br generalizing bf o with
  | nil =>
    exact st1 .restoreB o le ans [] [] bf [] [] S
      (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c br ih =>
    simpa [reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .restoreB o le ans [] [] bf (c :: br) [] S
        (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (c :: bf) (some c))

lemma r_loop' (xs : List ℕ) (y : ℕ) (o : OB) (le ans : Bool) (S : St M) :
    ∃ le' : Bool,
      R (N M e₀ e₁).step
        (cf .nextBlock o le ans [] [] (encodeNat y) [] []
          (update S M.k₁ ((bitEncode xs).map e₁.symm)))
        (some (cf .clearB none le'
          (ans || xs.any (fun x => decide (x ≤ y)))
          [] [] (encodeNat y) [] [] (update S M.k₁ [])))
        ((bitEncode xs).length * (2 * (encodeNat y).length + 4) + 1) := by
  induction xs generalizing o le ans with
  | nil =>
    refine ⟨le, ?_⟩
    simpa [bitEncode, toEncoding, BitstringEncoding.toEncoding] using
      (st1 .nextBlock o le ans [] [] (encodeNat y) [] [] (update S M.k₁ [])
        (by simp [prg, stepAux, mk, cf]; rfl)).mono (by omega)
  | cons x xs ih =>
    have hdel : ∃ b r, delimit (encodeNat x) = b :: r := by
      cases encodeNat x with
      | nil => exact ⟨false, [], rfl⟩
      | cons c cs => exact ⟨true, c :: delimit cs, rfl⟩
    rcases hdel with ⟨b, r, hbr⟩
    have hbit : bitEncode (x :: xs) = delimit (encodeNat x) ++ bitEncode xs := rfl
    have h1 : R (N M e₀ e₁).step
        (cf .nextBlock o le ans [] [] (encodeNat y) [] []
          (update S M.k₁ ((delimit (encodeNat x)).map e₁.symm ++ (bitEncode xs).map e₁.symm)))
        (some (cf .cmpBlock none true ans [] [] (encodeNat y) [] []
          (update S M.k₁ ((delimit (encodeNat x)).map e₁.symm ++ (bitEncode xs).map e₁.symm))))
        1 := by
      exact st1 .nextBlock o le ans [] [] (encodeNat y) [] [] _
        (by simp [prg, stepAux, mk, cf, hbr]; rfl)
    have h2 := r_cmpBlock (e₀ := e₀) (e₁ := e₁) (encodeNat x) (encodeNat y) [] ((bitEncode xs).map e₁.symm)
      none true ans S
    have h3 := r_restoreB (e₀ := e₀) (e₁ := e₁) [] (encodeNat y).reverse none
      (leBits (encodeNat x) (encodeNat y) true)
      (ans || leBits (encodeNat x) (encodeNat y) true)
      (update S M.k₁ ((bitEncode xs).map e₁.symm))
    simp only [append_nil, reverse_reverse, length_reverse] at h2 h3
    obtain ⟨le', h4⟩ := ih none (leBits (encodeNat x) (encodeNat y) true)
      (ans || leBits (encodeNat x) (encodeNat y) true)
    refine ⟨le', ?_⟩
    have hcomb := ((h1.tr h2).tr h3).tr h4
    rw [leBits_encodeNat] at hcomb
    rw [hbit, map_append]
    simp only [List.any_cons, Bool.or_assoc] at hcomb ⊢
    refine hcomb.mono ?_
    have hlen : (delimit (encodeNat x) ++ bitEncode xs).length =
        2 * (encodeNat x).length + 1 + (bitEncode xs).length := by
      simp [length_delimit]
    rw [hlen]
    nlinarith

lemma r_clearB (bf : LB) (o : OB) (le ans : Bool) (S : St M)
    (hS : ∀ k, S k = []) :
    R (N M e₀ e₁).step (cf .clearB o le ans [] [] bf [] [] S)
      (some (haltList (N M e₀ e₁) [ans]))
      (bf.length + 1) := by
  induction bf generalizing o with
  | nil =>
    refine st1 .clearB o le ans [] [] [] [] [] S ?_
    simp only [prg, stepAux, mk, u_bFwd, u_out, head?_nil, Option.isSome_none,
      cond_false, tail_nil, haltList, N]
    congr 1
    funext k
    rcases k with (_ | _ | _ | _ | _) | k <;> simp [mk, hS]
    rfl
  | cons b bf ih =>
    simpa [Nat.add_comm] using
      (st1 .clearB o le ans [] [] (b :: bf) [] [] S
        (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (some b))

lemma initList_stk_len_le (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · next h => cases h; exact le_rfl
  · simp

end Machine

end OMA.P_PolyTime_H4

open OMA.P_PolyTime_H4 in
theorem OMA.solution :
    OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro f ⟨M⟩
  let c := cM M.tm
  refine ⟨{
    tm := N M.tm M.inputAlphabet M.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := C 5 * X + C 6 + M.time + (X + C c * M.time) * (C 2 * X + C 4)
    outputsFun := fun p => ?_ }⟩
  let s : LB := bitEncode p.1
  let t : LB := bitEncode p.2
  let E : LB := (toEncoding (α := ℕ × ℕ)).encode p
  have he : E = delimit s ++ t := rfl
  have hs_eq : s = encodeNat p.1 := rfl
  have ht_eq : t = encodeNat p.2 := rfl
  have hi : initList (N M.tm M.inputAlphabet M.outputAlphabet) (delimit s ++ t) =
      cf .unpack1 none false false (delimit s ++ t) [] [] [] [] (fun _ => []) := by
    simp only [initList, cf, N]
    congr 1
    funext k
    rcases k with (_ | _ | _ | _ | _) | _ <;> rfl
  have hMstk : update (fun _ => []) M.tm.k₀ (s.map M.inputAlphabet.symm) =
      (initList M.tm (s.map M.inputAlphabet.invFun)).stk := by
    funext k
    simp only [initList]
    split <;> subst_vars <;> simp [update, *]
  obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
  have hMrun : R (N M.tm M.inputAlphabet M.outputAlphabet).step
      (lC (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet) t
        (initList M.tm (s.map M.inputAlphabet.invFun)))
      (some (lC (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet) t
        (haltList M.tm ((bitEncode (f p.1)).map M.outputAlphabet.invFun))))
      (M.time.eval s.length) :=
    ⟨k, hkl, sim_M t k _ _ hk⟩
  have hLout : (bitEncode (f p.1)).length ≤ s.length + c * M.time.eval s.length := by
    have hlen := iterate_step_len_le M.tm M.tm.k₁ k
      (initList M.tm (s.map M.inputAlphabet.invFun))
      (haltList M.tm ((bitEncode (f p.1)).map M.outputAlphabet.invFun)) hk
    have hleft : ((haltList M.tm ((bitEncode (f p.1)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
        (bitEncode (f p.1)).length := by
      simp [haltList]
    have hright : ((initList M.tm (s.map M.inputAlphabet.invFun)).stk M.tm.k₁).length ≤ s.length := by
      simpa using initList_stk_len_le M.tm (s.map M.inputAlphabet.invFun) M.tm.k₁
    rw [hleft] at hlen
    calc (bitEncode (f p.1)).length
        ≤ s.length + k * c := by dsimp only [c]; omega
      _ ≤ s.length + c * M.time.eval s.length := by
          have : k * c ≤ M.time.eval s.length * c := Nat.mul_le_mul_right c hkl
          linarith
  have hhalt_eq : lC (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet) t
      (haltList M.tm ((bitEncode (f p.1)).map M.outputAlphabet.invFun)) =
      cf .nextBlock none false false [] [] t [] []
        (update (fun _ => []) M.tm.k₁ ((bitEncode (f p.1)).map M.outputAlphabet.symm)) := by
    simp only [lC, cf, haltList]
    congr 1
    funext k
    rcases k with (_ | _ | _ | _ | _) | k <;> [rfl; rfl; rfl; rfl; rfl; skip]
    simp only [P_PolyTime_H4.mk]
    by_cases hkk : k = M.tm.k₁
    · subst hkk; simp [update]
    · simp [update, hkk]
  have h1 := r_unpack1 (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
    s t [] none (fun _ => [])
  have h2 := r_unpack2 (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
    t s.reverse [] (some false) (fun _ => [])
  have h3 := r_revB (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
    s.reverse [] t.reverse none (fun _ => [])
  have h4 := r_move1 (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
    s.reverse t none (fun _ => [])
  simp only [append_nil, map_reverse, reverse_reverse, length_reverse] at h1 h2 h3 h4
  rw [hMstk] at h4
  rw [hhalt_eq] at hMrun
  have h56 : R (N M.tm M.inputAlphabet M.outputAlphabet).step
      (cf .nextBlock none false false [] [] t [] []
        (update (fun _ => []) M.tm.k₁ ((bitEncode (f p.1)).map M.outputAlphabet.symm)))
      (some (haltList (N M.tm M.inputAlphabet M.outputAlphabet)
        [(f p.1).any fun x => decide (x ≤ p.2)]))
      (((bitEncode (f p.1)).length * (2 * t.length + 4) + 1) + (t.length + 1)) := by
    obtain ⟨le', h5⟩ := r_loop' (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
      (f p.1) p.2 none false false (fun _ => [])
    simp only [Bool.false_or] at h5
    have h6 := r_clearB (M := M.tm) (e₀ := M.inputAlphabet) (e₁ := M.outputAlphabet)
      t none le' ((f p.1).any fun x => decide (x ≤ p.2))
      (update (fun _ => []) M.tm.k₁ []) (by intro k; by_cases hk : k = M.tm.k₁; { subst hk; simp [update] }; { simp [update, hk] })
    exact h5.tr h6
  have hrun := hi ▸ (((((h1.tr h2).tr h3).tr h4).tr hMrun).tr h56)
  have hn : E.length = 2 * s.length + 1 + t.length := by rw [he]; simp [length_delimit]
  have hpoly_mono : M.time.eval s.length ≤ M.time.eval E.length := by
    simp_rw [eval_eq_sum_range]
    gcongr
    omega
  have hb :
      (s.length + 1) + (t.length + 1) + (t.length + 1) + (s.length + 1) +
        M.time.eval s.length +
        (((bitEncode (f p.1)).length * (2 * t.length + 4) + 1) + (t.length + 1)) ≤
      (C 5 * X + C 6 + M.time + (X + C c * M.time) * (C 2 * X + C 4)).eval E.length := by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have hmul : (bitEncode (f p.1)).length * (2 * t.length + 4) ≤
        (E.length + c * M.time.eval E.length) * (2 * E.length + 4) := by
      have h1' : (bitEncode (f p.1)).length ≤ E.length + c * M.time.eval E.length := by
        have : c * M.time.eval s.length ≤ c * M.time.eval E.length :=
          Nat.mul_le_mul_left c hpoly_mono
        omega
      exact Nat.mul_le_mul h1' (by omega)
    omega
  change TM2OutputsInTime (N M.tm M.inputAlphabet M.outputAlphabet)
    (List.map id E) (some (List.map id [(f p.1).any fun x => decide (x ≤ p.2)])) _
  erw [List.map_id, List.map_id, he]
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)

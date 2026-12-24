import OMAReductions.R_opg_p_vs_np_R10

-- Step opg-p-vs-np.R10.H2: search-to-decision bounded witness search under PClass = NPClass.
-- Credit: @GusEllerm for the complete bounded witness search proof (R5.H2, PR #299923).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/940ae95c4ad2aa53beec8f44405b997fdfc662af/proofs/opg-p-vs-np.R5.H2.lean
-- Both H2 propositions use the same verifier, unary bound and tagged output in @Ciphore's encoding.
-- Adapted to @zxcipo753's reduction https://github.com/lefttosolve2/open-math-agents/pull/288167
-- by changing the import and namespace.

open Computability Turing OMA.S_opg_p_vs_np

namespace OpgPVsNpR10H2

private def RIn {α : Type*} (f : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

private lemma RIn.refl {α : Type*} {f : α → Option α} (a : α) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

private lemma RIn.one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

private lemma RIn.tr {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, he₁⟩ := h₁
  obtain ⟨n₂, hn₂, he₂⟩ := h₂
  exact ⟨n₂ + n₁, by omega, by rw [Function.iterate_add_apply, he₁, he₂]⟩

private lemma RIn.mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : RIn f a b m₁) (hle : m₁ ≤ m₂) : RIn f a b m₂ := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hle, he⟩

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  simp_rw [Polynomial.eval_eq_sum_range]
  gcongr

private lemma encodeBitsWithEnd_length (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b l ih => simp [encodeBitsWithEnd, ih]; omega

private lemma encodeBitPair_length (x y : List Bool) :
    (encodeBitPair (x, y)).length = 2 * x.length + 1 + y.length := by
  simp [encodeBitPair, encodeBitsWithEnd_length]

private def decodeBitPair : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | [true] => none
  | true :: b :: rest => (decodeBitPair rest).map fun p => (b :: p.1, p.2)

private lemma decodeBitPair_encodeBitPair (x y : List Bool) :
    decodeBitPair (encodeBitPair (x, y)) = some (x, y) := by
  induction x with
  | nil => simp [encodeBitPair, encodeBitsWithEnd, decodeBitPair]
  | cons b l ih => simp [encodeBitPair, encodeBitsWithEnd, decodeBitPair] at ih ⊢; rw [ih]

private lemma decodeBitPair_length : ∀ (s : List Bool) {a b : List Bool},
    decodeBitPair s = some (a, b) → 2 * a.length + 1 + b.length = s.length
  | [], _, _, h => by simp [decodeBitPair] at h
  | false :: rest, _, _, h => by
      simp only [decodeBitPair, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp; omega
  | [true], _, _, h => by simp [decodeBitPair] at h
  | true :: b :: rest, _, _, h => by
      simp only [decodeBitPair, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨a', b'⟩, h', heq⟩
      cases heq
      have := decodeBitPair_length rest h'
      simp; omega

/-! ### Prefix-extension language `L_ext` and deterministic witness search `findFn` -/

private def V_ext (R : List Bool × List Bool → Bool) (zw : List Bool × List Bool) : Bool :=
  match decodeBitPair zw.1 with
  | none => false
  | some (x, rest) =>
    match decodeBitPair rest with
    | none => false
    | some (budget, pref) =>
      decide (zw.2.length ≤ budget.length) &&
      decide (pref <+: zw.2) &&
      R (x, zw.2)

private noncomputable def L_ext (R : List Bool × List Bool → Bool) (z : List Bool) : Bool :=
  @decide (∃ w : List Bool, w.length ≤ z.length ∧ V_ext R (z, w) = true) (Classical.dec _)

private lemma V_ext_encoded (R : List Bool × List Bool → Bool) (x budget pref w : List Bool) :
    V_ext R (encodeBitPair (x, encodeBitPair (budget, pref)), w) =
      (decide (w.length ≤ budget.length) && decide (pref <+: w) && R (x, w)) := by
  simp [V_ext, decodeBitPair_encodeBitPair]

private lemma L_ext_spec (R : List Bool × List Bool → Bool) (x budget pref : List Bool) :
    L_ext R (encodeBitPair (x, encodeBitPair (budget, pref))) = true ↔
      ∃ w : List Bool, w.length ≤ budget.length ∧ pref <+: w ∧ R (x, w) = true := by
  unfold L_ext
  rw [@decide_eq_true_eq _ (Classical.dec _)]
  constructor
  · rintro ⟨w, -, hw⟩
    rw [V_ext_encoded] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨w, hw.1.1, hw.1.2, hw.2⟩
  · rintro ⟨w, hwb, hpw, hRw⟩
    refine ⟨w, ?_, ?_⟩
    · have hlen := encodeBitPair_length x (encodeBitPair (budget, pref))
      have hlen2 := encodeBitPair_length budget pref
      omega
    · rw [V_ext_encoded]
      simp [hwb, hpw, hRw]

private noncomputable def findLoop (R : List Bool × List Bool → Bool)
    (x budget : List Bool) : ℕ → List Bool → List Bool
  | 0, pref => if R (x, pref) then true :: pref else []
  | k + 1, pref =>
      if R (x, pref) then true :: pref
      else if L_ext R (encodeBitPair (x, encodeBitPair (budget, pref ++ [false]))) then
        findLoop R x budget k (pref ++ [false])
      else
        findLoop R x budget k (pref ++ [true])

private noncomputable def findFn (R : List Bool × List Bool → Bool)
    (xb : List Bool × List Bool) : List Bool :=
  if L_ext R (encodeBitPair (xb.1, encodeBitPair (xb.2, []))) then
    findLoop R xb.1 xb.2 xb.2.length []
  else
    []

private lemma findLoop_spec (R : List Bool × List Bool → Bool) (x budget : List Bool) :
    ∀ (k : ℕ) (pref : List Bool),
      pref.length + k = budget.length →
      L_ext R (encodeBitPair (x, encodeBitPair (budget, pref))) = true →
      ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true ∧
        findLoop R x budget k pref = true :: w
  | 0, pref, hlen, hext => by
      obtain ⟨w, hwb, ⟨tail, rfl⟩, hRw⟩ := (L_ext_spec R x budget pref).1 hext
      have ht : tail = [] := by
        have : (pref ++ tail).length = pref.length + tail.length := List.length_append
        cases tail with
        | nil => rfl
        | cons _ _ => simp at this hwb hlen; omega
      subst ht
      simp only [List.append_nil] at hRw hwb
      exact ⟨pref, hwb, hRw, by simp [findLoop, hRw]⟩
  | k + 1, pref, hlen, hext => by
      unfold findLoop
      by_cases hR : R (x, pref) = true
      · exact ⟨pref, by omega, hR, by simp [hR]⟩
      · simp only [hR, Bool.false_eq_true, ↓reduceIte]
        by_cases hf : L_ext R (encodeBitPair (x, encodeBitPair (budget, pref ++ [false]))) = true
        · simp only [hf, ↓reduceIte]
          exact findLoop_spec R x budget k (pref ++ [false]) (by simp; omega) hf
        · simp only [hf]
          have ht : L_ext R (encodeBitPair (x, encodeBitPair (budget, pref ++ [true]))) = true := by
            rw [L_ext_spec]
            obtain ⟨w, hwb, ⟨tail, rfl⟩, hRw⟩ := (L_ext_spec R x budget pref).1 hext
            cases tail with
            | nil =>
              simp only [List.append_nil] at hRw
              exact absurd hRw hR
            | cons b rest =>
              cases b with
              | false =>
                exfalso
                apply hf
                rw [L_ext_spec]
                exact ⟨pref ++ false :: rest, hwb, ⟨rest, by simp⟩, hRw⟩
              | true =>
                exact ⟨pref ++ true :: rest, hwb, ⟨rest, by simp⟩, hRw⟩
          exact findLoop_spec R x budget k (pref ++ [true]) (by simp; omega) ht

private lemma findFn_spec (R : List Bool × List Bool → Bool) (x budget : List Bool) :
    (findFn R (x, budget) = [] ↔
      ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
    (findFn R (x, budget) ≠ [] → ∃ w : List Bool,
      w.length ≤ budget.length ∧ R (x, w) = true ∧ findFn R (x, budget) = true :: w) := by
  have hex : L_ext R (encodeBitPair (x, encodeBitPair (budget, []))) = true ↔
      ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true := by
    rw [L_ext_spec]
    constructor
    · rintro ⟨w, hwb, -, hRw⟩; exact ⟨w, hwb, hRw⟩
    · rintro ⟨w, hwb, hRw⟩; exact ⟨w, hwb, List.nil_prefix, hRw⟩
  by_cases h : L_ext R (encodeBitPair (x, encodeBitPair (budget, []))) = true
  · have hloop := findLoop_spec R x budget budget.length [] (by simp) h
    obtain ⟨w, hwb, hRw, hfeq⟩ := hloop
    have hfn : findFn R (x, budget) = true :: w := by simp [findFn, h, hfeq]
    constructor
    · rw [hfn]; constructor
      · intro hc; cases hc
      · intro hno; exact absurd (hex.1 h) hno
    · intro _; exact ⟨w, hwb, hRw, hfn⟩
  · have hfn : findFn R (x, budget) = [] := by simp [findFn, h]
    constructor
    · rw [hfn]; constructor
      · intro _ hc; exact h (hex.2 hc)
      · intro _; rfl
    · intro hne; exact absurd hfn hne

/-! ### Part 1: Polynomial-time verifier TM2 for `V_ext R` -/

inductive VPhase
  | parseZ
  | revZ
  | parseX
  | parseBudget
  | chkPref
  | chkLen
  | clearBudget
  | emitW
  | emitX
  | clearStk (idx : Fin 6)
  deriving DecidableEq

instance : Fintype VPhase :=
  Fintype.ofEquiv (Fin 9 ⊕ Fin 6)
    { toFun := fun
        | .inl ⟨0, _⟩ => .parseZ
        | .inl ⟨1, _⟩ => .revZ
        | .inl ⟨2, _⟩ => .parseX
        | .inl ⟨3, _⟩ => .parseBudget
        | .inl ⟨4, _⟩ => .chkPref
        | .inl ⟨5, _⟩ => .chkLen
        | .inl ⟨6, _⟩ => .clearBudget
        | .inl ⟨7, _⟩ => .emitW
        | .inl ⟨8, _⟩ => .emitX
        | .inr i => .clearStk i
      invFun := fun
        | .parseZ => .inl 0
        | .revZ => .inl 1
        | .parseX => .inl 2
        | .parseBudget => .inl 3
        | .chkPref => .inl 4
        | .chkLen => .inl 5
        | .clearBudget => .inl 6
        | .emitW => .inl 7
        | .emitX => .inl 8
        | .clearStk i => .inr i
      left_inv := fun
        | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inl ⟨3, _⟩ | .inl ⟨4, _⟩
        | .inl ⟨5, _⟩ | .inl ⟨6, _⟩ | .inl ⟨7, _⟩ | .inl ⟨8, _⟩ | .inr _ => rfl
      right_inv := fun
        | .parseZ | .revZ | .parseX | .parseBudget | .chkPref | .chkLen
        | .clearBudget | .emitW | .emitX | .clearStk _ => rfl }

private abbrev VerifK (K : Type) := K ⊕ Fin 6
private abbrev VerifΓ {K : Type} (Γ : K → Type) : VerifK K → Type
  | .inl k => Γ k
  | .inr _ => Bool
private abbrev VerifΛ (Λ : Type) := VPhase ⊕ Λ
private abbrev Verifσ (σ : Type) := Option Bool × σ

private def embedVStmt {K Λ σ : Type} {Γ : K → Type} :
    TM2.Stmt Γ Λ σ → TM2.Stmt (VerifΓ Γ) (VerifΛ Λ) (Verifσ σ)
  | .push k f q => .push (.inl k) (fun v => f v.2) (embedVStmt q)
  | .peek k f q => .peek (.inl k) (fun v o => (v.1, f v.2 o)) (embedVStmt q)
  | .pop k f q => .pop (.inl k) (fun v o => (v.1, f v.2 o)) (embedVStmt q)
  | .load f q => .load (fun v => (v.1, f v.2)) (embedVStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2) (embedVStmt q₁) (embedVStmt q₂)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

private def vClearNext (idx : Fin 6) : Option VPhase :=
  if h : idx.val + 1 < 6 then some (.clearStk ⟨idx.val + 1, h⟩) else none

private def verifMachine (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁) :
    VerifΛ tm.Λ → TM2.Stmt (VerifΓ tm.Γ) (VerifΛ tm.Λ) (Verifσ tm.σ)
  | .inr l => embedVStmt (tm.m l)
  | .inl .parseZ =>
      .pop (.inr 0) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => v.1.getD false)
            (.pop (.inr 0) (fun v o => (o, v.2))
              (.branch (fun v => v.1.isSome)
                (.push (.inr 1) (fun v => v.1.getD false)
                  (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseZ)))
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .revZ)))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0))))
  | .inl .revZ =>
      .pop (.inr 1) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr 5) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .revZ)))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseX)))
  | .inl .parseX =>
      .pop (.inr 5) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => v.1.getD false)
            (.pop (.inr 5) (fun v o => (o, v.2))
              (.branch (fun v => v.1.isSome)
                (.push (.inr 2) (fun v => v.1.getD false)
                  (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseX)))
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseBudget)))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0))))
  | .inl .parseBudget =>
      .pop (.inr 5) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => v.1.getD false)
            (.pop (.inr 5) (fun v o => (o, v.2))
              (.branch (fun v => v.1.isSome)
                (.push (.inr 3) (fun v => v.1.getD false)
                  (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseBudget)))
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .chkPref)))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0))))
  | .inl .chkPref =>
      .pop (.inr 5) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.pop (.inr 0) (fun v o =>
            match o with
            | none => (none, v.2)
            | some wb => if v.1 == some wb then (some wb, v.2) else (none, v.2))
            (.branch (fun v => v.1.isSome)
              (.pop (.inr 3) (fun v o => match o with | none => (none, v.2) | some _ => v)
                (.branch (fun v => v.1.isSome)
                  (.push (.inr 4) (fun v => v.1.getD false)
                    (.load (fun v => (none, v.2)) (.goto fun _ => .inl .chkPref)))
                  (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .chkLen)))
  | .inl .chkLen =>
      .pop (.inr 0) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.pop (.inr 3) (fun v o => match o with | none => (none, v.2) | some _ => v)
            (.branch (fun v => v.1.isSome)
              (.push (.inr 4) (fun v => v.1.getD false)
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl .chkLen)))
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk 0)))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .clearBudget)))
  | .inl .clearBudget =>
      .pop (.inr 3) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .clearBudget))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .emitW)))
  | .inl .emitW =>
      .pop (.inr 4) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl tm.k₀) (fun v => eIn (v.1.getD false))
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .emitW)))
          (.push (.inl tm.k₀) (fun _ => eIn false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .emitX))))
  | .inl .emitX =>
      .pop (.inr 2) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl tm.k₀) (fun v => eIn (v.1.getD false))
            (.push (.inl tm.k₀) (fun _ => eIn true)
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl .emitX))))
          (.load (fun _ => (none, tm.initialState)) (.goto fun _ => .inr tm.main)))
  | .inl (.clearStk idx) =>
      .pop (.inr idx) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.clearStk idx)))
          (match vClearNext idx with
            | some nxt => .load (fun v => (none, v.2)) (.goto fun _ => .inl nxt)
            | none => .push (.inl tm.k₁) (fun _ => eOut false)
                (.load (fun _ => (none, tm.initialState)) .halt)))

private abbrev verifFinTM2 (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  { K := VerifK tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := .inr 0
    k₁ := .inl tm.k₁
    Γ := VerifΓ tm.Γ
    Λ := VerifΛ tm.Λ
    main := .inl .parseZ
    ΛFin := inferInstance
    σ := Verifσ tm.σ
    initialState := (none, tm.initialState)
    σFin := inferInstance
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := verifMachine tm eIn eOut }

private def mkVStk (tm : FinTM2) (s0 : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool) :
    ∀ k : VerifK tm.K, List (VerifΓ tm.Γ k)
  | .inl k => if h : k = tm.k₀ then h ▸ s0 else []
  | .inr i => aux i

private def mkVCfg (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (ph : VPhase) (s0 : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool) :
    (verifFinTM2 tm eIn eOut).Cfg :=
  { l := some (.inl ph), var := (none, tm.initialState), stk := mkVStk tm s0 aux }

private def mkV6 (s0 s1 s2 s3 s4 s5 : List Bool) : Fin 6 → List Bool :=
  ![s0, s1, s2, s3, s4, s5]

private lemma mkV6_0 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 0 = s0 := rfl
private lemma mkV6_1 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 1 = s1 := rfl
private lemma mkV6_2 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 2 = s2 := rfl
private lemma mkV6_3 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 3 = s3 := rfl
private lemma mkV6_4 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 4 = s4 := rfl
private lemma mkV6_5 (s0 s1 s2 s3 s4 s5 : List Bool) : mkV6 s0 s1 s2 s3 s4 s5 5 = s5 := rfl

private lemma upd_mkV6_0 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 0 x = mkV6 x s1 s2 s3 s4 s5 := by funext i; fin_cases i <;> rfl
private lemma upd_mkV6_1 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 1 x = mkV6 s0 x s2 s3 s4 s5 := by funext i; fin_cases i <;> rfl
private lemma upd_mkV6_2 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 2 x = mkV6 s0 s1 x s3 s4 s5 := by funext i; fin_cases i <;> rfl
private lemma upd_mkV6_3 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 3 x = mkV6 s0 s1 s2 x s4 s5 := by funext i; fin_cases i <;> rfl
private lemma upd_mkV6_4 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 4 x = mkV6 s0 s1 s2 s3 x s5 := by funext i; fin_cases i <;> rfl
private lemma upd_mkV6_5 (s0 s1 s2 s3 s4 s5 x : List Bool) :
    Function.update (mkV6 s0 s1 s2 s3 s4 s5) 5 x = mkV6 s0 s1 s2 s3 s4 x := by funext i; fin_cases i <;> rfl

private lemma sum_mkV6_len (s0 s1 s2 s3 s4 s5 : List Bool) :
    (∑ i : Fin 6, (mkV6 s0 s1 s2 s3 s4 s5 i).length) =
      s0.length + s1.length + s2.length + s3.length + s4.length + s5.length := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mkV6, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.add_zero]
  omega

private lemma mkVStk_inr (tm : FinTM2) (s0 : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool) (i : Fin 6) :
    mkVStk tm s0 aux (.inr i) = aux i := rfl

private lemma mkVStk_inl_k0 (tm : FinTM2) (s0 : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool) :
    mkVStk tm s0 aux (.inl tm.k₀) = s0 := by simp [mkVStk]

private lemma update_mkVStk_inr (tm : FinTM2) (s0 : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool)
    (i : Fin 6) (v : List Bool) :
    Function.update (mkVStk tm s0 aux) (.inr i) v = mkVStk tm s0 (Function.update aux i v) := by
  funext k; cases k with
  | inl k' => simp [Function.update, mkVStk]
  | inr j =>
    by_cases h : j = i
    · subst h; simp [Function.update, mkVStk]
    · simp [Function.update, mkVStk, h]

private lemma update_mkVStk_inl_k0 (tm : FinTM2) (s0 v : List (tm.Γ tm.k₀)) (aux : Fin 6 → List Bool) :
    Function.update (mkVStk tm s0 aux) (.inl tm.k₀) v = mkVStk tm v aux := by
  funext k; cases k with
  | inl k' =>
    by_cases h : k' = tm.k₀
    · subst h; simp [Function.update, mkVStk]
    · simp [Function.update, mkVStk, h]
  | inr j => simp [Function.update, mkVStk]

private def liftVStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) :
    ∀ k : VerifK tm.K, List (VerifΓ tm.Γ k)
  | .inl k' => S k'
  | .inr _ => []

private lemma update_liftVStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (tm.Γ k)) :
    Function.update (liftVStk tm S) (.inl k) v = liftVStk tm (Function.update S k v) := by
  funext x; cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, liftVStk]
    · simp [Function.update, liftVStk, h]
  | inr _ => simp [Function.update, liftVStk]

private def embedVCfg (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (c : tm.Cfg) : (verifFinTM2 tm eIn eOut).Cfg :=
  { l := c.l.map Sum.inr
    var := (none, c.var)
    stk := liftVStk tm c.stk }

private lemma stepAux_embedVStmt (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (embedVStmt q) (none, v) (liftVStk tm S) =
      embedVCfg tm eIn eOut (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [embedVStmt, TM2.stepAux, liftVStk, update_liftVStk]
    exact ih v _
  | peek k f q ih =>
    simp only [embedVStmt, TM2.stepAux, liftVStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [embedVStmt, TM2.stepAux, liftVStk, update_liftVStk]
    exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [embedVStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedVStmt, TM2.stepAux]
    cases f v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto f => rfl
  | halt => rfl

private lemma step_embedVCfg (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (c : tm.Cfg) :
    (verifFinTM2 tm eIn eOut).step (embedVCfg tm eIn eOut c) =
      (tm.step c).map (embedVCfg tm eIn eOut) := by
  cases c with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l =>
      simp only [FinTM2.step, TM2.step, embedVCfg, verifFinTM2, verifMachine, Option.map_some]
      exact congrArg some (stepAux_embedVStmt tm eIn eOut (tm.m l) v S)

private lemma iter_embedVCfg (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (n : ℕ) (c : tm.Cfg) :
    (flip bind (verifFinTM2 tm eIn eOut).step)^[n] (some (embedVCfg tm eIn eOut c)) =
      ((flip bind tm.step)^[n] (some c)).map (embedVCfg tm eIn eOut) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    cases (flip bind tm.step)^[n] (some c) with
    | none => rfl
    | some c' => exact step_embedVCfg tm eIn eOut c'

private lemma haltList_embedVCfg (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (out : List (tm.Γ tm.k₁)) :
    embedVCfg tm eIn eOut (haltList tm out) = haltList (verifFinTM2 tm eIn eOut) out := by
  simp only [embedVCfg, haltList, verifFinTM2, Option.map_none]
  congr 1; funext k
  cases k with
  | inl k' =>
    by_cases h : k' = tm.k₁
    · subst h; simp [liftVStk]
    · simp [liftVStk, h]
  | inr _ => simp [liftVStk]

private lemma evalsVClearStk (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (idx : Fin 6) (aux : Fin 6 → List Bool)
    (hprev : ∀ j : Fin 6, j.val < idx.val → aux j = []) :
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut (.clearStk idx) [] aux)
      (match vClearNext idx with
        | some nxt => some (mkVCfg tm eIn eOut nxt [] (Function.update aux idx []))
        | none => some (haltList (verifFinTM2 tm eIn eOut) [eOut false]))
      ((aux idx).length + 1) := by
  generalize hL : aux idx = L
  induction L generalizing aux with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    cases hnxt : vClearNext idx with
    | some nxt =>
      refine RIn.one ?_
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, hL, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
        update_mkVStk_inr, hnxt]
      rfl
    | none =>
      refine RIn.one ?_
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, hL, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
        update_mkVStk_inr, hnxt, haltList]
      have hidx5 : idx.val = 5 := by
        unfold vClearNext at hnxt
        split_ifs at hnxt with h
        have := idx.isLt; omega
      have hnil : ∀ {a b : tm.K} (h : b = a), (h ▸ ([] : List (tm.Γ a)) : List (tm.Γ b)) = [] := by
        rintro a _ rfl; rfl
      congr 2; funext k
      cases k with
      | inl k' =>
        by_cases hk : k' = tm.k₁
        · subst hk
          simp only [Function.update, dif_pos rfl, mkVStk]
          by_cases hk0 : tm.k₁ = tm.k₀
          · simp [hk0, hnil]
          · simp [hk0]
        · simp only [Function.update,
            dif_neg (show (Sum.inl k' : VerifK tm.K) ≠ .inl tm.k₁ by intro h; exact hk (Sum.inl.inj h)),
            mkVStk]
          by_cases hk0 : k' = tm.k₀
          · simp [hk0, hnil]
          · simp [hk0]
      | inr j =>
        simp only [Function.update,
          dif_neg (show (Sum.inr j : VerifK tm.K) ≠ .inl tm.k₁ by intro h; cases h), mkVStk]
        by_cases hj : j = idx
        · subst hj; simp
        · simp only [dif_neg hj]
          exact hprev j (by have := j.isLt; omega)
  | cons b bs ih =>
    have hstep : (verifFinTM2 tm eIn eOut).step (mkVCfg tm eIn eOut (.clearStk idx) [] aux) =
        some (mkVCfg tm eIn eOut (.clearStk idx) [] (Function.update aux idx bs)) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, hL, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        update_mkVStk_inr]
      rfl
    have hrec := ih (Function.update aux idx bs)
      (fun j hj => by rw [Function.update_of_ne (by intro he; subst he; omega)]; exact hprev j hj)
      (Function.update_self idx bs aux)
    rw [Function.update_idem] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVReject (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (aux : Fin 6 → List Bool) :
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut (.clearStk 0) [] aux)
      (some (haltList (verifFinTM2 tm eIn eOut) [eOut false]))
      ((∑ i : Fin 6, (aux i).length) + 6) := by
  have h0 := evalsVClearStk tm eIn eOut 0 aux (fun j hj => by omega)
  have h1 := evalsVClearStk tm eIn eOut 1 (Function.update aux 0 []) (fun j hj => by
    have : j = 0 := Fin.ext (by omega); subst this; simp)
  have h2 := evalsVClearStk tm eIn eOut 2 (Function.update (Function.update aux 0 []) 1 [])
    (fun j hj => by fin_cases j <;> simp_all)
  have h3 := evalsVClearStk tm eIn eOut 3
    (Function.update (Function.update (Function.update aux 0 []) 1 []) 2 [])
    (fun j hj => by fin_cases j <;> simp_all)
  have h4 := evalsVClearStk tm eIn eOut 4
    (Function.update (Function.update (Function.update (Function.update aux 0 []) 1 []) 2 []) 3 [])
    (fun j hj => by fin_cases j <;> simp_all)
  have h5 := evalsVClearStk tm eIn eOut 5
    (Function.update (Function.update (Function.update (Function.update (Function.update aux 0 []) 1 []) 2 []) 3 []) 4 [])
    (fun j hj => by fin_cases j <;> simp_all)
  simp only [vClearNext, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte] at h0 h1 h2 h3 h4 h5
  have hsum : (∑ i : Fin 6, (aux i).length) =
      (aux 0).length + (aux 1).length + (aux 2).length + (aux 3).length +
      (aux 4).length + (aux 5).length := by
    simp only [Fin.sum_univ_six]
  have hchain := ((((h0.tr h1).tr h2).tr h3).tr h4).tr h5
  refine hchain.mono ?_
  simp only [Function.update, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
    show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide, show (3 : Fin 6) ≠ 2 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 2 by decide,
    show (4 : Fin 6) ≠ 3 by decide,
    show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide, show (5 : Fin 6) ≠ 2 by decide,
    show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 4 by decide, ↓reduceDIte]
  omega

private lemma evalsVParseZ (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (w : List Bool) : ∀ (z accZ : List Bool),
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut .parseZ [] (mkV6 (encodeBitsWithEnd z ++ w) accZ [] [] [] []))
      (some (mkVCfg tm eIn eOut .revZ [] (mkV6 w (z.reverse ++ accZ) [] [] [] [])))
      (z.length + 1)
  | [], accZ => by
    simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_0, update_mkVStk_inr, upd_mkV6_0,
      List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, cond_false]
    rfl
  | b :: rest, accZ => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .parseZ [] (mkV6 (encodeBitsWithEnd (b :: rest) ++ w) accZ [] [] [] [])) =
        some (mkVCfg tm eIn eOut .parseZ []
          (mkV6 (encodeBitsWithEnd rest ++ w) (b :: accZ) [] [] [] [])) := by
      simp only [encodeBitsWithEnd, List.cons_append, FinTM2.step, mkVCfg, verifFinTM2,
        TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_0, mkV6_1, update_mkVStk_inr, upd_mkV6_0, upd_mkV6_1,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVParseZ tm eIn eOut w rest (b :: accZ)
    have h1 : rest.reverse ++ b :: accZ = (b :: rest).reverse ++ accZ := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVRevZ (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (w : List Bool) : ∀ (s1 s5 : List Bool),
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut .revZ [] (mkV6 w s1 [] [] [] s5))
      (some (mkVCfg tm eIn eOut .parseX [] (mkV6 w [] [] [] [] (s1.reverse ++ s5))))
      (s1.length + 1)
  | [], s5 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_1, update_mkVStk_inr, upd_mkV6_1,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s5 => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .revZ [] (mkV6 w (b :: rest) [] [] [] s5)) =
        some (mkVCfg tm eIn eOut .revZ [] (mkV6 w rest [] [] [] (b :: s5))) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_1, mkV6_5, update_mkVStk_inr, upd_mkV6_1, upd_mkV6_5,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVRevZ tm eIn eOut w rest (b :: s5)
    have h1 : rest.reverse ++ b :: s5 = (b :: rest).reverse ++ s5 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVParseX (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (w : List Bool) : ∀ (z accX : List Bool),
    match decodeBitPair z with
    | none =>
      ∃ aux, (∑ i : Fin 6, (aux i).length) ≤ w.length + accX.length + z.length ∧
        RIn (verifFinTM2 tm eIn eOut).step
          (mkVCfg tm eIn eOut .parseX [] (mkV6 w [] accX [] [] z))
          (some (mkVCfg tm eIn eOut (.clearStk 0) [] aux))
          (z.length + 1)
    | some (x, rest) =>
      RIn (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .parseX [] (mkV6 w [] accX [] [] z))
        (some (mkVCfg tm eIn eOut .parseBudget [] (mkV6 w [] (x.reverse ++ accX) [] [] rest)))
        (z.length + 1)
  | [], accX => by
    simp only [decodeBitPair]
    refine ⟨mkV6 w [] accX [] [] [], ?_, RIn.one ?_⟩
    · rw [sum_mkV6_len]; simp
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      rfl
  | false :: rest, accX => by
    simp only [decodeBitPair, List.reverse_nil, List.nil_append]
    refine (RIn.one ?_).mono (by simp)
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
      List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, cond_false]
    rfl
  | [true], accX => by
    simp only [decodeBitPair]
    refine ⟨mkV6 w [] accX [] [] [], ?_, (RIn.one ?_).mono (by simp)⟩
    · rw [sum_mkV6_len]; simp
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
        List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false, Option.getD_some]
      rfl
  | true :: b :: rest, accX => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .parseX [] (mkV6 w [] accX [] [] (true :: b :: rest))) =
        some (mkVCfg tm eIn eOut .parseX [] (mkV6 w [] (b :: accX) [] [] rest)) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, mkV6_2, update_mkVStk_inr, upd_mkV6_5, upd_mkV6_2,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVParseX tm eIn eOut w rest (b :: accX)
    simp only [decodeBitPair]
    cases h : decodeBitPair rest with
    | none =>
      rw [h] at hrec; dsimp only at hrec
      obtain ⟨aux, hlen, hrun⟩ := hrec
      exact ⟨aux, by simp at hlen ⊢; omega, (RIn.one hstep).tr hrun |>.mono (by simp; omega)⟩
    | some p' =>
      rcases p' with ⟨x, r⟩
      rw [h] at hrec; dsimp only at hrec
      simp only [Option.map_some]
      have h1 : x.reverse ++ b :: accX = (b :: x).reverse ++ accX := by simp
      rw [h1] at hrec
      exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVParseBudget (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (w s2 : List Bool) : ∀ (rest accB : List Bool),
    match decodeBitPair rest with
    | none =>
      ∃ aux, (∑ i : Fin 6, (aux i).length) ≤ w.length + s2.length + accB.length + rest.length ∧
        RIn (verifFinTM2 tm eIn eOut).step
          (mkVCfg tm eIn eOut .parseBudget [] (mkV6 w [] s2 accB [] rest))
          (some (mkVCfg tm eIn eOut (.clearStk 0) [] aux))
          (rest.length + 1)
    | some (budget, pref) =>
      RIn (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .parseBudget [] (mkV6 w [] s2 accB [] rest))
        (some (mkVCfg tm eIn eOut .chkPref [] (mkV6 w [] s2 (budget.reverse ++ accB) [] pref)))
        (rest.length + 1)
  | [], accB => by
    simp only [decodeBitPair]
    refine ⟨mkV6 w [] s2 accB [] [], ?_, RIn.one ?_⟩
    · rw [sum_mkV6_len]; simp
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      rfl
  | false :: pref, accB => by
    simp only [decodeBitPair, List.reverse_nil, List.nil_append]
    refine (RIn.one ?_).mono (by simp)
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
      List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, cond_false]
    rfl
  | [true], accB => by
    simp only [decodeBitPair]
    refine ⟨mkV6 w [] s2 accB [] [], ?_, (RIn.one ?_).mono (by simp)⟩
    · rw [sum_mkV6_len]; simp
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
        List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false, Option.getD_some]
      rfl
  | true :: b :: rest, accB => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .parseBudget [] (mkV6 w [] s2 accB [] (true :: b :: rest))) =
        some (mkVCfg tm eIn eOut .parseBudget [] (mkV6 w [] s2 (b :: accB) [] rest)) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, mkV6_3, update_mkVStk_inr, upd_mkV6_5, upd_mkV6_3,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVParseBudget tm eIn eOut w s2 rest (b :: accB)
    simp only [decodeBitPair]
    cases h : decodeBitPair rest with
    | none =>
      rw [h] at hrec; dsimp only at hrec
      obtain ⟨aux, hlen, hrun⟩ := hrec
      exact ⟨aux, by simp at hlen ⊢; omega, (RIn.one hstep).tr hrun |>.mono (by simp; omega)⟩
    | some p' =>
      rcases p' with ⟨bgt, prf⟩
      rw [h] at hrec; dsimp only at hrec
      simp only [Option.map_some]
      have h1 : bgt.reverse ++ b :: accB = (b :: bgt).reverse ++ accB := by simp
      rw [h1] at hrec
      exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVChkPref (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (s2 : List Bool) : ∀ (pref w brem accW : List Bool),
    if pref <+: w ∧ pref.length ≤ brem.length then
      RIn (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .chkPref [] (mkV6 w [] s2 brem accW pref))
        (some (mkVCfg tm eIn eOut .chkLen []
          (mkV6 (w.drop pref.length) [] s2 (brem.drop pref.length) (pref.reverse ++ accW) [])))
        (pref.length + 1)
    else
      ∃ aux, (∑ i : Fin 6, (aux i).length) ≤
          s2.length + w.length + brem.length + accW.length + pref.length ∧
        RIn (verifFinTM2 tm eIn eOut).step
          (mkVCfg tm eIn eOut .chkPref [] (mkV6 w [] s2 brem accW pref))
          (some (mkVCfg tm eIn eOut (.clearStk 0) [] aux))
          (pref.length + 1)
  | [], w, brem, accW => by
    simp only [List.nil_prefix, List.length_nil, Nat.zero_le, and_self, ↓reduceIte,
      List.drop_zero, List.reverse_nil, List.nil_append, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_5, update_mkVStk_inr, upd_mkV6_5,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | pb :: ps, [], brem, accW => by
    have hno : ¬ (pb :: ps <+: ([] : List Bool) ∧ (pb :: ps).length ≤ brem.length) := by
      rintro ⟨⟨t, ht⟩, _⟩; cases ht
    simp only [hno, ↓reduceIte]
    refine ⟨mkV6 [] [] s2 brem accW ps, ?_, (RIn.one ?_).mono (by simp)⟩
    · rw [sum_mkV6_len]; simp
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_5, mkV6_0, update_mkVStk_inr, upd_mkV6_5, upd_mkV6_0,
        List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false]
      rfl
  | pb :: ps, wb :: ws, brem, accW => by
    by_cases hbw : pb = wb
    · subst hbw
      cases brem with
      | nil =>
        have hno : ¬ (pb :: ps <+: pb :: ws ∧ (pb :: ps).length ≤ ([] : List Bool).length) := by
          simp
        simp only [hno, ↓reduceIte]
        refine ⟨mkV6 ws [] s2 [] accW ps, ?_, (RIn.one ?_).mono (by simp)⟩
        · rw [sum_mkV6_len]; simp; omega
        · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
            mkVStk_inr, mkV6_5, mkV6_0, mkV6_3, update_mkVStk_inr, upd_mkV6_5, upd_mkV6_0, upd_mkV6_3,
            List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
            Option.isSome_some, Option.isSome_none, beq_self_eq_true, ↓reduceIte,
            cond_true, cond_false]
          rfl
      | cons bh brest =>
        have hstep : (verifFinTM2 tm eIn eOut).step
            (mkVCfg tm eIn eOut .chkPref [] (mkV6 (pb :: ws) [] s2 (bh :: brest) accW (pb :: ps))) =
            some (mkVCfg tm eIn eOut .chkPref [] (mkV6 ws [] s2 brest (pb :: accW) ps)) := by
          simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
            mkVStk_inr, mkV6_5, mkV6_0, mkV6_3, mkV6_4,
            update_mkVStk_inr, upd_mkV6_5, upd_mkV6_0, upd_mkV6_3, upd_mkV6_4,
            List.head?_cons, List.tail_cons, Option.isSome_some, beq_self_eq_true, ↓reduceIte,
            cond_true, Option.getD_some]
          rfl
        have hrec := evalsVChkPref tm eIn eOut s2 ps ws brest (pb :: accW)
        have hiff : (pb :: ps <+: pb :: ws ∧ (pb :: ps).length ≤ (bh :: brest).length) ↔
            (ps <+: ws ∧ ps.length ≤ brest.length) := by
          simp [List.cons_prefix_cons]
        by_cases hc : ps <+: ws ∧ ps.length ≤ brest.length
        · have hc' : pb :: ps <+: pb :: ws ∧ (pb :: ps).length ≤ (bh :: brest).length := hiff.2 hc
          simp only [hc, hc', and_self, ↓reduceIte] at hrec ⊢
          have h1 : ps.reverse ++ pb :: accW = (pb :: ps).reverse ++ accW := by simp
          rw [h1] at hrec
          simpa only [List.length_cons, List.drop_succ_cons] using
            ((RIn.one hstep).tr hrec |>.mono (by omega))
        · have hc' : ¬ (pb :: ps <+: pb :: ws ∧ (pb :: ps).length ≤ (bh :: brest).length) :=
            fun h => hc (hiff.1 h)
          simp only [hc, hc', ↓reduceIte] at hrec ⊢
          obtain ⟨aux, hlen, hrun⟩ := hrec
          exact ⟨aux, by simp at hlen ⊢; omega, (RIn.one hstep).tr hrun |>.mono (by simp; omega)⟩
    · have hno : ¬ (pb :: ps <+: wb :: ws ∧ (pb :: ps).length ≤ brem.length) := by
        rintro ⟨hpre, _⟩
        exact hbw ((List.cons_prefix_cons.1 hpre).1)
      simp only [hno, ↓reduceIte]
      have hbeq : ((some pb : Option Bool) == some wb) = false := by
        cases pb <;> cases wb <;> simp_all
      refine ⟨mkV6 ws [] s2 brem accW ps, ?_, (RIn.one ?_).mono (by simp)⟩
      · rw [sum_mkV6_len]; simp; omega
      · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
          mkVStk_inr, mkV6_5, mkV6_0, update_mkVStk_inr, upd_mkV6_5, upd_mkV6_0,
          List.head?_cons, List.tail_cons, Option.isSome_some, hbeq, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_none, cond_true, cond_false]
        rfl

private lemma evalsVChkLen (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (s2 : List Bool) : ∀ (w brem accW : List Bool),
    if w.length ≤ brem.length then
      RIn (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .chkLen [] (mkV6 w [] s2 brem accW []))
        (some (mkVCfg tm eIn eOut .clearBudget []
          (mkV6 [] [] s2 (brem.drop w.length) (w.reverse ++ accW) [])))
        (w.length + 1)
    else
      ∃ aux, (∑ i : Fin 6, (aux i).length) ≤
          s2.length + w.length + brem.length + accW.length ∧
        RIn (verifFinTM2 tm eIn eOut).step
          (mkVCfg tm eIn eOut .chkLen [] (mkV6 w [] s2 brem accW []))
          (some (mkVCfg tm eIn eOut (.clearStk 0) [] aux))
          (brem.length + 1)
  | [], brem, accW => by
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.reverse_nil,
      List.nil_append, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_0, update_mkVStk_inr, upd_mkV6_0,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | wb :: ws, [], accW => by
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    refine ⟨mkV6 ws [] s2 [] accW [], ?_, RIn.one ?_⟩
    · rw [sum_mkV6_len]; simp; omega
    · simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_0, mkV6_3, update_mkVStk_inr, upd_mkV6_0, upd_mkV6_3,
        List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false]
      rfl
  | wb :: ws, bh :: brest, accW => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .chkLen [] (mkV6 (wb :: ws) [] s2 (bh :: brest) accW [])) =
        some (mkVCfg tm eIn eOut .chkLen [] (mkV6 ws [] s2 brest (wb :: accW) [])) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_0, mkV6_3, mkV6_4, update_mkVStk_inr, upd_mkV6_0, upd_mkV6_3, upd_mkV6_4,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVChkLen tm eIn eOut s2 ws brest (wb :: accW)
    by_cases hle : ws.length ≤ brest.length
    · have hle' : (wb :: ws).length ≤ (bh :: brest).length := by simp; omega
      simp only [hle, hle', ↓reduceIte] at hrec ⊢
      have h1 : ws.reverse ++ wb :: accW = (wb :: ws).reverse ++ accW := by simp
      rw [h1] at hrec
      simpa only [List.length_cons, List.drop_succ_cons] using
        ((RIn.one hstep).tr hrec |>.mono (by omega))
    · have hle' : ¬ (wb :: ws).length ≤ (bh :: brest).length := by simp; omega
      simp only [hle, hle', ↓reduceIte] at hrec ⊢
      obtain ⟨aux, hlen, hrun⟩ := hrec
      exact ⟨aux, by simp at hlen ⊢; omega, (RIn.one hstep).tr hrun |>.mono (by simp; omega)⟩

private lemma evalsVClearBudget (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (s2 s4 : List Bool) : ∀ (brem : List Bool),
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut .clearBudget [] (mkV6 [] [] s2 brem s4 []))
      (some (mkVCfg tm eIn eOut .emitW [] (mkV6 [] [] s2 [] s4 [])))
      (brem.length + 1)
  | [] => by
    simp only [List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_3, update_mkVStk_inr, upd_mkV6_3,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | bh :: rest => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .clearBudget [] (mkV6 [] [] s2 (bh :: rest) s4 [])) =
        some (mkVCfg tm eIn eOut .clearBudget [] (mkV6 [] [] s2 rest s4 [])) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_3, update_mkVStk_inr, upd_mkV6_3,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    exact (RIn.one hstep).tr (evalsVClearBudget tm eIn eOut s2 s4 rest) |>.mono (by simp; omega)

private lemma evalsVEmitW (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (s2 : List Bool) : ∀ (wrev acc : List Bool),
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut .emitW (List.map eIn acc) (mkV6 [] [] s2 [] wrev []))
      (some (mkVCfg tm eIn eOut .emitX (List.map eIn (false :: (wrev.reverse ++ acc)))
        (mkV6 [] [] s2 [] [] [])))
      (wrev.length + 1)
  | [], acc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_4, mkVStk_inl_k0, update_mkVStk_inr, upd_mkV6_4, update_mkVStk_inl_k0,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, List.map_cons]
    rfl
  | b :: rest, acc => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .emitW (List.map eIn acc) (mkV6 [] [] s2 [] (b :: rest) [])) =
        some (mkVCfg tm eIn eOut .emitW (List.map eIn (b :: acc)) (mkV6 [] [] s2 [] rest [])) := by
      simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_4, mkVStk_inl_k0, update_mkVStk_inr, upd_mkV6_4, update_mkVStk_inl_k0,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, List.map_cons]
      rfl
    have hrec := evalsVEmitW tm eIn eOut s2 rest (b :: acc)
    have h1 : rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsVEmitX (tm : FinTM2) (eIn : Bool → tm.Γ tm.k₀) (eOut : Bool → tm.Γ tm.k₁)
    (w : List Bool) : ∀ (xrev xacc : List Bool),
    RIn (verifFinTM2 tm eIn eOut).step
      (mkVCfg tm eIn eOut .emitX (List.map eIn (encodeBitsWithEnd xacc ++ w)) (mkV6 [] [] xrev [] [] []))
      (some (embedVCfg tm eIn eOut
        (initList tm (List.map eIn (encodeBitsWithEnd (xrev.reverse ++ xacc) ++ w)))))
      (xrev.length + 1)
  | [], xacc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
      mkVStk_inr, mkV6_2, update_mkVStk_inr, upd_mkV6_2,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      embedVCfg, initList, Option.map_some]
    congr 2; funext k
    cases k with
    | inl k' =>
      by_cases h : k' = tm.k₀
      · subst h; simp [mkVStk, liftVStk]
      · simp [mkVStk, liftVStk, h]
    | inr i => fin_cases i <;> rfl
  | b :: rest, xacc => by
    have hstep : (verifFinTM2 tm eIn eOut).step
        (mkVCfg tm eIn eOut .emitX (List.map eIn (encodeBitsWithEnd xacc ++ w))
          (mkV6 [] [] (b :: rest) [] [] [])) =
        some (mkVCfg tm eIn eOut .emitX (List.map eIn (encodeBitsWithEnd (b :: xacc) ++ w))
          (mkV6 [] [] rest [] [] [])) := by
      simp only [encodeBitsWithEnd, List.cons_append, List.map_cons,
        FinTM2.step, mkVCfg, verifFinTM2, TM2.step, verifMachine, TM2.stepAux,
        mkVStk_inr, mkV6_2, mkVStk_inl_k0, update_mkVStk_inr, upd_mkV6_2, update_mkVStk_inl_k0,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsVEmitX tm eIn eOut w rest (b :: xacc)
    have h1 : rest.reverse ++ b :: xacc = (b :: rest).reverse ++ xacc := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma V_ext_isPolyTimeVerifier (R : List Bool × List Bool → Bool)
    (hR : IsPolyTimeVerifier R) : IsPolyTimeVerifier (V_ext R) := by
  obtain ⟨MR⟩ := hR
  let eIn : Bool → MR.tm.Γ MR.tm.k₀ := MR.inputAlphabet.invFun
  let eOut : Bool → MR.tm.Γ MR.tm.k₁ := MR.outputAlphabet.invFun
  let tm' : FinTM2 := verifFinTM2 MR.tm eIn eOut
  let P : Polynomial ℕ := MR.time + 12 * Polynomial.X + Polynomial.C 30
  refine ⟨{
    tm := tm'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := MR.outputAlphabet
    time := P
    outputsFun := fun zw => by
      rcases zw with ⟨z, w⟩
      let encLen := (encodeBitPair (z, w)).length
      have hencLen : encLen = 2 * z.length + 1 + w.length := encodeBitPair_length z w
      have hPeval : P.eval encLen = MR.time.eval encLen + 12 * encLen + 30 := by
        dsimp only [P]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hrun : RIn tm'.step
          (initList tm' (List.map (Equiv.refl Bool).invFun (encodeBitPair (z, w))))
          (some (haltList tm' (List.map MR.outputAlphabet.invFun (encodeBool (V_ext R (z, w))))))
          (P.eval encLen) := by
        have hinit : initList tm' (List.map (Equiv.refl Bool).invFun (encodeBitPair (z, w))) =
            mkVCfg MR.tm eIn eOut .parseZ [] (mkV6 (encodeBitsWithEnd z ++ w) [] [] [] [] []) := by
          simp only [initList, mkVCfg, tm', verifFinTM2]
          congr 1; funext k
          cases k with
          | inl k' =>
            by_cases h : k' = MR.tm.k₀
            · subst h; simp [mkVStk]
            · simp [mkVStk, h]
          | inr i => fin_cases i <;> simp [mkVStk, mkV6, encodeBitPair]
        rw [hinit]
        have h1 := evalsVParseZ MR.tm eIn eOut w z []
        simp only [List.append_nil] at h1
        have h2 := evalsVRevZ MR.tm eIn eOut w z.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
        have h3 := evalsVParseX MR.tm eIn eOut w z []
        unfold V_ext
        cases hx : decodeBitPair z with
        | none =>
          rw [hx] at h3; dsimp only at h3
          obtain ⟨aux, hauxlen, h3'⟩ := h3
          have hrej := evalsVReject MR.tm eIn eOut aux
          have hgoal : List.map MR.outputAlphabet.invFun (encodeBool false) = [eOut false] := rfl
          rw [hgoal]
          refine (((h1.tr h2).tr h3').tr hrej).mono ?_
          rw [hPeval]; simp at hauxlen; omega
        | some xr =>
          rcases xr with ⟨x, rest⟩
          dsimp only
          rw [hx] at h3; dsimp only at h3
          simp only [List.append_nil] at h3
          have hxlen := decodeBitPair_length z hx
          have h4 := evalsVParseBudget MR.tm eIn eOut w x.reverse rest []
          cases hb : decodeBitPair rest with
          | none =>
            rw [hb] at h4; dsimp only at h4
            obtain ⟨aux, hauxlen, h4'⟩ := h4
            have hrej := evalsVReject MR.tm eIn eOut aux
            have hgoal : List.map MR.outputAlphabet.invFun (encodeBool false) = [eOut false] := rfl
            rw [hgoal]
            refine ((((h1.tr h2).tr h3).tr h4').tr hrej).mono ?_
            rw [hPeval]; simp at hauxlen; omega
          | some bp =>
            rcases bp with ⟨budget, pref⟩
            dsimp only
            rw [hb] at h4; dsimp only at h4
            simp only [List.append_nil] at h4
            have hblen := decodeBitPair_length rest hb
            have h5 := evalsVChkPref MR.tm eIn eOut x.reverse pref w budget.reverse []
            by_cases hcp : pref <+: w ∧ pref.length ≤ budget.reverse.length
            · simp only [hcp, List.append_nil] at h5
              have h6 := evalsVChkLen MR.tm eIn eOut x.reverse
                (w.drop pref.length) (budget.reverse.drop pref.length) pref.reverse
              by_cases hcl : (w.drop pref.length).length ≤ (budget.reverse.drop pref.length).length
              · simp only [hcl, ↓reduceIte] at h6
                have hwb : w.length ≤ budget.length := by
                  simp only [List.length_drop, List.length_reverse] at hcl hcp; omega
                have hpw : pref <+: w := hcp.1
                have hwrev : (w.drop pref.length).reverse ++ pref.reverse = w.reverse := by
                  obtain ⟨tail, rfl⟩ := hpw
                  simp
                rw [hwrev] at h6
                have h7 := evalsVClearBudget MR.tm eIn eOut x.reverse w.reverse
                  ((budget.reverse.drop pref.length).drop (w.drop pref.length).length)
                have h8 := evalsVEmitW MR.tm eIn eOut x.reverse w.reverse []
                simp only [List.map_nil, List.reverse_reverse, List.append_nil,
                  List.length_reverse] at h8
                have h9 := evalsVEmitX MR.tm eIn eOut w x.reverse []
                simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_reverse,
                  List.append_nil, List.length_reverse] at h9
                have hM := MR.outputsFun (x, w)
                have hMlen : (encodeBitPair (x, w)).length ≤ encLen := by
                  rw [encodeBitPair_length]; omega
                have h10 : RIn tm'.step
                    (embedVCfg MR.tm eIn eOut (initList MR.tm (List.map eIn (encodeBitsWithEnd x ++ w))))
                    (some (haltList tm' (List.map MR.outputAlphabet.invFun (encodeBool (R (x, w))))))
                    (MR.time.eval encLen) := by
                  refine ⟨hM.steps, hM.steps_le_m.trans (poly_eval_mono MR.time hMlen), ?_⟩
                  rw [iter_embedVCfg]
                  have hMe := hM.evals_in_steps
                  change Option.map (embedVCfg MR.tm eIn eOut)
                    ((flip bind MR.tm.step)^[hM.steps]
                      (some (initList MR.tm (List.map MR.inputAlphabet.invFun (encodeBitPair (x, w)))))) = _
                  rw [hMe]
                  simp only [Option.map_some, haltList_embedVCfg]
                  rfl
                have hdec : (decide (w.length ≤ budget.length) && decide (pref <+: w) && R (x, w)) =
                    R (x, w) := by
                  rw [decide_eq_true hwb, decide_eq_true hpw]; simp
                rw [hdec]
                refine (((((((((h1.tr h2).tr h3).tr h4).tr h5).tr h6).tr h7).tr h8).tr h9).tr h10).mono ?_
                rw [hPeval]
                simp only [List.length_drop, List.length_reverse]
                omega
              · simp only [hcl, ↓reduceIte] at h6
                obtain ⟨aux, hauxlen, h6'⟩ := h6
                have hrej := evalsVReject MR.tm eIn eOut aux
                have hwb : ¬ (w.length ≤ budget.length) := by
                  simp only [List.length_drop, List.length_reverse] at hcl hcp; omega
                have hdec : (decide (w.length ≤ budget.length) && decide (pref <+: w) && R (x, w)) =
                    false := by
                  rw [decide_eq_false hwb]; simp
                rw [hdec]
                have hgoal : List.map MR.outputAlphabet.invFun (encodeBool false) = [eOut false] := rfl
                rw [hgoal]
                refine ((((((h1.tr h2).tr h3).tr h4).tr h5).tr h6').tr hrej).mono ?_
                rw [hPeval]
                simp only [List.length_drop, List.length_reverse] at hauxlen ⊢
                omega
            · simp only [hcp, ↓reduceIte] at h5
              obtain ⟨aux, hauxlen, h5'⟩ := h5
              have hrej := evalsVReject MR.tm eIn eOut aux
              have hdec : (decide (w.length ≤ budget.length) && decide (pref <+: w) && R (x, w)) =
                  false := by
                by_cases hpw : pref <+: w
                · have hwb : ¬ (w.length ≤ budget.length) := by
                    have hle : pref.length ≤ w.length := hpw.length_le
                    simp only [List.length_reverse] at hcp
                    have hnp : ¬ pref.length ≤ budget.length := fun h => hcp ⟨hpw, h⟩
                    omega
                  rw [decide_eq_false hwb]; simp
                · rw [decide_eq_false hpw]; simp
              rw [hdec]
              have hgoal : List.map MR.outputAlphabet.invFun (encodeBool false) = [eOut false] := rfl
              rw [hgoal]
              refine (((((h1.tr h2).tr h3).tr h4).tr h5').tr hrej).mono ?_
              rw [hPeval]
              simp only [List.length_reverse, List.length_nil] at hauxlen
              omega
      exact ⟨⟨Classical.choose hrun, (Classical.choose_spec hrun).2⟩, (Classical.choose_spec hrun).1⟩ }⟩

private lemma L_ext_mem_NPClass (R : List Bool × List Bool → Bool) (hR : IsPolyTimeVerifier R) :
    L_ext R ∈ NPClass := by
  refine ⟨Polynomial.X, V_ext R, V_ext_isPolyTimeVerifier R hR, fun z => ?_⟩
  simp [L_ext, Polynomial.eval_X]


/-! ### Part 2: Reusable submachine embedding & search TM2 `findTM` -/

inductive FPhase
  | parseX
  | parseB
  | extEmitPref
  | extRestPref
  | extEmitB
  | extRestB
  | extEmitX
  | extRestX
  | afterExt
  | afterExtInit
  | afterExtLoop
  | rEmitPref
  | rRestPref
  | rEmitX
  | rRestX
  | afterR
  | decK
  | winClear2
  | winClear3
  | winClear5
  | winEmit
  | loseClear (idx : Fin 4)
  deriving DecidableEq

instance : Fintype FPhase :=
  Fintype.ofEquiv (Fin 21 ⊕ Fin 4)
    { toFun := fun
        | .inl i =>
          match i.val with
          | 0 => .parseX
          | 1 => .parseB
          | 2 => .extEmitPref
          | 3 => .extRestPref
          | 4 => .extEmitB
          | 5 => .extRestB
          | 6 => .extEmitX
          | 7 => .extRestX
          | 8 => .afterExt
          | 9 => .afterExtInit
          | 10 => .afterExtLoop
          | 11 => .rEmitPref
          | 12 => .rRestPref
          | 13 => .rEmitX
          | 14 => .rRestX
          | 15 => .afterR
          | 16 => .decK
          | 17 => .winClear2
          | 18 => .winClear3
          | 19 => .winClear5
          | _ => .winEmit
        | .inr i => .loseClear i
      invFun := fun
        | .parseX => .inl 0
        | .parseB => .inl 1
        | .extEmitPref => .inl 2
        | .extRestPref => .inl 3
        | .extEmitB => .inl 4
        | .extRestB => .inl 5
        | .extEmitX => .inl 6
        | .extRestX => .inl 7
        | .afterExt => .inl 8
        | .afterExtInit => .inl 9
        | .afterExtLoop => .inl 10
        | .rEmitPref => .inl 11
        | .rRestPref => .inl 12
        | .rEmitX => .inl 13
        | .rRestX => .inl 14
        | .afterR => .inl 15
        | .decK => .inl 16
        | .winClear2 => .inl 17
        | .winClear3 => .inl 18
        | .winClear5 => .inl 19
        | .winEmit => .inl 20
        | .loseClear i => .inr i
      left_inv := fun x => by
        rcases x with i | i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun
        | .parseX | .parseB | .extEmitPref | .extRestPref | .extEmitB | .extRestB
        | .extEmitX | .extRestX | .afterExt | .afterExtInit | .afterExtLoop
        | .rEmitPref | .rRestPref | .rEmitX | .rRestX | .afterR | .decK
        | .winClear2 | .winClear3 | .winClear5 | .winEmit | .loseClear _ => rfl }

private abbrev FindK (KR KE : Type) := KR ⊕ KE ⊕ Fin 8
private abbrev FindΓ {KR KE : Type} (ΓR : KR → Type) (ΓE : KE → Type) : FindK KR KE → Type
  | .inl k => ΓR k
  | .inr (.inl k) => ΓE k
  | .inr (.inr _) => Bool
private abbrev FindΛ (ΛR ΛE : Type) := FPhase ⊕ ΛR ⊕ ΛE
private abbrev Findσ (σR σE : Type) := Option Bool × σR × σE

private def embedRStmt {KR KE ΛR ΛE σR σE : Type} {ΓR : KR → Type} {ΓE : KE → Type} :
    TM2.Stmt ΓR ΛR σR → TM2.Stmt (FindΓ ΓR ΓE) (FindΛ ΛR ΛE) (Findσ σR σE)
  | .push k f q => .push (.inl k) (fun v => f v.2.1) (embedRStmt q)
  | .peek k f q => .peek (.inl k) (fun v o => (v.1, f v.2.1 o, v.2.2)) (embedRStmt q)
  | .pop k f q => .pop (.inl k) (fun v o => (v.1, f v.2.1 o, v.2.2)) (embedRStmt q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (embedRStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (embedRStmt q₁) (embedRStmt q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl .afterR)

private def embedEStmt {KR KE ΛR ΛE σR σE : Type} {ΓR : KR → Type} {ΓE : KE → Type} :
    TM2.Stmt ΓE ΛE σE → TM2.Stmt (FindΓ ΓR ΓE) (FindΛ ΛR ΛE) (Findσ σR σE)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.2) (embedEStmt q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (embedEStmt q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (embedEStmt q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (embedEStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (embedEStmt q₁) (embedEStmt q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl .afterExt)

private def loseIdx (i : Fin 4) : Fin 8 := ⟨i.val + 2, by omega⟩

private def loseNext (i : Fin 4) : Option FPhase :=
  if h : i.val + 1 < 4 then some (.loseClear ⟨i.val + 1, h⟩) else none

private def findMachine (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool) :
    FindΛ tmR.Λ tmE.Λ → TM2.Stmt (FindΓ tmR.Γ tmE.Γ) (FindΛ tmR.Λ tmE.Λ) (Findσ tmR.σ tmE.σ)
  | .inr (.inl l) => embedRStmt (tmR.m l)
  | .inr (.inr l) => embedEStmt (tmE.m l)
  | .inl .parseX =>
      .pop (.inr (.inr 0)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => v.1.getD false)
            (.pop (.inr (.inr 0)) (fun v o => (o, v.2))
              (.branch (fun v => v.1.isSome)
                (.push (.inr (.inr 2)) (fun v => v.1.getD false)
                  (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseX)))
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.loseClear 0)))))
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseB)))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.loseClear 0))))
  | .inl .parseB =>
      .pop (.inr (.inr 0)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 3)) (fun v => v.1.getD false)
            (.push (.inr (.inr 5)) (fun _ => false)
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl .parseB))))
          (.push (.inr (.inr 7)) (fun _ => false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitPref))))
  | .inl .extEmitPref =>
      .pop (.inr (.inr 4)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inl tmE.k₀)) (fun v => eEIn (v.1.getD false))
            (.push (.inr (.inr 6)) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitPref))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestPref)))
  | .inl .extRestPref =>
      .pop (.inr (.inr 6)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 4)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestPref)))
          (.push (.inr (.inl tmE.k₀)) (fun _ => eEIn false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitB))))
  | .inl .extEmitB =>
      .pop (.inr (.inr 3)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inl tmE.k₀)) (fun v => eEIn (v.1.getD false))
            (.push (.inr (.inl tmE.k₀)) (fun _ => eEIn true)
              (.push (.inr (.inr 6)) (fun v => v.1.getD false)
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitB)))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestB)))
  | .inl .extRestB =>
      .pop (.inr (.inr 6)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 3)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestB)))
          (.push (.inr (.inl tmE.k₀)) (fun _ => eEIn false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitX))))
  | .inl .extEmitX =>
      .pop (.inr (.inr 2)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inl tmE.k₀)) (fun v => eEIn (v.1.getD false))
            (.push (.inr (.inl tmE.k₀)) (fun _ => eEIn true)
              (.push (.inr (.inr 6)) (fun v => v.1.getD false)
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitX)))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestX)))
  | .inl .extRestX =>
      .pop (.inr (.inr 6)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 2)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extRestX)))
          (.load (fun _ => (none, tmR.initialState, tmE.initialState))
            (.goto fun _ => .inr (.inr tmE.main))))
  | .inl .afterExt =>
      .pop (.inr (.inr 7)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.getD false)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .afterExtLoop))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .afterExtInit)))
  | .inl .afterExtInit =>
      .pop (.inr (.inl tmE.k₁)) (fun v o => (o.map eEOut, v.2))
        (.branch (fun v => v.1.getD false)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rEmitPref))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.loseClear 0))))
  | .inl .afterExtLoop =>
      .pop (.inr (.inl tmE.k₁)) (fun v o => (o.map eEOut, v.2))
        (.push (.inr (.inr 4)) (fun v => !(v.1.getD false))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rEmitPref)))
  | .inl .rEmitPref =>
      .pop (.inr (.inr 4)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl tmR.k₀) (fun v => eRIn (v.1.getD false))
            (.push (.inr (.inr 6)) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rEmitPref))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rRestPref)))
  | .inl .rRestPref =>
      .pop (.inr (.inr 6)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 4)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rRestPref)))
          (.push (.inl tmR.k₀) (fun _ => eRIn false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rEmitX))))
  | .inl .rEmitX =>
      .pop (.inr (.inr 2)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl tmR.k₀) (fun v => eRIn (v.1.getD false))
            (.push (.inl tmR.k₀) (fun _ => eRIn true)
              (.push (.inr (.inr 6)) (fun v => v.1.getD false)
                (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rEmitX)))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rRestX)))
  | .inl .rRestX =>
      .pop (.inr (.inr 6)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 2)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .rRestX)))
          (.load (fun _ => (none, tmR.initialState, tmE.initialState))
            (.goto fun _ => .inr (.inl tmR.main))))
  | .inl .afterR =>
      .pop (.inl tmR.k₁) (fun v o => (o.map eROut, v.2))
        (.branch (fun v => v.1.getD false)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear2))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .decK)))
  | .inl .decK =>
      .pop (.inr (.inr 5)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 7)) (fun _ => true)
            (.push (.inr (.inl tmE.k₀)) (fun _ => eEIn false)
              (.load (fun v => (none, v.2)) (.goto fun _ => .inl .extEmitPref))))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.loseClear 0))))
  | .inl .winClear2 =>
      .pop (.inr (.inr 2)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear2))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear3)))
  | .inl .winClear3 =>
      .pop (.inr (.inr 3)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear3))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear5)))
  | .inl .winClear5 =>
      .pop (.inr (.inr 5)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winClear5))
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winEmit)))
  | .inl .winEmit =>
      .pop (.inr (.inr 4)) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr 1)) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => .inl .winEmit)))
          (.push (.inr (.inr 1)) (fun _ => true)
            (.load (fun _ => (none, tmR.initialState, tmE.initialState)) .halt)))
  | .inl (.loseClear idx) =>
      .pop (.inr (.inr (loseIdx idx))) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => .inl (.loseClear idx)))
          (match loseNext idx with
            | some nxt => .load (fun v => (none, v.2)) (.goto fun _ => .inl nxt)
            | none => .load (fun _ => (none, tmR.initialState, tmE.initialState)) .halt))

private abbrev findFinTM2 (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool) : FinTM2 :=
  letI := tmR.kDecidableEq
  letI := tmR.kFin
  letI := tmR.ΛFin
  letI := tmR.σFin
  letI := tmE.kDecidableEq
  letI := tmE.kFin
  letI := tmE.ΛFin
  letI := tmE.σFin
  { K := FindK tmR.K tmE.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := .inr (.inr 0)
    k₁ := .inr (.inr 1)
    Γ := FindΓ tmR.Γ tmE.Γ
    Λ := FindΛ tmR.Λ tmE.Λ
    main := .inl .parseX
    ΛFin := inferInstance
    σ := Findσ tmR.σ tmE.σ
    initialState := (none, tmR.initialState, tmE.initialState)
    σFin := inferInstance
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := findMachine tmR tmE eRIn eROut eEIn eEOut }

private def mkFStk (tmR tmE : FinTM2)
    (sR : ∀ k, List (tmR.Γ k)) (sE : ∀ k, List (tmE.Γ k)) (aux : Fin 8 → List Bool) :
    ∀ k : FindK tmR.K tmE.K, List (FindΓ tmR.Γ tmE.Γ k)
  | .inl k => sR k
  | .inr (.inl k) => sE k
  | .inr (.inr i) => aux i

private def emptyStk (tm : FinTM2) : ∀ k, List (tm.Γ k) := fun _ => []

private def singleStk (tm : FinTM2) (k₀ : tm.K) (xs : List (tm.Γ k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => if h : k = k₀ then h ▸ xs else []

private lemma singleStk_self (tm : FinTM2) (k₀ : tm.K) (xs : List (tm.Γ k₀)) :
    singleStk tm k₀ xs k₀ = xs := by simp [singleStk]

private lemma singleStk_nil (tm : FinTM2) (k₀ : tm.K) :
    singleStk tm k₀ [] = emptyStk tm := by
  funext k; by_cases h : k = k₀
  · subst h; simp [singleStk, emptyStk]
  · simp [singleStk, emptyStk, h]

private lemma update_singleStk_self (tm : FinTM2) (k₀ : tm.K) (xs ys : List (tm.Γ k₀)) :
    Function.update (singleStk tm k₀ xs) k₀ ys = singleStk tm k₀ ys := by
  funext k; by_cases h : k = k₀
  · subst h; simp [Function.update, singleStk]
  · simp [Function.update, singleStk, h]

private def mkFCfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (ph : FPhase) (sR : ∀ k, List (tmR.Γ k)) (sE : ∀ k, List (tmE.Γ k))
    (aux : Fin 8 → List Bool) :
    (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).Cfg :=
  { l := some (.inl ph), var := (none, tmR.initialState, tmE.initialState),
    stk := mkFStk tmR tmE sR sE aux }

private def mkF8 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : Fin 8 → List Bool :=
  ![s0, s1, s2, s3, s4, s5, s6, s7]

private lemma mkF8_0 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 0 = s0 := rfl
private lemma mkF8_1 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 1 = s1 := rfl
private lemma mkF8_2 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 2 = s2 := rfl
private lemma mkF8_3 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 3 = s3 := rfl
private lemma mkF8_4 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 4 = s4 := rfl
private lemma mkF8_5 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 5 = s5 := rfl
private lemma mkF8_6 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 6 = s6 := rfl
private lemma mkF8_7 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : mkF8 s0 s1 s2 s3 s4 s5 s6 s7 7 = s7 := rfl

private lemma upd_mkF8_0 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 0 x = mkF8 x s1 s2 s3 s4 s5 s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_1 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 1 x = mkF8 s0 x s2 s3 s4 s5 s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_2 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 2 x = mkF8 s0 s1 x s3 s4 s5 s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_3 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 3 x = mkF8 s0 s1 s2 x s4 s5 s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_4 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 4 x = mkF8 s0 s1 s2 s3 x s5 s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_5 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 5 x = mkF8 s0 s1 s2 s3 s4 x s6 s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_6 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 6 x = mkF8 s0 s1 s2 s3 s4 s5 x s7 := by funext i; fin_cases i <;> rfl
private lemma upd_mkF8_7 (s0 s1 s2 s3 s4 s5 s6 s7 x : List Bool) :
    Function.update (mkF8 s0 s1 s2 s3 s4 s5 s6 s7) 7 x = mkF8 s0 s1 s2 s3 s4 s5 s6 x := by funext i; fin_cases i <;> rfl

private lemma mkFStk_inl (tmR tmE : FinTM2) sR sE aux (k : tmR.K) :
    mkFStk tmR tmE sR sE aux (.inl k) = sR k := rfl
private lemma mkFStk_inr_inl (tmR tmE : FinTM2) sR sE aux (k : tmE.K) :
    mkFStk tmR tmE sR sE aux (.inr (.inl k)) = sE k := rfl
private lemma mkFStk_inr_inr (tmR tmE : FinTM2) sR sE aux (i : Fin 8) :
    mkFStk tmR tmE sR sE aux (.inr (.inr i)) = aux i := rfl

private lemma update_mkFStk_inl (tmR tmE : FinTM2) sR sE aux (k : tmR.K) (v : List (tmR.Γ k)) :
    Function.update (mkFStk tmR tmE sR sE aux) (.inl k) v =
      mkFStk tmR tmE (Function.update sR k v) sE aux := by
  funext x; rcases x with x | x | i
  · by_cases h : x = k
    · subst h; simp [Function.update, mkFStk]
    · simp [Function.update, mkFStk, h]
  · simp [Function.update, mkFStk]
  · simp [Function.update, mkFStk]

private lemma update_mkFStk_inr_inl (tmR tmE : FinTM2) sR sE aux (k : tmE.K) (v : List (tmE.Γ k)) :
    Function.update (mkFStk tmR tmE sR sE aux) (.inr (.inl k)) v =
      mkFStk tmR tmE sR (Function.update sE k v) aux := by
  funext x; rcases x with x | x | i
  · simp [Function.update, mkFStk]
  · by_cases h : x = k
    · subst h; simp [Function.update, mkFStk]
    · simp [Function.update, mkFStk, h]
  · simp [Function.update, mkFStk]

private lemma update_mkFStk_inr_inr (tmR tmE : FinTM2) sR sE aux (i : Fin 8) (v : List Bool) :
    Function.update (mkFStk tmR tmE sR sE aux) (.inr (.inr i)) v =
      mkFStk tmR tmE sR sE (Function.update aux i v) := by
  funext x; rcases x with x | x | j
  · simp [Function.update, mkFStk]
  · simp [Function.update, mkFStk]
  · by_cases h : j = i
    · subst h; simp [Function.update, mkFStk]
    · simp [Function.update, mkFStk, h]

/-! ### Reusable submachine simulation lemmas (`embedR` and `embedE`) -/

private def embedRCfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) (c : tmR.Cfg) :
    (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).Cfg :=
  { l := some (match c.l with | some l => .inr (.inl l) | none => .inl .afterR)
    var := (none, c.var, tmE.initialState)
    stk := mkFStk tmR tmE c.stk (emptyStk tmE) aux }

private lemma stepAux_embedRStmt (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool)
    (q : TM2.Stmt tmR.Γ tmR.Λ tmR.σ) (v : tmR.σ) (S : ∀ k, List (tmR.Γ k)) :
    TM2.stepAux (embedRStmt q) (none, v, tmE.initialState) (mkFStk tmR tmE S (emptyStk tmE) aux) =
      embedRCfg tmR tmE eRIn eROut eEIn eEOut aux (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [embedRStmt, TM2.stepAux, mkFStk_inl, update_mkFStk_inl]
    exact ih v _
  | peek k f q ih =>
    simp only [embedRStmt, TM2.stepAux, mkFStk_inl]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [embedRStmt, TM2.stepAux, mkFStk_inl, update_mkFStk_inl]
    exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [embedRStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedRStmt, TM2.stepAux]
    cases f v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto f => rfl
  | halt => rfl

private lemma step_embedRCfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) {c c' : tmR.Cfg} (hstep : tmR.step c = some c') :
    (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (embedRCfg tmR tmE eRIn eROut eEIn eEOut aux c) =
      some (embedRCfg tmR tmE eRIn eROut eEIn eEOut aux c') := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some l =>
      simp only [FinTM2.step, TM2.step] at hstep
      injection hstep with hstep
      subst hstep
      simp only [FinTM2.step, TM2.step, embedRCfg, findFinTM2, findMachine]
      exact congrArg some (stepAux_embedRStmt tmR tmE eRIn eROut eEIn eEOut aux (tmR.m l) v S)

private lemma iter_embedRCfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) : ∀ (n : ℕ) (c c' : tmR.Cfg),
    (flip bind tmR.step)^[n] (some c) = some c' →
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (embedRCfg tmR tmE eRIn eROut eEIn eEOut aux c)
      (some (embedRCfg tmR tmE eRIn eROut eEIn eEOut aux c')) n
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; exact RIn.refl _
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tmR.step)^[n] (tmR.step c) = some c' at h
    cases hs : tmR.step c with
    | none =>
      rw [hs] at h
      have hnone : ∀ k, (flip bind tmR.step)^[k] none = none := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := RIn.one (step_embedRCfg tmR tmE eRIn eROut eEIn eEOut aux hs)
      have h2 := iter_embedRCfg tmR tmE eRIn eROut eEIn eEOut aux n c₁ c' h
      exact (h1.tr h2).mono (by omega)

private def embedECfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) (c : tmE.Cfg) :
    (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).Cfg :=
  { l := some (match c.l with | some l => .inr (.inr l) | none => .inl .afterExt)
    var := (none, tmR.initialState, c.var)
    stk := mkFStk tmR tmE (emptyStk tmR) c.stk aux }

private lemma stepAux_embedEStmt (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool)
    (q : TM2.Stmt tmE.Γ tmE.Λ tmE.σ) (v : tmE.σ) (S : ∀ k, List (tmE.Γ k)) :
    TM2.stepAux (embedEStmt q) (none, tmR.initialState, v) (mkFStk tmR tmE (emptyStk tmR) S aux) =
      embedECfg tmR tmE eRIn eROut eEIn eEOut aux (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [embedEStmt, TM2.stepAux, mkFStk_inr_inl, update_mkFStk_inr_inl]
    exact ih v _
  | peek k f q ih =>
    simp only [embedEStmt, TM2.stepAux, mkFStk_inr_inl]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [embedEStmt, TM2.stepAux, mkFStk_inr_inl, update_mkFStk_inr_inl]
    exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [embedEStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedEStmt, TM2.stepAux]
    cases f v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto f => rfl
  | halt => rfl

private lemma step_embedECfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) {c c' : tmE.Cfg} (hstep : tmE.step c = some c') :
    (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (embedECfg tmR tmE eRIn eROut eEIn eEOut aux c) =
      some (embedECfg tmR tmE eRIn eROut eEIn eEOut aux c') := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some l =>
      simp only [FinTM2.step, TM2.step] at hstep
      injection hstep with hstep
      subst hstep
      simp only [FinTM2.step, TM2.step, embedECfg, findFinTM2, findMachine]
      exact congrArg some (stepAux_embedEStmt tmR tmE eRIn eROut eEIn eEOut aux (tmE.m l) v S)

private lemma iter_embedECfg (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (aux : Fin 8 → List Bool) : ∀ (n : ℕ) (c c' : tmE.Cfg),
    (flip bind tmE.step)^[n] (some c) = some c' →
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (embedECfg tmR tmE eRIn eROut eEIn eEOut aux c)
      (some (embedECfg tmR tmE eRIn eROut eEIn eEOut aux c')) n
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; exact RIn.refl _
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tmE.step)^[n] (tmE.step c) = some c' at h
    cases hs : tmE.step c with
    | none =>
      rw [hs] at h
      have hnone : ∀ k, (flip bind tmE.step)^[k] none = none := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := RIn.one (step_embedECfg tmR tmE eRIn eROut eEIn eEOut aux hs)
      have h2 := iter_embedECfg tmR tmE eRIn eROut eEIn eEOut aux n c₁ c' h
      exact (h1.tr h2).mono (by omega)

/-! ### Phase execution lemmas for `findTM` -/

private lemma evalsFParseX (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (budget : List Bool) : ∀ (x accX : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseX (emptyStk tmR) (emptyStk tmE)
        (mkF8 (encodeBitsWithEnd x ++ budget) [] accX [] [] [] [] []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseB (emptyStk tmR) (emptyStk tmE)
        (mkF8 budget [] (x.reverse ++ accX) [] [] [] [] [])))
      (x.length + 1)
  | [], accX => by
    simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_0, update_mkFStk_inr_inr, upd_mkF8_0,
      List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, cond_false]
    rfl
  | b :: rest, accX => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseX (emptyStk tmR) (emptyStk tmE)
          (mkF8 (encodeBitsWithEnd (b :: rest) ++ budget) [] accX [] [] [] [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseX (emptyStk tmR) (emptyStk tmE)
          (mkF8 (encodeBitsWithEnd rest ++ budget) [] (b :: accX) [] [] [] [] [])) := by
      simp only [encodeBitsWithEnd, List.cons_append, FinTM2.step, mkFCfg, findFinTM2,
        TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_0, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_0, upd_mkF8_2,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsFParseX tmR tmE eRIn eROut eEIn eEOut budget rest (b :: accX)
    have h1 : rest.reverse ++ b :: accX = (b :: rest).reverse ++ accX := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsFParseB (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 : List Bool) : ∀ (bgt accB : List Bool) (nk : ℕ),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseB (emptyStk tmR) (emptyStk tmE)
        (mkF8 bgt [] s2 accB [] (List.replicate nk false) [] []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitPref (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] s2 (bgt.reverse ++ accB) [] (List.replicate (bgt.length + nk) false) [] [false])))
      (bgt.length + 1)
  | [], accB, nk => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_0, mkF8_7, update_mkFStk_inr_inr, upd_mkF8_0, upd_mkF8_7,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, accB, nk => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseB (emptyStk tmR) (emptyStk tmE)
          (mkF8 (b :: rest) [] s2 accB [] (List.replicate nk false) [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .parseB (emptyStk tmR) (emptyStk tmE)
          (mkF8 rest [] s2 (b :: accB) [] (List.replicate (nk + 1) false) [] [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_0, mkF8_3, mkF8_5,
        update_mkFStk_inr_inr, upd_mkF8_0, upd_mkF8_3, upd_mkF8_5,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
        List.replicate_succ]
      rfl
    have hrec := evalsFParseB tmR tmE eRIn eROut eEIn eEOut s2 rest (b :: accB) (nk + 1)
    have h1 : rest.reverse ++ b :: accB = (b :: rest).reverse ++ accB := by simp
    have h2 : rest.length + (nk + 1) = (b :: rest).length + nk := by simp; omega
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtEmitPref (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s3 s5 s7 : List Bool) : ∀ (s4 s6 acc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitPref (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn acc))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestPref (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (s4.reverse ++ acc)))
        (mkF8 [] [] s2 s3 [] s5 (s4.reverse ++ s6) s7)))
      (s4.length + 1)
  | [], s6, acc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_4, update_mkFStk_inr_inr, upd_mkF8_4,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s6, acc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitPref (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn acc))
          (mkF8 [] [] s2 s3 (b :: rest) s5 s6 s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitPref (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn (b :: acc)))
          (mkF8 [] [] s2 s3 rest s5 (b :: s6) s7)) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkFStk_inr_inl, mkF8_4, mkF8_6, singleStk_self,
        update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_4, upd_mkF8_6,
        update_singleStk_self, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some, List.map_cons]
      rfl
    have hrec := evalsExtEmitPref tmR tmE eRIn eROut eEIn eEOut s2 s3 s5 s7 rest (b :: s6) (b :: acc)
    have h1 : rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc := by simp
    have h2 : rest.reverse ++ b :: s6 = (b :: rest).reverse ++ s6 := by simp
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtRestPref (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s3 s5 s7 acc : List Bool) : ∀ (s6 s4 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestPref (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn acc))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitB (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (false :: acc)))
        (mkF8 [] [] s2 s3 (s6.reverse ++ s4) s5 [] s7)))
      (s6.length + 1)
  | [], s4 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkFStk_inr_inl, mkF8_6, singleStk_self,
      update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_6, update_singleStk_self,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, List.map_cons]
    rfl
  | b :: rest, s4 => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestPref (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn acc))
          (mkF8 [] [] s2 s3 s4 s5 (b :: rest) s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestPref (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn acc))
          (mkF8 [] [] s2 s3 (b :: s4) s5 rest s7)) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_6, mkF8_4, update_mkFStk_inr_inr, upd_mkF8_6, upd_mkF8_4,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsExtRestPref tmR tmE eRIn eROut eEIn eEOut s2 s3 s5 s7 acc rest (b :: s4)
    have h1 : rest.reverse ++ b :: s4 = (b :: rest).reverse ++ s4 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtEmitB (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s4 s5 s7 tail : List Bool) : ∀ (s3 s6 bacc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitB (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd bacc ++ tail)))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestB (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd (s3.reverse ++ bacc) ++ tail)))
        (mkF8 [] [] s2 [] s4 s5 (s3.reverse ++ s6) s7)))
      (s3.length + 1)
  | [], s6, bacc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_3, update_mkFStk_inr_inr, upd_mkF8_3,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s6, bacc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitB (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd bacc ++ tail)))
          (mkF8 [] [] s2 (b :: rest) s4 s5 s6 s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitB (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd (b :: bacc) ++ tail)))
          (mkF8 [] [] s2 rest s4 s5 (b :: s6) s7)) := by
      simp only [encodeBitsWithEnd, List.cons_append, List.map_cons,
        FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkFStk_inr_inl, mkF8_3, mkF8_6, singleStk_self,
        update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_3, upd_mkF8_6,
        update_singleStk_self, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some]
      rfl
    have hrec := evalsExtEmitB tmR tmE eRIn eROut eEIn eEOut s2 s4 s5 s7 tail rest (b :: s6) (b :: bacc)
    have h1 : rest.reverse ++ b :: bacc = (b :: rest).reverse ++ bacc := by simp
    have h2 : rest.reverse ++ b :: s6 = (b :: rest).reverse ++ s6 := by simp
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtRestB (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s4 s5 s7 acc : List Bool) : ∀ (s6 s3 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestB (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn acc))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitX (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (false :: acc)))
        (mkF8 [] [] s2 (s6.reverse ++ s3) s4 s5 [] s7)))
      (s6.length + 1)
  | [], s3 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkFStk_inr_inl, mkF8_6, singleStk_self,
      update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_6, update_singleStk_self,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, List.map_cons]
    rfl
  | b :: rest, s3 => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestB (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn acc))
          (mkF8 [] [] s2 s3 s4 s5 (b :: rest) s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestB (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn acc))
          (mkF8 [] [] s2 (b :: s3) s4 s5 rest s7)) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_6, mkF8_3, update_mkFStk_inr_inr, upd_mkF8_6, upd_mkF8_3,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsExtRestB tmR tmE eRIn eROut eEIn eEOut s2 s4 s5 s7 acc rest (b :: s3)
    have h1 : rest.reverse ++ b :: s3 = (b :: rest).reverse ++ s3 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtEmitX (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s3 s4 s5 s7 tail : List Bool) : ∀ (s2 s6 xacc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitX (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd xacc ++ tail)))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestX (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd (s2.reverse ++ xacc) ++ tail)))
        (mkF8 [] [] [] s3 s4 s5 (s2.reverse ++ s6) s7)))
      (s2.length + 1)
  | [], s6, xacc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_2,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s6, xacc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitX (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd xacc ++ tail)))
          (mkF8 [] [] (b :: rest) s3 s4 s5 s6 s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extEmitX (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn (encodeBitsWithEnd (b :: xacc) ++ tail)))
          (mkF8 [] [] rest s3 s4 s5 (b :: s6) s7)) := by
      simp only [encodeBitsWithEnd, List.cons_append, List.map_cons,
        FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkFStk_inr_inl, mkF8_2, mkF8_6, singleStk_self,
        update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_2, upd_mkF8_6,
        update_singleStk_self, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some]
      rfl
    have hrec := evalsExtEmitX tmR tmE eRIn eROut eEIn eEOut s3 s4 s5 s7 tail rest (b :: s6) (b :: xacc)
    have h1 : rest.reverse ++ b :: xacc = (b :: rest).reverse ++ xacc := by simp
    have h2 : rest.reverse ++ b :: s6 = (b :: rest).reverse ++ s6 := by simp
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsExtRestX (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s3 s4 s5 s7 inp : List Bool) : ∀ (s6 s2 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestX (emptyStk tmR)
        (singleStk tmE tmE.k₀ (List.map eEIn inp))
        (mkF8 [] [] s2 s3 s4 s5 s6 s7))
      (some (embedECfg tmR tmE eRIn eROut eEIn eEOut
        (mkF8 [] [] (s6.reverse ++ s2) s3 s4 s5 [] s7)
        (initList tmE (List.map eEIn inp))))
      (s6.length + 1)
  | [], s2 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_6, update_mkFStk_inr_inr, upd_mkF8_6,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, embedECfg, initList]
    congr 2; funext k; rcases k with k | k | i
    · rfl
    · by_cases h : k = tmE.k₀
      · subst h; simp [mkFStk, singleStk]
      · simp [mkFStk, singleStk, h]
    · fin_cases i <;> rfl
  | b :: rest, s2 => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestX (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn inp))
          (mkF8 [] [] s2 s3 s4 s5 (b :: rest) s7)) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .extRestX (emptyStk tmR)
          (singleStk tmE tmE.k₀ (List.map eEIn inp))
          (mkF8 [] [] (b :: s2) s3 s4 s5 rest s7)) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_6, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_6, upd_mkF8_2,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsExtRestX tmR tmE eRIn eROut eEIn eEOut s3 s4 s5 s7 inp rest (b :: s2)
    have h1 : rest.reverse ++ b :: s2 = (b :: rest).reverse ++ s2 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsREmitPref (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s3 s5 : List Bool) : ∀ (s4 s6 acc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitPref
        (singleStk tmR tmR.k₀ (List.map eRIn acc)) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 s6 []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestPref
        (singleStk tmR tmR.k₀ (List.map eRIn (s4.reverse ++ acc))) (emptyStk tmE)
        (mkF8 [] [] s2 s3 [] s5 (s4.reverse ++ s6) [])))
      (s4.length + 1)
  | [], s6, acc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_4, update_mkFStk_inr_inr, upd_mkF8_4,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s6, acc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitPref
          (singleStk tmR tmR.k₀ (List.map eRIn acc)) (emptyStk tmE)
          (mkF8 [] [] s2 s3 (b :: rest) s5 s6 [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitPref
          (singleStk tmR tmR.k₀ (List.map eRIn (b :: acc))) (emptyStk tmE)
          (mkF8 [] [] s2 s3 rest s5 (b :: s6) [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkFStk_inl, mkF8_4, mkF8_6, singleStk_self,
        update_mkFStk_inr_inr, update_mkFStk_inl, upd_mkF8_4, upd_mkF8_6,
        update_singleStk_self, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some, List.map_cons]
      rfl
    have hrec := evalsREmitPref tmR tmE eRIn eROut eEIn eEOut s2 s3 s5 rest (b :: s6) (b :: acc)
    have h1 : rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc := by simp
    have h2 : rest.reverse ++ b :: s6 = (b :: rest).reverse ++ s6 := by simp
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsRRestPref (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s3 s5 acc : List Bool) : ∀ (s6 s4 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestPref
        (singleStk tmR tmR.k₀ (List.map eRIn acc)) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 s6 []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitX
        (singleStk tmR tmR.k₀ (List.map eRIn (false :: acc))) (emptyStk tmE)
        (mkF8 [] [] s2 s3 (s6.reverse ++ s4) s5 [] [])))
      (s6.length + 1)
  | [], s4 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkFStk_inl, mkF8_6, singleStk_self,
      update_mkFStk_inr_inr, update_mkFStk_inl, upd_mkF8_6, update_singleStk_self,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, List.map_cons]
    rfl
  | b :: rest, s4 => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestPref
          (singleStk tmR tmR.k₀ (List.map eRIn acc)) (emptyStk tmE)
          (mkF8 [] [] s2 s3 s4 s5 (b :: rest) [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestPref
          (singleStk tmR tmR.k₀ (List.map eRIn acc)) (emptyStk tmE)
          (mkF8 [] [] s2 s3 (b :: s4) s5 rest [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_6, mkF8_4, update_mkFStk_inr_inr, upd_mkF8_6, upd_mkF8_4,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsRRestPref tmR tmE eRIn eROut eEIn eEOut s2 s3 s5 acc rest (b :: s4)
    have h1 : rest.reverse ++ b :: s4 = (b :: rest).reverse ++ s4 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsREmitX (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s3 s4 s5 tail : List Bool) : ∀ (s2 s6 xacc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitX
        (singleStk tmR tmR.k₀ (List.map eRIn (encodeBitsWithEnd xacc ++ tail))) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 s6 []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestX
        (singleStk tmR tmR.k₀ (List.map eRIn (encodeBitsWithEnd (s2.reverse ++ xacc) ++ tail))) (emptyStk tmE)
        (mkF8 [] [] [] s3 s4 s5 (s2.reverse ++ s6) [])))
      (s2.length + 1)
  | [], s6, xacc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_2,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | b :: rest, s6, xacc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitX
          (singleStk tmR tmR.k₀ (List.map eRIn (encodeBitsWithEnd xacc ++ tail))) (emptyStk tmE)
          (mkF8 [] [] (b :: rest) s3 s4 s5 s6 [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rEmitX
          (singleStk tmR tmR.k₀ (List.map eRIn (encodeBitsWithEnd (b :: xacc) ++ tail))) (emptyStk tmE)
          (mkF8 [] [] rest s3 s4 s5 (b :: s6) [])) := by
      simp only [encodeBitsWithEnd, List.cons_append, List.map_cons,
        FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkFStk_inl, mkF8_2, mkF8_6, singleStk_self,
        update_mkFStk_inr_inr, update_mkFStk_inl, upd_mkF8_2, upd_mkF8_6,
        update_singleStk_self, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some]
      rfl
    have hrec := evalsREmitX tmR tmE eRIn eROut eEIn eEOut s3 s4 s5 tail rest (b :: s6) (b :: xacc)
    have h1 : rest.reverse ++ b :: xacc = (b :: rest).reverse ++ xacc := by simp
    have h2 : rest.reverse ++ b :: s6 = (b :: rest).reverse ++ s6 := by simp
    rw [h1, h2] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsRRestX (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s3 s4 s5 inp : List Bool) : ∀ (s6 s2 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestX
        (singleStk tmR tmR.k₀ (List.map eRIn inp)) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 s6 []))
      (some (embedRCfg tmR tmE eRIn eROut eEIn eEOut
        (mkF8 [] [] (s6.reverse ++ s2) s3 s4 s5 [] [])
        (initList tmR (List.map eRIn inp))))
      (s6.length + 1)
  | [], s2 => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_6, update_mkFStk_inr_inr, upd_mkF8_6,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, embedRCfg, initList]
    congr 2; funext k; rcases k with k | k | i
    · by_cases h : k = tmR.k₀
      · subst h; simp [mkFStk, singleStk]
      · simp [mkFStk, singleStk, h]
    · rfl
    · fin_cases i <;> rfl
  | b :: rest, s2 => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestX
          (singleStk tmR tmR.k₀ (List.map eRIn inp)) (emptyStk tmE)
          (mkF8 [] [] s2 s3 s4 s5 (b :: rest) [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .rRestX
          (singleStk tmR tmR.k₀ (List.map eRIn inp)) (emptyStk tmE)
          (mkF8 [] [] (b :: s2) s3 s4 s5 rest [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_6, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_6, upd_mkF8_2,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsRRestX tmR tmE eRIn eROut eEIn eEOut s3 s4 s5 inp rest (b :: s2)
    have h1 : rest.reverse ++ b :: s2 = (b :: rest).reverse ++ s2 := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsWinClear2 (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s3 s4 s5 : List Bool) : ∀ (s2 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear2 (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 [] []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear3 (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] [] s3 s4 s5 [] [])))
      (s2.length + 1)
  | [] => by
    simp only [List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_2,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | bh :: rest => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear2 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] (bh :: rest) s3 s4 s5 [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear2 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] rest s3 s4 s5 [] [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_2, update_mkFStk_inr_inr, upd_mkF8_2,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    exact (RIn.one hstep).tr (evalsWinClear2 tmR tmE eRIn eROut eEIn eEOut s3 s4 s5 rest)
      |>.mono (by simp; omega)

private lemma evalsWinClear3 (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s4 s5 : List Bool) : ∀ (s3 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear3 (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] [] s3 s4 s5 [] []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear5 (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] [] [] s4 s5 [] [])))
      (s3.length + 1)
  | [] => by
    simp only [List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_3, update_mkFStk_inr_inr, upd_mkF8_3,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | bh :: rest => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear3 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] [] (bh :: rest) s4 s5 [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear3 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] [] rest s4 s5 [] [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_3, update_mkFStk_inr_inr, upd_mkF8_3,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    exact (RIn.one hstep).tr (evalsWinClear3 tmR tmE eRIn eROut eEIn eEOut s4 s5 rest)
      |>.mono (by simp; omega)

private lemma evalsWinClear5 (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s4 : List Bool) : ∀ (s5 : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear5 (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] [] [] s4 s5 [] []))
      (some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winEmit (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] [] [] s4 [] [] [])))
      (s5.length + 1)
  | [] => by
    simp only [List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_5, update_mkFStk_inr_inr, upd_mkF8_5,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | bh :: rest => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear5 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] [] [] s4 (bh :: rest) [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winClear5 (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] [] [] [] s4 rest [] [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_5, update_mkFStk_inr_inr, upd_mkF8_5,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    exact (RIn.one hstep).tr (evalsWinClear5 tmR tmE eRIn eROut eEIn eEOut s4 rest)
      |>.mono (by simp; omega)

private lemma evalsWinEmit (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool) :
    ∀ (s4 acc : List Bool),
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winEmit (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] acc [] [] s4 [] [] []))
      (some (haltList (findFinTM2 tmR tmE eRIn eROut eEIn eEOut) (true :: (s4.reverse ++ acc))))
      (s4.length + 1)
  | [], acc => by
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    refine RIn.one ?_
    simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
      mkFStk_inr_inr, mkF8_4, mkF8_1, update_mkFStk_inr_inr, upd_mkF8_4, upd_mkF8_1,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, haltList]
    congr 2; funext k; rcases k with k | k | i
    · rfl
    · rfl
    · fin_cases i <;> rfl
  | b :: rest, acc => by
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winEmit (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] acc [] [] (b :: rest) [] [] [])) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut .winEmit (emptyStk tmR) (emptyStk tmE)
          (mkF8 [] (b :: acc) [] [] rest [] [] [])) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, mkF8_4, mkF8_1, update_mkFStk_inr_inr, upd_mkF8_4, upd_mkF8_1,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
      rfl
    have hrec := evalsWinEmit tmR tmE eRIn eROut eEIn eEOut rest (b :: acc)
    have h1 : rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc := by simp
    rw [h1] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsLoseClear (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (idx : Fin 4) (aux : Fin 8 → List Bool)
    (h0 : aux 0 = []) (h1 : aux 1 = []) (h6 : aux 6 = []) (h7 : aux 7 = [])
    (hprev : ∀ j : Fin 4, j.val < idx.val → aux (loseIdx j) = []) :
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut (.loseClear idx) (emptyStk tmR) (emptyStk tmE) aux)
      (match loseNext idx with
        | some nxt => some (mkFCfg tmR tmE eRIn eROut eEIn eEOut nxt (emptyStk tmR) (emptyStk tmE)
            (Function.update aux (loseIdx idx) []))
        | none => some (haltList (findFinTM2 tmR tmE eRIn eROut eEIn eEOut) []))
      ((aux (loseIdx idx)).length + 1) := by
  generalize hL : aux (loseIdx idx) = L
  induction L generalizing aux with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    cases hnxt : loseNext idx with
    | some nxt =>
      refine RIn.one ?_
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, hL, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
        update_mkFStk_inr_inr, hnxt]
      rfl
    | none =>
      refine RIn.one ?_
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, hL, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
        update_mkFStk_inr_inr, hnxt, haltList]
      have hidx3 : idx = 3 := Fin.ext (by
        unfold loseNext at hnxt
        split_ifs at hnxt with h
        have := idx.isLt; omega)
      subst hidx3
      have h2 : aux 2 = [] := hprev 0 (by decide)
      have h3 : aux 3 = [] := hprev 1 (by decide)
      have h4 : aux 4 = [] := hprev 2 (by decide)
      simp only [loseIdx]
      congr 2; funext k; rcases k with k | k | i
      · rfl
      · rfl
      · fin_cases i <;> simp [mkFStk, Function.update, h0, h1, h2, h3, h4, h6, h7]
  | cons b bs ih =>
    have hstep : (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
        (mkFCfg tmR tmE eRIn eROut eEIn eEOut (.loseClear idx) (emptyStk tmR) (emptyStk tmE) aux) =
        some (mkFCfg tmR tmE eRIn eROut eEIn eEOut (.loseClear idx) (emptyStk tmR) (emptyStk tmE)
          (Function.update aux (loseIdx idx) bs)) := by
      simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
        mkFStk_inr_inr, hL, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        update_mkFStk_inr_inr]
      rfl
    have hne0 : (0 : Fin 8) ≠ loseIdx idx := by intro h; have := congrArg Fin.val h; simp [loseIdx] at this
    have hne1 : (1 : Fin 8) ≠ loseIdx idx := by intro h; have := congrArg Fin.val h; simp [loseIdx] at this
    have hne6 : (6 : Fin 8) ≠ loseIdx idx := by intro h; have := congrArg Fin.val h; simp [loseIdx] at this; omega
    have hne7 : (7 : Fin 8) ≠ loseIdx idx := by intro h; have := congrArg Fin.val h; simp [loseIdx] at this; omega
    have hrec := ih (Function.update aux (loseIdx idx) bs)
      (by rw [Function.update_of_ne hne0]; exact h0)
      (by rw [Function.update_of_ne hne1]; exact h1)
      (by rw [Function.update_of_ne hne6]; exact h6)
      (by rw [Function.update_of_ne hne7]; exact h7)
      (fun j hj => by
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [loseIdx] at this; omega)]
        exact hprev j hj)
      (Function.update_self (loseIdx idx) bs aux)
    rw [Function.update_idem] at hrec
    exact (RIn.one hstep).tr hrec |>.mono (by simp; omega)

private lemma evalsLoseAll (tmR tmE : FinTM2)
    (eRIn : Bool → tmR.Γ tmR.k₀) (eROut : tmR.Γ tmR.k₁ → Bool)
    (eEIn : Bool → tmE.Γ tmE.k₀) (eEOut : tmE.Γ tmE.k₁ → Bool)
    (s2 s3 s4 s5 : List Bool) :
    RIn (findFinTM2 tmR tmE eRIn eROut eEIn eEOut).step
      (mkFCfg tmR tmE eRIn eROut eEIn eEOut (.loseClear 0) (emptyStk tmR) (emptyStk tmE)
        (mkF8 [] [] s2 s3 s4 s5 [] []))
      (some (haltList (findFinTM2 tmR tmE eRIn eROut eEIn eEOut) []))
      (s2.length + s3.length + s4.length + s5.length + 4) := by
  have h0 := evalsLoseClear tmR tmE eRIn eROut eEIn eEOut 0 (mkF8 [] [] s2 s3 s4 s5 [] [])
    rfl rfl rfl rfl (fun j hj => by omega)
  have h1 := evalsLoseClear tmR tmE eRIn eROut eEIn eEOut 1 (mkF8 [] [] [] s3 s4 s5 [] [])
    rfl rfl rfl rfl (fun j hj => by have : j = 0 := Fin.ext (by omega); subst this; rfl)
  have h2 := evalsLoseClear tmR tmE eRIn eROut eEIn eEOut 2 (mkF8 [] [] [] [] s4 s5 [] [])
    rfl rfl rfl rfl (fun j hj => by fin_cases j <;> simp_all [loseIdx, mkF8])
  have h3 := evalsLoseClear tmR tmE eRIn eROut eEIn eEOut 3 (mkF8 [] [] [] [] [] s5 [] [])
    rfl rfl rfl rfl (fun j hj => by fin_cases j <;> simp_all [loseIdx, mkF8])
  simp only [loseNext, loseIdx, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
    show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, show (⟨3, by omega⟩ : Fin 8) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 8) = 4 from rfl, show (⟨5, by omega⟩ : Fin 8) = 5 from rfl,
    upd_mkF8_2, upd_mkF8_3, upd_mkF8_4,
    mkF8_2, mkF8_3, mkF8_4, mkF8_5] at h0 h1 h2 h3
  exact (((h0.tr h1).tr h2).tr h3).mono (by omega)

/-! ### High-level call lemmas (`callExt` and `callR` and `evalsFindLoop`) -/

private lemma evalsCallExt (R : List Bool × List Bool → Bool)
    (MR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (ME : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (x budget pref : List Bool) (k : ℕ) (extra : List Bool) (tag : Bool) :
    let eRIn := MR.inputAlphabet.invFun
    let eROut := MR.outputAlphabet.toFun
    let eEIn := ME.inputAlphabet.invFun
    let eEOut := ME.outputAlphabet.toFun
    let inp := encodeBitPair (x, encodeBitPair (budget, pref ++ extra))
    RIn (findFinTM2 MR.tm ME.tm eRIn eROut eEIn eEOut).step
      (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .extEmitPref (emptyStk MR.tm)
        (singleStk ME.tm ME.tm.k₀ (List.map eEIn extra))
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [tag]))
      (some (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterExt (emptyStk MR.tm)
        (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inp)])
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [tag])))
      (ME.time.eval inp.length + 2 * pref.length + 2 * budget.length + 2 * x.length + 6) := by
  intro eRIn eROut eEIn eEOut inp
  have h1 := evalsExtEmitPref MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse budget.reverse (List.replicate k false) [tag] pref.reverse [] extra
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
  have h2 := evalsExtRestPref MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse budget.reverse (List.replicate k false) [tag] (pref ++ extra) pref []
  simp only [List.append_nil] at h2
  have h3 := evalsExtEmitB MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse pref.reverse (List.replicate k false) [tag] (pref ++ extra) budget.reverse [] []
  simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h3
  have h4 := evalsExtRestB MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse pref.reverse (List.replicate k false) [tag]
    (encodeBitsWithEnd budget ++ (pref ++ extra)) budget []
  simp only [List.append_nil] at h4
  have h5 := evalsExtEmitX MR.tm ME.tm eRIn eROut eEIn eEOut
    budget.reverse pref.reverse (List.replicate k false) [tag]
    (encodeBitsWithEnd budget ++ (pref ++ extra)) x.reverse [] []
  simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h5
  have h6 := evalsExtRestX MR.tm ME.tm eRIn eROut eEIn eEOut
    budget.reverse pref.reverse (List.replicate k false) [tag]
    (encodeBitsWithEnd x ++ (encodeBitsWithEnd budget ++ (pref ++ extra))) x []
  simp only [List.append_nil] at h6
  have hME := ME.outputsFun inp
  have hinp : encodeBitsWithEnd x ++ (encodeBitsWithEnd budget ++ (pref ++ extra)) = inp := by
    simp [inp, encodeBitPair]
  rw [hinp] at h6
  have h7 := iter_embedECfg MR.tm ME.tm eRIn eROut eEIn eEOut
    (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [tag])
    hME.steps
    (initList ME.tm (List.map eEIn inp))
    (haltList ME.tm (List.map ME.outputAlphabet.invFun (encodeBool (L_ext R inp))))
    hME.evals_in_steps
  have heq : embedECfg MR.tm ME.tm eRIn eROut eEIn eEOut
      (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [tag])
      (haltList ME.tm (List.map ME.outputAlphabet.invFun (encodeBool (L_ext R inp)))) =
      mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterExt (emptyStk MR.tm)
        (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inp)])
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [tag]) := by
    simp only [embedECfg, mkFCfg, haltList, encodeBool, pure, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j | i
    · rfl
    · by_cases h : j = ME.tm.k₁
      · subst h; simp [mkFStk, singleStk]
      · simp [mkFStk, singleStk, h]
    · rfl
  rw [heq] at h7
  have hsteps := hME.steps_le_m
  simp only [id_eq] at hsteps
  exact ((((((h1.tr h2).tr h3).tr h4).tr h5).tr h6).tr h7).mono (by omega)

private lemma evalsCallR (R : List Bool × List Bool → Bool)
    (MR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (ME : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (x budget pref : List Bool) (k : ℕ) :
    let eRIn := MR.inputAlphabet.invFun
    let eROut := MR.outputAlphabet.toFun
    let eEIn := ME.inputAlphabet.invFun
    let eEOut := ME.outputAlphabet.toFun
    let inp := encodeBitPair (x, pref)
    RIn (findFinTM2 MR.tm ME.tm eRIn eROut eEIn eEOut).step
      (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .rEmitPref (emptyStk MR.tm) (emptyStk ME.tm)
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] []))
      (some (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterR
        (singleStk MR.tm MR.tm.k₁ [MR.outputAlphabet.invFun (R (x, pref))]) (emptyStk ME.tm)
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [])))
      (MR.time.eval inp.length + 2 * pref.length + 2 * x.length + 4) := by
  intro eRIn eROut eEIn eEOut inp
  have h1 := evalsREmitPref MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse budget.reverse (List.replicate k false) pref.reverse [] []
  simp only [List.map_nil, singleStk_nil, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h1
  have h2 := evalsRRestPref MR.tm ME.tm eRIn eROut eEIn eEOut
    x.reverse budget.reverse (List.replicate k false) pref pref []
  simp only [List.append_nil] at h2
  have h3 := evalsREmitX MR.tm ME.tm eRIn eROut eEIn eEOut
    budget.reverse pref.reverse (List.replicate k false) pref x.reverse [] []
  simp only [encodeBitsWithEnd, List.singleton_append, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h3
  have h4 := evalsRRestX MR.tm ME.tm eRIn eROut eEIn eEOut
    budget.reverse pref.reverse (List.replicate k false)
    (encodeBitsWithEnd x ++ pref) x []
  simp only [List.append_nil] at h4
  have hMR := MR.outputsFun (x, pref)
  have hinp : encodeBitsWithEnd x ++ pref = inp := rfl
  rw [hinp] at h4
  have h5 := iter_embedRCfg MR.tm ME.tm eRIn eROut eEIn eEOut
    (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [])
    hMR.steps
    (initList MR.tm (List.map eRIn inp))
    (haltList MR.tm (List.map MR.outputAlphabet.invFun (encodeBool (R (x, pref)))))
    hMR.evals_in_steps
  have heq : embedRCfg MR.tm ME.tm eRIn eROut eEIn eEOut
      (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [])
      (haltList MR.tm (List.map MR.outputAlphabet.invFun (encodeBool (R (x, pref))))) =
      mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterR
        (singleStk MR.tm MR.tm.k₁ [MR.outputAlphabet.invFun (R (x, pref))]) (emptyStk ME.tm)
        (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] []) := by
    simp only [embedRCfg, mkFCfg, haltList, encodeBool, pure, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j | i
    · by_cases h : j = MR.tm.k₁
      · subst h; simp [mkFStk, singleStk]
      · simp [mkFStk, singleStk, h]
    · rfl
    · rfl
  rw [heq] at h5
  have hsteps := hMR.steps_le_m
  exact ((((h1.tr h2).tr h3).tr h4).tr h5).mono (by dsimp only [inp]; omega)

private lemma evalsFindLoop (R : List Bool × List Bool → Bool)
    (MR : TM2ComputableInPolyTime encodeBitPair encodeBool R)
    (ME : TM2ComputableInPolyTime id encodeBool (L_ext R))
    (x budget : List Bool) :
    ∀ (k : ℕ) (pref : List Bool),
      pref.length + k = budget.length →
      let encLen := (encodeBitPair (x, budget)).length
      let stepCost := MR.time.eval encLen + ME.time.eval (3 * encLen + 3) + 6 * encLen + 16
      RIn (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
        (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun .rEmitPref (emptyStk MR.tm) (emptyStk ME.tm)
          (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] []))
        (some (haltList (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun) (findLoop R x budget k pref)))
        ((k + 1) * stepCost + 2 * encLen + 10)
  | 0, pref, hlen => by
      intro encLen stepCost
      have henc : encLen = 2 * x.length + 1 + budget.length := encodeBitPair_length x budget
      have hcallR := evalsCallR R MR ME x budget pref 0
      have hRlen : (encodeBitPair (x, pref)).length ≤ encLen := by
        rw [encodeBitPair_length]; omega
      have hRm : MR.time.eval (encodeBitPair (x, pref)).length ≤ MR.time.eval encLen :=
        poly_eval_mono MR.time hRlen
      have hstepAfterR : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
          (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun .afterR
            (singleStk MR.tm MR.tm.k₁ [MR.outputAlphabet.invFun (R (x, pref))]) (emptyStk ME.tm)
            (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate 0 false) [] [])) =
          some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun
            (if R (x, pref) then .winClear2 else .decK)
            (emptyStk MR.tm) (emptyStk ME.tm)
            (mkF8 [] [] x.reverse budget.reverse pref.reverse [] [] [])) := by
        simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
          mkFStk_inl, singleStk_self, update_mkFStk_inl, List.head?_cons, List.tail_cons,
          Option.map_some, Option.getD_some,
          update_singleStk_self, singleStk_nil, List.replicate_zero]
        rw [MR.outputAlphabet.right_inv]
        cases R (x, pref) <;> rfl
      unfold findLoop
      by_cases hR : R (x, pref) = true
      · rw [if_pos hR] at hstepAfterR ⊢
        have hc2 := evalsWinClear2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun budget.reverse pref.reverse [] x.reverse
        have hc3 := evalsWinClear3 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse [] budget.reverse
        have hc5 := evalsWinClear5 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse []
        have hwe := evalsWinEmit MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil] at hc2 hc3 hc5 hwe
        exact (((((hcallR.tr (RIn.one hstepAfterR)).tr hc2).tr hc3).tr hc5).tr hwe).mono (by
          dsimp only [stepCost]; omega)
      · rw [if_neg hR] at hstepAfterR ⊢
        have hdec : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
            (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .decK
              (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 [] [] x.reverse budget.reverse pref.reverse [] [] [])) =
            some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun (.loseClear 0)
              (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 [] [] x.reverse budget.reverse pref.reverse [] [] [])) := by
          simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            mkFStk_inr_inr, mkF8_5, update_mkFStk_inr_inr, upd_mkF8_5,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl
        have hlose := evalsLoseAll MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun x.reverse budget.reverse pref.reverse []
        simp only [List.length_reverse, List.length_nil] at hlose
        exact (((hcallR.tr (RIn.one hstepAfterR)).tr (RIn.one hdec)).tr hlose).mono (by
          dsimp only [stepCost]; omega)
  | k + 1, pref, hlen => by
      intro encLen stepCost
      have henc : encLen = 2 * x.length + 1 + budget.length := encodeBitPair_length x budget
      have hcallR := evalsCallR R MR ME x budget pref (k + 1)
      have hRlen : (encodeBitPair (x, pref)).length ≤ encLen := by
        rw [encodeBitPair_length]; omega
      have hRm : MR.time.eval (encodeBitPair (x, pref)).length ≤ MR.time.eval encLen :=
        poly_eval_mono MR.time hRlen
      have hstepAfterR : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
          (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun .afterR
            (singleStk MR.tm MR.tm.k₁ [MR.outputAlphabet.invFun (R (x, pref))]) (emptyStk ME.tm)
            (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate (k + 1) false) [] [])) =
          some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
            ME.inputAlphabet.invFun ME.outputAlphabet.toFun
            (if R (x, pref) then .winClear2 else .decK)
            (emptyStk MR.tm) (emptyStk ME.tm)
            (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate (k + 1) false) [] [])) := by
        simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
          mkFStk_inl, singleStk_self, update_mkFStk_inl, List.head?_cons, List.tail_cons,
          Option.map_some, Option.getD_some,
          update_singleStk_self, singleStk_nil]
        rw [MR.outputAlphabet.right_inv]
        cases R (x, pref) <;> rfl
      unfold findLoop
      by_cases hR : R (x, pref) = true
      · rw [if_pos hR] at hstepAfterR ⊢
        have hc2 := evalsWinClear2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun budget.reverse pref.reverse
          (List.replicate (k + 1) false) x.reverse
        have hc3 := evalsWinClear3 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse
          (List.replicate (k + 1) false) budget.reverse
        have hc5 := evalsWinClear5 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse (List.replicate (k + 1) false)
        have hwe := evalsWinEmit MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
          ME.inputAlphabet.invFun ME.outputAlphabet.toFun pref.reverse []
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
          List.length_replicate] at hc2 hc3 hc5 hwe
        have hstepGe : 1 * stepCost ≤ (k + 1 + 1) * stepCost :=
          Nat.mul_le_mul_right stepCost (by omega)
        exact (((((hcallR.tr (RIn.one hstepAfterR)).tr hc2).tr hc3).tr hc5).tr hwe).mono (by
          dsimp only [stepCost] at hstepGe ⊢; omega)
      · rw [if_neg hR] at hstepAfterR ⊢
        have hdec : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
            (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .decK
              (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate (k + 1) false) [] [])) =
            some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .extEmitPref
              (emptyStk MR.tm) (singleStk ME.tm ME.tm.k₀ (List.map ME.inputAlphabet.invFun [false]))
              (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [true])) := by
          simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            List.replicate_succ, mkFStk_inr_inr, mkFStk_inr_inl, mkF8_5, mkF8_7,
            update_mkFStk_inr_inr, update_mkFStk_inr_inl, upd_mkF8_5, upd_mkF8_7,
            List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
            List.map_cons, List.map_nil]
          have hupd : Function.update (emptyStk ME.tm) ME.tm.k₀ (ME.inputAlphabet.invFun false :: emptyStk ME.tm ME.tm.k₀) =
              singleStk ME.tm ME.tm.k₀ [ME.inputAlphabet.invFun false] := by
            funext j; by_cases hj : j = ME.tm.k₀
            · subst hj; simp [Function.update, emptyStk, singleStk]
            · simp [Function.update, emptyStk, singleStk, hj]
          rw [hupd]
          rfl
        have hcallE := evalsCallExt R MR ME x budget pref k [false] true
        let inpE := encodeBitPair (x, encodeBitPair (budget, pref ++ [false]))
        have hElen : inpE.length ≤ 3 * encLen + 3 := by
          dsimp only [inpE]
          rw [encodeBitPair_length, encodeBitPair_length]
          simp; omega
        have hEm : ME.time.eval inpE.length ≤ ME.time.eval (3 * encLen + 3) :=
          poly_eval_mono ME.time hElen
        have hafterE1 : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
            (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .afterExt (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inpE)])
              (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [true])) =
            some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .afterExtLoop (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inpE)])
              (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [])) := by
          simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            mkFStk_inr_inr, mkF8_7, update_mkFStk_inr_inr, upd_mkF8_7,
            List.head?_cons, List.tail_cons, Option.getD_some, cond_true]
          rfl
        have hafterE2 : (findFinTM2 MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun).step
            (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .afterExtLoop (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inpE)])
              (mkF8 [] [] x.reverse budget.reverse pref.reverse (List.replicate k false) [] [])) =
            some (mkFCfg MR.tm ME.tm MR.inputAlphabet.invFun MR.outputAlphabet.toFun
              ME.inputAlphabet.invFun ME.outputAlphabet.toFun .rEmitPref
              (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 [] [] x.reverse budget.reverse ((!L_ext R inpE) :: pref.reverse)
                (List.replicate k false) [] [])) := by
          simp only [FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            mkFStk_inr_inl, mkFStk_inr_inr, mkF8_4, singleStk_self,
            update_mkFStk_inr_inl, update_mkFStk_inr_inr, upd_mkF8_4,
            List.head?_cons, List.tail_cons, Option.map_some,
            Option.getD_some, update_singleStk_self, singleStk_nil]
          rw [ME.outputAlphabet.right_inv]
          rfl
        have hbit : (!L_ext R inpE) :: pref.reverse = (pref ++ [!L_ext R inpE]).reverse := by simp
        rw [hbit] at hafterE2
        have hrec := evalsFindLoop R MR ME x budget k (pref ++ [!L_ext R inpE]) (by simp; omega)
        have hbr : findLoop R x budget k (pref ++ [!L_ext R inpE]) =
            if L_ext R inpE = true then findLoop R x budget k (pref ++ [false])
            else findLoop R x budget k (pref ++ [true]) := by
          cases L_ext R inpE <;> simp
        rw [hbr] at hrec
        have hchain := (((((hcallR.tr (RIn.one hstepAfterR)).tr (RIn.one hdec)).tr hcallE).tr
          (RIn.one hafterE1)).tr (RIn.one hafterE2)).tr hrec
        refine hchain.mono ?_
        have hmul : (k + 1 + 1) * stepCost = (k + 1) * stepCost + stepCost := by ring
        rw [hmul]
        dsimp only [stepCost, inpE, encLen] at hRm hEm hmul ⊢
        omega

end OpgPVsNpR10H2

theorem OMA.solution : OMA.R_opg_p_vs_np_R10.H2 := by
  intro hPNP R hR
  open OpgPVsNpR10H2 in
  obtain ⟨MR⟩ := hR
  obtain ⟨ME⟩ := hPNP (L_ext R) (L_ext_mem_NPClass R ⟨MR⟩)
  let eRIn := MR.inputAlphabet.invFun
  let eROut := MR.outputAlphabet.toFun
  let eEIn := ME.inputAlphabet.invFun
  let eEOut := ME.outputAlphabet.toFun
  let tm' := findFinTM2 MR.tm ME.tm eRIn eROut eEIn eEOut
  let stepPoly : Polynomial ℕ :=
    MR.time + ME.time.comp (3 * Polynomial.X + Polynomial.C 3) + 6 * Polynomial.X + Polynomial.C 16
  let P : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 2) * stepPoly + 10 * Polynomial.X + Polynomial.C 30
  refine ⟨findFn R, ⟨{
    tm := tm'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P
    outputsFun := fun xb => by
      rcases xb with ⟨x, budget⟩
      let encLen := (encodeBitPair (x, budget)).length
      have henc : encLen = 2 * x.length + 1 + budget.length := encodeBitPair_length x budget
      let stepCost := MR.time.eval encLen + ME.time.eval (3 * encLen + 3) + 6 * encLen + 16
      have hPeval : P.eval encLen = (encLen + 2) * stepCost + 10 * encLen + 30 := by
        dsimp only [P, stepPoly, stepCost]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_X, Polynomial.eval_ofNat]
      have hrun : RIn tm'.step
          (initList tm' (List.map (Equiv.refl Bool).invFun (encodeBitPair (x, budget))))
          (some (haltList tm' (List.map (Equiv.refl Bool).invFun (id (findFn R (x, budget))))))
          (P.eval encLen) := by
        simp only [Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id, id_eq]
        have hinit : initList tm' (encodeBitPair (x, budget)) =
            mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .parseX (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 (encodeBitsWithEnd x ++ budget) [] [] [] [] [] [] []) := by
          simp only [initList, mkFCfg, tm', findFinTM2]
          congr 1; funext k; rcases k with k | k | i
          · rfl
          · rfl
          · fin_cases i <;> simp [mkFStk, mkF8, encodeBitPair]
        rw [hinit]
        have h1 := evalsFParseX MR.tm ME.tm eRIn eROut eEIn eEOut budget x []
        simp only [List.append_nil] at h1
        have h2 := evalsFParseB MR.tm ME.tm eRIn eROut eEIn eEOut x.reverse budget [] 0
        simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at h2
        have h3 := evalsCallExt R MR ME x budget [] budget.length [] false
        simp only [List.map_nil, singleStk_nil, List.reverse_nil, List.nil_append,
          List.length_nil, Nat.mul_zero, Nat.add_zero] at h3
        let inp0 := encodeBitPair (x, encodeBitPair (budget, []))
        have hE0len : inp0.length ≤ 3 * encLen + 3 := by
          dsimp only [inp0]
          rw [encodeBitPair_length, encodeBitPair_length]
          simp; omega
        have hE0m : ME.time.eval inp0.length ≤ ME.time.eval (3 * encLen + 3) :=
          poly_eval_mono ME.time hE0len
        have h4 : tm'.step
            (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterExt (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inp0)])
              (mkF8 [] [] x.reverse budget.reverse [] (List.replicate budget.length false) [] [false])) =
            some (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterExtInit (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inp0)])
              (mkF8 [] [] x.reverse budget.reverse [] (List.replicate budget.length false) [] [])) := by
          simp only [tm', FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            mkFStk_inr_inr, mkF8_7, update_mkFStk_inr_inr, upd_mkF8_7,
            List.head?_cons, List.tail_cons, Option.getD_some, cond_false]
          rfl
        have h5 : tm'.step
            (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut .afterExtInit (emptyStk MR.tm)
              (singleStk ME.tm ME.tm.k₁ [ME.outputAlphabet.invFun (L_ext R inp0)])
              (mkF8 [] [] x.reverse budget.reverse [] (List.replicate budget.length false) [] [])) =
            some (mkFCfg MR.tm ME.tm eRIn eROut eEIn eEOut
              (if L_ext R inp0 then .rEmitPref else .loseClear 0)
              (emptyStk MR.tm) (emptyStk ME.tm)
              (mkF8 [] [] x.reverse budget.reverse [] (List.replicate budget.length false) [] [])) := by
          have hinv : eEOut (ME.outputAlphabet.invFun (L_ext R inp0)) = L_ext R inp0 :=
            ME.outputAlphabet.right_inv _
          simp only [tm', FinTM2.step, mkFCfg, findFinTM2, TM2.step, findMachine, TM2.stepAux,
            mkFStk_inr_inl, singleStk_self, update_mkFStk_inr_inl,
            List.head?_cons, List.tail_cons, Option.map_some, hinv,
            Option.getD_some, update_singleStk_self, singleStk_nil]
          cases L_ext R inp0 <;> rfl
        unfold findFn
        change RIn tm'.step _ (some (haltList tm' (if L_ext R inp0 = true then findLoop R x budget budget.length [] else []))) _
        by_cases h0 : L_ext R inp0 = true
        · rw [if_pos h0] at h5 ⊢
          have hloop := evalsFindLoop R MR ME x budget budget.length [] (by simp)
          simp only [List.reverse_nil] at hloop
          have hchain := (((((h1.tr h2).tr h3).tr (RIn.one h4)).tr (RIn.one h5)).tr hloop)
          refine hchain.mono ?_
          rw [hPeval]
          have hmul : (budget.length + 1) * stepCost + stepCost ≤ (encLen + 2) * stepCost := by
            have h1' : budget.length + 2 ≤ encLen + 2 := by omega
            calc (budget.length + 1) * stepCost + stepCost
                = (budget.length + 2) * stepCost := by ring
              _ ≤ (encLen + 2) * stepCost := Nat.mul_le_mul_right stepCost h1'
          dsimp only [stepCost, inp0, encLen] at hE0m hmul ⊢
          omega
        · rw [if_neg h0] at h5 ⊢
          have hlose := evalsLoseAll MR.tm ME.tm eRIn eROut eEIn eEOut
            x.reverse budget.reverse [] (List.replicate budget.length false)
          simp only [List.length_reverse, List.length_nil, List.length_replicate] at hlose
          have hchain := (((((h1.tr h2).tr h3).tr (RIn.one h4)).tr (RIn.one h5)).tr hlose)
          refine hchain.mono ?_
          rw [hPeval]
          have h1' : 1 * stepCost ≤ (encLen + 2) * stepCost :=
            Nat.mul_le_mul_right stepCost (by omega)
          dsimp only [stepCost, inp0, encLen] at hE0m h1' ⊢
          omega
      exact ⟨⟨Classical.choose hrun, (Classical.choose_spec hrun).2⟩, (Classical.choose_spec hrun).1⟩ }⟩,
    findFn_spec R⟩

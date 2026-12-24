import OMAReductions.R_mo_235363_R1
import Mathlib

namespace OMA.Mo235363H3

open FirstOrder FirstOrder.Language OMA.S_mo_235363 Encodable Denumerable

abbrev V := ℕ ⊕ ℕ

inductive F where
  | bot : F
  | eq : V → V → F
  | rel : V → V → F
  | imp : F → F → F
  | all : F → F
  deriving DecidableEq

def encF : F → ℕ
  | .bot => 0
  | .eq u v => 4 * Nat.pair (encode u) (encode v) + 1
  | .rel u v => 4 * Nat.pair (encode u) (encode v) + 2
  | .imp a b => 4 * Nat.pair (encF a) (encF b) + 3
  | .all a => 4 * encF a + 4

def decF : ℕ → F
  | 0 => .bot
  | n + 1 =>
    match n % 4 with
    | 0 => .eq (ofNat V (n / 4).unpair.1) (ofNat V (n / 4).unpair.2)
    | 1 => .rel (ofNat V (n / 4).unpair.1) (ofNat V (n / 4).unpair.2)
    | 2 => .imp (decF (n / 4).unpair.1) (decF (n / 4).unpair.2)
    | _ => .all (decF (n / 4))
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.div_le_self _ _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.div_le_self _ _))
  · exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

lemma decF_encF (φ : F) : decF (encF φ) = φ := by
  induction φ with
  | bot => simp [encF, decF]
  | eq u v =>
    have h1 : (4 * Nat.pair (encode u) (encode v)) % 4 = 0 := by omega
    have h2 : (4 * Nat.pair (encode u) (encode v)) / 4 = Nat.pair (encode u) (encode v) := by omega
    rw [encF, decF]; simp [h1, h2]
  | rel u v =>
    have h1 : (4 * Nat.pair (encode u) (encode v) + 1) % 4 = 1 := by omega
    have h2 : (4 * Nat.pair (encode u) (encode v) + 1) / 4 = Nat.pair (encode u) (encode v) := by omega
    rw [encF, decF]; simp [h1, h2]
  | imp a b iha ihb =>
    have h1 : (4 * Nat.pair (encF a) (encF b) + 2) % 4 = 2 := by omega
    have h2 : (4 * Nat.pair (encF a) (encF b) + 2) / 4 = Nat.pair (encF a) (encF b) := by omega
    rw [encF, decF]; simp [h1, h2, iha, ihb]
  | all a iha =>
    have h1 : (4 * encF a + 3) % 4 = 3 := by omega
    have h2 : (4 * encF a + 3) / 4 = encF a := by omega
    rw [encF, decF]; simp [h1, h2, iha]

lemma encF_decF (n : ℕ) : encF (decF n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [decF, encF]
    | succ m =>
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hdiv : m / 4 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 4)
      have h1 : (m / 4).unpair.1 < m + 1 := Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.div_le_self m 4))
      have h2 : (m / 4).unpair.2 < m + 1 := Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.div_le_self m 4))
      rw [decF]
      rcases hmod with h | h | h | h
      · simp [h, encF, Nat.pair_unpair]; omega
      · simp [h, encF, Nat.pair_unpair]; omega
      · simp [h, encF, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · simp [h, encF, ih _ hdiv]; omega

def equivF : F ≃ ℕ where
  toFun := encF
  invFun := decF
  left_inv := decF_encF
  right_inv := encF_decF

instance : Primcodable F := Primcodable.ofEquiv ℕ equivF

instance : Denumerable F := Denumerable.ofEquiv ℕ equivF

lemma encode_F (φ : F) : encode φ = encF φ := rfl

lemma ofNat_F (n : ℕ) : ofNat F n = decF n := rfl

def F.not (a : F) : F := .imp a .bot
def F.inf (a b : F) : F := .imp (.imp a (.imp b .bot)) .bot

def tagF (φ : F) : ℕ :=
  if encF φ = 0 then 0 else (encF φ - 1) % 4 + 1

def arg1V (φ : F) : V := ofNat V (((encF φ - 1) / 4).unpair.1)
def arg2V (φ : F) : V := ofNat V (((encF φ - 1) / 4).unpair.2)
def arg1F (φ : F) : F := decF (((encF φ - 1) / 4).unpair.1)
def arg2F (φ : F) : F := decF (((encF φ - 1) / 4).unpair.2)
def argAllF (φ : F) : F := decF ((encF φ - 1) / 4)

lemma tagF_bot : tagF .bot = 0 := rfl
lemma tagF_eq (u v : V) : tagF (.eq u v) = 1 := by simp [tagF, encF]
lemma tagF_rel (u v : V) : tagF (.rel u v) = 2 := by simp [tagF, encF]
lemma tagF_imp (a b : F) : tagF (.imp a b) = 3 := by simp [tagF, encF]
lemma tagF_all (a : F) : tagF (.all a) = 4 := by simp [tagF, encF]

lemma arg1V_eq (u v : V) : arg1V (.eq u v) = u := by
  simp [arg1V, encF, show (4 * Nat.pair (encode u) (encode v)) / 4 = Nat.pair (encode u) (encode v) by omega]

lemma arg2V_eq (u v : V) : arg2V (.eq u v) = v := by
  simp [arg2V, encF, show (4 * Nat.pair (encode u) (encode v)) / 4 = Nat.pair (encode u) (encode v) by omega]

lemma arg1V_rel (u v : V) : arg1V (.rel u v) = u := by
  simp [arg1V, encF, show (4 * Nat.pair (encode u) (encode v) + 1) / 4 = Nat.pair (encode u) (encode v) by omega]

lemma arg2V_rel (u v : V) : arg2V (.rel u v) = v := by
  simp [arg2V, encF, show (4 * Nat.pair (encode u) (encode v) + 1) / 4 = Nat.pair (encode u) (encode v) by omega]

lemma arg1F_imp (a b : F) : arg1F (.imp a b) = a := by
  simp [arg1F, encF, show (4 * Nat.pair (encF a) (encF b) + 2) / 4 = Nat.pair (encF a) (encF b) by omega, decF_encF]

lemma arg2F_imp (a b : F) : arg2F (.imp a b) = b := by
  simp [arg2F, encF, show (4 * Nat.pair (encF a) (encF b) + 2) / 4 = Nat.pair (encF a) (encF b) by omega, decF_encF]

lemma argAllF_all (a : F) : argAllF (.all a) = a := by
  simp [argAllF, encF, show (4 * encF a + 3) / 4 = encF a by omega, decF_encF]

lemma encF_lt_imp_left (a b : F) : encF a < encF (.imp a b) := by
  have := Nat.left_le_pair (encF a) (encF b)
  simp only [encF]; omega

lemma encF_lt_imp_right (a b : F) : encF b < encF (.imp a b) := by
  have := Nat.right_le_pair (encF a) (encF b)
  simp only [encF]; omega

lemma encF_lt_all (a : F) : encF a < encF (.all a) := by
  simp only [encF]; omega

def instV (d c : ℕ) : V → V
  | .inl i => if i = d then .inr c else if d < i then .inl (i - 1) else .inl i
  | .inr x => .inr x

def inst (d c : ℕ) : F → F
  | .bot => .bot
  | .eq u v => .eq (instV d c u) (instV d c v)
  | .rel u v => .rel (instV d c u) (instV d c v)
  | .imp a b => .imp (inst d c a) (inst d c b)
  | .all a => .all (inst (d + 1) c a)

def occursV (c : ℕ) : V → Bool
  | .inl _ => false
  | .inr x => decide (x = c)

def occurs (c : ℕ) : F → Bool
  | .bot => false
  | .eq u v => occursV c u || occursV c v
  | .rel u v => occursV c u || occursV c v
  | .imp a b => occurs c a || occurs c b
  | .all a => occurs c a

def bvarBound : V → ℕ
  | .inl i => i + 1
  | .inr _ => 0

def maxBvar : F → ℕ
  | .bot => 0
  | .eq u v => max (bvarBound u) (bvarBound v)
  | .rel u v => max (bvarBound u) (bvarBound v)
  | .imp a b => max (maxBvar a) (maxBvar b)
  | .all a => maxBvar a - 1

def hasFvar : F → Bool
  | .bot => false
  | .eq u v => u.isRight || v.isRight
  | .rel u v => u.isRight || v.isRight
  | .imp a b => hasFvar a || hasFvar b
  | .all a => hasFvar a

def isSnt (k : ℕ) (φ : F) : Bool :=
  !hasFvar φ && decide (maxBvar φ ≤ k)

def fsize : F → ℕ
  | .bot => 1
  | .eq _ _ => 1
  | .rel _ _ => 1
  | .imp a b => fsize a + fsize b + 1
  | .all a => fsize a + 1

lemma fsize_inst (d c : ℕ) (φ : F) : fsize (inst d c φ) = fsize φ := by
  induction φ generalizing d with
  | bot => rfl
  | eq u v => rfl
  | rel u v => rfl
  | imp a b iha ihb => simp [inst, fsize, iha, ihb]
  | all a iha => simp [inst, fsize, iha]

lemma maxBvar_inst (d c : ℕ) (φ : F) (h : maxBvar φ ≤ d + 1) : maxBvar (inst d c φ) ≤ d := by
  induction φ generalizing d with
  | bot => simp [inst, maxBvar]
  | eq u v =>
    simp only [maxBvar, max_le_iff] at h
    simp only [inst, maxBvar, max_le_iff]
    constructor
    · cases u with
      | inl i =>
        simp only [bvarBound] at h
        simp only [instV]
        split_ifs <;> simp [bvarBound] <;> omega
      | inr x => simp [instV, bvarBound]
    · cases v with
      | inl i =>
        simp only [bvarBound] at h
        simp only [instV]
        split_ifs <;> simp [bvarBound] <;> omega
      | inr x => simp [instV, bvarBound]
  | rel u v =>
    simp only [maxBvar, max_le_iff] at h
    simp only [inst, maxBvar, max_le_iff]
    constructor
    · cases u with
      | inl i =>
        simp only [bvarBound] at h
        simp only [instV]
        split_ifs <;> simp [bvarBound] <;> omega
      | inr x => simp [instV, bvarBound]
    · cases v with
      | inl i =>
        simp only [bvarBound] at h
        simp only [instV]
        split_ifs <;> simp [bvarBound] <;> omega
      | inr x => simp [instV, bvarBound]
  | imp a b iha ihb =>
    simp only [maxBvar, max_le_iff] at h
    exact max_le (iha d h.1) (ihb d h.2)
  | all a iha =>
    simp only [maxBvar] at h
    simp only [inst, maxBvar]
    have := iha (d + 1) (by omega)
    omega

-- Section 2: Bridge to Snt and Semantics

def termIdx {k : ℕ} : lang[[Empty]].Term (Empty ⊕ Fin k) → Fin k
  | .var (.inr i) => i
  | .var (.inl e) => Empty.elim e
  | .func (.inl f) _ => Empty.elim f
  | .func (l := 0) (.inr f) _ => Empty.elim f
  | .func (l := _ + 1) (.inr f) _ => PEmpty.elim f

lemma term_eq_var {k : ℕ} (t : lang[[Empty]].Term (Empty ⊕ Fin k)) :
    t = Term.var (Sum.inr (termIdx t)) := by
  cases t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | @func l f ts =>
    cases f with
    | inl f => exact Empty.elim f
    | inr f =>
      cases l with
      | zero => exact Empty.elim f
      | succ _ => exact PEmpty.elim f

def toF : {k : ℕ} → lang[[Empty]].BoundedFormula Empty k → F
  | _, .falsum => .bot
  | k, .equal t₁ t₂ => .eq (.inl (k - 1 - (termIdx t₁).1)) (.inl (k - 1 - (termIdx t₂).1))
  | k, .rel R ts =>
      match R with
      | .inl ⟨h⟩ =>
        .rel (.inl (k - 1 - (termIdx (ts ⟨0, by omega⟩)).1))
             (.inl (k - 1 - (termIdx (ts ⟨1, by omega⟩)).1))
      | .inr r => Empty.elim r
  | _, .imp φ ψ => .imp (toF φ) (toF ψ)
  | _, .all φ => .all (toF φ)

def ofF : (k : ℕ) → F → lang[[Empty]].BoundedFormula Empty k
  | _, .bot => .falsum
  | k, .eq (.inl i) (.inl j) =>
      if hi : i < k then
        if hj : j < k then
          .equal (.var (.inr ⟨k - 1 - i, by omega⟩)) (.var (.inr ⟨k - 1 - j, by omega⟩))
        else .falsum
      else .falsum
  | _, .eq _ _ => .falsum
  | k, .rel (.inl i) (.inl j) =>
      if hi : i < k then
        if hj : j < k then
          .rel (.inl ⟨rfl⟩) ![.var (.inr ⟨k - 1 - i, by omega⟩), .var (.inr ⟨k - 1 - j, by omega⟩)]
        else .falsum
      else .falsum
  | _, .rel _ _ => .falsum
  | k, .imp a b => .imp (ofF k a) (ofF k b)
  | k, .all a => .all (ofF (k + 1) a)

lemma isSnt_toF {k : ℕ} (φ : lang[[Empty]].BoundedFormula Empty k) : isSnt k (toF φ) = true := by
  induction φ with
  | falsum => simp [toF, isSnt, hasFvar, maxBvar]
  | equal t₁ t₂ =>
    rename_i k
    have h1 := (termIdx t₁).2
    have h2 := (termIdx t₂).2
    simp [toF, isSnt, hasFvar, maxBvar, bvarBound]; omega
  | rel R ts =>
    rename_i k l
    cases R with
    | inl r =>
      rcases r with ⟨rfl⟩
      have h1 := (termIdx (ts ⟨0, by omega⟩)).2
      have h2 := (termIdx (ts ⟨1, by omega⟩)).2
      simp [toF, isSnt, hasFvar, maxBvar, bvarBound]; omega
    | inr r => exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
    simp [toF, isSnt, hasFvar, maxBvar] at ihφ ihψ ⊢
    tauto
  | all φ ih =>
    simp [toF, isSnt, hasFvar, maxBvar] at ih ⊢
    exact ⟨ih.1, by omega⟩

lemma ofF_toF {k : ℕ} (φ : lang[[Empty]].BoundedFormula Empty k) : ofF k (toF φ) = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    rename_i k
    have h1 := (termIdx t₁).2
    have h2 := (termIdx t₂).2
    have hk1 : k - 1 - (termIdx t₁).1 < k := by omega
    have hk2 : k - 1 - (termIdx t₂).1 < k := by omega
    simp only [toF, ofF, hk1, hk2, ↓reduceDIte]
    have e1 : (⟨k - 1 - (k - 1 - (termIdx t₁).1), by omega⟩ : Fin k) = termIdx t₁ := by
      ext; dsimp; omega
    have e2 : (⟨k - 1 - (k - 1 - (termIdx t₂).1), by omega⟩ : Fin k) = termIdx t₂ := by
      ext; dsimp; omega
    rw [e1, e2, ← term_eq_var t₁, ← term_eq_var t₂]
  | rel R ts =>
    rename_i k l
    cases R with
    | inl r =>
      rcases r with ⟨rfl⟩
      have h1 := (termIdx (ts ⟨0, by omega⟩)).2
      have h2 := (termIdx (ts ⟨1, by omega⟩)).2
      have hk1 : k - 1 - (termIdx (ts ⟨0, by omega⟩)).1 < k := by omega
      have hk2 : k - 1 - (termIdx (ts ⟨1, by omega⟩)).1 < k := by omega
      simp only [toF, ofF, hk1, hk2, ↓reduceDIte]
      congr 1
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have e1 : (⟨k - 1 - (k - 1 - (termIdx (ts 0)).1), by omega⟩ : Fin k) = termIdx (ts 0) := by
          ext; dsimp; omega
        rw [e1, ← term_eq_var (ts 0)]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have e2 : (⟨k - 1 - (k - 1 - (termIdx (ts 1)).1), by omega⟩ : Fin k) = termIdx (ts 1) := by
          ext; dsimp; omega
        rw [e2, ← term_eq_var (ts 1)]
    | inr r => exact Empty.elim r
  | imp φ ψ ihφ ihψ => simp [toF, ofF, ihφ, ihψ]
  | all φ ih => simp [toF, ofF, ih]

lemma toF_ofF (k : ℕ) (a : F) (ha : isSnt k a = true) : toF (ofF k a) = a := by
  induction a generalizing k with
  | bot => rfl
  | eq u v =>
    simp [isSnt, hasFvar, maxBvar] at ha
    cases u with
    | inr _ => simp at ha
    | inl i =>
      cases v with
      | inr _ => simp at ha
      | inl j =>
        simp only [bvarBound] at ha
        have hi : i < k := by omega
        have hj : j < k := by omega
        simp [ofF, hi, hj, toF, termIdx]
        omega
  | rel u v =>
    simp [isSnt, hasFvar, maxBvar] at ha
    cases u with
    | inr _ => simp at ha
    | inl i =>
      cases v with
      | inr _ => simp at ha
      | inl j =>
        simp only [bvarBound] at ha
        have hi : i < k := by omega
        have hj : j < k := by omega
        simp [ofF, hi, hj, toF, termIdx]
        omega
  | imp a b iha ihb =>
    simp [isSnt, hasFvar, maxBvar] at ha
    simp [ofF, toF, iha k (by simp [isSnt, ha.1.1, ha.2.1]), ihb k (by simp [isSnt, ha.1.2, ha.2.2])]
  | all a iha =>
    simp [isSnt, hasFvar, maxBvar] at ha
    simp [ofF, toF, iha (k + 1) (by simp [isSnt, ha.1]; omega)]

lemma ofF_not (a : F) : ofF 0 (F.not a) = ∼(ofF 0 a) := rfl
lemma ofF_inf (a b : F) : ofF 0 (F.inf a b) = ofF 0 a ⊓ ofF 0 b := rfl

-- Semantics for F

def consM {M : Type*} (m : M) (env : ℕ → M) : ℕ → M
  | 0 => m
  | i + 1 => env i

def insertAt {M : Type*} (d : ℕ) (x : M) (env : ℕ → M) (i : ℕ) : M :=
  if i = d then x else if d < i then env (i - 1) else env i

lemma insertAt_zero {M : Type*} (x : M) (env : ℕ → M) : insertAt 0 x env = consM x env := by
  funext i
  cases i with
  | zero => rfl
  | succ j => simp [insertAt, consM]

lemma consM_insertAt {M : Type*} (m x : M) (d : ℕ) (env : ℕ → M) :
    consM m (insertAt d x env) = insertAt (d + 1) x (consM m env) := by
  funext i
  cases i with
  | zero => simp [consM, insertAt]
  | succ j =>
    simp only [consM, insertAt]
    by_cases h1 : j = d
    · subst h1; simp
    · by_cases h2 : d < j
      · have h3 : ¬ j + 1 = d + 1 := by omega
        have h4 : d + 1 < j + 1 := by omega
        have h5 : j = (j - 1) + 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel]
        conv_rhs => rw [h5]
      · have h4 : ¬ d + 1 < j + 1 := by omega
        simp [h1, h2, h4]

def evalV {M : Type*} (ρ env : ℕ → M) : V → M
  | .inl i => env i
  | .inr c => ρ c

def eval (M : Type*) (R : M → M → Prop) (ρ : ℕ → M) : (ℕ → M) → F → Prop
  | _, .bot => False
  | env, .eq u v => evalV ρ env u = evalV ρ env v
  | env, .rel u v => R (evalV ρ env u) (evalV ρ env v)
  | env, .imp a b => eval M R ρ env a → eval M R ρ env b
  | env, .all a => ∀ m : M, eval M R ρ (consM m env) a

lemma eval_inst {M : Type*} {R : M → M → Prop} {ρ env : ℕ → M} (d c : ℕ) (φ : F) :
    eval M R ρ env (inst d c φ) ↔ eval M R ρ (insertAt d (ρ c) env) φ := by
  induction φ generalizing d env with
  | bot => rfl
  | eq u v =>
    have hv : ∀ w : V, evalV ρ env (instV d c w) = evalV ρ (insertAt d (ρ c) env) w := by
      intro w; cases w with
      | inl i => simp only [instV, evalV, insertAt]; split_ifs <;> rfl
      | inr x => rfl
    simp [inst, eval, hv]
  | rel u v =>
    have hv : ∀ w : V, evalV ρ env (instV d c w) = evalV ρ (insertAt d (ρ c) env) w := by
      intro w; cases w with
      | inl i => simp only [instV, evalV, insertAt]; split_ifs <;> rfl
      | inr x => rfl
    simp [inst, eval, hv]
  | imp a b iha ihb => simp [inst, eval, iha, ihb]
  | all a iha =>
    simp only [inst, eval]
    refine forall_congr' fun m => ?_
    rw [iha (d + 1), consM_insertAt]

lemma eval_inst_zero {M : Type*} {R : M → M → Prop} {ρ env : ℕ → M} (c : ℕ) (φ : F) :
    eval M R ρ env (inst 0 c φ) ↔ eval M R ρ (consM (ρ c) env) φ := by
  rw [eval_inst, insertAt_zero]

lemma eval_update_of_occurs_false {M : Type*} {R : M → M → Prop} {ρ env : ℕ → M}
    (c : ℕ) (m : M) (φ : F) (h : occurs c φ = false) :
    eval M R (Function.update ρ c m) env φ ↔ eval M R ρ env φ := by
  induction φ generalizing env with
  | bot => rfl
  | eq u v =>
    simp [occurs] at h
    have hv : ∀ w : V, occursV c w = false → evalV (Function.update ρ c m) env w = evalV ρ env w := by
      intro w hw; cases w with
      | inl i => rfl
      | inr x =>
        simp [occursV] at hw
        simp [evalV, Function.update_of_ne hw]
    simp [eval, hv u h.1, hv v h.2]
  | rel u v =>
    simp [occurs] at h
    have hv : ∀ w : V, occursV c w = false → evalV (Function.update ρ c m) env w = evalV ρ env w := by
      intro w hw; cases w with
      | inl i => rfl
      | inr x =>
        simp [occursV] at hw
        simp [evalV, Function.update_of_ne hw]
    simp [eval, hv u h.1, hv v h.2]
  | imp a b iha ihb =>
    simp [occurs] at h
    simp [eval, iha h.1, ihb h.2]
  | all a iha =>
    simp [occurs] at h
    simp only [eval]
    exact forall_congr' fun x => iha h

lemma realize_iff_eval {M : Type*} [lang[[Empty]].Structure M]
    (ρ : ℕ → M) {k : ℕ} (φ : lang[[Empty]].BoundedFormula Empty k)
    (xs : Fin k → M) (env : ℕ → M)
    (henv : ∀ i : Fin k, env (k - 1 - i.1) = xs i) :
    φ.Realize Empty.elim xs ↔
      eval M (fun x y => Structure.RelMap (L := lang[[Empty]]) (Sum.inl ⟨rfl⟩) ![x, y]) ρ env (toF φ) := by
  induction φ generalizing env with
  | falsum => simp [BoundedFormula.Realize, toF, eval]
  | equal t₁ t₂ =>
    rename_i k
    simp only [BoundedFormula.Realize, toF, eval, evalV]
    conv_lhs => rw [term_eq_var t₁, term_eq_var t₂]
    simp [Term.realize, henv]
  | rel R ts =>
    rename_i k l
    cases R with
    | inl r =>
      rcases r with ⟨rfl⟩
      simp only [BoundedFormula.Realize, toF, eval, evalV, henv]
      have hts : (fun i : Fin 2 => Term.realize (Sum.elim Empty.elim xs) (ts i)) =
          ![xs (termIdx (ts ⟨0, by omega⟩)), xs (termIdx (ts ⟨1, by omega⟩))] := by
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          conv_lhs => rw [term_eq_var (ts 0)]
          rfl
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          conv_lhs => rw [term_eq_var (ts 1)]
          rfl
      rw [hts]
    | inr r => exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
    simp [BoundedFormula.Realize, toF, eval, ihφ xs env henv, ihψ xs env henv]
  | all φ ih =>
    rename_i k
    simp only [BoundedFormula.Realize, toF, eval]
    refine forall_congr' fun m => ih (Fin.snoc xs m) (consM m env) fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [consM]
    · intro j
      have hj : k - j.1 = (k - 1 - j.1) + 1 := by have := j.2; omega
      simp only [Fin.val_castSucc, Nat.add_sub_cancel, hj, consM, Fin.snoc_castSucc]
      exact henv j

lemma cell_nonempty_iff_sat (a : F) (ha : isSnt 0 a = true) :
    (cell (ofF 0 a)).Nonempty ↔
      ∃ (M : Type) (_ : Nonempty M) (R : M → M → Prop) (ρ env : ℕ → M), eval M R ρ env a := by
  have h1 : (cell (ofF 0 a)).Nonempty ↔ ({ofF 0 a} : lang[[Empty]].Theory).IsSatisfiable := by
    have h := Theory.CompleteType.setOfPred_subset_eq_empty_iff (T := (∅ : lang.Theory))
      (α := Empty) ({ofF 0 a} : lang[[Empty]].Theory)
    have hset : {p : (∅ : lang.Theory).CompleteType Empty | ({ofF 0 a} : lang[[Empty]].Theory) ⊆ ↑p} =
        cell (ofF 0 a) := by
      ext p; simp [cell, Theory.typesWith, Set.singleton_subset_iff]; rfl
    rw [hset] at h
    have hon : (lang.lhomWithConstants Empty).onTheory (∅ : lang.Theory) = ∅ := by
      simp [LHom.onTheory]
    rw [hon, Set.empty_union] at h
    rw [Set.nonempty_iff_ne_empty, ne_eq, h, not_not]
  rw [h1]
  constructor
  · rintro ⟨M⟩
    have hmod : M.Carrier ⊨ (ofF 0 a) := M.is_model.realize_of_mem _ (Set.mem_singleton _)
    let m₀ : M.Carrier := Classical.arbitrary M.Carrier
    refine ⟨M.Carrier, inferInstance,
      fun x y => @Structure.RelMap lang[[Empty]] M.Carrier M.struc 2 (Sum.inl ⟨rfl⟩) ![x, y],
      fun _ => m₀, fun _ => m₀, ?_⟩
    have hrel := realize_iff_eval (M := M.Carrier) (fun _ => m₀) (ofF 0 a) Fin.elim0 (fun _ => m₀)
      (fun i => Fin.elim0 i)
    rw [toF_ofF 0 a ha] at hrel
    have hmod' : (ofF 0 a).Realize (Empty.elim : Empty → M.Carrier) (Fin.elim0 : Fin 0 → M.Carrier) := by
      simpa only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M.Carrier) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M.Carrier) Fin.elim0] using hmod
    exact hrel.1 hmod'
  · rintro ⟨M, hne, R, ρ, env, hev⟩
    let str : lang[[Empty]].Structure M :=
      { funMap := fun {n} f _ =>
          match f with
          | .inl f => Empty.elim f
          | .inr f =>
            match n, f with
            | 0, f => Empty.elim f
            | _ + 1, f => PEmpty.elim f
        RelMap := fun {n} r x =>
          match r with
          | .inl ⟨h⟩ => R (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
          | .inr r => Empty.elim r }
    have hrel := @realize_iff_eval M str ρ 0 (ofF 0 a) Fin.elim0 env (fun i => Fin.elim0 i)
    rw [toF_ofF 0 a ha] at hrel
    have hR : (fun x y : M => @Structure.RelMap lang[[Empty]] M str 2 (Sum.inl ⟨rfl⟩) ![x, y]) = R := by
      funext x y; rfl
    rw [hR] at hrel
    have hmod : @Theory.Model lang[[Empty]] M str ({ofF 0 a} : lang[[Empty]].Theory) := by
      rw [Theory.model_singleton_iff]
      have h' := hrel.2 hev
      simpa only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using h'
    exact @Theory.Model.isSatisfiable lang[[Empty]] ({ofF 0 a} : lang[[Empty]].Theory) M hne str hmod

-- Section 3: Sequent Calculus and Soundness

inductive Provable : List F → List F → Prop
  | ax_bot {Γ Δ} : F.bot ∈ Γ → Provable Γ Δ
  | ax_id {Γ Δ φ} : φ ∈ Γ → φ ∈ Δ → Provable Γ Δ
  | eq_refl {Γ Δ} (c : ℕ) :
      Provable (F.eq (.inr c) (.inr c) :: Γ) Δ → Provable Γ Δ
  | eq_symm {Γ Δ} (c d : ℕ) :
      F.eq (.inr c) (.inr d) ∈ Γ →
      Provable (F.eq (.inr d) (.inr c) :: Γ) Δ → Provable Γ Δ
  | eq_trans {Γ Δ} (c d e : ℕ) :
      F.eq (.inr c) (.inr d) ∈ Γ → F.eq (.inr d) (.inr e) ∈ Γ →
      Provable (F.eq (.inr c) (.inr e) :: Γ) Δ → Provable Γ Δ
  | eq_rel_l {Γ Δ} (c d e : ℕ) :
      F.eq (.inr c) (.inr d) ∈ Γ → F.rel (.inr c) (.inr e) ∈ Γ →
      Provable (F.rel (.inr d) (.inr e) :: Γ) Δ → Provable Γ Δ
  | eq_rel_r {Γ Δ} (c d e : ℕ) :
      F.eq (.inr c) (.inr d) ∈ Γ → F.rel (.inr e) (.inr c) ∈ Γ →
      Provable (F.rel (.inr e) (.inr d) :: Γ) Δ → Provable Γ Δ
  | imp_l {Γ Δ a b} :
      F.imp a b ∈ Γ → Provable Γ (a :: Δ) → Provable (b :: Γ) Δ → Provable Γ Δ
  | imp_r {Γ Δ a b} :
      F.imp a b ∈ Δ → Provable (a :: Γ) (b :: Δ) → Provable Γ Δ
  | all_l {Γ Δ a} (c : ℕ) :
      F.all a ∈ Γ → Provable (inst 0 c a :: Γ) Δ → Provable Γ Δ
  | all_r {Γ Δ a} (c : ℕ) :
      F.all a ∈ Δ →
      (∀ φ ∈ Γ, occurs c φ = false) → (∀ ψ ∈ Δ, occurs c ψ = false) →
      Provable Γ (inst 0 c a :: Δ) → Provable Γ Δ

lemma soundness {Γ Δ : List F} (h : Provable Γ Δ) :
    ∀ (M : Type) (R : M → M → Prop) (ρ env : ℕ → M),
      (∀ φ ∈ Γ, eval M R ρ env φ) → ∃ ψ ∈ Δ, eval M R ρ env ψ := by
  induction h with
  | ax_bot hbot =>
    intro M R ρ env hΓ
    exact False.elim (hΓ .bot hbot)
  | ax_id h1 h2 =>
    intro M R ρ env hΓ
    exact ⟨_, h2, hΓ _ h1⟩
  | eq_refl c _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · rfl
    · exact hΓ φ hφ
  | eq_symm c d hcd _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact (hΓ _ hcd).symm
    · exact hΓ φ hφ
  | eq_trans c d e hcd hde _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact (hΓ _ hcd).trans (hΓ _ hde)
    · exact hΓ φ hφ
  | eq_rel_l c d e hcd hce _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · have h1 : ρ c = ρ d := hΓ _ hcd
      have h2 : R (ρ c) (ρ e) := hΓ _ hce
      simpa [eval, evalV, h1] using h2
    · exact hΓ φ hφ
  | eq_rel_r c d e hcd hec _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · have h1 : ρ c = ρ d := hΓ _ hcd
      have h2 : R (ρ e) (ρ c) := hΓ _ hec
      simpa [eval, evalV, h1] using h2
    · exact hΓ φ hφ
  | @imp_l Γ Δ a b hab _ _ ih1 ih2 =>
    intro M R ρ env hΓ
    by_cases ha : eval M R ρ env a
    · refine ih2 M R ρ env fun φ hφ => ?_
      rcases List.mem_cons.1 hφ with rfl | hφ
      · exact hΓ _ hab ha
      · exact hΓ φ hφ
    · obtain ⟨ψ, hψ, hval⟩ := ih1 M R ρ env hΓ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact False.elim (ha hval)
      · exact ⟨ψ, hψ, hval⟩
  | @imp_r Γ Δ a b hab _ ih =>
    intro M R ρ env hΓ
    by_cases ha : eval M R ρ env a
    · obtain ⟨ψ, hψ, hval⟩ := ih M R ρ env fun φ hφ => by
        rcases List.mem_cons.1 hφ with rfl | hφ
        · exact ha
        · exact hΓ φ hφ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact ⟨_, hab, fun _ => hval⟩
      · exact ⟨ψ, hψ, hval⟩
    · exact ⟨_, hab, fun h => False.elim (ha h)⟩
  | all_l c ha _ ih =>
    intro M R ρ env hΓ
    refine ih M R ρ env fun φ hφ => ?_
    rcases List.mem_cons.1 hφ with rfl | hφ
    · rw [eval_inst_zero]
      exact hΓ _ ha (ρ c)
    · exact hΓ φ hφ
  | @all_r Γ Δ a c ha hΓc hΔc _ ih =>
    intro M R ρ env hΓ
    by_cases hall : ∀ m : M, eval M R ρ (consM m env) a
    · exact ⟨_, ha, hall⟩
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      let ρ' := Function.update ρ c m
      have hΓ' : ∀ φ ∈ Γ, eval M R ρ' env φ := fun φ hφ =>
        (eval_update_of_occurs_false c m φ (hΓc φ hφ)).2 (hΓ φ hφ)
      obtain ⟨ψ, hψ, hval⟩ := ih M R ρ' env hΓ'
      rcases List.mem_cons.1 hψ with rfl | hψ
      · rw [eval_inst_zero] at hval
        simp only [ρ', Function.update_self] at hval
        have hocc : occurs c (F.all a) = false := hΔc _ ha
        simp only [occurs] at hocc
        have hval' := (eval_update_of_occurs_false c m a hocc).1 hval
        exact False.elim (hm hval')
      · exact ⟨ψ, hψ, (eval_update_of_occurs_false c m ψ (hΔc ψ hψ)).1 hval⟩

-- Section 4: Completeness

def fvarBound : V → ℕ
  | .inl _ => 0
  | .inr c => c + 1

def maxConst : F → ℕ
  | .bot => 0
  | .eq u v => max (fvarBound u) (fvarBound v)
  | .rel u v => max (fvarBound u) (fvarBound v)
  | .imp a b => max (maxConst a) (maxConst b)
  | .all a => maxConst a

lemma occurs_false_of_maxConst_le (φ : F) (c : ℕ) (h : maxConst φ ≤ c) : occurs c φ = false := by
  induction φ with
  | bot => rfl
  | eq u v =>
    simp [maxConst] at h
    have hv : ∀ w : V, fvarBound w ≤ c → occursV c w = false := by
      intro w hw; cases w with
      | inl _ => rfl
      | inr x => simp [fvarBound] at hw; simp [occursV]; omega
    simp [occurs, hv u h.1, hv v h.2]
  | rel u v =>
    simp [maxConst] at h
    have hv : ∀ w : V, fvarBound w ≤ c → occursV c w = false := by
      intro w hw; cases w with
      | inl _ => rfl
      | inr x => simp [fvarBound] at hw; simp [occursV]; omega
    simp [occurs, hv u h.1, hv v h.2]
  | imp a b iha ihb =>
    simp [maxConst] at h
    simp [occurs, iha h.1, ihb h.2]
  | all a iha => exact iha h

def listMaxConst (L : List F) : ℕ :=
  L.foldl (fun m φ => max m (maxConst φ)) 0

lemma le_foldl_max (L : List F) (acc : ℕ) : acc ≤ L.foldl (fun m φ => max m (maxConst φ)) acc := by
  induction L generalizing acc with
  | nil => exact le_rfl
  | cons a t ih => exact (le_max_left _ _).trans (ih _)

lemma maxConst_le_foldl (L : List F) (acc : ℕ) {φ : F} (h : φ ∈ L) :
    maxConst φ ≤ L.foldl (fun m ψ => max m (maxConst ψ)) acc := by
  induction L generalizing acc with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.1 h with rfl | ht
    · exact (le_max_right _ _).trans (le_foldl_max t _)
    · exact ih _ ht

def freshConst (Γ Δ : List F) : ℕ :=
  max (listMaxConst Γ) (listMaxConst Δ)

lemma occurs_freshConst_left (Γ Δ : List F) {φ : F} (h : φ ∈ Γ) :
    occurs (freshConst Γ Δ) φ = false :=
  occurs_false_of_maxConst_le φ _ ((maxConst_le_foldl Γ 0 h).trans (le_max_left _ _))

lemma occurs_freshConst_right (Γ Δ : List F) {ψ : F} (h : ψ ∈ Δ) :
    occurs (freshConst Γ Δ) ψ = false :=
  occurs_false_of_maxConst_le ψ _ ((maxConst_le_foldl Δ 0 h).trans (le_max_right _ _))

noncomputable def satStepTask : ℕ → ℕ → List F × List F → List F × List F
  | 0, arg, (Γ, Δ) => (F.eq (.inr arg) (.inr arg) :: Γ, Δ)
  | 1, arg, (Γ, Δ) =>
    if F.eq (.inr arg.unpair.1) (.inr arg.unpair.2) ∈ Γ then
      (F.eq (.inr arg.unpair.2) (.inr arg.unpair.1) :: Γ, Δ)
    else (Γ, Δ)
  | 2, arg, (Γ, Δ) =>
    if F.eq (.inr arg.unpair.1) (.inr arg.unpair.2.unpair.1) ∈ Γ ∧
       F.eq (.inr arg.unpair.2.unpair.1) (.inr arg.unpair.2.unpair.2) ∈ Γ then
      (F.eq (.inr arg.unpair.1) (.inr arg.unpair.2.unpair.2) :: Γ, Δ)
    else (Γ, Δ)
  | 3, arg, (Γ, Δ) =>
    if F.eq (.inr arg.unpair.1) (.inr arg.unpair.2.unpair.1) ∈ Γ ∧
       F.rel (.inr arg.unpair.1) (.inr arg.unpair.2.unpair.2) ∈ Γ then
      (F.rel (.inr arg.unpair.2.unpair.1) (.inr arg.unpair.2.unpair.2) :: Γ, Δ)
    else (Γ, Δ)
  | 4, arg, (Γ, Δ) =>
    if F.eq (.inr arg.unpair.1) (.inr arg.unpair.2.unpair.1) ∈ Γ ∧
       F.rel (.inr arg.unpair.2.unpair.2) (.inr arg.unpair.1) ∈ Γ then
      (F.rel (.inr arg.unpair.2.unpair.2) (.inr arg.unpair.2.unpair.1) :: Γ, Δ)
    else (Γ, Δ)
  | 5, arg, (Γ, Δ) =>
    match decF arg with
    | .imp a b =>
      if F.imp a b ∈ Γ then
        if Classical.propDecidable (Provable Γ (a :: Δ)) |>.decide then
          (b :: Γ, Δ)
        else
          (Γ, a :: Δ)
      else (Γ, Δ)
    | _ => (Γ, Δ)
  | 6, arg, (Γ, Δ) =>
    match decF arg with
    | .imp a b =>
      if F.imp a b ∈ Δ then (a :: Γ, b :: Δ) else (Γ, Δ)
    | _ => (Γ, Δ)
  | 7, arg, (Γ, Δ) =>
    if F.all (decF arg.unpair.1) ∈ Γ then
      (inst 0 arg.unpair.2 (decF arg.unpair.1) :: Γ, Δ)
    else (Γ, Δ)
  | _ + 8, arg, (Γ, Δ) =>
    if F.all (decF arg) ∈ Δ then
      (Γ, inst 0 (freshConst Γ Δ) (decF arg) :: Δ)
    else (Γ, Δ)

noncomputable def satStep (n : ℕ) (s : List F × List F) : List F × List F :=
  satStepTask (n.unpair.1 % 9) (n.unpair.1 / 9) s

lemma satStepTask_subset : ∀ (tag arg : ℕ) (s : List F × List F),
    (∀ φ ∈ s.1, φ ∈ (satStepTask tag arg s).1) ∧ (∀ ψ ∈ s.2, ψ ∈ (satStepTask tag arg s).2)
  | 0, _, (_, _) => ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
  | 1, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 2, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 3, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 4, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 5, arg, (_, _) => by
    dsimp only [satStepTask]
    cases decF arg <;> dsimp only
    all_goals try exact ⟨fun _ h => h, fun _ h => h⟩
    split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 6, arg, (_, _) => by
    dsimp only [satStepTask]
    cases decF arg <;> dsimp only
    all_goals try exact ⟨fun _ h => h, fun _ h => h⟩
    split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | 7, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩
  | _ + 8, _, (_, _) => by
    dsimp only [satStepTask]; split_ifs
    · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨fun _ h => h, fun _ h => h⟩

lemma satStep_subset (n : ℕ) (s : List F × List F) :
    (∀ φ ∈ s.1, φ ∈ (satStep n s).1) ∧ (∀ ψ ∈ s.2, ψ ∈ (satStep n s).2) :=
  satStepTask_subset _ _ s

lemma satStepTask_not_provable : ∀ (tag arg : ℕ) (s : List F × List F),
    ¬ Provable s.1 s.2 → ¬ Provable (satStepTask tag arg s).1 (satStepTask tag arg s).2
  | 0, _, (_, _), h => fun hp => h (Provable.eq_refl _ hp)
  | 1, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.eq_symm _ _ hc hp)
    · exact h
  | 2, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.eq_trans _ _ _ hc.1 hc.2 hp)
    · exact h
  | 3, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.eq_rel_l _ _ _ hc.1 hc.2 hp)
    · exact h
  | 4, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.eq_rel_r _ _ _ hc.1 hc.2 hp)
    · exact h
  | 5, arg, (_, _), h => by
    dsimp only [satStepTask]
    cases decF arg <;> dsimp only
    all_goals try exact h
    split_ifs with hmem hpr
    · simp only [decide_eq_true_eq] at hpr
      exact fun hp => h (Provable.imp_l hmem hpr hp)
    · simp only [decide_eq_true_eq] at hpr
      exact hpr
    · exact h
  | 6, arg, (_, _), h => by
    dsimp only [satStepTask]
    cases decF arg <;> dsimp only
    all_goals try exact h
    split_ifs with hmem
    · exact fun hp => h (Provable.imp_r hmem hp)
    · exact h
  | 7, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.all_l _ hc hp)
    · exact h
  | _ + 8, _, (_, _), h => by
    dsimp only [satStepTask]; split_ifs with hc
    · exact fun hp => h (Provable.all_r _ hc (fun _ hf => occurs_freshConst_left _ _ hf)
        (fun _ hf => occurs_freshConst_right _ _ hf) hp)
    · exact h

lemma satStep_not_provable (n : ℕ) (s : List F × List F) (h : ¬ Provable s.1 s.2) :
    ¬ Provable (satStep n s).1 (satStep n s).2 :=
  satStepTask_not_provable _ _ s h

noncomputable def chain (φ₀ : F) : ℕ → List F × List F
  | 0 => ([φ₀], [])
  | n + 1 => satStep n (chain φ₀ n)

lemma chain_mono (φ₀ : F) {m n : ℕ} (h : m ≤ n) :
    (∀ φ ∈ (chain φ₀ m).1, φ ∈ (chain φ₀ n).1) ∧
    (∀ ψ ∈ (chain φ₀ m).2, ψ ∈ (chain φ₀ n).2) := by
  induction h with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | @step k _ ih =>
    have hs := satStep_subset k (chain φ₀ k)
    exact ⟨fun φ hφ => hs.1 φ (ih.1 φ hφ), fun ψ hψ => hs.2 ψ (ih.2 ψ hψ)⟩

lemma chain_not_provable (φ₀ : F) (h0 : ¬ Provable [φ₀] []) (n : ℕ) :
    ¬ Provable (chain φ₀ n).1 (chain φ₀ n).2 := by
  induction n with
  | zero => exact h0
  | succ n ih => exact satStep_not_provable n (chain φ₀ n) ih

lemma completeness (φ₀ : F) (h0 : ¬ Provable [φ₀] []) (hmb : maxBvar φ₀ = 0) :
    ∃ (M : Type) (_ : Nonempty M) (R : M → M → Prop) (ρ env : ℕ → M), eval M R ρ env φ₀ := by
  let G (φ : F) : Prop := ∃ n, φ ∈ (chain φ₀ n).1
  let D (ψ : F) : Prop := ∃ n, ψ ∈ (chain φ₀ n).2
  have hnot_bot : ¬ G .bot := by
    rintro ⟨n, hn⟩
    exact chain_not_provable φ₀ h0 n (Provable.ax_bot hn)
  have hdisj : ∀ φ, G φ → D φ → False := by
    rintro φ ⟨m, hm⟩ ⟨n, hn⟩
    exact chain_not_provable φ₀ h0 (max m n)
      (Provable.ax_id ((chain_mono φ₀ (le_max_left m n)).1 _ hm)
        ((chain_mono φ₀ (le_max_right m n)).2 _ hn))
  have hrefl : ∀ c, G (F.eq (.inr c) (.inr c)) := by
    intro c
    let n := Nat.pair (9 * c) 0
    refine ⟨n + 1, ?_⟩
    have hunp : n.unpair.1 = 9 * c := by simp [n]
    have htag : n.unpair.1 % 9 = 0 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = c := by rw [hunp]; omega
    rw [chain, satStep, htag, harg]; simp [satStepTask]
  have hsymm : ∀ c d, G (F.eq (.inr c) (.inr d)) → G (F.eq (.inr d) (.inr c)) := by
    rintro c d ⟨m, hm⟩
    let n := Nat.pair (9 * Nat.pair c d + 1) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have hm' : F.eq (.inr c) (.inr d) ∈ (chain φ₀ n).1 := (chain_mono φ₀ hmn).1 _ hm
    refine ⟨n + 1, ?_⟩
    have hunp : n.unpair.1 = 9 * Nat.pair c d + 1 := by simp [n]
    have htag : n.unpair.1 % 9 = 1 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = Nat.pair c d := by rw [hunp]; omega
    rw [chain, satStep, htag, harg]; simp [satStepTask, hm']
  have htrans : ∀ c d e, G (F.eq (.inr c) (.inr d)) → G (F.eq (.inr d) (.inr e)) →
      G (F.eq (.inr c) (.inr e)) := by
    rintro c d e ⟨m1, hm1⟩ ⟨m2, hm2⟩
    let m := max m1 m2
    let n := Nat.pair (9 * Nat.pair c (Nat.pair d e) + 2) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have h1 : F.eq (.inr c) (.inr d) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_left _ _).trans hmn)).1 _ hm1
    have h2 : F.eq (.inr d) (.inr e) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_right _ _).trans hmn)).1 _ hm2
    refine ⟨n + 1, ?_⟩
    have hunp : n.unpair.1 = 9 * Nat.pair c (Nat.pair d e) + 2 := by simp [n]
    have htag : n.unpair.1 % 9 = 2 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = Nat.pair c (Nat.pair d e) := by rw [hunp]; omega
    rw [chain, satStep, htag, harg]; simp [satStepTask, h1, h2]
  have hrell : ∀ c d e, G (F.eq (.inr c) (.inr d)) → G (F.rel (.inr c) (.inr e)) →
      G (F.rel (.inr d) (.inr e)) := by
    rintro c d e ⟨m1, hm1⟩ ⟨m2, hm2⟩
    let m := max m1 m2
    let n := Nat.pair (9 * Nat.pair c (Nat.pair d e) + 3) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have h1 : F.eq (.inr c) (.inr d) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_left _ _).trans hmn)).1 _ hm1
    have h2 : F.rel (.inr c) (.inr e) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_right _ _).trans hmn)).1 _ hm2
    refine ⟨n + 1, ?_⟩
    have hunp : n.unpair.1 = 9 * Nat.pair c (Nat.pair d e) + 3 := by simp [n]
    have htag : n.unpair.1 % 9 = 3 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = Nat.pair c (Nat.pair d e) := by rw [hunp]; omega
    rw [chain, satStep, htag, harg]; simp [satStepTask, h1, h2]
  have hrelr : ∀ c d e, G (F.eq (.inr c) (.inr d)) → G (F.rel (.inr e) (.inr c)) →
      G (F.rel (.inr e) (.inr d)) := by
    rintro c d e ⟨m1, hm1⟩ ⟨m2, hm2⟩
    let m := max m1 m2
    let n := Nat.pair (9 * Nat.pair c (Nat.pair d e) + 4) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have h1 : F.eq (.inr c) (.inr d) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_left _ _).trans hmn)).1 _ hm1
    have h2 : F.rel (.inr e) (.inr c) ∈ (chain φ₀ n).1 :=
      (chain_mono φ₀ ((le_max_right _ _).trans hmn)).1 _ hm2
    refine ⟨n + 1, ?_⟩
    have hunp : n.unpair.1 = 9 * Nat.pair c (Nat.pair d e) + 4 := by simp [n]
    have htag : n.unpair.1 % 9 = 4 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = Nat.pair c (Nat.pair d e) := by rw [hunp]; omega
    rw [chain, satStep, htag, harg]; simp [satStepTask, h1, h2]
  have himpl : ∀ a b, G (F.imp a b) → D a ∨ G b := by
    rintro a b ⟨m, hm⟩
    let n := Nat.pair (9 * encF (F.imp a b) + 5) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have hm' : F.imp a b ∈ (chain φ₀ n).1 := (chain_mono φ₀ hmn).1 _ hm
    have hunp : n.unpair.1 = 9 * encF (F.imp a b) + 5 := by simp [n]
    have htag : n.unpair.1 % 9 = 5 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = encF (F.imp a b) := by rw [hunp]; omega
    by_cases hpr : Provable (chain φ₀ n).1 (a :: (chain φ₀ n).2)
    · right
      refine ⟨n + 1, ?_⟩
      rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm', hpr]
    · left
      refine ⟨n + 1, ?_⟩
      rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm', hpr]
  have himpr : ∀ a b, D (F.imp a b) → G a ∧ D b := by
    rintro a b ⟨m, hm⟩
    let n := Nat.pair (9 * encF (F.imp a b) + 6) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have hm' : F.imp a b ∈ (chain φ₀ n).2 := (chain_mono φ₀ hmn).2 _ hm
    have hunp : n.unpair.1 = 9 * encF (F.imp a b) + 6 := by simp [n]
    have htag : n.unpair.1 % 9 = 6 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = encF (F.imp a b) := by rw [hunp]; omega
    exact ⟨⟨n + 1, by rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm']⟩,
           ⟨n + 1, by rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm']⟩⟩
  have halll : ∀ a c, G (F.all a) → G (inst 0 c a) := by
    rintro a c ⟨m, hm⟩
    let n := Nat.pair (9 * Nat.pair (encF a) c + 7) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have hm' : F.all a ∈ (chain φ₀ n).1 := (chain_mono φ₀ hmn).1 _ hm
    have hunp : n.unpair.1 = 9 * Nat.pair (encF a) c + 7 := by simp [n]
    have htag : n.unpair.1 % 9 = 7 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = Nat.pair (encF a) c := by rw [hunp]; omega
    exact ⟨n + 1, by rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm']⟩
  have hallr : ∀ a, D (F.all a) → ∃ c, D (inst 0 c a) := by
    rintro a ⟨m, hm⟩
    let n := Nat.pair (9 * encF a + 8) m
    have hmn : m ≤ n := Nat.right_le_pair _ _
    have hm' : F.all a ∈ (chain φ₀ n).2 := (chain_mono φ₀ hmn).2 _ hm
    have hunp : n.unpair.1 = 9 * encF a + 8 := by simp [n]
    have htag : n.unpair.1 % 9 = 8 := by rw [hunp]; omega
    have harg : n.unpair.1 / 9 = encF a := by rw [hunp]; omega
    exact ⟨freshConst (chain φ₀ n).1 (chain φ₀ n).2,
      ⟨n + 1, by rw [chain, satStep, htag, harg]; simp [satStepTask, decF_encF, hm']⟩⟩
  let S : Setoid ℕ := ⟨fun c d => G (F.eq (.inr c) (.inr d)), ⟨hrefl, fun h => hsymm _ _ h, fun h1 h2 => htrans _ _ _ h1 h2⟩⟩
  let M := Quotient S
  let R : M → M → Prop := Quotient.lift₂ (fun c d => G (F.rel (.inr c) (.inr d))) fun c₁ d₁ c₂ d₂ hc hd => by
    apply propext
    exact ⟨fun h => hrelr d₁ d₂ c₂ hd (hrell c₁ c₂ d₁ hc h),
           fun h => hrelr d₂ d₁ c₁ (hsymm _ _ hd) (hrell c₂ c₁ d₂ (hsymm _ _ hc) h)⟩
  let ρ : ℕ → M := fun c => Quotient.mk S c
  have htruth : ∀ k φ, fsize φ ≤ k → maxBvar φ = 0 →
      ∀ env : ℕ → M, (G φ → eval M R ρ env φ) ∧ (D φ → ¬ eval M R ρ env φ) := by
    intro k
    induction k with
    | zero =>
      intro φ hsz
      cases φ <;> simp [fsize] at hsz
    | succ k ih =>
      intro φ hsz hmb env
      cases φ with
      | bot => exact ⟨fun h => False.elim (hnot_bot h), fun _ h => h⟩
      | eq u v =>
        cases u with
        | inl i => simp [maxBvar, bvarBound] at hmb
        | inr c =>
          cases v with
          | inl j => simp [maxBvar, bvarBound] at hmb
          | inr d =>
            exact ⟨fun h => Quotient.sound (s := S) h,
                   fun h heq => hdisj _ (Quotient.exact (s := S) heq) h⟩
      | rel u v =>
        cases u with
        | inl i => simp [maxBvar, bvarBound] at hmb
        | inr c =>
          cases v with
          | inl j => simp [maxBvar, bvarBound] at hmb
          | inr d =>
            exact ⟨fun h => h, fun h hG => hdisj _ hG h⟩
      | imp a b =>
        simp [fsize] at hsz
        simp [maxBvar] at hmb
        have iha := ih a (by omega) hmb.1 env
        have ihb := ih b (by omega) hmb.2 env
        refine ⟨fun h ha => ?_, fun h hab => ?_⟩
        · rcases himpl a b h with hDa | hGb
          · exact False.elim (iha.2 hDa ha)
          · exact ihb.1 hGb
        · obtain ⟨hGa, hDb⟩ := himpr a b h
          exact ihb.2 hDb (hab (iha.1 hGa))
      | all a =>
        simp [fsize] at hsz
        simp [maxBvar] at hmb
        have hmb1 : maxBvar a ≤ 1 := by omega
        refine ⟨fun h m => ?_, fun h hall => ?_⟩
        · obtain ⟨c, rfl⟩ := Quotient.exists_rep m
          have hc := halll a c h
          have hsz' : fsize (inst 0 c a) ≤ k := by rw [fsize_inst]; omega
          have hmb' : maxBvar (inst 0 c a) = 0 := Nat.eq_zero_of_le_zero (maxBvar_inst 0 c a hmb1)
          exact (eval_inst_zero c a).1 ((ih (inst 0 c a) hsz' hmb' env).1 hc)
        · obtain ⟨c, hc⟩ := hallr a h
          have hsz' : fsize (inst 0 c a) ≤ k := by rw [fsize_inst]; omega
          have hmb' : maxBvar (inst 0 c a) = 0 := Nat.eq_zero_of_le_zero (maxBvar_inst 0 c a hmb1)
          exact (ih (inst 0 c a) hsz' hmb' env).2 hc ((eval_inst_zero c a).2 (hall (ρ c)))
  refine ⟨M, ⟨ρ 0⟩, R, ρ, fun _ => ρ 0, ?_⟩
  exact (htruth (fsize φ₀) φ₀ le_rfl hmb (fun _ => ρ 0)).1 ⟨0, by simp [chain]⟩

lemma not_cell_nonempty_iff_provable (a : F) (ha : isSnt 0 a = true) :
    ¬ (cell (ofF 0 a)).Nonempty ↔ Provable [a] [] := by
  rw [cell_nonempty_iff_sat a ha]
  constructor
  · intro hnot
    by_contra hnp
    have hmb : maxBvar a = 0 := by
      simp [isSnt] at ha; omega
    exact hnot (completeness a hnp hmb)
  · rintro hp ⟨M, _, R, ρ, env, hev⟩
    obtain ⟨ψ, hψ, _⟩ := soundness hp M R ρ env (by simp [hev])
    cases hψ

-- Section 5: Primrec for F, Proof List Verifier, and Equivalence with Provable

lemma primrec_F_eq : Primrec₂ F.eq := by
  rw [← Primrec₂.encode_iff]
  change Primrec₂ fun u v : V => 4 * Nat.pair (encode u) (encode v) + 1
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 1)

lemma primrec_F_rel : Primrec₂ F.rel := by
  rw [← Primrec₂.encode_iff]
  change Primrec₂ fun u v : V => 4 * Nat.pair (encode u) (encode v) + 2
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 2)

lemma primrec_F_imp : Primrec₂ F.imp := by
  rw [← Primrec₂.encode_iff]
  change Primrec₂ fun a b : F => 4 * Nat.pair (encF a) (encF b) + 3
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)

lemma primrec_F_all : Primrec F.all := by
  rw [← Primrec.encode_iff]
  change Primrec fun a : F => 4 * encF a + 4
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
    (Primrec.const 4)

lemma primrec_F_not : Primrec F.not :=
  primrec_F_imp.comp .id (Primrec.const F.bot)

lemma primrec_F_inf : Primrec₂ F.inf :=
  primrec_F_imp.comp
    (primrec_F_imp.comp Primrec.fst (primrec_F_imp.comp Primrec.snd (Primrec.const F.bot)))
    (Primrec.const F.bot)

lemma primrec_tagF : Primrec tagF :=
  Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1)) (Primrec.const 4))
      (Primrec.const 1))

lemma primrec_payload : Primrec fun φ : F => (encF φ - 1) / 4 :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1)) (Primrec.const 4)

lemma primrec_arg1V : Primrec arg1V :=
  (Primrec.ofNat V).comp (Primrec.fst.comp (Primrec.unpair.comp primrec_payload))

lemma primrec_arg2V : Primrec arg2V :=
  (Primrec.ofNat V).comp (Primrec.snd.comp (Primrec.unpair.comp primrec_payload))

lemma primrec_arg1F : Primrec arg1F :=
  (Primrec.ofNat F).comp (Primrec.fst.comp (Primrec.unpair.comp primrec_payload))

lemma primrec_arg2F : Primrec arg2F :=
  (Primrec.ofNat F).comp (Primrec.snd.comp (Primrec.unpair.comp primrec_payload))

lemma primrec_argAllF : Primrec argAllF :=
  (Primrec.ofNat F).comp primrec_payload

lemma primrec_isRight : Primrec (fun v : V => v.isRight) :=
  (Primrec.sumCasesOn .id (Primrec.const false).to₂ (Primrec.const true).to₂).of_eq fun v => by
    cases v <;> rfl

lemma primrec_bvarBound : Primrec bvarBound :=
  (Primrec.sumCasesOn .id (Primrec.succ.comp Primrec.snd).to₂ (Primrec.const 0).to₂).of_eq fun v => by
    cases v <;> rfl

lemma primrec_occursV : Primrec₂ occursV :=
  (Primrec.eq.comp Primrec.snd (Primrec.sumInr.comp Primrec.fst)).decide.to₂.of_eq fun c v => by
    cases v <;> simp [occursV]

lemma primrec_instV : Primrec fun p : (ℕ × ℕ) × V => instV p.1.1 p.1.2 p.2 := by
  refine (Primrec.sumCasesOn Primrec.snd
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.sumInr.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        (Primrec.sumInl.comp Primrec.snd))).to₂
    (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun p => ?_
  rcases p with ⟨⟨d, c⟩, v⟩
  cases v <;> rfl

lemma primrec_F_rec {α σ : Type} [Primcodable α] [Primcodable σ]
    (f : α → F → σ) (upd : α → α) (hupd : Primrec upd)
    (fBot : α → σ) (hfBot : Primrec fBot)
    (fEq : α → V × V → σ) (hfEq : Primrec₂ fEq)
    (fRel : α → V × V → σ) (hfRel : Primrec₂ fRel)
    (fImp : α → σ × σ → σ) (hfImp : Primrec₂ fImp)
    (fAll : α → σ → σ) (hfAll : Primrec₂ fAll)
    (hBot : ∀ a, f a .bot = fBot a)
    (hEq : ∀ a u v, f a (.eq u v) = fEq a (u, v))
    (hRel : ∀ a u v, f a (.rel u v) = fRel a (u, v))
    (hImp : ∀ a x y, f a (.imp x y) = fImp a (f a x, f a y))
    (hAll : ∀ a x, f a (.all x) = fAll a (f (upd a) x)) :
    Primrec (fun p : α × F => f p.1 p.2) := by
  let m : α × F → ℕ := fun p => encF p.2
  let l : α × F → List (α × F) := fun p =>
    if tagF p.2 = 3 then [(p.1, arg1F p.2), (p.1, arg2F p.2)]
    else if tagF p.2 = 4 then [(upd p.1, argAllF p.2)]
    else []
  let g : α × F → List σ → Option σ := fun p res =>
    if tagF p.2 = 0 then some (fBot p.1)
    else if tagF p.2 = 1 then some (fEq p.1 (arg1V p.2, arg2V p.2))
    else if tagF p.2 = 2 then some (fRel p.1 (arg1V p.2, arg2V p.2))
    else if tagF p.2 = 3 then
      Option.bind res[0]? fun r1 => Option.map (fun r2 => fImp p.1 (r1, r2)) res[1]?
    else
      Option.map (fun r1 => fAll p.1 r1) res[0]?
  have hm : Primrec m := Primrec.encode.comp Primrec.snd
  have hl : Primrec l :=
    Primrec.ite (Primrec.eq.comp (primrec_tagF.comp Primrec.snd) (Primrec.const 3))
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst (primrec_arg1F.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.pair Primrec.fst (primrec_arg2F.comp Primrec.snd))
          (Primrec.const [])))
      (Primrec.ite (Primrec.eq.comp (primrec_tagF.comp Primrec.snd) (Primrec.const 4))
        (Primrec.list_cons.comp (Primrec.pair (hupd.comp Primrec.fst) (primrec_argAllF.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  have hg : Primrec₂ g := by
    refine (Primrec.ite (Primrec.eq.comp (primrec_tagF.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
      (Primrec.option_some.comp (hfBot.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.ite (Primrec.eq.comp (primrec_tagF.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))
        (Primrec.option_some.comp (hfEq.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (primrec_arg1V.comp (Primrec.snd.comp Primrec.fst))
            (primrec_arg2V.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec.ite (Primrec.eq.comp (primrec_tagF.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 2))
          (Primrec.option_some.comp (hfRel.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (primrec_arg1V.comp (Primrec.snd.comp Primrec.fst))
              (primrec_arg2V.comp (Primrec.snd.comp Primrec.fst)))))
          (Primrec.ite (Primrec.eq.comp (primrec_tagF.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 3))
            (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
              (Primrec.option_map
                (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
                (hfImp.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
                  (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂)
            (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
              (hfAll.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂))))).to₂
  refine Primrec.nat_omega_rec' (fun p : α × F => f p.1 p.2) hm hl hg ?_ ?_
  · rintro ⟨a, φ⟩ ⟨a', φ'⟩ hmem
    cases φ with
    | bot => simp [l, tagF_bot] at hmem
    | eq u v => simp [l, tagF_eq] at hmem
    | rel u v => simp [l, tagF_rel] at hmem
    | imp x y =>
      simp [l, tagF_imp, arg1F_imp, arg2F_imp] at hmem
      rcases hmem with ⟨_, hφ⟩ | ⟨_, hφ⟩
      · rw [hφ]; exact encF_lt_imp_left x y
      · rw [hφ]; exact encF_lt_imp_right x y
    | all x =>
      simp [l, tagF_all, argAllF_all] at hmem
      rcases hmem with ⟨_, hφ⟩
      rw [hφ]; exact encF_lt_all x
  · rintro ⟨a, φ⟩
    cases φ with
    | bot => simp [l, g, tagF_bot, hBot]
    | eq u v => simp [l, g, tagF_eq, arg1V_eq, arg2V_eq, hEq]
    | rel u v => simp [l, g, tagF_rel, arg1V_rel, arg2V_rel, hRel]
    | imp x y => simp [l, g, tagF_imp, arg1F_imp, arg2F_imp, hImp]
    | all x => simp [l, g, tagF_all, argAllF_all, hAll]

lemma primrec_hasFvar : Primrec hasFvar := by
  have h : Primrec (fun p : Unit × F => hasFvar p.2) :=
    primrec_F_rec (fun _ => hasFvar) id .id
      (fun _ => false) (Primrec.const false)
      (fun _ uv => uv.1.isRight || uv.2.isRight)
      (Primrec.or.comp (primrec_isRight.comp (Primrec.fst.comp Primrec.snd))
        (primrec_isRight.comp (Primrec.snd.comp Primrec.snd))).to₂
      (fun _ uv => uv.1.isRight || uv.2.isRight)
      (Primrec.or.comp (primrec_isRight.comp (Primrec.fst.comp Primrec.snd))
        (primrec_isRight.comp (Primrec.snd.comp Primrec.snd))).to₂
      (fun _ ab => ab.1 || ab.2)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
      (fun _ a => a) Primrec.snd.to₂
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact h.comp (Primrec.pair (Primrec.const ()) .id)

lemma primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b => by simp [max_def]

lemma primrec_maxBvar : Primrec maxBvar := by
  have h : Primrec (fun p : Unit × F => maxBvar p.2) :=
    primrec_F_rec (fun _ => maxBvar) id .id
      (fun _ => 0) (Primrec.const 0)
      (fun _ uv => max (bvarBound uv.1) (bvarBound uv.2))
      (primrec_nat_max.comp (primrec_bvarBound.comp (Primrec.fst.comp Primrec.snd))
        (primrec_bvarBound.comp (Primrec.snd.comp Primrec.snd))).to₂
      (fun _ uv => max (bvarBound uv.1) (bvarBound uv.2))
      (primrec_nat_max.comp (primrec_bvarBound.comp (Primrec.fst.comp Primrec.snd))
        (primrec_bvarBound.comp (Primrec.snd.comp Primrec.snd))).to₂
      (fun _ ab => max ab.1 ab.2)
      (primrec_nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
      (fun _ a => a - 1) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to₂
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact h.comp (Primrec.pair (Primrec.const ()) .id)

lemma primrec_isSnt0 : Primrec (isSnt 0) :=
  Primrec.and.comp (Primrec.not.comp primrec_hasFvar)
    (Primrec.nat_le.comp primrec_maxBvar (Primrec.const 0)).decide

lemma primrec_occurs : Primrec fun p : ℕ × F => occurs p.1 p.2 :=
  primrec_F_rec occurs id .id
    (fun _ => false) (Primrec.const false)
    (fun c uv => occursV c uv.1 || occursV c uv.2)
    (Primrec.or.comp (primrec_occursV.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec_occursV.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
    (fun c uv => occursV c uv.1 || occursV c uv.2)
    (Primrec.or.comp (primrec_occursV.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec_occursV.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
    (fun _ ab => ab.1 || ab.2)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ a => a) Primrec.snd.to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

lemma primrec_inst : Primrec fun p : (ℕ × ℕ) × F => inst p.1.1 p.1.2 p.2 :=
  primrec_F_rec (fun dc => inst dc.1 dc.2) (fun dc => (dc.1 + 1, dc.2))
    (Primrec.pair (Primrec.succ.comp Primrec.fst) Primrec.snd)
    (fun _ => .bot) (Primrec.const F.bot)
    (fun dc uv => .eq (instV dc.1 dc.2 uv.1) (instV dc.1 dc.2 uv.2))
    (primrec_F_eq.comp (primrec_instV.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (primrec_instV.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))).to₂
    (fun dc uv => .rel (instV dc.1 dc.2 uv.1) (instV dc.1 dc.2 uv.2))
    (primrec_F_rel.comp (primrec_instV.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (primrec_instV.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))).to₂
    (fun _ ab => .imp ab.1 ab.2)
    (primrec_F_imp.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    (fun _ a => .all a) (primrec_F_all.comp Primrec.snd).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

-- Proof list verifier

abbrev Seq := List F × List F

lemma eq_of_tagF_one {φ : F} (h : tagF φ = 1) : φ = .eq (arg1V φ) (arg2V φ) := by
  cases φ <;> simp [tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all, arg1V_eq, arg2V_eq] at h ⊢

lemma eq_of_tagF_two {φ : F} (h : tagF φ = 2) : φ = .rel (arg1V φ) (arg2V φ) := by
  cases φ <;> simp [tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all, arg1V_rel, arg2V_rel] at h ⊢

lemma eq_of_tagF_three {φ : F} (h : tagF φ = 3) : φ = .imp (arg1F φ) (arg2F φ) := by
  cases φ <;> simp [tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all, arg1F_imp, arg2F_imp] at h ⊢

lemma eq_of_tagF_four {φ : F} (h : tagF φ = 4) : φ = .all (argAllF φ) := by
  cases φ <;> simp [tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all, argAllF_all] at h ⊢

lemma eq_inr_of_isRight {v : V} (h : v.isRight = true) : ∃ c : ℕ, v = .inr c := by
  cases v with
  | inl _ => simp at h
  | inr c => exact ⟨c, rfl⟩

def stepValid (prev : List Seq) (Γ Δ : List F) (c : ℕ) : Prop :=
  F.bot ∈ Γ ∨
  (∃ φ ∈ Γ, φ ∈ Δ) ∨
  (F.eq (.inr c) (.inr c) :: Γ, Δ) ∈ prev ∨
  (∃ φ ∈ Γ, tagF φ = 1 ∧ (arg1V φ).isRight = true ∧ (arg2V φ).isRight = true ∧
    (F.eq (arg2V φ) (arg1V φ) :: Γ, Δ) ∈ prev) ∨
  (∃ φ₁ ∈ Γ, ∃ φ₂ ∈ Γ, tagF φ₁ = 1 ∧ tagF φ₂ = 1 ∧
    (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
    arg2V φ₁ = arg1V φ₂ ∧ (F.eq (arg1V φ₁) (arg2V φ₂) :: Γ, Δ) ∈ prev) ∨
  (∃ φ₁ ∈ Γ, ∃ φ₂ ∈ Γ, tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
    (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
    arg1V φ₁ = arg1V φ₂ ∧ (F.rel (arg2V φ₁) (arg2V φ₂) :: Γ, Δ) ∈ prev) ∨
  (∃ φ₁ ∈ Γ, ∃ φ₂ ∈ Γ, tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
    (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg1V φ₂).isRight = true ∧
    arg1V φ₁ = arg2V φ₂ ∧ (F.rel (arg1V φ₂) (arg2V φ₁) :: Γ, Δ) ∈ prev) ∨
  (∃ φ ∈ Γ, tagF φ = 3 ∧ (Γ, arg1F φ :: Δ) ∈ prev ∧ (arg2F φ :: Γ, Δ) ∈ prev) ∨
  (∃ ψ ∈ Δ, tagF ψ = 3 ∧ (arg1F ψ :: Γ, arg2F ψ :: Δ) ∈ prev) ∨
  (∃ φ ∈ Γ, tagF φ = 4 ∧ (inst 0 c (argAllF φ) :: Γ, Δ) ∈ prev) ∨
  (∃ ψ ∈ Δ, tagF ψ = 4 ∧ (∀ φ ∈ Γ, occurs c φ = false) ∧ (∀ χ ∈ Δ, occurs c χ = false) ∧
    (Γ, inst 0 c (argAllF ψ) :: Δ) ∈ prev)

noncomputable instance (prev : List Seq) (Γ Δ : List F) (c : ℕ) :
    Decidable (stepValid prev Γ Δ c) :=
  Classical.propDecidable _

lemma stepValid_mono {prev₁ prev₂ : List Seq} (hsub : ∀ s ∈ prev₁, s ∈ prev₂)
    {Γ Δ : List F} {c : ℕ} (h : stepValid prev₁ Γ Δ c) : stepValid prev₂ Γ Δ c := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (hsub _ h)))
  · rcases h with ⟨φ, h1, h2, h3, h4, h5⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, h1, h2, h3, h4, hsub _ h5⟩)))
  · rcases h with ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, hsub _ h9⟩))))
  · rcases h with ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, hsub _ h9⟩)))))
  · rcases h with ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ₁, h1, φ₂, h2, h3, h4, h5, h6, h7, h8, hsub _ h9⟩))))))
  · rcases h with ⟨φ, h1, h2, h3, h4⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, h1, h2, hsub _ h3, hsub _ h4⟩)))))))
  · rcases h with ⟨ψ, h1, h2, h3⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, h1, h2, hsub _ h3⟩))))))))
  · rcases h with ⟨φ, h1, h2, h3⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, h1, h2, hsub _ h3⟩)))))))))
  · rcases h with ⟨ψ, h1, h2, h3, h4, h5⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, h1, h2, h3, h4, hsub _ h5⟩)))))))))

lemma stepValid_sound {prev : List Seq} (hprev : ∀ s ∈ prev, Provable s.1 s.2)
    {Γ Δ : List F} {c : ℕ} (h : stepValid prev Γ Δ c) : Provable Γ Δ := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Provable.ax_bot h
  · rcases h with ⟨φ, h1, h2⟩; exact Provable.ax_id h1 h2
  · exact Provable.eq_refl c (hprev _ h)
  · rcases h with ⟨φ, hmem, htag, hr1, hr2, hp⟩
    obtain ⟨x, hx⟩ := eq_inr_of_isRight hr1
    obtain ⟨y, hy⟩ := eq_inr_of_isRight hr2
    have hφ := eq_of_tagF_one htag
    rw [hφ, hx, hy] at hmem
    rw [hx, hy] at hp
    exact Provable.eq_symm x y hmem (hprev _ hp)
  · rcases h with ⟨φ₁, hm1, φ₂, hm2, ht1, ht2, hr1, hr2, hr3, heq, hp⟩
    obtain ⟨x, hx⟩ := eq_inr_of_isRight hr1
    obtain ⟨y, hy⟩ := eq_inr_of_isRight hr2
    obtain ⟨z, hz⟩ := eq_inr_of_isRight hr3
    have hφ1 := eq_of_tagF_one ht1
    have hφ2 := eq_of_tagF_one ht2
    rw [hφ1, hx, hy] at hm1
    rw [hφ2, ← heq, hy, hz] at hm2
    rw [hx, hz] at hp
    exact Provable.eq_trans x y z hm1 hm2 (hprev _ hp)
  · rcases h with ⟨φ₁, hm1, φ₂, hm2, ht1, ht2, hr1, hr2, hr3, heq, hp⟩
    obtain ⟨x, hx⟩ := eq_inr_of_isRight hr1
    obtain ⟨y, hy⟩ := eq_inr_of_isRight hr2
    obtain ⟨z, hz⟩ := eq_inr_of_isRight hr3
    have hφ1 := eq_of_tagF_one ht1
    have hφ2 := eq_of_tagF_two ht2
    rw [hφ1, hx, hy] at hm1
    rw [hφ2, ← heq, hx, hz] at hm2
    rw [hy, hz] at hp
    exact Provable.eq_rel_l x y z hm1 hm2 (hprev _ hp)
  · rcases h with ⟨φ₁, hm1, φ₂, hm2, ht1, ht2, hr1, hr2, hr3, heq, hp⟩
    obtain ⟨x, hx⟩ := eq_inr_of_isRight hr1
    obtain ⟨y, hy⟩ := eq_inr_of_isRight hr2
    obtain ⟨z, hz⟩ := eq_inr_of_isRight hr3
    have hφ1 := eq_of_tagF_one ht1
    have hφ2 := eq_of_tagF_two ht2
    rw [hφ1, hx, hy] at hm1
    rw [hφ2, ← heq, hx, hz] at hm2
    rw [hy, hz] at hp
    exact Provable.eq_rel_r x y z hm1 hm2 (hprev _ hp)
  · rcases h with ⟨φ, hmem, htag, hp1, hp2⟩
    have hφ := eq_of_tagF_three htag
    rw [hφ] at hmem
    exact Provable.imp_l hmem (hprev _ hp1) (hprev _ hp2)
  · rcases h with ⟨ψ, hmem, htag, hp⟩
    have hψ := eq_of_tagF_three htag
    rw [hψ] at hmem
    exact Provable.imp_r hmem (hprev _ hp)
  · rcases h with ⟨φ, hmem, htag, hp⟩
    have hφ := eq_of_tagF_four htag
    rw [hφ] at hmem
    exact Provable.all_l c hmem (hprev _ hp)
  · rcases h with ⟨ψ, hmem, htag, hΓc, hΔc, hp⟩
    have hψ := eq_of_tagF_four htag
    rw [hψ] at hmem
    exact Provable.all_r c hmem hΓc hΔc (hprev _ hp)

def isProof (P : List (Seq × ℕ)) : Prop :=
  ∀ i < P.length, match P[i]? with
    | some ((Γ, Δ), c) => stepValid ((P.take i).map Prod.fst) Γ Δ c
    | none => True

noncomputable instance (P : List (Seq × ℕ)) : Decidable (isProof P) :=
  Classical.propDecidable _

lemma isProof_append {P₁ P₂ : List (Seq × ℕ)} (h1 : isProof P₁) (h2 : isProof P₂) :
    isProof (P₁ ++ P₂) := by
  intro i hi
  by_cases hlt : i < P₁.length
  · have hget : (P₁ ++ P₂)[i]? = P₁[i]? := List.getElem?_append_left hlt
    have htake : (P₁ ++ P₂).take i = P₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
    rw [hget, htake]
    exact h1 i hlt
  · have hj : i - P₁.length < P₂.length := by simp at hi; omega
    have hge : P₁.length ≤ i := Nat.le_of_not_lt hlt
    have hget : (P₁ ++ P₂)[i]? = P₂[i - P₁.length]? := List.getElem?_append_right hge
    have htake : (P₁ ++ P₂).take i = P₁ ++ P₂.take (i - P₁.length) := by
      rw [List.take_append, List.take_of_length_le hge]
    rw [hget, htake]
    have h2j := h2 (i - P₁.length) hj
    cases hP2 : P₂[i - P₁.length]? with
    | none => trivial
    | some x =>
      rw [hP2] at h2j
      rcases x with ⟨⟨Γ, Δ⟩, c⟩
      refine stepValid_mono ?_ h2j
      intro s hs
      rw [List.map_append]
      exact List.mem_append_right _ hs

lemma isProof_snoc {P : List (Seq × ℕ)} (hP : isProof P) {Γ Δ : List F} {c : ℕ}
    (hstep : stepValid (P.map Prod.fst) Γ Δ c) : isProof (P ++ [((Γ, Δ), c)]) := by
  intro i hi
  simp at hi
  by_cases hlt : i < P.length
  · have hget : (P ++ [((Γ, Δ), c)])[i]? = P[i]? := List.getElem?_append_left hlt
    have htake : (P ++ [((Γ, Δ), c)]).take i = P.take i :=
      List.take_append_of_le_length (Nat.le_of_lt hlt)
    rw [hget, htake]
    exact hP i hlt
  · have heq : i = P.length := by omega
    subst heq
    have hget : (P ++ [((Γ, Δ), c)])[P.length]? = some ((Γ, Δ), c) := by
      rw [List.getElem?_append_right le_rfl]; simp
    have htake : (P ++ [((Γ, Δ), c)]).take P.length = P := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    rw [hget, htake]
    exact hstep

lemma provable_iff_exists_proof (Γ Δ : List F) :
    Provable Γ Δ ↔ ∃ P : List (Seq × ℕ), isProof P ∧ (Γ, Δ) ∈ P.map Prod.fst := by
  constructor
  · intro hp
    induction hp with
    | @ax_bot Γ Δ hbot =>
      refine ⟨[((Γ, Δ), 0)], ?_, by simp⟩
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; exact Or.inl hbot
    | @ax_id Γ Δ φ h1 h2 =>
      refine ⟨[((Γ, Δ), 0)], ?_, by simp⟩
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; exact Or.inr (Or.inl ⟨φ, h1, h2⟩)
    | @eq_refl Γ Δ c _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), c)], isProof_snoc hP ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inl hmem))
    | @eq_symm Γ Δ c d hcd _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), 0)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨F.eq (.inr c) (.inr d), hcd, tagF_eq _ _, ?_, ?_, ?_⟩)))
      · simp [arg1V_eq]
      · simp [arg2V_eq]
      · simpa [arg1V_eq, arg2V_eq] using hmem
    | @eq_trans Γ Δ c d e hcd hde _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), 0)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.eq (.inr c) (.inr d), hcd, F.eq (.inr d) (.inr e), hde,
          tagF_eq _ _, tagF_eq _ _, ?_, ?_, ?_, ?_, ?_⟩))))
      · simp [arg1V_eq]
      · simp [arg2V_eq]
      · simp [arg2V_eq]
      · simp [arg1V_eq, arg2V_eq]
      · simpa [arg1V_eq, arg2V_eq] using hmem
    | @eq_rel_l Γ Δ c d e hcd hce _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), 0)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.eq (.inr c) (.inr d), hcd, F.rel (.inr c) (.inr e), hce,
          tagF_eq _ _, tagF_rel _ _, ?_, ?_, ?_, ?_, ?_⟩)))))
      · simp [arg1V_eq]
      · simp [arg2V_eq]
      · simp [arg2V_rel]
      · simp [arg1V_eq, arg1V_rel]
      · simpa [arg2V_eq, arg2V_rel] using hmem
    | @eq_rel_r Γ Δ c d e hcd hec _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), 0)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.eq (.inr c) (.inr d), hcd, F.rel (.inr e) (.inr c), hec,
          tagF_eq _ _, tagF_rel _ _, ?_, ?_, ?_, ?_, ?_⟩))))))
      · simp [arg1V_eq]
      · simp [arg2V_eq]
      · simp [arg1V_rel]
      · simp [arg1V_eq, arg2V_rel]
      · simpa [arg1V_rel, arg2V_eq] using hmem
    | @imp_l Γ Δ a b hab _ _ ih1 ih2 =>
      rcases ih1 with ⟨P₁, hP1, hm1⟩
      rcases ih2 with ⟨P₂, hP2, hm2⟩
      refine ⟨(P₁ ++ P₂) ++ [((Γ, Δ), 0)], isProof_snoc (isProof_append hP1 hP2) ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.imp a b, hab, tagF_imp _ _, ?_, ?_⟩)))))))
      · rw [arg1F_imp, List.map_append]; exact List.mem_append_left _ hm1
      · rw [arg2F_imp, List.map_append]; exact List.mem_append_right _ hm2
    | @imp_r Γ Δ a b hab _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), 0)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.imp a b, hab, tagF_imp _ _, ?_⟩))))))))
      simpa [arg1F_imp, arg2F_imp] using hmem
    | @all_l Γ Δ a c ha _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), c)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨F.all a, ha, tagF_all _, ?_⟩)))))))))
      simpa [argAllF_all] using hmem
    | @all_r Γ Δ a c ha hΓc hΔc _ ih =>
      rcases ih with ⟨P, hP, hmem⟩
      refine ⟨P ++ [((Γ, Δ), c)], isProof_snoc hP ?_, by simp⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨F.all a, ha, tagF_all _, hΓc, hΔc, ?_⟩)))))))))
      simpa [argAllF_all] using hmem
  · rintro ⟨P, hP, hmem⟩
    have hall : ∀ i (hi : i < P.length), Provable P[i].1.1 P[i].1.2 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        have hstep := hP i hi
        rw [List.getElem?_eq_getElem hi] at hstep
        refine stepValid_sound ?_ hstep
        intro s hs
        rw [List.mem_map] at hs
        rcases hs with ⟨x, hx, rfl⟩
        rw [List.mem_take_iff_getElem] at hx
        rcases hx with ⟨j, hj, hxj⟩
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        have hjP : j < P.length := lt_trans hji hi
        rw [← hxj]
        exact ih j hji hjP
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, heq⟩
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have := hall i hi
    rw [heq] at this
    exact this

lemma primrecRel_list_mem {α : Type} [Primcodable α] :
    PrimrecRel (fun (a : α) (L : List α) => a ∈ L) := by
  have h : PrimrecRel (fun (L : List α) (a : α) => ∃ x ∈ L, x = a) :=
    PrimrecRel.exists_mem_list Primrec.eq
  exact (h.comp Primrec.snd Primrec.fst).of_eq fun p => by simp

lemma primrecPred_stepValid :
    PrimrecPred (fun x : List Seq × (List F × List F) × ℕ => stepValid x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  -- Projections of x = (prev, ((Γ, Δ), c))
  let pPrev : List Seq × (List F × List F) × ℕ → List Seq := Prod.fst
  let pG : List Seq × (List F × List F) × ℕ → List F := fun x => x.2.1.1
  let pD : List Seq × (List F × List F) × ℕ → List F := fun x => x.2.1.2
  let pC : List Seq × (List F × List F) × ℕ → ℕ := fun x => x.2.2
  have hpPrev : Primrec pPrev := Primrec.fst
  have hpG : Primrec pG := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hpD : Primrec pD := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hpC : Primrec pC := Primrec.snd.comp Primrec.snd
  have h1 : PrimrecPred fun x => F.bot ∈ pG x :=
    primrecRel_list_mem.comp (Primrec.const F.bot) hpG
  have h2 : PrimrecPred fun x => ∃ φ ∈ pG x, φ ∈ pD x :=
    (PrimrecRel.exists_mem_list primrecRel_list_mem).comp hpG hpD
  have h3 : PrimrecPred fun x => (F.eq (.inr (pC x)) (.inr (pC x)) :: pG x, pD x) ∈ pPrev x :=
    primrecRel_list_mem.comp
      (Primrec.pair
        (Primrec.list_cons.comp
          (primrec_F_eq.comp (Primrec.sumInr.comp hpC) (Primrec.sumInr.comp hpC)) hpG)
        hpD)
      hpPrev
  have h4 : PrimrecPred fun x => ∃ φ ∈ pG x,
      tagF φ = 1 ∧ (arg1V φ).isRight = true ∧ (arg2V φ).isRight = true ∧
      (F.eq (arg2V φ) (arg1V φ) :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ x =>
      tagF φ = 1 ∧ (arg1V φ).isRight = true ∧ (arg2V φ).isRight = true ∧
      (F.eq (arg2V φ) (arg1V φ) :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    exact (Primrec.eq.comp (primrec_tagF.comp Primrec.fst) (Primrec.const 1)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg1V.comp Primrec.fst)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp Primrec.fst)) (Primrec.const true)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_F_eq.comp (primrec_arg2V.comp Primrec.fst) (primrec_arg1V.comp Primrec.fst))
            (hpG.comp Primrec.snd))
          (hpD.comp Primrec.snd))
        (hpPrev.comp Primrec.snd)
  have h5 : PrimrecPred fun x => ∃ φ₁ ∈ pG x, ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 1 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg2V φ₁ = arg1V φ₂ ∧ (F.eq (arg1V φ₁) (arg2V φ₂) :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ₁ x => ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 1 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg2V φ₁ = arg1V φ₂ ∧ (F.eq (arg1V φ₁) (arg2V φ₂) :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    refine (PrimrecRel.exists_mem_list (R := fun φ₂ (p : F × (List Seq × (List F × List F) × ℕ)) =>
      tagF p.1 = 1 ∧ tagF φ₂ = 1 ∧
      (arg1V p.1).isRight = true ∧ (arg2V p.1).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg2V p.1 = arg1V φ₂ ∧ (F.eq (arg1V p.1) (arg2V φ₂) :: pG p.2, pD p.2) ∈ pPrev p.2) ?_).comp
      (hpG.comp Primrec.snd) .id
    let q1 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.2.1
    let q2 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.1
    let qx : F × (F × (List Seq × (List F × List F) × ℕ)) → List Seq × (List F × List F) × ℕ := fun z => z.2.2
    have hq1 : Primrec q1 := Primrec.fst.comp Primrec.snd
    have hq2 : Primrec q2 := Primrec.fst
    have hqx : Primrec qx := Primrec.snd.comp Primrec.snd
    exact (Primrec.eq.comp (primrec_tagF.comp hq1) (Primrec.const 1)).and <|
      (Primrec.eq.comp (primrec_tagF.comp hq2) (Primrec.const 1)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg1V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp hq2)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_arg2V.comp hq1) (primrec_arg1V.comp hq2)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_F_eq.comp (primrec_arg1V.comp hq1) (primrec_arg2V.comp hq2)) (hpG.comp hqx))
          (hpD.comp hqx))
        (hpPrev.comp hqx)
  have h6 : PrimrecPred fun x => ∃ φ₁ ∈ pG x, ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg1V φ₁ = arg1V φ₂ ∧ (F.rel (arg2V φ₁) (arg2V φ₂) :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ₁ x => ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg1V φ₁ = arg1V φ₂ ∧ (F.rel (arg2V φ₁) (arg2V φ₂) :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    refine (PrimrecRel.exists_mem_list (R := fun φ₂ (p : F × (List Seq × (List F × List F) × ℕ)) =>
      tagF p.1 = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V p.1).isRight = true ∧ (arg2V p.1).isRight = true ∧ (arg2V φ₂).isRight = true ∧
      arg1V p.1 = arg1V φ₂ ∧ (F.rel (arg2V p.1) (arg2V φ₂) :: pG p.2, pD p.2) ∈ pPrev p.2) ?_).comp
      (hpG.comp Primrec.snd) .id
    let q1 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.2.1
    let q2 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.1
    let qx : F × (F × (List Seq × (List F × List F) × ℕ)) → List Seq × (List F × List F) × ℕ := fun z => z.2.2
    have hq1 : Primrec q1 := Primrec.fst.comp Primrec.snd
    have hq2 : Primrec q2 := Primrec.fst
    have hqx : Primrec qx := Primrec.snd.comp Primrec.snd
    exact (Primrec.eq.comp (primrec_tagF.comp hq1) (Primrec.const 1)).and <|
      (Primrec.eq.comp (primrec_tagF.comp hq2) (Primrec.const 2)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg1V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp hq2)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_arg1V.comp hq1) (primrec_arg1V.comp hq2)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_F_rel.comp (primrec_arg2V.comp hq1) (primrec_arg2V.comp hq2)) (hpG.comp hqx))
          (hpD.comp hqx))
        (hpPrev.comp hqx)
  have h7 : PrimrecPred fun x => ∃ φ₁ ∈ pG x, ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg1V φ₂).isRight = true ∧
      arg1V φ₁ = arg2V φ₂ ∧ (F.rel (arg1V φ₂) (arg2V φ₁) :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ₁ x => ∃ φ₂ ∈ pG x,
      tagF φ₁ = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V φ₁).isRight = true ∧ (arg2V φ₁).isRight = true ∧ (arg1V φ₂).isRight = true ∧
      arg1V φ₁ = arg2V φ₂ ∧ (F.rel (arg1V φ₂) (arg2V φ₁) :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    refine (PrimrecRel.exists_mem_list (R := fun φ₂ (p : F × (List Seq × (List F × List F) × ℕ)) =>
      tagF p.1 = 1 ∧ tagF φ₂ = 2 ∧
      (arg1V p.1).isRight = true ∧ (arg2V p.1).isRight = true ∧ (arg1V φ₂).isRight = true ∧
      arg1V p.1 = arg2V φ₂ ∧ (F.rel (arg1V φ₂) (arg2V p.1) :: pG p.2, pD p.2) ∈ pPrev p.2) ?_).comp
      (hpG.comp Primrec.snd) .id
    let q1 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.2.1
    let q2 : F × (F × (List Seq × (List F × List F) × ℕ)) → F := fun z => z.1
    let qx : F × (F × (List Seq × (List F × List F) × ℕ)) → List Seq × (List F × List F) × ℕ := fun z => z.2.2
    have hq1 : Primrec q1 := Primrec.fst.comp Primrec.snd
    have hq2 : Primrec q2 := Primrec.fst
    have hqx : Primrec qx := Primrec.snd.comp Primrec.snd
    exact (Primrec.eq.comp (primrec_tagF.comp hq1) (Primrec.const 1)).and <|
      (Primrec.eq.comp (primrec_tagF.comp hq2) (Primrec.const 2)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg1V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg2V.comp hq1)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_isRight.comp (primrec_arg1V.comp hq2)) (Primrec.const true)).and <|
      (Primrec.eq.comp (primrec_arg1V.comp hq1) (primrec_arg2V.comp hq2)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_F_rel.comp (primrec_arg1V.comp hq2) (primrec_arg2V.comp hq1)) (hpG.comp hqx))
          (hpD.comp hqx))
        (hpPrev.comp hqx)
  have h8 : PrimrecPred fun x => ∃ φ ∈ pG x, tagF φ = 3 ∧
      (pG x, arg1F φ :: pD x) ∈ pPrev x ∧ (arg2F φ :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ x => tagF φ = 3 ∧
      (pG x, arg1F φ :: pD x) ∈ pPrev x ∧ (arg2F φ :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    exact (Primrec.eq.comp (primrec_tagF.comp Primrec.fst) (Primrec.const 3)).and <|
      (primrecRel_list_mem.comp
        (Primrec.pair (hpG.comp Primrec.snd)
          (Primrec.list_cons.comp (primrec_arg1F.comp Primrec.fst) (hpD.comp Primrec.snd)))
        (hpPrev.comp Primrec.snd)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp (primrec_arg2F.comp Primrec.fst) (hpG.comp Primrec.snd))
          (hpD.comp Primrec.snd))
        (hpPrev.comp Primrec.snd)
  have h9 : PrimrecPred fun x => ∃ ψ ∈ pD x, tagF ψ = 3 ∧
      (arg1F ψ :: pG x, arg2F ψ :: pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun ψ x => tagF ψ = 3 ∧
      (arg1F ψ :: pG x, arg2F ψ :: pD x) ∈ pPrev x) ?_).comp hpD .id
    exact (Primrec.eq.comp (primrec_tagF.comp Primrec.fst) (Primrec.const 3)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp (primrec_arg1F.comp Primrec.fst) (hpG.comp Primrec.snd))
          (Primrec.list_cons.comp (primrec_arg2F.comp Primrec.fst) (hpD.comp Primrec.snd)))
        (hpPrev.comp Primrec.snd)
  have h10 : PrimrecPred fun x => ∃ φ ∈ pG x, tagF φ = 4 ∧
      (inst 0 (pC x) (argAllF φ) :: pG x, pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun φ x => tagF φ = 4 ∧
      (inst 0 (pC x) (argAllF φ) :: pG x, pD x) ∈ pPrev x) ?_).comp hpG .id
    exact (Primrec.eq.comp (primrec_tagF.comp Primrec.fst) (Primrec.const 4)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_inst.comp (Primrec.pair (Primrec.pair (Primrec.const 0) (hpC.comp Primrec.snd))
              (primrec_argAllF.comp Primrec.fst)))
            (hpG.comp Primrec.snd))
          (hpD.comp Primrec.snd))
        (hpPrev.comp Primrec.snd)
  have h11 : PrimrecPred fun x => ∃ ψ ∈ pD x, tagF ψ = 4 ∧
      (∀ φ ∈ pG x, occurs (pC x) φ = false) ∧ (∀ χ ∈ pD x, occurs (pC x) χ = false) ∧
      (pG x, inst 0 (pC x) (argAllF ψ) :: pD x) ∈ pPrev x := by
    refine (PrimrecRel.exists_mem_list (R := fun ψ x => tagF ψ = 4 ∧
      (∀ φ ∈ pG x, occurs (pC x) φ = false) ∧ (∀ χ ∈ pD x, occurs (pC x) χ = false) ∧
      (pG x, inst 0 (pC x) (argAllF ψ) :: pD x) ∈ pPrev x) ?_).comp hpD .id
    have hocc : PrimrecRel fun (φ : F) (c : ℕ) => occurs c φ = false :=
      Primrec.eq.comp (primrec_occurs.comp (Primrec.pair Primrec.snd Primrec.fst)) (Primrec.const false)
    exact (Primrec.eq.comp (primrec_tagF.comp Primrec.fst) (Primrec.const 4)).and <|
      ((PrimrecRel.forall_mem_list hocc).comp (hpG.comp Primrec.snd) (hpC.comp Primrec.snd)).and <|
      ((PrimrecRel.forall_mem_list hocc).comp (hpD.comp Primrec.snd) (hpC.comp Primrec.snd)).and <|
      primrecRel_list_mem.comp
        (Primrec.pair (hpG.comp Primrec.snd)
          (Primrec.list_cons.comp
            (primrec_inst.comp (Primrec.pair (Primrec.pair (Primrec.const 0) (hpC.comp Primrec.snd))
              (primrec_argAllF.comp Primrec.fst)))
            (hpD.comp Primrec.snd)))
        (hpPrev.comp Primrec.snd)
  exact h1.or (h2.or (h3.or (h4.or (h5.or (h6.or (h7.or (h8.or (h9.or (h10.or h11)))))))))

lemma primrecRel_forall_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun n (y : β) => ∀ x < n, R x y :=
  ((PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun p => by simp

lemma primrecPred_isProof : PrimrecPred isProof := by
  have hstep : PrimrecRel fun (i : ℕ) (P : List (Seq × ℕ)) =>
      match P[i]? with
      | some ((Γ, Δ), c) => stepValid ((P.take i).map Prod.fst) Γ Δ c
      | none => True := by
    have hopt : Primrec (fun p : ℕ × List (Seq × ℕ) =>
        match p.2[p.1]? with
        | some s => decide (stepValid ((p.2.take p.1).map Prod.fst) s.1.1 s.1.2 s.2)
        | none => true) :=
      (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const true)
        (primrecPred_stepValid.decide.comp
          (Primrec.pair
            (Primrec.list_map (Primrec.list_take.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd).to₂)
            Primrec.snd)).to₂).of_eq fun p => by
        cases p.2[p.1]? <;> rfl
    exact (Primrec.eq.comp hopt (Primrec.const true)).of_eq fun p => by
      cases hq : p.2[p.1]? with
      | none => simp [hq]
      | some s => rcases s with ⟨⟨Γ, Δ⟩, c⟩; simp [hq]
  exact (primrecRel_forall_lt hstep).comp Primrec.list_length Primrec.id

-- Section 6: Syntactic Split and Final Theorem

def deInf (φ : F) : Option (F × F) :=
  if tagF φ = 3 ∧ tagF (arg2F φ) = 0 ∧ tagF (arg1F φ) = 3 ∧
     tagF (arg2F (arg1F φ)) = 3 ∧ tagF (arg2F (arg2F (arg1F φ))) = 0 then
    some (arg1F (arg1F φ), arg1F (arg2F (arg1F φ)))
  else none

lemma deInf_iff (φ a q : F) : deInf φ = some (a, q) ↔ φ = F.inf a q := by
  constructor
  · intro h
    unfold deInf at h
    split_ifs at h with hc
    · rcases hc with ⟨h1, h2, h3, h4, h5⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨ha, hq⟩
      have e1 := eq_of_tagF_three h1
      have e2 : arg2F φ = .bot := by
        cases harg : arg2F φ <;> simp [harg, tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all] at h2 ⊢
      have e3 := eq_of_tagF_three h3
      have e4 := eq_of_tagF_three h4
      have e5 : arg2F (arg2F (arg1F φ)) = .bot := by
        cases harg : arg2F (arg2F (arg1F φ)) <;>
          simp [harg, tagF_bot, tagF_eq, tagF_rel, tagF_imp, tagF_all] at h5 ⊢
      rw [e1, e2, e3, e4, e5, ha, hq]; rfl
  · rintro rfl
    simp [deInf, F.inf, tagF_imp, tagF_bot, arg1F_imp, arg2F_imp]

def extractQ (a b₁ b₂ : F) : Option F :=
  match deInf b₁ with
  | some (a', q) => if a' = a ∧ b₂ = F.inf a (F.not q) then some q else none
  | none => none

lemma extractQ_iff (a b₁ b₂ q : F) :
    extractQ a b₁ b₂ = some q ↔ b₁ = F.inf a q ∧ b₂ = F.inf a (F.not q) := by
  unfold extractQ
  cases h : deInf b₁ with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hb1
    rw [← deInf_iff] at hb1
    rw [hb1] at h; cases h
  | some p =>
    rcases p with ⟨a', q'⟩
    have hinf := (deInf_iff b₁ a' q').1 h
    dsimp only
    split_ifs with hc
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hc.1 ▸ hinf, hc.2⟩
      · rintro ⟨hb1, _⟩
        rw [hb1] at hinf
        simp [F.inf] at hinf
        exact hinf.2.symm
    · simp only [false_iff]
      rintro ⟨hb1, hb2⟩
      rw [hb1] at hinf
      simp [F.inf] at hinf
      exact hc ⟨hinf.1.symm, hinf.2 ▸ hb2⟩

def synSplit (A B : List F) : Prop :=
  B.length = 2 * A.length ∧
  (∀ m < A.length,
    match A[m]?, B[2 * m]?, B[2 * m + 1]? with
    | some a, some b₁, some b₂ => (extractQ a b₁ b₂).isSome = true
    | _, _, _ => False) ∧
  (∀ m₁ < A.length, ∀ m₂ < A.length,
    A[m₁]? = A[m₂]? →
    match A[m₁]?, B[2 * m₁]?, B[2 * m₁ + 1]?, A[m₂]?, B[2 * m₂]?, B[2 * m₂ + 1]? with
    | some a₁, some b₁₁, some b₁₂, some a₂, some b₂₁, some b₂₂ =>
        extractQ a₁ b₁₁ b₁₂ = extractQ a₂ b₂₁ b₂₂
    | _, _, _, _, _, _ => True)

lemma flatMap_pair_length {α β : Type*} (L : List α) (f : α → β × β) :
    (L.flatMap (fun a => [(f a).1, (f a).2])).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

lemma flatMap_pair_getElem_even {α β : Type*} (L : List α) (f : α → β × β) {m : ℕ} (hm : m < L.length) :
    (L.flatMap (fun a => [(f a).1, (f a).2]))[2 * m]? = some (f L[m]).1 := by
  induction L generalizing m with
  | nil => cases hm
  | cons a t ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : m < t.length := Nat.lt_of_succ_lt_succ hm
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih hm'

lemma flatMap_pair_getElem_odd {α β : Type*} (L : List α) (f : α → β × β) {m : ℕ} (hm : m < L.length) :
    (L.flatMap (fun a => [(f a).1, (f a).2]))[2 * m + 1]? = some (f L[m]).2 := by
  induction L generalizing m with
  | nil => cases hm
  | cons a t ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : m < t.length := Nat.lt_of_succ_lt_succ hm
      have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih hm'

lemma synSplit_iff (A B : List F) :
    synSplit A B ↔ ∃ g : F → F, B = A.flatMap (fun a => [F.inf a (g a), F.inf a (F.not (g a))]) := by
  constructor
  · rintro ⟨hlen, hok, hcons⟩
    classical
    let g : F → F := fun a =>
      if h : ∃ m : ℕ, ∃ hm : m < A.length, A[m] = a then
        let m := Classical.choose h
        (extractQ a (B[2 * m]?.getD .bot) (B[2 * m + 1]?.getD .bot)).getD .bot
      else .bot
    refine ⟨g, ?_⟩
    have hlen2 : (A.flatMap (fun a => [F.inf a (g a), F.inf a (F.not (g a))])).length = 2 * A.length :=
      flatMap_pair_length A (fun a => (F.inf a (g a), F.inf a (F.not (g a))))
    refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
    let m := k / 2
    have hm : m < A.length := by omega
    have h2m : 2 * m < B.length := by omega
    have h2m1 : 2 * m + 1 < B.length := by omega
    have hokm := hok m hm
    rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h2m, List.getElem?_eq_getElem h2m1] at hokm
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hokm
    have hgm : g A[m] = q := by
      have hex : ∃ m' : ℕ, ∃ hm' : m' < A.length, A[m'] = A[m] := ⟨m, hm, rfl⟩
      dsimp only [g]
      rw [dif_pos hex]
      let m' := Classical.choose hex
      have hm'_spec := Classical.choose_spec hex
      have hm' : m' < A.length := hm'_spec.1
      have hAm' : A[m'] = A[m] := hm'_spec.2
      have hc := hcons m' hm' m hm (by rw [List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hm, hAm'])
      have h2m' : 2 * m' < B.length := by omega
      have h2m'1 : 2 * m' + 1 < B.length := by omega
      rw [List.getElem?_eq_getElem hm', List.getElem?_eq_getElem h2m', List.getElem?_eq_getElem h2m'1,
          List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h2m, List.getElem?_eq_getElem h2m1] at hc
      dsimp only at hc
      rw [List.getElem?_eq_getElem h2m', List.getElem?_eq_getElem h2m'1]
      simp only [Option.getD_some]
      rw [← hAm', hc, hq]
      rfl
    have hpair := (extractQ_iff A[m] B[2 * m] B[2 * m + 1] q).1 hq
    rw [← hgm] at hpair
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk_eq : k = 2 * m := by omega
      have hget := flatMap_pair_getElem_even A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm
      have hlt2 : 2 * m < (A.flatMap (fun a => [F.inf a (g a), F.inf a (F.not (g a))])).length := by
        rw [hlen2]; omega
      rw [List.getElem?_eq_getElem hlt2] at hget
      simp only [Option.some.injEq] at hget
      simp only [hk_eq]
      rw [hget, hpair.1]
    · have hk_eq : k = 2 * m + 1 := by omega
      have hget := flatMap_pair_getElem_odd A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm
      have hlt2 : 2 * m + 1 < (A.flatMap (fun a => [F.inf a (g a), F.inf a (F.not (g a))])).length := by
        rw [hlen2]; omega
      rw [List.getElem?_eq_getElem hlt2] at hget
      simp only [Option.some.injEq] at hget
      simp only [hk_eq]
      rw [hget, hpair.2]
  · rintro ⟨g, rfl⟩
    refine ⟨flatMap_pair_length A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))), ?_, ?_⟩
    · intro m hm
      rw [List.getElem?_eq_getElem hm,
          flatMap_pair_getElem_even A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm,
          flatMap_pair_getElem_odd A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm]
      have hq : extractQ A[m] (F.inf A[m] (g A[m])) (F.inf A[m] (F.not (g A[m]))) = some (g A[m]) :=
        (extractQ_iff _ _ _ _).2 ⟨rfl, rfl⟩
      simp [hq]
    · intro m₁ hm₁ m₂ hm₂ hA
      rw [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem hm₂] at hA
      simp only [Option.some.injEq] at hA
      rw [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem hm₂,
          flatMap_pair_getElem_even A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm₁,
          flatMap_pair_getElem_odd A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm₁,
          flatMap_pair_getElem_even A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm₂,
          flatMap_pair_getElem_odd A (fun a => (F.inf a (g a), F.inf a (F.not (g a)))) hm₂]
      have hq2 : extractQ A[m₂] (F.inf A[m₂] (g A[m₂])) (F.inf A[m₂] (F.not (g A[m₂]))) = some (g A[m₂]) :=
        (extractQ_iff _ _ _ _).2 ⟨rfl, rfl⟩
      simp [hq2, hA]

lemma primrec_deInf : Primrec deInf := by
  have hc : PrimrecPred fun φ : F =>
      tagF φ = 3 ∧ tagF (arg2F φ) = 0 ∧ tagF (arg1F φ) = 3 ∧
      tagF (arg2F (arg1F φ)) = 3 ∧ tagF (arg2F (arg2F (arg1F φ))) = 0 :=
    (Primrec.eq.comp primrec_tagF (Primrec.const 3)).and <|
    (Primrec.eq.comp (primrec_tagF.comp primrec_arg2F) (Primrec.const 0)).and <|
    (Primrec.eq.comp (primrec_tagF.comp primrec_arg1F) (Primrec.const 3)).and <|
    (Primrec.eq.comp (primrec_tagF.comp (primrec_arg2F.comp primrec_arg1F)) (Primrec.const 3)).and <|
    (Primrec.eq.comp (primrec_tagF.comp (primrec_arg2F.comp (primrec_arg2F.comp primrec_arg1F))) (Primrec.const 0))
  exact Primrec.ite hc
    (Primrec.option_some.comp (Primrec.pair (primrec_arg1F.comp primrec_arg1F)
      (primrec_arg1F.comp (primrec_arg2F.comp primrec_arg1F))))
    (Primrec.const none)

lemma primrec_extractQ : Primrec fun x : F × F × F => extractQ x.1 x.2.1 x.2.2 := by
  refine (Primrec.option_casesOn (primrec_deInf.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const none)
    (Primrec.ite
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).and
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (primrec_F_inf.comp (Primrec.fst.comp Primrec.fst)
            (primrec_F_not.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const none)).to₂).of_eq fun x => ?_
  rcases x with ⟨a, b₁, b₂⟩
  unfold extractQ
  cases deInf b₁ <;> rfl

lemma primrecRel_synSplit : PrimrecRel synSplit := by
  have h1 : PrimrecPred fun p : List F × List F => p.2.length = 2 * p.1.length :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.fst))
  let getQ : ℕ → List F × List F → Option F := fun m p =>
    Option.bind p.1[m]? fun a =>
      Option.bind p.2[2 * m]? fun b₁ =>
        Option.bind p.2[2 * m + 1]? fun b₂ => extractQ a b₁ b₂
  have hgetQ : Primrec₂ getQ := by
    refine (Primrec.option_bind (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.option_bind
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
        (Primrec.option_bind
          (Primrec.list_getElem?.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.const 1)))
          (primrec_extractQ.comp
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂).to₂).to₂
  have h2 : PrimrecPred fun p : List F × List F => ∀ m < p.1.length, (getQ m p).isSome = true := by
    have hr : PrimrecRel fun m (p : List F × List F) => (getQ m p).isSome = true :=
      Primrec.eq.comp (Primrec.option_isSome.comp hgetQ) (Primrec.const true)
    exact (primrecRel_forall_lt hr).comp (Primrec.list_length.comp Primrec.fst) Primrec.id
  have h3 : PrimrecPred fun p : List F × List F =>
      ∀ m₁ < p.1.length, ∀ m₂ < p.1.length,
        p.1[m₁]? = p.1[m₂]? → getQ m₁ p = getQ m₂ p := by
    have hinner : PrimrecRel fun m₂ (x : ℕ × (List F × List F)) =>
        x.2.1[x.1]? = x.2.1[m₂]? → getQ x.1 x.2 = getQ m₂ x.2 := by
      have ha : PrimrecPred fun z : ℕ × (ℕ × (List F × List F)) =>
          ¬ (z.2.2.1[z.2.1]? = z.2.2.1[z.1]?) ∨ getQ z.2.1 z.2.2 = getQ z.1 z.2.2 :=
        (Primrec.eq.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.snd))
          (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            Primrec.fst)).not.or
        (Primrec.eq.comp
          (hgetQ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
          (hgetQ.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
      exact ha.of_eq fun z => by simp [imp_iff_not_or]
    have hmid : PrimrecRel fun m₁ (p : List F × List F) =>
        ∀ m₂ < p.1.length, p.1[m₁]? = p.1[m₂]? → getQ m₁ p = getQ m₂ p :=
      (primrecRel_forall_lt hinner).comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
    exact (primrecRel_forall_lt hmid).comp (Primrec.list_length.comp Primrec.fst) Primrec.id
  refine (h1.and (h2.and h3)).of_eq fun ⟨A, B⟩ => ?_
  simp only [synSplit]
  constructor
  · rintro ⟨hlen, hok, hcons⟩
    refine ⟨hlen, fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ hA => ?_⟩
    · have h2m : 2 * m < B.length := by omega
      have h2m1 : 2 * m + 1 < B.length := by omega
      have := hok m hm
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h2m, List.getElem?_eq_getElem h2m1]
      simpa [getQ, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h2m,
        List.getElem?_eq_getElem h2m1] using this
    · have := hcons m₁ hm₁ m₂ hm₂ hA
      have h2m1 : 2 * m₁ < B.length := by omega
      have h2m1' : 2 * m₁ + 1 < B.length := by omega
      have h2m2 : 2 * m₂ < B.length := by omega
      have h2m2' : 2 * m₂ + 1 < B.length := by omega
      rw [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem h2m1, List.getElem?_eq_getElem h2m1',
          List.getElem?_eq_getElem hm₂, List.getElem?_eq_getElem h2m2, List.getElem?_eq_getElem h2m2']
      simpa [getQ, List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem h2m1,
        List.getElem?_eq_getElem h2m1', List.getElem?_eq_getElem hm₂,
        List.getElem?_eq_getElem h2m2, List.getElem?_eq_getElem h2m2'] using this
  · rintro ⟨hlen, hok, hcons⟩
    refine ⟨hlen, fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ hA => ?_⟩
    · have h2m : 2 * m < B.length := by omega
      have h2m1 : 2 * m + 1 < B.length := by omega
      have := hok m hm
      simpa [getQ, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem h2m,
        List.getElem?_eq_getElem h2m1] using this
    · have := hcons m₁ hm₁ m₂ hm₂ hA
      have h2m1 : 2 * m₁ < B.length := by omega
      have h2m1' : 2 * m₁ + 1 < B.length := by omega
      have h2m2 : 2 * m₂ < B.length := by omega
      have h2m2' : 2 * m₂ + 1 < B.length := by omega
      simpa [getQ, List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem h2m1,
        List.getElem?_eq_getElem h2m1', List.getElem?_eq_getElem hm₂,
        List.getElem?_eq_getElem h2m2, List.getElem?_eq_getElem h2m2'] using this

def listF (n : ℕ) : List F :=
  ((decode (α := List F) n).getD []).filter (isSnt 0)

def enumSnt (n : ℕ) : List Snt :=
  (listF n).map (ofF 0)

lemma primrec_listF : Primrec listF :=
  ((Primrec.listFilter (Primrec.eq.comp primrec_isSnt0 (Primrec.const true))).comp
    (Primrec.option_getD.comp (Primrec.decode (α := List F)) (Primrec.const []))).of_eq fun n => by
    simp [listF]

lemma enumSnt_surjective : Function.Surjective enumSnt := by
  intro L
  refine ⟨encode (L.map toF), ?_⟩
  have hflt : (L.map toF).filter (isSnt 0) = L.map toF := by
    rw [List.filter_eq_self]
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨φ, _, rfl⟩
    exact isSnt_toF φ
  simp [enumSnt, listF, hflt, List.map_map, Function.comp_def, ofF_toF]

lemma synSplit_iff_snt (i j : ℕ) :
    synSplit (listF i) (listF j) ↔
      ∃ f : Snt → Snt, enumSnt j = (enumSnt i).flatMap (fun p => [p ⊓ f p, p ⊓ ∼(f p)]) := by
  rw [synSplit_iff]
  have hAi : ∀ a ∈ listF i, isSnt 0 a = true := fun a ha => (List.mem_filter.1 ha).2
  have hBj : ∀ b ∈ listF j, isSnt 0 b = true := fun b hb => (List.mem_filter.1 hb).2
  constructor
  · rintro ⟨g, hB⟩
    refine ⟨fun p => ofF 0 (g (toF p)), ?_⟩
    simp only [enumSnt, hB, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun a ha => ?_
    simp [toF_ofF 0 a (hAi a ha), ofF_inf, ofF_not]
  · rintro ⟨f, hB⟩
    refine ⟨fun a => toF (f (ofF 0 a)), ?_⟩
    have hmap : (listF j).map (ofF 0) =
        ((listF i).flatMap (fun a =>
          [F.inf a (toF (f (ofF 0 a))), F.inf a (F.not (toF (f (ofF 0 a))))])).map (ofF 0) := by
      simp only [List.map_flatMap, List.map_cons, List.map_nil, ofF_inf, ofF_not, ofF_toF]
      simpa [enumSnt, List.flatMap_map] using hB
    have hleft : ((listF j).map (ofF 0)).map toF = listF j := by
      rw [List.map_map]
      simpa [Function.comp_def] using List.map_congr_left (g := id) fun b hb => toF_ofF 0 b (hBj b hb)
    have hright : (((listF i).flatMap (fun a =>
        [F.inf a (toF (f (ofF 0 a))), F.inf a (F.not (toF (f (ofF 0 a))))])).map (ofF 0)).map toF =
        (listF i).flatMap (fun a =>
          [F.inf a (toF (f (ofF 0 a))), F.inf a (F.not (toF (f (ofF 0 a))))]) := by
      rw [List.map_map]
      simpa [Function.comp_def] using List.map_congr_left (g := id) fun b hb => by
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨a, ha, hb⟩
        have ha' := hAi a ha
        have hf' := isSnt_toF (f (ofF 0 a))
        have hinf1 : isSnt 0 (F.inf a (toF (f (ofF 0 a)))) = true := by
          simp [F.inf, isSnt, hasFvar, maxBvar] at ha' hf' ⊢; tauto
        have hinf2 : isSnt 0 (F.inf a (F.not (toF (f (ofF 0 a))))) = true := by
          simp [F.inf, F.not, isSnt, hasFvar, maxBvar] at ha' hf' ⊢; tauto
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact toF_ofF 0 _ hinf1
        · exact toF_ofF 0 _ hinf2
    rw [← hleft, hmap, hright]

lemma rePred_exists_of_primrec {P : (ℕ × ℕ) → ℕ → Prop} [DecidableRel P]
    (hP : PrimrecPred (fun x : (ℕ × ℕ) × ℕ => P x.1 x.2)) :
    REPred (fun p : ℕ × ℕ => ∃ k : ℕ, P p k) := by
  have h : Partrec (fun p : ℕ × ℕ => Nat.rfind (fun k => Part.some (decide (P p k)))) :=
    Partrec.rfind hP.computablePred.decide.partrec
  refine h.dom_re.of_eq fun p => ?_
  refine (Nat.rfind_dom (p := fun k => Part.some (decide (P p k)))).trans ?_
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, of_decide_eq_true hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, (decide_eq_true hn).symm⟩⟩

end OMA.Mo235363H3

theorem OMA.solution : OMA.R_mo_235363_R1.H3 := by
  open OMA.S_mo_235363 OMA.Mo235363H3 Encodable in
  refine ⟨enumSnt, enumSnt_surjective, ?_⟩
  let Check : (ℕ × ℕ) → ℕ → Prop := fun p k =>
    ¬ synSplit (listF p.2) (listF p.1) ∨
    match decode (α := List (Seq × ℕ)) k with
    | some P => isProof P ∧ ∃ a ∈ listF p.1, ([a], []) ∈ P.map Prod.fst
    | none => False
  let _ : DecidableRel Check := fun p k => Classical.propDecidable _
  have hCheck : PrimrecPred (fun x : (ℕ × ℕ) × ℕ => Check x.1 x.2) := by
    have hsyn : PrimrecPred (fun x : (ℕ × ℕ) × ℕ => ¬ synSplit (listF x.1.2) (listF x.1.1)) :=
      (primrecRel_synSplit.comp (primrec_listF.comp (Primrec.snd.comp Primrec.fst))
        (primrec_listF.comp (Primrec.fst.comp Primrec.fst))).not
    have hsem_bool : Primrec (fun x : (ℕ × ℕ) × ℕ =>
        match decode (α := List (Seq × ℕ)) x.2 with
        | some P => decide (isProof P ∧ ∃ a ∈ listF x.1.1, ([a], []) ∈ P.map Prod.fst)
        | none => false) := by
      have hinner : PrimrecRel (fun (P : List (Seq × ℕ)) (p : ℕ × ℕ) =>
          isProof P ∧ ∃ a ∈ listF p.1, ([a], []) ∈ P.map Prod.fst) := by
        have hmem : PrimrecRel (fun (a : F) (P : List (Seq × ℕ)) => ([a], []) ∈ P.map Prod.fst) :=
          primrecRel_list_mem.comp
            (Primrec.pair (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) (Primrec.const []))
            (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂)
        exact (primrecPred_isProof.comp Primrec.fst).and
          ((PrimrecRel.exists_mem_list hmem).comp
            (primrec_listF.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      exact (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
        (hinner.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).of_eq fun x => by
        cases decode (α := List (Seq × ℕ)) x.2 <;> rfl
    have hsem : PrimrecPred (fun x : (ℕ × ℕ) × ℕ =>
        match decode (α := List (Seq × ℕ)) x.2 with
        | some P => isProof P ∧ ∃ a ∈ listF x.1.1, ([a], []) ∈ P.map Prod.fst
        | none => False) :=
      (Primrec.eq.comp hsem_bool (Primrec.const true)).of_eq fun x => by
        cases decode (α := List (Seq × ℕ)) x.2 <;> simp
    exact hsyn.or hsem
  refine (rePred_exists_of_primrec hCheck).of_eq fun ⟨j, i⟩ => ?_
  simp only [Check, split, not_and_or, not_forall]
  constructor
  · rintro ⟨k, h | h⟩
    · left
      rw [← synSplit_iff_snt]
      exact h
    · right
      cases hdec : decode (α := List (Seq × ℕ)) k with
      | none => rw [hdec] at h; exact False.elim h
      | some P =>
        rw [hdec] at h
        rcases h with ⟨hP, a, ha, hmem⟩
        have hsnt : isSnt 0 a = true := (List.mem_filter.1 ha).2
        have hp : Provable [a] [] := (provable_iff_exists_proof [a] []).2 ⟨P, hP, hmem⟩
        exact ⟨ofF 0 a, List.mem_map_of_mem ha, (not_cell_nonempty_iff_provable a hsnt).2 hp⟩
  · rintro (h | ⟨φ, hφ, hnc⟩)
    · refine ⟨0, Or.inl ?_⟩
      rw [synSplit_iff_snt]
      exact h
    · rw [enumSnt, List.mem_map] at hφ
      rcases hφ with ⟨a, ha, rfl⟩
      have hsnt : isSnt 0 a = true := (List.mem_filter.1 ha).2
      have hp : Provable [a] [] := (not_cell_nonempty_iff_provable a hsnt).1 hnc
      obtain ⟨P, hP, hmem⟩ := (provable_iff_exists_proof [a] []).1 hp
      refine ⟨encode P, Or.inr ?_⟩
      rw [encodek]
      exact ⟨hP, a, ha, hmem⟩

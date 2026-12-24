import OMAStatements.S_mo_235363

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/71c73f06c30a266ef437ff83bd77ee5a8eccaf22/proofs/mo-235363.R1.H3.lean (via LTS Wiki)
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

theorem OMA.effectiveSyntax : OMA.S_mo_235363.EffectiveSyntax := by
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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/71c73f06c30a266ef437ff83bd77ee5a8eccaf22/proofs/mo-235363.R1.H1.lean (via LTS Wiki)
noncomputable section

namespace Ranks

open OMA.S_mo_235363 CantorBendixson Set Topology

/-- Indices code finite lists of sentences. A move splits every
listed cell into two disjoint nonempty subcells. -/
structure Presentation (X : Type) [TopologicalSpace X] where
  cells : ℕ → Set (Set X)
  finite : ∀ i, (cells i).Finite
  clopen : ∀ i U, U ∈ cells i → IsClopen U
  basis : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ i U, cells i = {U} ∧ x ∈ U ∧ U ⊆ V
  move : ℕ → ℕ → Prop
  effective : CoRE move
  divides : ∀ i j, move j i → ∀ U ∈ cells i,
    ∃ V ∈ cells j, ∃ W ∈ cells j,
      V ⊆ U ∧ W ⊆ U ∧ Disjoint V W ∧ V.Nonempty ∧ W.Nonempty
  choose : ∀ i (D : Set X), (∀ U ∈ cells i,
    ∃ x ∈ U ∩ D, ∃ y ∈ U ∩ D, x ≠ y) →
    ∃ j, move j i ∧ ∀ V ∈ cells j, (V ∩ D).Nonempty

variable {X : Type} [TopologicalSpace X]
abbrev D (X : Type) [TopologicalSpace X] (a : Ordinal.{0}) :=
  iteratedDerivedSet (univ : Set X) a

lemma down {a b : Ordinal.{0}} (h : a ≤ b) : D X b ⊆ D X a :=
  iteratedDerivedSet_antitone _ h

lemma closedD (a : Ordinal.{0}) : IsClosed (D X a) :=
  isClosed_iteratedDerivedSet isClosed_univ a

variable (P : Presentation X)

lemma bound {i : ℕ} (h : Acc P.move i) (a : Ordinal.{0})
    (meets : ∀ U ∈ P.cells i, (U ∩ D X a).Nonempty) : a ≤ h.rank := by
  induction h generalizing a with
  | intro i f ih =>
    by_contra! hlt
    let h : Acc P.move i := .intro i f
    have hs : h.rank + 1 ≤ a := Order.succ_le_iff.mpr hlt
    obtain ⟨j,hj,hits⟩ := P.choose i (D X h.rank) (by
      intro U hu
      obtain ⟨x,hx,hxa⟩ := meets U hu
      have hh := down hs hxa
      rw [D,iteratedDerivedSet_succ] at hh
      obtain ⟨y,⟨hy,hyd⟩,hne⟩ := accPt_iff_nhds.mp hh.1 U ((P.clopen _ _ hu).isOpen.mem_nhds hx)
      exact ⟨x,⟨hx,hh.2⟩,y,⟨hy,hyd⟩,hne.symm⟩)
    exact (h.rank_lt_of_rel hj).not_ge (ih j hj _ hits)

lemma moveOfBad {i : ℕ} (hi : ¬ Acc P.move i) :
    ∃ j, P.move j i ∧ ¬ Acc P.move j := by
  by_contra! hn
  exact hi (.intro _ hn)

lemma infinitelyMany (A : Set X)
    (meets : ∀ i, ¬ Acc P.move i → ∀ U ∈ P.cells i, (U ∩ A).Nonempty)
    {i : ℕ} (hi : ¬ Acc P.move i) {U : Set X} (hu : U ∈ P.cells i) :
    (U ∩ A).Infinite := by
  intro hf
  suffices hh : ∀ n : ℕ, ∀ k, ¬ Acc P.move k → ∀ V ∈ P.cells k,
      (V ∩ A).Finite → (V ∩ A).ncard = n → False from
    hh _ _ hi _ hu hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro k hk V hv hfin rfl
    obtain ⟨j,hj,hbad⟩ := moveOfBad P hk
    obtain ⟨W,hw,Z,hz,hsub,hsubz,hd,_,_⟩ := P.divides k j hj V hv
    have he : W ∩ A ⊂ V ∩ A := by
      refine ⟨Set.inter_subset_inter hsub (Set.Subset.refl _),?_⟩
      intro h
      obtain ⟨x,hx,ha⟩ := meets j hbad Z hz
      exact disjoint_left.mp hd (h ⟨hsubz hx,ha⟩).1 hx
    exact ih _ (Set.ncard_lt_ncard he hfin) _ hbad W hw (hfin.subset he.1) rfl

section
variable [CompactSpace X]

lemma hitsAll (a : Ordinal.{0}) :
    ∀ i, ¬ Acc P.move i → ∀ U ∈ P.cells i, (U ∩ D X a).Nonempty := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro i hi U hu
    obtain ⟨j,hj,_⟩ := moveOfBad P hi
    obtain ⟨V,_,_,_,hs,_,_,⟨x,hx⟩,_⟩ := P.divides _ _ hj _ hu
    exact ⟨x,hs hx,by simp [D]⟩
  | add_one a ih =>
    intro i hi U hu
    have hInf := infinitelyMany P _ ih hi hu
    have hC := ((P.clopen _ _ hu).isClosed.inter (closedD a)).isCompact
    obtain ⟨x,⟨hx,hxa⟩,hacc⟩ := hC.isCountablyCompact.exists_accPt_of_infinite
      (Set.Subset.refl _) hInf
    refine ⟨x,hx,?_⟩
    rw [D,iteratedDerivedSet_succ]
    exact ⟨derivedSet_mono _ _ inter_subset_right hacc,hxa⟩
  | limit a ha ih =>
    intro i hi U hu
    rw [D,iteratedDerivedSet_limit ha]
    apply (P.clopen _ _ hu).isClosed.isCompact.inter_iInter_nonempty _ (fun b => closedD _)
    intro s
    by_cases h : s.Nonempty
    · obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => b.val) h
      obtain ⟨x,hx,hd⟩ := ih _ b.property i hi U hu
      exact ⟨x,hx,mem_iInter.mpr fun c => mem_iInter.mpr fun hc => down (hmax c hc) hd⟩
    · obtain ⟨x,hx,_⟩ := ih 0 ha.bot_lt i hi U hu
      exact ⟨x,hx,mem_iInter.mpr fun c => mem_iInter.mpr fun hc => (h ⟨c,hc⟩).elim⟩

include P in
lemma upper : Perfect (D X CK) := by
  refine ⟨closedD _,preperfect_iff_nhds.mpr ?_⟩
  intro x hx V hv
  obtain ⟨i,U,hi,hxu,hs⟩ := P.basis x V hv
  have hu : U ∈ P.cells i := by rw [hi]; exact mem_singleton _
  have bad : ¬ Acc P.move i := by
    intro ha
    have hb : CK ≤ ha.rank := bound P ha CK (by
      rw [hi]
      rintro s (rfl : s = U)
      exact ⟨x,hxu,hx⟩)
    let t : Root := ⟨_,P.effective,i,ha⟩
    exact (Order.lt_succ ha.rank).not_ge ((Ordinal.le_iSup (fun t : Root =>
      Order.succ t.acc.rank) t).trans hb)
  obtain ⟨j,hj,hbad⟩ := moveOfBad P bad
  obtain ⟨A,ha,B,hb,has,hbs,hd,_,_⟩ := P.divides _ _ hj _ hu
  obtain ⟨y,hy,hya⟩ := hitsAll P CK j hbad A ha
  obtain ⟨z,hz,hza⟩ := hitsAll P CK j hbad B hb
  by_cases e : y = x
  · exact ⟨z,⟨hs (hbs hz),hza⟩,fun h => disjoint_left.mp hd hy ((h.trans e.symm) ▸ hz)⟩
  · exact ⟨y,⟨hs (has hy),hya⟩,e⟩

end

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open FirstOrder.Language.Theory.CompleteType
open _root_.CompleteType

lemma sep {x y : Space} (h : x ≠ y) : ∃ p, x ∈ cell p ∧ y ∉ cell p := by
  simp only [ne_eq, SetLike.ext_iff, not_forall, not_iff] at h
  obtain ⟨p,hp⟩ := h
  rcases mem_or_not_mem x p with h|h
  · exact ⟨p,h,by change p ∉ y; rwa [← hp,not_not]⟩
  · rw [not_mem_iff] at h
    refine ⟨∼p,?_,?_⟩
    · simpa only [cell,typesWith_not,mem_compl_iff,mem_typesWith_iff] using h
    · simp only [cell,typesWith_not,mem_compl_iff,not_not,mem_typesWith_iff]
      rwa [← hp]

lemma presented (h : EffectiveSyntax) : Nonempty (Presentation Space) := by
  classical
  obtain ⟨e,he,hre⟩ := h
  let c : ℕ → Set (Set Space) := fun i => cell '' {p | p ∈ e i}
  refine ⟨⟨c,fun i => (e i).finite_toSet.image _,?_,?_,_,hre,?_,?_⟩⟩
  · rintro i _ ⟨p,_,rfl⟩
    exact isClopen_typesWith _
  · intro x V hv
    obtain ⟨_,⟨p,rfl⟩,hx,hs⟩ :=
      isTopologicalBasis_range_typesWith.mem_nhds_iff.mp hv
    obtain ⟨i,hi⟩ := he [p]
    exact ⟨i,cell p,by ext U; simp [c,hi,eq_comm],hx,hs⟩
  · rintro i j ⟨⟨f,hf⟩,good⟩ _ ⟨p,hp,rfl⟩
    have hl : p ⊓ f p ∈ e j := by rw [hf]; exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
    have hr : p ⊓ ∼(f p) ∈ e j := by rw [hf]; exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
    refine ⟨_,⟨_,hl,rfl⟩,_,⟨_,hr,rfl⟩,?_,?_,?_,good _ hl,good _ hr⟩
    · simp only [cell,typesWith_inf]; exact inter_subset_left
    · simp only [cell,typesWith_inf]; exact inter_subset_left
    · simp only [cell,typesWith_inf,typesWith_not]
      exact disjoint_left.mpr fun _ hl hr => hr.2 hl.2
  · intro i D hD
    have hh : ∀ p, ∃ q, p ∈ e i →
        (cell (p ⊓ q) ∩ D).Nonempty ∧ (cell (p ⊓ ∼q) ∩ D).Nonempty := by
      intro p
      by_cases hp : p ∈ e i
      · obtain ⟨x,hx,y,hy,hxy⟩ := hD _ ⟨p,hp,rfl⟩
        obtain ⟨q,hq,hn⟩ := sep hxy
        refine ⟨q,fun _ => ?_⟩
        simp only [cell,typesWith_inf,typesWith_not]
        exact ⟨⟨x,⟨hx.1,hq⟩,hx.2⟩,⟨y,⟨hy.1,hn⟩,hy.2⟩⟩
      exact ⟨p,fun h => (hp h).elim⟩
    choose f hf using hh
    obtain ⟨j,hj⟩ := he ((e i).flatMap (fun p => [p ⊓ f p, p ⊓ ∼(f p)]))
    have hne : ∀ p ∈ e j, (cell p ∩ D).Nonempty := by
      intro p hp
      rw [hj] at hp
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl|rfl
      · exact (hf _ hq).1
      · exact (hf _ hq).2
    refine ⟨j,⟨⟨f,hj⟩,fun p hp => (hne _ hp).mono inter_subset_left⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hne _ hp

end Ranks

end


open FirstOrder FirstOrder.Language CantorBendixson Set Topology OMA.S_mo_235363

namespace CB

/-! ### Nondeterministic stack machines -/

inductive Instr (S K G : Type)
  | push (k : K) (g : G) (s : S)
  | pop (k : K) (f : Option G → S)
  | fork (a b : S)

abbrev Cfg (S K G : Type) := S × (K → List G)

def Step {S K G : Type} [DecidableEq K] (P : S → Instr S K G) (c d : Cfg S K G) : Prop :=
  match P c.1 with
  | .push k g s => d = (s, Function.update c.2 k (g :: c.2 k))
  | .pop k f => d = (f (c.2 k).head?, Function.update c.2 k (c.2 k).tail)
  | .fork a b => d = (a, c.2) ∨ d = (b, c.2)

def IsRun {S K G : Type} [DecidableEq K] (P : S → Instr S K G) (s0 : S)
    (r : ℕ → Cfg S K G) : Prop :=
  r 0 = (s0, fun _ => []) ∧ ∀ n, Step P (r n) (r (n+1))

/-- all prefixes of the history are good (the newest bit is the head) -/
def Ok (good : List Bool → Bool) (l : List Bool) : Prop := ∀ s, s <:+ l → good s = true

def MachineSpec (good : List Bool → Bool) : Prop :=
  ∃ (S K G : Type) (_ : Fintype S) (_ : Fintype K) (_ : Fintype G)
    (_ : DecidableEq S) (_ : DecidableEq K) (_ : DecidableEq G)
    (P : S → Instr S K G) (s0 : S) (V : List Bool → Set (ℕ → Cfg S K G)),
    V [] = {r | IsRun P s0 r} ∧
    (∀ l, ∃ N, ∀ r r', IsRun P s0 r → IsRun P s0 r' → (∀ i ≤ N, r i = r' i) → r ∈ V l → r' ∈ V l) ∧
    (∀ l, Ok good l → (V l).Nonempty) ∧
    (∀ b l, V (b :: l) ⊆ V l) ∧
    (∀ l, Disjoint (V (true :: l)) (V (false :: l))) ∧
    (∀ l, Ok good l → V l ⊆ V (true :: l) ∪ V (false :: l)) ∧
    (∀ l, Ok good l.tail → ¬ Ok good l → (V l).Subsingleton) ∧
    (∀ x : ℕ → List Bool, x 0 = [] → (∀ n, ∃ b, x (n+1) = b :: x n) →
      (⋂ n, V (x n)).Subsingleton)

/-! ### Generic structures carrying runs -/

/-- One sorted signature: times Q, stack nodes W, configurations C.
par is pop on W, next on C, identity on Q. tm is the stamp on W minus bot, the clock on C,
identity on Q and at bot. ptr k is the k-th stack pointer on C, identity elsewhere. -/
structure Sig (S K G X : Type) where
  isQ : X → Prop
  isW : X → Prop
  isC : X → Prop
  lt : X → X → Prop
  bot : X
  org : X
  par : X → X
  tm : X → X
  ptr : K → X → X
  lab : G → X → Prop
  st : S → X → Prop

namespace Sig
variable {S K G X : Type} (M : Sig S K G X)

def below (w q : X) : Prop := w = M.bot ∨ M.lt (M.tm w) q

def StepR (P : S → Instr S K G) (s : S) (p : K → X) (q : X) (s' : S) (p' : K → X) : Prop :=
  match P s with
  | .push k g s1 => s' = s1 ∧ (M.isW (p' k) ∧ p' k ≠ M.bot ∧ M.par (p' k) = p k ∧ M.lab g (p' k) ∧
      M.tm (p' k) = q) ∧ ∀ j, j ≠ k → p' j = p j
  | .pop k f => ((p k = M.bot ∧ s' = f none) ∨ ∃ g, M.lab g (p k) ∧ s' = f (some g)) ∧
      p' k = M.par (p k) ∧ ∀ j, j ≠ k → p' j = p j
  | .fork a b => (s' = a ∨ s' = b) ∧ ∀ j, p' j = p j

structure Ax (P : S → Instr S K G) (s0 : S) : Prop where
  sort : ∀ x, M.isQ x ∨ M.isW x ∨ M.isC x
  nQW : ∀ x, M.isQ x → ¬ M.isW x
  nQC : ∀ x, M.isQ x → ¬ M.isC x
  nWC : ∀ x, M.isW x → ¬ M.isC x
  botW : M.isW M.bot
  orgC : M.isC M.org
  parQ : ∀ x, M.isQ x → M.par x = x
  tmQ : ∀ x, M.isQ x → M.tm x = x
  ptrQ : ∀ k x, M.isQ x → M.ptr k x = x
  ptrW : ∀ k x, M.isW x → M.ptr k x = x
  parbot : M.par M.bot = M.bot
  tmbot : M.tm M.bot = M.bot
  labW : ∀ g x, M.lab g x → M.isW x ∧ x ≠ M.bot
  labex : ∀ x, M.isW x → x ≠ M.bot → ∃ g, M.lab g x
  labuniq : ∀ g g' x, M.lab g x → M.lab g' x → g = g'
  stC : ∀ s x, M.st s x → M.isC x
  stex : ∀ x, M.isC x → ∃ s, M.st s x
  stuniq : ∀ s s' x, M.st s x → M.st s' x → s = s'
  ltQ : ∀ x y, M.lt x y → M.isQ x ∧ M.isQ y
  irr : ∀ x, ¬ M.lt x x
  trans : ∀ x y z, M.lt x y → M.lt y z → M.lt x z
  tri : ∀ x y, M.isQ x → M.isQ y → M.lt x y ∨ x = y ∨ M.lt y x
  dense : ∀ x y, M.lt x y → ∃ z, M.lt x z ∧ M.lt z y
  nomax : ∀ x, M.isQ x → ∃ y, M.lt x y
  nomin : ∀ x, M.isQ x → ∃ y, M.lt y x
  parW : ∀ x, M.isW x → M.isW (M.par x)
  tmW : ∀ x, M.isW x → x ≠ M.bot → M.isQ (M.tm x) ∧ M.below (M.par x) (M.tm x)
  nodeex : ∀ g w q, M.isW w → M.isQ q → M.below w q →
    ∃ n, M.isW n ∧ n ≠ M.bot ∧ M.par n = w ∧ M.lab g n ∧ M.tm n = q
  nodeuniq : ∀ g n n', M.lab g n → M.lab g n' → M.par n = M.par n' → M.tm n = M.tm n' → n = n'
  parC : ∀ x, M.isC x → M.isC (M.par x)
  tmC : ∀ x, M.isC x → M.lt (M.tm x) (M.tm (M.par x))
  ptrC : ∀ k x, M.isC x → M.isW (M.ptr k x) ∧ M.below (M.ptr k x) (M.tm x)
  step : ∀ s x, M.st s x → ∃ s', M.st s' (M.par x) ∧
    M.StepR P s (fun k => M.ptr k x) (M.tm x) s' (fun k => M.ptr k (M.par x))
  confex : ∀ s s' d q (p : K → X), M.st s' d → M.lt q (M.tm d) →
    (∀ k, M.isW (p k) ∧ M.below (p k) q) → M.StepR P s p q s' (fun k => M.ptr k d) →
    ∃ c, M.st s c ∧ M.par c = d ∧ M.tm c = q ∧ ∀ k, M.ptr k c = p k
  confuniq : ∀ s c c', M.st s c → M.st s c' → M.par c = M.par c' → M.tm c = M.tm c' →
    (∀ k, M.ptr k c = M.ptr k c') → c = c'
  topex : ∀ s q (p : K → X), M.isQ q → (∀ k, M.isW (p k) ∧ M.below (p k) q) →
    ∃ c, M.st s c ∧ M.tm c = q ∧ ∀ k, M.ptr k c = p k
  orgst : M.st s0 M.org
  orgptr : ∀ k, M.ptr k M.org = M.bot

/-- the stack node w spells the list -/
def Stk : List G → X → Prop
  | [], w => w = M.bot
  | g :: l, w => M.lab g w ∧ Stk l (M.par w)

def Reads (r : ℕ → Cfg S K G) : Prop :=
  ∀ n, M.st (r n).1 (M.par^[n] M.org) ∧ ∀ k, M.Stk ((r n).2 k) (M.ptr k (M.par^[n] M.org))

/-! Conditions used for countable saturation. -/
def cQ (a b : ℕ → Option X) (i : ℕ) (x : X) : Prop :=
  M.isQ x ∧ (∀ y, a i = some y → M.lt y x) ∧ (∀ y, b i = some y → M.lt x y)

def cW (g : ℕ → G) (q F : ℕ → X) (i : ℕ) (x : X) : Prop :=
  M.lab (g i) (M.par^[i] x) ∧ M.tm (M.par^[i] x) = q i ∧ ∀ j ≤ i, ∀ i' ≤ i, M.par^[i'] x ≠ F j

def cC (s : ℕ → S) (p : ℕ → K → X) (q F : ℕ → X) (i : ℕ) (x : X) : Prop :=
  M.st (s i) (M.par^[i] x) ∧ M.tm (M.par^[i] x) = q i ∧ (∀ k, M.ptr k (M.par^[i] x) = p i k) ∧
    ∀ j ≤ i, ∀ i' ≤ i, M.par^[i'] x ≠ F j

structure Sat : Prop where
  satQ : ∀ a b, (∀ n, ∃ x, ∀ i < n, M.cQ a b i x) → ∃ x, ∀ i, M.cQ a b i x
  satW : ∀ g q F, (∀ n, ∃ x, ∀ i < n, M.cW g q F i x) → ∃ x, ∀ i, M.cW g q F i x
  satC : ∀ s p q F, (∀ n, ∃ x, ∀ i < n, M.cC s p q F i x) → ∃ x, ∀ i, M.cC s p q F i x

/-- index type of the binary relations coding a signature -/
inductive Idx (S K G : Type)
  | isQ | isW | isC | lt | bot | org | par | tm
  | ptr (k : K) | lab (g : G) | st (s : S)

def Rel : Idx S K G → X → X → Prop
  | .isQ, x, y => M.isQ x ∧ x = y
  | .isW, x, y => M.isW x ∧ x = y
  | .isC, x, y => M.isC x ∧ x = y
  | .lt, x, y => M.lt x y
  | .bot, x, y => x = M.bot ∧ x = y
  | .org, x, y => x = M.org ∧ x = y
  | .par, x, y => M.par x = y
  | .tm, x, y => M.tm x = y
  | .ptr k, x, y => M.ptr k x = y
  | .lab g, x, y => M.lab g x ∧ x = y
  | .st s, x, y => M.st s x ∧ x = y

end Sig

/-- Back and forth equivalence of two families of binary relations. -/
def BF {I X X' : Type} (Rel : I → X → X → Prop) (Rel' : I → X' → X' → Prop) : Prop :=
  ∃ F : Set (X → X' → Prop), F.Nonempty ∧ ∀ E ∈ F,
    (∀ x x' y y', E x x' → E y y' → (x = y ↔ x' = y') ∧ ∀ i, (Rel i x y ↔ Rel' i x' y')) ∧
    (∀ x, ∃ E' ∈ F, (∀ a b, E a b → E' a b) ∧ ∃ x', E' x x') ∧
    (∀ x', ∃ E' ∈ F, (∀ a b, E a b → E' a b) ∧ ∃ x, E' x x')

/-! ### Digraphs -/

def ofRel {N : Type} (R : N → N → Prop) : lang.Structure N where
  funMap := fun f => f.elim
  RelMap := fun {n} (h : PLift (n = 2)) (x : Fin n → N) =>
    R (x ⟨0, by have := h.down; omega⟩) (x ⟨1, by have := h.down; omega⟩)

/-- the point of Space given by a digraph -/
noncomputable def pt {N : Type} [Nonempty N] (R : N → N → Prop) : Space :=
  letI := ofRel R
  (∅ : lang.Theory).typeOf (M := N) (fun e : Empty => e.elim)

def port {N : Type} (R : N → N → Prop) : ℕ → N → N → Prop
  | 0, x, z => R x z ∧ ¬ R z z
  | i+1, x, z => ∃ w, port R i x w ∧ R w z ∧ ¬ R z z

abbrev Base {N : Type} (R : N → N → Prop) := {x : N // R x x}

def Rl {N : Type} (R : N → N → Prop) (m : ℕ) (i : Fin m) (x y : Base R) : Prop :=
  ∃ z, port R i x.1 z ∧ R z y.1

/-- the digraph coding m binary relations on X -/
def enc {m : ℕ} {X : Type} (Rel : Fin m → X → X → Prop) :
    X ⊕ X × Fin m → X ⊕ X × Fin m → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr (y, i) => x = y ∧ i.1 = 0
  | .inr (x, i), .inr (y, j) => x = y ∧ j.1 = i.1 + 1
  | .inr (x, i), .inl y => Rel i x y

/-- the point of Space given by m binary relations -/
noncomputable def ptm {m : ℕ} {X : Type} [Nonempty X] (Rel : Fin m → X → X → Prop) : Space :=
  pt (enc Rel)

/-- a property of m binary relations and a valuation which is definable in the coding digraph -/
def DefB (m : ℕ) (A : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → Prop) : Prop :=
  ∃ f : lang.Formula ℕ, ∀ (X : Type) (Rel : Fin m → X → X → Prop) (v : ℕ → X),
    (letI := ofRel (enc Rel); f.Realize (fun i => (Sum.inl (v i) : X ⊕ X × Fin m))) ↔ A X Rel v

/-- countable saturation for definable properties -/
def SatB (m : ℕ) {X : Type} (Rel : Fin m → X → X → Prop) : Prop :=
  ∀ A : ℕ → ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → X → Prop,
    (∀ n, DefB m (fun X Rel v => A n X Rel (fun i => v (i+1)) (v 0))) →
    ∀ v : ℕ → X, (∀ n, ∃ x, ∀ i < n, A i X Rel v x) → ∃ x, ∀ n, A n X Rel v x

end CB



namespace CB
namespace Mach
open Relation

/-! #### Runs of a machine with one branching state -/
section abs
variable {S K G : Type} [DecidableEq K] (P : S → Instr S K G)

def nx (c : Cfg S K G) : Cfg S K G :=
  match P c.1 with
  | .push k g s => (s, Function.update c.2 k (g :: c.2 k))
  | .pop k f => (f (c.2 k).head?, Function.update c.2 k (c.2 k).tail)
  | .fork a _ => (a, c.2)

theorem step_nx (c : Cfg S K G) : Step P c (nx P c) := by
  unfold Step nx
  cases P c.1 with
  | push k g s => rfl
  | pop k f => rfl
  | fork a b => exact Or.inl rfl

theorem step_eq {c d : Cfg S K G} (h : ∀ a b, P c.1 = .fork a b → a = b) (hs : Step P c d) :
    d = nx P c := by
  cases e : P c.1 with
  | push k g s => simp only [Step, nx, e] at hs ⊢; exact hs
  | pop k f => simp only [Step, nx, e] at hs ⊢; exact hs
  | fork a b =>
    obtain rfl := h a b e
    simp only [Step, nx, e, or_self] at hs ⊢; exact hs

def D (l0 : S) (c d : Cfg S K G) : Prop := c.1 ≠ l0 ∧ d = nx P c

theorem iter_of {l0 : S} {c d : Cfg S K G} (h : ReflTransGen (D P l0) c d) :
    ∃ n, (nx P)^[n] c = d ∧ ∀ i < n, ((nx P)^[i] c).1 ≠ l0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | head h _ ih =>
    obtain ⟨n, h1, h2⟩ := ih
    obtain ⟨h3, rfl⟩ := h
    refine ⟨n + 1, h1, ?_⟩
    rintro (_ | i) hi
    · exact h3
    · exact h2 i (by omega)

theorem never_of {l0 : S} {c d : Cfg S K G} (h : ReflTransGen (D P l0) c d)
    (hd : ∀ n, ((nx P)^[n] d).1 ≠ l0) : ∀ n, ((nx P)^[n] c).1 ≠ l0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hd
  | head h _ ih =>
    obtain ⟨h3, rfl⟩ := h
    rintro (_ | n)
    · exact h3
    · exact ih n

theorem run_iter {l0 : S} (hdet : ∀ s, s ≠ l0 → ∀ a b, P s = .fork a b → a = b)
    {r : ℕ → Cfg S K G} (hr : ∀ n, Step P (r n) (r (n+1))) {t : ℕ} {c : Cfg S K G} (ht : r t = c)
    {n : ℕ} (hn : ∀ i < n, ((nx P)^[i] c).1 ≠ l0) : ∀ i ≤ n, r (t + i) = (nx P)^[i] c := by
  intro i
  induction i with
  | zero => intro _; simpa using ht
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := step_eq P (hdet (r (t+i)).1 (by rw [h1]; exact hn i (by omega))) (hr (t+i))
    rw [Function.iterate_succ_apply', ← h1]
    exact h2

def tau (N0 : ℕ) (n : Bool → List Bool → ℕ) : List Bool → ℕ
  | [] => N0
  | b :: l => tau N0 n l + 1 + n b l

def VV (s0 : S) (A : Bool → S) (conf : List Bool → K → List G) (τ : List Bool → ℕ) :
    List Bool → Set (ℕ → Cfg S K G)
  | [] => {r | IsRun P s0 r}
  | b :: l => {r | r ∈ VV s0 A conf τ l ∧ r (τ l + 1) = (A b, conf l)}

theorem ok_cons {good : List Bool → Bool} {b : Bool} {l : List Bool} :
    Ok good (b :: l) ↔ good (b :: l) = true ∧ Ok good l := by
  constructor
  · intro h
    exact ⟨h _ (List.suffix_refl _), fun s hs => h s (hs.trans (List.suffix_cons _ _))⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact h1
    · exact h2 s hs

theorem abs [Fintype S] [Fintype K] [Fintype G] [DecidableEq S] [DecidableEq G]
    (good : List Bool → Bool) (h0 : good [] = true) (s0 l0 : S)
    (A : Bool → S) (conf : List Bool → K → List G)
    (hdet : ∀ s, s ≠ l0 → ∀ a b, P s = .fork a b → a = b) (hA : A true ≠ A false)
    (hP : P l0 = .fork (A true) (A false))
    (hi : ReflTransGen (D P l0) (s0, fun _ => []) (l0, conf []))
    (hg : ∀ b l, good (b :: l) = true → ReflTransGen (D P l0) (A b, conf l) (l0, conf (b :: l)))
    (hb : ∀ b l, good (b :: l) = false → ∀ n, ((nx P)^[n] (A b, conf l)).1 ≠ l0) :
    MachineSpec good := by
  obtain ⟨N0, hN1, hN2⟩ := iter_of P hi
  have hex : ∀ b l, ∃ n, good (b :: l) = true → (nx P)^[n] (A b, conf l) = (l0, conf (b :: l)) ∧
      ∀ i < n, ((nx P)^[i] (A b, conf l)).1 ≠ l0 := by
    intro b l
    by_cases h : good (b :: l) = true
    · obtain ⟨n, hn⟩ := iter_of P (hg b l h)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose n hn using hex
  set τ := tau N0 n with hτ
  have τc : ∀ b l, τ (b :: l) = τ l + 1 + n b l := fun b l => rfl
  set V := VV P s0 A conf τ with hV
  have Vc : ∀ b l r, r ∈ V (b :: l) ↔ r ∈ V l ∧ r (τ l + 1) = (A b, conf l) := fun b l r => Iff.rfl
  have Vrun : ∀ l r, r ∈ V l → IsRun P s0 r := by
    intro l
    induction l with
    | nil => intro r h; exact h
    | cons b l ih => intro r h; exact ih r ((Vc b l r).1 h).1
  have Vext : ∀ l r r', r ∈ V l → IsRun P s0 r' → (∀ i ≤ τ l, r i = r' i) → r' ∈ V l := by
    intro l
    induction l with
    | nil => intro r r' _ h _; exact h
    | cons b l ih =>
      intro r r' h hr' he
      have := τc b l
      rw [Vc] at h ⊢
      exact ⟨ih r r' h.1 hr' fun i hi => he i (by omega), by rw [← he _ (by omega)]; exact h.2⟩
  have Vat : ∀ l r, Ok good l → r ∈ V l → r (τ l) = (l0, conf l) := by
    intro l
    cases l with
    | nil =>
      intro r _ h
      have h' : IsRun P s0 r := h
      have := run_iter P hdet h'.2 h'.1 hN2 N0 le_rfl
      rw [hN1, Nat.zero_add] at this
      exact this
    | cons b l =>
      intro r hok h
      obtain ⟨h1, h2⟩ := hn b l (ok_cons.1 hok).1
      have := run_iter P hdet (Vrun _ r h).2 ((Vc b l r).1 h).2 h2 (n b l) le_rfl
      rw [h1] at this
      exact this
  have Vagree : ∀ l r r', Ok good l → r ∈ V l → r' ∈ V l → ∀ i ≤ τ l, r i = r' i := by
    intro l
    induction l with
    | nil =>
      intro r r' _ h h' i hi
      have h1 : IsRun P s0 r := h
      have h2 : IsRun P s0 r' := h'
      have e1 := run_iter P hdet h1.2 h1.1 hN2 i hi
      have e2 := run_iter P hdet h2.2 h2.1 hN2 i hi
      rw [Nat.zero_add] at e1 e2
      rw [e1, e2]
    | cons b l ih =>
      intro r r' hok h h' i hi
      have hok' := ok_cons.1 hok
      rcases Nat.lt_or_ge (τ l) i with hl | hl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hl
        have := τc b l
        have hj : j ≤ n b l := by omega
        have e1 := run_iter P hdet (Vrun _ r h).2 ((Vc b l r).1 h).2 (hn b l hok'.1).2 j hj
        have e2 := run_iter P hdet (Vrun _ r' h').2 ((Vc b l r').1 h').2 (hn b l hok'.1).2 j hj
        rw [show τ l + j + 1 = τ l + 1 + j by omega, e1, e2]
      · exact ih r r' hok'.2 ((Vc b l r).1 h).1 ((Vc b l r').1 h').1 i hl
  have Vbad : ∀ l, Ok good l.tail → ¬ Ok good l → (V l).Subsingleton := by
    intro l h1 h2 r h r' h'
    cases l with
    | nil =>
      refine absurd ?_ h2
      intro s hs
      rw [List.suffix_nil.1 hs]; exact h0
    | cons b l =>
      have hf : good (b :: l) = false := by
        by_contra hc
        exact h2 (ok_cons.2 ⟨by simpa using hc, h1⟩)
      funext i
      rcases Nat.lt_or_ge (τ l) i with hl | hl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hl
        have e1 := run_iter P hdet (Vrun _ r h).2 ((Vc b l r).1 h).2 (n := j)
          (fun i _ => hb b l hf i) j le_rfl
        have e2 := run_iter P hdet (Vrun _ r' h').2 ((Vc b l r').1 h').2 (n := j)
          (fun i _ => hb b l hf i) j le_rfl
        rw [show τ l + j + 1 = τ l + 1 + j by omega, e1, e2]
      · exact Vagree l r r' h1 ((Vc b l r).1 h).1 ((Vc b l r').1 h').1 i hl
  refine ⟨S, K, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, s0, V, rfl, ?_, ?_, ?_, ?_, ?_, Vbad, ?_⟩
  · intro l
    exact ⟨τ l, fun r r' _ hr' he h => Vext l r r' h hr' he⟩
  · intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun i => (nx P)^[i] (s0, fun _ => []), rfl, fun i => ?_⟩
      show Step P _ ((nx P)^[i+1] _)
      rw [Function.iterate_succ_apply']
      exact step_nx P _
    | cons b l ih =>
      intro hok
      obtain ⟨r, hr⟩ := ih (ok_cons.1 hok).2
      have hat := Vat l r (ok_cons.1 hok).2 hr
      have hrun := Vrun l r hr
      let r' : ℕ → Cfg S K G := fun i => if i ≤ τ l then r i else (nx P)^[i - τ l - 1] (A b, conf l)
      have r1 : ∀ i, i ≤ τ l → r' i = r i := fun i hi => if_pos hi
      have r2 : ∀ i, r' (τ l + 1 + i) = (nx P)^[i] (A b, conf l) := fun i => by
        have : ¬ (τ l + 1 + i ≤ τ l) := by omega
        simp only [r', if_neg this]
        congr 1; omega
      have hr' : IsRun P s0 r' := by
        refine ⟨by rw [r1 0 (Nat.zero_le _)]; exact hrun.1, fun i => ?_⟩
        rcases Nat.lt_trichotomy i (τ l) with hl | hl | hl
        · rw [r1 i hl.le, r1 (i+1) hl]; exact hrun.2 i
        · subst hl
          rw [r1 _ le_rfl, hat]
          have := r2 0
          rw [Nat.add_zero] at this
          rw [this]
          simp only [Step, hP, Function.iterate_zero, id_eq]
          cases b
          · exact Or.inr rfl
          · exact Or.inl rfl
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hl
          rw [show τ l + j + 1 = τ l + 1 + j by omega, r2 j,
            show τ l + 1 + j + 1 = τ l + 1 + (j + 1) by omega, r2 (j+1),
            Function.iterate_succ_apply']
          exact step_nx P _
      exact ⟨r', (Vc b l r').2 ⟨Vext l r r' hr hr' fun i hi => (r1 i hi).symm, r2 0⟩⟩
  · intro b l r h
    exact ((Vc b l r).1 h).1
  · intro l
    rw [Set.disjoint_left]
    intro r h h'
    have := ((Vc _ l r).1 h).2.symm.trans ((Vc _ l r).1 h').2
    exact hA (congrArg Prod.fst this)
  · intro l hok r h
    have hs := (Vrun l r h).2 (τ l)
    simp only [Step, Vat l r hok h, hP] at hs
    rcases hs with hs | hs
    · exact Or.inl ((Vc _ l r).2 ⟨h, hs⟩)
    · exact Or.inr ((Vc _ l r).2 ⟨h, hs⟩)
  · intro x hx0 hx
    by_cases hall : ∀ n, Ok good (x n)
    · intro r h r' h'
      have hlen : ∀ n, n ≤ τ (x n) := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          obtain ⟨b, hb⟩ := hx n
          rw [hb, τc]; omega
      funext i
      exact Vagree (x i) r r' (hall i) (Set.mem_iInter.1 h i) (Set.mem_iInter.1 h' i) i (hlen i)
    · push Not at hall
      classical
      have hf := Nat.find_spec hall
      have hm := fun m => Nat.find_min hall (m := m)
      generalize Nat.find hall = m at hf hm
      have hsub : (V (x m)).Subsingleton := by
        refine Vbad _ ?_ hf
        cases m with
        | zero =>
          refine absurd ?_ hf
          rw [hx0]
          intro s hs
          rw [List.suffix_nil.1 hs]; exact h0
        | succ m =>
          obtain ⟨b, hb⟩ := hx m
          rw [hb]
          exact not_not.1 (hm m (Nat.lt_succ_self m))
      exact hsub.anti (Set.iInter_subset _ m)
end abs

/-! #### The code -/
section code
open Turing Turing.PartrecToTM2

def bt (b : Bool) : Γ' := cond b Γ'.bit1 Γ'.bit0

def pn : List Bool → PosNum
  | [] => PosNum.one
  | b :: l => cond b (pn l).bit1 (pn l).bit0

def enc (l : List Bool) : ℕ := (pn l : ℕ)

def bits (l : List Bool) : List Γ' := l.map bt ++ [Γ'.bit1]

theorem tr_pn (l : List Bool) : trPosNum (pn l) = bits l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [pn, trPosNum, bits, bt, ih]

theorem tr_enc (l : List Bool) : trNat (enc l) = bits l := by
  have h : ((enc l : ℕ) : Num) = Num.pos (pn l) := PosNum.of_to_nat _
  unfold trNat
  rw [h]
  exact tr_pn l

theorem enc_inj {l l' : List Bool} (h : enc l = enc l') : l = l' := by
  have h1 : bits l = bits l' := by rw [← tr_enc, ← tr_enc, h]
  have h2 := List.append_cancel_right h1
  refine List.map_injective_iff.2 ?_ h2
  intro a b hab
  cases a <;> cases b <;> simp_all [bt]

theorem enc_foldr (l : List Bool) :
    l.foldr (fun b n => cond b (2 * n + 1) (2 * n)) 1 = enc l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, ih]
    cases b
    · simp [enc, pn, PosNum.cast_bit0]; omega
    · simp [enc, pn, PosNum.cast_bit1]; omega

theorem enc_comp : Computable enc := by
  have h2 : Primrec fun p : List Bool × (Bool × ℕ) => 2 * p.2.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) => cond p.1 (2 * p.2 + 1) (2 * p.2) :=
    Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp h2) h2
  exact ((Primrec.list_foldr Primrec.id (Primrec.const 1) h).of_eq enc_foldr).to_comp

def sf (good : List Bool → Bool) (n k : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool) k).bind
    fun l => cond ((enc l == n) && good l) (some 0) none

theorem sf_comp {good : List Bool → Bool} (hg : Computable good) : Computable₂ (sf good) := by
  have h1 : Computable fun p : (ℕ × ℕ) × List Bool => (enc p.2 == p.1.1) :=
    Primrec.beq.to_comp.comp (enc_comp.comp Computable.snd) (Computable.fst.comp Computable.fst)
  have h2 : Computable fun p : (ℕ × ℕ) × List Bool => (enc p.2 == p.1.1) && good p.2 :=
    Primrec.and.to_comp.comp h1 (hg.comp Computable.snd)
  exact Computable.option_bind (Computable.decode.comp Computable.snd)
    (Computable.cond h2 (Computable.const (some 0)) (Computable.const none))

theorem sf_spec {good : List Bool → Bool} {n k a : ℕ} (h : a ∈ sf good n k) :
    a = 0 ∧ ∃ l, enc l = n ∧ good l = true := by
  unfold sf at h
  obtain ⟨l, _, h⟩ := Option.mem_bind_iff.1 h
  cases hc : (enc l == n) && good l with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h
    cases h
    rw [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨rfl, l, hc⟩

theorem exists_c {good : List Bool → Bool} (hg : Computable good) :
    ∃ c : ToPartrec.Code, ∀ l, (good l = true → [0] ∈ c.eval [enc l]) ∧
      (good l = false → ¬ (c.eval [enc l]).Dom) := by
  have hp : Partrec fun n => Nat.rfindOpt (sf good n) := Partrec.rfindOpt (sf_comp hg)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hp)
  refine ⟨c, fun l => ?_⟩
  have e : c.eval [enc l] = pure <$> Nat.rfindOpt (sf good (enc l)) := hc ⟨[enc l], rfl⟩
  rw [e]
  constructor
  · intro h
    have hd : (Nat.rfindOpt (sf good (enc l))).Dom := by
      refine Nat.rfindOpt_dom.2 ⟨Encodable.encode l, 0, ?_⟩
      simp [sf, h]
    obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec ha
    obtain rfl := (sf_spec hk).1
    exact (Part.mem_map_iff _).2 ⟨0, ha, rfl⟩
  · intro h hd
    have hd' : (Nat.rfindOpt (sf good (enc l))).Dom := hd
    obtain ⟨k, a, hk⟩ := Nat.rfindOpt_dom.1 hd'
    obtain ⟨_, l', h1, h2⟩ := sf_spec hk
    rw [enc_inj h1, h] at h2
    cases h2
end code

/-! #### The machine -/
section machine
open Turing Turing.PartrecToTM2 StateTransition

abbrev SS := TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')

noncomputable abbrev F (c : ToPartrec.Code) : Finset Λ' := codeSupp c Cont'.halt

abbrev QT (c : ToPartrec.Code) := {q : SS // some q ∈ TM2.stmts tr (F c)}

theorem mem_lab {c : ToPartrec.Code} {l : Λ'} (h : l ∈ F c) :
    some (tr l : SS) ∈ TM2.stmts tr (F c) := by
  classical
  unfold TM2.stmts
  exact Finset.some_mem_insertNone.2 (Finset.mem_biUnion.2 ⟨l, h, TM2.stmts₁_self⟩)

theorem mem_start (c : ToPartrec.Code) : trNormal c Cont'.halt ∈ F c := (tr_supports c Cont'.halt).1

theorem cl_push {c : ToPartrec.Code} {k f} {q : SS}
    (h : some (TM2.Stmt.push k f q) ∈ TM2.stmts tr (F c)) : some q ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_peek {c : ToPartrec.Code} {k f} {q : SS}
    (h : some (TM2.Stmt.peek k f q) ∈ TM2.stmts tr (F c)) : some q ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_pop {c : ToPartrec.Code} {k f} {q : SS}
    (h : some (TM2.Stmt.pop k f q) ∈ TM2.stmts tr (F c)) : some q ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_load {c : ToPartrec.Code} {f} {q : SS}
    (h : some (TM2.Stmt.load f q) ∈ TM2.stmts tr (F c)) : some q ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_br1 {c : ToPartrec.Code} {f} {q q' : SS}
    (h : some (TM2.Stmt.branch f q q') ∈ TM2.stmts tr (F c)) : some q ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_br2 {c : ToPartrec.Code} {f} {q q' : SS}
    (h : some (TM2.Stmt.branch f q q') ∈ TM2.stmts tr (F c)) : some q' ∈ TM2.stmts tr (F c) :=
  TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) h
theorem cl_goto {c : ToPartrec.Code} {f : Option Γ' → Λ'}
    (h : some (TM2.Stmt.goto f : SS) ∈ TM2.stmts tr (F c)) (v : Option Γ') : f v ∈ F c :=
  (@TM2.stmts_supportsStmt _ _ _ _ ⟨trNormal c Cont'.halt⟩ _ _ _ (tr_supports c Cont'.halt) h) v

inductive St (Q : Type)
  | ini | l0 | a (b : Bool) | c0 | c1 | c1p (g : Γ') | c2 | c2p (g : Γ') | c2q (g : Γ')
  | sim (q : Q) (v : Option Γ') | pb (k : K') (g : Γ') (q : Q) (v : Option Γ') | done

abbrev KK := K' ⊕ Bool

abbrev I (c : ToPartrec.Code) := Instr (St (QT c)) KK Γ'

def simI (c : ToPartrec.Code) (q : QT c) (v : Option Γ') : I c :=
  match q with
  | ⟨.push k f q, h⟩ => .push (.inl k) (f v) (.sim ⟨q, cl_push h⟩ v)
  | ⟨.peek k f q, h⟩ => .pop (.inl k) (fun o => match o with
      | none => .sim ⟨q, cl_peek h⟩ (f v none)
      | some g => .pb k g ⟨q, cl_peek h⟩ (f v (some g)))
  | ⟨.pop k f q, h⟩ => .pop (.inl k) (fun o => .sim ⟨q, cl_pop h⟩ (f v o))
  | ⟨.load f q, h⟩ => .fork (.sim ⟨q, cl_load h⟩ (f v)) (.sim ⟨q, cl_load h⟩ (f v))
  | ⟨.branch f q q', h⟩ => .fork (cond (f v) (.sim ⟨q, cl_br1 h⟩ v) (.sim ⟨q', cl_br2 h⟩ v))
      (cond (f v) (.sim ⟨q, cl_br1 h⟩ v) (.sim ⟨q', cl_br2 h⟩ v))
  | ⟨.goto f, h⟩ => .fork (.sim ⟨tr (f v), mem_lab (cl_goto h v)⟩ v)
      (.sim ⟨tr (f v), mem_lab (cl_goto h v)⟩ v)
  | ⟨.halt, _⟩ => .fork .done .done

def prog (c : ToPartrec.Code) : St (QT c) → I c
  | .ini => .push (.inr false) Γ'.bit1 .l0
  | .l0 => .fork (.a true) (.a false)
  | .a b => .push (.inr false) (bt b) .c0
  | .c0 => .push (.inl .main) Γ'.cons .c1
  | .c1 => .pop (.inr false) (fun o => match o with
      | none => .c2
      | some g => .c1p g)
  | .c1p g => .push (.inr true) g .c1
  | .c2 => .pop (.inr true) (fun o => match o with
      | none => .sim ⟨tr (trNormal c Cont'.halt), mem_lab (mem_start c)⟩ none
      | some g => .c2p g)
  | .c2p g => .push (.inr false) g (.c2q g)
  | .c2q g => .push (.inl .main) g .c2
  | .sim q v => simI c q v
  | .pb k g q v => .push (.inl k) g (.sim q v)
  | .done => .pop (.inl .main) (fun _ => .l0)

/-- the stacks -/
def T (m : K' → List Γ') (h t : List Γ') : KK → List Γ' := Sum.elim m (fun b => cond b t h)

theorem T_m (m : K' → List Γ') (h t x : List Γ') (k : K') :
    Function.update (T m h t) (.inl k) x = T (Function.update m k x) h t := by
  funext j
  rcases j with j | j
  · by_cases hj : j = k
    · subst hj; simp [T]
    · simp [T, Function.update, hj]
  · simp [T, Function.update]
theorem T_h (m : K' → List Γ') (h t x : List Γ') :
    Function.update (T m h t) (.inr false) x = T m x t := by
  funext j
  rcases j with j | (_ | _) <;> simp [T, Function.update]
theorem T_t (m : K' → List Γ') (h t x : List Γ') :
    Function.update (T m h t) (.inr true) x = T m h x := by
  funext j
  rcases j with j | (_ | _) <;> simp [T, Function.update]

def isSP {Q : Type} : St Q → Bool
  | .sim _ _ => true
  | .pb _ _ _ _ => true
  | _ => false

abbrev CC (c : ToPartrec.Code) := Cfg (St (QT c)) KK Γ'

noncomputable def f2 (c : ToPartrec.Code) (d : CC c) : Option (CC c) :=
  cond (isSP d.1) (some (nx (prog c) d)) none

def Rl (c : ToPartrec.Code) (h : List Γ') :
    TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ') → CC c → Prop
  | ⟨some l, v, S⟩, d => ∃ hl : l ∈ F c, d = (.sim ⟨tr l, mem_lab hl⟩ v, T S h [])
  | ⟨none, _, S⟩, d => d = (.done, T S h [])

theorem sim_aux (c : ToPartrec.Code) (h : List Γ') (q : SS) :
    ∀ (hq : some q ∈ TM2.stmts tr (F c)) (v : Option Γ') (S : K' → List Γ'),
    ∃ d, Rl c h (TM2.stepAux q v S) d ∧ Reaches₁ (f2 c) (.sim ⟨q, hq⟩ v, T S h []) d := by
  induction q with
  | push k f q ih =>
    intro hq v S
    obtain ⟨d, h1, h2⟩ := ih (cl_push hq) v (Function.update S k (f v :: S k))
    have e : f2 c (.sim ⟨.push k f q, hq⟩ v, T S h []) = some (.sim ⟨q, cl_push hq⟩ v,
      Function.update (T S h []) (.inl k) (f v :: S k)) := rfl
    rw [T_m] at e
    exact ⟨d, h1, TransGen.head e h2⟩
  | peek k f q ih =>
    intro hq v S
    obtain ⟨d, h1, h2⟩ := ih (cl_peek hq) (f v (S k).head?) S
    refine ⟨d, h1, ?_⟩
    have e : f2 c (.sim ⟨.peek k f q, hq⟩ v, T S h []) = some ((match (S k).head? with
      | none => .sim ⟨q, cl_peek hq⟩ (f v none)
      | some g => .pb k g ⟨q, cl_peek hq⟩ (f v (some g))),
      Function.update (T S h []) (.inl k) (S k).tail) := rfl
    rw [T_m] at e
    rcases hs : S k with _ | ⟨g, t⟩
    · rw [hs] at e h2
      have e3 : Function.update S k [] = S := by rw [← hs, Function.update_eq_self]
      simp only [List.head?_nil, List.tail_nil, e3] at e h2
      exact TransGen.head e h2
    · rw [hs] at e h2
      simp only [List.head?_cons, List.tail_cons] at e h2
      refine TransGen.head e (TransGen.head ?_ h2)
      have e2 : f2 c (.pb k g ⟨q, cl_peek hq⟩ (f v (some g)), T (Function.update S k t) h []) =
        some (.sim ⟨q, cl_peek hq⟩ (f v (some g)),
        Function.update (T (Function.update S k t) h []) (.inl k)
          (g :: Function.update S k t k)) := rfl
      rw [T_m, Function.update_self, Function.update_idem, ← hs, Function.update_eq_self] at e2
      exact e2
  | pop k f q ih =>
    intro hq v S
    obtain ⟨d, h1, h2⟩ := ih (cl_pop hq) (f v (S k).head?) (Function.update S k (S k).tail)
    have e : f2 c (.sim ⟨.pop k f q, hq⟩ v, T S h []) = some (.sim ⟨q, cl_pop hq⟩ (f v (S k).head?),
      Function.update (T S h []) (.inl k) (S k).tail) := rfl
    rw [T_m] at e
    exact ⟨d, h1, TransGen.head e h2⟩
  | load f q ih =>
    intro hq v S
    obtain ⟨d, h1, h2⟩ := ih (cl_load hq) (f v) S
    exact ⟨d, h1, TransGen.head (show f2 c _ = some _ from rfl) h2⟩
  | branch f q q' ih ih' =>
    intro hq v S
    have e : f2 c (.sim ⟨.branch f q q', hq⟩ v, T S h []) =
      some (cond (f v) (.sim ⟨q, cl_br1 hq⟩ v) (.sim ⟨q', cl_br2 hq⟩ v), T S h []) := rfl
    cases hf : f v with
    | true =>
      obtain ⟨d, h1, h2⟩ := ih (cl_br1 hq) v S
      rw [hf] at e
      exact ⟨d, by rw [TM2.stepAux, hf]; exact h1, TransGen.head e h2⟩
    | false =>
      obtain ⟨d, h1, h2⟩ := ih' (cl_br2 hq) v S
      rw [hf] at e
      exact ⟨d, by rw [TM2.stepAux, hf]; exact h1, TransGen.head e h2⟩
  | goto f =>
    intro hq v S
    exact ⟨(.sim ⟨tr (f v), mem_lab (cl_goto hq v)⟩ v, T S h []), ⟨cl_goto hq v, rfl⟩,
      TransGen.single (show f2 c _ = some _ from rfl)⟩
  | halt =>
    intro hq v S
    exact ⟨(.done, T S h []), rfl, TransGen.single (show f2 c _ = some _ from rfl)⟩

theorem resp (c : ToPartrec.Code) (h : List Γ') : Respects (TM2.step tr) (f2 c) (Rl c h) := by
  rintro ⟨_ | l, v, S⟩ a₂ ha
  · have ha' : a₂ = (.done, T S h []) := ha
    subst ha'
    show f2 c (.done, T S h []) = none
    rfl
  · obtain ⟨hl, rfl⟩ := ha
    exact sim_aux c h (tr l) (mem_lab hl) v S

abbrev DD (c : ToPartrec.Code) := D (prog c) .l0

theorem reach_D {c : ToPartrec.Code} {x y : CC c} (h : Reaches (f2 c) x y) :
    ReflTransGen (DD c) x y := by
  refine ReflTransGen.mono ?_ _ _ h
  rintro ⟨s, m⟩ b hb
  have hb' : cond (isSP s) (some (nx (prog c) (s, m))) none = some b := hb
  cases hs : isSP s with
  | false => rw [hs] at hb'; cases hb'
  | true =>
    rw [hs] at hb'
    refine ⟨?_, (Option.some.inj hb').symm⟩
    rintro rfl
    cases hs

/-- the start of the simulation -/
def stt (c : ToPartrec.Code) (l : List Bool) : CC c :=
  (.sim ⟨tr (trNormal c Cont'.halt), mem_lab (mem_start c)⟩ none,
    T (K'.elim (trList [enc l]) [] [] []) (bits l) [])

theorem stt_rl (c : ToPartrec.Code) (l : List Bool) : Rl c (bits l) (init c [enc l]) (stt c l) :=
  ⟨mem_start c, rfl⟩

def conf (l : List Bool) : KK → List Γ' := T (K'.elim [] [] [] []) (bits l) []

theorem sim_good {c : ToPartrec.Code} {l : List Bool} (h : [0] ∈ c.eval [enc l]) :
    ReflTransGen (DD c) (stt c l) (.l0, conf l) := by
  have h1 : halt [0] ∈ eval (TM2.step tr) (init c [enc l]) := by
    rw [PartrecToTM2.tr_eval]
    exact (Part.mem_map_iff _).2 ⟨[0], h, rfl⟩
  obtain ⟨b, hb, h2⟩ := StateTransition.tr_eval (resp c (bits l)) (stt_rl c l) h1
  have hb' : b = (.done, T (K'.elim (trList [0]) [] [] []) (bits l) []) := hb
  subst hb'
  refine (reach_D (mem_eval.1 h2).1).tail ⟨by simp, ?_⟩
  have e : nx (prog c) (.done, T (K'.elim (trList [0]) [] [] []) (bits l) []) =
    (.l0, Function.update (T (K'.elim (trList [0]) [] [] []) (bits l) []) (.inl .main)
      (trList [0]).tail) := rfl
  rw [e, T_m, K'.elim_update_main]
  simp [trList, conf]

theorem sim_bad {c : ToPartrec.Code} {l : List Bool} (h : ¬ (c.eval [enc l]).Dom) :
    ∀ n, ((nx (prog c))^[n] (stt c l)).1 ≠ .l0 := by
  have h1 : ¬ (eval (f2 c) (stt c l)).Dom := by
    rw [tr_eval_dom (resp c (bits l)) (stt_rl c l), PartrecToTM2.tr_eval]
    exact h
  have key : ∀ x : CC c, Reaches (f2 c) (stt c l) x → isSP x.1 = true := by
    intro x hx
    by_contra hc
    refine h1 (Part.dom_iff_mem.2 ⟨x, mem_eval.2 ⟨hx, ?_⟩⟩)
    unfold f2
    rw [Bool.not_eq_true] at hc
    rw [hc]; rfl
  have h2 : ∀ n, Reaches (f2 c) (stt c l) ((nx (prog c))^[n] (stt c l)) := by
    intro n
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ?_
      show f2 c _ = some _
      unfold f2
      rw [key _ ih]; rfl
  intro n hn
  have := key _ (h2 n)
  rw [hn] at this
  cases this

theorem copy1 (c : ToPartrec.Code) (m : K' → List Γ') (h : List Γ') : ∀ t,
    ReflTransGen (DD c) (.c1, T m h t) (.c2, T m [] (h.reverse ++ t)) := by
  induction h with
  | nil =>
    intro t
    refine ReflTransGen.single ⟨by simp, ?_⟩
    have e : nx (prog c) (.c1, T m [] t) = (.c2, Function.update (T m [] t) (.inr false) []) := rfl
    rw [e, T_h]; rfl
  | cons g h ih =>
    intro t
    have e : nx (prog c) (.c1, T m (g :: h) t) =
      (.c1p g, Function.update (T m (g :: h) t) (.inr false) h) := rfl
    have e2 : nx (prog c) (.c1p g, T m h t) =
      (.c1, Function.update (T m h t) (.inr true) (g :: t)) := rfl
    rw [T_h] at e
    rw [T_t] at e2
    refine ReflTransGen.head ⟨by simp, e.symm⟩ (ReflTransGen.head ⟨by simp, e2.symm⟩ ?_)
    simpa using ih (g :: t)

theorem copy2 (c : ToPartrec.Code) (t : List Γ') : ∀ m h,
    ReflTransGen (DD c) (.c2, T (K'.elim m [] [] []) h t)
      (.sim ⟨tr (trNormal c Cont'.halt), mem_lab (mem_start c)⟩ none,
        T (K'.elim (t.reverse ++ m) [] [] []) (t.reverse ++ h) []) := by
  induction t with
  | nil =>
    intro m h
    refine ReflTransGen.single ⟨by simp, ?_⟩
    have e : nx (prog c) (.c2, T (K'.elim m [] [] []) h []) =
      (.sim ⟨tr (trNormal c Cont'.halt), mem_lab (mem_start c)⟩ none,
        Function.update (T (K'.elim m [] [] []) h []) (.inr true) []) := rfl
    rw [e, T_t]; rfl
  | cons g t ih =>
    intro m h
    have e : nx (prog c) (.c2, T (K'.elim m [] [] []) h (g :: t)) =
      (.c2p g, Function.update (T (K'.elim m [] [] []) h (g :: t)) (.inr true) t) := rfl
    have e2 : nx (prog c) (.c2p g, T (K'.elim m [] [] []) h t) =
      (.c2q g, Function.update (T (K'.elim m [] [] []) h t) (.inr false) (g :: h)) := rfl
    have e3 : nx (prog c) (.c2q g, T (K'.elim m [] [] []) (g :: h) t) =
      (.c2, Function.update (T (K'.elim m [] [] []) (g :: h) t) (.inl .main) (g :: m)) := rfl
    rw [T_t] at e
    rw [T_h] at e2
    rw [T_m, K'.elim_update_main] at e3
    refine ReflTransGen.head ⟨by simp, e.symm⟩ (ReflTransGen.head ⟨by simp, e2.symm⟩
      (ReflTransGen.head ⟨by simp, e3.symm⟩ ?_))
    simpa using ih (g :: m) (g :: h)

theorem copy (c : ToPartrec.Code) (b : Bool) (l : List Bool) :
    ReflTransGen (DD c) (.a b, conf l) (stt c (b :: l)) := by
  have e : nx (prog c) (.a b, conf l) =
    (.c0, Function.update (conf l) (.inr false) (bits (b :: l))) := rfl
  have e2 : nx (prog c) (.c0, T (K'.elim [] [] [] []) (bits (b :: l)) []) =
    (.c1, Function.update (T (K'.elim [] [] [] []) (bits (b :: l)) []) (.inl .main) [Γ'.cons]) := rfl
  rw [conf, T_h] at e
  rw [T_m, K'.elim_update_main] at e2
  refine ReflTransGen.head ⟨by simp, e.symm⟩ (ReflTransGen.head ⟨by simp, e2.symm⟩ ?_)
  refine (copy1 c _ _ _).trans ?_
  have := copy2 c (bits (b :: l)).reverse [Γ'.cons] []
  simpa [stt, trList, tr_enc] using this

theorem start (c : ToPartrec.Code) :
    ReflTransGen (DD c) (.ini, fun _ => []) (.l0, conf []) := by
  refine ReflTransGen.single ⟨by simp, ?_⟩
  have e : nx (prog c) (.ini, fun _ => []) =
    (.l0, Function.update (fun _ => []) (.inr false) [Γ'.bit1]) := rfl
  rw [e]
  congr 1
  funext j
  rcases j with (_ | _ | _ | _) | (_ | _) <;> simp [conf, T, bits, Function.update]

theorem det (c : ToPartrec.Code) (s : St (QT c)) (hs : s ≠ .l0) (a b : St (QT c))
    (h : prog c s = .fork a b) : a = b := by
  cases s with
  | l0 => exact absurd rfl hs
  | sim q v =>
    obtain ⟨q, hq⟩ := q
    cases q <;> simp only [prog, simI, Instr.fork.injEq, reduceCtorEq] at h <;>
      exact h.1.symm.trans h.2
  | _ => simp [prog] at h

instance finK' : Finite K' :=
  Finite.of_injective (fun k : K' => (match k with
    | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3 : Fin 4)) (by
      intro a b; cases a <;> cases b <;> simp)

instance finQ (c : ToPartrec.Code) : Finite (QT c) :=
  Finite.of_injective (fun q : QT c => (⟨some q.1, q.2⟩ : {x // x ∈ TM2.stmts tr (F c)})) (by
    intro a b h
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val h)))

instance finSt (Q : Type) [Finite Q] : Finite (St Q) := by
  let g : St Q → Fin 8 × Option Γ' × Option K' × Option Q × Option Γ' := fun s => match s with
    | .ini => (0, none, none, none, none)
    | .l0 => (1, none, none, none, none)
    | .a b => (2, some (bt b), none, none, none)
    | .c0 => (3, none, none, none, none)
    | .c1 => (4, none, none, none, none)
    | .c1p g => (4, some g, none, none, none)
    | .c2 => (5, none, none, none, none)
    | .c2p g => (5, some g, none, none, none)
    | .c2q g => (6, some g, none, none, none)
    | .sim q v => (6, none, none, some q, v)
    | .pb k g q v => (7, some g, some k, some q, v)
    | .done => (7, none, none, none, none)
  refine Finite.of_injective g ?_
  intro x y h
  cases x <;> cases y <;> simp_all [g]
  rename_i b b'
  cases b <;> cases b' <;> simp_all [bt]
end machine
end Mach

open Mach in
theorem machine (good : List Bool → Bool) (hg : Computable good) (h0 : good [] = true) :
    MachineSpec good := by
  classical
  obtain ⟨c, hc⟩ := exists_c hg
  let _ : Fintype (St (QT c)) := Fintype.ofFinite _
  let _ : Fintype KK := Fintype.ofFinite _
  refine abs (prog c) good h0 .ini .l0 .a conf (det c) (by simp) rfl (start c) ?_ ?_
  · intro b l h
    exact (copy c b l).trans (sim_good ((hc (b :: l)).1 h))
  · intro b l h
    exact never_of (prog c) (copy c b l) (sim_bad ((hc (b :: l)).2 h))

end CB




namespace CB
section helper2
variable {S K G X X' : Type}

/-! ### Part A: reading a run -/

/-- dependent choice -/
theorem exists_seq {α : Type} (R : α → α → Prop) (h : ∀ a, ∃ b, R a b) (a : α) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, R (f n) (f (n+1)) := by
  choose g hg using h
  refine ⟨fun n => g^[n] a, rfl, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hg _

theorem stk_bot {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) {l : List G}
    (hl : M.Stk l M.bot) : l = [] := by
  cases l with
  | nil => rfl
  | cons g l =>
    obtain ⟨a, _⟩ := hl
    exact absurd rfl (h.labW g _ a).2

theorem stk_uniq {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) :
    ∀ (l l' : List G) (w : X), M.Stk l w → M.Stk l' w → l = l'
  | [], l', w, h1, h2 => by
    have h1 : w = M.bot := h1
    rw [h1] at h2
    exact (stk_bot h h2).symm
  | g :: l, [], w, h1, h2 => by
    have h2 : w = M.bot := h2
    rw [h2] at h1
    exact stk_bot h h1
  | g :: l, g' :: l', w, h1, h2 => by
    obtain ⟨a, b⟩ := h1
    obtain ⟨a', b'⟩ := h2
    rw [h.labuniq _ _ _ a a', stk_uniq h l l' _ b b']

theorem read_step [DecidableEq K] {M : Sig S K G X} {P : S → Instr S K G} {s0 : S}
    (h : M.Ax P s0) {x : X} {c : Cfg S K G} (hs : M.st c.1 x)
    (hL : ∀ k, M.Stk (c.2 k) (M.ptr k x)) :
    ∃ d : Cfg S K G, Step P c d ∧ M.st d.1 (M.par x) ∧
      ∀ k, M.Stk (d.2 k) (M.ptr k (M.par x)) := by
  obtain ⟨s', hs', hst⟩ := h.step _ _ hs
  unfold Sig.StepR at hst
  unfold Step
  cases hP : P c.1 with
  | push k g s1 =>
    simp only [hP] at hst ⊢
    obtain ⟨h0, ⟨-, -, h3, h4, -⟩, h6⟩ := hst
    refine ⟨_, rfl, h0 ▸ hs', fun j => ?_⟩
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact ⟨h4, by rw [h3]; exact hL j⟩
    · simp only [Function.update_of_ne hj]
      rw [h6 j hj]
      exact hL j
  | pop k f =>
    simp only [hP] at hst ⊢
    obtain ⟨h1, h2, h3⟩ := hst
    have key : s' = f (c.2 k).head? ∧ M.Stk (c.2 k).tail (M.par (M.ptr k x)) := by
      have hk := hL k
      rcases h1 with ⟨hb, e⟩ | ⟨g, hg, e⟩
      · rw [hb] at hk ⊢
        rw [stk_bot h hk, h.parbot]
        exact ⟨e, rfl⟩
      · cases hl : c.2 k with
        | nil =>
          rw [hl] at hk
          have hk : M.ptr k x = M.bot := hk
          exact absurd hk (h.labW _ _ hg).2
        | cons g' l =>
          rw [hl] at hk
          obtain ⟨a, b⟩ := hk
          refine ⟨?_, b⟩
          rw [e, h.labuniq _ _ _ hg a]
          rfl
    refine ⟨_, rfl, key.1 ▸ hs', fun j => ?_⟩
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      rw [h2]
      exact key.2
    · simp only [Function.update_of_ne hj]
      rw [h3 j hj]
      exact hL j
  | fork a b =>
    simp only [hP] at hst ⊢
    obtain ⟨h1, h2⟩ := hst
    refine ⟨(s', c.2), ?_, hs', fun j => by rw [h2 j]; exact hL j⟩
    exact h1.imp (fun e => by rw [e]) (fun e => by rw [e])

theorem reads_exists [DecidableEq K] {P : S → Instr S K G} {s0 : S} (M : Sig S K G X)
    (h : M.Ax P s0) : ∃ r, IsRun P s0 r ∧ M.Reads r := by
  obtain ⟨f, h0, hf⟩ := exists_seq
    (α := {c : Cfg S K G × X // M.st c.1.1 c.2 ∧ ∀ k, M.Stk (c.1.2 k) (M.ptr k c.2)})
    (fun a b => Step P a.1.1 b.1.1 ∧ b.1.2 = M.par a.1.2) (by
      rintro ⟨⟨c, x⟩, hs, hL⟩
      obtain ⟨d, h1, h2, h3⟩ := read_step h hs hL
      exact ⟨⟨(d, M.par x), h2, h3⟩, h1, rfl⟩)
    ⟨((s0, fun _ => []), M.org), h.orgst, fun k => h.orgptr k⟩
  have hx : ∀ n, (f n).1.2 = M.par^[n] M.org := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [(hf n).2, ih, Function.iterate_succ_apply']
  refine ⟨fun n => (f n).1.1, ⟨by simp only [h0], fun n => (hf n).1⟩, fun n => ?_⟩
  rw [← hx n]
  exact (f n).2

theorem reads_unique {P : S → Instr S K G} {s0 : S} {M : Sig S K G X} (h : M.Ax P s0)
    {r r' : ℕ → Cfg S K G} (hr : M.Reads r) (hr' : M.Reads r') : r = r' :=
  funext fun n => Prod.ext (h.stuniq _ _ _ (hr n).1 (hr' n).1)
    (funext fun k => stk_uniq h _ _ _ ((hr n).2 k) ((hr' n).2 k))

/-! ### Part B: finite satisfiability -/

theorem loQ {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    {b : ℕ → Option X} (hb : ∀ i y, b i = some y → M.isQ y) (n : ℕ) :
    ∃ u, M.isQ u ∧ ∀ i < n, ∀ y, b i = some y → M.lt u y := by
  induction n with
  | zero =>
    exact ⟨M.tm M.org, (h.ltQ _ _ (h.tmC _ h.orgC)).1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨u, hu, H⟩ := ih
    cases hn : b n with
    | none =>
      refine ⟨u, hu, fun i hi y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact H i hi y hy
      · rw [hi, hn] at hy; cases hy
    | some z =>
      have : ∃ t, M.lt t u ∧ M.lt t z := by
        rcases h.tri u z hu (hb _ _ hn) with h1 | h1 | h1
        · obtain ⟨t, ht⟩ := h.nomin u hu
          exact ⟨t, ht, h.trans _ _ _ ht h1⟩
        · obtain ⟨t, ht⟩ := h.nomin u hu
          exact ⟨t, ht, h1 ▸ ht⟩
        · obtain ⟨t, ht⟩ := h.nomin z (hb _ _ hn)
          exact ⟨t, h.trans _ _ _ ht h1, ht⟩
      obtain ⟨t, h1, h2⟩ := this
      refine ⟨t, (h.ltQ _ _ h1).1, fun i hi y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact h.trans _ _ _ h1 (H i hi y hy)
      · rw [hi, hn] at hy; cases hy; exact h2

theorem upQ {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    {b : ℕ → Option X} (hb : ∀ i y, b i = some y → M.isQ y) (z : X) (hz : M.isQ z) (n : ℕ)
    (H0 : ∀ i < n, ∀ y, b i = some y → M.lt z y) :
    ∃ u, M.lt z u ∧ ∀ i < n, ∀ y, b i = some y → M.lt u y := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := h.nomax z hz
    exact ⟨u, hu, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨u, hu, H⟩ := ih (fun i hi => H0 i (Nat.lt_succ_of_lt hi))
    cases hn : b n with
    | none =>
      refine ⟨u, hu, fun i hi y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact H i hi y hy
      · rw [hi, hn] at hy; cases hy
    | some y0 =>
      have : ∃ t, M.lt z t ∧ M.lt t y0 ∧ (t = u ∨ M.lt t u) := by
        rcases h.tri u y0 (h.ltQ _ _ hu).2 (hb _ _ hn) with h1 | h1 | h1
        · exact ⟨u, hu, h1, Or.inl rfl⟩
        · obtain ⟨t, a, b⟩ := h.dense z u hu
          exact ⟨t, a, h1 ▸ b, Or.inr b⟩
        · obtain ⟨t, a, b⟩ := h.dense z y0 (H0 n (Nat.lt_succ_self n) _ hn)
          exact ⟨t, a, b, Or.inr (h.trans _ _ _ b h1)⟩
      obtain ⟨t, h1, h2, h3⟩ := this
      refine ⟨t, h1, fun i hi y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rcases h3 with h3 | h3
        · rw [h3]; exact H i hi y hy
        · exact h.trans _ _ _ h3 (H i hi y hy)
      · rw [hi, hn] at hy; cases hy; exact h2

theorem finQ {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    (a b : ℕ → Option X) (ha : ∀ i y, a i = some y → M.isQ y)
    (hb : ∀ i y, b i = some y → M.isQ y)
    (hab : ∀ i j x y, a i = some x → b j = some y → M.lt x y) :
    ∀ n, ∃ x, ∀ i < n, M.cQ a b i x := by
  intro n
  have key : ∀ m, m ≤ n → ∃ u, M.isQ u ∧ (∀ i < n, ∀ y, b i = some y → M.lt u y) ∧
      ∀ i < m, ∀ y, a i = some y → M.lt y u := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨u, hu, H⟩ := loQ h hb n
      exact ⟨u, hu, H, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      intro hm
      obtain ⟨u, hu, H1, H2⟩ := ih (by omega)
      cases hn : a m with
      | none =>
        refine ⟨u, hu, H1, fun i hi y hy => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact H2 i hi y hy
        · rw [hi, hn] at hy; cases hy
      | some z =>
        have hzb : ∀ i < n, ∀ y, b i = some y → M.lt z y := fun i _ y hy => hab _ _ _ _ hn hy
        have : ∃ v, M.isQ v ∧ (∀ i < n, ∀ y, b i = some y → M.lt v y) ∧
            (u = v ∨ M.lt u v) ∧ (z = v ∨ M.lt z v) := by
          rcases h.tri u z hu (ha _ _ hn) with h1 | h1 | h1
          · exact ⟨z, ha _ _ hn, hzb, Or.inr h1, Or.inl rfl⟩
          · exact ⟨z, ha _ _ hn, hzb, Or.inl h1, Or.inl rfl⟩
          · exact ⟨u, hu, H1, Or.inl rfl, Or.inr h1⟩
        obtain ⟨v, v1, v2, v3, v4⟩ := this
        obtain ⟨t, t1, t2⟩ := upQ h hb v v1 n v2
        have lift : ∀ w, (w = v ∨ M.lt w v) → M.lt w t := by
          rintro w (e | e)
          · rw [e]; exact t1
          · exact h.trans _ _ _ e t1
        refine ⟨t, (h.ltQ _ _ t1).2, t2, fun i hi y hy => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact h.trans _ _ _ (H2 i hi y hy) (lift u v3)
        · rw [hi, hn] at hy; cases hy; exact lift z v4
  obtain ⟨u, hu, H1, H2⟩ := key n le_rfl
  exact ⟨u, fun i hi => ⟨hu, H2 i hi, H1 i hi⟩⟩

theorem fresh {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) {a b : X}
    (hab : M.lt a b) (B : List X) : ∃ t, M.lt a t ∧ M.lt t b ∧ t ∉ B := by
  have : ∃ t, M.lt a t ∧ M.lt t b ∧ ∀ c ∈ B, M.lt a c → M.lt t c := by
    induction B with
    | nil =>
      obtain ⟨t, h1, h2⟩ := h.dense a b hab
      exact ⟨t, h1, h2, by simp⟩
    | cons c B ih =>
      obtain ⟨t, h1, h2, H⟩ := ih
      by_cases hc : M.lt a c
      · rcases h.tri t c (h.ltQ _ _ h1).2 (h.ltQ _ _ hc).2 with h3 | h3 | h3
        · exact ⟨t, h1, h2, List.forall_mem_cons.2 ⟨fun _ => h3, H⟩⟩
        · obtain ⟨t', p1, p2⟩ := h.dense a t h1
          exact ⟨t', p1, h.trans _ _ _ p2 h2, List.forall_mem_cons.2
            ⟨fun _ => h3 ▸ p2, fun c' hc' h' => h.trans _ _ _ p2 (H c' hc' h')⟩⟩
        · obtain ⟨t', p1, p2⟩ := h.dense a c hc
          exact ⟨t', p1, h.trans _ _ _ p2 (h.trans _ _ _ h3 h2), List.forall_mem_cons.2
            ⟨fun _ => p2, fun c' hc' h' => h.trans _ _ _ p2 (h.trans _ _ _ h3 (H c' hc' h'))⟩⟩
      · exact ⟨t, h1, h2, List.forall_mem_cons.2 ⟨fun h' => absurd h' hc, H⟩⟩
  obtain ⟨t, h1, h2, H⟩ := this
  exact ⟨t, h1, h2, fun hm => h.irr _ (H t hm h1)⟩

theorem freshNode {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) (g : G)
    {q : X} (hq : M.isQ q) (B : List X) : ∃ x, M.lab g x ∧ M.tm x = q ∧ x ∉ B := by
  obtain ⟨q0, h0⟩ := h.nomin q hq
  obtain ⟨t, h1, h2, h3⟩ := fresh h h0 (B.map fun x => M.tm (M.par x))
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := h.nodeex g M.bot t h.botW (h.ltQ _ _ h2).1 (Or.inl rfl)
  obtain ⟨x, x1, x2, x3, x4, x5⟩ := h.nodeex g w q w1 hq (Or.inr (by rw [w5]; exact h2))
  exact ⟨x, x4, x5, fun hx => h3 (List.mem_map.2 ⟨x, hx, by rw [x3, w5]⟩)⟩

theorem chainW {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) (n : ℕ) :
    ∀ (g : ℕ → G) (q : ℕ → X) (B : List X), (∀ i, M.isQ (q i)) →
      (∀ i, M.lt (q (i+1)) (q i)) → ∃ x, M.isW x ∧ ∀ i ≤ n, M.lab (g i) (M.par^[i] x) ∧
        M.tm (M.par^[i] x) = q i ∧ M.par^[i] x ∉ B := by
  induction n with
  | zero =>
    intro g q B hq hl
    obtain ⟨x, h1, h2, h3⟩ := freshNode h (g 0) (hq 0) B
    refine ⟨x, (h.labW _ _ h1).1, fun i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    exact ⟨h1, h2, h3⟩
  | succ n ih =>
    intro g q B hq hl
    obtain ⟨y, hy, H⟩ := ih (fun i => g (i+1)) (fun i => q (i+1)) (B ++ B.map M.par)
      (fun i => hq _) (fun i => hl _)
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := h.nodeex (g 0) y (q 0) hy (hq 0) (Or.inr (by
      rw [show M.tm y = q 1 from (H 0 (Nat.zero_le _)).2.1]; exact hl 0))
    refine ⟨x, x1, fun i hi => ?_⟩
    cases i with
    | zero =>
      exact ⟨x4, x5, fun hx => (H 0 (Nat.zero_le _)).2.2
        (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, x3⟩))⟩
    | succ i =>
      obtain ⟨a, b, c⟩ := H i (by omega)
      rw [Function.iterate_succ_apply, x3]
      exact ⟨a, b, fun hx => c (List.mem_append_left _ hx)⟩

theorem finW {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    (g : ℕ → G) (q F : ℕ → X) (hq : ∀ i, M.isQ (q i)) (hl : ∀ i, M.lt (q (i+1)) (q i)) :
    ∀ n, ∃ x, ∀ i < n, M.cW g q F i x := by
  intro n
  obtain ⟨x, -, H⟩ := chainW h n g q ((List.range n).map F) hq hl
  exact ⟨x, fun i hi => ⟨(H i hi.le).1, (H i hi.le).2.1, fun j hj i' hi' e =>
    (H i' (by omega)).2.2 (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), e.symm⟩)⟩⟩

theorem stepR_below {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    {s s' : S} {p p' : K → X} {q q' : X} (hst : M.StepR P s p q s' p')
    (hp : ∀ k, M.isW (p k) ∧ M.below (p k) q) (hq : M.lt q q') (k : K) :
    M.below (p' k) q' := by
  have up : ∀ w, M.below w q → M.below w q' := fun w hw => hw.imp id (fun h1 => h.trans _ _ _ h1 hq)
  unfold Sig.StepR at hst
  cases hP : P s with
  | push j g s1 =>
    simp only [hP] at hst
    obtain ⟨-, ⟨-, -, -, -, h5⟩, h6⟩ := hst
    by_cases hj : k = j
    · subst hj; exact Or.inr (by rw [h5]; exact hq)
    · rw [h6 k hj]; exact up _ (hp k).2
  | pop j f =>
    simp only [hP] at hst
    obtain ⟨-, h5, h6⟩ := hst
    by_cases hj : k = j
    · subst hj
      rw [h5]
      by_cases hb : p k = M.bot
      · rw [hb, h.parbot]; exact Or.inl rfl
      · rcases (hp k).2 with h7 | h7
        · exact absurd h7 hb
        · exact (h.tmW _ (hp k).1 hb).2.imp id
            fun h8 => h.trans _ _ _ h8 (h.trans _ _ _ h7 hq)
    · rw [h6 k hj]; exact up _ (hp k).2
  | fork a b =>
    simp only [hP] at hst
    rw [hst.2 k]; exact up _ (hp k).2

theorem freshConf {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) (s : S)
    {q : X} {p : K → X} (hq : M.isQ q) (hp : ∀ k, M.isW (p k) ∧ M.below (p k) q) (B : List X) :
    ∃ x, M.st s x ∧ M.tm x = q ∧ (∀ k, M.ptr k x = p k) ∧ x ∉ B := by
  obtain ⟨c0, c1, c2, c3⟩ := h.topex s q p hq hp
  obtain ⟨s', hs', hst⟩ := h.step _ _ c1
  rw [show (fun k => M.ptr k c0) = p from funext c3, c2] at hst
  have hC := h.stC _ _ c1
  have hl := h.tmC c0 hC
  rw [c2] at hl
  obtain ⟨t, h1, h2, h3⟩ := fresh h hl (B.map fun x => M.tm (M.par x))
  obtain ⟨d, d1, d2, d3⟩ := h.topex s' t (fun k => M.ptr k (M.par c0)) (h.ltQ _ _ h1).2
    (fun k => ⟨(h.ptrC k _ (h.parC _ hC)).1, stepR_below h hst hp h1 k⟩)
  obtain ⟨c, e1, e2, e3, e4⟩ := h.confex s s' d q p d1 (by rw [d2]; exact h1) hp (by
    rw [show (fun k => M.ptr k d) = fun k => M.ptr k (M.par c0) from funext d3]; exact hst)
  exact ⟨c, e1, e3, e4, fun hc => h3 (List.mem_map.2 ⟨c, hc, by rw [e2, d2]⟩)⟩

theorem chainC {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0) (n : ℕ) :
    ∀ (s : ℕ → S) (p : ℕ → K → X) (q : ℕ → X) (B : List X), (∀ i, M.isQ (q i)) →
      (∀ i, M.lt (q i) (q (i+1))) → (∀ i k, M.isW (p i k) ∧ M.below (p i k) (q i)) →
      (∀ i, M.StepR P (s i) (p i) (q i) (s (i+1)) (p (i+1))) →
      ∃ x, ∀ i ≤ n, M.st (s i) (M.par^[i] x) ∧ M.tm (M.par^[i] x) = q i ∧
        (∀ k, M.ptr k (M.par^[i] x) = p i k) ∧ M.par^[i] x ∉ B := by
  induction n with
  | zero =>
    intro s p q B hq hl hp hst
    obtain ⟨x, h1, h2, h3, h4⟩ := freshConf h (s 0) (hq 0) (hp 0) B
    refine ⟨x, fun i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    exact ⟨h1, h2, h3, h4⟩
  | succ n ih =>
    intro s p q B hq hl hp hst
    obtain ⟨y, H⟩ := ih (fun i => s (i+1)) (fun i => p (i+1)) (fun i => q (i+1))
      (B ++ B.map M.par) (fun i => hq _) (fun i => hl _) (fun i => hp _) (fun i => hst _)
    obtain ⟨y1, y2, y3, y4⟩ := H 0 (Nat.zero_le _)
    obtain ⟨x, x1, x2, x3, x4⟩ := h.confex (s 0) (s 1) y (q 0) (p 0) y1 (by
      rw [show M.tm y = q 1 from y2]; exact hl 0) (hp 0) (by
      rw [show (fun k => M.ptr k y) = p 1 from funext y3]; exact hst 0)
    refine ⟨x, fun i hi => ?_⟩
    cases i with
    | zero =>
      exact ⟨x1, x3, x4, fun hx => y4 (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, x2⟩))⟩
    | succ i =>
      obtain ⟨a, b, c, d⟩ := H i (by omega)
      rw [Function.iterate_succ_apply, x2]
      exact ⟨a, b, c, fun hx => d (List.mem_append_left _ hx)⟩

theorem finC {M : Sig S K G X} {P : S → Instr S K G} {s0 : S} (h : M.Ax P s0)
    (s : ℕ → S) (p : ℕ → K → X) (q F : ℕ → X) (hq : ∀ i, M.isQ (q i))
    (hl : ∀ i, M.lt (q i) (q (i+1))) (hp : ∀ i k, M.isW (p i k) ∧ M.below (p i k) (q i))
    (hst : ∀ i, M.StepR P (s i) (p i) (q i) (s (i+1)) (p (i+1))) :
    ∀ n, ∃ x, ∀ i < n, M.cC s p q F i x := by
  intro n
  obtain ⟨x, H⟩ := chainC h n s p q ((List.range n).map F) hq hl hp hst
  exact ⟨x, fun i hi => ⟨(H i hi.le).1, (H i hi.le).2.1, (H i hi.le).2.2.1, fun j hj i' hi' e =>
    (H i' (by omega)).2.2.2 (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), e.symm⟩)⟩⟩

/-! ### Part C: back and forth -/

structure PI (M : Sig S K G X) (M' : Sig S K G X') (E : X → X' → Prop) : Prop where
  cnt : {p : X × X' | E p.1 p.2}.Countable
  inj : ∀ x x' y y', E x x' → E y y' → (x = y ↔ x' = y')
  lt : ∀ x x' y y', E x x' → E y y' → (M.lt x y ↔ M'.lt x' y')
  isQ : ∀ x x', E x x' → (M.isQ x ↔ M'.isQ x')
  isW : ∀ x x', E x x' → (M.isW x ↔ M'.isW x')
  isC : ∀ x x', E x x' → (M.isC x ↔ M'.isC x')
  lab : ∀ g x x', E x x' → (M.lab g x ↔ M'.lab g x')
  st : ∀ s x x', E x x' → (M.st s x ↔ M'.st s x')
  par : ∀ x x', E x x' → E (M.par x) (M'.par x')
  tm : ∀ x x', E x x' → E (M.tm x) (M'.tm x')
  ptr : ∀ k x x', E x x' → E (M.ptr k x) (M'.ptr k x')
  bot : E M.bot M'.bot
  org : E M.org M'.org

def SortEq (M : Sig S K G X) (M' : Sig S K G X') (a : X) (b : X') : Prop :=
  (M.isQ a ↔ M'.isQ b) ∧ (M.isW a ↔ M'.isW b) ∧ (M.isC a ↔ M'.isC b) ∧
    (∀ g, M.lab g a ↔ M'.lab g b) ∧ ∀ s, M.st s a ↔ M'.st s b

def PExt (M : Sig S K G X) (M' : Sig S K G X') (E : X → X' → Prop) (x : X) : Prop :=
  ∃ E', PI M M' E' ∧ (∀ a b, E a b → E' a b) ∧ ∃ x', E' x x'

theorem PI.flip {M : Sig S K G X} {M' : Sig S K G X'} {E : X → X' → Prop} (hE : PI M M' E) :
    PI M' M (fun a b => E b a) where
  cnt := (hE.cnt.image Prod.swap).mono (by rintro ⟨a, b⟩ hab; exact ⟨(b, a), hab, rfl⟩)
  inj := fun x x' y y' hx hy => (hE.inj _ _ _ _ hx hy).symm
  lt := fun x x' y y' hx hy => (hE.lt _ _ _ _ hx hy).symm
  isQ := fun _ _ hx => (hE.isQ _ _ hx).symm
  isW := fun _ _ hx => (hE.isW _ _ hx).symm
  isC := fun _ _ hx => (hE.isC _ _ hx).symm
  lab := fun g _ _ hx => (hE.lab g _ _ hx).symm
  st := fun s _ _ hx => (hE.st s _ _ hx).symm
  par := fun _ _ hx => hE.par _ _ hx
  tm := fun _ _ hx => hE.tm _ _ hx
  ptr := fun k _ _ hx => hE.ptr k _ _ hx
  bot := hE.bot
  org := hE.org

theorem PI.rel {M : Sig S K G X} {M' : Sig S K G X'} {E : X → X' → Prop} (hE : PI M M' E)
    {x : X} {x' : X'} {y : X} {y' : X'} (hx : E x x') (hy : E y y') (i : Sig.Idx S K G) :
    M.Rel i x y ↔ M'.Rel i x' y' := by
  cases i with
  | isQ => simp only [Sig.Rel]; rw [hE.isQ _ _ hx, hE.inj _ _ _ _ hx hy]
  | isW => simp only [Sig.Rel]; rw [hE.isW _ _ hx, hE.inj _ _ _ _ hx hy]
  | isC => simp only [Sig.Rel]; rw [hE.isC _ _ hx, hE.inj _ _ _ _ hx hy]
  | lt => exact hE.lt _ _ _ _ hx hy
  | bot => simp only [Sig.Rel]; rw [hE.inj _ _ _ _ hx hE.bot, hE.inj _ _ _ _ hx hy]
  | org => simp only [Sig.Rel]; rw [hE.inj _ _ _ _ hx hE.org, hE.inj _ _ _ _ hx hy]
  | par => exact hE.inj _ _ _ _ (hE.par _ _ hx) hy
  | tm => exact hE.inj _ _ _ _ (hE.tm _ _ hx) hy
  | ptr k => exact hE.inj _ _ _ _ (hE.ptr k _ _ hx) hy
  | lab g => simp only [Sig.Rel]; rw [hE.lab g _ _ hx, hE.inj _ _ _ _ hx hy]
  | st s => simp only [Sig.Rel]; rw [hE.st s _ _ hx, hE.inj _ _ _ _ hx hy]

theorem PI.add {M : Sig S K G X} {M' : Sig S K G X'} {E : X → X' → Prop} (hE : PI M M' E)
    (N : X → X' → Prop) (hc : {p : X × X' | N p.1 p.2}.Countable)
    (hdom : ∀ a b, N a b → ∀ c, ¬ E a c) (hran : ∀ a b, N a b → ∀ c, ¬ E c b)
    (hinj : ∀ a b a' b', N a b → N a' b' → (a = a' ↔ b = b'))
    (hsort : ∀ a b, N a b → SortEq M M' a b)
    (hlt : ∀ a b, N a b → ∀ c d, (E c d ∨ N c d) →
      (M.lt a c ↔ M'.lt b d) ∧ (M.lt c a ↔ M'.lt d b))
    (hcl : ∀ a b, N a b → (E (M.par a) (M'.par b) ∨ N (M.par a) (M'.par b)) ∧
      (E (M.tm a) (M'.tm b) ∨ N (M.tm a) (M'.tm b)) ∧
      ∀ k, (E (M.ptr k a) (M'.ptr k b) ∨ N (M.ptr k a) (M'.ptr k b))) :
    PI M M' (fun a b => E a b ∨ N a b) where
  cnt := (hE.cnt.union hc).mono (fun p hp => hp)
  inj := by
    rintro x x' y y' (hx | hx) (hy | hy)
    · exact hE.inj _ _ _ _ hx hy
    · constructor
      · intro e; rw [e] at hx; exact absurd hx (hdom _ _ hy _)
      · intro e; rw [e] at hx; exact absurd hx (hran _ _ hy _)
    · constructor
      · intro e; rw [← e] at hy; exact absurd hy (hdom _ _ hx _)
      · intro e; rw [← e] at hy; exact absurd hy (hran _ _ hx _)
    · exact hinj _ _ _ _ hx hy
  lt := by
    rintro x x' y y' (hx | hx) hy
    · rcases hy with hy | hy
      · exact hE.lt _ _ _ _ hx hy
      · exact (hlt _ _ hy _ _ (Or.inl hx)).2
    · exact (hlt _ _ hx _ _ hy).1
  isQ := by
    rintro x x' (hx | hx)
    · exact hE.isQ _ _ hx
    · exact (hsort _ _ hx).1
  isW := by
    rintro x x' (hx | hx)
    · exact hE.isW _ _ hx
    · exact (hsort _ _ hx).2.1
  isC := by
    rintro x x' (hx | hx)
    · exact hE.isC _ _ hx
    · exact (hsort _ _ hx).2.2.1
  lab := by
    rintro g x x' (hx | hx)
    · exact hE.lab g _ _ hx
    · exact (hsort _ _ hx).2.2.2.1 g
  st := by
    rintro s x x' (hx | hx)
    · exact hE.st s _ _ hx
    · exact (hsort _ _ hx).2.2.2.2 s
  par := by
    rintro x x' (hx | hx)
    · exact Or.inl (hE.par _ _ hx)
    · exact (hcl _ _ hx).1
  tm := by
    rintro x x' (hx | hx)
    · exact Or.inl (hE.tm _ _ hx)
    · exact (hcl _ _ hx).2.1
  ptr := by
    rintro k x x' (hx | hx)
    · exact Or.inl (hE.ptr k _ _ hx)
    · exact (hcl _ _ hx).2.2 k
  bot := Or.inl hE.bot
  org := Or.inl hE.org

theorem PI.union {M : Sig S K G X} {M' : Sig S K G X'} (E : ℕ → X → X' → Prop)
    (hE : ∀ n, PI M M' (E n)) (hm : ∀ n a b, E n a b → E (n+1) a b) :
    PI M M' (fun a b => ∃ n, E n a b) := by
  have mono : ∀ m d a b, E m a b → E (m + d) a b := by
    intro m d a b hab
    induction d with
    | zero => exact hab
    | succ d ih => exact hm _ _ _ ih
  have both : ∀ x x' y y', (∃ n, E n x x') → (∃ n, E n y y') → ∃ n, E n x x' ∧ E n y y' := by
    rintro x x' y y' ⟨n, hn⟩ ⟨m, hm'⟩
    exact ⟨n + m, mono _ _ _ _ hn, by rw [Nat.add_comm]; exact mono _ _ _ _ hm'⟩
  exact {
    cnt := (Set.countable_iUnion fun n => (hE n).cnt).mono (by
      rintro p ⟨n, hn⟩; exact Set.mem_iUnion.2 ⟨n, hn⟩)
    inj := fun x x' y y' hx hy => by
      obtain ⟨n, a, b⟩ := both _ _ _ _ hx hy; exact (hE n).inj _ _ _ _ a b
    lt := fun x x' y y' hx hy => by
      obtain ⟨n, a, b⟩ := both _ _ _ _ hx hy; exact (hE n).lt _ _ _ _ a b
    isQ := fun x x' ⟨n, hn⟩ => (hE n).isQ _ _ hn
    isW := fun x x' ⟨n, hn⟩ => (hE n).isW _ _ hn
    isC := fun x x' ⟨n, hn⟩ => (hE n).isC _ _ hn
    lab := fun g x x' ⟨n, hn⟩ => (hE n).lab g _ _ hn
    st := fun s x x' ⟨n, hn⟩ => (hE n).st s _ _ hn
    par := fun x x' ⟨n, hn⟩ => ⟨n, (hE n).par _ _ hn⟩
    tm := fun x x' ⟨n, hn⟩ => ⟨n, (hE n).tm _ _ hn⟩
    ptr := fun k x x' ⟨n, hn⟩ => ⟨n, (hE n).ptr k _ _ hn⟩
    bot := ⟨0, (hE 0).bot⟩
    org := ⟨0, (hE 0).org⟩ }

theorem PI.addSeq {M : Sig S K G X} {M' : Sig S K G X'} {E : X → X' → Prop} (hE : PI M M' E)
    (p : X → Prop) (stp : ∀ E, PI M M' E → ∀ x, p x → PExt M M' E x)
    {ι : Type} [_root_.Countable ι] [Nonempty ι] (e : ι → X) (he : ∀ i, p (e i)) :
    ∃ E', PI M M' E' ∧ (∀ a b, E a b → E' a b) ∧ ∀ i, ∃ x', E' (e i) x' := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  have : ∀ (n : ℕ) (E : {E // PI M M' E}), ∃ E' : {E // PI M M' E},
      (∀ a b, E.1 a b → E'.1 a b) ∧ ∃ x', E'.1 (e (f n)) x' := by
    intro n E
    obtain ⟨E', h1, h2, h3⟩ := stp E.1 E.2 (e (f n)) (he _)
    exact ⟨⟨E', h1⟩, h2, h3⟩
  choose g hg using this
  let F : ℕ → {E // PI M M' E} := fun n => Nat.rec ⟨E, hE⟩ (fun n E => g n E) n
  have hF : ∀ n, F (n+1) = g n (F n) := fun n => rfl
  refine ⟨fun a b => ∃ n, (F n).1 a b, PI.union _ (fun n => (F n).2)
    (fun n a b hab => by rw [hF]; exact (hg n (F n)).1 a b hab), fun a b hab => ⟨0, hab⟩,
    fun i => ?_⟩
  obtain ⟨n, rfl⟩ := hf i
  obtain ⟨x', hx'⟩ := (hg n (F n)).2
  exact ⟨x', n+1, hx'⟩

theorem enum {S : Set X} (hS : S.Countable) :
    ∃ a : ℕ → Option X, ∀ y, (∃ i, a i = some y) ↔ y ∈ S := by
  have := hS.toEncodable
  refine ⟨fun i => (Encodable.decode i : Option S).map Subtype.val, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.1 hi
    rw [← hz]; exact z.2
  · exact ⟨Encodable.encode (⟨y, hy⟩ : S), by simp only [Encodable.encodek]; rfl⟩

theorem cnt1 (x : X) (x' : X') : {p : X × X' | p.1 = x ∧ p.2 = x'}.Countable :=
  (Set.countable_singleton (x, x')).mono (by rintro ⟨a, b⟩ ⟨h1, h2⟩; exact Prod.ext h1 h2)

theorem inj1 (x : X) (x' : X') (a : X) (b : X') (a' : X) (b' : X') (h : a = x ∧ b = x')
    (h' : a' = x ∧ b' = x') : a = a' ↔ b = b' :=
  iff_of_true (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

section bf
variable {P : S → Instr S K G} {s0 : S} {M : Sig S K G X} {M' : Sig S K G X'}

theorem ltNQ (h : M.Ax P s0) (h' : M'.Ax P s0) {a : X} {b : X'} (ha : ¬ M.isQ a)
    (hb : ¬ M'.isQ b) (c : X) (d : X') :
    (M.lt a c ↔ M'.lt b d) ∧ (M.lt c a ↔ M'.lt d b) :=
  ⟨iff_of_false (fun l => ha (h.ltQ _ _ l).1) (fun l => hb (h'.ltQ _ _ l).1),
    iff_of_false (fun l => ha (h.ltQ _ _ l).2) (fun l => hb (h'.ltQ _ _ l).2)⟩

theorem sortQ (h : M.Ax P s0) (h' : M'.Ax P s0) {a : X} {b : X'} (ha : M.isQ a)
    (hb : M'.isQ b) : SortEq M M' a b :=
  ⟨iff_of_true ha hb, iff_of_false (h.nQW _ ha) (h'.nQW _ hb),
    iff_of_false (h.nQC _ ha) (h'.nQC _ hb),
    fun _ => iff_of_false (fun hh => h.nQW _ ha (h.labW _ _ hh).1)
      (fun hh => h'.nQW _ hb (h'.labW _ _ hh).1),
    fun _ => iff_of_false (fun hh => h.nQC _ ha (h.stC _ _ hh))
      (fun hh => h'.nQC _ hb (h'.stC _ _ hh))⟩

theorem sortW (h : M.Ax P s0) (h' : M'.Ax P s0) {a : X} {b : X'} (ha : M.isW a)
    (hb : M'.isW b) (hl : ∀ g, M.lab g a ↔ M'.lab g b) : SortEq M M' a b :=
  ⟨iff_of_false (fun hh => h.nQW _ hh ha) (fun hh => h'.nQW _ hh hb), iff_of_true ha hb,
    iff_of_false (h.nWC _ ha) (h'.nWC _ hb), hl,
    fun _ => iff_of_false (fun hh => h.nWC _ ha (h.stC _ _ hh))
      (fun hh => h'.nWC _ hb (h'.stC _ _ hh))⟩

theorem sortC (h : M.Ax P s0) (h' : M'.Ax P s0) {a : X} {b : X'} (ha : M.isC a)
    (hb : M'.isC b) (hl : ∀ s, M.st s a ↔ M'.st s b) : SortEq M M' a b :=
  ⟨iff_of_false (fun hh => h.nQC _ hh ha) (fun hh => h'.nQC _ hh hb),
    iff_of_false (fun hh => h.nWC _ hh ha) (fun hh => h'.nWC _ hh hb), iff_of_true ha hb,
    fun _ => iff_of_false (fun hh => h.nWC _ (h.labW _ _ hh).1 ha)
      (fun hh => h'.nWC _ (h'.labW _ _ hh).1 hb), hl⟩

theorem PI.addOne (h : M.Ax P s0) (h' : M'.Ax P s0) {E : X → X' → Prop} (hE : PI M M' E)
    {x : X} {x' : X'} (hq : ¬ M.isQ x) (hq' : ¬ M'.isQ x') (hd : ∀ c, ¬ E x c)
    (hr : ∀ c, ¬ E c x') (hs : SortEq M M' x x') (hp : E (M.par x) (M'.par x'))
    (ht : E (M.tm x) (M'.tm x'))
    (hk : ∀ k, E (M.ptr k x) (M'.ptr k x') ∨ (M.ptr k x = x ∧ M'.ptr k x' = x')) :
    PExt M M' E x := by
  refine ⟨_, hE.add (fun a b => a = x ∧ b = x') (cnt1 x x') ?_ ?_ (inj1 x x') ?_ ?_ ?_,
    fun a b hab => Or.inl hab, x', Or.inr ⟨rfl, rfl⟩⟩
  · intro a b hab c; rw [hab.1]; exact hd c
  · intro a b hab c; rw [hab.2]; exact hr c
  · intro a b hab; rw [hab.1, hab.2]; exact hs
  · intro a b hab c d _; rw [hab.1, hab.2]; exact ltNQ h h' hq hq' c d
  · intro a b hab; rw [hab.1, hab.2]; exact ⟨Or.inl hp, Or.inl ht, hk⟩

theorem PI.addChain (h : M.Ax P s0) (h' : M'.Ax P s0) {E : X → X' → Prop} (hE : PI M M' E)
    {x : X} {x' : X'} (hq : ∀ i, ¬ M.isQ (M.par^[i] x)) (hq' : ∀ i, ¬ M'.isQ (M'.par^[i] x'))
    (hd : ∀ i c, ¬ E (M.par^[i] x) c) (hr : ∀ i c, ¬ E c (M'.par^[i] x'))
    (hs : ∀ i, SortEq M M' (M.par^[i] x) (M'.par^[i] x'))
    (hi : ∀ i j, (M.par^[i] x = M.par^[j] x ↔ M'.par^[i] x' = M'.par^[j] x'))
    (ht : ∀ i, E (M.tm (M.par^[i] x)) (M'.tm (M'.par^[i] x')))
    (hk : ∀ i k, E (M.ptr k (M.par^[i] x)) (M'.ptr k (M'.par^[i] x')) ∨
      (M.ptr k (M.par^[i] x) = M.par^[i] x ∧ M'.ptr k (M'.par^[i] x') = M'.par^[i] x')) :
    PExt M M' E x := by
  refine ⟨_, hE.add (fun a b => ∃ i : ℕ, a = M.par^[i] x ∧ b = M'.par^[i] x') ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    fun a b hab => Or.inl hab, x', Or.inr ⟨0, rfl, rfl⟩⟩
  · refine (Set.countable_range fun i : ℕ => (M.par^[i] x, M'.par^[i] x')).mono ?_
    rintro ⟨a, b⟩ ⟨i, h1, h2⟩
    exact ⟨i, Prod.ext h1.symm h2.symm⟩
  · rintro a b ⟨i, h1, h2⟩ c; rw [h1]; exact hd i c
  · rintro a b ⟨i, h1, h2⟩ c; rw [h2]; exact hr i c
  · rintro a b a' b' ⟨i, h1, h2⟩ ⟨j, h3, h4⟩; rw [h1, h2, h3, h4]; exact hi i j
  · rintro a b ⟨i, h1, h2⟩; rw [h1, h2]; exact hs i
  · rintro a b ⟨i, h1, h2⟩ c d _; rw [h1, h2]; exact ltNQ h h' (hq i) (hq' i) c d
  · rintro a b ⟨i, h1, h2⟩
    rw [h1, h2]
    exact ⟨Or.inr ⟨i+1, (Function.iterate_succ_apply' _ _ _).symm,
      (Function.iterate_succ_apply' _ _ _).symm⟩, Or.inl (ht i),
      fun k => (hk i k).imp id fun hh => ⟨i, hh⟩⟩

theorem chain_lt {α : Type} (R : α → α → Prop) (irr : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z) (t : ℕ → α) (ht : ∀ i, R (t i) (t (i+1))) (i j : ℕ) :
    (R (t i) (t j) ↔ i < j) ∧ (t i = t j ↔ i = j) := by
  have up : ∀ i j, i < j → R (t i) (t j) := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h1 | h1
      · exact tr _ _ _ (ih h1) (ht j)
      · rw [h1]; exact ht j
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact ⟨iff_of_true (up _ _ h1) h1, iff_of_false (fun e => irr _ (e ▸ up _ _ h1)) h1.ne⟩
  · rw [h1]; exact ⟨iff_of_false (irr _) (lt_irrefl _), iff_of_true rfl rfl⟩
  · exact ⟨iff_of_false (fun hh => irr _ (tr _ _ _ hh (up _ _ h1))) (by omega),
      iff_of_false (fun e => irr _ (e ▸ up _ _ h1)) (by omega)⟩

theorem extQ (h : M.Ax P s0) (h' : M'.Ax P s0) (hs' : M'.Sat) {E : X → X' → Prop}
    (hE : PI M M' E) (x : X) (hx : M.isQ x) : PExt M M' E x := by
  by_cases hd : ∃ x', E x x'
  · exact ⟨E, hE, fun _ _ h => h, hd⟩
  have hd' : ∀ x', ¬ E x x' := fun x' hh => hd ⟨x', hh⟩
  obtain ⟨a, ha⟩ := enum (S := {y' | ∃ y, E y y' ∧ M.lt y x}) ((hE.cnt.image Prod.snd).mono (by
    rintro y' ⟨y, hy, -⟩; exact ⟨(y, y'), hy, rfl⟩))
  obtain ⟨b, hb⟩ := enum (S := {y' | ∃ y, E y y' ∧ M.lt x y}) ((hE.cnt.image Prod.snd).mono (by
    rintro y' ⟨y, hy, -⟩; exact ⟨(y, y'), hy, rfl⟩))
  obtain ⟨x', H⟩ := hs'.satQ a b (finQ h' a b
    (fun i y hy => by
      obtain ⟨z, e, l⟩ := (ha y).1 ⟨i, hy⟩; exact (hE.isQ _ _ e).1 (h.ltQ _ _ l).1)
    (fun i y hy => by
      obtain ⟨z, e, l⟩ := (hb y).1 ⟨i, hy⟩; exact (hE.isQ _ _ e).1 (h.ltQ _ _ l).2)
    (fun i j y z hy hz => by
      obtain ⟨y1, e1, l1⟩ := (ha y).1 ⟨i, hy⟩
      obtain ⟨z1, e2, l2⟩ := (hb z).1 ⟨j, hz⟩
      exact (hE.lt _ _ _ _ e1 e2).1 (h.trans _ _ _ l1 l2)))
  have hxQ : M'.isQ x' := (H 0).1
  have lo : ∀ y y', E y y' → M.lt y x → M'.lt y' x' := fun y y' e l => by
    obtain ⟨i, hi⟩ := (ha y').2 ⟨y, e, l⟩; exact (H i).2.1 _ hi
  have hi : ∀ y y', E y y' → M.lt x y → M'.lt x' y' := fun y y' e l => by
    obtain ⟨i, hi⟩ := (hb y').2 ⟨y, e, l⟩; exact (H i).2.2 _ hi
  have hne : ∀ y y', E y y' → x ≠ y := fun y y' e e1 => hd' y' (by rw [e1]; exact e)
  have c1 : ∀ y y', E y y' → (M.lt x y ↔ M'.lt x' y') := fun y y' e => ⟨hi y y' e, fun l => by
    rcases h.tri x y hx ((hE.isQ _ _ e).2 (h'.ltQ _ _ l).2) with l1 | l1 | l1
    · exact l1
    · exact absurd l1 (hne _ _ e)
    · exact absurd (h'.trans _ _ _ l (lo _ _ e l1)) (h'.irr _)⟩
  have c2 : ∀ y y', E y y' → (M.lt y x ↔ M'.lt y' x') := fun y y' e => ⟨lo y y' e, fun l => by
    rcases h.tri x y hx ((hE.isQ _ _ e).2 (h'.ltQ _ _ l).1) with l1 | l1 | l1
    · exact absurd (h'.trans _ _ _ l (hi _ _ e l1)) (h'.irr _)
    · exact absurd l1 (hne _ _ e)
    · exact l1⟩
  refine ⟨_, hE.add (fun a b => a = x ∧ b = x') (cnt1 x x') ?_ ?_ (inj1 x x') ?_ ?_ ?_,
    fun a b hab => Or.inl hab, x', Or.inr ⟨rfl, rfl⟩⟩
  · intro a b hab c; rw [hab.1]; exact hd' c
  · intro a b hab c hc
    rw [hab.2] at hc
    rcases h.tri x c hx ((hE.isQ _ _ hc).2 hxQ) with l1 | l1 | l1
    · exact h'.irr _ (hi _ _ hc l1)
    · exact hne _ _ hc l1
    · exact h'.irr _ (lo _ _ hc l1)
  · intro a b hab; rw [hab.1, hab.2]; exact sortQ h h' hx hxQ
  · intro a b hab c d hcd
    rw [hab.1, hab.2]
    rcases hcd with hcd | hcd
    · exact ⟨c1 _ _ hcd, c2 _ _ hcd⟩
    · rw [hcd.1, hcd.2]
      exact ⟨iff_of_false (h.irr _) (h'.irr _), iff_of_false (h.irr _) (h'.irr _)⟩
  · intro a b hab
    rw [hab.1, hab.2]
    exact ⟨Or.inr ⟨h.parQ _ hx, h'.parQ _ hxQ⟩, Or.inr ⟨h.tmQ _ hx, h'.tmQ _ hxQ⟩,
      fun k => Or.inr ⟨h.ptrQ k _ hx, h'.ptrQ k _ hxQ⟩⟩

theorem PI.below {E : X → X' → Prop} (hE : PI M M' E) {w q : X} {w' q' : X'} (hw : E w w')
    (hq : E q q') (hb : M.below w q) : M'.below w' q' :=
  hb.imp (fun e => (hE.inj _ _ _ _ hw hE.bot).1 e)
    (fun l => (hE.lt _ _ _ _ (hE.tm _ _ hw) hq).1 l)

theorem extW1 (h : M.Ax P s0) (h' : M'.Ax P s0) {E : X → X' → Prop}
    (hE : PI M M' E) (x : X) (hx : M.isW x) (hp : ∃ w', E (M.par x) w')
    (ht : ∃ q', E (M.tm x) q') : PExt M M' E x := by
  by_cases hd : ∃ x', E x x'
  · exact ⟨E, hE, fun _ _ h => h, hd⟩
  have hd' : ∀ x', ¬ E x x' := fun x' hh => hd ⟨x', hh⟩
  have hb : x ≠ M.bot := fun e => hd' M'.bot (by rw [e]; exact hE.bot)
  obtain ⟨g, hg⟩ := h.labex x hx hb
  obtain ⟨w', hw⟩ := hp
  obtain ⟨q', hq⟩ := ht
  obtain ⟨tq, tb⟩ := h.tmW x hx hb
  obtain ⟨x', x1, x2, x3, x4, x5⟩ := h'.nodeex g w' q' ((hE.isW _ _ hw).1 (h.parW _ hx))
    ((hE.isQ _ _ hq).1 tq) (hE.below hw hq tb)
  refine hE.addOne h h' (fun hh => h.nQW _ hh hx) (fun hh => h'.nQW _ hh x1) hd' ?_
    (sortW h h' hx x1 fun g' => ⟨fun a => by rw [h.labuniq _ _ _ a hg]; exact x4,
      fun a => by rw [h'.labuniq _ _ _ a x4]; exact hg⟩)
    (by rw [x3]; exact hw) (by rw [x5]; exact hq)
    (fun k => Or.inr ⟨h.ptrW k _ hx, h'.ptrW k _ x1⟩)
  intro c hc
  have e1 : c = x := h.nodeuniq g c x ((hE.lab g _ _ hc).2 x4) hg
    ((hE.inj _ _ _ _ (hE.par _ _ hc) hw).2 x3) ((hE.inj _ _ _ _ (hE.tm _ _ hc) hq).2 x5)
  rw [e1] at hc
  exact hd' _ hc

theorem extWfin (h : M.Ax P s0) (h' : M'.Ax P s0) (n : ℕ) : ∀ (x : X) (E : X → X' → Prop),
    PI M M' E → M.isW x → (∀ i, ∃ q', E (M.tm (M.par^[i] x)) q') → (∃ w', E (M.par^[n] x) w') →
    PExt M M' E x := by
  induction n with
  | zero => intro x E hE _ _ hw; exact ⟨E, hE, fun _ _ h => h, hw⟩
  | succ n ih =>
    intro x E hE hx ht hw
    obtain ⟨E1, hE1, hm, hw'⟩ := ih (M.par x) E hE (h.parW _ hx) (fun i => ht (i+1)) hw
    obtain ⟨q', hq'⟩ := ht 0
    obtain ⟨E2, hE2, hm2, hx2⟩ := extW1 h h' hE1 x hx hw' ⟨q', hm _ _ hq'⟩
    exact ⟨E2, hE2, fun a b hab => hm2 _ _ (hm _ _ hab), hx2⟩

theorem not_ran {E : X → X' → Prop} {F : ℕ → X'}
    (hF : Prod.snd '' {p : X × X' | E p.1 p.2} = Set.range F) {par : X' → X'} {x' : X'}
    (H : ∀ i, ∀ j ≤ i, ∀ i' ≤ i, par^[i'] x' ≠ F j) (i : ℕ) (c : X) : ¬ E c (par^[i] x') := by
  intro hc
  have : par^[i] x' ∈ Prod.snd '' {p : X × X' | E p.1 p.2} := ⟨(c, _), hc, rfl⟩
  rw [hF] at this
  obtain ⟨j, hj⟩ := this
  exact H (max i j) j (le_max_right _ _) i (le_max_left _ _) hj.symm

theorem extW (h : M.Ax P s0) (h' : M'.Ax P s0) (hs' : M'.Sat) {E : X → X' → Prop}
    (hE : PI M M' E) (x : X) (hx : M.isW x) : PExt M M' E x := by
  have hW : ∀ i, M.isW (M.par^[i] x) := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact h.parW _ ih
  obtain ⟨E1, hE1, hm, ht⟩ := hE.addSeq (fun y => M.isQ y ∨ y = M.bot) (by
      rintro E hE y (hy | hy)
      · exact extQ h h' hs' hE y hy
      · exact ⟨E, hE, fun _ _ h => h, M'.bot, by rw [hy]; exact hE.bot⟩)
    (fun i : ℕ => M.tm (M.par^[i] x)) (fun i => by
      by_cases hb : M.par^[i] x = M.bot
      · right; rw [hb, h.tmbot]
      · left; exact (h.tmW _ (hW i) hb).1)
  suffices hh : PExt M M' E1 x by
    obtain ⟨E2, hE2, hm2, hx2⟩ := hh
    exact ⟨E2, hE2, fun a b hab => hm2 _ _ (hm _ _ hab), hx2⟩
  by_cases hn : ∃ n w', E1 (M.par^[n] x) w'
  · obtain ⟨n, hn⟩ := hn
    exact extWfin h h' n x E1 hE1 hx ht hn
  have hd : ∀ i c, ¬ E1 (M.par^[i] x) c := fun i c hh => hn ⟨i, c, hh⟩
  have hb : ∀ i, M.par^[i] x ≠ M.bot := fun i e => hd i M'.bot (by rw [e]; exact hE1.bot)
  choose g hg using fun i => h.labex _ (hW i) (hb i)
  choose q' hq' using ht
  have hlt : ∀ i, M.lt (M.tm (M.par^[i+1] x)) (M.tm (M.par^[i] x)) := fun i => by
    have := (h.tmW _ (hW i) (hb i)).2
    rw [← Function.iterate_succ_apply' M.par i x] at this
    exact this.resolve_left (hb (i+1))
  have hlt' : ∀ i, M'.lt (q' (i+1)) (q' i) := fun i =>
    (hE1.lt _ _ _ _ (hq' _) (hq' _)).1 (hlt i)
  obtain ⟨F, hF⟩ := (hE1.cnt.image Prod.snd).exists_eq_range
    ⟨_, (M.bot, M'.bot), hE1.bot, rfl⟩
  obtain ⟨x', H⟩ := hs'.satW g q' F (finW h' g q' F
    (fun i => (hE1.isQ _ _ (hq' i)).1 (h.tmW _ (hW i) (hb i)).1) hlt')
  have hW' : ∀ i, M'.isW (M'.par^[i] x') := fun i => (h'.labW _ _ (H i).1).1
  refine hE1.addChain h h' (fun i hh => h.nQW _ hh (hW i)) (fun i hh => h'.nQW _ hh (hW' i)) hd
    (not_ran hF fun i => (H i).2.2)
    (fun i => sortW h h' (hW i) (hW' i) fun g' =>
      ⟨fun a => by rw [h.labuniq _ _ _ a (hg i)]; exact (H i).1,
        fun a => by rw [h'.labuniq _ _ _ a (H i).1]; exact hg i⟩)
    (fun i j => ⟨fun e => ?_, fun e => ?_⟩)
    (fun i => by rw [(H i).2.1]; exact hq' i)
    (fun i k => Or.inr ⟨h.ptrW k _ (hW i), h'.ptrW k _ (hW' i)⟩)
  · rw [(chain_lt (fun a b => M.lt b a) h.irr (fun _ _ _ a b => h.trans _ _ _ b a)
      (fun i => M.tm (M.par^[i] x)) hlt i j).2.1 (congrArg M.tm e)]
  · rw [(chain_lt (fun a b => M'.lt b a) h'.irr (fun _ _ _ a b => h'.trans _ _ _ b a)
      q' hlt' i j).2.1 (by rw [← (H i).2.1, ← (H j).2.1, e])]

theorem PI.stepR {E : X → X' → Prop} (hE : PI M M' E) {s s' : S} {p p1 : K → X} {q : X}
    {p' p1' : K → X'} {q' : X'} (hst : M.StepR P s p q s' p1) (hp : ∀ k, E (p k) (p' k))
    (hq : E q q') (hp1 : ∀ k, E (p1 k) (p1' k)) : M'.StepR P s p' q' s' p1' := by
  unfold Sig.StepR at hst ⊢
  cases hP : P s with
  | push k g s1 =>
    simp only [hP] at hst ⊢
    obtain ⟨a, ⟨b1, b2, b3, b4, b5⟩, c⟩ := hst
    exact ⟨a, ⟨(hE.isW _ _ (hp1 k)).1 b1, fun e => b2 ((hE.inj _ _ _ _ (hp1 k) hE.bot).2 e),
      (hE.inj _ _ _ _ (hE.par _ _ (hp1 k)) (hp k)).1 b3, (hE.lab g _ _ (hp1 k)).1 b4,
      (hE.inj _ _ _ _ (hE.tm _ _ (hp1 k)) hq).1 b5⟩,
      fun j hj => (hE.inj _ _ _ _ (hp1 j) (hp j)).1 (c j hj)⟩
  | pop k f =>
    simp only [hP] at hst ⊢
    obtain ⟨h1, h2, h3⟩ := hst
    exact ⟨h1.imp (fun ⟨a, b⟩ => ⟨(hE.inj _ _ _ _ (hp k) hE.bot).1 a, b⟩)
      (fun ⟨g, a, b⟩ => ⟨g, (hE.lab g _ _ (hp k)).1 a, b⟩),
      (hE.inj _ _ _ _ (hp1 k) (hE.par _ _ (hp k))).1 h2,
      fun j hj => (hE.inj _ _ _ _ (hp1 j) (hp j)).1 (h3 j hj)⟩
  | fork a b =>
    simp only [hP] at hst ⊢
    exact ⟨hst.1, fun j => (hE.inj _ _ _ _ (hp1 j) (hp j)).1 (hst.2 j)⟩

theorem extC1 (h : M.Ax P s0) (h' : M'.Ax P s0) {E : X → X' → Prop}
    (hE : PI M M' E) (x : X) (hx : M.isC x) (hp : ∃ w', E (M.par x) w')
    (ht : ∃ q', E (M.tm x) q') (hk : ∀ k, ∃ p', E (M.ptr k x) p') : PExt M M' E x := by
  by_cases hd : ∃ x', E x x'
  · exact ⟨E, hE, fun _ _ h => h, hd⟩
  have hd' : ∀ x', ¬ E x x' := fun x' hh => hd ⟨x', hh⟩
  obtain ⟨s, hs⟩ := h.stex x hx
  obtain ⟨s', hs', hst⟩ := h.step _ _ hs
  obtain ⟨d', hw⟩ := hp
  obtain ⟨q', hq⟩ := ht
  choose p' hp' using hk
  obtain ⟨x', x1, x2, x3, x4⟩ := h'.confex s s' d' q' p' ((hE.st _ _ _ hw).1 hs')
    ((hE.lt _ _ _ _ hq (hE.tm _ _ hw)).1 (h.tmC _ hx))
    (fun k => ⟨(hE.isW _ _ (hp' k)).1 (h.ptrC k _ hx).1, hE.below (hp' k) hq (h.ptrC k _ hx).2⟩)
    (hE.stepR hst hp' hq fun k => hE.ptr k _ _ hw)
  have hx' := h'.stC _ _ x1
  refine hE.addOne h h' (fun hh => h.nQC _ hh hx) (fun hh => h'.nQC _ hh hx') hd' ?_
    (sortC h h' hx hx' fun g' => ⟨fun a => by rw [h.stuniq _ _ _ a hs]; exact x1,
      fun a => by rw [h'.stuniq _ _ _ a x1]; exact hs⟩)
    (by rw [x2]; exact hw) (by rw [x3]; exact hq)
    (fun k => Or.inl (by rw [x4]; exact hp' k))
  intro c hc
  have e1 : c = x := h.confuniq s c x ((hE.st s _ _ hc).2 x1) hs
    ((hE.inj _ _ _ _ (hE.par _ _ hc) hw).2 x2) ((hE.inj _ _ _ _ (hE.tm _ _ hc) hq).2 x3)
    (fun k => (hE.inj _ _ _ _ (hE.ptr k _ _ hc) (hp' k)).2 (x4 k))
  rw [e1] at hc
  exact hd' _ hc

theorem extCfin (h : M.Ax P s0) (h' : M'.Ax P s0) (n : ℕ) : ∀ (x : X) (E : X → X' → Prop),
    PI M M' E → M.isC x → (∀ i, ∃ q', E (M.tm (M.par^[i] x)) q') →
    (∀ i k, ∃ q', E (M.ptr k (M.par^[i] x)) q') → (∃ w', E (M.par^[n] x) w') →
    PExt M M' E x := by
  induction n with
  | zero => intro x E hE _ _ _ hw; exact ⟨E, hE, fun _ _ h => h, hw⟩
  | succ n ih =>
    intro x E hE hx ht hk hw
    obtain ⟨E1, hE1, hm, hw'⟩ := ih (M.par x) E hE (h.parC _ hx) (fun i => ht (i+1))
      (fun i => hk (i+1)) hw
    obtain ⟨q', hq'⟩ := ht 0
    obtain ⟨E2, hE2, hm2, hx2⟩ := extC1 h h' hE1 x hx hw' ⟨q', hm _ _ hq'⟩
      (fun k => (hk 0 k).imp fun _ hh => hm _ _ hh)
    exact ⟨E2, hE2, fun a b hab => hm2 _ _ (hm _ _ hab), hx2⟩

theorem extC [_root_.Countable K] (h : M.Ax P s0) (h' : M'.Ax P s0) (hs' : M'.Sat)
    {E : X → X' → Prop} (hE : PI M M' E) (x : X) (hx : M.isC x) : PExt M M' E x := by
  have hW : ∀ i, M.isC (M.par^[i] x) := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact h.parC _ ih
  obtain ⟨E1, hE1, hm, htk⟩ := hE.addSeq (fun y => M.isQ y ∨ M.isW y) (by
      rintro E hE y (hy | hy)
      · exact extQ h h' hs' hE y hy
      · exact extW h h' hs' hE y hy)
    (fun i : ℕ × Option K => match i.2 with
      | none => M.tm (M.par^[i.1] x)
      | some k => M.ptr k (M.par^[i.1] x)) (by
      rintro ⟨i, _ | k⟩
      · exact Or.inl (h.ltQ _ _ (h.tmC _ (hW i))).1
      · exact Or.inr (h.ptrC k _ (hW i)).1)
  have ht : ∀ i, ∃ q', E1 (M.tm (M.par^[i] x)) q' := fun i => htk (i, none)
  have hk : ∀ i k, ∃ q', E1 (M.ptr k (M.par^[i] x)) q' := fun i k => htk (i, some k)
  suffices hh : PExt M M' E1 x by
    obtain ⟨E2, hE2, hm2, hx2⟩ := hh
    exact ⟨E2, hE2, fun a b hab => hm2 _ _ (hm _ _ hab), hx2⟩
  by_cases hn : ∃ n w', E1 (M.par^[n] x) w'
  · obtain ⟨n, hn⟩ := hn
    exact extCfin h h' n x E1 hE1 hx ht hk hn
  have hd : ∀ i c, ¬ E1 (M.par^[i] x) c := fun i c hh => hn ⟨i, c, hh⟩
  choose s hs using fun i => h.stex _ (hW i)
  choose q' hq' using ht
  choose p' hp' using hk
  have hlt : ∀ i, M.lt (M.tm (M.par^[i] x)) (M.tm (M.par^[i+1] x)) := fun i => by
    rw [Function.iterate_succ_apply']; exact h.tmC _ (hW i)
  have hlt' : ∀ i, M'.lt (q' i) (q' (i+1)) := fun i =>
    (hE1.lt _ _ _ _ (hq' _) (hq' _)).1 (hlt i)
  have hst : ∀ i, M'.StepR P (s i) (p' i) (q' i) (s (i+1)) (p' (i+1)) := fun i => by
    obtain ⟨s', a, b⟩ := h.step _ _ (hs i)
    rw [← Function.iterate_succ_apply' M.par i x] at a b
    rw [h.stuniq _ _ _ (hs (i+1)) a]
    exact hE1.stepR b (hp' i) (hq' i) (hp' (i+1))
  obtain ⟨F, hF⟩ := (hE1.cnt.image Prod.snd).exists_eq_range
    ⟨_, (M.bot, M'.bot), hE1.bot, rfl⟩
  obtain ⟨x', H⟩ := hs'.satC s p' q' F (finC h' s p' q' F
    (fun i => (hE1.isQ _ _ (hq' i)).1 (h.ltQ _ _ (h.tmC _ (hW i))).1) hlt'
    (fun i k => ⟨(hE1.isW _ _ (hp' i k)).1 (h.ptrC k _ (hW i)).1,
      hE1.below (hp' i k) (hq' i) (h.ptrC k _ (hW i)).2⟩) hst)
  have hW' : ∀ i, M'.isC (M'.par^[i] x') := fun i => h'.stC _ _ (H i).1
  refine hE1.addChain h h' (fun i hh => h.nQC _ hh (hW i)) (fun i hh => h'.nQC _ hh (hW' i)) hd
    (not_ran hF fun i => (H i).2.2.2)
    (fun i => sortC h h' (hW i) (hW' i) fun g' =>
      ⟨fun a => by rw [h.stuniq _ _ _ a (hs i)]; exact (H i).1,
        fun a => by rw [h'.stuniq _ _ _ a (H i).1]; exact hs i⟩)
    (fun i j => ⟨fun e => ?_, fun e => ?_⟩)
    (fun i => by rw [(H i).2.1]; exact hq' i)
    (fun i k => Or.inl (by rw [(H i).2.2.1 k]; exact hp' i k))
  · rw [(chain_lt M.lt h.irr h.trans (fun i => M.tm (M.par^[i] x)) hlt i j).2.1
      (congrArg M.tm e)]
  · rw [(chain_lt M'.lt h'.irr h'.trans q' hlt' i j).2.1 (by rw [← (H i).2.1, ← (H j).2.1, e])]

/-- nodes built in the same way from the clocks of the two true runs -/
inductive Nd (M : Sig S K G X) (M' : Sig S K G X') : X → X' → Prop
  | bot : Nd M M' M.bot M'.bot
  | push (n : ℕ) (g : G) (v : X) (v' : X') : Nd M M' (M.par v) (M'.par v') → M.lab g v →
      M'.lab g v' → M.tm v = M.tm (M.par^[n] M.org) → M'.tm v' = M'.tm (M'.par^[n] M'.org) →
      Nd M M' v v'

theorem orbC (h : M.Ax P s0) (n : ℕ) : M.isC (M.par^[n] M.org) := by
  induction n with
  | zero => exact h.orgC
  | succ i ih => rw [Function.iterate_succ_apply']; exact h.parC _ ih

theorem clk (h : M.Ax P s0) (i j : ℕ) :
    (M.lt (M.tm (M.par^[i] M.org)) (M.tm (M.par^[j] M.org)) ↔ i < j) ∧
      (M.tm (M.par^[i] M.org) = M.tm (M.par^[j] M.org) ↔ i = j) :=
  chain_lt M.lt h.irr h.trans (fun i => M.tm (M.par^[i] M.org)) (fun i => by
    simp only [Function.iterate_succ_apply']; exact h.tmC _ (orbC h i)) i j

theorem Nd.inj (h : M.Ax P s0) (h' : M'.Ax P s0) {v : X} {v' : X'} (hv : Nd M M' v v') :
    ∀ (u : X) (u' : X'), Nd M M' u u' → (v = u ↔ v' = u') := by
  induction hv with
  | bot =>
    intro u u' hu
    cases hu with
    | bot => exact iff_of_true rfl rfl
    | push n g _ _ h1 h2 h3 h4 h5 =>
      exact iff_of_false (fun e => (h.labW _ _ h2).2 e.symm) (fun e => (h'.labW _ _ h3).2 e.symm)
  | push n g v v' h1 h2 h3 h4 h5 ih =>
    intro u u' hu
    cases hu with
    | bot => exact iff_of_false (h.labW _ _ h2).2 (h'.labW _ _ h3).2
    | push m g2 _ _ k1 k2 k3 k4 k5 =>
      constructor
      · intro e
        have eg : g = g2 := h.labuniq _ _ _ h2 (by rw [e]; exact k2)
        have en : n = m := (clk h n m).2.1 (by rw [← h4, ← k4, e])
        exact h'.nodeuniq g _ _ h3 (by rw [eg]; exact k3) ((ih _ _ k1).1 (by rw [e]))
          (by rw [h5, k5, en])
      · intro e
        have eg : g = g2 := h'.labuniq _ _ _ h3 (by rw [e]; exact k3)
        have en : n = m := (clk h' n m).2.1 (by rw [← h5, ← k5, e])
        exact h.nodeuniq g _ _ h2 (by rw [eg]; exact k2) ((ih _ _ k1).2 (by rw [e]))
          (by rw [h4, k4, en])

theorem Nd.sort (h : M.Ax P s0) (h' : M'.Ax P s0) {v : X} {v' : X'} (hv : Nd M M' v v') :
    M.isW v ∧ M'.isW v' ∧ ∀ g, M.lab g v ↔ M'.lab g v' := by
  cases hv with
  | bot =>
    exact ⟨h.botW, h'.botW, fun g => iff_of_false (fun a => (h.labW _ _ a).2 rfl)
      (fun a => (h'.labW _ _ a).2 rfl)⟩
  | push n g _ _ h1 h2 h3 h4 h5 =>
    exact ⟨(h.labW _ _ h2).1, (h'.labW _ _ h3).1, fun g' =>
      ⟨fun a => by rw [h.labuniq _ _ _ a h2]; exact h3,
        fun a => by rw [h'.labuniq _ _ _ a h3]; exact h2⟩⟩

theorem Nd.parent (h : M.Ax P s0) (h' : M'.Ax P s0) {v : X} {v' : X'} (hv : Nd M M' v v') :
    Nd M M' (M.par v) (M'.par v') := by
  cases hv with
  | bot => rw [h.parbot, h'.parbot]; exact Nd.bot
  | push n g _ _ h1 h2 h3 h4 h5 => exact h1

theorem Nd.time (h : M.Ax P s0) (h' : M'.Ax P s0) {v : X} {v' : X'} (hv : Nd M M' v v') :
    (∃ n, M.tm v = M.tm (M.par^[n] M.org) ∧ M'.tm v' = M'.tm (M'.par^[n] M'.org)) ∨
      (M.tm v = M.bot ∧ M'.tm v' = M'.bot) := by
  cases hv with
  | bot => exact Or.inr ⟨h.tmbot, h'.tmbot⟩
  | push n g _ _ h1 h2 h3 h4 h5 => exact Or.inl ⟨n, h4, h5⟩

theorem nd_ptr (h : M.Ax P s0) (h' : M'.Ax P s0) {r : ℕ → Cfg S K G} (hr : M.Reads r)
    (hr' : M'.Reads r) (n : ℕ) :
    ∀ k, Nd M M' (M.ptr k (M.par^[n] M.org)) (M'.ptr k (M'.par^[n] M'.org)) := by
  induction n with
  | zero =>
    intro k
    show Nd M M' (M.ptr k M.org) (M'.ptr k M'.org)
    rw [h.orgptr, h'.orgptr]; exact Nd.bot
  | succ n ih =>
    intro k
    obtain ⟨s1, -, a⟩ := h.step _ _ (hr n).1
    obtain ⟨s2, -, a'⟩ := h'.step _ _ (hr' n).1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold Sig.StepR at a a'
    cases hP : P (r n).1 with
    | push j g s =>
      simp only [hP] at a a'
      obtain ⟨-, ⟨-, -, b3, b4, b5⟩, c⟩ := a
      obtain ⟨-, ⟨-, -, b3', b4', b5'⟩, c'⟩ := a'
      by_cases hk : k = j
      · subst hk
        exact Nd.push n g _ _ (by rw [b3, b3']; exact ih k) b4 b4' b5 b5'
      · rw [c k hk, c' k hk]; exact ih k
    | pop j f =>
      simp only [hP] at a a'
      obtain ⟨-, b, c⟩ := a
      obtain ⟨-, b', c'⟩ := a'
      by_cases hk : k = j
      · subst hk
        rw [b, b']; exact (ih k).parent h h'
      · rw [c k hk, c' k hk]; exact ih k
    | fork s t =>
      simp only [hP] at a a'
      rw [a.2 k, a'.2 k]; exact ih k

theorem ne_sorts (h : M.Ax P s0) {a b : X}
    (hh : (M.isQ a ∧ M.isW b) ∨ (M.isQ a ∧ M.isC b) ∨ (M.isW a ∧ M.isC b)) : a ≠ b ∧ b ≠ a := by
  have : a ≠ b := by
    intro e
    rw [e] at hh
    rcases hh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact h.nQW _ a b
    · exact h.nQC _ a b
    · exact h.nWC _ a b
  exact ⟨this, this.symm⟩

theorem start [_root_.Countable K] (h : M.Ax P s0) (h' : M'.Ax P s0) {r : ℕ → Cfg S K G}
    (hr : M.Reads r) (hr' : M'.Reads r) : ∃ E, PI M M' E := by
  let T : X → X' → Prop := fun a b =>
    ∃ n, a = M.tm (M.par^[n] M.org) ∧ b = M'.tm (M'.par^[n] M'.org)
  let C : X → X' → Prop := fun a b => ∃ n, a = M.par^[n] M.org ∧ b = M'.par^[n] M'.org
  let W : X → X' → Prop := fun a b => (a = M.bot ∧ b = M'.bot) ∨
    ∃ i : ℕ × K × ℕ, a = M.par^[i.1] (M.ptr i.2.1 (M.par^[i.2.2] M.org)) ∧
      b = M'.par^[i.1] (M'.ptr i.2.1 (M'.par^[i.2.2] M'.org))
  have hW : ∀ a b, W a b → Nd M M' a b := by
    rintro a b (⟨e1, e2⟩ | ⟨⟨i, k, n⟩, e1, e2⟩)
    · rw [e1, e2]; exact Nd.bot
    · rw [e1, e2]
      clear e1 e2
      induction i with
      | zero => exact nd_ptr h h' hr hr' n k
      | succ i ih =>
        simp only [Function.iterate_succ_apply'] at ih ⊢
        exact ih.parent h h'
  have hWs : ∀ a b, W a b → M.isW a ∧ M'.isW b := fun a b hab =>
    ⟨((hW _ _ hab).sort h h').1, ((hW _ _ hab).sort h h').2.1⟩
  have hTs : ∀ a b, T a b → M.isQ a ∧ M'.isQ b := by
    rintro a b ⟨n, e1, e2⟩
    rw [e1, e2]
    exact ⟨(h.ltQ _ _ (h.tmC _ (orbC h n))).1, (h'.ltQ _ _ (h'.tmC _ (orbC h' n))).1⟩
  have hCs : ∀ a b, C a b → M.isC a ∧ M'.isC b := by
    rintro a b ⟨n, e1, e2⟩
    rw [e1, e2]
    exact ⟨orbC h n, orbC h' n⟩
  have hsort : ∀ a b, (T a b ∨ C a b ∨ W a b) → SortEq M M' a b := by
    rintro a b (hx | hx | hx)
    · exact sortQ h h' (hTs _ _ hx).1 (hTs _ _ hx).2
    · refine sortC h h' (hCs _ _ hx).1 (hCs _ _ hx).2 fun s => ?_
      obtain ⟨n, e1, e2⟩ := hx
      rw [e1, e2]
      exact ⟨fun a => by rw [h.stuniq _ _ _ a (hr n).1]; exact (hr' n).1,
        fun a => by rw [h'.stuniq _ _ _ a (hr' n).1]; exact (hr n).1⟩
    · exact sortW h h' (hWs _ _ hx).1 (hWs _ _ hx).2 ((hW _ _ hx).sort h h').2.2
  refine ⟨fun a b => T a b ∨ C a b ∨ W a b, ?_⟩
  exact {
    cnt := by
      refine ((Set.countable_range fun n : ℕ =>
        (M.tm (M.par^[n] M.org), M'.tm (M'.par^[n] M'.org))).union
        ((Set.countable_range fun n : ℕ => (M.par^[n] M.org, M'.par^[n] M'.org)).union
        ((Set.countable_singleton (M.bot, M'.bot)).union
        (Set.countable_range fun i : ℕ × K × ℕ =>
          (M.par^[i.1] (M.ptr i.2.1 (M.par^[i.2.2] M.org)),
            M'.par^[i.1] (M'.ptr i.2.1 (M'.par^[i.2.2] M'.org))))))).mono ?_
      rintro ⟨a, b⟩ (⟨n, e1, e2⟩ | ⟨n, e1, e2⟩ | ⟨e1, e2⟩ | ⟨n, e1, e2⟩)
      · exact Or.inl ⟨n, Prod.ext e1.symm e2.symm⟩
      · exact Or.inr (Or.inl ⟨n, Prod.ext e1.symm e2.symm⟩)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext e1 e2)))
      · exact Or.inr (Or.inr (Or.inr ⟨n, Prod.ext e1.symm e2.symm⟩))
    inj := by
      rintro x x' y y' (hx | hx | hx) (hy | hy | hy)
      · obtain ⟨n, e1, e2⟩ := hx
        obtain ⟨m, e3, e4⟩ := hy
        rw [e1, e2, e3, e4, (clk h n m).2, (clk h' n m).2]
      · exact iff_of_false (ne_sorts h (Or.inr (Or.inl ⟨(hTs _ _ hx).1, (hCs _ _ hy).1⟩))).1
          (ne_sorts h' (Or.inr (Or.inl ⟨(hTs _ _ hx).2, (hCs _ _ hy).2⟩))).1
      · exact iff_of_false (ne_sorts h (Or.inl ⟨(hTs _ _ hx).1, (hWs _ _ hy).1⟩)).1
          (ne_sorts h' (Or.inl ⟨(hTs _ _ hx).2, (hWs _ _ hy).2⟩)).1
      · exact iff_of_false (ne_sorts h (Or.inr (Or.inl ⟨(hTs _ _ hy).1, (hCs _ _ hx).1⟩))).2
          (ne_sorts h' (Or.inr (Or.inl ⟨(hTs _ _ hy).2, (hCs _ _ hx).2⟩))).2
      · obtain ⟨n, e1, e2⟩ := hx
        obtain ⟨m, e3, e4⟩ := hy
        rw [e1, e2, e3, e4]
        exact ⟨fun e => by rw [(clk h n m).2.1 (congrArg M.tm e)],
          fun e => by rw [(clk h' n m).2.1 (congrArg M'.tm e)]⟩
      · exact iff_of_false (ne_sorts h (Or.inr (Or.inr ⟨(hWs _ _ hy).1, (hCs _ _ hx).1⟩))).2
          (ne_sorts h' (Or.inr (Or.inr ⟨(hWs _ _ hy).2, (hCs _ _ hx).2⟩))).2
      · exact iff_of_false (ne_sorts h (Or.inl ⟨(hTs _ _ hy).1, (hWs _ _ hx).1⟩)).2
          (ne_sorts h' (Or.inl ⟨(hTs _ _ hy).2, (hWs _ _ hx).2⟩)).2
      · exact iff_of_false (ne_sorts h (Or.inr (Or.inr ⟨(hWs _ _ hx).1, (hCs _ _ hy).1⟩))).1
          (ne_sorts h' (Or.inr (Or.inr ⟨(hWs _ _ hx).2, (hCs _ _ hy).2⟩))).1
      · exact (hW _ _ hx).inj h h' _ _ (hW _ _ hy)
    lt := by
      have nq : ∀ a b, (C a b ∨ W a b) → ¬ M.isQ a ∧ ¬ M'.isQ b := by
        rintro a b (hx | hx)
        · exact ⟨fun hh => h.nQC _ hh (hCs _ _ hx).1, fun hh => h'.nQC _ hh (hCs _ _ hx).2⟩
        · exact ⟨fun hh => h.nQW _ hh (hWs _ _ hx).1, fun hh => h'.nQW _ hh (hWs _ _ hx).2⟩
      rintro x x' y y' (hx | hx) hy
      · rcases hy with hy | hy
        · obtain ⟨n, e1, e2⟩ := hx
          obtain ⟨m, e3, e4⟩ := hy
          rw [e1, e2, e3, e4, (clk h n m).1, (clk h' n m).1]
        · exact (ltNQ h h' (nq _ _ hy).1 (nq _ _ hy).2 _ _).2
      · exact (ltNQ h h' (nq _ _ hx).1 (nq _ _ hx).2 _ _).1
    isQ := fun a b hx => (hsort a b hx).1
    isW := fun a b hx => (hsort a b hx).2.1
    isC := fun a b hx => (hsort a b hx).2.2.1
    lab := fun g a b hx => (hsort a b hx).2.2.2.1 g
    st := fun s a b hx => (hsort a b hx).2.2.2.2 s
    par := by
      rintro x x' (hx | hx | hx)
      · rw [h.parQ _ (hTs _ _ hx).1, h'.parQ _ (hTs _ _ hx).2]; exact Or.inl hx
      · obtain ⟨n, e1, e2⟩ := hx
        exact Or.inr (Or.inl ⟨n+1, by rw [e1, Function.iterate_succ_apply'],
          by rw [e2, Function.iterate_succ_apply']⟩)
      · refine Or.inr (Or.inr ?_)
        rcases hx with ⟨e1, e2⟩ | ⟨⟨i, k, n⟩, e1, e2⟩
        · rw [e1, e2, h.parbot, h'.parbot]; exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr ⟨(i+1, k, n), ?_, ?_⟩
          · simp only [Function.iterate_succ_apply']; rw [e1]
          · simp only [Function.iterate_succ_apply']; rw [e2]
    tm := by
      rintro x x' (hx | hx | hx)
      · rw [h.tmQ _ (hTs _ _ hx).1, h'.tmQ _ (hTs _ _ hx).2]; exact Or.inl hx
      · obtain ⟨n, e1, e2⟩ := hx
        exact Or.inl ⟨n, by rw [e1], by rw [e2]⟩
      · rcases (hW _ _ hx).time h h' with ⟨n, e⟩ | e
        · exact Or.inl ⟨n, e⟩
        · exact Or.inr (Or.inr (Or.inl e))
    ptr := by
      rintro k x x' (hx | hx | hx)
      · rw [h.ptrQ k _ (hTs _ _ hx).1, h'.ptrQ k _ (hTs _ _ hx).2]; exact Or.inl hx
      · obtain ⟨n, e1, e2⟩ := hx
        exact Or.inr (Or.inr (Or.inr ⟨(0, k, n), by rw [e1]; rfl, by rw [e2]; rfl⟩))
      · rw [h.ptrW k _ (hWs _ _ hx).1, h'.ptrW k _ (hWs _ _ hx).2]; exact Or.inr (Or.inr hx)
    bot := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    org := Or.inr (Or.inl ⟨0, rfl, rfl⟩) }

theorem ext_all [_root_.Countable K] (h : M.Ax P s0) (h' : M'.Ax P s0) (hs' : M'.Sat)
    {E : X → X' → Prop} (hE : PI M M' E) (x : X) : PExt M M' E x := by
  rcases h.sort x with hx | hx | hx
  · exact extQ h h' hs' hE x hx
  · exact extW h h' hs' hE x hx
  · exact extC h h' hs' hE x hx

theorem bf [_root_.Countable K] (h : M.Ax P s0) (h' : M'.Ax P s0) (hs : M.Sat) (hs' : M'.Sat)
    {r : ℕ → Cfg S K G} (hr : M.Reads r) (hr' : M'.Reads r) : BF M.Rel M'.Rel := by
  refine ⟨{E | PI M M' E}, start h h' hr hr', fun E hE => ⟨fun x x' y y' hx hy =>
    ⟨PI.inj hE _ _ _ _ hx hy, PI.rel hE hx hy⟩, fun x => ext_all h h' hs' hE x, fun x' => ?_⟩⟩
  obtain ⟨E', hE', hm, x, hx⟩ := ext_all h' h hs (PI.flip hE) x'
  exact ⟨fun a b => E' b a, hE'.flip, fun a b hab => hm _ _ hab, x, hx⟩

end bf

/-! ### Part D: a model containing a given run -/

def Blw (l : List (G × ℚ)) (q : ℚ) : Prop := ∀ b ∈ l.head?, b.2 < q

def Good : List (G × ℚ) → Prop
  | [] => True
  | a :: l => Blw l a.2 ∧ Good l

theorem Good.tl {l : List (G × ℚ)} (h : Good l) : Good l.tail := by
  cases l with
  | nil => exact h
  | cons a l => exact h.2

theorem blw_nil (q : ℚ) : Blw ([] : List (G × ℚ)) q := by
  intro b hb; cases hb

theorem blw_cons (a : G × ℚ) (l : List (G × ℚ)) (q : ℚ) : Blw (a :: l) q ↔ a.2 < q :=
  ⟨fun h => h a rfl, fun h b hb => by cases hb; exact h⟩

theorem Blw.up {l : List (G × ℚ)} {q q' : ℚ} (h : Blw l q) (hq : q < q') : Blw l q' :=
  fun b hb => (h b hb).trans hq

theorem Blw.tl {l : List (G × ℚ)} {q : ℚ} (h : Blw l q) (hg : Good l) : Blw l.tail q := by
  cases l with
  | nil => exact h
  | cons a l => exact hg.1.up ((blw_cons _ _ _).1 h)

abbrev TC (S K G : Type) := S × (K → List (G × ℚ)) × ℚ

def StepT (P : S → Instr S K G) (c d : TC S K G) : Prop :=
  match P c.1 with
  | .push k g s1 => d.1 = s1 ∧ d.2.1 k = (g, c.2.2) :: c.2.1 k ∧ ∀ j, j ≠ k → d.2.1 j = c.2.1 j
  | .pop k f => d.1 = f ((c.2.1 k).head?.map Prod.fst) ∧ d.2.1 k = (c.2.1 k).tail ∧
      ∀ j, j ≠ k → d.2.1 j = c.2.1 j
  | .fork a b => (d.1 = a ∨ d.1 = b) ∧ ∀ j, d.2.1 j = c.2.1 j

def IsT (P : S → Instr S K G) (f : ℕ → TC S K G) : Prop :=
  ∀ n, (∀ k, Good ((f n).2.1 k) ∧ Blw ((f n).2.1 k) (f n).2.2) ∧ (f n).2.2 < (f (n+1)).2.2 ∧
    StepT P (f n) (f (n+1))

theorem stepT_lift [DecidableEq K] {P : S → Instr S K G} {c d : Cfg S K G} (hs : Step P c d)
    {L : K → List (G × ℚ)} {q q' : ℚ} (hq : q < q')
    (hL : ∀ k, (L k).map Prod.fst = c.2 k ∧ Good (L k) ∧ Blw (L k) q) :
    ∃ L' : K → List (G × ℚ), StepT P (c.1, L, q) (d.1, L', q') ∧
      ∀ k, (L' k).map Prod.fst = d.2 k ∧ Good (L' k) ∧ Blw (L' k) q' := by
  unfold Step at hs
  unfold StepT
  cases hP : P c.1 with
  | push k g s1 =>
    simp only [hP] at hs ⊢
    refine ⟨Function.update L k ((g, q) :: L k), ⟨by rw [hs], by rw [Function.update_self],
      fun j hj => by rw [Function.update_of_ne hj]⟩, fun j => ?_⟩
    rw [hs]
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact ⟨by rw [List.map_cons, (hL j).1], ⟨(hL j).2.2, (hL j).2.1⟩, (blw_cons _ _ _).2 hq⟩
    · simp only [Function.update_of_ne hj]
      exact ⟨(hL j).1, (hL j).2.1, (hL j).2.2.up hq⟩
  | pop k f =>
    simp only [hP] at hs ⊢
    refine ⟨Function.update L k (L k).tail, ⟨by rw [hs, ← (hL k).1, List.head?_map],
      by rw [Function.update_self], fun j hj => by rw [Function.update_of_ne hj]⟩, fun j => ?_⟩
    rw [hs]
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact ⟨by rw [← (hL j).1, List.map_tail], (hL j).2.1.tl, ((hL j).2.2.tl (hL j).2.1).up hq⟩
    · simp only [Function.update_of_ne hj]
      exact ⟨(hL j).1, (hL j).2.1, (hL j).2.2.up hq⟩
  | fork a b =>
    simp only [hP] at hs ⊢
    refine ⟨L, ⟨hs.imp (fun e => by rw [e]) (fun e => by rw [e]), fun _ => rfl⟩, fun j => ?_⟩
    have e : d.2 = c.2 := by rcases hs with e | e <;> rw [e]
    rw [e]
    exact ⟨(hL j).1, (hL j).2.1, (hL j).2.2.up hq⟩

theorem run_lift [DecidableEq K] {P : S → Instr S K G} (r : ℕ → Cfg S K G)
    (hr : ∀ n, Step P (r n) (r (n+1))) (L0 : K → List (G × ℚ)) (t : ℚ)
    (h0 : ∀ k, (L0 k).map Prod.fst = (r 0).2 k ∧ Good (L0 k) ∧ Blw (L0 k) t) :
    ∃ f : ℕ → TC S K G, f 0 = ((r 0).1, L0, t) ∧ IsT P f ∧
      ∀ n, (f n).1 = (r n).1 ∧ ∀ k, ((f n).2.1 k).map Prod.fst = (r n).2 k := by
  let Q : ℕ → (K → List (G × ℚ)) → Prop := fun n L =>
    ∀ k, (L k).map Prod.fst = (r n).2 k ∧ Good (L k) ∧ Blw (L k) (t + (n : ℚ))
  have hlt : ∀ n : ℕ, t + (n : ℚ) < t + ((n + 1 : ℕ) : ℚ) := fun n => by
    push_cast; linarith
  have stp : ∀ (n : ℕ) (L : {L // Q n L}), ∃ L' : {L // Q (n+1) L},
      StepT P ((r n).1, L.1, t + (n : ℚ)) ((r (n+1)).1, L'.1, t + ((n + 1 : ℕ) : ℚ)) := by
    intro n L
    obtain ⟨L', h1, h2⟩ := stepT_lift (hr n) (hlt n) L.2
    exact ⟨⟨L', h2⟩, h1⟩
  choose g hg using stp
  have e0 : t + ((0 : ℕ) : ℚ) = t := by simp
  let F : ∀ n, {L // Q n L} := fun n =>
    Nat.rec (motive := fun n => {L // Q n L}) ⟨L0, by intro k; rw [e0]; exact h0 k⟩
      (fun n L => g n L) n
  refine ⟨fun n => ((r n).1, (F n).1, t + (n : ℚ)), ?_, fun n => ⟨fun k => ((F n).2 k).2, hlt n,
    hg n (F n)⟩, fun n => ⟨rfl, fun k => ((F n).2 k).1⟩⟩
  show ((r 0).1, L0, t + ((0 : ℕ) : ℚ)) = _
  rw [e0]

theorem step_total [DecidableEq K] (P : S → Instr S K G) (c : Cfg S K G) : ∃ d, Step P c d := by
  unfold Step
  cases hP : P c.1 with
  | push k g s1 => exact ⟨_, rfl⟩
  | pop k f => exact ⟨_, rfl⟩
  | fork a b => exact ⟨_, Or.inl rfl⟩

inductive Pt (P : S → Instr S K G) : Type
  | q (t : ℚ) : Pt P
  | w (l : List (G × ℚ)) (hl : Good l) : Pt P
  | c (f : ℕ → TC S K G) (hf : IsT P f) : Pt P

theorem Pt.w_congr {P : S → Instr S K G} {l l' : List (G × ℚ)} {hl : Good l} {hl' : Good l'}
    (e : l = l') : (Pt.w l hl : Pt P) = Pt.w l' hl' := by subst e; rfl

theorem Pt.c_congr {P : S → Instr S K G} {f f' : ℕ → TC S K G} {hf : IsT P f} {hf' : IsT P f'}
    (e : f = f') : Pt.c f hf = Pt.c f' hf' := by subst e; rfl

def mdl (P : S → Instr S K G) (f0 : ℕ → TC S K G) (hf0 : IsT P f0) : Sig S K G (Pt P) where
  isQ := fun x => match x with
    | .q _ => True
    | _ => False
  isW := fun x => match x with
    | .w _ _ => True
    | _ => False
  isC := fun x => match x with
    | .c _ _ => True
    | _ => False
  lt := fun x y => match x, y with
    | .q a, .q b => a < b
    | _, _ => False
  bot := .w [] trivial
  org := .c f0 hf0
  par := fun x => match x with
    | .q t => .q t
    | .w l hl => .w l.tail hl.tl
    | .c f hf => .c (fun n => f (n+1)) (fun n => hf (n+1))
  tm := fun x => match x with
    | .q t => .q t
    | .w [] hl => .w [] hl
    | .w (a :: _) _ => .q a.2
    | .c f _ => .q (f 0).2.2
  ptr := fun k x => match x with
    | .q t => .q t
    | .w l hl => .w l hl
    | .c f hf => .w ((f 0).2.1 k) ((hf 0).1 k).1
  lab := fun g x => match x with
    | .w (a :: _) _ => a.1 = g
    | _ => False
  st := fun s x => match x with
    | .c f _ => (f 0).1 = s
    | _ => False

section model
variable {P : S → Instr S K G} {f0 : ℕ → TC S K G} {hf0 : IsT P f0}

theorem mdl_below (l : List (G × ℚ)) (hl : Good l) (t : ℚ) :
    (mdl P f0 hf0).below (.w l hl) (.q t) ↔ Blw l t := by
  cases l with
  | nil => exact iff_of_true (Or.inl rfl) (blw_nil t)
  | cons a l =>
    rw [blw_cons]
    constructor
    · rintro (e | e)
      · cases e
      · exact e
    · exact fun e => Or.inr e

theorem mdl_node (l l' : List (G × ℚ)) (hl : Good l) (hl' : Good l') (g : G) (t : ℚ) :
    ((mdl P f0 hf0).isW (.w l' hl') ∧ (Pt.w l' hl' : Pt P) ≠ (mdl P f0 hf0).bot ∧
      (mdl P f0 hf0).par (.w l' hl') = .w l hl ∧ (mdl P f0 hf0).lab g (.w l' hl') ∧
      (mdl P f0 hf0).tm (.w l' hl') = .q t) ↔ l' = (g, t) :: l := by
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩
    cases l' with
    | nil => exact absurd rfl h2
    | cons a l' =>
      have h3 : (Pt.w l' hl'.tl : Pt P) = .w l hl := h3
      have h4 : a.1 = g := h4
      have h5 : (Pt.q a.2 : Pt P) = .q t := h5
      injection h3 with h3
      injection h5 with h5
      rw [h3, ← h4, ← h5]
  · intro e
    subst e
    exact ⟨trivial, (by intro e; cases e), rfl, rfl, rfl⟩

theorem mdl_stepR (s s' : S) (L L' : K → List (G × ℚ)) (hL : ∀ k, Good (L k))
    (hL' : ∀ k, Good (L' k)) (t t' : ℚ) :
    (mdl P f0 hf0).StepR P s (fun k => .w (L k) (hL k)) (.q t) s' (fun k => .w (L' k) (hL' k)) ↔
      StepT P (s, L, t) (s', L', t') := by
  have ew : ∀ (l l' : List (G × ℚ)) (hl : Good l) (hl' : Good l'),
      ((Pt.w l hl : Pt P) = .w l' hl') ↔ l = l' := fun l l' hl hl' =>
    ⟨fun e => by injection e, fun e => Pt.w_congr e⟩
  unfold Sig.StepR StepT
  cases hP : P s with
  | push k g s1 =>
    simp only [hP]
    rw [mdl_node]
    simp only [ew]
  | pop k f =>
    simp only [hP]
    have e1 : (((Pt.w (L k) (hL k) : Pt P) = (mdl P f0 hf0).bot ∧ s' = f none) ∨
        ∃ g, (mdl P f0 hf0).lab g (.w (L k) (hL k)) ∧ s' = f (some g)) ↔
        s' = f ((L k).head?.map Prod.fst) := by
      generalize hL k = hl
      revert hl
      cases L k with
      | nil =>
        intro hl
        constructor
        · rintro (⟨-, e⟩ | ⟨g, e, -⟩)
          · exact e
          · exact e.elim
        · exact fun e => Or.inl ⟨rfl, e⟩
      | cons a l =>
        intro hl
        constructor
        · rintro (⟨e, -⟩ | ⟨g, e, e'⟩)
          · cases e
          · have e : a.1 = g := e
            rw [e', ← e]; rfl
        · exact fun e => Or.inr ⟨a.1, rfl, e⟩
    rw [e1]
    have e2 : (Pt.w (L' k) (hL' k) : Pt P) = (mdl P f0 hf0).par (.w (L k) (hL k)) ↔
        L' k = (L k).tail := ew _ _ _ (hL k).tl
    rw [e2]
    simp only [ew]
  | fork a b =>
    simp only [hP, ew]

def cns (c : TC S K G) (f : ℕ → TC S K G) : ℕ → TC S K G
  | 0 => c
  | n+1 => f n

theorem mdl_data {q : Pt P} {p : K → Pt P} (hq : (mdl P f0 hf0).isQ q)
    (hp : ∀ k, (mdl P f0 hf0).isW (p k) ∧ (mdl P f0 hf0).below (p k) q) :
    ∃ (t : ℚ) (L : K → List (G × ℚ)) (hL : ∀ k, Good (L k)), q = .q t ∧
      p = (fun k => .w (L k) (hL k)) ∧ ∀ k, Blw (L k) t := by
  obtain t | ⟨l, hl⟩ | ⟨f, hf⟩ := q
  · have : ∀ k, ∃ (l : List (G × ℚ)) (hl : Good l), p k = .w l hl := by
      intro k
      have := (hp k).1
      revert this
      cases p k with
      | q t => exact fun e => e.elim
      | w l hl => exact fun _ => ⟨l, hl, rfl⟩
      | c f hf => exact fun e => e.elim
    choose L hL e using this
    exact ⟨t, L, hL, rfl, funext e, fun k => (mdl_below _ (hL k) t).1 (e k ▸ (hp k).2)⟩
  · exact hq.elim
  · exact hq.elim

theorem mdl_ax [DecidableEq K] {s0 : S} (hs : (f0 0).1 = s0) (hb : ∀ k, (f0 0).2.1 k = []) :
    (mdl P f0 hf0).Ax P s0 where
  sort := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩)
    · exact Or.inl trivial
    · exact Or.inr (Or.inl trivial)
    · exact Or.inr (Or.inr trivial)
  nQW := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h h'; exacts [h', h, h]
  nQC := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h h'; exacts [h', h, h]
  nWC := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h h'; exacts [h, h', h]
  botW := trivial
  orgC := trivial
  parQ := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [rfl, h.elim, h.elim]
  tmQ := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [rfl, h.elim, h.elim]
  ptrQ := by rintro k (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [rfl, h.elim, h.elim]
  ptrW := by rintro k (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, rfl, h.elim]
  parbot := rfl
  tmbot := rfl
  labW := by
    rintro g (t | ⟨_ | ⟨a, l⟩, hl⟩ | ⟨f, hf⟩) h
    · exact h.elim
    · exact h.elim
    · exact ⟨trivial, by intro e; cases e⟩
    · exact h.elim
  labex := by
    rintro (t | ⟨_ | ⟨a, l⟩, hl⟩ | ⟨f, hf⟩) h h'
    · exact h.elim
    · exact absurd rfl h'
    · exact ⟨a.1, rfl⟩
    · exact h.elim
  labuniq := by
    rintro g g' (t | ⟨_ | ⟨a, l⟩, hl⟩ | ⟨f, hf⟩) h h'
    · exact h.elim
    · exact h.elim
    · exact Eq.trans (Eq.symm h) h'
    · exact h.elim
  stC := by rintro s (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, h.elim, trivial]
  stex := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, h.elim, ⟨_, rfl⟩]
  stuniq := by
    rintro s s' (t | ⟨l, hl⟩ | ⟨f, hf⟩) h h'
    exacts [h.elim, h.elim, Eq.trans (Eq.symm h) h']
  ltQ := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) h
    · exact ⟨trivial, trivial⟩
    all_goals exact False.elim h
  irr := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h
    · exact lt_irrefl t h
    · exact h
    · exact h
  trans := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) (t2 | ⟨l2, hl2⟩ | ⟨f2, hf2⟩) h h'
    · exact lt_trans (a := t) h h'
    all_goals first | exact False.elim h | exact False.elim h'
  tri := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) h h'
    · rcases lt_trichotomy t t' with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (by rw [e]))
      · exact Or.inr (Or.inr e)
    all_goals first | exact False.elim h | exact False.elim h'
  dense := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) h
    · obtain ⟨u, h1, h2⟩ := exists_between (show t < t' from h)
      exact ⟨.q u, h1, h2⟩
    all_goals exact False.elim h
  nomax := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h
    · obtain ⟨u, h1⟩ := exists_gt t
      exact ⟨.q u, h1⟩
    all_goals exact False.elim h
  nomin := by
    rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h
    · obtain ⟨u, h1⟩ := exists_lt t
      exact ⟨.q u, h1⟩
    all_goals exact False.elim h
  parW := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, trivial, h.elim]
  tmW := by
    rintro (t | ⟨_ | ⟨a, l⟩, hl⟩ | ⟨f, hf⟩) h h'
    · exact h.elim
    · exact absurd rfl h'
    · exact ⟨trivial, (mdl_below l hl.tl a.2).2 hl.1⟩
    · exact h.elim
  nodeex := by
    rintro g (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) h h' h2
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · have hg : Good ((g, t') :: l) := ⟨(mdl_below l hl t').1 h2, hl⟩
      exact ⟨.w ((g, t') :: l) hg, (mdl_node l _ hl hg g t').2 rfl⟩
    · exact h'.elim
    · exact h'.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
  nodeuniq := by
    rintro g (t | ⟨_ | ⟨⟨a, u⟩, l⟩, hl⟩ | ⟨f, hf⟩) (t' | ⟨_ | ⟨⟨a', u'⟩, l'⟩, hl'⟩ | ⟨f', hf'⟩) h h' h1 h2
    all_goals first | exact False.elim h | exact False.elim h' | skip
    have h : a = g := h
    have h' : a' = g := h'
    have h1 : (Pt.w l hl.tl : Pt P) = .w l' hl'.tl := h1
    have h2 : (Pt.q u : Pt P) = .q u' := h2
    injection h1 with h1
    injection h2 with h2
    exact Pt.w_congr (by rw [h, h', h1, h2])
  parC := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, h.elim, trivial]
  tmC := by rintro (t | ⟨l, hl⟩ | ⟨f, hf⟩) h; exacts [h.elim, h.elim, (hf 0).2.1]
  ptrC := by
    rintro k (t | ⟨l, hl⟩ | ⟨f, hf⟩) h
    exacts [h.elim, h.elim, ⟨trivial, (mdl_below _ _ _).2 ((hf 0).1 k).2⟩]
  step := by
    rintro s (t | ⟨l, hl⟩ | ⟨f, hf⟩) h
    · exact h.elim
    · exact h.elim
    · have h : (f 0).1 = s := h
      subst h
      exact ⟨(f 1).1, rfl, (mdl_stepR (f 0).1 (f 1).1 (f 0).2.1 (f 1).2.1
        (fun k => ((hf 0).1 k).1) (fun k => ((hf 1).1 k).1) (f 0).2.2 (f 1).2.2).2 (hf 0).2.2⟩
  confex := by
    rintro s s' (t | ⟨l, hl⟩ | ⟨f, hf⟩) q p h hq hp hst
    · exact h.elim
    · exact h.elim
    · have h : (f 0).1 = s' := h
      subst h
      obtain ⟨t, L, hL, e1, e2, e3⟩ := mdl_data (by
        revert hq
        cases q with
        | q t => exact fun _ => trivial
        | w l hl => exact fun e => e.elim
        | c f hf => exact fun e => e.elim) hp
      subst e1 e2
      have hT : IsT P (cns (s, L, t) f) := by
        intro n
        cases n with
        | zero =>
          exact ⟨fun k => ⟨hL k, e3 k⟩, hq, (mdl_stepR s (f 0).1 L (f 0).2.1 hL
            (fun k => ((hf 0).1 k).1) t (f 0).2.2).1 hst⟩
        | succ n => exact hf n
      exact ⟨.c _ hT, rfl, rfl, rfl, fun k => rfl⟩
  confuniq := by
    rintro s (t | ⟨l, hl⟩ | ⟨f, hf⟩) (t' | ⟨l', hl'⟩ | ⟨f', hf'⟩) h h' h1 h2 h3
    all_goals first | exact False.elim h | exact False.elim h' | skip
    have h : (f 0).1 = s := h
    have h' : (f' 0).1 = s := h'
    have h1 : Pt.c (fun n => f (n+1)) (fun n => hf (n+1)) =
      Pt.c (fun n => f' (n+1)) (fun n => hf' (n+1)) := h1
    have h2 : (Pt.q (f 0).2.2 : Pt P) = .q (f' 0).2.2 := h2
    have h3 : ∀ k, (Pt.w ((f 0).2.1 k) ((hf 0).1 k).1 : Pt P) =
      .w ((f' 0).2.1 k) ((hf' 0).1 k).1 := h3
    injection h1 with h1
    injection h2 with h2
    refine Pt.c_congr (funext fun n => ?_)
    cases n with
    | zero =>
      exact Prod.ext (h.trans h'.symm) (Prod.ext (funext fun k => by
        have := h3 k
        injection this) h2)
    | succ n => exact congrFun h1 n
  topex := by
    intro s q p hq hp
    obtain ⟨t, L, hL, e1, e2, e3⟩ := mdl_data hq hp
    subst e1 e2
    obtain ⟨r, r0, hr⟩ := exists_seq (Step P) (step_total P)
      ((s, fun k => (L k).map Prod.fst) : Cfg S K G)
    obtain ⟨f, h1, h2, -⟩ := run_lift r hr L t (fun k => ⟨by rw [r0], hL k, e3 k⟩)
    rw [r0] at h1
    refine ⟨.c f h2, ?_, ?_, fun k => ?_⟩
    · show (f 0).1 = s
      rw [h1]
    · show (Pt.q (f 0).2.2 : Pt P) = .q t
      rw [h1]
    · exact Pt.w_congr (by rw [h1])
  orgst := hs
  orgptr := fun k => Pt.w_congr (hb k)

theorem mdl_stk (l : List (G × ℚ)) (hl : Good l) :
    (mdl P f0 hf0).Stk (l.map Prod.fst) (.w l hl) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨rfl, ih hl.tl⟩

theorem mdl_iter (n : ℕ) : ∀ (f : ℕ → TC S K G) (hf : IsT P f),
    ∃ hf' : IsT P (fun m => f (m + n)), (mdl P f0 hf0).par^[n] (.c f hf) = .c _ hf' := by
  induction n with
  | zero => exact fun f hf => ⟨hf, rfl⟩
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun m => f (m+1)) (fun m => hf (m+1))
    exact ⟨h1, h2⟩

end model

theorem exists_model [DecidableEq K] {P : S → Instr S K G} {s0 : S} (r : ℕ → Cfg S K G)
    (hr : IsRun P s0 r) : ∃ (X : Type) (M : Sig S K G X), M.Ax P s0 ∧ M.Reads r := by
  obtain ⟨f, h1, h2, h3⟩ := run_lift r hr.2 (fun _ => []) 0
    (fun k => ⟨by rw [hr.1]; rfl, trivial, blw_nil 0⟩)
  refine ⟨Pt P, mdl P f h2, mdl_ax (by rw [h1, hr.1]) (fun k => by rw [h1]), fun n => ?_⟩
  obtain ⟨h4, h5⟩ := mdl_iter (f0 := f) (hf0 := h2) n f h2
  have h5 : (mdl P f h2).par^[n] (mdl P f h2).org = .c _ h4 := h5
  rw [h5]
  refine ⟨?_, fun k => ?_⟩
  · show (f (0 + n)).1 = _
    rw [Nat.zero_add]; exact (h3 n).1
  · have := mdl_stk (P := P) (f0 := f) (hf0 := h2) ((f (0 + n)).2.1 k) ((h4 0).1 k).1
    rw [show ((f (0 + n)).2.1 k).map Prod.fst = (r n).2 k by
      rw [Nat.zero_add]; exact (h3 n).2 k] at this
    exact this

end helper2
end CB



namespace CB

/-! ### Formulas over digraphs -/

/-- satisfaction in a digraph -/
def Rz {N β : Type} (R : N → N → Prop) (f : lang.Formula β) (v : β → N) : Prop :=
  @Formula.Realize lang N (ofRel R) β f v

/-- a property of a digraph and a valuation given by a formula -/
def Def (A : ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop) : Prop :=
  ∃ f : lang.Formula ℕ, ∀ N R v, Rz R f v ↔ A N R v

/-- put a finite tuple in front of a valuation -/
def app {K X : Type} {n : ℕ} (e : K ≃ Fin n) (p : K → X) (v : ℕ → X) : ℕ → X :=
  fun i => if h : i < n then p (e.symm ⟨i, h⟩) else v (i - n)

theorem app_hi {K X : Type} {n : ℕ} (e : K ≃ Fin n) (p : K → X) (v : ℕ → X) (i : ℕ) :
    app e p v (i + n) = v i := by simp [app]

theorem app_lo {K X : Type} {n : ℕ} (e : K ≃ Fin n) (p : K → X) (v : ℕ → X) (k : K) :
    app e p v (e k) = p k := by simp [app]

theorem app_eta {K X : Type} {n : ℕ} (e : K ≃ Fin n) (v : ℕ → X) :
    app e (fun k => v (e k)) (fun i => v (i + n)) = v := by
  funext i
  by_cases h : i < n
  · simp [app, h]
  · simp only [app, h, dif_neg, not_false_iff]
    congr 1
    omega

theorem app_comp {K X Y : Type} {n : ℕ} (e : K ≃ Fin n) (g : X → Y) (p : K → X) (v : ℕ → X) :
    app e (fun k => g (p k)) (fun i => g (v i)) = fun i => g (app e p v i) := by
  funext i
  by_cases h : i < n <;> simp [app, h]

namespace Def

theorem rel (a b : ℕ) : Def (fun _ R v => R (v a) (v b)) := by
  refine ⟨Relations.formula₂ (L := lang) (⟨rfl⟩ : PLift (2 = 2)) (Term.var a) (Term.var b), ?_⟩
  intro N R v
  let _ := ofRel R
  exact Formula.realize_rel₂

theorem eq (a b : ℕ) : Def (fun _ _ v => v a = v b) := by
  refine ⟨Term.equal (Term.var a) (Term.var b), ?_⟩
  intro N R v
  let _ := ofRel R
  exact Formula.realize_equal

variable {A B : ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop}

theorem not (hA : Def A) : Def (fun N R v => ¬ A N R v) := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨f.not, fun N R v => ?_⟩
  let _ := ofRel R
  exact Formula.realize_not.trans (not_congr (hf N R v))

theorem imp (hA : Def A) (hB : Def B) : Def (fun N R v => A N R v → B N R v) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  refine ⟨f.imp g, fun N R v => ?_⟩
  let _ := ofRel R
  exact Formula.realize_imp.trans (imp_congr (hf N R v) (hg N R v))

theorem congr (hA : Def A) (h : ∀ N R v, A N R v ↔ B N R v) : Def B := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, fun N R v => (hf N R v).trans (h N R v)⟩

theorem and (hA : Def A) (hB : Def B) : Def (fun N R v => A N R v ∧ B N R v) :=
  (hA.imp hB.not).not.congr fun _ _ _ => by tauto

theorem const (q : Prop) : Def (fun _ _ _ => q) := by
  by_cases h : q
  · exact (Def.eq 0 0).congr fun _ _ _ => by simp [h]
  · exact (Def.eq 0 0).not.congr fun _ _ _ => by simp [h]

theorem reindex (f : ℕ → ℕ) (hA : Def A) : Def (fun N R v => A N R (fun i => v (f i))) := by
  obtain ⟨g, hg⟩ := hA
  refine ⟨g.relabel f, fun N R v => ?_⟩
  let _ := ofRel R
  exact Formula.realize_relabel.trans (hg N R _)

theorem allJ {J : Type} [Finite J] {A : J → ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop}
    (hA : ∀ j, Def (A j)) : Def (fun N R v => ∀ j, A j N R v) := by
  choose f hf using hA
  refine ⟨Formula.iInf f, fun N R v => ?_⟩
  let _ := ofRel R
  exact Formula.realize_iInf.trans (forall_congr' fun j => hf j N R v)

theorem exFun {K : Type} {n : ℕ} (e : K ≃ Fin n)
    {A : ∀ N : Type, (N → N → Prop) → (ℕ → N) → (K → N) → Prop}
    (hA : Def (fun N R v => A N R (fun i => v (i + n)) (fun k => v (e k)))) :
    Def (fun N R v => ∃ p : K → N, A N R v p) := by
  obtain ⟨f, hf⟩ := hA
  have : Finite K := Finite.of_equiv _ e.symm
  refine ⟨(f.relabel (app e Sum.inr Sum.inl : ℕ → ℕ ⊕ K)).iExs K, fun N R v => ?_⟩
  let _ := ofRel R
  refine Formula.realize_iExs.trans (exists_congr fun p => Formula.realize_relabel.trans ?_)
  have h1 : Sum.elim v p ∘ (app e Sum.inr Sum.inl : ℕ → ℕ ⊕ K) = app e p v := by
    funext i
    by_cases h : i < n <;> simp [app, h]
  rw [h1]
  refine (hf N R _).trans ?_
  simp only [app_hi, app_lo]

theorem ex {A : ∀ N : Type, (N → N → Prop) → (ℕ → N) → N → Prop}
    (hA : Def (fun N R v => A N R (fun i => v (i + 1)) (v 0))) :
    Def (fun N R v => ∃ x, A N R v x) := by
  refine (exFun (Equiv.refl (Fin 1)) (A := fun N R v p => A N R v (p 0)) hA).congr ?_
  exact fun N R v => ⟨fun ⟨p, hp⟩ => ⟨p 0, hp⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem all {A : ∀ N : Type, (N → N → Prop) → (ℕ → N) → N → Prop}
    (hA : Def (fun N R v => A N R (fun i => v (i + 1)) (v 0))) :
    Def (fun N R v => ∀ x, A N R v x) :=
  (ex (A := fun N R v x => ¬ A N R v x) hA.not).not.congr fun _ _ _ => by simp

theorem exJ {J : Type} [Finite J] {A : J → ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop}
    (hA : ∀ j, Def (A j)) : Def (fun N R v => ∃ j, A j N R v) :=
  (allJ fun j => (hA j).not).not.congr fun _ _ _ => by simp

theorem port (i a b : ℕ) : Def (fun _ R v => port R i (v a) (v b)) := by
  induction i generalizing a b with
  | zero => exact (Def.rel a b).and (Def.rel b b).not
  | succ i ih =>
    exact Def.ex (A := fun _ R v w => CB.port R i (v a) w ∧ R w (v b) ∧ ¬ R (v b) (v b))
      ((ih (a + 1) 0).and ((Def.rel 0 (b + 1)).and (Def.rel (b + 1) (b + 1)).not))

end Def

/-! ### Definability over families of relations -/

theorem enc_self {m : ℕ} {X : Type} (Rel : Fin m → X → X → Prop) (z : X ⊕ X × Fin m) :
    enc Rel z z ↔ ∃ x, z = Sum.inl x := by
  rcases z with x | ⟨x, i⟩ <;> simp [enc]

theorem port_enc {m : ℕ} {X : Type} (Rel : Fin m → X → X → Prop) (i : ℕ) (x : X)
    (z : X ⊕ X × Fin m) : port (enc Rel) i (Sum.inl x) z ↔ ∃ h : i < m, z = Sum.inr (x, ⟨i, h⟩) := by
  induction i generalizing z with
  | zero =>
    rcases z with y | ⟨y, j⟩
    · simp [port, enc]
    · simp only [port, enc, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, h⟩, -⟩
        exact ⟨by have := j.2; omega, rfl, Fin.ext h⟩
      · rintro ⟨h, rfl, rfl⟩
        simp
  | succ i ih =>
    simp only [port, ih]
    rcases z with y | ⟨y, j⟩
    · simp [enc]
    · constructor
      · rintro ⟨w, ⟨h, rfl⟩, ⟨rfl, h2⟩, -⟩
        have h3 : i + 1 < m := by have := j.2; simp only at h2; omega
        exact ⟨h3, by congr 2; exact Fin.ext h2⟩
      · rintro ⟨h, h2⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨_, ⟨by omega, rfl⟩, ⟨rfl, rfl⟩, by simp [enc]⟩

namespace DefB

variable {m : ℕ} {A B : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → Prop}

theorem of_Def {B : ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop} (hB : Def B)
    (h : ∀ X (Rel : Fin m → X → X → Prop) (v : ℕ → X),
      B _ (enc Rel) (fun i => Sum.inl (v i)) ↔ A X Rel v) : DefB m A := by
  obtain ⟨f, hf⟩ := hB
  exact ⟨f, fun X Rel v => (hf _ _ _).trans (h X Rel v)⟩

theorem to_Def (hA : DefB m A) : ∃ B : ∀ N : Type, (N → N → Prop) → (ℕ → N) → Prop, Def B ∧
    ∀ X (Rel : Fin m → X → X → Prop) (v : ℕ → X),
      B _ (enc Rel) (fun i => Sum.inl (v i)) ↔ A X Rel v := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨fun _ R v => Rz R f v, ⟨f, fun _ _ _ => Iff.rfl⟩, hf⟩

theorem congr (hA : DefB m A) (h : ∀ X Rel v, A X Rel v ↔ B X Rel v) : DefB m B := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, fun X Rel v => (hf X Rel v).trans (h X Rel v)⟩

theorem rel (i : Fin m) (a b : ℕ) : DefB m (fun _ Rel v => Rel i (v a) (v b)) := by
  refine of_Def (B := fun _ R v => ∃ z, port R i (v a) z ∧ R z (v b))
    (Def.ex ((Def.port i (a + 1) 0).and (Def.rel 0 (b + 1)))) ?_
  intro X Rel v
  simp only [port_enc]
  constructor
  · rintro ⟨z, ⟨_, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, ⟨i.2, rfl⟩, h⟩

theorem eq (a b : ℕ) : DefB m (fun _ _ v => v a = v b) :=
  of_Def (Def.eq a b) fun _ _ _ => by simp

theorem const (q : Prop) : DefB m (fun _ _ _ => q) :=
  of_Def (Def.const q) fun _ _ _ => Iff.rfl

theorem tt : DefB m (fun _ _ _ => True) := const _

theorem ff : DefB m (fun _ _ _ => False) := const _

theorem not (hA : DefB m A) : DefB m (fun X Rel v => ¬ A X Rel v) := by
  obtain ⟨A', hA', h⟩ := hA.to_Def
  exact of_Def hA'.not fun X Rel v => not_congr (h X Rel v)

theorem and (hA : DefB m A) (hB : DefB m B) : DefB m (fun X Rel v => A X Rel v ∧ B X Rel v) := by
  obtain ⟨A', hA', h⟩ := hA.to_Def
  obtain ⟨B', hB', h'⟩ := hB.to_Def
  exact of_Def (hA'.and hB') fun X Rel v => and_congr (h X Rel v) (h' X Rel v)

theorem or (hA : DefB m A) (hB : DefB m B) : DefB m (fun X Rel v => A X Rel v ∨ B X Rel v) :=
  (hA.not.and hB.not).not.congr fun _ _ _ => by tauto

theorem imp (hA : DefB m A) (hB : DefB m B) : DefB m (fun X Rel v => A X Rel v → B X Rel v) :=
  (hA.and hB.not).not.congr fun _ _ _ => by tauto

theorem iff (hA : DefB m A) (hB : DefB m B) : DefB m (fun X Rel v => A X Rel v ↔ B X Rel v) :=
  ((hA.imp hB).and (hB.imp hA)).congr fun _ _ _ => by tauto

theorem reindex (f : ℕ → ℕ) (hA : DefB m A) :
    DefB m (fun X Rel v => A X Rel (fun i => v (f i))) := by
  obtain ⟨A', hA', h⟩ := hA.to_Def
  exact of_Def (hA'.reindex f) fun X Rel v => h X Rel _

theorem allJ {J : Type} [Finite J] {A : J → ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → Prop}
    (hA : ∀ j, DefB m (A j)) : DefB m (fun X Rel v => ∀ j, A j X Rel v) := by
  choose B hB h using fun j => (hA j).to_Def
  exact of_Def (Def.allJ hB) fun X Rel v => forall_congr' fun j => h j X Rel v

theorem exJ {J : Type} [Finite J] {A : J → ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → Prop}
    (hA : ∀ j, DefB m (A j)) : DefB m (fun X Rel v => ∃ j, A j X Rel v) :=
  (allJ fun j => (hA j).not).not.congr fun _ _ _ => by simp

theorem exFun {K : Type} {n : ℕ} (e : K ≃ Fin n)
    {A : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → (K → X) → Prop}
    (hA : DefB m (fun X Rel v => A X Rel (fun i => v (i + n)) (fun k => v (e k)))) :
    DefB m (fun X Rel v => ∃ p : K → X, A X Rel v p) := by
  obtain ⟨B, hB, h⟩ := hA.to_Def
  have : Finite K := Finite.of_equiv _ e.symm
  refine of_Def (B := fun N R v => ∃ p : K → N, (∀ k, R (p k) (p k)) ∧ B N R (app e p v))
    (Def.exFun e ?_) ?_
  · refine ((Def.allJ fun k => Def.rel (e k) (e k)).and hB).congr fun N R v => ?_
    rw [app_eta]
  · intro X Rel v
    have key : ∀ p : K → X, B _ (enc Rel) (app e (fun k => Sum.inl (p k))
        (fun i => (Sum.inl (v i) : X ⊕ X × Fin m))) ↔ A X Rel v p := by
      intro p
      rw [app_comp e (Sum.inl : X → X ⊕ X × Fin m) p v, h]
      simp only [app_hi, app_lo]
    constructor
    · rintro ⟨p, hp, hb⟩
      choose q hq using fun k => (enc_self Rel (p k)).1 (hp k)
      obtain rfl : p = fun k => Sum.inl (q k) := funext hq
      exact ⟨q, (key q).1 hb⟩
    · rintro ⟨p, hp⟩
      exact ⟨fun k => Sum.inl (p k), fun k => (enc_self Rel _).2 ⟨_, rfl⟩, (key p).2 hp⟩

theorem allFun {K : Type} {n : ℕ} (e : K ≃ Fin n)
    {A : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → (K → X) → Prop}
    (hA : DefB m (fun X Rel v => A X Rel (fun i => v (i + n)) (fun k => v (e k)))) :
    DefB m (fun X Rel v => ∀ p : K → X, A X Rel v p) :=
  (exFun e (A := fun X Rel v p => ¬ A X Rel v p) hA.not).not.congr fun _ _ _ => by simp

theorem ex {A : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → X → Prop}
    (hA : DefB m (fun X Rel v => A X Rel (fun i => v (i + 1)) (v 0))) :
    DefB m (fun X Rel v => ∃ x, A X Rel v x) := by
  refine (exFun (Equiv.refl (Fin 1)) (A := fun X Rel v p => A X Rel v (p 0)) hA).congr ?_
  exact fun X Rel v => ⟨fun ⟨p, hp⟩ => ⟨p 0, hp⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem all {A : ∀ X : Type, (Fin m → X → X → Prop) → (ℕ → X) → X → Prop}
    (hA : DefB m (fun X Rel v => A X Rel (fun i => v (i + 1)) (v 0))) :
    DefB m (fun X Rel v => ∀ x, A X Rel v x) :=
  (ex (A := fun X Rel v x => ¬ A X Rel v x) hA.not).not.congr fun _ _ _ => by simp

/-- usage test: every element has an i successor different from v 3 -/
theorem demo (i : Fin m) : DefB m (fun _ Rel v => ∀ x, ∃ y, Rel i x y ∧ y ≠ v 3) :=
  all (ex ((rel i 1 0).and (eq 0 5).not))

end DefB

/-! ### Back and forth systems and points -/

theorem realize_of_BF {N N' α : Type} {R : N → N → Prop} {R' : N' → N' → Prop}
    {F : Set (N → N' → Prop)}
    (hF : ∀ E ∈ F,
      (∀ x x' y y', E x x' → E y y' → (x = y ↔ x' = y') ∧ (R x y ↔ R' x' y')) ∧
      (∀ x, ∃ E' ∈ F, (∀ a b, E a b → E' a b) ∧ ∃ x', E' x x') ∧
      (∀ x', ∃ E' ∈ F, (∀ a b, E a b → E' a b) ∧ ∃ x, E' x x'))
    {n : ℕ} (f : lang.BoundedFormula α n) : ∀ E ∈ F, ∀ (v : α → N) (v' : α → N')
      (xs : Fin n → N) (xs' : Fin n → N'), (∀ a, E (v a) (v' a)) → (∀ i, E (xs i) (xs' i)) →
      (@BoundedFormula.Realize lang N (ofRel R) α n f v xs ↔
        @BoundedFormula.Realize lang N' (ofRel R') α n f v' xs') := by
  have tm : ∀ {n : ℕ} (t : lang.Term (α ⊕ Fin n)) (E : N → N' → Prop) (v : α → N) (v' : α → N')
      (xs : Fin n → N) (xs' : Fin n → N'), (∀ a, E (v a) (v' a)) → (∀ i, E (xs i) (xs' i)) →
      E (@Term.realize lang N (ofRel R) _ (Sum.elim v xs) t)
        (@Term.realize lang N' (ofRel R') _ (Sum.elim v' xs') t) := by
    intro n t E v v' xs xs' h1 h2
    cases t with
    | var a =>
      rcases a with a | a
      · exact h1 a
      · exact h2 a
    | func f _ => exact Empty.elim f
  induction f with
  | falsum => intros; exact Iff.rfl
  | equal t₁ t₂ =>
    intro E hE v v' xs xs' h1 h2
    exact ((hF E hE).1 _ _ _ _ (tm t₁ E v v' xs xs' h1 h2) (tm t₂ E v v' xs xs' h1 h2)).1
  | @rel n l r ts =>
    intro E hE v v' xs xs' h1 h2
    obtain ⟨h⟩ := r
    subst h
    exact ((hF E hE).1 _ _ _ _ (tm (ts 0) E v v' xs xs' h1 h2) (tm (ts 1) E v v' xs xs' h1 h2)).2
  | imp f g ihf ihg =>
    intro E hE v v' xs xs' h1 h2
    exact imp_congr (ihf E hE v v' xs xs' h1 h2) (ihg E hE v v' xs xs' h1 h2)
  | @all n f ih =>
    intro E hE v v' xs xs' h1 h2
    have snoc : ∀ (E' : N → N' → Prop), (∀ a b, E a b → E' a b) → ∀ x x', E' x x' →
        ∀ i : Fin (n + 1), E' ((Fin.snoc xs x : Fin (n + 1) → N) i)
          ((Fin.snoc xs' x' : Fin (n + 1) → N') i) := by
      intro E' hs x x' hx i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hs _ _ (h2 j)
    constructor
    · intro h x'
      obtain ⟨E', hE', hs, x, hx⟩ := (hF E hE).2.2 x'
      exact (ih E' hE' v v' _ _ (fun a => hs _ _ (h1 a)) (snoc E' hs x x' hx)).1 (h x)
    · intro h x
      obtain ⟨E', hE', hs, x', hx⟩ := (hF E hE).2.1 x
      exact (ih E' hE' v v' _ _ (fun a => hs _ _ (h1 a)) (snoc E' hs x x' hx)).2 (h x')

/-- isomorphic digraphs satisfy the same formulas -/
theorem Rz_iso {N N' β : Type} {R : N → N → Prop} {R' : N' → N' → Prop} (g : N → N')
    (hg : Function.Bijective g) (h : ∀ x y, R x y ↔ R' (g x) (g y)) (f : lang.Formula β)
    (v : β → N) : Rz R f v ↔ Rz R' f (fun b => g (v b)) := by
  refine realize_of_BF (F := {fun x x' => g x = x'}) ?_ f _ rfl _ _ _ _ (fun _ => rfl)
    (fun i => i.elim0)
  rintro E rfl
  refine ⟨?_, fun x => ⟨_, rfl, fun _ _ => id, g x, rfl⟩, fun x' => ⟨_, rfl, fun _ _ => id, hg.2 x'⟩⟩
  rintro x x' y y' rfl rfl
  exact ⟨hg.1.eq_iff.symm, h x y⟩

theorem mem_pt {N : Type} [Nonempty N] (R : N → N → Prop) (φ : Snt) :
    φ ∈ pt R ↔ Rz R (Formula.equivSentence.symm φ) (fun e : Empty => e.elim) := by
  let _ := ofRel R
  exact Theory.CompleteType.mem_typeOf

theorem pt_eq {N N' : Type} [Nonempty N] [Nonempty N'] {R : N → N → Prop} {R' : N' → N' → Prop}
    (h : ∀ f : lang.Formula Empty,
      Rz R f (fun e : Empty => e.elim) ↔ Rz R' f (fun e : Empty => e.elim)) : pt R = pt R' :=
  SetLike.ext fun φ => by rw [mem_pt, mem_pt, h]

theorem pt_iso {N N' : Type} [Nonempty N] [Nonempty N'] {R : N → N → Prop} {R' : N' → N' → Prop}
    (g : N → N') (hg : Function.Bijective g) (h : ∀ x y, R x y ↔ R' (g x) (g y)) :
    pt R = pt R' :=
  pt_eq fun f => (Rz_iso g hg h f _).trans (by
    rw [show (fun b : Empty => g (b.elim : N)) = fun e : Empty => (e.elim : N') from
      funext fun e => e.elim])

/-- a finite isomorphism between bases, extended to the coding digraphs -/
def Ext (m : ℕ) {X X' : Type} (E : X → X' → Prop) : X ⊕ X × Fin m → X' ⊕ X' × Fin m → Prop
  | .inl x, .inl x' => E x x'
  | .inr (x, i), .inr (x', i') => E x x' ∧ i = i'
  | _, _ => False

theorem pt_BF {m : ℕ} {X X' : Type} [Nonempty X] [Nonempty X'] {Rel : Fin m → X → X → Prop}
    {Rel' : Fin m → X' → X' → Prop} (h : BF Rel Rel') : ptm Rel = ptm Rel' := by
  obtain ⟨F, ⟨E0, hE0⟩, hF⟩ := h
  refine pt_eq fun f => ?_
  refine realize_of_BF (F := Ext m '' F) ?_ f _ ⟨E0, hE0, rfl⟩ _ _ _ _ (fun e => e.elim)
    (fun i => i.elim0)
  rintro _ ⟨E, hE, rfl⟩
  obtain ⟨hp, hf, hb⟩ := hF E hE
  have mono : ∀ E' : X → X' → Prop, (∀ a b, E a b → E' a b) →
      ∀ a b, Ext m E a b → Ext m E' a b := by
    rintro E' hs (a | ⟨a, i⟩) (b | ⟨b, j⟩) hab
    · exact hs _ _ hab
    · exact hab.elim
    · exact hab.elim
    · exact ⟨hs _ _ hab.1, hab.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | ⟨x, i⟩) (x' | ⟨x', i'⟩) (y | ⟨y, j⟩) (y' | ⟨y', j'⟩) h1 h2 <;>
      first
      | exact h1.elim
      | exact h2.elim
      | skip
    · have := hp x x' y y' h1 h2
      simp [enc, this.1]
    · obtain ⟨h2, rfl⟩ := h2
      have := hp x x' y y' h1 h2
      simp [enc, this.1]
    · obtain ⟨h1, rfl⟩ := h1
      have := hp x x' y y' h1 h2
      simp [enc, this.2]
    · obtain ⟨h1, rfl⟩ := h1
      obtain ⟨h2, rfl⟩ := h2
      have := hp x x' y y' h1 h2
      simp [enc, this.1]
  · rintro (x | ⟨x, i⟩)
    · obtain ⟨E', hE', hs, x', hx⟩ := hf x
      exact ⟨_, ⟨E', hE', rfl⟩, mono E' hs, Sum.inl x', hx⟩
    · obtain ⟨E', hE', hs, x', hx⟩ := hf x
      exact ⟨_, ⟨E', hE', rfl⟩, mono E' hs, Sum.inr (x', i), hx, rfl⟩
  · rintro (x | ⟨x, i⟩)
    · obtain ⟨E', hE', hs, x', hx⟩ := hb x
      exact ⟨_, ⟨E', hE', rfl⟩, mono E' hs, Sum.inl x', hx⟩
    · obtain ⟨E', hE', hs, x', hx⟩ := hb x
      exact ⟨_, ⟨E', hE', rfl⟩, mono E' hs, Sum.inr (x', i), hx, rfl⟩

/-! ### Digraphs which are codes -/

def Dec (m : ℕ) {N : Type} (R : N → N → Prop) : Prop :=
  (∀ x, R x x → ∀ i : Fin m, ∃ z, port R i x z) ∧
  (∀ i : Fin m, ∀ x z z', R x x → port R i x z → port R i x z' → z = z') ∧
  (∀ z, ¬ R z z → ∃ x, R x x ∧ ∃ i : Fin m, port R i x z) ∧
  (∀ i j : Fin m, ∀ x x' z, R x x → R x' x' → port R i x z → port R j x' z → i = j ∧ x = x') ∧
  (∀ x y, R x x → R y y → R x y → x = y) ∧
  (∀ x z, R x x → ¬ port R m x z)

theorem Def_Dec (m : ℕ) : Def (fun _ R _ => Dec m R) := by
  unfold Dec
  refine Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ ?_))))
  · exact Def.all ((Def.rel 0 0).imp (Def.allJ fun i => Def.ex (Def.port i 1 0)))
  · exact Def.allJ fun i => Def.all (Def.all (Def.all
      ((Def.rel 2 2).imp ((Def.port i 2 1).imp ((Def.port i 2 0).imp (Def.eq 1 0))))))
  · exact Def.all ((Def.rel 0 0).not.imp (Def.ex ((Def.rel 0 0).and
      (Def.exJ fun i => Def.port i 0 1))))
  · exact Def.allJ fun i => Def.allJ fun j => Def.all (Def.all (Def.all
      ((Def.rel 2 2).imp ((Def.rel 1 1).imp ((Def.port i 2 0).imp ((Def.port j 1 0).imp
        ((Def.const (i = j)).and (Def.eq 2 1))))))))
  · exact Def.all (Def.all ((Def.rel 1 1).imp ((Def.rel 0 0).imp ((Def.rel 1 0).imp
      (Def.eq 1 0)))))
  · exact Def.all (Def.all ((Def.rel 1 1).imp (Def.port m 1 0).not))

theorem Dec_enc {m : ℕ} {X : Type} (Rel : Fin m → X → X → Prop) : Dec m (enc Rel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    obtain ⟨x, rfl⟩ := (enc_self Rel _).1 hx
    exact ⟨_, (port_enc Rel _ _ _).2 ⟨i.2, rfl⟩⟩
  · intro i x z z' hx h h'
    obtain ⟨x, rfl⟩ := (enc_self Rel _).1 hx
    obtain ⟨_, rfl⟩ := (port_enc Rel _ _ _).1 h
    obtain ⟨_, rfl⟩ := (port_enc Rel _ _ _).1 h'
    rfl
  · rintro (x | ⟨x, i⟩) hz
    · exact (hz rfl).elim
    · exact ⟨Sum.inl x, rfl, i, (port_enc Rel _ _ _).2 ⟨i.2, rfl⟩⟩
  · intro i j x x' z hx hx' h h'
    obtain ⟨x, rfl⟩ := (enc_self Rel _).1 hx
    obtain ⟨x', rfl⟩ := (enc_self Rel _).1 hx'
    obtain ⟨_, rfl⟩ := (port_enc Rel _ _ _).1 h
    obtain ⟨_, h2⟩ := (port_enc Rel _ _ _).1 h'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
    exact ⟨h2.2, by rw [h2.1]⟩
  · intro x y hx hy h
    obtain ⟨x, rfl⟩ := (enc_self Rel _).1 hx
    obtain ⟨y, rfl⟩ := (enc_self Rel _).1 hy
    exact congrArg Sum.inl h
  · intro x z hx h
    obtain ⟨x, rfl⟩ := (enc_self Rel _).1 hx
    obtain ⟨h, -⟩ := (port_enc Rel _ _ _).1 h
    exact lt_irrefl _ h

theorem port_nonloop {N : Type} {R : N → N → Prop} {i : ℕ} {x z : N} (h : port R i x z) :
    ¬ R z z := by
  cases i with
  | zero => exact h.2
  | succ i => obtain ⟨_, _, _, h⟩ := h; exact h

/-- a digraph satisfying Dec is the code of the relations on its loops -/
theorem Dec_iso {m : ℕ} {N : Type} {R : N → N → Prop} (hR : Dec m R) :
    ∃ g : Base R ⊕ Base R × Fin m → N, Function.Bijective g ∧
      (∀ a b, enc (Rl R m) a b ↔ R (g a) (g b)) ∧ ∀ x, g (Sum.inl x) = x.1 := by
  obtain ⟨h1, h1', h2, h3, h4, h5⟩ := hR
  choose p hp using fun (x : Base R) (i : Fin m) => h1 x.1 x.2 i
  refine ⟨Sum.elim (fun x => x.1) (fun q => p q.1 q.2), ⟨?_, ?_⟩, ?_, fun _ => rfl⟩
  · rintro (x | ⟨x, i⟩) (y | ⟨y, j⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · refine (port_nonloop (hp y j) ?_).elim
      have h' : x.1 = p y j := h
      rw [← h']
      exact x.2
    · refine (port_nonloop (hp x i) ?_).elim
      have h' : p x i = y.1 := h
      rw [h']
      exact y.2
    · have h' : p x i = p y j := h
      obtain ⟨rfl, h6⟩ := h3 i j x.1 y.1 (p x i) x.2 y.2 (hp x i) (h' ▸ hp y j)
      obtain rfl : x = y := Subtype.ext h6
      rfl
  · intro z
    by_cases hz : R z z
    · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
    · obtain ⟨x, hx, i, hi⟩ := h2 z hz
      exact ⟨Sum.inr (⟨x, hx⟩, i), h1' i x _ _ hx (hp ⟨x, hx⟩ i) hi⟩
  · rintro (x | ⟨x, i⟩) (y | ⟨y, j⟩)
    · change x = y ↔ R x.1 y.1
      constructor
      · rintro rfl
        exact x.2
      · exact fun h => Subtype.ext (h4 _ _ x.2 y.2 h)
    · change (x = y ∧ j.1 = 0) ↔ R x.1 (p y j)
      constructor
      · rintro ⟨rfl, hj⟩
        have := hp x j
        rw [hj] at this
        exact this.1
      · intro h
        have h0 : port R 0 x.1 (p y j) := ⟨h, port_nonloop (hp y j)⟩
        obtain ⟨h6, h7⟩ := h3 ⟨0, by have := j.2; omega⟩ j _ _ _ x.2 y.2 h0 (hp y j)
        exact ⟨Subtype.ext h7, by rw [← h6]⟩
    · change (∃ z, port R i x.1 z ∧ R z y.1) ↔ R (p x i) y.1
      constructor
      · rintro ⟨z, hz, h⟩
        rwa [h1' i _ _ _ x.2 (hp x i) hz]
      · exact fun h => ⟨_, hp x i, h⟩
    · change (x = y ∧ j.1 = i.1 + 1) ↔ R (p x i) (p y j)
      constructor
      · rintro ⟨rfl, hj⟩
        have := hp x j
        rw [hj] at this
        obtain ⟨w, hw, h, -⟩ := this
        rwa [h1' i _ _ _ x.2 (hp x i) hw]
      · intro h
        have h0 : port R (i.1 + 1) x.1 (p y j) := ⟨_, hp x i, h, port_nonloop (hp y j)⟩
        by_cases hi : i.1 + 1 < m
        · obtain ⟨h6, h7⟩ := h3 ⟨i.1 + 1, hi⟩ j _ _ _ x.2 y.2 h0 (hp y j)
          exact ⟨Subtype.ext h7, by rw [← h6]⟩
        · have h8 : i.1 + 1 = m := by have := i.2; omega
          rw [h8] at h0
          exact (h5 _ _ x.2 h0).elim

/-! ### Structures, ultrapowers, saturation -/

def toRel {N : Type} (S : lang.Structure N) (x y : N) : Prop :=
  @Structure.RelMap lang N S 2 (⟨rfl⟩ : PLift (2 = 2)) ![x, y]

theorem ofRel_toRel {N : Type} (S : lang.Structure N) : ofRel (toRel S) = S := by
  refine Structure.ext ?_ ?_
  · funext n f
    exact Empty.elim f
  · funext n r x
    obtain ⟨h⟩ := r
    subst h
    change @Structure.RelMap lang N S 2 (⟨rfl⟩ : PLift (2 = 2)) ![x 0, x 1] =
      @Structure.RelMap lang N S 2 (⟨rfl⟩ : PLift (2 = 2)) x
    congr 1
    funext i
    fin_cases i <;> rfl

theorem Rz_toRel {N β : Type} (S : lang.Structure N) (f : lang.Formula β) (v : β → N) :
    Rz (toRel S) f v ↔ @Formula.Realize lang N S β f v := by
  unfold Rz
  rw [ofRel_toRel]

theorem exists_pt (p : Space) :
    ∃ (N : Type) (_ : Nonempty N) (R : N → N → Prop), p = pt R := by
  obtain ⟨M, v, hv⟩ := Theory.exists_modelType_is_realized_in (∅ : lang.Theory) p
  refine ⟨M, inferInstance, toRel M.struc, SetLike.ext fun φ => ?_⟩
  rw [mem_pt, Rz_toRel, ← hv]
  refine Theory.CompleteType.mem_typeOf.trans ?_
  rw [show v = fun e : Empty => e.elim from funext fun e => e.elim]

theorem sat_comb {N : Type} [Nonempty N] (P : ℕ → ℕ → N → Prop)
    (h : ∀ n, ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), ∃ x, ∀ i < n, P i a x) :
    ∃ x : ℕ → N, ∀ i, ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), P i a (x a) := by
  have key : ∀ a k : ℕ, ∃ x, ∀ n ≤ k, (∃ y, ∀ i < n, P i a y) → ∀ i < n, P i a x := by
    intro a k
    induction k with
    | zero => exact ⟨Classical.arbitrary N, fun n hn _ i hi => by omega⟩
    | succ k ih =>
      by_cases hk : ∃ y, ∀ i < k + 1, P i a y
      · obtain ⟨y, hy⟩ := hk
        exact ⟨y, fun n hn _ i hi => hy i (by omega)⟩
      · obtain ⟨x, hx⟩ := ih
        refine ⟨x, fun n hn hy => hx n ?_ hy⟩
        by_contra hc
        obtain rfl : n = k + 1 := by omega
        exact hk hy
  choose x hx using fun a => key a a
  refine ⟨x, fun i => ?_⟩
  filter_upwards [h (i + 1), (Filter.eventually_ge_atTop (i + 1)).filter_mono
    Nat.hyperfilter_le_atTop] with a h1 h2
  exact hx a (i + 1) h2 h1 i (by omega)

/-- put one element in front of a valuation -/
def cons {X : Type} (x : X) (v : ℕ → X) : ℕ → X
  | 0 => x
  | i + 1 => v i

theorem exists_ultra {N : Type} [Nonempty N] (R : N → N → Prop) :
    ∃ (N' : Type) (R' : N' → N' → Prop) (q : (ℕ → N) → N'), Function.Surjective q ∧
      ∀ {β : Type} (f : lang.Formula β) (w : β → ℕ → N), Rz R' f (fun i => q (w i)) ↔
        ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), Rz R f (fun i => w i a) := by
  let _ := ofRel R
  let S : lang.Structure ((Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ => N)) :=
    Ultraproduct.structure
  exact ⟨_, toRel S, fun w => (w : (Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ => N)), fun x => Quotient.exists_rep x, fun f w =>
    (Rz_toRel S f _).trans (Ultraproduct.realize_formula_cast f w)⟩

theorem exists_sat {N : Type} [Nonempty N] (R : N → N → Prop) :
    ∃ (N' : Type) (_ : Nonempty N') (R' : N' → N' → Prop), pt R = pt R' ∧
      ∀ (f : ℕ → lang.Formula ℕ) (v : ℕ → N'), (∀ n, ∃ x, ∀ i < n, Rz R' (f i) (cons x v)) →
        ∃ x, ∀ i, Rz R' (f i) (cons x v) := by
  obtain ⟨N', R', q, hq, los⟩ := exists_ultra R
  have hN : Nonempty N' := ⟨q fun _ => Classical.arbitrary N⟩
  refine ⟨N', hN, R', pt_eq fun f => ?_, fun f v h => ?_⟩
  · have h1 := los f (fun e : Empty => e.elim)
    have h2 : ∀ a : ℕ, (fun i : Empty => (i.elim : ℕ → N) a) = fun e : Empty => e.elim :=
      fun a => funext fun e => e.elim
    rw [show (fun i : Empty => q (i.elim : ℕ → N)) = fun e : Empty => e.elim from
      funext fun e => e.elim] at h1
    simp only [h2, Filter.eventually_const] at h1
    exact h1.symm
  · choose w hw using fun i => hq (v i)
    obtain rfl : (fun i => q (w i)) = v := funext hw
    have los' : ∀ (g : lang.Formula ℕ) (x : ℕ → N), Rz R' g (cons (q x) (fun i => q (w i))) ↔
        ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), Rz R g (cons (x a) (fun i => w i a)) := by
      intro g x
      have c1 : cons (q x) (fun i => q (w i)) = fun i => q (cons x w i) :=
        funext fun i => by cases i <;> rfl
      have c2 : ∀ a : ℕ, (fun i => cons x w i a) = cons (x a) (fun i => w i a) :=
        fun a => funext fun i => by cases i <;> rfl
      rw [c1, los]
      simp only [c2]
    obtain ⟨x, hx⟩ := sat_comb (fun i a x => Rz R (f i) (cons x (fun i => w i a))) (by
      intro n
      obtain ⟨x, hx⟩ := h n
      obtain ⟨x, rfl⟩ := hq x
      have h3 := (Filter.eventually_all_finite (Set.finite_lt_nat n)).2
        fun i hi => (los' (f i) x).1 (hx i hi)
      exact h3.mono fun a ha => ⟨x a, ha⟩)
    exact ⟨q x, fun i => (los' (f i) x).2 (hx i)⟩

/-- the clopen set of a closed definable property -/
theorem clopen_of_Def {B : ∀ N : Type, (N → N → Prop) → Prop} (hB : Def (fun N R _ => B N R)) :
    ∃ U : Set Space, IsClopen U ∧ ∀ (N : Type) [Nonempty N] (R : N → N → Prop), pt R ∈ U ↔ B N R := by
  obtain ⟨f, hf⟩ := hB
  let g : lang.Formula Empty := (f.relabel (fun _ => Sum.inr () : ℕ → Empty ⊕ Unit)).iExs Unit
  refine ⟨(∅ : lang.Theory).typesWith (Formula.equivSentence g),
    CompleteType.isClopen_typesWith _, fun N _ R => ?_⟩
  refine (Theory.CompleteType.mem_typesWith_iff _ _).trans ((mem_pt R _).trans ?_)
  rw [Equiv.symm_apply_apply]
  let _ := ofRel R
  refine Formula.realize_iExs.trans ?_
  constructor
  · rintro ⟨p, hp⟩
    exact (hf N R _).1 (Formula.realize_relabel.1 hp)
  · intro h
    exact ⟨fun _ => Classical.arbitrary N, Formula.realize_relabel.2 ((hf N R _).2 h)⟩

theorem clopen_of_DefB {m : ℕ} {A : ∀ X : Type, (Fin m → X → X → Prop) → Prop}
    (hA : DefB m (fun X Rel _ => A X Rel)) :
    ∃ U : Set Space, IsClopen U ∧
      (∀ (X : Type) [Nonempty X] (Rel : Fin m → X → X → Prop), ptm Rel ∈ U ↔ A X Rel) ∧
      ∀ x ∈ U, ∃ (X : Type) (_ : Nonempty X) (Rel : Fin m → X → X → Prop),
        x = ptm Rel ∧ A X Rel ∧ SatB m Rel := by
  obtain ⟨B, hB, h⟩ := hA.to_Def
  obtain ⟨U, hU, hU'⟩ := clopen_of_Def (B := fun N R => Dec m R ∧ ∀ y, R y y → B N R (fun _ => y))
    ((Def_Dec m).and (Def.all ((Def.rel 0 0).imp (hB.reindex fun _ => 0))))
  have hA' : ∀ (X : Type) [Nonempty X] (Rel : Fin m → X → X → Prop), ptm Rel ∈ U ↔ A X Rel := by
    intro X _ Rel
    refine (hU' _ (enc Rel)).trans ⟨fun h1 => ?_, fun h1 => ⟨Dec_enc Rel, fun y hy => ?_⟩⟩
    · exact (h X Rel fun _ => Classical.arbitrary X).1 (h1.2 _ rfl)
    · obtain ⟨y, rfl⟩ := (enc_self Rel _).1 hy
      exact (h X Rel fun _ => y).2 h1
  refine ⟨U, hU, hA', fun x hx => ?_⟩
  obtain ⟨N, _, R, rfl⟩ := exists_pt x
  obtain ⟨N', _, R', hR', hsat⟩ := exists_sat R
  rw [hR'] at hx ⊢
  have hD : Dec m R' := ((hU' _ R').1 hx).1
  have : Nonempty (Base R') := by
    obtain ⟨z⟩ := (inferInstance : Nonempty N')
    by_cases hz : R' z z
    · exact ⟨⟨z, hz⟩⟩
    · obtain ⟨y, hy, -⟩ := hD.2.2.1 z hz
      exact ⟨⟨y, hy⟩⟩
  obtain ⟨g, hg, hg2, hg3⟩ := Dec_iso hD
  have e : pt R' = ptm (Rl R' m) := (pt_iso g hg hg2).symm
  refine ⟨Base R', inferInstance, Rl R' m, e, (hA' _ _).1 (e ▸ hx), ?_⟩
  intro C hC v hv
  choose f hf using hC
  have key : ∀ i (y : Base R'), Rz R' (f i) (cons y.1 (fun j => (v j).1)) ↔
      C i (Base R') (Rl R' m) v y := by
    intro i y
    refine Iff.trans ?_ (hf i (Base R') (Rl R' m) (cons y v))
    refine Iff.trans ?_ (Rz_iso g hg hg2 (f i) _).symm
    simp only [hg3]
    rw [show (fun j => (cons y v j).1) = cons y.1 (fun j => (v j).1) from
      funext fun j => by cases j <;> rfl]
  obtain ⟨b, hb⟩ := Def.rel 0 0
  obtain ⟨y, hy⟩ := hsat (fun i => b ⊓ f i) (fun j => (v j).1) (by
    intro n
    obtain ⟨y, hy⟩ := hv n
    refine ⟨y.1, fun i hi => ?_⟩
    let _ := ofRel R'
    exact Formula.realize_inf.2 ⟨(hb _ R' _).2 y.2, (key i y).2 (hy i hi)⟩)
  have hy2 : ∀ i, Rz R' b (cons y (fun j => (v j).1)) ∧ Rz R' (f i) (cons y (fun j => (v j).1)) := by
    intro i
    let _ := ofRel R'
    exact Formula.realize_inf.1 (hy i)
  have hy3 : R' y y := (hb _ R' _).1 (hy2 0).1
  exact ⟨⟨y, hy3⟩, fun i => (key i ⟨y, hy3⟩).1 (hy2 i).2⟩

end CB



namespace CB

/-! ### Definability of signature structures -/

instance idx_finite {S K G : Type} [Finite S] [Finite K] [Finite G] : Finite (Sig.Idx S K G) := by
  refine Finite.of_surjective (α := Fin 8 ⊕ K ⊕ G ⊕ S)
    (Sum.elim (fun i => (![.isQ, .isW, .isC, .lt, .bot, .org, .par, .tm] : Fin 8 → Sig.Idx S K G) i)
      (Sum.elim Sig.Idx.ptr (Sum.elim Sig.Idx.lab Sig.Idx.st))) ?_
  intro i
  cases i with
  | isQ => exact ⟨.inl 0, rfl⟩
  | isW => exact ⟨.inl 1, rfl⟩
  | isC => exact ⟨.inl 2, rfl⟩
  | lt => exact ⟨.inl 3, rfl⟩
  | bot => exact ⟨.inl 4, rfl⟩
  | org => exact ⟨.inl 5, rfl⟩
  | par => exact ⟨.inl 6, rfl⟩
  | tm => exact ⟨.inl 7, rfl⟩
  | ptr k => exact ⟨.inr (.inl k), rfl⟩
  | lab g => exact ⟨.inr (.inr (.inl g)), rfl⟩
  | st s => exact ⟨.inr (.inr (.inr s)), rfl⟩

namespace Fo

variable {S K G : Type} {m : ℕ}

theorem cons_eta {X : Type} (v : ℕ → X) : cons (v 0) (fun i => v (i + 1)) = v := by
  funext i
  cases i <;> rfl

/-- the family T codes the structure M -/
def Mt (e : Sig.Idx S K G ≃ Fin m) {X : Type} (T : Fin m → X → X → Prop) (M : Sig S K G X) : Prop :=
  ∀ i x y, T (e i) x y ↔ M.Rel i x y

/-- shape of the relation with a given index -/
def FnI {X : Type} : Sig.Idx S K G → (X → X → Prop) → Prop
  | .isQ, r => ∀ x y, r x y → x = y
  | .isW, r => ∀ x y, r x y → x = y
  | .isC, r => ∀ x y, r x y → x = y
  | .lt, _ => True
  | .bot, r => ∃ a, ∀ x y, r x y ↔ x = a ∧ x = y
  | .org, r => ∃ a, ∀ x y, r x y ↔ x = a ∧ x = y
  | .par, r => ∀ x, ∃ y, ∀ z, r x z ↔ y = z
  | .tm, r => ∀ x, ∃ y, ∀ z, r x z ↔ y = z
  | .ptr _, r => ∀ x, ∃ y, ∀ z, r x z ↔ y = z
  | .lab _, r => ∀ x y, r x y → x = y
  | .st _, r => ∀ x y, r x y → x = y

theorem fn_of {e : Sig.Idx S K G ≃ Fin m} {X : Type} {T : Fin m → X → X → Prop} {M : Sig S K G X}
    (h : Mt e T M) (i : Sig.Idx S K G) : FnI i (T (e i)) := by
  have h := h i
  cases i with
  | isQ => exact fun x y hxy => ((h x y).1 hxy).2
  | isW => exact fun x y hxy => ((h x y).1 hxy).2
  | isC => exact fun x y hxy => ((h x y).1 hxy).2
  | lt => trivial
  | bot => exact ⟨M.bot, h⟩
  | org => exact ⟨M.org, h⟩
  | par => exact fun x => ⟨M.par x, h x⟩
  | tm => exact fun x => ⟨M.tm x, h x⟩
  | ptr k => exact fun x => ⟨M.ptr k x, h x⟩
  | lab g => exact fun x y hxy => ((h x y).1 hxy).2
  | st s => exact fun x y hxy => ((h x y).1 hxy).2

theorem exists_sig {e : Sig.Idx S K G ≃ Fin m} {X : Type} {T : Fin m → X → X → Prop}
    (h : ∀ i, FnI i (T (e i))) : ∃ M : Sig S K G X, Mt e T M := by
  obtain ⟨b, hb⟩ : ∃ a, ∀ x y, T (e .bot) x y ↔ x = a ∧ x = y := h .bot
  obtain ⟨o, ho⟩ : ∃ a, ∀ x y, T (e .org) x y ↔ x = a ∧ x = y := h .org
  have h1 : ∀ x, ∃ y, ∀ z, T (e .par) x z ↔ y = z := h .par
  have h2 : ∀ x, ∃ y, ∀ z, T (e .tm) x z ↔ y = z := h .tm
  have h3 : ∀ k x, ∃ y, ∀ z, T (e (.ptr k)) x z ↔ y = z := fun k => h (.ptr k)
  choose pa hpa using h1
  choose ti hti using h2
  choose pp hpp using h3
  have un : ∀ i, (∀ x y, T (e i) x y → x = y) → ∀ x y, T (e i) x y ↔ T (e i) x x ∧ x = y := by
    intro i hi x y
    constructor
    · intro h'
      obtain rfl := hi x y h'
      exact ⟨h', rfl⟩
    · rintro ⟨h', rfl⟩
      exact h'
  refine ⟨⟨fun x => T (e .isQ) x x, fun x => T (e .isW) x x, fun x => T (e .isC) x x,
    fun x y => T (e .lt) x y, b, o, pa, ti, pp, fun g x => T (e (.lab g)) x x,
    fun s x => T (e (.st s)) x x⟩, ?_⟩
  intro i
  cases i with
  | isQ => exact un _ (h .isQ)
  | isW => exact un _ (h .isW)
  | isC => exact un _ (h .isC)
  | lt => exact fun x y => Iff.rfl
  | bot => exact hb
  | org => exact ho
  | par => exact hpa
  | tm => exact hti
  | ptr k => exact hpp k
  | lab g => exact un _ (h (.lab g))
  | st s => exact un _ (h (.st s))

theorem fn_def (e : Sig.Idx S K G ≃ Fin m) : DefB m (fun _ T _ => ∀ i, FnI i (T (e i))) := by
  have : Finite (Sig.Idx S K G) := Finite.of_equiv _ e.symm
  have d1 : ∀ i, DefB m (fun X T _ => ∀ x y : X, T (e i) x y → x = y) := fun i =>
    DefB.all (DefB.all ((DefB.rel _ 1 0).imp (DefB.eq 1 0)))
  have d2 : ∀ i, DefB m (fun X T _ => ∃ a : X, ∀ x y : X, T (e i) x y ↔ x = a ∧ x = y) := fun i =>
    DefB.ex (DefB.all (DefB.all ((DefB.rel _ 1 0).iff ((DefB.eq 1 2).and (DefB.eq 1 0)))))
  have d3 : ∀ i, DefB m (fun X T _ => ∀ x : X, ∃ y : X, ∀ z : X, T (e i) x z ↔ y = z) := fun i =>
    DefB.all (DefB.ex (DefB.all ((DefB.rel _ 2 0).iff (DefB.eq 1 0))))
  refine DefB.allJ fun i => ?_
  cases i with
  | isQ => exact d1 _
  | isW => exact d1 _
  | isC => exact d1 _
  | lt => exact DefB.tt
  | bot => exact d2 _
  | org => exact d2 _
  | par => exact d3 _
  | tm => exact d3 _
  | ptr k => exact d3 _
  | lab g => exact d1 _
  | st s => exact d1 _

/-- definable property of a signature structure and a valuation -/
def DM (e : Sig.Idx S K G ≃ Fin m) (A : ∀ X : Type, Sig S K G X → (ℕ → X) → Prop) : Prop :=
  ∃ B, DefB m B ∧ ∀ (X : Type) (M : Sig S K G X) (T : Fin m → X → X → Prop) (v : ℕ → X),
    Mt e T M → (B X T v ↔ A X M v)

/-- definable term -/
def DT (e : Sig.Idx S K G ≃ Fin m) (t : ∀ X : Type, Sig S K G X → (ℕ → X) → X) : Prop :=
  DM e (fun X M v => t X M (fun i => v (i + 1)) = v 0)

namespace DM

variable {e : Sig.Idx S K G ≃ Fin m} {A B : ∀ X : Type, Sig S K G X → (ℕ → X) → Prop}

theorem toB (hA : DM e A) :
    DefB m (fun X T v => ∃ M : Sig S K G X, Mt e T M ∧ A X M v) := by
  obtain ⟨B, hB, h⟩ := hA
  refine ((fn_def e).and hB).congr fun X T v => ⟨?_, ?_⟩
  · rintro ⟨hf, hb⟩
    obtain ⟨M, hM⟩ := exists_sig hf
    exact ⟨M, hM, (h X M T v hM).1 hb⟩
  · rintro ⟨M, hM, ha⟩
    exact ⟨fn_of hM, (h X M T v hM).2 ha⟩

theorem congr (hA : DM e A) (h : ∀ X M v, A X M v ↔ B X M v) : DM e B := by
  obtain ⟨A', hA', h'⟩ := hA
  exact ⟨A', hA', fun X M T v hM => (h' X M T v hM).trans (h X M v)⟩

theorem rel (i : Sig.Idx S K G) (a b : ℕ) : DM e (fun _ M v => M.Rel i (v a) (v b)) :=
  ⟨_, DefB.rel (e i) a b, fun _ _ _ _ hM => hM i _ _⟩

theorem const (q : Prop) : DM e (fun _ _ _ => q) :=
  ⟨_, DefB.const q, fun _ _ _ _ _ => Iff.rfl⟩

theorem not (hA : DM e A) : DM e (fun X M v => ¬ A X M v) := by
  obtain ⟨A', hA', h⟩ := hA
  exact ⟨_, hA'.not, fun X M T v hM => not_congr (h X M T v hM)⟩

theorem and (hA : DM e A) (hB : DM e B) : DM e (fun X M v => A X M v ∧ B X M v) := by
  obtain ⟨A', hA', h⟩ := hA
  obtain ⟨B', hB', h'⟩ := hB
  exact ⟨_, hA'.and hB', fun X M T v hM => and_congr (h X M T v hM) (h' X M T v hM)⟩

theorem or (hA : DM e A) (hB : DM e B) : DM e (fun X M v => A X M v ∨ B X M v) := by
  obtain ⟨A', hA', h⟩ := hA
  obtain ⟨B', hB', h'⟩ := hB
  exact ⟨_, hA'.or hB', fun X M T v hM => or_congr (h X M T v hM) (h' X M T v hM)⟩

theorem imp (hA : DM e A) (hB : DM e B) : DM e (fun X M v => A X M v → B X M v) := by
  obtain ⟨A', hA', h⟩ := hA
  obtain ⟨B', hB', h'⟩ := hB
  exact ⟨_, hA'.imp hB', fun X M T v hM => imp_congr (h X M T v hM) (h' X M T v hM)⟩

theorem reindex (f : ℕ → ℕ) (hA : DM e A) : DM e (fun X M v => A X M (fun i => v (f i))) := by
  obtain ⟨A', hA', h⟩ := hA
  exact ⟨_, hA'.reindex f, fun X M T v hM => h X M T _ hM⟩

theorem allJ {J : Type} [Finite J] {A : J → ∀ X : Type, Sig S K G X → (ℕ → X) → Prop}
    (hA : ∀ j, DM e (A j)) : DM e (fun X M v => ∀ j, A j X M v) := by
  choose B hB h using hA
  exact ⟨_, DefB.allJ hB, fun X M T v hM => forall_congr' fun j => h j X M T v hM⟩

theorem exJ {J : Type} [Finite J] {A : J → ∀ X : Type, Sig S K G X → (ℕ → X) → Prop}
    (hA : ∀ j, DM e (A j)) : DM e (fun X M v => ∃ j, A j X M v) := by
  choose B hB h using hA
  exact ⟨_, DefB.exJ hB, fun X M T v hM => exists_congr fun j => h j X M T v hM⟩

theorem allLe {A : ℕ → ∀ X : Type, Sig S K G X → (ℕ → X) → Prop} (n : ℕ)
    (hA : ∀ j, DM e (A j)) : DM e (fun X M v => ∀ j ≤ n, A j X M v) :=
  (allJ (J := Fin (n + 1)) fun j => hA j).congr fun _ _ _ =>
    ⟨fun h j hj => h ⟨j, by omega⟩, fun h j => h j (by omega)⟩

theorem ex {A : ∀ X : Type, Sig S K G X → (ℕ → X) → X → Prop}
    (hA : DM e (fun X M v => A X M (fun i => v (i + 1)) (v 0))) :
    DM e (fun X M v => ∃ x, A X M v x) := by
  obtain ⟨B, hB, h⟩ := hA
  refine ⟨_, DefB.ex (A := fun X T v x => B X T (cons x v)) (hB.congr fun X T v => ?_),
    fun X M T v hM => exists_congr fun x => h X M T (cons x v) hM⟩
  rw [cons_eta]

theorem all {A : ∀ X : Type, Sig S K G X → (ℕ → X) → X → Prop}
    (hA : DM e (fun X M v => A X M (fun i => v (i + 1)) (v 0))) :
    DM e (fun X M v => ∀ x, A X M v x) :=
  (ex (A := fun X M v x => ¬ A X M v x) hA.not).not.congr fun _ _ _ => by simp

theorem allFun {n : ℕ} (d : K ≃ Fin n)
    {A : ∀ X : Type, Sig S K G X → (ℕ → X) → (K → X) → Prop}
    (hA : DM e (fun X M v => A X M (fun i => v (i + n)) (fun k => v (d k)))) :
    DM e (fun X M v => ∀ p : K → X, A X M v p) := by
  obtain ⟨B, hB, h⟩ := hA
  refine ⟨_, DefB.allFun d (A := fun X T v p => B X T (app d p v)) (hB.congr fun X T v => ?_),
    fun X M T v hM => forall_congr' fun p => ?_⟩
  · rw [app_eta]
  · rw [h X M T _ hM]
    simp only [app_hi, app_lo]

theorem sub {t : ∀ X : Type, Sig S K G X → (ℕ → X) → X}
    {A : ∀ X : Type, Sig S K G X → (ℕ → X) → X → Prop} (ht : DT e t)
    (hA : DM e (fun X M v => A X M (fun i => v (i + 1)) (v 0))) :
    DM e (fun X M v => A X M v (t X M v)) :=
  (ex (A := fun X M v y => t X M v = y ∧ A X M v y) (and ht hA)).congr fun _ _ _ => by simp

end DM

namespace DT

variable {e : Sig.Idx S K G ≃ Fin m} {t s : ∀ X : Type, Sig S K G X → (ℕ → X) → X}

theorem reindex (f : ℕ → ℕ) (ht : DT e t) : DT e (fun X M v => t X M (fun i => v (f i))) :=
  DM.reindex (cons 0 (fun i => f i + 1)) ht

theorem var (a : ℕ) : DT e (fun _ _ v => v a) :=
  ⟨_, DefB.eq (a + 1) 0, fun _ _ _ _ _ => Iff.rfl⟩

theorem bot : DT e (fun _ M _ => M.bot) :=
  (DM.rel .bot 0 0).congr fun _ _ _ => ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩

theorem org : DT e (fun _ M _ => M.org) :=
  (DM.rel .org 0 0).congr fun _ _ _ => ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩

theorem par (ht : DT e t) : DT e (fun X M v => M.par (t X M v)) :=
  DM.sub (A := fun _ M v y => M.par y = v 0) (ht.reindex (fun i => i + 1)) (DM.rel .par 0 1)

theorem tm (ht : DT e t) : DT e (fun X M v => M.tm (t X M v)) :=
  DM.sub (A := fun _ M v y => M.tm y = v 0) (ht.reindex (fun i => i + 1)) (DM.rel .tm 0 1)

theorem ptr (k : K) (ht : DT e t) : DT e (fun X M v => M.ptr k (t X M v)) :=
  DM.sub (A := fun _ M v y => M.ptr k y = v 0) (ht.reindex (fun i => i + 1)) (DM.rel (.ptr k) 0 1)

theorem iter (n : ℕ) (ht : DT e t) : DT e (fun X M v => M.par^[n] (t X M v)) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.par

end DT

namespace DM

variable {e : Sig.Idx S K G ≃ Fin m} {t s : ∀ X : Type, Sig S K G X → (ℕ → X) → X}

theorem isQ (ht : DT e t) : DM e (fun X M v => M.isQ (t X M v)) :=
  sub (A := fun _ M _ y => M.isQ y) ht ((rel .isQ 0 0).congr fun _ _ _ => and_iff_left rfl)

theorem isW (ht : DT e t) : DM e (fun X M v => M.isW (t X M v)) :=
  sub (A := fun _ M _ y => M.isW y) ht ((rel .isW 0 0).congr fun _ _ _ => and_iff_left rfl)

theorem isC (ht : DT e t) : DM e (fun X M v => M.isC (t X M v)) :=
  sub (A := fun _ M _ y => M.isC y) ht ((rel .isC 0 0).congr fun _ _ _ => and_iff_left rfl)

theorem lab (g : G) (ht : DT e t) : DM e (fun X M v => M.lab g (t X M v)) :=
  sub (A := fun _ M _ y => M.lab g y) ht ((rel (.lab g) 0 0).congr fun _ _ _ => and_iff_left rfl)

theorem st (s : S) (ht : DT e t) : DM e (fun X M v => M.st s (t X M v)) :=
  sub (A := fun _ M _ y => M.st s y) ht ((rel (.st s) 0 0).congr fun _ _ _ => and_iff_left rfl)

theorem lt (ht : DT e t) (hs : DT e s) : DM e (fun X M v => M.lt (t X M v) (s X M v)) :=
  sub (A := fun X M v y => M.lt y (s X M v)) ht
    (sub (A := fun _ M v y => M.lt (v 0) y) (hs.reindex (fun i => i + 1)) (rel .lt 1 0))

theorem eq (ht : DT e t) (hs : DT e s) : DM e (fun X M v => t X M v = s X M v) :=
  (sub (A := fun X M v y => t X M v = y) hs ht)

theorem below (ht : DT e t) (hs : DT e s) :
    DM e (fun X M v => M.below (t X M v) (s X M v)) :=
  (eq ht DT.bot).or (lt ht.tm hs)

theorem stepR [Finite K] [Finite G] {P : S → Instr S K G} {s s' : S}
    {p p' : K → ∀ X : Type, Sig S K G X → (ℕ → X) → X}
    {q : ∀ X : Type, Sig S K G X → (ℕ → X) → X}
    (hp : ∀ k, DT e (p k)) (hq : DT e q) (hp' : ∀ k, DT e (p' k)) :
    DM e (fun X M v => M.StepR P s (fun k => p k X M v) (q X M v) s' (fun k => p' k X M v)) := by
  cases h : P s <;> simp only [Sig.StepR, h]
  all_goals
  repeat' first
    | exact hp _
    | exact hq
    | exact hp' _
    | exact DT.var _
    | exact DT.bot
    | exact DT.org
    | apply DM.const
    | apply DT.par
    | apply DT.tm
    | apply DT.ptr
    | apply DM.isQ
    | apply DM.isW
    | apply DM.isC
    | apply DM.lt
    | apply DM.lab
    | apply DM.st
    | apply DM.below
    | apply DM.eq
    | apply DM.all
    | apply DM.ex
    | apply DM.allJ
    | apply DM.exJ
    | apply DM.and
    | apply DM.or
    | apply DM.not
    | apply DM.imp
    | intro _

theorem stk (l : List G) : ∀ {t : ∀ X : Type, Sig S K G X → (ℕ → X) → X}, DT e t →
    DM e (fun X M v => M.Stk l (t X M v)) := by
  induction l with
  | nil => exact fun ht => eq ht DT.bot
  | cons g l ih => exact fun ht => (lab g ht).and (ih ht.par)

end DM

/-- the fields of Ax as one conjunction -/
def AxC {X : Type} (M : Sig S K G X) (P : S → Instr S K G) (s0 : S) : Prop :=
  (∀ x, M.isQ x ∨ M.isW x ∨ M.isC x) ∧
  (∀ x, M.isQ x → ¬ M.isW x) ∧
  (∀ x, M.isQ x → ¬ M.isC x) ∧
  (∀ x, M.isW x → ¬ M.isC x) ∧
  (M.isW M.bot) ∧
  (M.isC M.org) ∧
  (∀ x, M.isQ x → M.par x = x) ∧
  (∀ x, M.isQ x → M.tm x = x) ∧
  (∀ k x, M.isQ x → M.ptr k x = x) ∧
  (∀ k x, M.isW x → M.ptr k x = x) ∧
  (M.par M.bot = M.bot) ∧
  (M.tm M.bot = M.bot) ∧
  (∀ g x, M.lab g x → M.isW x ∧ x ≠ M.bot) ∧
  (∀ x, M.isW x → x ≠ M.bot → ∃ g, M.lab g x) ∧
  (∀ g g' x, M.lab g x → M.lab g' x → g = g') ∧
  (∀ s x, M.st s x → M.isC x) ∧
  (∀ x, M.isC x → ∃ s, M.st s x) ∧
  (∀ s s' x, M.st s x → M.st s' x → s = s') ∧
  (∀ x y, M.lt x y → M.isQ x ∧ M.isQ y) ∧
  (∀ x, ¬ M.lt x x) ∧
  (∀ x y z, M.lt x y → M.lt y z → M.lt x z) ∧
  (∀ x y, M.isQ x → M.isQ y → M.lt x y ∨ x = y ∨ M.lt y x) ∧
  (∀ x y, M.lt x y → ∃ z, M.lt x z ∧ M.lt z y) ∧
  (∀ x, M.isQ x → ∃ y, M.lt x y) ∧
  (∀ x, M.isQ x → ∃ y, M.lt y x) ∧
  (∀ x, M.isW x → M.isW (M.par x)) ∧
  (∀ x, M.isW x → x ≠ M.bot → M.isQ (M.tm x) ∧ M.below (M.par x) (M.tm x)) ∧
  (∀ g w q, M.isW w → M.isQ q → M.below w q →
      ∃ n, M.isW n ∧ n ≠ M.bot ∧ M.par n = w ∧ M.lab g n ∧ M.tm n = q) ∧
  (∀ g n n', M.lab g n → M.lab g n' → M.par n = M.par n' → M.tm n = M.tm n' → n = n') ∧
  (∀ x, M.isC x → M.isC (M.par x)) ∧
  (∀ x, M.isC x → M.lt (M.tm x) (M.tm (M.par x))) ∧
  (∀ k x, M.isC x → M.isW (M.ptr k x) ∧ M.below (M.ptr k x) (M.tm x)) ∧
  (∀ s x, M.st s x → ∃ s', M.st s' (M.par x) ∧
      M.StepR P s (fun k => M.ptr k x) (M.tm x) s' (fun k => M.ptr k (M.par x))) ∧
  (∀ s s' d q (p : K → X), M.st s' d → M.lt q (M.tm d) →
      (∀ k, M.isW (p k) ∧ M.below (p k) q) → M.StepR P s p q s' (fun k => M.ptr k d) →
      ∃ c, M.st s c ∧ M.par c = d ∧ M.tm c = q ∧ ∀ k, M.ptr k c = p k) ∧
  (∀ s c c', M.st s c → M.st s c' → M.par c = M.par c' → M.tm c = M.tm c' →
      (∀ k, M.ptr k c = M.ptr k c') → c = c') ∧
  (∀ s q (p : K → X), M.isQ q → (∀ k, M.isW (p k) ∧ M.below (p k) q) →
      ∃ c, M.st s c ∧ M.tm c = q ∧ ∀ k, M.ptr k c = p k) ∧
  (M.st s0 M.org) ∧
  (∀ k, M.ptr k M.org = M.bot)

theorem ax_iff {X : Type} (M : Sig S K G X) (P : S → Instr S K G) (s0 : S) :
    AxC M P s0 ↔ M.Ax P s0 :=
  ⟨fun ⟨hsort, hnQW, hnQC, hnWC, hbotW, horgC, hparQ, htmQ, hptrQ, hptrW, hparbot, htmbot, hlabW, hlabex, hlabuniq, hstC, hstex, hstuniq, hltQ, hirr, htrans, htri, hdense, hnomax, hnomin, hparW, htmW, hnodeex, hnodeuniq, hparC, htmC, hptrC, hstep, hconfex, hconfuniq, htopex, horgst, horgptr⟩ =>
    ⟨hsort, hnQW, hnQC, hnWC, hbotW, horgC, hparQ, htmQ, hptrQ, hptrW, hparbot, htmbot, hlabW, hlabex, hlabuniq, hstC, hstex, hstuniq, hltQ, hirr, htrans, htri, hdense, hnomax, hnomin, hparW, htmW, hnodeex, hnodeuniq, hparC, htmC, hptrC, hstep, hconfex, hconfuniq, htopex, horgst, horgptr⟩,
   fun h => ⟨h.sort, h.nQW, h.nQC, h.nWC, h.botW, h.orgC, h.parQ, h.tmQ, h.ptrQ, h.ptrW, h.parbot, h.tmbot, h.labW, h.labex, h.labuniq, h.stC, h.stex, h.stuniq, h.ltQ, h.irr, h.trans, h.tri, h.dense, h.nomax, h.nomin, h.parW, h.tmW, h.nodeex, h.nodeuniq, h.parC, h.tmC, h.ptrC, h.step, h.confex, h.confuniq, h.topex, h.orgst, h.orgptr⟩⟩

set_option maxHeartbeats 4000000 in
theorem ax_DM [Fintype S] [Fintype K] [Fintype G] (e : Sig.Idx S K G ≃ Fin m)
    (P : S → Instr S K G) (s0 : S) : DM e (fun _ M _ => M.Ax P s0) := by
  refine DM.congr (A := fun _ M _ => AxC M P s0) ?_ fun _ M _ => ax_iff M P s0
  unfold AxC
  repeat' first
    | exact DT.var _
    | exact DT.bot
    | exact DT.org
    | apply DM.const
    | apply DT.par
    | apply DT.tm
    | apply DT.ptr
    | apply DM.isQ
    | apply DM.isW
    | apply DM.isC
    | apply DM.lt
    | apply DM.lab
    | apply DM.st
    | apply DM.stepR
    | apply DM.below
    | apply DM.eq
    | apply DM.all
    | apply DM.ex
    | apply DM.allFun (Fintype.equivFin K)
    | apply DM.allJ
    | apply DM.exJ
    | apply DM.and
    | apply DM.or
    | apply DM.not
    | apply DM.imp
    | intro _

theorem satM {e : Sig.Idx S K G ≃ Fin m} {X : Type} {T : Fin m → X → X → Prop} {M : Sig S K G X}
    (hM : Mt e T M) (hs : SatB m T) (φ : ℕ → ∀ X : Type, Sig S K G X → (ℕ → X) → X → Prop)
    (hφ : ∀ n, DM e (fun X M v => φ n X M (fun i => v (i + 1)) (v 0))) (u : ℕ → X)
    {C : ℕ → X → Prop} (hC : ∀ i x, φ i X M u x ↔ C i x)
    (h : ∀ n, ∃ x, ∀ i < n, C i x) : ∃ x, ∀ i, C i x := by
  choose B hB hBφ using hφ
  have key : ∀ i x, B i X T (cons x u) ↔ C i x := fun i x =>
    (hBφ i X M T (cons x u) hM).trans (hC i x)
  obtain ⟨x, hx⟩ := hs (fun n X T v x => B n X T (cons x v))
    (fun n => (hB n).congr fun X T v => by rw [cons_eta]) u
    (fun n => (h n).imp fun x hx i hi => (key i x).2 (hx i hi))
  exact ⟨x, fun i => (key i x).1 (hx i)⟩

/-- countably many parameters packed in a valuation -/
theorem pack {J X : Type} [Countable J] (o : X) :
    ∃ c : J → ℕ, ∀ w : J → X, ∃ u : ℕ → X, ∀ j, u (c j) = w j := by
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat J
  exact ⟨c, fun w => ⟨Function.extend c w fun _ => o, fun j => hc.extend_apply w _ j⟩⟩

theorem sat [Finite K] {e : Sig.Idx S K G ≃ Fin m} {X : Type} {T : Fin m → X → X → Prop}
    {M : Sig S K G X} (hM : Mt e T M) (hs : SatB m T) : M.Sat := by
  refine ⟨fun a b => ?_, fun g q F => ?_, fun s p q F => ?_⟩
  · obtain ⟨c, hc⟩ := pack (J := ℕ ⊕ ℕ) M.org
    obtain ⟨u, hu⟩ := hc (Sum.elim (fun i => (a i).getD M.org) (fun i => (b i).getD M.org))
    refine satM hM hs (fun i _ M v x => M.isQ x ∧
      ((a i).isSome = true → M.lt (v (c (.inl i))) x) ∧
      ((b i).isSome = true → M.lt x (v (c (.inr i))))) (fun i => ?_) u (fun i x => ?_)
    · exact (DM.isQ (DT.var 0)).and (((DM.const _).imp (DM.lt (DT.var _) (DT.var 0))).and
        ((DM.const _).imp (DM.lt (DT.var 0) (DT.var _))))
    · simp only [hu, Sig.cQ, Sum.elim_inl, Sum.elim_inr]
      cases a i <;> cases b i <;> simp
  · obtain ⟨c, hc⟩ := pack (J := ℕ ⊕ ℕ) M.org
    obtain ⟨u, hu⟩ := hc (Sum.elim q F)
    refine satM hM hs (fun i _ M v x => M.lab (g i) (M.par^[i] x) ∧
      M.tm (M.par^[i] x) = v (c (.inl i)) ∧
      ∀ j ≤ i, ∀ i' ≤ i, M.par^[i'] x ≠ v (c (.inr j))) (fun i => ?_) u (fun i x => ?_)
    · exact (DM.lab _ (DT.iter i (DT.var 0))).and ((DM.eq (DT.iter i (DT.var 0)).tm (DT.var _)).and
        (DM.allLe i fun j => DM.allLe i fun i' => (DM.eq (DT.iter i' (DT.var 0)) (DT.var _)).not))
    · simp only [hu, Sig.cW, Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨c, hc⟩ := pack (J := (ℕ ⊕ ℕ) ⊕ (ℕ × K)) M.org
    obtain ⟨u, hu⟩ := hc (Sum.elim (Sum.elim q F) (fun z => p z.1 z.2))
    refine satM hM hs (fun i _ M v x => M.st (s i) (M.par^[i] x) ∧
      M.tm (M.par^[i] x) = v (c (.inl (.inl i))) ∧
      (∀ k, M.ptr k (M.par^[i] x) = v (c (.inr (i, k)))) ∧
      ∀ j ≤ i, ∀ i' ≤ i, M.par^[i'] x ≠ v (c (.inl (.inr j)))) (fun i => ?_) u (fun i x => ?_)
    · exact (DM.st _ (DT.iter i (DT.var 0))).and ((DM.eq (DT.iter i (DT.var 0)).tm (DT.var _)).and
        ((DM.allJ fun k => DM.eq (DT.ptr k (DT.iter i (DT.var 0))) (DT.var _)).and
        (DM.allLe i fun j => DM.allLe i fun i' => (DM.eq (DT.iter i' (DT.var 0)) (DT.var _)).not)))
    · simp only [hu, Sig.cC, Sum.elim_inl, Sum.elim_inr]

end Fo

theorem ax_def {S K G : Type} [Fintype S] [Fintype K] [Fintype G] (P : S → Instr S K G) (s0 : S)
    {m : ℕ} (e : Sig.Idx S K G ≃ Fin m) :
    DefB m (fun X Rel _ => ∃ M : Sig S K G X, M.Ax P s0 ∧ ∀ i x y, Rel (e i) x y ↔ M.Rel i x y) :=
  (Fo.ax_DM e P s0).toB.congr fun _ _ _ => exists_congr fun _ => and_comm

theorem reads_def {S K G : Type} [Fintype S] [Fintype K] [Fintype G] (P : S → Instr S K G) (s0 : S)
    {m : ℕ} (e : Sig.Idx S K G ≃ Fin m) (n : ℕ) (c : Cfg S K G) :
    DefB m (fun X Rel _ => ∃ M : Sig S K G X,
      (M.Ax P s0 ∧ ∀ i x y, Rel (e i) x y ↔ M.Rel i x y) ∧
      M.st c.1 (M.par^[n] M.org) ∧ ∀ k, M.Stk (c.2 k) (M.ptr k (M.par^[n] M.org))) :=
  ((Fo.ax_DM e P s0).and ((Fo.DM.st c.1 (Fo.DT.iter n Fo.DT.org)).and
    (Fo.DM.allJ fun k => Fo.DM.stk (c.2 k) (Fo.DT.ptr k (Fo.DT.iter n Fo.DT.org))))).toB.congr
    fun _ _ _ => exists_congr fun _ =>
      ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

theorem sat_def {S K G : Type} [Fintype S] [Fintype K] [Fintype G] (P : S → Instr S K G) (s0 : S)
    {m : ℕ} (e : Sig.Idx S K G ≃ Fin m) {X : Type} (Rel : Fin m → X → X → Prop) (M : Sig S K G X)
    (_h : M.Ax P s0) (hM : ∀ i x y, Rel (e i) x y ↔ M.Rel i x y) (hs : SatB m Rel) : M.Sat :=
  Fo.sat (e := e) hM hs

theorem sig_unique {S K G X : Type} {P : S → Instr S K G} {s0 : S} (M M' : Sig S K G X)
    (_h : M.Ax P s0) (_h' : M'.Ax P s0) (hR : ∀ i x y, M.Rel i x y ↔ M'.Rel i x y) : M = M' := by
  have un : ∀ {p p' : X → Prop}, (∀ x y, p x ∧ x = y ↔ p' x ∧ x = y) → p = p' := fun h =>
    funext fun x => propext (by simpa using h x x)
  have fn : ∀ {f f' : X → X}, (∀ x y, f x = y ↔ f' x = y) → f = f' := fun h =>
    funext fun x => ((h x _).1 rfl).symm
  have h1 := un (hR .isQ)
  have h2 := un (hR .isW)
  have h3 := un (hR .isC)
  have h4 : M.lt = M'.lt := funext fun x => funext fun y => propext (hR .lt x y)
  have h5 : M.bot = M'.bot := ((hR .bot M.bot M.bot).1 ⟨rfl, rfl⟩).1
  have h6 : M.org = M'.org := ((hR .org M.org M.org).1 ⟨rfl, rfl⟩).1
  have h7 := fn (hR .par)
  have h8 := fn (hR .tm)
  have h9 : M.ptr = M'.ptr := funext fun k => fn (hR (.ptr k))
  have h10 : M.lab = M'.lab := funext fun g => un (hR (.lab g))
  have h11 : M.st = M'.st := funext fun s => un (hR (.st s))
  cases M
  cases M'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

end CB


-- PART6
namespace CB
namespace Hist

theorem ref_ex {r : ℕ → ℕ → Prop} (h : CoRE r) : ∃ ref : ℕ → ℕ × ℕ → Bool, Primrec₂ ref ∧
    ∀ q : ℕ × ℕ, ¬ r q.1 q.2 ↔ ∃ k, ref k q = true := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h
  refine ⟨fun k q => (Nat.Partrec.Code.evaln k c (Encodable.encode q)).isSome, ?_, fun q => ?_⟩
  · refine Primrec.option_isSome.comp ?_
    exact Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd))
  · have hd : ¬ r q.1 q.2 ↔ (c.eval (Encodable.encode q)).Dom := by
      rw [hc]
      obtain ⟨a, b⟩ := q
      simp [Part.assert, Encodable.encode_prod_val]
    rw [hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hy
      exact ⟨k, Option.isSome_iff_exists.2 ⟨y, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
      exact ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

/-- consecutive label pairs, current label, unary counter -/
abbrev T := List (ℕ × ℕ) × ℕ × ℕ

def nxt (b : Bool) (s : T) : T :=
  bif b then (s.1, s.2.1, s.2.2 + 1) else ((s.2.2.unpair.1, s.2.1) :: s.1, s.2.2.unpair.1, 0)

def st (i : ℕ) (l : List Bool) : T := l.foldr nxt ([], i, 0)

theorem st_true (i l) : st i (true :: l) = ((st i l).1, (st i l).2.1, (st i l).2.2 + 1) := rfl

theorem st_false (i l) : st i (false :: l) =
    (((st i l).2.2.unpair.1, (st i l).2.1) :: (st i l).1, (st i l).2.2.unpair.1, 0) := rfl

theorem st_prim (i : ℕ) : Primrec (st i) := by
  have hs : Primrec fun p : List Bool × Bool × T => p.2.2 := Primrec.snd.comp Primrec.snd
  have h1 : Primrec fun p : List Bool × Bool × T => p.2.2.1 := Primrec.fst.comp hs
  have h2 : Primrec fun p : List Bool × Bool × T => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hs)
  have h3 : Primrec fun p : List Bool × Bool × T => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp hs)
  have h4 : Primrec fun p : List Bool × Bool × T => p.2.2.2.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp h3)
  have hn : Primrec₂ fun (_ : List Bool) (p : Bool × T) => nxt p.1 p.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (h1.pair (h2.pair (Primrec.succ.comp h3)))
      ((Primrec.list_cons.comp (h4.pair h2) h1).pair (h4.pair (Primrec.const 0)))
  exact Primrec.list_foldr Primrec.id (Primrec.const ([], i, 0)) hn

theorem st_mono (i : ℕ) {s l : List Bool} (h : s <:+ l) : ∀ q ∈ (st i s).1, q ∈ (st i l).1 := by
  obtain ⟨a, rfl⟩ := h
  intro q hq
  induction a with
  | nil => exact hq
  | cons b a ih =>
    cases b
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem st_rep (i n : ℕ) (l : List Bool) : st i (List.replicate n true ++ l) =
    ((st i l).1, (st i l).2.1, (st i l).2.2 + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, st_true, ih]; rfl

def code : Path → List Bool
  | [] => []
  | (j, m) :: p => false :: (List.replicate (Nat.pair j m) true ++ code p)

theorem st_code (t : Root) {p : Path} (h : Valid t p) :
    (∀ q ∈ (st t.i (code p)).1, t.r q.1 q.2) ∧ (st t.i (code p)).2 = (label t p, 0) := by
  induction h with
  | nil => exact ⟨fun q hq => by simp [code, st] at hq, rfl⟩
  | @extend p j m hv hr ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (st t.i (code p)).2.1 = label t p := by rw [h2]
    have h4 : (st t.i (code p)).2.2 = 0 := by rw [h2]
    simp only [code, st_false, st_rep, h3, h4, Nat.zero_add, Nat.unpair_pair, label]
    refine ⟨fun q hq => ?_, trivial⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hr
    · exact h1 q hq

def G (ref : ℕ → ℕ × ℕ → Bool) (i : ℕ) (l : List Bool) : Prop :=
  ∀ q ∈ (st i l).1, ∀ k ∈ List.range l.length, ref k q = false

theorem G_prim {ref : ℕ → ℕ × ℕ → Bool} (h : Primrec₂ ref) (i : ℕ) : PrimrecPred (G ref i) := by
  have h1 : PrimrecRel fun (k : ℕ) (q : ℕ × ℕ) => ref k q = false :=
    PrimrecRel.comp Primrec.eq h (Primrec.const false)
  have h2 : PrimrecRel fun (q : ℕ × ℕ) (L : List ℕ) => ∀ k ∈ L, ref k q = false :=
    h1.forall_mem_list.comp Primrec.snd Primrec.fst
  exact h2.forall_mem_list.comp (Primrec.fst.comp (st_prim i))
    (Primrec.list_range.comp Primrec.list_length)

theorem split_lt {N N' : ℕ} (h : N < N') (c : List Bool) :
    ∃ l, false :: l <:+ false :: (List.replicate N true ++ c) ∧
      true :: l <:+ false :: (List.replicate N' true ++ c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨List.replicate N true ++ c, List.suffix_rfl, false :: List.replicate d true, ?_⟩
  have e : N + d + 1 = d + (N + 1) := by omega
  rw [e, List.replicate_add, List.replicate_succ]
  simp

section Branch
variable {x : ℕ → List Bool} (hx : ∀ n, ∃ b, x (n+1) = b :: x n)
include hx

theorem x_suf (n d : ℕ) : x n <:+ x (n+d) := by
  induction d with
  | zero => exact List.suffix_rfl
  | succ d ih =>
    obtain ⟨b, hb⟩ := hx (n+d)
    rw [← Nat.add_assoc, hb]
    exact ih.trans (List.suffix_cons _ _)

theorem x_len (n : ℕ) : n ≤ (x n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨b, hb⟩ := hx n
    rw [hb, List.length_cons]
    omega

theorem next_false (i d : ℕ) : ∀ n, x (n+d+1) = false :: x (n+d) →
    ∃ k, x (k+1) = false :: x k ∧ (st i (x k)).2.1 = (st i (x n)).2.1 := by
  induction d with
  | zero => exact fun n h => ⟨n, h, rfl⟩
  | succ d ih =>
    intro n h
    obtain ⟨b, hb⟩ := hx n
    cases b
    · exact ⟨n, hb, rfl⟩
    · have e : n + (d + 1) = n + 1 + d := by omega
      rw [e] at h
      obtain ⟨k, hk, hs⟩ := ih (n+1) h
      refine ⟨k, hk, ?_⟩
      rw [hs, hb, st_true]

theorem ev_true {r : ℕ → ℕ → Prop} {ref : ℕ → ℕ × ℕ → Bool} {i : ℕ}
    (href : ∀ q : ℕ × ℕ, ¬ r q.1 q.2 ↔ ∃ k, ref k q = true)
    (hG : ∀ n, G ref i (x n)) {a : ℕ} (ha : Acc r a) : ∀ n, (st i (x n)).2.1 = a →
    ∃ n, ∀ d, x (n+d+1) = true :: x (n+d) := by
  induction ha with
  | intro a _ ih =>
    intro n hn
    by_contra hcon
    have h1 : ∃ d, x (n+d+1) = false :: x (n+d) := by
      by_contra h
      refine hcon ⟨n, fun d => ?_⟩
      obtain ⟨b, hb⟩ := hx (n+d)
      cases b
      · exact absurd ⟨d, hb⟩ h
      · exact hb
    obtain ⟨d, hd⟩ := h1
    obtain ⟨k, hk, hs⟩ := next_false hx i d n hd
    have hr : r (st i (x k)).2.2.unpair.1 a := by
      by_contra h
      obtain ⟨K, hK⟩ := (href ((st i (x k)).2.2.unpair.1, a)).1 h
      have hm : ((st i (x k)).2.2.unpair.1, a) ∈ (st i (x (k+1))).1 := by
        rw [hk, st_false, hs, hn]
        exact List.mem_cons_self
      have hl := x_len hx (k+1+K)
      have := hG (k+1+K) _ (st_mono i (x_suf hx (k+1) K) _ hm) K (List.mem_range.2 (by omega))
      rw [hK] at this
      exact Bool.noConfusion this
    exact hcon (ih _ hr (k+1) (by rw [hk, st_false]))

end Branch

theorem tail_sub (n : ℕ) (l : List Bool) : {x : ℕ → List Bool | (∀ n, ∃ b, x (n+1) = b :: x n) ∧
    x n = l ∧ ∀ d, x (n+d+1) = true :: x (n+d)}.Subsingleton := by
  rintro x ⟨hx, hxn, hxt⟩ y ⟨hy, hyn, hyt⟩
  have up : ∀ d, x (n+d) = y (n+d) := by
    intro d
    induction d with
    | zero => exact hxn.trans hyn.symm
    | succ d ih => rw [← Nat.add_assoc, hxt, hyt, ih]
  have down : ∀ d k, x (k+d) = y (k+d) → x k = y k := by
    intro d
    induction d with
    | zero => exact fun k h => h
    | succ d ih =>
      intro k h
      obtain ⟨b, hb⟩ := hx (k+d)
      obtain ⟨b', hb'⟩ := hy (k+d)
      rw [← Nat.add_assoc, hb, hb'] at h
      exact ih k (List.cons.inj h).2
  funext k
  refine down n k ?_
  rw [Nat.add_comm]
  exact up k

end Hist

open Hist in
theorem root_good (t : Root) : ∃ (good : List Bool → Bool) (code : Path → List Bool),
    Computable good ∧ good [] = true ∧
    {x : ℕ → List Bool | x 0 = [] ∧ (∀ n, ∃ b, x (n+1) = b :: x n) ∧ ∀ n, Ok good (x n)}.Countable ∧
    (∀ p, Valid t p → Ok good (code p)) ∧
    (∀ p j m, code p <:+ code ((j,m) :: p)) ∧
    (∀ p j m m', m ≠ m' → ∃ l, (true :: l <:+ code ((j,m)::p) ∧ false :: l <:+ code ((j,m')::p)) ∨
        (false :: l <:+ code ((j,m)::p) ∧ true :: l <:+ code ((j,m')::p))) := by
  obtain ⟨ref, hp, href⟩ := ref_ex t.effective
  obtain ⟨hD, hc⟩ := G_prim hp t.i
  refine ⟨fun l => decide (G ref t.i l), Hist.code, hc.to_comp, ?_, ?_, ?_, ?_, ?_⟩
  · exact decide_eq_true fun q hq => by simp [st] at hq
  · refine (Set.countable_iUnion fun n => Set.countable_iUnion fun l =>
      (tail_sub n l).countable).mono ?_
    rintro x ⟨h0, hx, hG⟩
    obtain ⟨n, hn⟩ := ev_true hx href (fun n => of_decide_eq_true (hG n _ List.suffix_rfl))
      t.acc 0 (by rw [h0]; rfl)
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x n, hx, rfl, hn⟩⟩
  · intro p hv s hs
    refine decide_eq_true fun q hq k _ => ?_
    have hr := (st_code t hv).1 q (st_mono t.i hs q hq)
    by_contra h
    exact (href q).2 ⟨k, by simpa using h⟩ hr
  · intro p j m
    exact (List.suffix_append _ _).trans (List.suffix_cons _ _)
  · intro p j m m' hm
    have hN : Nat.pair j m ≠ Nat.pair j m' := fun h => hm (Nat.pair_eq_pair.1 h).2
    rcases Nat.lt_or_gt_of_ne hN with h | h
    · obtain ⟨l, h1, h2⟩ := split_lt h (Hist.code p)
      exact ⟨l, Or.inr ⟨h1, h2⟩⟩
    · obtain ⟨l, h1, h2⟩ := split_lt h (Hist.code p)
      exact ⟨l, Or.inl ⟨h2, h1⟩⟩

end CB


-- PART5
namespace CB
namespace Top

theorem idx_finite (S K G : Type) [Finite S] [Finite K] [Finite G] : Finite (Sig.Idx S K G) := by
  let f : Sig.Idx S K G → Fin 8 ⊕ K ⊕ G ⊕ S := fun i => match i with
    | .isQ => .inl 0
    | .isW => .inl 1
    | .isC => .inl 2
    | .lt => .inl 3
    | .bot => .inl 4
    | .org => .inl 5
    | .par => .inl 6
    | .tm => .inl 7
    | .ptr k => .inr (.inl k)
    | .lab g => .inr (.inr (.inl g))
    | .st s => .inr (.inr (.inr s))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

theorem BF_reindex {m : ℕ} {I X X' : Type} (e : I ≃ Fin m) {R : I → X → X → Prop}
    {R' : I → X' → X' → Prop} {Q : Fin m → X → X → Prop} {Q' : Fin m → X' → X' → Prop}
    (h : ∀ i x y, Q (e i) x y ↔ R i x y) (h' : ∀ i x y, Q' (e i) x y ↔ R' i x y)
    (hb : BF R R') : BF Q Q' := by
  obtain ⟨F, hF, H⟩ := hb
  refine ⟨F, hF, fun E hE => ⟨fun x x' y y' hx hy =>
    ⟨((H E hE).1 x x' y y' hx hy).1, fun i => ?_⟩, (H E hE).2⟩⟩
  have := ((H E hE).1 x x' y y' hx hy).2 (e.symm i)
  rw [← h, ← h'] at this
  simpa using this

theorem reads_at {S K G X : Type} {P : S → Instr S K G} {s0 : S} {M : Sig S K G X}
    {r : ℕ → Cfg S K G} (h : M.Ax P s0) (hr : M.Reads r) (n : ℕ) (c : Cfg S K G) :
    (M.st c.1 (M.par^[n] M.org) ∧ ∀ k, M.Stk (c.2 k) (M.ptr k (M.par^[n] M.org))) ↔ r n = c := by
  constructor
  · intro hc
    have h2 : M.Reads (Function.update r n c) := by
      intro i
      by_cases hi : i = n
      · subst hi
        simpa using hc
      · rw [Function.update_of_ne hi]
        exact hr i
    have h3 := congrFun (reads_unique h hr h2) n
    simpa using h3
  · rintro rfl
    exact hr n

section Abstract
variable {X : Type} [TopologicalSpace X]

theorem survives [CompactSpace X] (t : Root) (W : Path → Set X) (hcl : ∀ p, IsClosed (W p))
    (hne : ∀ p, Valid t p → (W p).Nonempty) (hmono : ∀ p j m, W ((j,m)::p) ⊆ W p)
    (hdis : ∀ p j m m', m ≠ m' → Disjoint (W ((j,m)::p)) (W ((j,m')::p))) (a : Ordinal.{0}) :
    ∀ p, Valid t p → ∀ hp : Acc t.r (label t p), a ≤ hp.rank →
      (W p ∩ iteratedDerivedSet (univ : Set X) a).Nonempty := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro p hv _ _
    obtain ⟨x, hx⟩ := hne p hv
    exact ⟨x, hx, by simp⟩
  | add_one a ih =>
    intro p hv hp h
    have hr : a < hp.rank := Order.succ_le_iff.mp h
    have ex : ∃ j, ∃ hj : t.r j (label t p), a ≤ (hp.inv hj).rank := by
      by_contra! hno
      apply hr.not_ge
      rw [hp.rank_eq]
      exact Ordinal.iSup_le fun j => Order.succ_le_iff.mpr (hno _ j.property)
    obtain ⟨j, hj, hja⟩ := ex
    have hh : ∀ m : ℕ, (W ((j,m)::p) ∩ iteratedDerivedSet (univ : Set X) a).Nonempty :=
      fun m => ih ((j,m)::p) (hv.extend m hj) (hp.inv hj) hja
    choose f hf using hh
    have hinj : Function.Injective f := by
      intro m m' he
      by_contra hn
      exact disjoint_left.mp (hdis p j m m' hn) (hf m).1 (he ▸ (hf m').1)
    have hInf : (W p ∩ iteratedDerivedSet (univ : Set X) a).Infinite :=
      Set.infinite_of_injective_forall_mem hinj fun m => ⟨hmono p j m (hf m).1, (hf m).2⟩
    have hC := ((hcl p).inter (isClosed_iteratedDerivedSet isClosed_univ a)).isCompact
    obtain ⟨x, ⟨hx, hxa⟩, hacc⟩ := hInf.exists_accPt_of_subset_isCompact hC (Set.Subset.refl _)
    refine ⟨x, hx, ?_⟩
    rw [iteratedDerivedSet_succ]
    exact ⟨derivedSet_mono _ _ inter_subset_right hacc, hxa⟩
  | limit a ha ih =>
    intro p hv hp h
    rw [iteratedDerivedSet_limit ha]
    apply (hcl p).isCompact.inter_iInter_nonempty _
      (fun b => isClosed_iteratedDerivedSet isClosed_univ _)
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hmax⟩ := s.exists_max_image (fun b => b.val) hs
      obtain ⟨x, hx, hd⟩ := ih _ b.property p hv hp (b.property.le.trans h)
      exact ⟨x, hx, mem_iInter.mpr fun c => mem_iInter.mpr fun hc =>
        iteratedDerivedSet_antitone _ (hmax c hc) hd⟩
    · obtain ⟨x, hx⟩ := hne p hv
      exact ⟨x, hx, mem_iInter.mpr fun c => mem_iInter.mpr fun hc => (hs ⟨c, hc⟩).elim⟩

theorem no_countable [CompactSpace X] [T2Space X] {U D : Set X} (hU : IsClopen U)
    (hc : U.Countable) (hD : Perfect D) (hne : (U ∩ D).Nonempty) : False := by
  have hcpt : IsCompact (U ∩ D) := (hU.isClosed.inter hD.closed).isCompact
  have : CompactSpace ↥(U ∩ D) := isCompact_iff_compactSpace.mp hcpt
  have : Countable ↥(U ∩ D) := (hc.mono inter_subset_left).to_subtype
  have : Nonempty ↥(U ∩ D) := hne.to_subtype
  obtain ⟨y, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : ↥(U ∩ D) => ({y} : Set ↥(U ∩ D))) (fun y => isClosed_singleton)
    (Set.eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y, rfl⟩)
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ({y} : Set ↥(U ∩ D))))
  have hzO : (z : X) ∈ O := by
    have : z ∈ Subtype.val ⁻¹' O := by rw [hOe]; exact hz
    exact this
  obtain ⟨w, ⟨⟨hwO, hwU⟩, hwD⟩, hwz⟩ := preperfect_iff_nhds.mp hD.acc z.1 z.2.2 (O ∩ U)
    ((hO.inter hU.isOpen).mem_nhds ⟨hzO, z.2.1⟩)
  have h1 : (⟨w, hwU, hwD⟩ : ↥(U ∩ D)) ∈ interior ({y} : Set ↥(U ∩ D)) := by
    rw [← hOe]; exact hwO
  have h2 : (⟨w, hwU, hwD⟩ : ↥(U ∩ D)) = y := mem_singleton_iff.mp (interior_subset h1)
  have h3 : z = y := mem_singleton_iff.mp (interior_subset hz)
  exact hwz (congrArg Subtype.val (h2.trans h3.symm))

end Abstract

theorem V_suffix {Ω : Type} {V : List Bool → Set Ω} (hV : ∀ b l, V (b :: l) ⊆ V l)
    {l l' : List Bool} (h : l <:+ l') : V l' ⊆ V l := by
  obtain ⟨w, rfl⟩ := h
  induction w with
  | nil => exact Set.Subset.refl _
  | cons b w ih => exact (hV b _).trans ih

theorem V_countable {Ω : Type} {V : List Bool → Set Ω} {good : List Bool → Bool}
    (h0 : good [] = true)
    (hc : {x : ℕ → List Bool | x 0 = [] ∧ (∀ n, ∃ b, x (n+1) = b :: x n) ∧
      ∀ n, Ok good (x n)}.Countable)
    (hsplit : ∀ l, Ok good l → V l ⊆ V (true :: l) ∪ V (false :: l))
    (hbad : ∀ l, Ok good l.tail → ¬ Ok good l → (V l).Subsingleton)
    (hlim : ∀ x : ℕ → List Bool, x 0 = [] → (∀ n, ∃ b, x (n+1) = b :: x n) →
      (⋂ n, V (x n)).Subsingleton) : (V []).Countable := by
  have hsub : V [] ⊆ (⋃ x ∈ {x : ℕ → List Bool | x 0 = [] ∧ (∀ n, ∃ b, x (n+1) = b :: x n) ∧
      ∀ n, Ok good (x n)}, ⋂ n, V (x n)) ∪
      ⋃ l, ⋃ (_ : Ok good l.tail ∧ ¬ Ok good l), V l := by
    intro r hr
    by_cases hb : ∃ l, (Ok good l.tail ∧ ¬ Ok good l) ∧ r ∈ V l
    · obtain ⟨l, hl, hrl⟩ := hb
      exact Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hl, hrl⟩⟩)
    · left
      have hnext : ∀ l : {l : List Bool // Ok good l ∧ r ∈ V l},
          ∃ b, Ok good (b :: l.1) ∧ r ∈ V (b :: l.1) := by
        rintro ⟨l, hl, hrl⟩
        have hb' : ∀ b, r ∈ V (b :: l) → Ok good (b :: l) := by
          intro b hrb
          by_contra hn
          exact hb ⟨b :: l, ⟨hl, hn⟩, hrb⟩
        rcases hsplit l hl hrl with h | h
        · exact ⟨true, hb' _ h, h⟩
        · exact ⟨false, hb' _ h, h⟩
      choose nx hnx using hnext
      have hnil : Ok good [] := by
        intro s hs
        rw [List.suffix_nil.mp hs]
        exact h0
      let x : ℕ → {l : List Bool // Ok good l ∧ r ∈ V l} := fun n =>
        Nat.rec ⟨[], hnil, hr⟩ (fun _ l => ⟨nx l :: l.1, hnx l⟩) n
      refine mem_iUnion₂.mpr ⟨fun n => (x n).1, ⟨rfl, fun n => ⟨nx (x n), rfl⟩,
        fun n => (x n).2.1⟩, mem_iInter.mpr fun n => (x n).2.2⟩
  refine Set.Countable.mono hsub (Set.Countable.union ?_ ?_)
  · exact hc.biUnion fun x hx => (hlim x hx.1 hx.2.1).countable
  · exact Set.countable_iUnion fun l => Set.countable_iUnion fun h => (hbad l h.1 h.2).countable

/-- a property of runs which depends on finitely many configurations is open -/
theorem local_open {Y C : Type} [TopologicalSpace Y] {U : Set Y} {run : Y → ℕ → C}
    (ho : ∀ n c, IsOpen {x | x ∈ U ∧ run x n = c}) (Q : Set (ℕ → C)) (N : ℕ)
    (hQ : ∀ x ∈ U, ∀ y ∈ U, (∀ i ≤ N, run x i = run y i) → run x ∈ Q → run y ∈ Q) :
    IsOpen {x | x ∈ U ∧ run x ∈ Q} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxQ⟩
  have h1 : (⋂ i ∈ Finset.range (N+1), {y | y ∈ U ∧ run y i = run x i}) ∈ 𝓝 x := by
    refine (Filter.biInter_finset_mem _).mpr fun i _ => (ho i _).mem_nhds ⟨hx, rfl⟩
  filter_upwards [h1] with y hy
  have h2 : ∀ i ≤ N, y ∈ U ∧ run y i = run x i := fun i hi =>
    mem_iInter₂.mp hy i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hyU : y ∈ U := (h2 0 (Nat.zero_le _)).1
  exact ⟨hyU, hQ x hx y hyU (fun i hi => (h2 i hi).2.symm) hxQ⟩

end Top

theorem space_of_runs {S K G : Type} [Fintype S] [Fintype K] [Fintype G] [DecidableEq K]
    (P : S → Instr S K G) (s0 : S) :
    ∃ (U : Set Space) (run : Space → ℕ → Cfg S K G), IsClopen U ∧ (∀ x ∈ U, IsRun P s0 (run x)) ∧
      (∀ x ∈ U, ∀ y ∈ U, run x = run y → x = y) ∧ (∀ r, IsRun P s0 r → ∃ x ∈ U, run x = r) ∧
      ∀ n c, IsOpen {x | x ∈ U ∧ run x n = c} := by
  classical
  have := Top.idx_finite S K G
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Sig.Idx S K G)
  obtain ⟨U, hU, hUm, hUx⟩ := clopen_of_DefB (ax_def P s0 e)
  choose Z hZ hZm _ using fun (n : ℕ) (c : Cfg S K G) => clopen_of_DefB (reads_def P s0 e n c)
  have hex : ∀ x : Space, ∃ r : ℕ → Cfg S K G, x ∈ U →
      ∃ (X : Type) (_ : Nonempty X) (Rel : Fin m → X → X → Prop) (M : Sig S K G X),
        x = ptm Rel ∧ M.Ax P s0 ∧ (∀ i x y, Rel (e i) x y ↔ M.Rel i x y) ∧ M.Sat ∧
        IsRun P s0 r ∧ M.Reads r := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨X, hX, Rel, he, ⟨M, hM, hR⟩, hs⟩ := hUx x hx
      obtain ⟨r, hr, hrr⟩ := reads_exists M hM
      exact ⟨r, fun _ => ⟨X, hX, Rel, M, he, hM, hR, sat_def P s0 e Rel M hM hR hs, hr, hrr⟩⟩
    · exact ⟨fun _ => (s0, fun _ => []), fun h => (hx h).elim⟩
  choose run hrun using hex
  have hat : ∀ (X : Type) (_ : Nonempty X) (Rel : Fin m → X → X → Prop) (M : Sig S K G X)
      (r : ℕ → Cfg S K G), M.Ax P s0 → (∀ i x y, Rel (e i) x y ↔ M.Rel i x y) → M.Reads r →
      ∀ n c, ptm Rel ∈ Z n c ↔ r n = c := by
    intro X _ Rel M r hM hR hr n c
    rw [hZm n c X Rel, ← Top.reads_at hM hr n c]
    constructor
    · rintro ⟨M', ⟨hM', hR'⟩, h⟩
      have : M' = M := sig_unique M' M hM' hM fun i x y => (hR' i x y).symm.trans (hR i x y)
      subst this
      exact h
    · intro h
      exact ⟨M, ⟨hM, hR⟩, h⟩
  have hrunZ : ∀ x ∈ U, ∀ n c, x ∈ Z n c ↔ run x n = c := by
    intro x hx n c
    obtain ⟨X, hX, Rel, M, he, hM, hR, _, _, hr⟩ := hrun x hx
    have h := hat X hX Rel M (run x) hM hR hr n c
    rwa [← he] at h
  refine ⟨U, run, hU, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨X, hX, Rel, M, he, hM, hR, _, hr, _⟩ := hrun x hx
    exact hr
  · intro x hx y hy hxy
    obtain ⟨X, hX, Rel, M, he, hM, hR, hs, _, hr⟩ := hrun x hx
    obtain ⟨X', hX', Rel', M', he', hM', hR', hs', _, hr'⟩ := hrun y hy
    rw [← hxy] at hr'
    rw [he, he']
    exact pt_BF (Top.BF_reindex e hR hR' (bf hM hM' hs hs' hr hr'))
  · intro r hr
    obtain ⟨X, M, hM, hMr⟩ := exists_model r hr
    have : Nonempty X := ⟨M.bot⟩
    let Rel : Fin m → X → X → Prop := fun i => M.Rel (e.symm i)
    have hR : ∀ i x y, Rel (e i) x y ↔ M.Rel i x y := by
      intro i x y
      simp [Rel]
    have hx : ptm Rel ∈ U := (hUm X Rel).mpr ⟨M, hM, hR⟩
    refine ⟨ptm Rel, hx, funext fun n => ?_⟩
    exact (hrunZ _ hx n (r n)).mp ((hat X _ Rel M r hM hR hMr n (r n)).mpr rfl)
  · intro n c
    have : {x | x ∈ U ∧ run x n = c} = U ∩ Z n c := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, (hrunZ x hx n c).mpr h⟩
      · rintro ⟨hx, h⟩
        exact ⟨hx, (hrunZ x hx n c).mp h⟩
    rw [this]
    exact hU.isOpen.inter (hZ n c).isOpen

theorem lower (t : Root) (good : List Bool → Bool) (hg : Computable good) (h0 : good [] = true)
    (hc : {x : ℕ → List Bool | x 0 = [] ∧ (∀ n, ∃ b, x (n+1) = b :: x n) ∧
      ∀ n, Ok good (x n)}.Countable)
    (code : Path → List Bool) (hcode : ∀ p, Valid t p → Ok good (code p))
    (hsub : ∀ p j m, code p <:+ code ((j,m) :: p))
    (hdis : ∀ p j m m', m ≠ m' → ∃ l, (true :: l <:+ code ((j,m)::p) ∧
      false :: l <:+ code ((j,m')::p)) ∨ (false :: l <:+ code ((j,m)::p) ∧
      true :: l <:+ code ((j,m')::p)))
    (a : Ordinal.{0}) (ha : Perfect (iteratedDerivedSet (univ : Set Space) a)) :
    Order.succ t.acc.rank ≤ a := by
  obtain ⟨S, K, G, _, _, _, _, _, _, P, s0, V, hV0, hloc, hVne, hVmono, hVdis, hsplit, hbad, hlim⟩ :=
    machine good hg h0
  obtain ⟨U, run, hU, hrun, hinj, hsurj, hopen⟩ := space_of_runs P s0
  have hVrun : ∀ l, V l ⊆ {r | IsRun P s0 r} := fun l =>
    hV0 ▸ Top.V_suffix hVmono (List.nil_suffix (l := l))
  let W : Path → Set Space := fun p => {x | x ∈ U ∧ run x ∈ V (code p)}
  have hUc : U.Countable := by
    have h1 : (V []).Countable := Top.V_countable h0 hc hsplit hbad hlim
    refine Set.MapsTo.countable_of_injOn (f := run) (fun x hx => ?_)
      (fun x hx y hy h => hinj x hx y hy h) h1
    rw [hV0]
    exact hrun x hx
  have hWcl : ∀ p, IsClosed (W p) := by
    intro p
    obtain ⟨N, hN⟩ := hloc (code p)
    have h1 : IsOpen {x | x ∈ U ∧ run x ∈ (V (code p))ᶜ} :=
      Top.local_open hopen _ N fun x hx y hy hxy hn hyV =>
        hn (hN _ _ (hrun y hy) (hrun x hx) (fun i hi => (hxy i hi).symm) hyV)
    have h2 : W p = U ∩ {x | x ∈ U ∧ run x ∈ (V (code p))ᶜ}ᶜ := by
      ext x
      simp only [W, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_and, not_not]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
    rw [h2]
    exact hU.isClosed.inter h1.isClosed_compl
  have hWne : ∀ p, Valid t p → (W p).Nonempty := by
    intro p hp
    obtain ⟨r, hr⟩ := hVne _ (hcode p hp)
    obtain ⟨x, hx, rfl⟩ := hsurj r (hVrun _ hr)
    exact ⟨x, hx, hr⟩
  have hWmono : ∀ p j m, W ((j,m)::p) ⊆ W p := fun p j m x hx =>
    ⟨hx.1, Top.V_suffix hVmono (hsub p j m) hx.2⟩
  have hWdis : ∀ p j m m', m ≠ m' → Disjoint (W ((j,m)::p)) (W ((j,m')::p)) := by
    intro p j m m' hm
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨l, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hdis p j m m' hm
    · exact disjoint_left.mp (hVdis l) (Top.V_suffix hVmono h hx.2) (Top.V_suffix hVmono h' hx'.2)
    · exact disjoint_left.mp (hVdis l) (Top.V_suffix hVmono h' hx'.2) (Top.V_suffix hVmono h hx.2)
  refine Order.succ_le_iff.mpr (lt_of_not_ge fun hle => ?_)
  obtain ⟨x, hx, hxa⟩ := Top.survives t W hWcl hWne hWmono hWdis a [] .nil t.acc hle
  exact Top.no_countable hU hUc ha ⟨x, hx.1, hxa⟩

theorem CK_le (H : ∀ t : Root, ∃ (good : List Bool → Bool) (code : Path → List Bool),
      Computable good ∧ good [] = true ∧
      {x : ℕ → List Bool | x 0 = [] ∧ (∀ n, ∃ b, x (n+1) = b :: x n) ∧
        ∀ n, Ok good (x n)}.Countable ∧
      (∀ p, Valid t p → Ok good (code p)) ∧
      (∀ p j m, code p <:+ code ((j,m) :: p)) ∧
      (∀ p j m m', m ≠ m' → ∃ l, (true :: l <:+ code ((j,m)::p) ∧
        false :: l <:+ code ((j,m')::p)) ∨ (false :: l <:+ code ((j,m)::p) ∧
        true :: l <:+ code ((j,m')::p))))
    (a : Ordinal.{0}) (ha : Perfect (iteratedDerivedSet (univ : Set Space) a)) : CK ≤ a := by
  apply Ordinal.iSup_le
  intro t
  obtain ⟨good, code, hg, h0, hc, hcode, hsub, hdis⟩ := H t
  exact lower t good hg h0 hc code hcode hsub hdis a ha

end CB


theorem OMA.solution : type_of% @OMA.S_mo_235363.main := by
  constructor
  · obtain ⟨Q⟩ := Ranks.presented OMA.effectiveSyntax
    exact Ranks.upper Q
  · intro a ha
    exact CB.CK_le CB.root_good a ha

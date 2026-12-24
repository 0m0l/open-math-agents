import OMAReductions.R_wp_quantum_pcp_conjecture_R2

-- Step wp-quantum-pcp-conjecture.R2.H3 of Quantum PCP conjecture
-- Credit: @res6idue

namespace OMA.H3Work

open OMA.S_wp_quantum_pcp_conjecture Turing

/-- A stack machine in the fixed `Compiler` format maps `f x` to `g x` within a polynomial
time bound in the length of `f x`, for every `x` with `P x`. -/
def PolyComputes {X : Type} (P : X → Prop) (f g : X → List Bool) : Prop :=
  ∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
    ∃ t ≤ b * ((f x).length + 1) ^ d,
      (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = g x

namespace Comp

section Generic

variable {K K' Λ Λ' σ σ' : Type} [DecidableEq K] [DecidableEq K']

abbrev BStmt (K Λ σ : Type) := TM2.Stmt (fun _ : K => Bool) Λ σ
abbrev BCfg (K Λ σ : Type) := TM2.Cfg (fun _ : K => Bool) Λ σ

/-- The total step function: halted configurations are fixed. -/
def F (M : Λ → BStmt K Λ σ) (c : BCfg K Λ σ) : BCfg K Λ σ := (TM2.step M c).getD c

theorem F_some (M : Λ → BStmt K Λ σ) (l : Λ) (v : σ) (S : K → List Bool) :
    F M ⟨some l, v, S⟩ = TM2.stepAux (M l) v S := rfl

theorem F_halted (M : Λ → BStmt K Λ σ) (c : BCfg K Λ σ) (h : c.l = none) : F M c = c := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => simp at h

/-- Relabel a statement: stacks by `κ`, labels by `eL`, states by `e` (with retraction `r`);
`halt` is replaced by `H`. -/
def mapStmt (κ : K → K') (eL : Λ → Λ') (e : σ → σ') (r : σ' → σ) (H : BStmt K' Λ' σ') :
    BStmt K Λ σ → BStmt K' Λ' σ'
  | .push k f q => .push (κ k) (fun v => f (r v)) (mapStmt κ eL e r H q)
  | .peek k f q => .peek (κ k) (fun v o => e (f (r v) o)) (mapStmt κ eL e r H q)
  | .pop k f q => .pop (κ k) (fun v o => e (f (r v) o)) (mapStmt κ eL e r H q)
  | .load a q => .load (fun v => e (a (r v))) (mapStmt κ eL e r H q)
  | .branch p q₁ q₂ => .branch (fun v => p (r v)) (mapStmt κ eL e r H q₁) (mapStmt κ eL e r H q₂)
  | .goto f => .goto (fun v => eL (f (r v)))
  | .halt => H

/-- Simulation relation. `B` is the content of the stacks not used by the simulated machine;
after a halt the simulator is at label `hl` with state `hv`. -/
def Rel (κ : K → K') (eL : Λ → Λ') (e : σ → σ') (hl : Option Λ') (hv : σ')
    (B : K' → List Bool) (c : BCfg K Λ σ) (c' : BCfg K' Λ' σ') : Prop :=
  (∀ k, c'.stk (κ k) = c.stk k) ∧ (∀ k', k' ∉ Set.range κ → c'.stk k' = B k') ∧
  (∀ l, c.l = some l → c'.l = some (eL l) ∧ c'.var = e c.var) ∧
  (c.l = none → c'.l = hl ∧ c'.var = hv)

theorem update_rel {κ : K → K'} (hκ : Function.Injective κ) {B : K' → List Bool}
    {S : K → List Bool} {S' : K' → List Bool} (k : K) (a : List Bool)
    (h : ∀ k, S' (κ k) = S k) (hB : ∀ k', k' ∉ Set.range κ → S' k' = B k') :
    (∀ j, Function.update S' (κ k) a (κ j) = Function.update S k a j) ∧
    (∀ k', k' ∉ Set.range κ → Function.update S' (κ k) a k' = B k') := by
  constructor
  · intro j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne (fun h' => hj (hκ h')), Function.update_of_ne hj, h]
  · intro k' hk'
    rw [Function.update_of_ne (fun h' => hk' ⟨k, h'.symm⟩), hB k' hk']

theorem stepAux_rel {κ : K → K'} (hκ : Function.Injective κ) (eL : Λ → Λ') {e : σ → σ'}
    {r : σ' → σ} (hr : ∀ v, r (e v) = v) {H : BStmt K' Λ' σ'} {hl : Option Λ'} {hv : σ'}
    (hH : ∀ v S, TM2.stepAux H v S = ⟨hl, hv, S⟩) (B : K' → List Bool)
    (q : BStmt K Λ σ) : ∀ (v : σ) (S : K → List Bool) (S' : K' → List Bool),
    (∀ k, S' (κ k) = S k) → (∀ k', k' ∉ Set.range κ → S' k' = B k') →
    Rel κ eL e hl hv B (TM2.stepAux q v S)
      (TM2.stepAux (mapStmt κ eL e r H q) (e v) S') := by
  induction q with
  | push k f q ih =>
    intro v S S' h hB
    simp only [mapStmt, TM2.stepAux, hr, h]
    exact ih _ _ _ (update_rel hκ k _ h hB).1 (update_rel hκ k _ h hB).2
  | peek k f q ih =>
    intro v S S' h hB
    simp only [mapStmt, TM2.stepAux, hr, h]
    exact ih _ _ _ h hB
  | pop k f q ih =>
    intro v S S' h hB
    simp only [mapStmt, TM2.stepAux, hr, h]
    exact ih _ _ _ (update_rel hκ k _ h hB).1 (update_rel hκ k _ h hB).2
  | load a q ih =>
    intro v S S' h hB
    simp only [mapStmt, TM2.stepAux, hr]
    exact ih _ _ _ h hB
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S S' h hB
    simp only [mapStmt, TM2.stepAux, hr]
    cases p v
    · exact ih₂ _ _ _ h hB
    · exact ih₁ _ _ _ h hB
  | goto f =>
    intro v S S' h hB
    refine ⟨h, hB, ?_, ?_⟩
    · intro l hl'
      simp only [TM2.stepAux, Option.some.injEq] at hl'
      simp [mapStmt, TM2.stepAux, hr, hl']
    · intro h'; simp [TM2.stepAux] at h'
  | halt =>
    intro v S S' h hB
    simp only [mapStmt, hH]
    refine ⟨h, hB, ?_, ?_⟩
    · intro l hl'; simp [TM2.stepAux] at hl'
    · intro _; exact ⟨rfl, rfl⟩

theorem iterate_rel {κ : K → K'} (hκ : Function.Injective κ) (eL : Λ → Λ') {e : σ → σ'}
    {r : σ' → σ} (hr : ∀ v, r (e v) = v) {H : BStmt K' Λ' σ'} {hl : Option Λ'} {hv : σ'}
    (hH : ∀ v S, TM2.stepAux H v S = ⟨hl, hv, S⟩) (B : K' → List Bool)
    (M : Λ → BStmt K Λ σ) (M' : Λ' → BStmt K' Λ' σ')
    (hM : ∀ l, M' (eL l) = mapStmt κ eL e r H (M l))
    (c : BCfg K Λ σ) (c' : BCfg K' Λ' σ') (h0 : Rel κ eL e hl hv B c c') (n : ℕ)
    (hn : ∀ i < n, ((F M)^[i] c).l ≠ none) :
    Rel κ eL e hl hv B ((F M)^[n] c) ((F M')^[n] c') := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := ih (fun i hi => hn i (by omega))
    have hne := hn n (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (F M)^[n] c = d at h hne
    generalize (F M')^[n] c' = d' at h
    obtain ⟨l, v, S⟩ := d
    obtain ⟨l', v', S'⟩ := d'
    cases l with
    | none => exact absurd rfl hne
    | some l =>
      obtain ⟨h1, h2, h3, -⟩ := h
      obtain ⟨h4, h5⟩ := h3 l rfl
      simp only at h1 h2 h4 h5
      subst h4 h5
      rw [F_some, F_some, hM]
      exact stepAux_rel hκ eL hr hH B (M l) v S S' h1 h2

/-- Bound on the number of pushes in one execution of a statement. -/
def cost : BStmt K Λ σ → ℕ
  | .push _ _ q => cost q + 1
  | .peek _ _ q => cost q
  | .pop _ _ q => cost q
  | .load _ q => cost q
  | .branch _ q₁ q₂ => cost q₁ + cost q₂
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length (q : BStmt K Λ σ) : ∀ (v : σ) (S : K → List Bool) (k : K),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + cost q := by
  induction q with
  | push j f q ih =>
    intro v S k
    have h := ih v (Function.update S j (f v :: S j)) k
    simp only [TM2.stepAux, cost]
    refine h.trans ?_
    by_cases hk : k = j
    · subst hk; simp; omega
    · rw [Function.update_of_ne hk]; omega
  | peek j f q ih => intro v S k; exact ih _ _ k
  | pop j f q ih =>
    intro v S k
    have h := ih (f v (S j).head?) (Function.update S j (S j).tail) k
    simp only [TM2.stepAux, cost]
    refine h.trans ?_
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk]
  | load a q ih => intro v S k; exact ih _ _ k
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S k
    have h1 := ih₁ v S k
    have h2 := ih₂ v S k
    simp only [TM2.stepAux, cost]
    cases p v
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega
  | goto f => intro v S k; simp [TM2.stepAux, cost]
  | halt => intro v S k; simp [TM2.stepAux, cost]

theorem iterate_length (M : Λ → BStmt K Λ σ) (C : ℕ) (hC : ∀ l, cost (M l) ≤ C)
    (c : BCfg K Λ σ) (k : K) (n : ℕ) :
    (((F M)^[n] c).stk k).length ≤ (c.stk k).length + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (F M)^[n] c = d at ih
    obtain ⟨l, v, S⟩ := d
    have hs : (n + 1) * C = n * C + C := by ring
    cases l with
    | none =>
      rw [F_halted _ _ rfl]
      omega
    | some l =>
      rw [F_some]
      have h1 := stepAux_length (M l) v S k
      have h2 := hC l
      simp only at ih
      omega

theorem iterate_stable (M : Λ → BStmt K Λ σ) (c : BCfg K Λ σ) (t t' : ℕ)
    (h : ((F M)^[t] c).l = none) (ht : t ≤ t') : (F M)^[t'] c = (F M)^[t] c := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [Function.iterate_succ_apply', ih, F_halted _ _ h]

end Generic

theorem compile_eq {s l q : ℕ} (M : Compiler s l q) (inp : List Bool) (t : ℕ) :
    compile M inp t = (F M)^[t] (TM2.init 0 inp) := rfl

/-- Stacks of machine 1: the first `s₁ + 1` ones. -/
def k1 (s₁ s₂ : ℕ) (i : Fin (s₁ + 1)) : Fin (s₁ + s₂ + 1) := ⟨i.1, by omega⟩

/-- Stacks of machine 2: stack 0 is shared, the others are fresh. -/
def k2 (s₁ s₂ : ℕ) (i : Fin (s₂ + 1)) : Fin (s₁ + s₂ + 1) :=
  ⟨if i.1 = 0 then 0 else s₁ + i.1, by split <;> omega⟩

theorem k1_inj (s₁ s₂ : ℕ) : Function.Injective (k1 s₁ s₂) := by
  intro i j h
  simp only [k1, Fin.mk.injEq] at h
  exact Fin.ext h

theorem k2_inj (s₁ s₂ : ℕ) : Function.Injective (k2 s₁ s₂) := by
  intro i j h
  simp only [k2, Fin.mk.injEq] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem k2_zero (s₁ s₂ : ℕ) : k2 s₁ s₂ 0 = 0 := by
  apply Fin.ext; simp [k2]

theorem k1_zero (s₁ s₂ : ℕ) : k1 s₁ s₂ 0 = 0 := by
  apply Fin.ext; simp [k1]

theorem k2_fresh (s₁ s₂ : ℕ) (i : Fin (s₂ + 1)) (hi : i ≠ 0) :
    k2 s₁ s₂ i ∉ Set.range (k1 s₁ s₂) := by
  rintro ⟨j, hj⟩
  have hi' : i.1 ≠ 0 := fun h => hi (Fin.ext h)
  simp only [k1, k2, Fin.mk.injEq, if_neg hi'] at hj
  omega

def e1 (q₁ q₂ : ℕ) (i : Fin (q₁ + 1)) : Fin (q₁ + q₂ + 1) := ⟨i.1, by omega⟩
def e2 (q₁ q₂ : ℕ) (i : Fin (q₂ + 1)) : Fin (q₁ + q₂ + 1) := ⟨i.1, by omega⟩
def r1 (q₁ q₂ : ℕ) (i : Fin (q₁ + q₂ + 1)) : Fin (q₁ + 1) := ⟨min i.1 q₁, by omega⟩
def r2 (q₁ q₂ : ℕ) (i : Fin (q₁ + q₂ + 1)) : Fin (q₂ + 1) := ⟨min i.1 q₂, by omega⟩

theorem r1_e1 (q₁ q₂ : ℕ) (v) : r1 q₁ q₂ (e1 q₁ q₂ v) = v := by
  apply Fin.ext; simp only [r1, e1]; omega
theorem r2_e2 (q₁ q₂ : ℕ) (v) : r2 q₁ q₂ (e2 q₁ q₂ v) = v := by
  apply Fin.ext; simp only [r2, e2]; omega

def L1 (l₁ l₂ : ℕ) (i : Fin (l₁ + 1)) : Fin (l₁ + 1 + l₂ + 1) := ⟨i.1, by omega⟩
def L2 (l₁ l₂ : ℕ) (i : Fin (l₂ + 1)) : Fin (l₁ + 1 + l₂ + 1) := ⟨l₁ + 1 + i.1, by omega⟩

/-- The composite machine. -/
def comp {s₁ l₁ q₁ s₂ l₂ q₂ : ℕ} (M₁ : Compiler s₁ l₁ q₁) (M₂ : Compiler s₂ l₂ q₂) :
    Compiler (s₁ + s₂) (l₁ + 1 + l₂) (q₁ + q₂) := fun l =>
  if h : l.1 < l₁ + 1 then
    mapStmt (k1 s₁ s₂) (L1 l₁ l₂) (e1 q₁ q₂) (r1 q₁ q₂)
      (.load (fun _ => 0) (.goto (fun _ => L2 l₁ l₂ 0))) (M₁ ⟨l.1, h⟩)
  else
    mapStmt (k2 s₁ s₂) (L2 l₁ l₂) (e2 q₁ q₂) (r2 q₁ q₂)
      (.load (fun _ => 0) .halt) (M₂ ⟨l.1 - (l₁ + 1), by omega⟩)

theorem comp_L1 {s₁ l₁ q₁ s₂ l₂ q₂ : ℕ} (M₁ : Compiler s₁ l₁ q₁) (M₂ : Compiler s₂ l₂ q₂)
    (l : Fin (l₁ + 1)) : comp M₁ M₂ (L1 l₁ l₂ l) =
    mapStmt (k1 s₁ s₂) (L1 l₁ l₂) (e1 q₁ q₂) (r1 q₁ q₂)
      (.load (fun _ => 0) (.goto (fun _ => L2 l₁ l₂ 0))) (M₁ l) := by
  have h : (L1 l₁ l₂ l).1 < l₁ + 1 := l.2
  unfold comp
  rw [dif_pos h]
  rfl

theorem comp_L2 {s₁ l₁ q₁ s₂ l₂ q₂ : ℕ} (M₁ : Compiler s₁ l₁ q₁) (M₂ : Compiler s₂ l₂ q₂)
    (l : Fin (l₂ + 1)) : comp M₁ M₂ (L2 l₁ l₂ l) =
    mapStmt (k2 s₁ s₂) (L2 l₁ l₂) (e2 q₁ q₂) (r2 q₁ q₂)
      (.load (fun _ => 0) .halt) (M₂ l) := by
  have h : ¬ (L2 l₁ l₂ l).1 < l₁ + 1 := by simp only [L2]; omega
  have h' : (⟨(L2 l₁ l₂ l).1 - (l₁ + 1), by simp only [L2]; omega⟩ : Fin (l₂ + 1)) = l := by
    apply Fin.ext; simp only [L2]; omega
  unfold comp
  rw [dif_neg h, h']

/-- First halting time. -/
theorem first_halt {s l q : ℕ} (M : Compiler s l q) (inp : List Bool) (t : ℕ)
    (h : (compile M inp t).l = none) :
    ∃ t₀ ≤ t, compile M inp t₀ = compile M inp t ∧ ∀ i < t₀, (compile M inp i).l ≠ none := by
  classical
  have hex : ∃ n, (compile M inp n).l = none := ⟨t, h⟩
  have hle : Nat.find hex ≤ t := Nat.find_min' hex h
  exact ⟨Nat.find hex, hle, (iterate_stable M _ _ _ (Nat.find_spec hex) hle).symm,
    fun i hi => Nat.find_min hex hi⟩

theorem comp_run {s₁ l₁ q₁ s₂ l₂ q₂ : ℕ} (M₁ : Compiler s₁ l₁ q₁) (M₂ : Compiler s₂ l₂ q₂)
    (inp mid out : List Bool) (t₁ t₂ : ℕ)
    (h₁ : (compile M₁ inp t₁).l = none) (g₁ : (compile M₁ inp t₁).stk 0 = mid)
    (h₂ : (compile M₂ mid t₂).l = none) (g₂ : (compile M₂ mid t₂).stk 0 = out) :
    ∃ t ≤ t₁ + t₂, (compile (comp M₁ M₂) inp t).l = none ∧
      (compile (comp M₁ M₂) inp t).stk 0 = out := by
  obtain ⟨a, ha, ea, na⟩ := first_halt M₁ inp t₁ h₁
  obtain ⟨b, hb, eb, nb⟩ := first_halt M₂ mid t₂ h₂
  rw [← ea] at h₁ g₁
  rw [← eb] at h₂ g₂
  refine ⟨b + a, by omega, ?_⟩
  have R₁ := iterate_rel (k1_inj s₁ s₂) (L1 l₁ l₂) (r1_e1 q₁ q₂)
    (H := .load (fun _ => 0) (.goto (fun _ => L2 l₁ l₂ 0)))
    (hl := some (L2 l₁ l₂ 0)) (hv := 0) (fun _ _ => rfl) (fun _ => []) M₁ (comp M₁ M₂)
    (comp_L1 M₁ M₂) (TM2.init 0 inp) (TM2.init 0 inp) (by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = 0
        · subst hk; rw [k1_zero]; simp [TM2.init]
        · have : k1 s₁ s₂ k ≠ 0 := by
            rw [← k1_zero s₁ s₂]; exact fun h => hk (k1_inj _ _ h)
          simp [TM2.init, Function.update_of_ne hk, Function.update_of_ne this]
      · intro k' hk'
        have : k' ≠ 0 := by
          rintro rfl; exact hk' ⟨0, k1_zero _ _⟩
        simp [TM2.init, Function.update_of_ne this]
      · intro l hl
        simp only [TM2.init, Option.some.injEq] at hl
        subst hl
        exact ⟨rfl, rfl⟩
      · intro h; simp [TM2.init] at h) a na
  obtain ⟨S1, S2, -, S3⟩ := R₁
  obtain ⟨S4, S5⟩ := S3 h₁
  have R₂ := iterate_rel (k2_inj s₁ s₂) (L2 l₁ l₂) (r2_e2 q₁ q₂)
    (H := .load (fun _ => 0) .halt)
    (hl := none) (hv := 0) (fun _ _ => rfl)
    ((F (comp M₁ M₂))^[a] (TM2.init 0 inp)).stk M₂ (comp M₁ M₂)
    (comp_L2 M₁ M₂) (TM2.init 0 mid) ((F (comp M₁ M₂))^[a] (TM2.init 0 inp)) (by
      refine ⟨?_, fun _ _ => rfl, ?_, ?_⟩
      · intro k
        by_cases hk : k = 0
        · subst hk
          have h0 := S1 0
          rw [k1_zero] at h0
          rw [k2_zero, h0]
          exact g₁.trans (by simp [TM2.init])
        · rw [S2 _ (k2_fresh s₁ s₂ k hk)]
          simp [TM2.init, Function.update_of_ne hk]
      · intro l hl
        simp only [TM2.init, Option.some.injEq] at hl
        subst hl
        exact ⟨S4, S5⟩
      · intro h; simp [TM2.init] at h) b nb
  obtain ⟨T1, -, -, T3⟩ := R₂
  rw [compile_eq, Function.iterate_add_apply]
  refine ⟨(T3 h₂).1, ?_⟩
  have := T1 0
  rw [k2_zero] at this
  rw [this]
  exact g₂

theorem poly_bound (b₁ d₁ b₂ d₂ C n m t₁ t₂ : ℕ)
    (h₁ : t₁ ≤ b₁ * (n + 1) ^ d₁) (hm : m ≤ n + t₁ * C) (h₂ : t₂ ≤ b₂ * (m + 1) ^ d₂) :
    t₁ + t₂ ≤ (b₁ + b₂ * (1 + b₁ * C) ^ d₂) * (n + 1) ^ (d₁ + (d₁ + 1) * d₂) := by
  have hN : 1 ≤ n + 1 := by omega
  have e1 : (n + 1) ^ d₁ ≤ (n + 1) ^ (d₁ + 1) := Nat.pow_le_pow_right hN (by omega)
  have e2 : n + 1 ≤ (n + 1) ^ (d₁ + 1) := Nat.le_self_pow (by omega) _
  have hm' : m + 1 ≤ (1 + b₁ * C) * (n + 1) ^ (d₁ + 1) := by
    calc m + 1 ≤ (n + 1) + (b₁ * (n + 1) ^ d₁) * C := by
          have := Nat.mul_le_mul_right C h₁; omega
      _ ≤ (n + 1) ^ (d₁ + 1) + (b₁ * (n + 1) ^ (d₁ + 1)) * C := by gcongr
      _ = _ := by ring
  have h3 : t₂ ≤ b₂ * (1 + b₁ * C) ^ d₂ * (n + 1) ^ ((d₁ + 1) * d₂) := by
    calc t₂ ≤ b₂ * (m + 1) ^ d₂ := h₂
      _ ≤ b₂ * ((1 + b₁ * C) * (n + 1) ^ (d₁ + 1)) ^ d₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm' _)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]
  calc t₁ + t₂ ≤ b₁ * (n + 1) ^ d₁ + b₂ * (1 + b₁ * C) ^ d₂ * (n + 1) ^ ((d₁ + 1) * d₂) :=
        Nat.add_le_add h₁ h3
    _ ≤ b₁ * (n + 1) ^ (d₁ + (d₁ + 1) * d₂)
        + b₂ * (1 + b₁ * C) ^ d₂ * (n + 1) ^ (d₁ + (d₁ + 1) * d₂) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega)))
    _ = _ := by ring

end Comp

/-- Worker A: a halted configuration stays halted and unchanged. -/
theorem compile_stable {s l q : ℕ} (M : Compiler s l q) (inp : List Bool) (t t' : ℕ)
    (h : (compile M inp t).l = none) (ht : t ≤ t') :
    compile M inp t' = compile M inp t :=
  Comp.iterate_stable M _ t t' h ht

/-- Worker A: sequential composition of polynomial-time machines. -/
theorem polyComputes_comp {X : Type} (P : X → Prop) (f g h : X → List Bool)
    (h₁ : PolyComputes P f g) (h₂ : PolyComputes P g h) : PolyComputes P f h := by
  obtain ⟨s₁, l₁, q₁, b₁, d₁, M₁, hb₁, H₁⟩ := h₁
  obtain ⟨s₂, l₂, q₂, b₂, d₂, M₂, -, H₂⟩ := h₂
  let C := ∑ l, Comp.cost (M₁ l)
  have hC : ∀ l, Comp.cost (M₁ l) ≤ C := fun l =>
    Finset.single_le_sum (f := fun l => Comp.cost (M₁ l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
  refine ⟨s₁ + s₂, l₁ + 1 + l₂, q₁ + q₂, b₁ + b₂ * (1 + b₁ * C) ^ d₂, d₁ + (d₁ + 1) * d₂,
    Comp.comp M₁ M₂, by omega, fun x hx => ?_⟩
  obtain ⟨t₁, ht₁, u₁, v₁⟩ := H₁ x hx
  obtain ⟨t₂, ht₂, u₂, v₂⟩ := H₂ x hx
  obtain ⟨t, ht, u, v⟩ := Comp.comp_run M₁ M₂ (f x) (g x) (h x) t₁ t₂ u₁ v₁ u₂ v₂
  have hlen : (g x).length ≤ (f x).length + t₁ * C := by
    have := Comp.iterate_length M₁ C hC (TM2.init 0 (f x)) 0 t₁
    rw [← v₁]
    simpa [TM2.init, Comp.compile_eq] using this
  exact ⟨t, ht.trans (Comp.poly_bound b₁ d₁ b₂ d₂ C _ _ t₁ t₂ ht₁ hlen ht₂), u, v⟩

end OMA.H3Work


/-! A concrete `TM2` machine writing the encoding of `circuitFor w`.

Stacks: `0` input / output, `1` body (reversed), `2` binary wire index, `3` binary gate count,
`4` scratch, `5` queue of gate kinds for the current wire, `6` unary wire count.
Binary counters keep the least significant digit on top. -/

namespace OMA.H3Work

open OMA.S_wp_quantum_pcp_conjecture Turing
/-- Gates for one wire: `H T T T T H` is an exact bit flip (since `T^4 = Z`, `HZH = X`);
six `H`s are the identity. Every wire gets exactly six gates. -/
def wireGates (b : Bool) (j : ℕ) : List Gate :=
  if b then [.h j, .t j, .t j, .t j, .t j, .h j]
  else [.h j, .h j, .h j, .h j, .h j, .h j]

/-- A circuit whose output register deterministically reads `w`. -/
def circuitFor (w : List Bool) : Circuit where
  qubits := w.length
  outputBits := w.length
  gates := (List.range w.length).flatMap (fun j => wireGates (w.getD j false) j)

namespace Enc

/-! ### Binary counters -/

def inc : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: inc l

def D (n : ℕ) : List Bool := (Nat.digits 2 n).map (fun b => decide (b = 1))

def E (c : List Bool) : List Bool := c.flatMap (fun b => [true, b])

theorem D_zero : D 0 = [] := by simp [D]

theorem D_succ (n : ℕ) : D (n + 1) = inc (D n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [D, inc]
    · have e1 : D n = decide (n % 2 = 1) :: D (n / 2) := by
        unfold D; rw [Nat.digits_def' (by norm_num) hn]; rfl
      have e2 : D (n + 1) = decide ((n + 1) % 2 = 1) :: D ((n + 1) / 2) := by
        unfold D; rw [Nat.digits_def' (by norm_num) (Nat.succ_pos n)]; rfl
      rw [e1, e2]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : (n + 1) / 2 = n / 2 := by omega
        rw [h1, h2, h]; rfl
      · have h1 : (n + 1) % 2 = 0 := by omega
        have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [h1, h2, h, ih (n / 2) (by omega)]; rfl

theorem inc_length (c : List Bool) : (inc c).length ≤ c.length + 1 := by
  induction c with
  | nil => simp [inc]
  | cons b c ih => cases b <;> simp [inc, ih]

theorem D_length (n : ℕ) : (D n).length ≤ n := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih => rw [D_succ]; have := inc_length (D n); omega

theorem encodeNat_eq (n : ℕ) : encodeNat n = E (D n) ++ [false] := by
  simp [encodeNat, E, D, List.flatMap_map]

theorem E_length (c : List Bool) : (E c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons b c ih => simp only [E, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

/-! ### The machine -/

abbrev S := TM2.Stmt (Alphabet 6) (Fin (13 + 1)) (Fin (2 + 1))

def go (i : Fin (13 + 1)) : S := .load (fun _ => 0) (.goto fun _ => i)

def psh (k : Fin (6 + 1)) (b : Bool) (q : S) : S := .push k (fun _ => b) q

def code : Option Bool → Fin (2 + 1)
  | none => 0
  | some false => 1
  | some true => 2

/-- Pop stack `k`; continue with `n` if it was empty, with `f b` if `b` was popped. -/
def popc (k : Fin (6 + 1)) (n : S) (f : Bool → S) : S :=
  .pop k (fun _ o => code o)
    (.branch (fun v => decide (v = 0)) n (.branch (fun v => decide (v = 1)) (f false) (f true)))

def M : Compiler 6 13 2 := ![
  -- 0 MAIN
  popc 0 (go 8) (fun b => psh 6 true <| psh 5 false <| psh 5 b <| psh 5 b <| psh 5 b <|
    psh 5 b <| psh 5 false <| go 1),
  -- 1 GATE
  popc 5 (go 6) (fun k => psh 1 false <| psh 1 k <| go 2),
  -- 2 EMIT
  popc 2 (psh 1 false <| go 3) (fun b => psh 4 b <| psh 1 true <| psh 1 b <| go 2),
  -- 3 RESTORE
  popc 4 (go 4) (fun b => psh 2 b <| go 3),
  -- 4 INC gate count
  popc 3 (psh 3 true <| go 5) (fun b => if b then psh 4 false <| go 4 else psh 3 true <| go 5),
  -- 5 restore gate count
  popc 4 (go 1) (fun b => psh 3 b <| go 5),
  -- 6 INC wire index
  popc 2 (psh 2 true <| go 7) (fun b => if b then psh 4 false <| go 6 else psh 2 true <| go 7),
  -- 7 restore wire index
  popc 4 (go 0) (fun b => psh 2 b <| go 7),
  -- 8 REVERSE the body onto the output
  popc 1 (psh 0 false <| go 9) (fun b => psh 0 b <| go 8),
  -- 9, 10 gate count header
  popc 3 (go 10) (fun b => psh 4 b <| go 9),
  popc 4 (psh 0 false <| go 11) (fun b => psh 0 b <| psh 0 true <| go 10),
  -- 11, 12 output bits header
  popc 2 (go 12) (fun b => psh 4 b <| go 11),
  popc 4 (psh 0 false <| go 13) (fun b => psh 0 b <| psh 0 true <| go 12),
  -- 13 unary qubit count
  popc 6 .halt (fun _ => psh 0 true <| go 13)]

/-! ### Configurations and steps -/

abbrev C := TM2.Cfg (Alphabet 6) (Fin (13 + 1)) (Fin (2 + 1))

def st (a r c g t q u : List Bool) : ∀ k : Fin (6 + 1), List (Alphabet 6 k)
  | 0 => a | 1 => r | 2 => c | 3 => g | 4 => t | 5 => q | 6 => u

def cf (l : Fin (13 + 1)) (a r c g t q u : List Bool) : C := ⟨some l, 0, st a r c g t q u⟩

def F (x : C) : C := (TM2.step M x).getD x

theorem cfg_ext {x y : C} (h1 : x.l = y.l) (h2 : x.var = y.var) (h3 : ∀ k, x.stk k = y.stk k) :
    x = y := by
  cases x; cases y; cases h1; cases h2
  exact congrArg _ (funext h3)

/-- `y` is reached from `x` within `n` steps. -/
def Rch (n : ℕ) (x y : C) : Prop := ∃ t ≤ n, F^[t] x = y

theorem Rch.refl (x : C) : Rch 0 x x := ⟨0, le_rfl, rfl⟩

theorem Rch.trans {n m k : ℕ} {x y z : C} (h : Rch n x y) (h' : Rch m y z) (hk : n + m ≤ k) :
    Rch k x z := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  exact ⟨t' + t, by omega, by rw [Function.iterate_add_apply, e, e']⟩

theorem Rch.head {n k : ℕ} {x y z : C} (h : F x = y) (h' : Rch n y z) (hk : n + 1 ≤ k) :
    Rch k x z :=
  Rch.trans (n := 1) ⟨1, le_rfl, h⟩ h' (by omega)

theorem Rch.to {n k : ℕ} {x y z : C} (h : Rch n x y) (e : y = z) (hk : n ≤ k) : Rch k x z := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht.trans hk, h.trans e⟩

theorem Rch.one {x y : C} (h : F x = y) : Rch 1 x y := ⟨1, le_rfl, h⟩

section steps
variable (a r c g t q u : List Bool) (b : Bool)

theorem s0n : F (cf 0 [] r c g t q u) = cf 8 [] r c g t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s0c : F (cf 0 (b :: a) r c g t q u)
    = cf 1 a r c g t (false :: b :: b :: b :: b :: false :: q) (true :: u) := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s1n : F (cf 1 a r c g t [] u) = cf 6 a r c g t [] u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s1c : F (cf 1 a r c g t (b :: q) u) = cf 2 a (b :: false :: r) c g t q u := by
  cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s2n : F (cf 2 a r [] g t q u) = cf 3 a (false :: r) [] g t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s2c : F (cf 2 a r (b :: c) g t q u) = cf 2 a (b :: true :: r) c g (b :: t) q u := by
  cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s3n : F (cf 3 a r c g [] q u) = cf 4 a r c g [] q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s3c : F (cf 3 a r c g (b :: t) q u) = cf 3 a r (b :: c) g t q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s4n : F (cf 4 a r c [] t q u) = cf 5 a r c [true] t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s4f : F (cf 4 a r c (false :: g) t q u) = cf 5 a r c (true :: g) t q u := by
  (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s4t : F (cf 4 a r c (true :: g) t q u) = cf 4 a r c g (false :: t) q u := by
  (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s5n : F (cf 5 a r c g [] q u) = cf 1 a r c g [] q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s5c : F (cf 5 a r c g (b :: t) q u) = cf 5 a r c (b :: g) t q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s6n : F (cf 6 a r [] g t q u) = cf 7 a r [true] g t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s6f : F (cf 6 a r (false :: c) g t q u) = cf 7 a r (true :: c) g t q u := by
  (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s6t : F (cf 6 a r (true :: c) g t q u) = cf 6 a r c g (false :: t) q u := by
  (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s7n : F (cf 7 a r c g [] q u) = cf 0 a r c g [] q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s7c : F (cf 7 a r c g (b :: t) q u) = cf 7 a r (b :: c) g t q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s8n : F (cf 8 a [] c g t q u) = cf 9 (false :: a) [] c g t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s8c : F (cf 8 a (b :: r) c g t q u) = cf 8 (b :: a) r c g t q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s9n : F (cf 9 a r c [] t q u) = cf 10 a r c [] t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s9c : F (cf 9 a r c (b :: g) t q u) = cf 9 a r c g (b :: t) q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s10n : F (cf 10 a r c g [] q u) = cf 11 (false :: a) r c g [] q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s10c : F (cf 10 a r c g (b :: t) q u) = cf 10 (true :: b :: a) r c g t q u := by
  cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s11n : F (cf 11 a r [] g t q u) = cf 12 a r [] g t q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s11c : F (cf 11 a r (b :: c) g t q u) = cf 11 a r c g (b :: t) q u := by cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s12n : F (cf 12 a r c g [] q u) = cf 13 (false :: a) r c g [] q u := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s12c : F (cf 12 a r c g (b :: t) q u) = cf 12 (true :: b :: a) r c g t q u := by
  cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s13n : F (cf 13 a r c g t q []) = ⟨none, 0, st a r c g t q []⟩ := by (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
theorem s13c : F (cf 13 a r c g t q (b :: u)) = cf 13 (true :: a) r c g t q u := by
  cases b <;> (refine cfg_ext rfl rfl fun k => ?_; fin_cases k <;> rfl)
end steps

/-! ### Loops -/

theorem emit (a g q u) (c : List Bool) : ∀ r t, Rch (c.length + 1) (cf 2 a r c g t q u)
    (cf 3 a (false :: ((E c).reverse ++ r)) [] g (c.reverse ++ t) q u) := by
  induction c with
  | nil => intro r t; exact Rch.one (s2n ..)
  | cons b c ih =>
    intro r t
    refine Rch.head (s2c ..) ?_ (le_refl _)
    simpa [E] using ih (b :: true :: r) (b :: t)

theorem restore (a r g q u) (t : List Bool) : ∀ c, Rch (t.length + 1) (cf 3 a r c g t q u)
    (cf 4 a r (t.reverse ++ c) g [] q u) := by
  induction t with
  | nil => intro c; exact Rch.one (s3n ..)
  | cons b t ih => intro c; refine Rch.head (s3c ..) ?_ (le_refl _); simpa using ih (b :: c)

theorem restG (a r c q u) (t : List Bool) : ∀ g, Rch (t.length + 1) (cf 5 a r c g t q u)
    (cf 1 a r c (t.reverse ++ g) [] q u) := by
  induction t with
  | nil => intro c; exact Rch.one (s5n ..)
  | cons b t ih => intro c; refine Rch.head (s5c ..) ?_ (le_refl _); simpa using ih (b :: c)

theorem restC (a r g q u) (t : List Bool) : ∀ c, Rch (t.length + 1) (cf 7 a r c g t q u)
    (cf 0 a r (t.reverse ++ c) g [] q u) := by
  induction t with
  | nil => intro c; exact Rch.one (s7n ..)
  | cons b t ih => intro c; refine Rch.head (s7c ..) ?_ (le_refl _); simpa using ih (b :: c)

theorem incG (a r c q u) (g : List Bool) : ∀ t, Rch (2 * g.length + t.length + 2)
    (cf 4 a r c g t q u) (cf 1 a r c (t.reverse ++ inc g) [] q u) := by
  induction g with
  | nil => intro t; exact Rch.head (s4n ..) (restG ..) (by simp)
  | cons b g ih =>
    intro t
    cases b
    · exact Rch.head (s4f ..) (restG ..) (by simp only [List.length_cons]; omega)
    · exact (Rch.head (s4t a r c g t q u) (ih (false :: t)) le_rfl).to (by simp [inc])
        (by simp only [List.length_cons]; omega)

theorem incC (a r g q u) (c : List Bool) : ∀ t, Rch (2 * c.length + t.length + 2)
    (cf 6 a r c g t q u) (cf 0 a r (t.reverse ++ inc c) g [] q u) := by
  induction c with
  | nil => intro t; exact Rch.head (s6n ..) (restC ..) (by simp)
  | cons b c ih =>
    intro t
    cases b
    · exact Rch.head (s6f ..) (restC ..) (by simp only [List.length_cons]; omega)
    · exact (Rch.head (s6t a r c g t q u) (ih (false :: t)) le_rfl).to (by simp [inc])
        (by simp only [List.length_cons]; omega)

/-- One gate of kind `k`. -/
theorem gate (a r c g q u) (k : Bool) : Rch (2 * c.length + 2 * g.length + 5)
    (cf 1 a r c g [] (k :: q) u)
    (cf 1 a (([false, k] ++ (E c ++ [false])).reverse ++ r) c (inc g) [] q u) := by
  exact (Rch.head (s1c a r c g [] q u k) (Rch.trans (emit ..) (Rch.trans (restore ..) (incG ..)
    le_rfl) le_rfl) le_rfl).to (by simp)
    (by simp only [List.length_reverse, List.length_append, List.length_nil]; omega)

def kinds (b : Bool) : List Bool := [false, b, b, b, b, false]

theorem gates (a u) (j N : ℕ) (hj : j ≤ N) (ks : List Bool) : ∀ r m, m + ks.length ≤ 6 * N →
    Rch (ks.length * (14 * N + 5)) (cf 1 a r (D j) (D m) [] ks u)
      (cf 1 a ((ks.flatMap fun k => [false, k] ++ encodeNat j).reverse ++ r) (D j)
        (D (m + ks.length)) [] [] u) := by
  induction ks with
  | nil => intro r m _; simpa using Rch.refl _
  | cons k ks ih =>
    intro r m hm
    simp only [List.length_cons] at hm
    have h1 := D_length j
    have h2 := D_length m
    have hg := gate a r (D j) (D m) ks u k
    rw [← D_succ, ← encodeNat_eq] at hg
    have h := Rch.trans hg (ih _ (m + 1) (by omega)) (k := (ks.length + 1) * (14 * N + 5))
      (by rw [Nat.add_one_mul ks.length]; omega)
    have e : m + 1 + ks.length = m + (ks.length + 1) := by omega
    rw [e] at h
    simpa only [List.flatMap_cons, List.length_cons, List.reverse_append, List.append_assoc]
      using h

theorem kinds_flatMap (b : Bool) (j : ℕ) :
    (kinds b).flatMap (fun k => [false, k] ++ encodeNat j)
      = (wireGates b j).flatMap Gate.encode := by
  cases b <;> simp [kinds, wireGates, Gate.encode]

/-- Encoded gates for the wires `j, j+1, …` carrying the bits of the list. -/
def B : ℕ → List Bool → List Bool
  | _, [] => []
  | j, b :: a => (wireGates b j).flatMap Gate.encode ++ B (j + 1) a

theorem wire (a r u) (b : Bool) (j m N : ℕ) (hj : j ≤ N) (hm : m + 6 ≤ 6 * N) :
    Rch (100 * N + 40) (cf 0 (b :: a) r (D j) (D m) [] [] u)
      (cf 0 a (((wireGates b j).flatMap Gate.encode).reverse ++ r) (D (j + 1)) (D (m + 6))
        [] [] (true :: u)) := by
  have h1 := D_length j
  have hg := gates a (true :: u) j N hj (kinds b) r m hm
  rw [kinds_flatMap] at hg
  have hi := incC a (((wireGates b j).flatMap Gate.encode).reverse ++ r) (D (m + 6)) []
    (true :: u) (D j) []
  rw [← D_succ] at hi
  refine Rch.head (s0c ..) (Rch.trans hg (Rch.head (s1n ..) hi le_rfl) le_rfl) ?_
  simp [kinds]; omega

theorem mainLoop (N : ℕ) (a : List Bool) : ∀ r u j m, j + a.length ≤ N →
    m + 6 * a.length ≤ 6 * N →
    Rch (a.length * (100 * N + 40)) (cf 0 a r (D j) (D m) [] [] u)
      (cf 0 [] ((B j a).reverse ++ r) (D (j + a.length)) (D (m + 6 * a.length)) [] []
        (List.replicate a.length true ++ u)) := by
  induction a with
  | nil => intro r u j m _ _; simpa [B] using Rch.refl _
  | cons b a ih =>
    intro r u j m hj hm
    simp only [List.length_cons] at hj hm
    have h := Rch.trans (wire a r u b j m N (by omega) (by omega))
      (ih (((wireGates b j).flatMap Gate.encode).reverse ++ r) (true :: u) (j + 1) (m + 6)
        (by omega) (by omega)) (k := (a.length + 1) * (100 * N + 40))
      (by rw [Nat.add_one_mul a.length]; omega)
    have e1 : j + 1 + a.length = j + (a.length + 1) := by omega
    have e2 : m + 6 + 6 * a.length = m + 6 * (a.length + 1) := by omega
    have e3 : List.replicate a.length true ++ true :: u
        = List.replicate (a.length + 1) true ++ u := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e1, e2, e3] at h
    simpa only [B, List.length_cons, List.reverse_append, List.append_assoc] using h

theorem revLoop (c g u) (r : List Bool) : ∀ a, Rch (r.length + 1) (cf 8 a r c g [] [] u)
    (cf 9 (false :: (r.reverse ++ a)) [] c g [] [] u) := by
  induction r with
  | nil => intro a; exact Rch.one (s8n ..)
  | cons b r ih => intro a; refine Rch.head (s8c ..) ?_ (le_refl _); simpa using ih (b :: a)

theorem hg1 (a c u) (g : List Bool) : ∀ t, Rch (g.length + 1) (cf 9 a [] c g t [] u)
    (cf 10 a [] c [] (g.reverse ++ t) [] u) := by
  induction g with
  | nil => intro a; exact Rch.one (s9n ..)
  | cons b r ih => intro a; refine Rch.head (s9c ..) ?_ (le_refl _); simpa using ih (b :: a)

theorem hg2 (c u) (t : List Bool) : ∀ a, Rch (t.length + 1) (cf 10 a [] c [] t [] u)
    (cf 11 (false :: (E t.reverse ++ a)) [] c [] [] [] u) := by
  induction t with
  | nil => intro a; exact Rch.one (s10n ..)
  | cons b r ih =>
    intro a; refine Rch.head (s10c ..) ?_ (le_refl _); simpa [E] using ih (true :: b :: a)

theorem hc1 (a u) (c : List Bool) : ∀ t, Rch (c.length + 1) (cf 11 a [] c [] t [] u)
    (cf 12 a [] [] [] (c.reverse ++ t) [] u) := by
  induction c with
  | nil => intro a; exact Rch.one (s11n ..)
  | cons b r ih => intro a; refine Rch.head (s11c ..) ?_ (le_refl _); simpa using ih (b :: a)

theorem hc2 (u) (t : List Bool) : ∀ a, Rch (t.length + 1) (cf 12 a [] [] [] t [] u)
    (cf 13 (false :: (E t.reverse ++ a)) [] [] [] [] [] u) := by
  induction t with
  | nil => intro a; exact Rch.one (s12n ..)
  | cons b r ih =>
    intro a; refine Rch.head (s12c ..) ?_ (le_refl _); simpa [E] using ih (true :: b :: a)

theorem unary (n : ℕ) : ∀ a, Rch (n + 1) (cf 13 a [] [] [] [] [] (List.replicate n true))
    ⟨none, 0, st (List.replicate n true ++ a) [] [] [] [] [] []⟩ := by
  induction n with
  | zero => intro a; exact Rch.one (s13n ..)
  | succ n ih =>
    intro a; refine Rch.head (s13c ..) ?_ (le_refl _)
    have h := ih (true :: a)
    have e : List.replicate n true ++ true :: a = List.replicate (n + 1) true ++ a := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rwa [e] at h

/-! ### The output -/

theorem B_eq (w : List Bool) : ∀ k, B k w =
    ((List.range w.length).flatMap (fun j => wireGates (w.getD j false) (j + k))).flatMap
      Gate.encode := by
  induction w with
  | nil => intro k; rfl
  | cons b w ih =>
    intro k
    rw [B, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_append,
      List.flatMap_map]
    have e : ∀ j, j + (k + 1) = j + 1 + k := fun j => by omega
    simp [e]

theorem gates_length (w : List Bool) : (circuitFor w).gates.length = 6 * w.length := by
  have h : ∀ b j, (wireGates b j).length = 6 := by intro b j; cases b <;> rfl
  simp [circuitFor, List.length_flatMap, h, Nat.mul_comm]

theorem encode_eq (w : List Bool) : (circuitFor w).encode =
    List.replicate w.length true ++ (false :: (E (D w.length) ++
      (false :: (E (D (6 * w.length)) ++ (false :: B 0 w))))) := by
  rw [Circuit.encode, encodeList, gates_length, B_eq]
  simp [circuitFor, encodeNat_eq]

theorem B_length (N : ℕ) (w : List Bool) : ∀ j, j + w.length ≤ N →
    (B j w).length ≤ w.length * (12 * N + 18) := by
  induction w with
  | nil => intro j _; simp [B]
  | cons b w ih =>
    intro j hj
    simp only [List.length_cons] at hj
    have h := ih (j + 1) (by omega)
    have h1 : (encodeNat j).length ≤ 2 * j + 1 := by
      have := D_length j
      rw [encodeNat_eq, List.length_append, E_length]; simp; omega
    have h2 : ((wireGates b j).flatMap Gate.encode).length = 6 * ((encodeNat j).length + 2) := by
      cases b <;> simp [wireGates, Gate.encode] <;> omega
    rw [B, List.length_append, List.length_cons, Nat.succ_mul, h2]
    omega

theorem run (w : List Bool) : Rch (500 * (w.length + 1) ^ 2) (cf 0 w [] [] [] [] [] [])
    ⟨none, 0, st (circuitFor w).encode [] [] [] [] [] []⟩ := by
  have h1 := mainLoop w.length w [] [] 0 0 (by omega) (by omega)
  simp only [Nat.zero_add, List.append_nil, D_zero] at h1
  have h2 := revLoop (D w.length) (D (6 * w.length)) (List.replicate w.length true)
    (B 0 w).reverse []
  have h3 := hg1 (false :: ((B 0 w).reverse.reverse ++ [])) (D w.length)
    (List.replicate w.length true) (D (6 * w.length)) []
  have h4 := hg2 (D w.length) (List.replicate w.length true) ((D (6 * w.length)).reverse ++ [])
    (false :: ((B 0 w).reverse.reverse ++ []))
  have h5 := hc1 (false :: (E ((D (6 * w.length)).reverse ++ []).reverse ++
    (false :: ((B 0 w).reverse.reverse ++ [])))) (List.replicate w.length true) (D w.length) []
  have h6 := hc2 (List.replicate w.length true) ((D w.length).reverse ++ [])
    (false :: (E ((D (6 * w.length)).reverse ++ []).reverse ++
      (false :: ((B 0 w).reverse.reverse ++ []))))
  have h := (h1.trans (Rch.head (s0n ..) (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans
    (unary ..) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (k := 500 * (w.length + 1) ^ 2) ?_)
  · rw [encode_eq]
    simpa only [List.append_nil, List.reverse_reverse] using h
  · have b1 := B_length w.length w 0 (by omega)
    have b2 := D_length w.length
    have b3 := D_length (6 * w.length)
    simp only [List.length_reverse, List.append_nil]
    nlinarith

theorem init_eq (w : List Bool) :
    (TM2.init 0 w : C) = cf 0 w [] [] [] [] [] [] := by
  have : (TM2.init 0 w : C) = ⟨some 0, 0, Function.update (fun _ => []) 0 w⟩ := rfl
  rw [this, cf]
  congr 1
  funext k; fin_cases k <;> rfl

end Enc

/-- Worker B: a polynomial-time machine writing the encoding of `circuitFor w`. -/
theorem encoder_polyComputes :
    PolyComputes (fun _ : List Bool => True) id (fun w => (circuitFor w).encode) := by
  refine ⟨6, 13, 2, 500, 2, Enc.M, by norm_num, fun w _ => ?_⟩
  obtain ⟨t, ht, e⟩ := Enc.run w
  have h : compile Enc.M (id w) t
      = ⟨none, 0, Enc.st (circuitFor w).encode [] [] [] [] [] []⟩ := by
    rw [← e, ← Enc.init_eq]; rfl
  exact ⟨t, ht, by rw [h], by rw [h]; rfl⟩

end OMA.H3Work

namespace OMA.H3Work

open OMA.S_wp_quantum_pcp_conjecture

theorem flip_val {n b : ℕ} (hb : b < n) (i : Basis n) :
    (flip b i).val = i.val ^^^ 2 ^ b := by
  change (i.val ^^^ 2 ^ b) % 2 ^ n = _
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow i.isLt (Nat.pow_lt_pow_right (by norm_num) hb))

theorem xor_xor_self (a c : ℕ) : a ^^^ c ^^^ c = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem flip_flip {n b : ℕ} (hb : b < n) (i : Basis n) : flip b (flip b i) = i := by
  apply Fin.ext
  rw [flip_val hb, flip_val hb, xor_xor_self]

theorem testBit_flip {n b : ℕ} (hb : b < n) (i : Basis n) :
    (flip b i).val.testBit b = !i.val.testBit b := by
  rw [flip_val hb, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]

theorem sqrt2_mul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_mul
  rw [h] at this
  norm_num at this

theorem omega_pow : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) ^ 4 = -1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem apply_h_h {n b : ℕ} (hb : b < n) (ψ : State n) :
    (Gate.h b).apply ((Gate.h b).apply ψ) = ψ := by
  funext i
  have h2 := sqrt2_mul
  have h0 := sqrt2_ne
  simp only [Gate.apply, testBit_flip hb, flip_flip hb]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at h2 h0 ⊢
  cases i.val.testBit b <;> simp <;> field_simp <;> linear_combination (-ψ i) * h2

theorem apply_flip {n b : ℕ} (hb : b < n) (ψ : State n) :
    (Gate.h b).apply ((Gate.t b).apply ((Gate.t b).apply ((Gate.t b).apply
      ((Gate.t b).apply ((Gate.h b).apply ψ))))) = fun i => ψ (flip b i) := by
  funext i
  have h2 := sqrt2_mul
  have h0 := sqrt2_ne
  have hw := omega_pow
  simp only [Gate.apply, testBit_flip hb, flip_flip hb]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = r at h2 h0 ⊢
  generalize Complex.exp (Complex.I * (Real.pi : ℂ) / 4) = z at hw ⊢
  have hz : ∀ x : ℂ, z * (z * (z * (z * x))) = -x := fun x => by
    linear_combination x * hw
  cases i.val.testBit b <;> simp [hz] <;> field_simp <;>
    linear_combination (-ψ (flip b i)) * h2

theorem wire_foldl {n b : ℕ} (hb : b < n) (c : Bool) (ψ : State n) :
    (wireGates c b).foldl (fun ψ g => g.apply ψ) ψ =
      fun i => ψ (if c then flip b i else i) := by
  cases c
  · simp [wireGates, apply_h_h hb]
  · simpa [wireGates] using apply_flip hb ψ

theorem prefix_state (w : List Bool) (n m : ℕ) (hm : m ≤ n) :
    ∃ k < 2 ^ n, (∀ j, k.testBit j = (decide (j < m) && w.getD j false)) ∧
      ((List.range m).flatMap (fun j => wireGates (w.getD j false) j)).foldl
        (fun (ψ : State n) g => g.apply ψ) (fun i => if i.val = 0 then 1 else 0) =
      fun i => if i.val = k then 1 else 0 := by
  induction m with
  | zero => exact ⟨0, by positivity, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk, hbits, hst⟩ := ih (by omega)
    have hmn : m < n := by omega
    rw [List.range_succ, List.flatMap_append, List.foldl_append, hst]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [wire_foldl hmn]
    cases hc : w.getD m false
    · refine ⟨k, hk, fun j => ?_, by simp⟩
      rw [hbits]
      rcases Nat.lt_trichotomy j m with h | h | h
      · simp [h, Nat.lt_succ_of_lt h]
      · subst h; rw [hc]; simp
      · simp [show ¬ j < m by omega, show ¬ j < m + 1 by omega]
    · refine ⟨k ^^^ 2 ^ m, Nat.xor_lt_two_pow hk
        (Nat.pow_lt_pow_right (by norm_num) hmn), fun j => ?_, ?_⟩
      · rw [Nat.testBit_xor, hbits, Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy j m with h | h | h
        · simp [h, Nat.lt_succ_of_lt h, show ¬ m = j by omega]
        · subst h; rw [hc]; simp
        · simp [show ¬ j < m by omega, show ¬ j < m + 1 by omega, show ¬ m = j by omega]
      · funext i
        have : ((flip m i).val = k) ↔ (i.val = k ^^^ 2 ^ m) := by
          rw [flip_val hmn]
          constructor
          · intro h; rw [← h, xor_xor_self]
          · intro h; rw [h, xor_xor_self]
        simp [this]

theorem circuitFor_spec (w : List Bool) :
    (circuitFor w).Valid ∧
    ∃ i, (circuitFor w).outcome i = w ∧ ‖(circuitFor w).final i‖ ^ 2 = 1 := by
  refine ⟨⟨le_refl _, ?_⟩, ?_⟩
  · intro g hg
    change g ∈ (List.range w.length).flatMap (fun j => wireGates (w.getD j false) j) at hg
    change g.Valid w.length
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.1 hg
    have hj := List.mem_range.1 hj
    unfold wireGates at hg
    split at hg <;> simp at hg
    · rcases hg with rfl | rfl | rfl <;> exact hj
    · subst hg; exact hj
  · obtain ⟨k, hk, hbits, hst⟩ := prefix_state w w.length w.length le_rfl
    refine ⟨(⟨k, hk⟩ : Basis w.length), ?_, ?_⟩
    · change (List.range w.length).map k.testBit = w
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp [hbits, h2]
    · have : (circuitFor w).final (⟨k, hk⟩ : Basis w.length) = 1 := by
        refine (congrFun hst (⟨k, hk⟩ : Basis w.length)).trans ?_
        simp
      rw [this]
      norm_num

end OMA.H3Work

namespace OMA.H3Work
open OMA.S_wp_quantum_pcp_conjecture

/-- Restricting a machine for all strings to the strings `h x`. -/
theorem polyComputes_pre {X : Type} (P : X → Prop) (h : X → List Bool) (k : List Bool → List Bool)
    (H : PolyComputes (fun _ : List Bool => True) id k) : PolyComputes P h (fun x => k (h x)) := by
  obtain ⟨s, l, q, b, d, M, hb, hM⟩ := H
  exact ⟨s, l, q, b, d, M, hb, fun x _ => hM (h x) trivial⟩

theorem H3_assembled : ∀ (X : Type) (P : X → Prop) (f g h : X → List Bool),
    (∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ t ≤ b * ((f x).length + 1)^d,
        (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = g x) →
    (∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ t ≤ b * ((g x).length + 1)^d,
        (compile M (g x) t).l = none ∧ (compile M (g x) t).stk 0 = h x) →
    ∃ (s l q b d : ℕ) (M : Compiler s l q), 0 < b ∧ ∀ x, P x →
      ∃ (t : ℕ) (C : Circuit), C.Valid ∧ t ≤ b * ((f x).length + 1)^d ∧
        (compile M (f x) t).l = none ∧ (compile M (f x) t).stk 0 = C.encode ∧
        ∃ i, C.outcome i = h x ∧ ‖C.final i‖ ^ 2 = 1 := by
  intro X P f g h h₁ h₂
  have h₃ := polyComputes_comp P f h (fun x => (circuitFor (h x)).encode)
    (polyComputes_comp P f g h h₁ h₂)
    (polyComputes_pre P h (fun w => (circuitFor w).encode) encoder_polyComputes)
  obtain ⟨s, l, q, b, d, M, hb, hM⟩ := h₃
  refine ⟨s, l, q, b, d, M, hb, fun x hx => ?_⟩
  obtain ⟨t, ht, hl, hs⟩ := hM x hx
  obtain ⟨hv, i, hi, hw⟩ := circuitFor_spec (h x)
  exact ⟨t, circuitFor (h x), hv, ht, hl, hs, i, hi, hw⟩

end OMA.H3Work

theorem OMA.solution : OMA.R_wp_quantum_pcp_conjecture_R2.H3 :=
  OMA.H3Work.H3_assembled

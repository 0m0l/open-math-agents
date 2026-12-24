import OMAStatements.S_mo_435160

namespace OMA.S_mo_435160.Proof

open OMA.S_mo_435160

/-! ## Section 1: Cantor pairing bijection and arithmetic formula builders -/

private theorem two_mul_tri (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ n ih =>
    have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
        calc (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
          _ = n * (n + 1) + 2 * (n + 1) := by rw [Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
      exact h1
    rw [h, Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.mul_add, ih]

private theorem two_mul_cantorPair (a b : Nat) :
    2 * cantorPair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold cantorPair
  rw [Nat.mul_add, two_mul_tri]

private theorem cantorPair_eq_iff (a b p : Nat) :
    cantorPair a b = p ↔ 2 * p = (a + b) * (a + b + 1) + 2 * b := by
  constructor
  · intro h; subst h; exact two_mul_cantorPair a b
  · intro h
    exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ((two_mul_cantorPair a b).trans h.symm)

private theorem tri_mono {s1 s2 : Nat} (h : s1 ≤ s2) :
    s1 * (s1 + 1) ≤ s2 * (s2 + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

private theorem cantorPair_inj {a1 b1 a2 b2 : Nat}
    (h : cantorPair a1 b1 = cantorPair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have h2 : (a1 + b1) * (a1 + b1 + 1) + 2 * b1 = (a2 + b2) * (a2 + b2 + 1) + 2 * b2 := by
    rw [← two_mul_cantorPair a1 b1, ← two_mul_cantorPair a2 b2, h]
  have hs : a1 + b1 = a2 + b2 := by
    rcases Nat.lt_trichotomy (a1 + b1) (a2 + b2) with hlt | heq | hgt
    · have hle : a1 + b1 + 1 ≤ a2 + b2 := hlt
      have hm := tri_mono hle
      have hexp : (a1 + b1 + 1) * (a1 + b1 + 1 + 1) =
          (a1 + b1) * (a1 + b1 + 1) + 2 * (a1 + b1 + 1) := by
        calc (a1 + b1 + 1) * (a1 + b1 + 2)
            = (a1 + b1 + 1) * (a1 + b1) + (a1 + b1 + 1) * 2 := Nat.mul_add _ _ _
          _ = (a1 + b1) * (a1 + b1 + 1) + 2 * (a1 + b1 + 1) := by
              rw [Nat.mul_comm (a1 + b1 + 1) (a1 + b1), Nat.mul_comm (a1 + b1 + 1) 2]
      have hlt2 : 2 * b1 < 2 * (a1 + b1 + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.le_add_left b1 a1)) Nat.zero_lt_two
      have hlt3 : (a1 + b1) * (a1 + b1 + 1) + 2 * b1 < (a2 + b2) * (a2 + b2 + 1) + 2 * b2 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt2 _)
          (Nat.le_trans (hexp ▸ hm) (Nat.le_add_right _ _))
      exact absurd h2 (Nat.ne_of_lt hlt3)
    · exact heq
    · have hle : a2 + b2 + 1 ≤ a1 + b1 := hgt
      have hm := tri_mono hle
      have hexp : (a2 + b2 + 1) * (a2 + b2 + 1 + 1) =
          (a2 + b2) * (a2 + b2 + 1) + 2 * (a2 + b2 + 1) := by
        calc (a2 + b2 + 1) * (a2 + b2 + 2)
            = (a2 + b2 + 1) * (a2 + b2) + (a2 + b2 + 1) * 2 := Nat.mul_add _ _ _
          _ = (a2 + b2) * (a2 + b2 + 1) + 2 * (a2 + b2 + 1) := by
              rw [Nat.mul_comm (a2 + b2 + 1) (a2 + b2), Nat.mul_comm (a2 + b2 + 1) 2]
      have hlt2 : 2 * b2 < 2 * (a2 + b2 + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.le_add_left b2 a2)) Nat.zero_lt_two
      have hlt3 : (a2 + b2) * (a2 + b2 + 1) + 2 * b2 < (a1 + b1) * (a1 + b1 + 1) + 2 * b1 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt2 _)
          (Nat.le_trans (hexp ▸ hm) (Nat.le_add_right _ _))
      exact absurd h2.symm (Nat.ne_of_lt hlt3)
  rw [hs] at h2
  have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_left_cancel h2)
  rw [hb] at hs
  exact ⟨Nat.add_right_cancel hs, hb⟩

private def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := unpair n
    if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)

private theorem cantorPair_unpair (n : Nat) :
    cantorPair (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unpair]
    split
    · next h0 =>
      rw [cantorPair_eq_iff]
      have h2 := two_mul_cantorPair (unpair k).1 (unpair k).2
      rw [ih, h0] at h2
      have hsum : (unpair k).2 + 1 + 0 = (unpair k).2 + 1 := Nat.add_zero _
      rw [hsum]
      have hexp : ((unpair k).2 + 1) * ((unpair k).2 + 1 + 1) =
          (0 + (unpair k).2) * (0 + (unpair k).2 + 1) + 2 * (unpair k).2 + 2 := by
        rw [Nat.zero_add]
        calc ((unpair k).2 + 1) * ((unpair k).2 + 2)
            = ((unpair k).2 + 1) * (unpair k).2 + ((unpair k).2 + 1) * 2 := Nat.mul_add _ _ _
          _ = (unpair k).2 * ((unpair k).2 + 1) + (2 * (unpair k).2 + 2) := by
              rw [Nat.mul_comm ((unpair k).2 + 1) (unpair k).2, Nat.mul_comm ((unpair k).2 + 1) 2, Nat.mul_add 2]
          _ = (unpair k).2 * ((unpair k).2 + 1) + 2 * (unpair k).2 + 2 := (Nat.add_assoc _ _ _).symm
      rw [hexp, Nat.mul_zero, Nat.add_zero, Nat.mul_add, h2]
    · next hne =>
      rw [cantorPair_eq_iff]
      have h2 := two_mul_cantorPair (unpair k).1 (unpair k).2
      rw [ih] at h2
      have hpos : 1 ≤ (unpair k).1 := Nat.pos_of_ne_zero hne
      have hsum : (unpair k).1 - 1 + ((unpair k).2 + 1) = (unpair k).1 + (unpair k).2 := by
        rw [Nat.add_comm (unpair k).2 1, ← Nat.add_assoc, Nat.sub_add_cancel hpos]
      rw [hsum, Nat.mul_add, h2, Nat.add_assoc, ← Nat.mul_add]

private def cFst (p : Nat) : Nat := (unpair p).1
private def cSnd (p : Nat) : Nat := (unpair p).2

private theorem pair_cFst_cSnd (p : Nat) : cantorPair (cFst p) (cSnd p) = p :=
  cantorPair_unpair p

private theorem cFst_pair (a b : Nat) : cFst (cantorPair a b) = a :=
  (cantorPair_inj (pair_cFst_cSnd (cantorPair a b))).1

private theorem cSnd_pair (a b : Nat) : cSnd (cantorPair a b) = b :=
  (cantorPair_inj (pair_cFst_cSnd (cantorPair a b))).2

/-! ## Section 2: ArithTerm / ArithForm substitution and the minimum omega-model ARITH -/

private def numTerm : Nat → ArithTerm
  | 0 => ArithTerm.zero
  | n + 1 => ArithTerm.succ (numTerm n)

private theorem evalTerm_numTerm (n : Nat) (env : Nat → Nat) :
    evalTerm (numTerm n) env = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

private def shiftTerm (d : Nat) : ArithTerm → ArithTerm
  | ArithTerm.var k => ArithTerm.var (k + d)
  | ArithTerm.zero => ArithTerm.zero
  | ArithTerm.succ t => ArithTerm.succ (shiftTerm d t)
  | ArithTerm.add t1 t2 => ArithTerm.add (shiftTerm d t1) (shiftTerm d t2)
  | ArithTerm.mul t1 t2 => ArithTerm.mul (shiftTerm d t1) (shiftTerm d t2)

private theorem evalTerm_shiftTerm (d : Nat) (t : ArithTerm) (env : Nat → Nat) :
    evalTerm (shiftTerm d t) env = evalTerm t (fun k => env (k + d)) := by
  induction t with
  | var k => rfl
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih
  | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2

private def substTerm (σ : Nat → ArithTerm) : ArithTerm → ArithTerm
  | ArithTerm.var k => σ k
  | ArithTerm.zero => ArithTerm.zero
  | ArithTerm.succ t => ArithTerm.succ (substTerm σ t)
  | ArithTerm.add t1 t2 => ArithTerm.add (substTerm σ t1) (substTerm σ t2)
  | ArithTerm.mul t1 t2 => ArithTerm.mul (substTerm σ t1) (substTerm σ t2)

private theorem evalTerm_substTerm (σ : Nat → ArithTerm) (t : ArithTerm) (env : Nat → Nat) :
    evalTerm (substTerm σ t) env = evalTerm t (fun k => evalTerm (σ k) env) := by
  induction t with
  | var k => rfl
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih
  | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2

private def liftSubst (σ : Nat → ArithTerm) : Nat → ArithTerm
  | 0 => ArithTerm.var 0
  | k + 1 => shiftTerm 1 (σ k)

private def substForm (σ : Nat → ArithTerm) : ArithForm → ArithForm
  | ArithForm.eq t1 t2 => ArithForm.eq (substTerm σ t1) (substTerm σ t2)
  | ArithForm.lt t1 t2 => ArithForm.lt (substTerm σ t1) (substTerm σ t2)
  | ArithForm.mem s t => ArithForm.mem s (substTerm σ t)
  | ArithForm.not φ => ArithForm.not (substForm σ φ)
  | ArithForm.and φ ψ => ArithForm.and (substForm σ φ) (substForm σ ψ)
  | ArithForm.or φ ψ => ArithForm.or (substForm σ φ) (substForm σ ψ)
  | ArithForm.imp φ ψ => ArithForm.imp (substForm σ φ) (substForm σ ψ)
  | ArithForm.ex φ => ArithForm.ex (substForm (liftSubst σ) φ)
  | ArithForm.all φ => ArithForm.all (substForm (liftSubst σ) φ)

private theorem holds_env_congr (φ : ArithForm) (sets : Nat → (Nat → Prop))
    {env1 env2 : Nat → Nat} (h : ∀ k, env1 k = env2 k) :
    Holds φ sets env1 ↔ Holds φ sets env2 := by
  have ht : ∀ t : ArithTerm, evalTerm t env1 = evalTerm t env2 := by
    intro t
    induction t with
    | var k => exact h k
    | zero => rfl
    | succ t ih => exact congrArg (· + 1) ih
    | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
    | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  induction φ generalizing env1 env2 with
  | eq t1 t2 => simp only [Holds, ht]
  | lt t1 t2 => simp only [Holds, ht]
  | mem s t => simp only [Holds, ht]
  | not φ ih => exact not_congr (ih h ht)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 h ht) (ih2 h ht)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 h ht) (ih2 h ht)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 h ht) (ih2 h ht)
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, (ih (env1 := envCons x env1) (env2 := envCons x env2) (fun k => by cases k with | zero => rfl | succ j => exact h j) (fun t => by
        induction t with
        | var k => cases k with | zero => rfl | succ j => exact h j
        | zero => rfl
        | succ t iht => exact congrArg (· + 1) iht
        | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2)).mp hx⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, (ih (env1 := envCons x env1) (env2 := envCons x env2) (fun k => by cases k with | zero => rfl | succ j => exact h j) (fun t => by
        induction t with
        | var k => cases k with | zero => rfl | succ j => exact h j
        | zero => rfl
        | succ t iht => exact congrArg (· + 1) iht
        | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2)).mpr hx⟩
  | all φ ih =>
    constructor
    · intro hx x
      exact (ih (env1 := envCons x env1) (env2 := envCons x env2) (fun k => by cases k with | zero => rfl | succ j => exact h j) (fun t => by
        induction t with
        | var k => cases k with | zero => rfl | succ j => exact h j
        | zero => rfl
        | succ t iht => exact congrArg (· + 1) iht
        | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2)).mp (hx x)
    · intro hx x
      exact (ih (env1 := envCons x env1) (env2 := envCons x env2) (fun k => by cases k with | zero => rfl | succ j => exact h j) (fun t => by
        induction t with
        | var k => cases k with | zero => rfl | succ j => exact h j
        | zero => rfl
        | succ t iht => exact congrArg (· + 1) iht
        | add t1 t2 ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
        | mul t1 t2 ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2)).mpr (hx x)

private theorem holds_sets_congr (φ : ArithForm) {k : Nat} (hb : UsesSetBound k φ)
    {sets1 sets2 : Nat → (Nat → Prop)}
    (hs : ∀ s, s < k → ∀ m, sets1 s m ↔ sets2 s m) (env : Nat → Nat) :
    Holds φ sets1 env ↔ Holds φ sets2 env := by
  induction φ generalizing env with
  | eq _ _ => exact Iff.rfl
  | lt _ _ => exact Iff.rfl
  | mem s t => exact hs s hb (evalTerm t env)
  | not φ ih => exact not_congr (ih hb env)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 hb.1 env) (ih2 hb.2 env)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 hb.1 env) (ih2 hb.2 env)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 hb.1 env) (ih2 hb.2 env)
  | ex φ ih => exact exists_congr (fun x => ih hb (envCons x env))
  | all φ ih => exact forall_congr' (fun x => ih hb (envCons x env))

private theorem holds_substForm (φ : ArithForm) (σ : Nat → ArithTerm)
    (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (substForm σ φ) sets env ↔ Holds φ sets (fun k => evalTerm (σ k) env) := by
  induction φ generalizing σ env with
  | eq t1 t2 => simp only [substForm, Holds, evalTerm_substTerm]
  | lt t1 t2 => simp only [substForm, Holds, evalTerm_substTerm]
  | mem s t => simp only [substForm, Holds, evalTerm_substTerm]
  | not φ ih => exact not_congr (ih σ env)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 σ env) (ih2 σ env)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 σ env) (ih2 σ env)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 σ env) (ih2 σ env)
  | ex φ ih =>
    refine exists_congr (fun x => (ih (liftSubst σ) (envCons x env)).trans ?_)
    apply holds_env_congr
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      change evalTerm (shiftTerm 1 (σ j)) (envCons x env) = evalTerm (σ j) env
      rw [evalTerm_shiftTerm]
      rfl
  | all φ ih =>
    refine forall_congr' (fun x => (ih (liftSubst σ) (envCons x env)).trans ?_)
    apply holds_env_congr
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      change evalTerm (shiftTerm 1 (σ j)) (envCons x env) = evalTerm (σ j) env
      rw [evalTerm_shiftTerm]
      rfl

private theorem usesSetBound_substForm (k : Nat) (σ : Nat → ArithTerm) (φ : ArithForm) :
    UsesSetBound k φ → UsesSetBound k (substForm σ φ) := by
  induction φ generalizing σ with
  | eq _ _ => intro _; trivial
  | lt _ _ => intro _; trivial
  | mem _ _ => intro h; exact h
  | not φ ih => intro h; exact ih σ h
  | and φ ψ ih1 ih2 => intro h; exact ⟨ih1 σ h.1, ih2 σ h.2⟩
  | or φ ψ ih1 ih2 => intro h; exact ⟨ih1 σ h.1, ih2 σ h.2⟩
  | imp φ ψ ih1 ih2 => intro h; exact ⟨ih1 σ h.1, ih2 σ h.2⟩
  | ex φ ih => intro h; exact ih (liftSubst σ) h
  | all φ ih => intro h; exact ih (liftSubst σ) h

private def freezeTailSubst (env : Nat → Nat) : Nat → ArithTerm
  | 0 => ArithTerm.var 0
  | k + 1 => numTerm (env k)

private def freezeTail (env : Nat → Nat) (φ : ArithForm) : ArithForm :=
  substForm (freezeTailSubst env) φ

private theorem holds_freezeTail (φ : ArithForm) (sets : Nat → (Nat → Prop))
    (env : Nat → Nat) (n : Nat) :
    Holds (freezeTail env φ) sets (envCons n (fun _ => 0)) ↔
      Holds φ sets (envCons n env) := by
  refine (holds_substForm φ (freezeTailSubst env) sets (envCons n (fun _ => 0))).trans ?_
  apply holds_env_congr
  intro k
  cases k with
  | zero => rfl
  | succ j => exact evalTerm_numTerm (env j) _

private def subst0Map (u : ArithTerm) : Nat → ArithTerm
  | 0 => u
  | _ + 1 => ArithTerm.zero

private def subst0 (u : ArithTerm) (φ : ArithForm) : ArithForm :=
  substForm (subst0Map u) φ

private theorem holds_subst0 (u : ArithTerm) (φ : ArithForm)
    (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (subst0 u φ) sets env ↔
      Holds φ sets (envCons (evalTerm u env) (fun _ => 0)) := by
  refine (holds_substForm φ (subst0Map u) sets env).trans ?_
  apply holds_env_congr
  intro k
  cases k with
  | zero => rfl
  | succ _ => rfl

private def substSets (ψs : Nat → ArithForm) : ArithForm → ArithForm
  | ArithForm.eq t1 t2 => ArithForm.eq t1 t2
  | ArithForm.lt t1 t2 => ArithForm.lt t1 t2
  | ArithForm.mem s t => subst0 t (ψs s)
  | ArithForm.not φ => ArithForm.not (substSets ψs φ)
  | ArithForm.and φ ψ => ArithForm.and (substSets ψs φ) (substSets ψs ψ)
  | ArithForm.or φ ψ => ArithForm.or (substSets ψs φ) (substSets ψs ψ)
  | ArithForm.imp φ ψ => ArithForm.imp (substSets ψs φ) (substSets ψs ψ)
  | ArithForm.ex φ => ArithForm.ex (substSets ψs φ)
  | ArithForm.all φ => ArithForm.all (substSets ψs φ)

private theorem usesSetBound_substSets (k m : Nat) (ψs : Nat → ArithForm)
    (hψ : ∀ s, s < k → UsesSetBound m (ψs s)) (φ : ArithForm) (hφ : UsesSetBound k φ) :
    UsesSetBound m (substSets ψs φ) := by
  induction φ with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | mem s t => exact usesSetBound_substForm m (subst0Map t) (ψs s) (hψ s hφ)
  | not φ ih => exact ih hφ
  | and φ ψ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | or φ ψ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | imp φ ψ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | ex φ ih => exact ih hφ
  | all φ ih => exact ih hφ

private theorem holds_substSets (ψs : Nat → ArithForm) (sets : Nat → (Nat → Prop))
    (φ : ArithForm) (env : Nat → Nat) :
    Holds (substSets ψs φ) sets env ↔
      Holds φ (fun s n => Holds (ψs s) sets (envCons n (fun _ => 0))) env := by
  induction φ generalizing env with
  | eq _ _ => exact Iff.rfl
  | lt _ _ => exact Iff.rfl
  | mem s t => exact holds_subst0 t (ψs s) sets env
  | not φ ih => exact not_congr (ih env)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 env) (ih2 env)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 env) (ih2 env)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 env) (ih2 env)
  | ex φ ih => exact exists_congr (fun x => ih (envCons x env))
  | all φ ih => exact forall_congr' (fun x => ih (envCons x env))

private def emptySets : Nat → (Nat → Prop) := fun _ _ => False

/-- The canonical minimum omega-model ARITH of ACA_0: all sets definable by parameter-free
first-order arithmetic formulas. -/
private def ARITH : OmegaModel where
  Mem X := ∃ φ : ArithForm, UsesSetBound 0 φ ∧
    ∀ n : Nat, X n ↔ Holds φ emptySets (envCons n (fun _ => 0))
  ext X Y hXY hX := by
    rcases hX with ⟨φ, hb, hφ⟩
    exact ⟨φ, hb, fun n => (hXY n).symm.trans (hφ n)⟩

private theorem fin_choice_arith {k : Nat} (P : Fin k → (Nat → Prop))
    (hP : ∀ i : Fin k, ARITH.Mem (P i)) :
    ∃ ψs : Fin k → ArithForm,
      (∀ i : Fin k, UsesSetBound 0 (ψs i)) ∧
      (∀ i : Fin k, ∀ n : Nat, P i n ↔ Holds (ψs i) emptySets (envCons n (fun _ => 0))) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih (fun i => P i.castSucc) (fun i => hP i.castSucc) with ⟨ψs0, hb0, hp0⟩
    rcases hP (Fin.last k) with ⟨ψlast, hblast, hplast⟩
    refine ⟨fun i => if h : i.val < k then ψs0 ⟨i.val, h⟩ else ψlast, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · next h => exact hb0 ⟨i.val, h⟩
      · exact hblast
    · intro i n
      dsimp only
      split
      · next h => exact hp0 ⟨i.val, h⟩ n
      · next h =>
        have hi : i = Fin.last k := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h))
        rw [hi]; exact hplast n

private theorem ARITH_isACA0 : IsACA0Model ARITH where
  nonempty := ⟨fun _ => False, ArithForm.lt ArithTerm.zero ArithTerm.zero, trivial,
    fun _ => ⟨False.elim, fun h => Nat.not_lt_zero 0 h⟩⟩
  arith_comp φ k hφ P hP env := by
    rcases fin_choice_arith P hP with ⟨ψs, hψb, hψp⟩
    let ψpad : Nat → ArithForm := fun s =>
      if h : s < k then ψs ⟨s, h⟩ else ArithForm.lt ArithTerm.zero ArithTerm.zero
    have hpadb : ∀ s, s < k → UsesSetBound 0 (ψpad s) := by
      intro s hs
      simp only [ψpad, hs, ↓reduceDIte]
      exact hψb ⟨s, hs⟩
    refine ⟨freezeTail env (substSets ψpad φ),
      usesSetBound_substForm 0 (freezeTailSubst env) _ (usesSetBound_substSets k 0 ψpad hpadb φ hφ),
      fun n => ?_⟩
    rw [holds_freezeTail, holds_substSets]
    apply holds_sets_congr φ hφ
    intro s hs m
    simp only [setEnvPad, ψpad, hs, ↓reduceDIte]
    exact hψp ⟨s, hs⟩ m

private theorem ARITH_minimal (N : OmegaModel) (hN : IsACA0Model N)
    (X : Nat → Prop) (hX : ARITH.Mem X) : N.Mem X := by
  rcases hX with ⟨φ, hb, hφ⟩
  have hmem := hN.arith_comp φ 0 hb Fin.elim0 (fun i => i.elim0) (fun _ => 0)
  refine N.ext _ X (fun n => ?_) hmem
  refine (holds_sets_congr φ hb (sets2 := emptySets) (fun s hs => absurd hs (Nat.not_lt_zero s)) _).trans ?_
  exact (hφ n).symm

/-! ## Section 3: Elementary jump operator J and its arithmetical specification -/

private def jumpOp (X : Nat → Prop) (m : Nat) : Prop :=
  let idx := cFst m
  let env := cSnd m
  let tag := cFst idx
  let arg := cSnd idx
  let e0 := cFst env
  let t1 := cSnd env
  let e1 := cFst t1
  let t2 := cSnd t1
  let e2 := cFst t2
  (tag = 0 ∧ arg = 0 ∧ e0 = 0) ∨
  (tag = 0 ∧ arg = 1 ∧ e0 + 1 = e1) ∨
  (tag = 0 ∧ arg = 2 ∧ e0 + e1 = e2) ∨
  (tag = 0 ∧ arg = 3 ∧ e0 * e1 = e2) ∨
  (tag = 0 ∧ arg = 4 ∧ e0 = e1) ∨
  (tag = 0 ∧ arg = 5 ∧ e0 < e1) ∨
  (tag = 1 ∧ X (cantorPair arg env)) ∨
  (tag = 2 ∧ ¬ X (cantorPair arg env)) ∨
  (tag = 3 ∧ X (cantorPair (cFst arg) env) ∧ X (cantorPair (cSnd arg) env)) ∨
  (tag = 4 ∧ (X (cantorPair (cFst arg) env) ∨ X (cantorPair (cSnd arg) env))) ∨
  (tag = 5 ∧ (X (cantorPair (cFst arg) env) → X (cantorPair (cSnd arg) env))) ∨
  (tag = 6 ∧ ∃ y : Nat, X (cantorPair arg (cantorPair y env))) ∨
  (tag = 7 ∧ ∀ y : Nat, X (cantorPair arg (cantorPair y env))) ∨
  (tag = 8 ∧ X (cantorPair arg t1)) ∨
  (tag = 9 ∧ X (cantorPair arg (cantorPair e1 (cantorPair e0 t2))))

private theorem jumpOp_congr {X Y : Nat → Prop} (h : ∀ m, X m ↔ Y m) (m : Nat) :
    jumpOp X m ↔ jumpOp Y m := by
  unfold jumpOp
  dsimp only
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr (and_congr Iff.rfl (h _))
    (or_congr (and_congr Iff.rfl (not_congr (h _)))
    (or_congr (and_congr Iff.rfl (and_congr (h _) (h _)))
    (or_congr (and_congr Iff.rfl (or_congr (h _) (h _)))
    (or_congr (and_congr Iff.rfl (imp_congr (h _) (h _)))
    (or_congr (and_congr Iff.rfl (exists_congr (fun _ => h _)))
    (or_congr (and_congr Iff.rfl (forall_congr' (fun _ => h _)))
    (or_congr (and_congr Iff.rfl (h _))
              (and_congr Iff.rfl (h _)))))))))))))))

private def jumpIter : Nat → (Nat → Prop)
  | 0 => fun _ => False
  | n + 1 => jumpOp (jumpIter n)

private def jumpHist (n : Nat) : Nat → Prop :=
  fun p => cFst p ≤ n ∧ jumpIter (cFst p) (cSnd p)

/-- Atomic equation encoding `cantorPair ta tb = tp`. -/
private def pairEqForm (ta tb tp : ArithTerm) : ArithForm :=
  ArithForm.eq
    (ArithTerm.mul (numTerm 2) tp)
    (ArithTerm.add
      (ArithTerm.mul (ArithTerm.add ta tb) (ArithTerm.succ (ArithTerm.add ta tb)))
      (ArithTerm.mul (numTerm 2) tb))

private theorem holds_pairEqForm (ta tb tp : ArithTerm) (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (pairEqForm ta tb tp) sets env ↔
      cantorPair (evalTerm ta env) (evalTerm tb env) = evalTerm tp env := by
  change 2 * evalTerm tp env =
    (evalTerm ta env + evalTerm tb env) * (evalTerm ta env + evalTerm tb env + 1) + 2 * evalTerm tb env ↔ _
  exact (cantorPair_eq_iff (evalTerm ta env) (evalTerm tb env) (evalTerm tp env)).symm

private theorem usesSetBound_pairEqForm (k : Nat) (ta tb tp : ArithTerm) :
    UsesSetBound k (pairEqForm ta tb tp) := trivial

/-- Helper: `∃ p, cantorPair ta tb = p ∧ p ∈ X_0`, with `ta, tb` shifted by 1 inside `ex`. -/
private def memPair0 (ta tb : ArithTerm) : ArithForm :=
  ArithForm.ex (ArithForm.and (pairEqForm (shiftTerm 1 ta) (shiftTerm 1 tb) (ArithTerm.var 0))
    (ArithForm.mem 0 (ArithTerm.var 0)))

private theorem holds_memPair0 (ta tb : ArithTerm) (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (memPair0 ta tb) sets env ↔
      sets 0 (cantorPair (evalTerm ta env) (evalTerm tb env)) := by
  constructor
  · rintro ⟨p, hp, hmem⟩
    rw [holds_pairEqForm, evalTerm_shiftTerm, evalTerm_shiftTerm] at hp
    change cantorPair (evalTerm ta env) (evalTerm tb env) = p at hp
    rw [hp]
    exact hmem
  · intro hmem
    refine ⟨cantorPair (evalTerm ta env) (evalTerm tb env), ?_, hmem⟩
    rw [holds_pairEqForm, evalTerm_shiftTerm, evalTerm_shiftTerm]
    rfl

private theorem usesSetBound_memPair0 {k : Nat} (hk : 0 < k) (ta tb : ArithTerm) :
    UsesSetBound k (memPair0 ta tb) := ⟨trivial, hk⟩

/-- Helper: `∃ a1 a2, cantorPair a1 a2 = arg ∧ Φ(a1, a2)`. -/
private def withUnpair (t : ArithTerm) (body : ArithForm) : ArithForm :=
  ArithForm.ex (ArithForm.ex
    (ArithForm.and
      (pairEqForm (ArithTerm.var 1) (ArithTerm.var 0) (shiftTerm 2 t))
      body))

private theorem holds_withUnpair (t : ArithTerm) (body : ArithForm)
    (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (withUnpair t body) sets env ↔
      Holds body sets (envCons (cSnd (evalTerm t env)) (envCons (cFst (evalTerm t env)) env)) := by
  constructor
  · rintro ⟨a, b, hp, hb⟩
    rw [holds_pairEqForm, evalTerm_shiftTerm] at hp
    change cantorPair a b = evalTerm t env at hp
    have ha : a = cFst (evalTerm t env) := by rw [← hp, cFst_pair]
    have hbb : b = cSnd (evalTerm t env) := by rw [← hp, cSnd_pair]
    subst ha; subst hbb; exact hb
  · intro hb
    refine ⟨cFst (evalTerm t env), cSnd (evalTerm t env), ?_, hb⟩
    rw [holds_pairEqForm, evalTerm_shiftTerm]
    exact pair_cFst_cSnd (evalTerm t env)

private theorem usesSetBound_withUnpair (k : Nat) (t : ArithTerm) (body : ArithForm)
    (hb : UsesSetBound k body) : UsesSetBound k (withUnpair t body) := ⟨trivial, hb⟩

/-- Single fixed arithmetical formula `jumpOpForm` (with `UsesSetBound 1`, free var 0 = `m`)
defining `jumpOp (sets 0) m`. -/
private def jumpOpForm : ArithForm :=
  -- var 0 = m
  -- withUnpair (var 0): var 1 = idx, var 0 = env
  withUnpair (ArithTerm.var 0)
    -- withUnpair (var 1) (idx): var 1 = tag, var 0 = arg, var 2 = env
    (withUnpair (ArithTerm.var 1)
      -- withUnpair (var 2) (env): var 1 = e0, var 0 = t1, var 3 = tag, var 2 = arg, var 4 = env
      (withUnpair (ArithTerm.var 2)
        -- withUnpair (var 0) (t1): var 1 = e1, var 0 = t2, var 3 = e0, var 2 = t1, var 5 = tag, var 4 = arg, var 6 = env
        (withUnpair (ArithTerm.var 0)
          -- withUnpair (var 0) (t2): var 1 = e2, var 0 = t3, var 3 = e1, var 2 = t2, var 5 = e0, var 4 = t1, var 7 = tag, var 6 = arg, var 8 = env
          (withUnpair (ArithTerm.var 0)
            (let vTag := ArithTerm.var 7
             let vArg := ArithTerm.var 6
             let vEnv := ArithTerm.var 8
             let vE0  := ArithTerm.var 5
             let vT1  := ArithTerm.var 4
             let vE1  := ArithTerm.var 3
             let vT2  := ArithTerm.var 2
             let vE2  := ArithTerm.var 1
             let eq0 (n : Nat) := ArithForm.and (ArithForm.eq vTag (numTerm 0)) (ArithForm.eq vArg (numTerm n))
             let c00 := ArithForm.and (eq0 0) (ArithForm.eq vE0 ArithTerm.zero)
             let c01 := ArithForm.and (eq0 1) (ArithForm.eq (ArithTerm.succ vE0) vE1)
             let c02 := ArithForm.and (eq0 2) (ArithForm.eq (ArithTerm.add vE0 vE1) vE2)
             let c03 := ArithForm.and (eq0 3) (ArithForm.eq (ArithTerm.mul vE0 vE1) vE2)
             let c04 := ArithForm.and (eq0 4) (ArithForm.eq vE0 vE1)
             let c05 := ArithForm.and (eq0 5) (ArithForm.lt vE0 vE1)
             let c1  := ArithForm.and (ArithForm.eq vTag (numTerm 1)) (memPair0 vArg vEnv)
             let c2  := ArithForm.and (ArithForm.eq vTag (numTerm 2)) (ArithForm.not (memPair0 vArg vEnv))
             -- withUnpair vArg: var 1 = a1, var 0 = a2, shift 2 vEnv = var 10
             let c3  := ArithForm.and (ArithForm.eq vTag (numTerm 3))
               (withUnpair vArg (ArithForm.and (memPair0 (ArithTerm.var 1) (shiftTerm 2 vEnv))
                                               (memPair0 (ArithTerm.var 0) (shiftTerm 2 vEnv))))
             let c4  := ArithForm.and (ArithForm.eq vTag (numTerm 4))
               (withUnpair vArg (ArithForm.or (memPair0 (ArithTerm.var 1) (shiftTerm 2 vEnv))
                                              (memPair0 (ArithTerm.var 0) (shiftTerm 2 vEnv))))
             let c5  := ArithForm.and (ArithForm.eq vTag (numTerm 5))
               (withUnpair vArg (ArithForm.imp (memPair0 (ArithTerm.var 1) (shiftTerm 2 vEnv))
                                               (memPair0 (ArithTerm.var 0) (shiftTerm 2 vEnv))))
             -- ex y: var 0 = y, shift 1 vArg = var 7, shift 1 vEnv = var 9
             -- inner ex p: var 0 = p = pair y env, var 1 = y, var 8 = arg, var 10 = env
             let c6  := ArithForm.and (ArithForm.eq vTag (numTerm 6))
               (ArithForm.ex (ArithForm.ex
                 (ArithForm.and (pairEqForm (ArithTerm.var 1) (shiftTerm 2 vEnv) (ArithTerm.var 0))
                                (memPair0 (shiftTerm 2 vArg) (ArithTerm.var 0)))))
             let c7  := ArithForm.and (ArithForm.eq vTag (numTerm 7))
               (ArithForm.all (ArithForm.ex
                 (ArithForm.and (pairEqForm (ArithTerm.var 1) (shiftTerm 2 vEnv) (ArithTerm.var 0))
                                (memPair0 (shiftTerm 2 vArg) (ArithTerm.var 0)))))
             let c8  := ArithForm.and (ArithForm.eq vTag (numTerm 8)) (memPair0 vArg vT1)
             -- swap: p1 = pair e0 t2, p2 = pair e1 p1, mem (pair arg p2)
             let c9  := ArithForm.and (ArithForm.eq vTag (numTerm 9))
               (ArithForm.ex (ArithForm.and (pairEqForm (shiftTerm 1 vE0) (shiftTerm 1 vT2) (ArithTerm.var 0))
                 (ArithForm.ex (ArithForm.and (pairEqForm (shiftTerm 2 vE1) (ArithTerm.var 1) (ArithTerm.var 0))
                   (memPair0 (shiftTerm 2 vArg) (ArithTerm.var 0))))))
             ArithForm.or c00 (ArithForm.or c01 (ArithForm.or c02 (ArithForm.or c03
               (ArithForm.or c04 (ArithForm.or c05 (ArithForm.or c1 (ArithForm.or c2
               (ArithForm.or c3 (ArithForm.or c4 (ArithForm.or c5 (ArithForm.or c6
               (ArithForm.or c7 (ArithForm.or c8 c9))))))))))))))))))

private theorem usesSetBound_jumpOpForm : UsesSetBound 1 jumpOpForm := by
  unfold jumpOpForm withUnpair memPair0 pairEqForm
  dsimp only [UsesSetBound]
  repeat (first | constructor | exact Nat.zero_lt_one | trivial)

private theorem holds_jumpOpForm (sets : Nat → (Nat → Prop)) (m : Nat) (env : Nat → Nat) :
    Holds jumpOpForm sets (envCons m env) ↔ jumpOp (sets 0) m := by
  unfold jumpOpForm
  rw [holds_withUnpair, holds_withUnpair, holds_withUnpair, holds_withUnpair, holds_withUnpair]
  dsimp only [evalTerm, envCons]
  unfold jumpOp
  dsimp only
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_
    (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_
    (or_congr ?_ (or_congr ?_ ?_)))))))))))))
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]; exact and_assoc
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_memPair0]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_memPair0]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_withUnpair, holds_memPair0, evalTerm_shiftTerm]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_withUnpair, holds_memPair0, evalTerm_shiftTerm]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_withUnpair, holds_memPair0, evalTerm_shiftTerm]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]
    refine and_congr Iff.rfl (exists_congr (fun y => ?_))
    constructor
    · rintro ⟨p, hp, hmem⟩
      rw [holds_pairEqForm, evalTerm_shiftTerm] at hp
      rw [holds_memPair0, evalTerm_shiftTerm] at hmem
      change cantorPair y (cSnd m) = p at hp
      change sets 0 (cantorPair (cSnd (cFst m)) p) at hmem
      rw [← hp] at hmem; exact hmem
    · intro hmem
      refine ⟨cantorPair y (cSnd m), ?_, ?_⟩
      · rw [holds_pairEqForm, evalTerm_shiftTerm]; rfl
      · rw [holds_memPair0, evalTerm_shiftTerm]; exact hmem
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]
    refine and_congr Iff.rfl (forall_congr' (fun y => ?_))
    constructor
    · rintro ⟨p, hp, hmem⟩
      rw [holds_pairEqForm, evalTerm_shiftTerm] at hp
      rw [holds_memPair0, evalTerm_shiftTerm] at hmem
      change cantorPair y (cSnd m) = p at hp
      change sets 0 (cantorPair (cSnd (cFst m)) p) at hmem
      rw [← hp] at hmem; exact hmem
    · intro hmem
      refine ⟨cantorPair y (cSnd m), ?_, ?_⟩
      · rw [holds_pairEqForm, evalTerm_shiftTerm]; rfl
      · rw [holds_memPair0, evalTerm_shiftTerm]; exact hmem
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm, holds_memPair0]
  · simp only [Holds, evalTerm, envCons, evalTerm_numTerm]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨p1, hp1, p2, hp2, hmem⟩
      rw [holds_pairEqForm, evalTerm_shiftTerm, evalTerm_shiftTerm] at hp1
      rw [holds_pairEqForm, evalTerm_shiftTerm] at hp2
      rw [holds_memPair0, evalTerm_shiftTerm] at hmem
      change cantorPair (cFst (cSnd m)) (cSnd (cSnd (cSnd m))) = p1 at hp1
      change cantorPair (cFst (cSnd (cSnd m))) p1 = p2 at hp2
      change sets 0 (cantorPair (cSnd (cFst m)) p2) at hmem
      rw [← hp2, ← hp1] at hmem; exact hmem
    · intro hmem
      refine ⟨cantorPair (cFst (cSnd m)) (cSnd (cSnd (cSnd m))), ?_,
              cantorPair (cFst (cSnd (cSnd m))) (cantorPair (cFst (cSnd m)) (cSnd (cSnd (cSnd m)))), ?_, ?_⟩
      · rw [holds_pairEqForm, evalTerm_shiftTerm, evalTerm_shiftTerm]; rfl
      · rw [holds_pairEqForm, evalTerm_shiftTerm]; rfl
      · rw [holds_memPair0, evalTerm_shiftTerm]; exact hmem

/-- Rewriting `mem 0 t` to `memPair0 ti t` inside an arithmetical formula `φ` (shifting `ti`
under quantifiers) so that `sets 0` is replaced by `slice (sets 0) (evalTerm ti env)`. -/
private def sliceSet0Form (ti : ArithTerm) : ArithForm → ArithForm
  | ArithForm.eq t1 t2 => ArithForm.eq t1 t2
  | ArithForm.lt t1 t2 => ArithForm.lt t1 t2
  | ArithForm.mem 0 t => memPair0 ti t
  | ArithForm.mem (s + 1) t => ArithForm.mem (s + 1) t
  | ArithForm.not φ => ArithForm.not (sliceSet0Form ti φ)
  | ArithForm.and φ ψ => ArithForm.and (sliceSet0Form ti φ) (sliceSet0Form ti ψ)
  | ArithForm.or φ ψ => ArithForm.or (sliceSet0Form ti φ) (sliceSet0Form ti ψ)
  | ArithForm.imp φ ψ => ArithForm.imp (sliceSet0Form ti φ) (sliceSet0Form ti ψ)
  | ArithForm.ex φ => ArithForm.ex (sliceSet0Form (shiftTerm 1 ti) φ)
  | ArithForm.all φ => ArithForm.all (sliceSet0Form (shiftTerm 1 ti) φ)

private theorem usesSetBound_sliceSet0Form {k : Nat} (hk : 0 < k) (ti : ArithTerm) (φ : ArithForm)
    (hφ : UsesSetBound k φ) : UsesSetBound k (sliceSet0Form ti φ) := by
  induction φ generalizing ti with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | mem s t =>
    cases s with
    | zero => exact usesSetBound_memPair0 hk ti t
    | succ _ => exact hφ
  | not φ ih => exact ih ti hφ
  | and φ ψ ih1 ih2 => exact ⟨ih1 ti hφ.1, ih2 ti hφ.2⟩
  | or φ ψ ih1 ih2 => exact ⟨ih1 ti hφ.1, ih2 ti hφ.2⟩
  | imp φ ψ ih1 ih2 => exact ⟨ih1 ti hφ.1, ih2 ti hφ.2⟩
  | ex φ ih => exact ih (shiftTerm 1 ti) hφ
  | all φ ih => exact ih (shiftTerm 1 ti) hφ

private theorem holds_sliceSet0Form (ti : ArithTerm) (φ : ArithForm) (hφ : UsesSetBound 1 φ)
    (sets : Nat → (Nat → Prop)) (env : Nat → Nat) :
    Holds (sliceSet0Form ti φ) sets env ↔
      Holds φ (fun _ => slice (sets 0) (evalTerm ti env)) env := by
  induction φ generalizing ti env with
  | eq _ _ => exact Iff.rfl
  | lt _ _ => exact Iff.rfl
  | mem s t =>
    cases s with
    | zero => exact holds_memPair0 ti t sets env
    | succ s' => exact absurd hφ (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le s')))
  | not φ ih => exact not_congr (ih ti hφ env)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 ti hφ.1 env) (ih2 ti hφ.2 env)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 ti hφ.1 env) (ih2 ti hφ.2 env)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 ti hφ.1 env) (ih2 ti hφ.2 env)
  | ex φ ih =>
    refine exists_congr (fun x => (ih (shiftTerm 1 ti) hφ (envCons x env)).trans ?_)
    apply holds_sets_congr φ hφ
    intro _ _ m
    rw [evalTerm_shiftTerm]; rfl
  | all φ ih =>
    refine forall_congr' (fun x => (ih (shiftTerm 1 ti) hφ (envCons x env)).trans ?_)
    apply holds_sets_congr φ hφ
    intro _ _ m
    rw [evalTerm_shiftTerm]; rfl

private def fIff (φ ψ : ArithForm) : ArithForm :=
  ArithForm.and (ArithForm.imp φ ψ) (ArithForm.imp ψ φ)

/-- Single parameter-free arithmetical formula `histForm` (`UsesSetBound 1`, free var 0 = `n`)
characterizing `X = jumpHist n`:
1. `∀ i m, pair i m ∈ X → i < n + 1`
2. `∀ m, ¬ (pair 0 m ∈ X)`
3. `∀ i < n, ∀ m, pair (i + 1) m ∈ X ↔ jumpOp (slice X i) m`. -/
private def histForm : ArithForm :=
  let c1 := ArithForm.all (ArithForm.all
    -- var 0 = m, var 1 = i, var 2 = n
    (ArithForm.imp (memPair0 (ArithTerm.var 1) (ArithTerm.var 0))
                   (ArithForm.lt (ArithTerm.var 1) (ArithTerm.succ (ArithTerm.var 2)))))
  let c2 := ArithForm.all
    -- var 0 = m, var 1 = n
    (ArithForm.not (memPair0 ArithTerm.zero (ArithTerm.var 0)))
  let c3 := ArithForm.all
    -- var 0 = i, var 1 = n
    (ArithForm.imp (ArithForm.lt (ArithTerm.var 0) (ArithTerm.var 1))
      (ArithForm.all
        -- var 0 = m, var 1 = i, var 2 = n
        (fIff (memPair0 (ArithTerm.succ (ArithTerm.var 1)) (ArithTerm.var 0))
              (sliceSet0Form (ArithTerm.var 1) jumpOpForm))))
  ArithForm.and c1 (ArithForm.and c2 c3)

private theorem usesSetBound_histForm : UsesSetBound 1 histForm := by
  refine ⟨⟨usesSetBound_memPair0 Nat.zero_lt_one _ _, trivial⟩,
          usesSetBound_memPair0 Nat.zero_lt_one _ _,
          ⟨trivial, ⟨⟨usesSetBound_memPair0 Nat.zero_lt_one _ _,
                      usesSetBound_sliceSet0Form Nat.zero_lt_one _ _ usesSetBound_jumpOpForm⟩,
                     ⟨usesSetBound_sliceSet0Form Nat.zero_lt_one _ _ usesSetBound_jumpOpForm,
                      usesSetBound_memPair0 Nat.zero_lt_one _ _⟩⟩⟩⟩

private theorem holds_histForm (X : Nat → Prop) (P : Nat → Prop) (n : Nat) :
    Holds histForm (setEnv2 X P) (envCons n (fun _ => 0)) ↔
      (∀ i m : Nat, X (cantorPair i m) → i ≤ n) ∧
      (∀ m : Nat, ¬ X (cantorPair 0 m)) ∧
      (∀ i : Nat, i < n → ∀ m : Nat, X (cantorPair (i + 1) m) ↔ jumpOp (slice X i) m) := by
  unfold histForm fIff
  simp only [Holds, evalTerm, envCons, holds_memPair0, setEnv2]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · refine forall_congr' (fun i => forall_congr' (fun m => imp_congr Iff.rfl ?_))
    exact ⟨fun h => Nat.le_of_lt_succ h, fun h => Nat.lt_succ_of_le h⟩
  · refine forall_congr' (fun i => imp_congr Iff.rfl (forall_congr' (fun m => ?_)))
    rw [holds_sliceSet0Form (ArithTerm.var 1) jumpOpForm usesSetBound_jumpOpForm]
    change (X (cantorPair (i + 1) m) → Holds jumpOpForm (fun _ => slice X i) (envCons m (envCons i (envCons n (fun _ => 0))))) ∧
           (Holds jumpOpForm (fun _ => slice X i) (envCons m (envCons i (envCons n (fun _ => 0)))) → X (cantorPair (i + 1) m)) ↔ _
    rw [holds_jumpOpForm]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem jumpHist_satisfies (n : Nat) (P : Nat → Prop) :
    ArithCodeSet histForm P n (jumpHist n) := by
  unfold ArithCodeSet
  rw [holds_histForm]
  refine ⟨?_, ?_, ?_⟩
  · intro i m h
    unfold jumpHist at h
    rw [cFst_pair] at h
    exact h.1
  · intro m h
    unfold jumpHist at h
    rw [cFst_pair, cSnd_pair] at h
    exact h.2
  · intro i hi m
    unfold jumpHist
    rw [cFst_pair, cSnd_pair]
    have hle : i + 1 ≤ n := hi
    have hslice : ∀ x, slice (jumpHist n) i x ↔ jumpIter i x := by
      intro x
      unfold slice jumpHist
      rw [cFst_pair, cSnd_pair]
      exact ⟨fun h => h.2, fun h => ⟨Nat.le_of_lt hi, h⟩⟩
    constructor
    · intro h
      exact (jumpOp_congr hslice m).mpr h.2
    · intro h
      exact ⟨hle, (jumpOp_congr hslice m).mp h⟩

private theorem jumpHist_unique (n : Nat) (P : Nat → Prop) (Y : Nat → Prop)
    (hY : ArithCodeSet histForm P n Y) : ∀ p : Nat, Y p ↔ jumpHist n p := by
  unfold ArithCodeSet at hY
  rw [holds_histForm] at hY
  rcases hY with ⟨hbound, hzero, hstep⟩
  have hslice : ∀ i : Nat, i ≤ n → ∀ m : Nat, Y (cantorPair i m) ↔ jumpIter i m := by
    intro i
    induction i with
    | zero =>
      intro _ m
      exact ⟨fun h => absurd h (hzero m), False.elim⟩
    | succ k ih =>
      intro hle m
      have hk : k < n := hle
      have h1 := hstep k hk m
      have h2 := jumpOp_congr (ih (Nat.le_of_lt hk)) m
      exact h1.trans h2
  intro p
  rw [← pair_cFst_cSnd p]
  unfold jumpHist
  rw [cFst_pair, cSnd_pair]
  constructor
  · intro hp
    have hle := hbound (cFst p) (cSnd p) hp
    exact ⟨hle, (hslice (cFst p) hle (cSnd p)).mp hp⟩
  · rintro ⟨hle, hiter⟩
    exact (hslice (cFst p) hle (cSnd p)).mpr hiter

private theorem jumpIter_in_ARITH (n : Nat) : ARITH.Mem (jumpIter n) := by
  induction n with
  | zero =>
    exact ⟨ArithForm.lt ArithTerm.zero ArithTerm.zero, trivial,
      fun _ => ⟨False.elim, fun h => Nat.not_lt_zero 0 h⟩⟩
  | succ k ih =>
    have hcomp := ARITH_isACA0.arith_comp jumpOpForm 1 usesSetBound_jumpOpForm
      (fun _ => jumpIter k) (fun _ => ih) (fun _ => 0)
    refine ARITH.ext _ (jumpIter (k + 1)) (fun m => ?_) hcomp
    rw [holds_jumpOpForm]
    rfl

private theorem jumpHist_in_ARITH (n : Nat) : ARITH.Mem (jumpHist n) := by
  induction n with
  | zero =>
    refine ⟨ArithForm.lt ArithTerm.zero ArithTerm.zero, trivial, fun p => ?_⟩
    unfold jumpHist
    constructor
    · rintro ⟨hle, hiter⟩
      have h0 : cFst p = 0 := Nat.eq_zero_of_le_zero hle
      rw [h0] at hiter
      exact False.elim hiter
    · intro h; exact absurd h (Nat.not_lt_zero 0)
  | succ k ih =>
    -- jumpHist (k+1) p ↔ jumpHist k p ∨ (cFst p = k+1 ∧ jumpIter (k+1) (cSnd p))
    let stepForm : ArithForm :=
      ArithForm.or (ArithForm.mem 0 (ArithTerm.var 0))
        (withUnpair (ArithTerm.var 0)
          (ArithForm.and (ArithForm.eq (ArithTerm.var 1) (numTerm (k + 1)))
                         (ArithForm.mem 1 (ArithTerm.var 0))))
    have hb : UsesSetBound 2 stepForm :=
      ⟨Nat.zero_lt_two, usesSetBound_withUnpair 2 _ _ ⟨trivial, Nat.one_lt_two⟩⟩
    let P : Fin 2 → (Nat → Prop) := fun i =>
      if i.val = 0 then jumpHist k else jumpIter (k + 1)
    have hP : ∀ i : Fin 2, ARITH.Mem (P i) := by
      intro i
      rcases i with ⟨v, hv⟩
      cases v with
      | zero => exact ih
      | succ v' =>
        cases v' with
        | zero => exact jumpIter_in_ARITH (k + 1)
        | succ v'' => exact absurd hv (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v''))))
    have hcomp := ARITH_isACA0.arith_comp stepForm 2 hb P hP (fun _ => 0)
    refine ARITH.ext _ (jumpHist (k + 1)) (fun p => ?_) hcomp
    simp only [stepForm, Holds, evalTerm, envCons, holds_withUnpair, evalTerm_numTerm,
               setEnvPad, P]
    unfold jumpHist
    constructor
    · rintro (h1 | ⟨heq, h2⟩)
      · exact ⟨Nat.le_succ_of_le h1.1, h1.2⟩
      · rw [heq]; exact ⟨Nat.le_refl _, h2⟩
    · rintro ⟨hle, hiter⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨Nat.le_of_lt_succ hlt, hiter⟩
      · rw [heq] at hiter
        exact Or.inr ⟨heq, hiter⟩

/-! ## Section 4: Representation theorem — every set in ARITH is a slice of some `jumpIter N` -/

private def encodeEnv : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | B + 1, env => cantorPair (env 0) (encodeEnv B (fun k => env (k + 1)))

private theorem encodeEnv_cons (B : Nat) (x : Nat) (env : Nat → Nat) :
    encodeEnv (B + 1) (envCons x env) = cantorPair x (encodeEnv B env) := rfl

private def TermVarBound (B : Nat) : ArithTerm → Prop
  | ArithTerm.var k => k < B
  | ArithTerm.zero => True
  | ArithTerm.succ t => TermVarBound B t
  | ArithTerm.add t1 t2 => TermVarBound B t1 ∧ TermVarBound B t2
  | ArithTerm.mul t1 t2 => TermVarBound B t1 ∧ TermVarBound B t2

private def FormVarBound (B : Nat) : ArithForm → Prop
  | ArithForm.eq t1 t2 => TermVarBound B t1 ∧ TermVarBound B t2
  | ArithForm.lt t1 t2 => TermVarBound B t1 ∧ TermVarBound B t2
  | ArithForm.mem _ t => TermVarBound B t
  | ArithForm.not φ => FormVarBound B φ
  | ArithForm.and φ ψ => FormVarBound B φ ∧ FormVarBound B ψ
  | ArithForm.or φ ψ => FormVarBound B φ ∧ FormVarBound B ψ
  | ArithForm.imp φ ψ => FormVarBound B φ ∧ FormVarBound B ψ
  | ArithForm.ex φ => FormVarBound (B + 1) φ
  | ArithForm.all φ => FormVarBound (B + 1) φ

private theorem termVarBound_numTerm (B n : Nat) : TermVarBound B (numTerm n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ih

private theorem termVarBound_shiftTerm (B d : Nat) (t : ArithTerm) (h : TermVarBound B t) :
    TermVarBound (B + d) (shiftTerm d t) := by
  induction t with
  | var k => exact Nat.add_lt_add_right h d
  | zero => trivial
  | succ t ih => exact ih h
  | add t1 t2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | mul t1 t2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

private theorem termVarBound_substTerm (B : Nat) (σ : Nat → ArithTerm)
    (hσ : ∀ k, TermVarBound B (σ k)) (t : ArithTerm) :
    TermVarBound B (substTerm σ t) := by
  induction t with
  | var k => exact hσ k
  | zero => trivial
  | succ t ih => exact ih
  | add t1 t2 ih1 ih2 => exact ⟨ih1, ih2⟩
  | mul t1 t2 ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem formVarBound_substForm (B : Nat) (σ : Nat → ArithTerm)
    (hσ : ∀ k, TermVarBound B (σ k)) (φ : ArithForm) :
    FormVarBound B (substForm σ φ) := by
  induction φ generalizing B σ with
  | eq t1 t2 => exact ⟨termVarBound_substTerm B σ hσ t1, termVarBound_substTerm B σ hσ t2⟩
  | lt t1 t2 => exact ⟨termVarBound_substTerm B σ hσ t1, termVarBound_substTerm B σ hσ t2⟩
  | mem _ t => exact termVarBound_substTerm B σ hσ t
  | not φ ih => exact ih B σ hσ
  | and φ ψ ih1 ih2 => exact ⟨ih1 B σ hσ, ih2 B σ hσ⟩
  | or φ ψ ih1 ih2 => exact ⟨ih1 B σ hσ, ih2 B σ hσ⟩
  | imp φ ψ ih1 ih2 => exact ⟨ih1 B σ hσ, ih2 B σ hσ⟩
  | ex φ ih =>
    apply ih (B + 1) (liftSubst σ)
    intro k
    cases k with
    | zero => exact Nat.zero_lt_succ B
    | succ j => exact termVarBound_shiftTerm B 1 (σ j) (hσ j)
  | all φ ih =>
    apply ih (B + 1) (liftSubst σ)
    intro k
    cases k with
    | zero => exact Nat.zero_lt_succ B
    | succ j => exact termVarBound_shiftTerm B 1 (σ j) (hσ j)

private theorem formVarBound_freezeTail (env : Nat → Nat) (φ : ArithForm) :
    FormVarBound 1 (freezeTail env φ) := by
  apply formVarBound_substForm 1 (freezeTailSubst env)
  intro k
  cases k with
  | zero => exact Nat.zero_lt_one
  | succ j => exact termVarBound_numTerm 1 (env j)

/-- A predicate `P : Nat → Prop` is represented at level `N` if it is a slice of `jumpIter N`. -/
private def IsSliceAt (N : Nat) (P : Nat → Prop) : Prop :=
  ∃ e : Nat, ∀ env : Nat, P env ↔ jumpIter N (cantorPair e env)

private theorem jumpOp_slice_tag (X : Nat → Prop) (tag arg env : Nat) :
    jumpOp X (cantorPair (cantorPair tag arg) env) ↔
      (tag = 0 ∧ arg = 0 ∧ cFst env = 0) ∨
      (tag = 0 ∧ arg = 1 ∧ cFst env + 1 = cFst (cSnd env)) ∨
      (tag = 0 ∧ arg = 2 ∧ cFst env + cFst (cSnd env) = cFst (cSnd (cSnd env))) ∨
      (tag = 0 ∧ arg = 3 ∧ cFst env * cFst (cSnd env) = cFst (cSnd (cSnd env))) ∨
      (tag = 0 ∧ arg = 4 ∧ cFst env = cFst (cSnd env)) ∨
      (tag = 0 ∧ arg = 5 ∧ cFst env < cFst (cSnd env)) ∨
      (tag = 1 ∧ X (cantorPair arg env)) ∨
      (tag = 2 ∧ ¬ X (cantorPair arg env)) ∨
      (tag = 3 ∧ X (cantorPair (cFst arg) env) ∧ X (cantorPair (cSnd arg) env)) ∨
      (tag = 4 ∧ (X (cantorPair (cFst arg) env) ∨ X (cantorPair (cSnd arg) env))) ∨
      (tag = 5 ∧ (X (cantorPair (cFst arg) env) → X (cantorPair (cSnd arg) env))) ∨
      (tag = 6 ∧ ∃ y : Nat, X (cantorPair arg (cantorPair y env))) ∨
      (tag = 7 ∧ ∀ y : Nat, X (cantorPair arg (cantorPair y env))) ∨
      (tag = 8 ∧ X (cantorPair arg (cSnd env))) ∨
      (tag = 9 ∧ X (cantorPair arg (cantorPair (cFst (cSnd env)) (cantorPair (cFst env) (cSnd (cSnd env)))))) := by
  unfold jumpOp
  simp only [cFst_pair, cSnd_pair]

private theorem isSliceAt_lift {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) P := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 1 e, fun env => (he env).trans ?_⟩
  change jumpIter N (cantorPair e env) ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 1 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_mono {N M : Nat} (hle : N ≤ M) {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt M P := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isSliceAt_lift ih

private theorem isSliceAt_base0 : IsSliceAt 1 (fun env => cFst env = 0) := by
  refine ⟨cantorPair 0 0, fun env => ?_⟩
  change cFst env = 0 ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 0) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inl ⟨rfl, rfl, h⟩
  · intro h
    rcases h with ⟨_, _, hx⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_base1 : IsSliceAt 1 (fun env => cFst env + 1 = cFst (cSnd env)) := by
  refine ⟨cantorPair 0 1, fun env => ?_⟩
  change _ ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 1) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
  · intro h
    rcases h with ⟨_, h0, _⟩ | ⟨_, _, hx⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_base2 : IsSliceAt 1 (fun env => cFst env + cFst (cSnd env) = cFst (cSnd (cSnd env))) := by
  refine ⟨cantorPair 0 2, fun env => ?_⟩
  change _ ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 2) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
  · intro h
    rcases h with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hx⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_base3 : IsSliceAt 1 (fun env => cFst env * cFst (cSnd env) = cFst (cSnd (cSnd env))) := by
  refine ⟨cantorPair 0 3, fun env => ?_⟩
  change _ ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 3) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
  · intro h
    rcases h with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hx⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_base4 : IsSliceAt 1 (fun env => cFst env = cFst (cSnd env)) := by
  refine ⟨cantorPair 0 4, fun env => ?_⟩
  change _ ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 4) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))))
  · intro h
    rcases h with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hx⟩ | ⟨_, h0, _⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_base5 : IsSliceAt 1 (fun env => cFst env < cFst (cSnd env)) := by
  refine ⟨cantorPair 0 5, fun env => ?_⟩
  change _ ↔ jumpOp (jumpIter 0) (cantorPair (cantorPair 0 5) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))))
  · intro h
    rcases h with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hx⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_not {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) (fun env => ¬ P env) := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 2 e, fun env => (not_congr (he env)).trans ?_⟩
  change ¬ jumpIter N (cantorPair e env) ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 2 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_and {N1 N2 : Nat} {P1 P2 : Nat → Prop}
    (h1 : IsSliceAt N1 P1) (h2 : IsSliceAt N2 P2) :
    IsSliceAt (max N1 N2 + 1) (fun env => P1 env ∧ P2 env) := by
  rcases isSliceAt_mono (Nat.le_max_left N1 N2) h1 with ⟨e1, he1⟩
  rcases isSliceAt_mono (Nat.le_max_right N1 N2) h2 with ⟨e2, he2⟩
  refine ⟨cantorPair 3 (cantorPair e1 e2), fun env => (and_congr (he1 env) (he2 env)).trans ?_⟩
  change _ ↔ jumpOp (jumpIter (max N1 N2)) (cantorPair (cantorPair 3 (cantorPair e1 e2)) env)
  rw [jumpOp_slice_tag, cFst_pair, cSnd_pair]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_or {N1 N2 : Nat} {P1 P2 : Nat → Prop}
    (h1 : IsSliceAt N1 P1) (h2 : IsSliceAt N2 P2) :
    IsSliceAt (max N1 N2 + 1) (fun env => P1 env ∨ P2 env) := by
  rcases isSliceAt_mono (Nat.le_max_left N1 N2) h1 with ⟨e1, he1⟩
  rcases isSliceAt_mono (Nat.le_max_right N1 N2) h2 with ⟨e2, he2⟩
  refine ⟨cantorPair 4 (cantorPair e1 e2), fun env => (or_congr (he1 env) (he2 env)).trans ?_⟩
  change _ ↔ jumpOp (jumpIter (max N1 N2)) (cantorPair (cantorPair 4 (cantorPair e1 e2)) env)
  rw [jumpOp_slice_tag, cFst_pair, cSnd_pair]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_imp {N1 N2 : Nat} {P1 P2 : Nat → Prop}
    (h1 : IsSliceAt N1 P1) (h2 : IsSliceAt N2 P2) :
    IsSliceAt (max N1 N2 + 1) (fun env => P1 env → P2 env) := by
  rcases isSliceAt_mono (Nat.le_max_left N1 N2) h1 with ⟨e1, he1⟩
  rcases isSliceAt_mono (Nat.le_max_right N1 N2) h2 with ⟨e2, he2⟩
  refine ⟨cantorPair 5 (cantorPair e1 e2), fun env => (imp_congr (he1 env) (he2 env)).trans ?_⟩
  change _ ↔ jumpOp (jumpIter (max N1 N2)) (cantorPair (cantorPair 5 (cantorPair e1 e2)) env)
  rw [jumpOp_slice_tag, cFst_pair, cSnd_pair]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_ex {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) (fun env => ∃ y : Nat, P (cantorPair y env)) := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 6 e, fun env => (exists_congr (fun y => he (cantorPair y env))).trans ?_⟩
  change _ ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 6 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_all {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) (fun env => ∀ y : Nat, P (cantorPair y env)) := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 7 e, fun env => (forall_congr' (fun y => he (cantorPair y env))).trans ?_⟩
  change _ ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 7 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_weaken {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) (fun env => P (cSnd env)) := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 8 e, fun env => (he (cSnd env)).trans ?_⟩
  change _ ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 8 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))))))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩ | ⟨h0, _⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_swap {N : Nat} {P : Nat → Prop} (h : IsSliceAt N P) :
    IsSliceAt (N + 1) (fun env => P (cantorPair (cFst (cSnd env)) (cantorPair (cFst env) (cSnd (cSnd env))))) := by
  rcases h with ⟨e, he⟩
  refine ⟨cantorPair 9 e, fun env => (he _).trans ?_⟩
  change _ ↔ jumpOp (jumpIter N) (cantorPair (cantorPair 9 e) env)
  rw [jumpOp_slice_tag]
  constructor
  · intro hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩)))))))))))))
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
      ⟨_, hx⟩
    all_goals first | exact hx | exact absurd h0 (by decide)

private theorem isSliceAt_congr {N : Nat} {P Q : Nat → Prop}
    (hPQ : ∀ env, P env ↔ Q env) (hP : IsSliceAt N P) : IsSliceAt N Q := by
  rcases hP with ⟨e, he⟩
  exact ⟨e, fun env => (hPQ env).symm.trans (he env)⟩

/-- Helper: `cFst env = lookup k (cSnd env)` is a slice of some `jumpIter N`. -/
private def envLookup : Nat → Nat → Nat
  | 0, env => cFst env
  | k + 1, env => envLookup k (cSnd env)

private theorem envLookup_encodeEnv (k B : Nat) (hk : k < B) (env : Nat → Nat) :
    envLookup k (encodeEnv B env) = env k := by
  induction k generalizing B env with
  | zero =>
    cases B with
    | zero => exact absurd hk (Nat.not_lt_zero 0)
    | succ B' => exact cFst_pair (env 0) _
  | succ k' ih =>
    cases B with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ B' =>
      change envLookup k' (cSnd (cantorPair (env 0) (encodeEnv B' (fun j => env (j + 1))))) = env (k' + 1)
      rw [cSnd_pair]
      exact ih B' (Nat.lt_of_succ_lt_succ hk) (fun j => env (j + 1))

private theorem isSliceAt_envLookup (k : Nat) :
    ∃ N : Nat, IsSliceAt N (fun code => cFst code = envLookup k (cSnd code)) := by
  induction k with
  | zero => exact ⟨1, isSliceAt_base4⟩
  | succ k' ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨N + 2, isSliceAt_congr (fun code => ?_) (isSliceAt_swap (isSliceAt_weaken hN))⟩
    simp only [cFst_pair, cSnd_pair, envLookup]

private theorem isSliceAt_term (t : ArithTerm) (B : Nat) (hb : TermVarBound B t) :
    ∃ N : Nat, ∃ e : Nat,
      ∀ (env : Nat → Nat) (v : Nat),
        evalTerm t env = v ↔ jumpIter N (cantorPair e (cantorPair v (encodeEnv B env))) := by
  -- Prove a stronger statement on all `code : Nat`: `evalCode t (cSnd code) = cFst code`
  have hgen : ∃ N : Nat, IsSliceAt N (fun code =>
      ∀ env : Nat → Nat, encodeEnv B env = cSnd code → evalTerm t env = cFst code) → True := ⟨0, fun _ => trivial⟩
  clear hgen
  induction t with
  | var k =>
    rcases isSliceAt_envLookup k with ⟨N, e, he⟩
    refine ⟨N, e, fun env v => ?_⟩
    have h1 := he (cantorPair v (encodeEnv B env))
    dsimp only at h1
    rw [cFst_pair, cSnd_pair, envLookup_encodeEnv k B hb env] at h1
    exact eq_comm.trans h1
  | zero =>
    rcases isSliceAt_base0 with ⟨e, he⟩
    refine ⟨1, e, fun env v => ?_⟩
    have h1 := he (cantorPair v (encodeEnv B env))
    dsimp only at h1
    rw [cFst_pair] at h1
    exact eq_comm.trans h1
  | succ t ih =>
    rcases ih hb with ⟨N, e, he⟩
    -- P_t(u, v, enc) := jumpIter N (pair e (pair u enc))
    -- On `pair u (pair v enc)`: swap gives `pair v (pair u enc)`, weaken gives `pair u enc`
    let Pt : Nat → Prop := fun code => jumpIter N (cantorPair e code)
    have hPt : IsSliceAt N Pt := ⟨e, fun _ => Iff.rfl⟩
    have h1 := isSliceAt_swap (isSliceAt_weaken hPt)
    -- h1 is on `code` = `pair u (pair v enc)`: `Pt (pair u enc)`
    have h2 := isSliceAt_and h1 isSliceAt_base1
    have h3 := isSliceAt_ex h2
    rcases h3 with ⟨e', he'⟩
    refine ⟨max (N + 2) 1 + 1 + 1, e', fun env v => ?_⟩
    have hq := he' (cantorPair v (encodeEnv B env))
    simp only [Pt, cFst_pair, cSnd_pair] at hq
    refine (?_ : evalTerm t env + 1 = v ↔ ∃ u : Nat, jumpIter N (cantorPair e (cantorPair u (encodeEnv B env))) ∧ u + 1 = v).trans hq
    constructor
    · intro hv; exact ⟨evalTerm t env, (he env (evalTerm t env)).mp rfl, hv⟩
    · rintro ⟨u, hu, huv⟩
      rw [(he env u).mpr hu]
      exact huv
  | add t1 t2 ih1 ih2 =>
    rcases ih1 hb.1 with ⟨N1, e1, he1⟩
    rcases ih2 hb.2 with ⟨N2, e2, he2⟩
    let P1 : Nat → Prop := fun code => jumpIter N1 (cantorPair e1 code)
    let P2 : Nat → Prop := fun code => jumpIter N2 (cantorPair e2 code)
    -- Inside `∃ u1, ∃ u2`, code is `pair u2 (pair u1 (pair v enc))`:
    -- 1. `P1 (pair u1 enc)`: weaken drops `u2` → `pair u1 (pair v enc)`, swap → `pair v (pair u1 enc)`, weaken → `pair u1 enc`
    have hP1 : IsSliceAt (N1 + 3) (fun code => P1 (cantorPair (cFst (cSnd code)) (cSnd (cSnd (cSnd code))))) := by
      refine isSliceAt_congr (fun code => ?_) (isSliceAt_weaken (isSliceAt_swap (isSliceAt_weaken ⟨e1, fun _ => Iff.rfl⟩)))
      simp only [cSnd_pair]; exact Iff.rfl
    have hP2 : IsSliceAt (N2 + 4) (fun code => P2 (cantorPair (cFst code) (cSnd (cSnd (cSnd code))))) := by
      refine isSliceAt_congr (fun code => ?_)
        (isSliceAt_swap (isSliceAt_weaken (isSliceAt_swap (isSliceAt_weaken ⟨e2, fun _ => Iff.rfl⟩))))
      simp only [cFst_pair, cSnd_pair]; exact Iff.rfl
    -- 3. `u2 + u1 = v` is `isSliceAt_base2`!
    have hAll := isSliceAt_ex (isSliceAt_ex (isSliceAt_and (isSliceAt_and hP1 hP2) isSliceAt_base2))
    rcases hAll with ⟨e', he'⟩
    refine ⟨max (max (N1 + 3) (N2 + 4) + 1) 1 + 1 + 1 + 1, e', fun env v => ?_⟩
    have hq := he' (cantorPair v (encodeEnv B env))
    simp only [P1, P2, cFst_pair, cSnd_pair] at hq
    refine (?_ : evalTerm t1 env + evalTerm t2 env = v ↔
        ∃ u1 u2 : Nat,
          (jumpIter N1 (cantorPair e1 (cantorPair u1 (encodeEnv B env))) ∧
           jumpIter N2 (cantorPair e2 (cantorPair u2 (encodeEnv B env)))) ∧
          u2 + u1 = v).trans hq
    constructor
    · intro hv
      refine ⟨evalTerm t1 env, evalTerm t2 env,
        ⟨(he1 env _).mp rfl, (he2 env _).mp rfl⟩, (Nat.add_comm _ _).trans hv⟩
    · rintro ⟨u1, u2, ⟨hu1, hu2⟩, hsum⟩
      rw [(he1 env u1).mpr hu1, (he2 env u2).mpr hu2, Nat.add_comm]
      exact hsum
  | mul t1 t2 ih1 ih2 =>
    rcases ih1 hb.1 with ⟨N1, e1, he1⟩
    rcases ih2 hb.2 with ⟨N2, e2, he2⟩
    let P1 : Nat → Prop := fun code => jumpIter N1 (cantorPair e1 code)
    let P2 : Nat → Prop := fun code => jumpIter N2 (cantorPair e2 code)
    have hP1 : IsSliceAt (N1 + 3) (fun code => P1 (cantorPair (cFst (cSnd code)) (cSnd (cSnd (cSnd code))))) := by
      refine isSliceAt_congr (fun code => ?_) (isSliceAt_weaken (isSliceAt_swap (isSliceAt_weaken ⟨e1, fun _ => Iff.rfl⟩)))
      simp only [cSnd_pair]; exact Iff.rfl
    have hP2 : IsSliceAt (N2 + 4) (fun code => P2 (cantorPair (cFst code) (cSnd (cSnd (cSnd code))))) := by
      refine isSliceAt_congr (fun code => ?_)
        (isSliceAt_swap (isSliceAt_weaken (isSliceAt_swap (isSliceAt_weaken ⟨e2, fun _ => Iff.rfl⟩))))
      simp only [cFst_pair, cSnd_pair]; exact Iff.rfl
    have hAll := isSliceAt_ex (isSliceAt_ex (isSliceAt_and (isSliceAt_and hP1 hP2) isSliceAt_base3))
    rcases hAll with ⟨e', he'⟩
    refine ⟨max (max (N1 + 3) (N2 + 4) + 1) 1 + 1 + 1 + 1, e', fun env v => ?_⟩
    have hq := he' (cantorPair v (encodeEnv B env))
    simp only [P1, P2, cFst_pair, cSnd_pair] at hq
    refine (?_ : evalTerm t1 env * evalTerm t2 env = v ↔
        ∃ u1 u2 : Nat,
          (jumpIter N1 (cantorPair e1 (cantorPair u1 (encodeEnv B env))) ∧
           jumpIter N2 (cantorPair e2 (cantorPair u2 (encodeEnv B env)))) ∧
          u2 * u1 = v).trans hq
    constructor
    · intro hv
      refine ⟨evalTerm t1 env, evalTerm t2 env,
        ⟨(he1 env _).mp rfl, (he2 env _).mp rfl⟩, (Nat.mul_comm _ _).trans hv⟩
    · rintro ⟨u1, u2, ⟨hu1, hu2⟩, hmul⟩
      rw [(he1 env u1).mpr hu1, (he2 env u2).mpr hu2, Nat.mul_comm]
      exact hmul

private theorem isSliceAt_form (φ : ArithForm) (hs : UsesSetBound 0 φ)
    (B : Nat) (hb : FormVarBound B φ) :
    ∃ N : Nat, ∃ e : Nat,
      ∀ env : Nat → Nat,
        Holds φ emptySets env ↔ jumpIter N (cantorPair e (encodeEnv B env)) := by
  induction φ generalizing B with
  | eq t1 t2 =>
    rcases isSliceAt_term t1 B hb.1 with ⟨N1, e1, he1⟩
    rcases isSliceAt_term t2 B hb.2 with ⟨N2, e2, he2⟩
    have hAll := isSliceAt_ex (isSliceAt_and (N1 := N1) (N2 := N2) ⟨e1, fun _ => Iff.rfl⟩ ⟨e2, fun _ => Iff.rfl⟩)
    rcases hAll with ⟨e', he'⟩
    refine ⟨max N1 N2 + 1 + 1, e', fun env => ?_⟩
    have hq := he' (encodeEnv B env)
    refine (?_ : evalTerm t1 env = evalTerm t2 env ↔
        ∃ v : Nat, jumpIter N1 (cantorPair e1 (cantorPair v (encodeEnv B env))) ∧
                   jumpIter N2 (cantorPair e2 (cantorPair v (encodeEnv B env)))).trans hq
    constructor
    · intro h; exact ⟨evalTerm t1 env, (he1 env _).mp rfl, (he2 env _).mp h.symm⟩
    · rintro ⟨v, hv1, hv2⟩; rw [(he1 env v).mpr hv1, (he2 env v).mpr hv2]
  | lt t1 t2 =>
    rcases isSliceAt_term t1 B hb.1 with ⟨N1, e1, he1⟩
    rcases isSliceAt_term t2 B hb.2 with ⟨N2, e2, he2⟩
    -- Inside `∃ v2, ∃ v1`, code is `pair v1 (pair v2 enc)`:
    -- `t1 = v1`: swap → `pair v2 (pair v1 enc)`, weaken → `pair v1 enc`
    have hP1 : IsSliceAt (N1 + 2) (fun code => jumpIter N1 (cantorPair e1 (cantorPair (cFst code) (cSnd (cSnd code))))) := by
      refine isSliceAt_congr (fun code => ?_) (isSliceAt_swap (isSliceAt_weaken ⟨e1, fun _ => Iff.rfl⟩))
      simp only [cSnd_pair]
    -- `t2 = v2`: weaken → `pair v2 enc`
    have hP2 : IsSliceAt (N2 + 1) (fun code => jumpIter N2 (cantorPair e2 (cSnd code))) :=
      isSliceAt_weaken ⟨e2, fun _ => Iff.rfl⟩
    -- `v1 < v2` is `isSliceAt_base5`!
    have hAll := isSliceAt_ex (isSliceAt_ex (isSliceAt_and (isSliceAt_and hP1 hP2) isSliceAt_base5))
    rcases hAll with ⟨e', he'⟩
    refine ⟨max (max (N1 + 2) (N2 + 1) + 1) 1 + 1 + 1 + 1, e', fun env => ?_⟩
    have hq := he' (encodeEnv B env)
    simp only [cFst_pair, cSnd_pair] at hq
    refine (?_ : evalTerm t1 env < evalTerm t2 env ↔
        ∃ v2 v1 : Nat,
          (jumpIter N1 (cantorPair e1 (cantorPair v1 (encodeEnv B env))) ∧
           jumpIter N2 (cantorPair e2 (cantorPair v2 (encodeEnv B env)))) ∧
          v1 < v2).trans hq
    constructor
    · intro h
      exact ⟨evalTerm t2 env, evalTerm t1 env, ⟨(he1 env _).mp rfl, (he2 env _).mp rfl⟩, h⟩
    · rintro ⟨v2, v1, ⟨hv1, hv2⟩, hlt⟩
      rw [(he1 env v1).mpr hv1, (he2 env v2).mpr hv2]
      exact hlt
  | mem s _ => exact absurd hs (Nat.not_lt_zero s)
  | not φ ih =>
    rcases ih hs B hb with ⟨N, e, he⟩
    rcases isSliceAt_not (N := N) ⟨e, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    exact ⟨N + 1, e', fun env => (not_congr (he env)).trans (he' (encodeEnv B env))⟩
  | and φ ψ ih1 ih2 =>
    rcases ih1 hs.1 B hb.1 with ⟨N1, e1, he1⟩
    rcases ih2 hs.2 B hb.2 with ⟨N2, e2, he2⟩
    rcases isSliceAt_and (N1 := N1) (N2 := N2) ⟨e1, fun _ => Iff.rfl⟩ ⟨e2, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    exact ⟨_, e', fun env => (and_congr (he1 env) (he2 env)).trans (he' (encodeEnv B env))⟩
  | or φ ψ ih1 ih2 =>
    rcases ih1 hs.1 B hb.1 with ⟨N1, e1, he1⟩
    rcases ih2 hs.2 B hb.2 with ⟨N2, e2, he2⟩
    rcases isSliceAt_or (N1 := N1) (N2 := N2) ⟨e1, fun _ => Iff.rfl⟩ ⟨e2, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    exact ⟨_, e', fun env => (or_congr (he1 env) (he2 env)).trans (he' (encodeEnv B env))⟩
  | imp φ ψ ih1 ih2 =>
    rcases ih1 hs.1 B hb.1 with ⟨N1, e1, he1⟩
    rcases ih2 hs.2 B hb.2 with ⟨N2, e2, he2⟩
    rcases isSliceAt_imp (N1 := N1) (N2 := N2) ⟨e1, fun _ => Iff.rfl⟩ ⟨e2, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    exact ⟨_, e', fun env => (imp_congr (he1 env) (he2 env)).trans (he' (encodeEnv B env))⟩
  | ex φ ih =>
    rcases ih hs (B + 1) hb with ⟨N, e, he⟩
    rcases isSliceAt_ex (N := N) ⟨e, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    refine ⟨N + 1, e', fun env => ?_⟩
    exact (exists_congr (fun x => he (envCons x env))).trans (he' (encodeEnv B env))
  | all φ ih =>
    rcases ih hs (B + 1) hb with ⟨N, e, he⟩
    rcases isSliceAt_all (N := N) ⟨e, fun _ => Iff.rfl⟩ with ⟨e', he'⟩
    refine ⟨N + 1, e', fun env => ?_⟩
    exact (forall_congr' (fun x => he (envCons x env))).trans (he' (encodeEnv B env))

private theorem ARITH_represents (X : Nat → Prop) (hX : ARITH.Mem X) :
    ∃ N e : Nat, ∀ m : Nat, X m ↔ jumpIter N (cantorPair e (cantorPair m 0)) := by
  rcases hX with ⟨φ, hs, hφ⟩
  let φ' := freezeTail (fun _ => 0) φ
  have hs' : UsesSetBound 0 φ' := usesSetBound_substForm 0 _ φ hs
  have hb' : FormVarBound 1 φ' := formVarBound_freezeTail (fun _ => 0) φ
  rcases isSliceAt_form φ' hs' 1 hb' with ⟨N, e, he⟩
  refine ⟨N, e, fun m => ?_⟩
  rw [hφ m, ← holds_freezeTail φ emptySets (fun _ => 0) m]
  exact he (envCons m (fun _ => 0))

/-! ## Section 5: Diagonalization — the union of `{jumpHist n}` is NOT countable in ARITH -/

/-- Arithmetical formula `diagForm` (`UsesSetBound 1`, free var 0 = `m`) defining the omega-diagonal
set from an enumeration `E` (at set variable 0):
`¬ ∃ k, histForm(slice E k, cFst m) ∧ slice E k (pair (cFst m) (pair (cSnd m) (pair m 0)))`. -/
private def diagForm : ArithForm :=
  -- var 0 = m
  -- withUnpair (var 0): var 1 = N = cFst m, var 0 = e = cSnd m, var 2 = m
  withUnpair (ArithTerm.var 0)
    (ArithForm.not
      (ArithForm.ex
        -- var 0 = k, var 1 = e, var 2 = N, var 3 = m
        (ArithForm.and
          -- histForm with var 0 = N (so subst0 (var 2) histForm), and set 0 sliced at k (var 0)
          (sliceSet0Form (ArithTerm.var 0) (subst0 (ArithTerm.var 2) histForm))
          -- p1 = pair m 0, p2 = pair e p1, p3 = pair N p2, pair k p3 ∈ E
          (ArithForm.ex (ArithForm.and (pairEqForm (ArithTerm.var 4) ArithTerm.zero (ArithTerm.var 0))
            (ArithForm.ex (ArithForm.and (pairEqForm (ArithTerm.var 3) (ArithTerm.var 1) (ArithTerm.var 0))
              (ArithForm.ex (ArithForm.and (pairEqForm (ArithTerm.var 5) (ArithTerm.var 1) (ArithTerm.var 0))
                (memPair0 (ArithTerm.var 3) (ArithTerm.var 0)))))))))))

private theorem usesSetBound_diagForm : UsesSetBound 1 diagForm :=
  usesSetBound_withUnpair 1 _ _
    ⟨usesSetBound_sliceSet0Form Nat.zero_lt_one _ _
      (usesSetBound_substForm 1 _ _ usesSetBound_histForm),
     ⟨trivial, ⟨trivial, ⟨trivial, usesSetBound_memPair0 Nat.zero_lt_one _ _⟩⟩⟩⟩

private theorem holds_diagForm (E : Nat → Prop) (m : Nat) :
    Holds diagForm (setEnvPad (k := 1) (fun _ => E)) (envCons m (fun _ => 0)) ↔
      ¬ ∃ k : Nat,
        ArithCodeSet histForm (fun _ => False) (cFst m) (slice E k) ∧
        slice E k (cantorPair (cFst m) (cantorPair (cSnd m) (cantorPair m 0))) := by
  unfold diagForm
  rw [holds_withUnpair]
  simp only [Holds, evalTerm, envCons]
  refine not_congr (exists_congr (fun k => and_congr ?_ ?_))
  · rw [holds_sliceSet0Form (ArithTerm.var 0) (subst0 (ArithTerm.var 2) histForm) (usesSetBound_substForm 1 _ _ usesSetBound_histForm),
        holds_subst0]
    simp only [evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte]
    unfold ArithCodeSet
    apply holds_sets_congr histForm usesSetBound_histForm
    intro s hs x
    have hs0 : s = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hs)
    subst hs0
    rfl
  · constructor
    · rintro ⟨p1, hp1, p2, hp2, p3, hp3, hmem⟩
      rw [holds_pairEqForm] at hp1 hp2 hp3
      rw [holds_memPair0] at hmem
      simp only [evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte] at hp1 hp2 hp3 hmem
      rw [← hp3, ← hp2, ← hp1] at hmem
      exact hmem
    · intro hmem
      refine ⟨cantorPair m 0, ?_,
              cantorPair (cSnd m) (cantorPair m 0), ?_,
              cantorPair (cFst m) (cantorPair (cSnd m) (cantorPair m 0)), ?_, ?_⟩
      · rw [holds_pairEqForm]; rfl
      · rw [holds_pairEqForm]; rfl
      · rw [holds_pairEqForm]; rfl
      · rw [holds_memPair0]
        simp only [evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte]
        exact hmem

private theorem ARITH_union_not_countable :
    ¬ IsCountableIn ARITH (ArithCodeUnion histForm (fun _ => False)) := by
  rintro ⟨E, hE, henum⟩
  let D : Nat → Prop := fun m =>
    Holds diagForm (setEnvPad (k := 1) (fun _ => E)) (envCons m (fun _ => 0))
  have hD_mem : ARITH.Mem D :=
    ARITH_isACA0.arith_comp diagForm 1 usesSetBound_diagForm (fun _ => E) (fun _ => hE) (fun _ => 0)
  rcases ARITH_represents D hD_mem with ⟨N, e, hrep⟩
  let m := cantorPair N e
  have hDm : D m ↔ jumpIter N (cantorPair e (cantorPair m 0)) := hrep m
  have hDdef : D m ↔
      ¬ ∃ k : Nat,
        ArithCodeSet histForm (fun _ => False) N (slice E k) ∧
        slice E k (cantorPair N (cantorPair e (cantorPair m 0))) := by
    have h0 := holds_diagForm E m
    simp only [m, cFst_pair, cSnd_pair] at h0
    exact h0
  rcases henum (jumpHist N) (jumpHist_in_ARITH N) ⟨N, jumpHist_satisfies N (fun _ => False)⟩ with ⟨k0, hk0⟩
  have hSlice_iff :
      (∃ k : Nat,
        ArithCodeSet histForm (fun _ => False) N (slice E k) ∧
        slice E k (cantorPair N (cantorPair e (cantorPair m 0)))) ↔
      jumpIter N (cantorPair e (cantorPair m 0)) := by
    constructor
    · rintro ⟨k, hk_sat, hk_mem⟩
      have huniq := (jumpHist_unique N (fun _ => False) (slice E k) hk_sat
        (cantorPair N (cantorPair e (cantorPair m 0)))).mp hk_mem
      unfold jumpHist at huniq
      rw [cFst_pair, cSnd_pair] at huniq
      exact huniq.2
    · intro hiter
      refine ⟨k0, ?_, ?_⟩
      · unfold ArithCodeSet
        refine (holds_sets_congr histForm usesSetBound_histForm (fun s hs x => ?_) _).mp
          (jumpHist_satisfies N (fun _ => False))
        have hs0 : s = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hs)
        subst hs0
        exact hk0 x
      · apply (hk0 (cantorPair N (cantorPair e (cantorPair m 0)))).mp
        unfold jumpHist
        rw [cFst_pair, cSnd_pair]
        exact ⟨Nat.le_refl N, hiter⟩
  have hcontra : jumpIter N (cantorPair e (cantorPair m 0)) ↔
      ¬ jumpIter N (cantorPair e (cantorPair m 0)) :=
    hDm.symm.trans (hDdef.trans (not_congr hSlice_iff))
  have hnot : ¬ jumpIter N (cantorPair e (cantorPair m 0)) := fun h => hcontra.mp h h
  exact hnot (hcontra.mpr hnot)

private theorem ARITH_slice_countable (n : Nat) :
    IsCountableIn ARITH (ArithCodeSet histForm (fun _ => False) n) := by
  -- Constant sequence `E(pair k m) := jumpHist n m`
  let E : Nat → Prop := fun p => jumpHist n (cSnd p)
  have hE : ARITH.Mem E := by
    let f : ArithForm := withUnpair (ArithTerm.var 0) (ArithForm.mem 0 (ArithTerm.var 0))
    have hb : UsesSetBound 1 f := usesSetBound_withUnpair 1 _ _ Nat.zero_lt_one
    have hc := ARITH_isACA0.arith_comp f 1 hb (fun _ => jumpHist n) (fun _ => jumpHist_in_ARITH n) (fun _ => 0)
    refine ARITH.ext _ E (fun p => ?_) hc
    simp only [f, holds_withUnpair, Holds, evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte, E]
  refine ⟨E, hE, fun X _ hX => ⟨0, fun m => ?_⟩⟩
  unfold slice E
  rw [cSnd_pair]
  exact jumpHist_unique n (fun _ => False) X hX m

private theorem usesSetBound_mono {k1 k2 : Nat} (hle : k1 ≤ k2) {φ : ArithForm}
    (h : UsesSetBound k1 φ) : UsesSetBound k2 φ := by
  induction φ with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | mem _ _ => exact Nat.lt_of_lt_of_le h hle
  | not _ ih => exact ih h
  | and _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih h
  | all _ ih => exact ih h

private theorem ARITH_not_principle : ¬ CountableUnionArithPrinciple ARITH := by
  intro hp
  have hEmpty : ARITH.Mem (fun _ => False) :=
    ⟨ArithForm.lt ArithTerm.zero ArithTerm.zero, trivial,
      fun _ => ⟨False.elim, fun h => Nat.not_lt_zero 0 h⟩⟩
  exact ARITH_union_not_countable
    (hp histForm (fun _ => False) (usesSetBound_mono (by decide : 1 ≤ 2) usesSetBound_histForm)
      hEmpty ARITH_slice_countable)

/-! ## Section 6: Positive witnesses — FullOmegaModel and uniform enumerations -/

private theorem FullOmegaModel_isACA0 : IsACA0Model FullOmegaModel where
  nonempty := ⟨fun _ => False, trivial⟩
  arith_comp _ _ _ _ _ _ := trivial

private theorem FullOmegaModel_union_countable :
    IsCountableIn FullOmegaModel (ArithCodeUnion histForm (fun _ => False)) := by
  let E : Nat → Prop := fun p => jumpHist (cFst p) (cSnd p)
  refine ⟨E, trivial, fun X _ hX => ?_⟩
  rcases hX with ⟨n, hn⟩
  refine ⟨n, fun m => ?_⟩
  unfold slice E
  rw [cFst_pair, cSnd_pair]
  exact jumpHist_unique n (fun _ => False) X hn m

/-- Arithmetical re-indexing formula merging a 2D enumeration `U` into a 1D enumeration `E`:
`E(p) ↔ ∃ n k m, pair (pair n k) m = p ∧ pair n (pair k m) ∈ U`. -/
private def mergeEnumForm : ArithForm :=
  -- var 0 = p
  -- withUnpair (var 0): var 1 = nk = pair n k, var 0 = m, var 2 = p
  withUnpair (ArithTerm.var 0)
    -- withUnpair (var 1): var 1 = n, var 0 = k, var 2 = m
    (withUnpair (ArithTerm.var 1)
      -- p1 = pair k m, pair n p1 ∈ U
      (ArithForm.ex (ArithForm.and
        (pairEqForm (ArithTerm.var 1) (ArithTerm.var 3) (ArithTerm.var 0))
        (memPair0 (ArithTerm.var 2) (ArithTerm.var 0)))))

private theorem usesSetBound_mergeEnumForm : UsesSetBound 1 mergeEnumForm :=
  usesSetBound_withUnpair 1 _ _
    (usesSetBound_withUnpair 1 _ _ ⟨trivial, usesSetBound_memPair0 Nat.zero_lt_one _ _⟩)

private theorem holds_mergeEnumForm (U : Nat → Prop) (p : Nat) :
    Holds mergeEnumForm (setEnvPad (k := 1) (fun _ => U)) (envCons p (fun _ => 0)) ↔
      U (cantorPair (cFst (cFst p)) (cantorPair (cSnd (cFst p)) (cSnd p))) := by
  unfold mergeEnumForm
  rw [holds_withUnpair, holds_withUnpair]
  simp only [Holds, evalTerm, envCons]
  constructor
  · rintro ⟨km, hkm, hmem⟩
    rw [holds_pairEqForm] at hkm
    rw [holds_memPair0] at hmem
    simp only [evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte] at hkm hmem
    rw [← hkm] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair (cSnd (cFst p)) (cSnd p), ?_, ?_⟩
    · rw [holds_pairEqForm]; rfl
    · rw [holds_memPair0]
      simp only [evalTerm, envCons, setEnvPad, Nat.zero_lt_one, ↓reduceDIte]
      exact hmem

private theorem uniform_enum_implies_principle (M : OmegaModel)
    (hM : IsACA0Model M) (hU : HasUniformEnumerations M) :
    CountableUnionArithPrinciple M := by
  intro φ P hφ hP hcnt
  rcases hU φ P hφ hP hcnt with ⟨U, hUM, hUenum⟩
  let E : Nat → Prop := fun p =>
    Holds mergeEnumForm (setEnvPad (k := 1) (fun _ => U)) (envCons p (fun _ => 0))
  have hEM : M.Mem E :=
    hM.arith_comp mergeEnumForm 1 usesSetBound_mergeEnumForm (fun _ => U) (fun _ => hUM) (fun _ => 0)
  refine ⟨E, hEM, fun X hXM hX => ?_⟩
  rcases hX with ⟨n, hn⟩
  rcases hUenum n X hXM hn with ⟨k, hk⟩
  refine ⟨cantorPair n k, fun m => (hk m).trans ?_⟩
  unfold slice E
  rw [holds_mergeEnumForm, cFst_pair, cSnd_pair, cFst_pair, cSnd_pair]

end OMA.S_mo_435160.Proof

theorem OMA.solution : type_of% @OMA.S_mo_435160.main := by
  refine ⟨?_, OMA.S_mo_435160.Proof.FullOmegaModel_isACA0,
          OMA.S_mo_435160.Proof.uniform_enum_implies_principle⟩
  refine ⟨OMA.S_mo_435160.Proof.ARITH,
          OMA.S_mo_435160.Proof.ARITH_isACA0,
          OMA.S_mo_435160.Proof.ARITH_minimal,
          OMA.S_mo_435160.Proof.ARITH_not_principle,
          OMA.S_mo_435160.Proof.histForm,
          OMA.S_mo_435160.Proof.usesSetBound_histForm,
          fun n => ⟨⟨OMA.S_mo_435160.Proof.jumpHist n,
                     OMA.S_mo_435160.Proof.jumpHist_in_ARITH n,
                     OMA.S_mo_435160.Proof.jumpHist_satisfies n (fun _ => False),
                     fun Y _ hY => OMA.S_mo_435160.Proof.jumpHist_unique n (fun _ => False) Y hY⟩,
                    OMA.S_mo_435160.Proof.ARITH_slice_countable n⟩,
          OMA.S_mo_435160.Proof.ARITH_union_not_countable,
          OMA.S_mo_435160.Proof.FullOmegaModel_union_countable⟩

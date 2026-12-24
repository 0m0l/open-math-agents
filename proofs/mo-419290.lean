import OMAStatements.S_mo_419290
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mo419290Proof
open OMA.S_mo_419290 Computability Turing StateTransition Function
private lemma evalsInTime_step {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (h1 : f a = some b) (h2 : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) := by
  obtain ⟨e⟩ := h2
  refine ⟨{ steps := e.steps + 1, evals_in_steps := ?_, steps_le_m := Nat.succ_le_succ e.steps_le_m }⟩
  rw [Function.iterate_succ_apply]
  have h0 : flip bind f (some a) = some b := h1
  rw [h0]; exact e.evals_in_steps
private lemma evalsInTime_one {σ : Type} {f : σ → Option σ} {a b : σ} (h1 : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  evalsInTime_step h1 ⟨EvalsToInTime.refl f b⟩
private lemma evalsInTime_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m1 m2 : ℕ} (h1 : Nonempty (EvalsToInTime f a (some b) m1))
    (h2 : Nonempty (EvalsToInTime f b c m2)) :
    Nonempty (EvalsToInTime f a c (m1 + m2)) := by
  obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
  refine ⟨{ steps := e2.steps + e1.steps, evals_in_steps := ?_,
            steps_le_m := by have := e1.steps_le_m; have := e2.steps_le_m; omega }⟩
  rw [Function.iterate_add_apply, e1.evals_in_steps, e2.evals_in_steps]
private lemma evalsInTime_mono {σ : Type} {f : σ → Option σ} {a : σ} {c : Option σ}
    {m1 m2 : ℕ} (h : Nonempty (EvalsToInTime f a c m1)) (hle : m1 ≤ m2) :
    Nonempty (EvalsToInTime f a c m2) := by
  obtain ⟨e⟩ := h
  exact ⟨{ steps := e.steps, evals_in_steps := e.evals_in_steps,
           steps_le_m := le_trans e.steps_le_m hle }⟩
inductive Prog (K : Type) : Type
  | skip : Prog K
  | push : K → Γ' → Prog K
  | seq : Prog K → Prog K → Prog K
  | popCases : K → Prog K → Prog K → Prog K → Prog K → Prog K → Prog K → Prog K → Prog K
  | whileNE : K → Prog K → Prog K
namespace Prog
def size {K : Type} : Prog K → ℕ
  | .skip => 0
  | .push _ _ => 1
  | .seq p q => p.size + q.size
  | .popCases _ p0 p1 p2 p3 p4 p5 p6 =>
      1 + p0.size + p1.size + p2.size + p3.size + p4.size + p5.size + p6.size
  | .whileNE _ b => 1 + b.size
def entry {K : Type} (p : Prog K) (base exit : ℕ) : ℕ :=
  if p.size = 0 then exit else base
def mkPopStmt {K Λ : Type} (k : K) (l0 l1 l2 l3 l4 l5 l6 : Λ) :
    TM2.Stmt (fun _ : K => Γ') Λ (Option Γ') :=
  .pop k (fun _ o => o)
    (.branch (fun v => decide (v = none)) (.goto fun _ => l0)
    (.branch (fun v => decide (v = some .blank)) (.goto fun _ => l1)
    (.branch (fun v => decide (v = some (.bit false))) (.goto fun _ => l2)
    (.branch (fun v => decide (v = some (.bit true))) (.goto fun _ => l3)
    (.branch (fun v => decide (v = some .bra)) (.goto fun _ => l4)
    (.branch (fun v => decide (v = some .ket)) (.goto fun _ => l5)
      (.goto fun _ => l6)))))))
def toLbl (N i : ℕ) : Fin (N + 1) :=
  if h : i < N + 1 then ⟨i, h⟩ else ⟨N, Nat.lt_succ_self N⟩
lemma toLbl_eq {N i : ℕ} (h : i ≤ N) : toLbl N i = ⟨i, Nat.lt_succ_of_le h⟩ :=
  dif_pos (Nat.lt_succ_of_le h)
def fetch {K : Type} (N : ℕ) :
    Prog K → ℕ → ℕ → ℕ → TM2.Stmt (fun _ : K => Γ') (Fin (N + 1)) (Option Γ')
  | .skip, _, exit, _ => .goto fun _ => toLbl N exit
  | .push k a, _, exit, _ => .push k (fun _ => a) (.goto fun _ => toLbl N exit)
  | .seq p q, base, exit, pc =>
      if pc < base + p.size then fetch N p base (entry q (base + p.size) exit) pc
      else fetch N q (base + p.size) exit pc
  | .popCases k p0 p1 p2 p3 p4 p5 p6, base, exit, pc =>
      let b0 := base + 1
      let b1 := b0 + p0.size
      let b2 := b1 + p1.size
      let b3 := b2 + p2.size
      let b4 := b3 + p3.size
      let b5 := b4 + p4.size
      let b6 := b5 + p5.size
      if pc = base then
        mkPopStmt k (toLbl N (entry p0 b0 exit)) (toLbl N (entry p1 b1 exit))
          (toLbl N (entry p2 b2 exit)) (toLbl N (entry p3 b3 exit))
          (toLbl N (entry p4 b4 exit)) (toLbl N (entry p5 b5 exit))
          (toLbl N (entry p6 b6 exit))
      else if pc < b1 then fetch N p0 b0 exit pc
      else if pc < b2 then fetch N p1 b1 exit pc
      else if pc < b3 then fetch N p2 b2 exit pc
      else if pc < b4 then fetch N p3 b3 exit pc
      else if pc < b5 then fetch N p4 b4 exit pc
      else if pc < b6 then fetch N p5 b5 exit pc
      else fetch N p6 b6 exit pc
  | .whileNE k b, base, exit, pc =>
      if pc = base then
        .peek k (fun _ o => o)
          (.branch (fun v => decide (v = none))
            (.goto fun _ => toLbl N exit)
            (.goto fun _ => toLbl N (entry b (base + 1) base)))
      else fetch N b (base + 1) base pc
def compile {K : Type} [DecidableEq K] [Fintype K] (k₀ k₁ : K) (p : Prog K) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ _ := Γ'
  Λ := Fin (p.size + 1)
  main := ⟨0, Nat.succ_pos _⟩
  σ := Option Γ'
  initialState := none
  m l :=
    if l.1 < p.size then fetch p.size p 0 p.size l.1
    else .load (fun _ => none) .halt
def mkCfg {K : Type} (N i : ℕ) (v : Option Γ') (stk : K → List Γ') :
    TM2.Cfg (fun _ : K => Γ') (Fin (N + 1)) (Option Γ') :=
  { l := some (toLbl N i), var := v, stk := stk }
def Runs {K : Type} [DecidableEq K] (p : Prog K) (stk stk' : K → List Γ') (t : ℕ) : Prop :=
  ∀ (N base exit : ℕ) (m : Fin (N + 1) → TM2.Stmt (fun _ : K => Γ') (Fin (N + 1)) (Option Γ')),
    (hb : base + p.size ≤ N) → exit ≤ N →
    (∀ pc, base ≤ pc → (hhi : pc < base + p.size) →
      m ⟨pc, Nat.lt_succ_of_le (le_trans (le_of_lt hhi) hb)⟩ = fetch N p base exit pc) →
    ∀ v : Option Γ', ∃ v' : Option Γ',
      Nonempty (EvalsToInTime (TM2.step m) (mkCfg N (entry p base exit) v stk)
        (some (mkCfg N exit v' stk')) t)
private lemma one_step {K : Type} [DecidableEq K] {N pc : ℕ}
    {m : Fin (N + 1) → TM2.Stmt (fun _ : K => Γ') (Fin (N + 1)) (Option Γ')}
    {v : Option Γ'} {stk : K → List Γ'}
    {c' : TM2.Cfg (fun _ : K => Γ') (Fin (N + 1)) (Option Γ')}
    (hpc : pc ≤ N)
    (hs : TM2.stepAux (m ⟨pc, Nat.lt_succ_of_le hpc⟩) v stk = c') :
    Nonempty (EvalsToInTime (TM2.step m) (mkCfg N pc v stk) (some c') 1) :=
  evalsInTime_one (by simp [mkCfg, toLbl_eq hpc, TM2.step, hs])
lemma runs_mono {K : Type} [DecidableEq K] {p : Prog K} {s s' : K → List Γ'} {t t' : ℕ}
    (h : Runs p s s' t) (hle : t ≤ t') : Runs p s s' t' := fun N base exit m hb he hf v =>
  let ⟨v', hv⟩ := h N base exit m hb he hf v
  ⟨v', evalsInTime_mono hv hle⟩
lemma runs_skip {K : Type} [DecidableEq K] (s : K → List Γ') : Runs .skip s s 0 :=
  fun _ _ _ _ _ _ _ v => ⟨v, ⟨EvalsToInTime.refl _ _⟩⟩
lemma runs_push {K : Type} [DecidableEq K] (k : K) (a : Γ') (s : K → List Γ') :
    Runs (.push k a) s (update s k (a :: s k)) 1 := by
  intro N base exit m hb _ hfetch v
  rw [show entry (.push k a) base exit = base from rfl]
  have hlt : base < base + (Prog.push k a).size := by simp [size]
  exact ⟨v, one_step (by simp [size] at hb; omega) (by rw [hfetch base le_rfl hlt]; rfl)⟩
lemma runs_seq {K : Type} [DecidableEq K] {p q : Prog K} {s1 s2 s3 : K → List Γ'} {t1 t2 : ℕ}
    (hp : Runs p s1 s2 t1) (hq : Runs q s2 s3 t2) :
    Runs (.seq p q) s1 s3 (t1 + t2) := by
  intro N base exit m hb he hfetch v
  have hb' : base + (p.size + q.size) ≤ N := hb
  let mid := entry q (base + p.size) exit
  have hmid : mid ≤ N := by dsimp [mid, entry]; split <;> omega
  have hent : entry (.seq p q) base exit = entry p base mid := by
    simp only [entry, size, mid]; by_cases h1 : p.size = 0 <;> by_cases h2 : q.size = 0 <;> simp_all
  obtain ⟨v1, h1⟩ := hp N base mid m (by omega) hmid
    (fun pc hlo hhi => by
      rw [hfetch pc hlo (by simp [size]; omega)]; simp [fetch, hhi, mid]) v
  obtain ⟨v2, h2⟩ := hq N (base + p.size) exit m (by omega) he
    (fun pc hlo hhi => by
      rw [hfetch pc (by omega) (by simp [size]; omega)]; simp [fetch, Nat.not_lt.mpr hlo]) v1
  rw [hent]; exact ⟨v2, evalsInTime_trans h1 h2⟩
def selBranch {K : Type} (p0 p1 p2 p3 p4 p5 p6 : Prog K) : Option Γ' → Prog K
  | none => p0
  | some .blank => p1
  | some (.bit false) => p2
  | some (.bit true) => p3
  | some .bra => p4
  | some .ket => p5
  | some .comma => p6
lemma runs_popCases {K : Type} [DecidableEq K] (k : K) (p0 p1 p2 p3 p4 p5 p6 : Prog K)
    (s s' : K → List Γ') (t : ℕ)
    (h : Runs (selBranch p0 p1 p2 p3 p4 p5 p6 (s k).head?)
          (update s k (s k).tail) s' t) :
    Runs (.popCases k p0 p1 p2 p3 p4 p5 p6) s s' (1 + t) := by
  intro N base exit m hb he hfetch v
  have hb' : base + (1 + p0.size + p1.size + p2.size + p3.size + p4.size + p5.size + p6.size) ≤ N :=
    hb
  have h0 := hfetch base le_rfl (by simp only [size]; omega)
  have go : ∀ (tgt : ℕ) (sub : Prog K),
      base + 1 ≤ tgt →
      tgt + sub.size ≤ base + 1 + p0.size + p1.size + p2.size + p3.size + p4.size + p5.size + p6.size →
      TM2.stepAux (m ⟨base, by omega⟩) v s =
        mkCfg N (entry sub tgt exit) (s k).head? (update s k (s k).tail) →
      (∀ pc, tgt ≤ pc → pc < tgt + sub.size →
        fetch N (.popCases k p0 p1 p2 p3 p4 p5 p6) base exit pc = fetch N sub tgt exit pc) →
      Runs sub (update s k (s k).tail) s' t →
      ∃ v', Nonempty (EvalsToInTime (TM2.step m)
        (mkCfg N (entry (.popCases k p0 p1 p2 p3 p4 p5 p6) base exit) v s)
        (some (mkCfg N exit v' s')) (1 + t)) := by
    intro tgt sub hlo hhi hs hf hr
    have hent : entry (.popCases k p0 p1 p2 p3 p4 p5 p6) base exit = base :=
      if_neg (by simp only [size]; omega)
    rw [hent]
    have h1 := one_step (N := N) (pc := base) (m := m) (by omega) hs
    obtain ⟨v', h2⟩ := hr N tgt exit m (by omega) he
      (fun pc a b => by rw [hfetch pc (by omega) (by simp only [size]; omega), hf pc a b]) (s k).head?
    exact ⟨v', evalsInTime_trans h1 h2⟩
  rcases hsk : s k with _ | ⟨hd, tl⟩
  · exact go (base + 1) p0 (by omega) (by omega)
      (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
      (fun pc a b => by simp only [fetch]; rw [if_neg (by omega), if_pos (by omega)])
      (by simpa [hsk, selBranch] using h)
  · cases hd with
    | blank =>
      exact go (base + 1 + p0.size) p1 (by omega) (by omega)
        (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
        (fun pc a b => by simp only [fetch]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
        (by simpa [hsk, selBranch] using h)
    | bit b =>
      cases b with
      | false =>
        exact go (base + 1 + p0.size + p1.size) p2 (by omega) (by omega)
          (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
          (fun pc a b => by
            simp only [fetch]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])
          (by simpa [hsk, selBranch] using h)
      | true =>
        exact go (base + 1 + p0.size + p1.size + p2.size) p3 (by omega) (by omega)
          (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
          (fun pc a b => by
            simp only [fetch]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos (by omega)])
          (by simpa [hsk, selBranch] using h)
    | bra =>
      exact go (base + 1 + p0.size + p1.size + p2.size + p3.size) p4 (by omega) (by omega)
        (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
        (fun pc a b => by
          simp only [fetch]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos (by omega)])
        (by simpa [hsk, selBranch] using h)
    | ket =>
      exact go (base + 1 + p0.size + p1.size + p2.size + p3.size + p4.size) p5 (by omega) (by omega)
        (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
        (fun pc a b => by
          simp only [fetch]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_pos (by omega)])
        (by simpa [hsk, selBranch] using h)
    | comma =>
      exact go (base + 1 + p0.size + p1.size + p2.size + p3.size + p4.size + p5.size) p6
        (by omega) (by omega)
        (by simp [h0, fetch, mkPopStmt, hsk, mkCfg])
        (fun pc a b => by
          simp only [fetch]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega)])
        (by simpa [hsk, selBranch] using h)
lemma runs_whileNE_nil {K : Type} [DecidableEq K] (k : K) (b : Prog K) (s : K → List Γ')
    (h : s k = []) : Runs (.whileNE k b) s s 1 := by
  intro N base exit m hb _ hfetch v
  rw [show entry (.whileNE k b) base exit = base from if_neg (by simp [size])]
  have hlt : base < base + (Prog.whileNE k b).size := by simp [size]
  refine ⟨none, one_step (by simp [size] at hb; omega) ?_⟩
  rw [hfetch base le_rfl hlt]; simp [fetch, h, mkCfg]
lemma runs_whileNE_cons {K : Type} [DecidableEq K] (k : K) (b : Prog K) (s s1 s2 : K → List Γ')
    (t1 t2 : ℕ) (hne : s k ≠ []) (hb1 : Runs b s s1 t1) (hb2 : Runs (.whileNE k b) s1 s2 t2) :
    Runs (.whileNE k b) s s2 (1 + t1 + t2) := by
  intro N base exit m hb he hfetch v
  have hent : entry (.whileNE k b) base exit = base := if_neg (by simp [size])
  rw [hent]
  have hb' : base + (1 + b.size) ≤ N := hb
  have hne' : (s k).head? ≠ none := by cases hs : s k <;> simp_all
  have h1 : Nonempty (EvalsToInTime (TM2.step m) (mkCfg N base v s)
      (some (mkCfg N (entry b (base + 1) base) (s k).head? s)) 1) := by
    refine one_step (by omega) ?_
    rw [hfetch base le_rfl (by simp only [size]; omega)]; simp [fetch, hne', mkCfg]
  obtain ⟨v1, h2⟩ := hb1 N (base + 1) base m (by omega) (by omega)
    (fun pc a c => by
      rw [hfetch pc (by omega) (by simp only [size]; omega)]
      simp [fetch, show pc ≠ base by omega]) (s k).head?
  obtain ⟨v2, h3⟩ := hb2 N base exit m hb he hfetch v1
  rw [hent] at h3
  exact ⟨v2, evalsInTime_trans (evalsInTime_trans h1 h2) h3⟩
lemma toPolyTime {K α β : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (p : Prog K) (ea : α → List Γ') (eb : β → List Γ') (f : α → β)
    (poly : Polynomial ℕ)
    (hrun : ∀ a : α, ∃ t : ℕ,
      t + 1 ≤ poly.eval (ea a).length ∧
      Runs p (fun k => if k = k₀ then ea a else [])
             (fun k => if k = k₁ then eb (f a) else []) t) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  let tm := compile k₀ k₁ p
  have hall : ∀ a : α, Nonempty (TM2OutputsInTime tm
      (List.map (Equiv.refl Γ').invFun (ea a))
      (some (List.map (Equiv.refl Γ').invFun (eb (f a))))
      (poly.eval (ea a).length)) := by
    intro a
    obtain ⟨t, hle, hr⟩ := hrun a
    have hinit : initList tm (List.map (Equiv.refl Γ').invFun (ea a)) =
        mkCfg p.size 0 none (fun k => if k = k₀ then ea a else []) := by
      unfold initList mkCfg; dsimp only [tm, compile]; rw [toLbl_eq (Nat.zero_le _)]
      congr 1; funext k; by_cases hk : k = k₀ <;> [subst hk; skip] <;> simp [*]; rfl
    obtain ⟨v', h1⟩ := hr p.size 0 p.size tm.m (Nat.zero_add p.size).le le_rfl
      (fun pc _ hhi => if_pos (show pc < p.size by omega)) none
    rw [show entry p 0 p.size = 0 by dsimp [entry]; split <;> omega] at h1
    have hhalt : Nonempty (EvalsToInTime tm.step
        (mkCfg p.size p.size v' (fun k : K => if k = k₁ then eb (f a) else []))
        (some (haltList tm (List.map (Equiv.refl Γ').invFun (eb (f a))))) 1) := by
      refine evalsInTime_one ?_
      change TM2.step tm.m _ = _
      simp only [mkCfg, toLbl_eq (le_refl p.size), TM2.step, tm, compile,
        lt_self_iff_false, ↓reduceIte, TM2.stepAux]
      unfold haltList; dsimp only [compile]
      congr 2; funext k; by_cases hk : k = k₁ <;> [subst hk; skip] <;> simp [*]
    rw [TM2OutputsInTime, hinit]
    exact evalsInTime_mono (evalsInTime_trans h1 hhalt) hle
  exact ⟨{ tm := tm, inputAlphabet := Equiv.refl Γ', outputAlphabet := Equiv.refl Γ',
           time := poly, outputsFun := fun a => Classical.choice (hall a) }⟩
private def liftStmtAux {K : Type} {M : ℕ} :
    TM2.Stmt (fun _ : K => Γ') (Fin (M + 1)) (Option Γ') →
    TM2.Stmt (fun s : Sum K Unit => Sum.casesOn s (fun _ => Γ') (fun _ => Bool))
      (Fin (M + 2)) (Option Γ')
  | .push k g q => .push (Sum.inl k) g (liftStmtAux q)
  | .peek k g q => .peek (Sum.inl k) g (liftStmtAux q)
  | .pop k g q => .pop (Sum.inl k) g (liftStmtAux q)
  | .load g q => .load g (liftStmtAux q)
  | .branch g q1 q2 => .branch g (liftStmtAux q1) (liftStmtAux q2)
  | .goto g => .goto (fun v => ⟨(g v).1, by omega⟩)
  | .halt => .halt
lemma toPolyTimeBool {K α : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (p : Prog K) (ea : α → List Γ') (f : α → Bool)
    (poly : Polynomial ℕ)
    (hrun : ∀ a : α, ∃ t : ℕ,
      t + 3 ≤ poly.eval (ea a).length ∧
      Runs p (fun k => if k = k₀ then ea a else [])
             (fun k => if k = k₁ then [.bit (f a)] else []) t) :
    Nonempty (TM2ComputableInPolyTime ea Computability.encodeBool f) := by
  let Γs : Sum K Unit → Type := fun s => Sum.casesOn s (fun _ => Γ') (fun _ => Bool)
  let tm : FinTM2 :=
    { K := Sum K Unit
      k₀ := Sum.inl k₀
      k₁ := Sum.inr ()
      Γ := Γs
      Λ := Fin (p.size + 2)
      main := ⟨0, by omega⟩
      σ := Option Γ'
      initialState := none
      m := fun l =>
        if l.1 < p.size then liftStmtAux (fetch p.size p 0 p.size l.1)
        else if l.1 = p.size then
          .pop (Sum.inl k₁) (fun _ o => o)
            (.branch (fun v => decide (v = some (.bit true)))
              (.push (Sum.inr ()) (fun _ => true) (.goto fun _ => ⟨p.size + 1, by omega⟩))
              (.push (Sum.inr ()) (fun _ => false) (.goto fun _ => ⟨p.size + 1, by omega⟩)))
        else .load (fun _ => none) .halt }
  let embedStk : (K → List Γ') → (∀ s : Sum K Unit, List (Γs s)) :=
    fun stk s => Sum.casesOn s stk (fun _ => [])
  let embedCfg : TM2.Cfg (fun _ : K => Γ') (Fin (p.size + 1)) (Option Γ') → tm.Cfg :=
    fun c => { l := c.l.map (fun x => ⟨x.1, by omega⟩), var := c.var, stk := embedStk c.stk }
  have hupd_inl : ∀ (stk : K → List Γ') (k : K) (xs : List Γ'),
      update (embedStk stk) (Sum.inl k) xs = embedStk (update stk k xs) := by
    intro stk k xs; funext s; cases s with
    | inl k' => by_cases h : k' = k <;> [subst h; skip] <;> simp [update, embedStk, *]
    | inr u => simp [update, embedStk]
  have hlift_aux : ∀ (st : TM2.Stmt (fun _ : K => Γ') (Fin (p.size + 1)) (Option Γ'))
      (v : Option Γ') (stk : K → List Γ'),
      TM2.stepAux (liftStmtAux st) v (embedStk stk) = embedCfg (TM2.stepAux st v stk) := by
    intro st; induction st with
    | push k g q ih =>
      intro v stk; simp only [liftStmtAux, TM2.stepAux]
      change TM2.stepAux (liftStmtAux q) v (update (embedStk stk) (Sum.inl k) (g v :: stk k)) = _
      rw [hupd_inl]; exact ih _ _
    | peek k g q ih => intro v stk; exact ih (g v (stk k).head?) stk
    | pop k g q ih =>
      intro v stk; simp only [liftStmtAux, TM2.stepAux]
      change TM2.stepAux (liftStmtAux q) (g v (stk k).head?)
        (update (embedStk stk) (Sum.inl k) (stk k).tail) = _
      rw [hupd_inl]; exact ih _ _
    | load g q ih => intro v stk; exact ih (g v) stk
    | branch g q1 q2 ih1 ih2 =>
      intro v stk; simp only [liftStmtAux, TM2.stepAux]; cases g v <;> [exact ih2 v stk; exact ih1 v stk]
    | goto g => intro _ _; rfl
    | halt => intro _ _; rfl
  let m0 : Fin (p.size + 1) → TM2.Stmt (fun _ : K => Γ') (Fin (p.size + 1)) (Option Γ') :=
    fun l => if l.1 < p.size then fetch p.size p 0 p.size l.1 else .halt
  have hnone0 : ∀ k, (flip bind (TM2.step m0))^[k] none = none := fun k => by
    induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
  have hsim : ∀ (n : ℕ) (c c' : TM2.Cfg (fun _ : K => Γ') (Fin (p.size + 1)) (Option Γ')),
      c'.l.isSome = true →
      (flip bind (TM2.step m0))^[n] (some c) = some c' →
      (flip bind tm.step)^[n] (some (embedCfg c)) = some (embedCfg c') := by
    intro n; induction n with
    | zero => intro c c' _ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; rw [h]; rfl
    | succ n ih =>
      intro c c' hsome h
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c with ⟨cl, cv, cs⟩
      rcases cl with _ | lbl
      · have h0 : flip bind (TM2.step m0) (some { l := none, var := cv, stk := cs }) = none := rfl
        rw [h0, hnone0] at h; cases h
      · by_cases hlt : lbl.1 < p.size
        · have hs0 : flip bind (TM2.step m0) (some { l := some lbl, var := cv, stk := cs }) =
              some (TM2.stepAux (fetch p.size p 0 p.size lbl.1) cv cs) := by
            have : TM2.step m0 { l := some lbl, var := cv, stk := cs } =
                some (TM2.stepAux (fetch p.size p 0 p.size lbl.1) cv cs) := by
              simp only [TM2.step, m0, if_pos hlt]
            exact this
          have hst : flip bind tm.step (some (embedCfg { l := some lbl, var := cv, stk := cs })) =
              some (embedCfg (TM2.stepAux (fetch p.size p 0 p.size lbl.1) cv cs)) := by
            have : TM2.step tm.m (embedCfg { l := some lbl, var := cv, stk := cs }) =
                some (embedCfg (TM2.stepAux (fetch p.size p 0 p.size lbl.1) cv cs)) := by
              simp only [TM2.step, embedCfg, Option.map_some, tm, if_pos hlt, hlift_aux]; rfl
            exact this
          rw [hs0] at h; rw [hst]; exact ih _ _ hsome h
        · have hs0 : flip bind (TM2.step m0) (some { l := some lbl, var := cv, stk := cs }) =
              some { l := none, var := cv, stk := cs } := by
            have : TM2.step m0 { l := some lbl, var := cv, stk := cs } =
                some { l := none, var := cv, stk := cs } := by
              simp only [TM2.step, m0, if_neg hlt, TM2.stepAux]
            exact this
          rw [hs0] at h
          cases n with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at h
            rw [← h] at hsome; cases hsome
          | succ n' =>
            rw [Function.iterate_succ_apply] at h
            have h1 : flip bind (TM2.step m0) (some { l := none, var := cv, stk := cs }) = none := rfl
            rw [h1, hnone0] at h; cases h
  have hall : ∀ a : α, Nonempty (TM2OutputsInTime tm
      (List.map (Equiv.refl Γ').invFun (ea a))
      (some (List.map (Equiv.refl Bool).invFun (Computability.encodeBool (f a))))
      (poly.eval (ea a).length)) := by
    intro a
    obtain ⟨t, hle, hr⟩ := hrun a
    obtain ⟨v', h1'⟩ := hr p.size 0 p.size m0 (Nat.zero_add p.size).le le_rfl
      (fun pc _ hhi => if_pos (show pc < p.size by omega)) none
    rw [show entry p 0 p.size = 0 by dsimp [entry]; split <;> omega] at h1'
    rcases h1' with ⟨ev⟩
    have h1 : Nonempty (EvalsToInTime tm.step
        (embedCfg (mkCfg p.size 0 none (fun k => if k = k₀ then ea a else [])))
        (some (embedCfg (mkCfg p.size p.size v'
          (fun k => if k = k₁ then [.bit (f a)] else [])))) t) :=
      ⟨{ steps := ev.steps, evals_in_steps := hsim ev.steps _ _ rfl ev.evals_in_steps,
         steps_le_m := ev.steps_le_m }⟩
    have hinit : initList tm (List.map (Equiv.refl Γ').invFun (ea a)) =
        embedCfg (mkCfg p.size 0 none (fun k => if k = k₀ then ea a else [])) := by
      unfold initList; dsimp only [embedCfg, embedStk, mkCfg, tm]
      rw [toLbl_eq (Nat.zero_le _)]
      congr 1; funext s; cases s with
      | inl k => by_cases hk : k = k₀ <;> [subst hk; skip] <;> simp [*]
      | inr u => simp
    let midCfg : tm.Cfg :=
      { l := some ⟨p.size + 1, by omega⟩
        var := some (.bit (f a))
        stk := fun s => Sum.casesOn s (fun _ => []) (fun _ => [f a]) }
    have h2 : Nonempty (EvalsToInTime tm.step
        (embedCfg (mkCfg p.size p.size v' (fun k => if k = k₁ then [.bit (f a)] else [])))
        (some midCfg) 1) := by
      refine evalsInTime_one ?_
      have hstk_eq : ∀ b : Bool,
          update (update
            (embedStk (fun k => if k = k₁ then [Γ'.bit b] else [])) (Sum.inl k₁) [])
            (Sum.inr ()) [b] =
          (fun s : Sum K Unit => Sum.casesOn s (fun _ => ([] : List Γ')) (fun _ => [b])) := by
        intro b; funext s; cases s with
        | inl k => by_cases hk : k = k₁ <;> [subst hk; skip] <;> simp [update, embedStk, *]
        | inr u => simp [update]
      change TM2.step tm.m _ = some midCfg
      simp only [embedCfg, mkCfg, toLbl_eq (le_refl p.size), Option.map_some,
        TM2.step, tm, lt_self_iff_false, ↓reduceIte, TM2.stepAux]
      dsimp only [midCfg]
      cases hfa : f a
      · have hhd : (embedStk (fun k => if k = k₁ then [Γ'.bit false] else []) (Sum.inl k₁)).head? =
            some (Γ'.bit false) := by simp [embedStk]
        have htl : (embedStk (fun k => if k = k₁ then [Γ'.bit false] else []) (Sum.inl k₁)).tail =
            [] := by simp [embedStk]
        have hdec : decide (some (Γ'.bit false) = some (Γ'.bit true)) = false := by decide
        have htl' : update (embedStk (fun k => if k = k₁ then [Γ'.bit false] else []))
            (Sum.inl k₁) [] (Sum.inr ()) = [] := rfl
        rw [hhd, htl, hdec]; dsimp only [cond]; rw [htl', hstk_eq false]; rfl
      · have hhd : (embedStk (fun k => if k = k₁ then [Γ'.bit true] else []) (Sum.inl k₁)).head? =
            some (Γ'.bit true) := by simp [embedStk]
        have htl : (embedStk (fun k => if k = k₁ then [Γ'.bit true] else []) (Sum.inl k₁)).tail =
            [] := by simp [embedStk]
        have hdec : decide (some (Γ'.bit true) = some (Γ'.bit true)) = true := by decide
        have htl' : update (embedStk (fun k => if k = k₁ then [Γ'.bit true] else []))
            (Sum.inl k₁) [] (Sum.inr ()) = [] := rfl
        rw [hhd, htl, hdec]; dsimp only [cond]; rw [htl', hstk_eq true]; rfl
    have h3 : Nonempty (EvalsToInTime tm.step midCfg
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (Computability.encodeBool (f a))))) 1) := by
      refine evalsInTime_one ?_
      change TM2.step tm.m midCfg = _
      simp only [midCfg, TM2.step, tm, show ¬(p.size + 1 < p.size) by omega,
        show p.size + 1 ≠ p.size by omega, ↓reduceIte, TM2.stepAux]
      unfold haltList; dsimp only [tm, Computability.encodeBool]
      congr 2; funext s; cases s <;> simp
    rw [TM2OutputsInTime, hinit]
    exact evalsInTime_mono (evalsInTime_trans (evalsInTime_trans h1 h2) h3) (by omega)
  exact ⟨{ tm := tm, inputAlphabet := Equiv.refl Γ', outputAlphabet := Equiv.refl Bool,
           time := poly, outputsFun := fun a => Classical.choice (hall a) }⟩
end Prog
abbrev VTag := Bool × List Bool
abbrev Lit := VTag × Bool
abbrev Clause3 := Lit × Lit × Lit
def tagClause (cl : List (ℕ × Bool)) : List Lit :=
  cl.map (fun l => ((false, Computability.encodeNat l.1), l.2))
def freshVar (fid : ℕ) : VTag := (true, List.replicate fid true)
lemma freshVar_inj {a b : ℕ} (h : freshVar a = freshVar b) : a = b := by
  have := congrArg (fun x : VTag => x.2.length) h
  simpa [freshVar] using this
def splitClause : List Lit → ℕ → List Clause3 × ℕ
  | [], fid => ([], fid)
  | [a], fid => ([(a, a, a)], fid)
  | [a, b], fid => ([(a, b, b)], fid)
  | [a, b, c], fid => ([(a, b, c)], fid)
  | a :: b :: c :: d :: rest, fid =>
      let fv := freshVar fid
      let res := splitClause ((fv, false) :: c :: d :: rest) (fid + 1)
      ((a, b, (fv, true)) :: res.1, res.2)
termination_by l _ => l.length
def splitAll : List (List Lit) → ℕ → List Clause3 × ℕ
  | [], fid => ([], fid)
  | cl :: cls, fid =>
      let r1 := splitClause cl fid
      let r2 := splitAll cls r1.2
      (r1.1 ++ r2.1, r2.2)
def evalLit (σ : VTag → Bool) (l : Lit) : Bool := σ l.1 == l.2
def sat3 (σ : VTag → Bool) (c : Clause3) : Prop :=
  evalLit σ c.1 = true ∨ evalLit σ c.2.1 = true ∨ evalLit σ c.2.2 = true
private lemma fid_le_splitClause : ∀ (cl : List Lit) (fid : ℕ), fid ≤ (splitClause cl fid).2 := by
  intro cl fid; induction cl, fid using splitClause.induct with
  | case1 => simp [splitClause]
  | case2 => simp [splitClause]
  | case3 => simp [splitClause]
  | case4 => simp [splitClause]
  | case5 a b c d rest fid fv ih => rw [splitClause]; exact le_trans (Nat.le_succ fid) ih
private lemma fid_le_splitAll : ∀ (cls : List (List Lit)) (fid : ℕ), fid ≤ (splitAll cls fid).2
  | [], _ => le_rfl
  | cl :: cls, fid => le_trans (fid_le_splitClause cl fid) (fid_le_splitAll cls _)
private def belowFid (fid : ℕ) (v : VTag) : Prop :=
  v.1 = true → v.2.length < fid
private lemma splitClause_vars : ∀ (cl : List Lit) (fid : ℕ),
    (∀ l ∈ cl, belowFid fid l.1) →
    ∀ c ∈ (splitClause cl fid).1,
      belowFid (splitClause cl fid).2 c.1.1 ∧
      belowFid (splitClause cl fid).2 c.2.1.1 ∧
      belowFid (splitClause cl fid).2 c.2.2.1
  | [], _, _ => by simp [splitClause]
  | [a], fid, h => by simp only [splitClause, List.mem_singleton, forall_eq]; exact ⟨h a (by simp), h a (by simp), h a (by simp)⟩
  | [a, b], fid, h => by simp only [splitClause, List.mem_singleton, forall_eq]; exact ⟨h a (by simp), h b (by simp), h b (by simp)⟩
  | [a, b, c], fid, h => by simp only [splitClause, List.mem_singleton, forall_eq]; exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩
  | a :: b :: c :: d :: rest, fid, h => by
      have hle := fid_le_splitClause ((freshVar fid, false) :: c :: d :: rest) (fid + 1)
      have mono : ∀ {v k1 k2}, k1 ≤ k2 → belowFid k1 v → belowFid k2 v :=
        fun hk hv ht => lt_of_lt_of_le (hv ht) hk
      have hsub : ∀ l ∈ (freshVar fid, false) :: c :: d :: rest, belowFid (fid + 1) l.1 := by
        intro l hl; simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · intro _; simp [freshVar]
        · exact mono (Nat.le_succ _) (h l (by simp [hl]))
      have ih := splitClause_vars ((freshVar fid, false) :: c :: d :: rest) (fid + 1) hsub
      intro cl3 hmem; simp only [splitClause, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | hmem
      · refine ⟨mono (by omega) (h a (by simp)), mono (by omega) (h b (by simp)), ?_⟩
        intro _; exact lt_of_lt_of_le (by simp [freshVar]) hle
      · exact ih cl3 hmem
termination_by l _ => l.length
private lemma splitClause_sound : ∀ (cl : List Lit) (fid : ℕ) (σ : VTag → Bool),
    cl ≠ [] → (∀ c ∈ (splitClause cl fid).1, sat3 σ c) → ∃ l ∈ cl, evalLit σ l = true
  | [], _, _, hne, _ => absurd rfl hne
  | [a], _, σ, _, h => by
      have := h (a, a, a) (by simp [splitClause])
      rcases this with ha | ha | ha <;> exact ⟨a, by simp, ha⟩
  | [a, b], _, σ, _, h => by
      have := h (a, b, b) (by simp [splitClause])
      rcases this with ha | hb | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
      · exact ⟨b, by simp, hb⟩
  | [a, b, c], _, σ, _, h => by
      have := h (a, b, c) (by simp [splitClause])
      rcases this with ha | hb | hc
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
      · exact ⟨c, by simp, hc⟩
  | a :: b :: c :: d :: rest, fid, σ, _, h => by
      simp only [splitClause, List.mem_cons, forall_eq_or_imp] at h
      obtain ⟨hfirst, hrest⟩ := h
      obtain ⟨l, hl, hev⟩ := splitClause_sound
        ((freshVar fid, false) :: c :: d :: rest) (fid + 1) σ (by simp) hrest
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · rcases hfirst with ha | hb | hfv
        · exact ⟨a, by simp, ha⟩
        · exact ⟨b, by simp, hb⟩
        · simp [evalLit] at hev hfv; rw [hev] at hfv; cases hfv
      · exact ⟨l, by simp [hl], hev⟩
termination_by l _ => l.length
private lemma splitClause_complete : ∀ (cl : List Lit) (fid : ℕ) (σ : VTag → Bool),
    (∀ l ∈ cl, belowFid fid l.1) →
    (∃ l ∈ cl, evalLit σ l = true) →
    ∃ σ' : VTag → Bool,
      (∀ v, (v.1 = false ∨ v.2.length < fid ∨ (splitClause cl fid).2 ≤ v.2.length) → σ' v = σ v) ∧
      ∀ c ∈ (splitClause cl fid).1, sat3 σ' c
  | [], _, σ, _, ⟨_, h, _⟩ => by cases h
  | [a], fid, σ, _, ⟨l, hl, hev⟩ => by
      simp at hl; subst hl
      exact ⟨σ, fun _ _ => rfl, by simp [splitClause, sat3, hev]⟩
  | [a, b], fid, σ, _, ⟨l, hl, hev⟩ => by
      refine ⟨σ, fun _ _ => rfl, ?_⟩
      simp only [splitClause, List.mem_singleton, forall_eq, sat3]
      simp at hl; rcases hl with rfl | rfl <;> simp [hev]
  | [a, b, c], fid, σ, _, ⟨l, hl, hev⟩ => by
      refine ⟨σ, fun _ _ => rfl, ?_⟩
      simp only [splitClause, List.mem_singleton, forall_eq, sat3]
      simp at hl; rcases hl with rfl | rfl | rfl <;> simp [hev]
  | a :: b :: c :: d :: rest, fid, σ, hbf, ⟨l, hl, hev⟩ => by
      let fv := freshVar fid
      let val : Bool := !(evalLit σ a || evalLit σ b)
      let σ1 : VTag → Bool := fun v => if v = fv then val else σ v
      have hag : ∀ x ∈ a :: b :: c :: d :: rest, evalLit σ1 x = evalLit σ x := by
        intro x hx
        have hne : x.1 ≠ fv := by
          intro heq; have := hbf x hx (by simp [heq, fv, freshVar])
          simp [heq, fv, freshVar] at this
        simp [evalLit, σ1, hne]
      have hsub_sat : ∃ x ∈ (fv, false) :: c :: d :: rest, evalLit σ1 x = true := by
        by_cases hab : (evalLit σ a || evalLit σ b) = true
        · refine ⟨(fv, false), by simp, ?_⟩
          have hvf : val = false := by dsimp [val]; rw [hab]; rfl
          simp [evalLit, σ1, hvf]
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hab
          simp only [List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · rw [hab.1] at hev; cases hev
          · rw [hab.2] at hev; cases hev
          · exact ⟨l, by simp [hl], by rw [hag l (by simp [hl])]; exact hev⟩
      have hsub_bf : ∀ x ∈ (fv, false) :: c :: d :: rest, belowFid (fid + 1) x.1 := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro _; simp [fv, freshVar]
        · intro ht; exact lt_trans (hbf x (by simp [hx]) ht) (Nat.lt_succ_self _)
      obtain ⟨σ', hpres, hsat⟩ :=
        splitClause_complete ((fv, false) :: c :: d :: rest) (fid + 1) σ1 hsub_bf hsub_sat
      refine ⟨σ', ?_, ?_⟩
      · intro v hv
        rw [hpres v (by simp only [splitClause] at hv; rcases hv with h | h | h
                        · exact Or.inl h
                        · exact Or.inr (Or.inl (by omega))
                        · exact Or.inr (Or.inr h))]
        have hne : v ≠ fv := by
          intro heq; subst heq
          have hfle := fid_le_splitClause ((fv, false) :: c :: d :: rest) (fid + 1)
          have h1 : fv.1 = true := rfl
          have h2 : fv.2.length = fid := by simp [fv, freshVar]
          have h3 : (splitClause (a :: b :: c :: d :: rest) fid).2 =
              (splitClause ((fv, false) :: c :: d :: rest) (fid + 1)).2 := by rw [splitClause]
          rcases hv with h | h | h
          · rw [h1] at h; cases h
          · omega
          · omega
        simp [σ1, hne]
      · simp only [splitClause, List.mem_cons, forall_eq_or_imp]
        refine ⟨?_, hsat⟩
        have hkeep : ∀ x : Lit, belowFid (fid + 1) x.1 → evalLit σ' x = evalLit σ1 x := by
          intro x hx; simp only [evalLit]
          by_cases ht : x.1.1 = true
          · rw [hpres x.1 (Or.inr (Or.inl (hx ht)))]
          · rw [hpres x.1 (Or.inl (Bool.eq_false_iff.mpr ht))]
        have ha' : evalLit σ' a = evalLit σ a := by
          rw [hkeep a (fun ht => lt_trans (hbf a (by simp) ht) (Nat.lt_succ_self _)), hag a (by simp)]
        have hb' : evalLit σ' b = evalLit σ b := by
          rw [hkeep b (fun ht => lt_trans (hbf b (by simp) ht) (Nat.lt_succ_self _)), hag b (by simp)]
        have hf' : evalLit σ' (fv, true) = val := by
          rw [hkeep (fv, true) (fun _ => by simp [fv, freshVar])]; simp [evalLit, σ1]
        rw [sat3, ha', hb', hf']; dsimp only [val]
        cases evalLit σ a <;> cases evalLit σ b <;> simp
termination_by l _ => l.length
private lemma splitAll_iff (formula : CNF) (hne : ∀ cl ∈ formula, cl ≠ []) :
    Satisfiable formula ↔
      ∃ σ : VTag → Bool, ∀ c ∈ (splitAll (formula.map tagClause) 1).1, sat3 σ c := by
  constructor
  · rintro ⟨asgn, hasgn⟩
    have go : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ) (σ : VTag → Bool),
        (∀ cl ∈ cls, ∃ l ∈ cl, σ (false, Computability.encodeNat l.1) = l.2) →
        ∃ σ' : VTag → Bool,
          (∀ v, (v.1 = false ∨ v.2.length < fid) → σ' v = σ v) ∧
          ∀ c ∈ (splitAll (cls.map tagClause) fid).1, sat3 σ' c := by
      intro cls; induction cls with
      | nil => intro fid σ _; exact ⟨σ, fun _ _ => rfl, by simp [splitAll]⟩
      | cons cl cls ih =>
        intro fid σ hcl
        have hbf : ∀ l ∈ tagClause cl, belowFid fid l.1 := by
          intro l hl; simp only [tagClause, List.mem_map] at hl
          rcases hl with ⟨_, _, rfl⟩; intro h; cases h
        obtain ⟨l0, hl0, hev0⟩ := hcl cl (by simp)
        obtain ⟨σ1, hp1, hs1⟩ := splitClause_complete (tagClause cl) fid σ hbf
          ⟨((false, Computability.encodeNat l0.1), l0.2),
           List.mem_map.mpr ⟨l0, hl0, rfl⟩, by simp [evalLit, hev0]⟩
        obtain ⟨σ2, hp2, hs2⟩ := ih (splitClause (tagClause cl) fid).2 σ1 (fun cl' hcl' => by
          obtain ⟨l, hl, he⟩ := hcl cl' (by simp [hcl'])
          exact ⟨l, hl, by rw [hp1 _ (Or.inl rfl)]; exact he⟩)
        refine ⟨σ2, fun v hv => ?_, ?_⟩
        · have hle := fid_le_splitClause (tagClause cl) fid
          rw [hp2 v (hv.imp_right fun h => lt_of_lt_of_le h hle),
              hp1 v (hv.imp_right Or.inl)]
        · simp only [List.map_cons, splitAll, List.mem_append]
          rintro c (hc | hc)
          · obtain ⟨h1, h2, h3⟩ := splitClause_vars (tagClause cl) fid hbf c hc
            have eqL : ∀ x : Lit, belowFid (splitClause (tagClause cl) fid).2 x.1 →
                evalLit σ2 x = evalLit σ1 x := fun x hx => by
              simp only [evalLit]
              by_cases ht : x.1.1 = true
              · rw [hp2 x.1 (Or.inr (hx ht))]
              · rw [hp2 x.1 (Or.inl (Bool.eq_false_iff.mpr ht))]
            simp only [sat3, eqL c.1 h1, eqL c.2.1 h2, eqL c.2.2 h3]; exact hs1 c hc
          · exact hs2 c hc
    let σ0 : VTag → Bool := fun v => asgn (Computability.decodeNat v.2)
    have hdec : ∀ n : ℕ, Computability.decodeNat (Computability.encodeNat n) = n := fun n => by
      simp [Computability.decodeNat, Computability.encodeNat]
    obtain ⟨σ', _, hs'⟩ := go formula 1 σ0 (fun cl hcl => by
      obtain ⟨l, hl, he⟩ := hasgn cl hcl
      exact ⟨l, hl, by simp [σ0, hdec, he]⟩)
    exact ⟨σ', hs'⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun n => σ (false, Computability.encodeNat n), ?_⟩
    have go : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ),
        (∀ cl ∈ cls, cl ≠ []) →
        (∀ c ∈ (splitAll (cls.map tagClause) fid).1, sat3 σ c) →
        ∀ cl ∈ cls, ∃ l ∈ cl, σ (false, Computability.encodeNat l.1) = l.2 := by
      intro cls; induction cls with
      | nil => simp
      | cons cl cls ih =>
        intro fid hne' hs
        simp only [List.map_cons, splitAll, List.mem_append] at hs
        intro cl' hcl'; simp only [List.mem_cons] at hcl'
        rcases hcl' with heq | hcl'
        · subst heq
          have htc : tagClause cl' ≠ [] := by
            have h0 := hne' cl' (List.mem_cons_self); intro he
            apply h0; cases cl' <;> [rfl; cases he]
          obtain ⟨l, hl, hev⟩ := splitClause_sound (tagClause cl') fid σ htc
            (fun c hc => hs c (Or.inl hc))
          simp only [tagClause, List.mem_map] at hl
          rcases hl with ⟨⟨v, b⟩, hmem, rfl⟩
          exact ⟨(v, b), hmem, by simpa [evalLit] using hev⟩
        · exact ih _ (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
            (fun c hc => hs c (Or.inr hc)) cl' hcl'
    exact go formula 1 hne hσ
private lemma splitAll_nonempty (formula : CNF) (hf : formula ≠ [])
    (hne : ∀ cl ∈ formula, cl ≠ []) :
    (splitAll (formula.map tagClause) 1).1 ≠ [] := by
  cases formula with
  | nil => exact absurd rfl hf
  | cons cl cls =>
    simp only [List.map_cons, splitAll, ne_eq, List.append_eq_nil_iff, not_and]
    intro h1
    have hcl : cl ≠ [] := hne cl (by simp)
    rcases cl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp [tagClause, splitClause] at hcl h1
def toNAE : List Clause3 → ℕ → List Clause3
  | [], _ => []
  | (a, b, c) :: cs, fid =>
      let w := freshVar fid
      (a, b, (w, true)) :: ((w, false), c, (freshVar 0, true)) :: toNAE cs (fid + 1)
def nae3 (σ : VTag → Bool) (c : Clause3) : Prop :=
  ¬(evalLit σ c.1 = evalLit σ c.2.1 ∧ evalLit σ c.2.1 = evalLit σ c.2.2)
private lemma toNAE_iff (cs : List Clause3) (fid : ℕ) (hfid : 1 ≤ fid)
    (hvars : ∀ c ∈ cs,
      belowFid fid c.1.1 ∧ belowFid fid c.2.1.1 ∧ belowFid fid c.2.2.1)
    (hno0 : ∀ c ∈ cs, c.1.1 ≠ freshVar 0 ∧ c.2.1.1 ≠ freshVar 0 ∧ c.2.2.1 ≠ freshVar 0) :
    (∃ σ, ∀ c ∈ cs, sat3 σ c) ↔ (∃ σ, ∀ c ∈ toNAE cs fid, nae3 σ c) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : VTag → Bool := fun v =>
      if v = freshVar 0 then false
      else if v.1 = true ∧ fid ≤ v.2.length ∧ v.2.length - fid < cs.length then
        let idx := v.2.length - fid
        match cs[idx]? with
        | some (a, b, _) => !(evalLit σ a || evalLit σ b)
        | none => false
      else σ v
    have hkeep : ∀ x : Lit, belowFid fid x.1 → x.1 ≠ freshVar 0 → evalLit σ' x = evalLit σ x := by
      intro x hbf h0
      have hnot : ¬(x.1.1 = true ∧ fid ≤ x.1.2.length ∧ x.1.2.length - fid < cs.length) := by
        rintro ⟨ht, hge, _⟩; exact absurd (hbf ht) (not_lt.mpr hge)
      simp [evalLit, σ', h0, hnot]
    have hz : σ' (freshVar 0) = false := by simp [σ']
    refine ⟨σ', ?_⟩
    have hmem : ∀ (i : ℕ) (hi : i < cs.length),
        nae3 σ' (cs[i].1, cs[i].2.1, (freshVar (fid + i), true)) ∧
        nae3 σ' ((freshVar (fid + i), false), cs[i].2.2, (freshVar 0, true)) := by
      intro i hi
      rcases hci : cs[i] with ⟨a, b, c⟩
      have hcm : (a, b, c) ∈ cs := hci ▸ List.getElem_mem hi
      obtain ⟨ba, bb, bc⟩ := hvars _ hcm
      obtain ⟨na, nb, nc⟩ := hno0 _ hcm
      have hw : σ' (freshVar (fid + i)) = !(evalLit σ a || evalLit σ b) := by
        have hne0 : freshVar (fid + i) ≠ freshVar 0 := fun h => by have := freshVar_inj h; omega
        have hcond : (freshVar (fid + i)).1 = true ∧ fid ≤ (freshVar (fid + i)).2.length ∧
            (freshVar (fid + i)).2.length - fid < cs.length :=
          ⟨rfl, by simp [freshVar], by simp [freshVar, hi]⟩
        have hidx : (freshVar (fid + i)).2.length - fid = i := by simp [freshVar]
        have hget : cs[i]? = some (a, b, c) := by rw [List.getElem?_eq_getElem hi, hci]
        change (if freshVar (fid + i) = freshVar 0 then false
          else if (freshVar (fid + i)).1 = true ∧ fid ≤ (freshVar (fid + i)).2.length ∧
              (freshVar (fid + i)).2.length - fid < cs.length then
            match cs[(freshVar (fid + i)).2.length - fid]? with
            | some (a, b, _) => !(evalLit σ a || evalLit σ b)
            | none => false
          else σ (freshVar (fid + i))) = _
        rw [if_neg hne0, if_pos hcond, hidx, hget]
      have hs := hσ (a, b, c) hcm
      simp only [sat3] at hs
      dsimp only
      rw [nae3, nae3, hkeep a ba na, hkeep b bb nb, hkeep c bc nc]
      have hfw1 : evalLit σ' (freshVar (fid + i), true) = !(evalLit σ a || evalLit σ b) := by
        simp [evalLit, hw]
      have hfw2 : evalLit σ' (freshVar (fid + i), false) = (evalLit σ a || evalLit σ b) := by
        simp [evalLit, hw]
      have hfz : evalLit σ' (freshVar 0, true) = false := by simp [evalLit, hz]
      rw [hfw1, hfw2, hfz]
      cases ea : evalLit σ a <;> cases eb : evalLit σ b <;> cases ec : evalLit σ c <;>
        simp [ea, eb, ec] at hs ⊢
    have hlist : ∀ (k : ℕ) (sub : List Clause3),
        (∀ j (hj : j < sub.length),
          nae3 σ' (sub[j].1, sub[j].2.1, (freshVar (k + j), true)) ∧
          nae3 σ' ((freshVar (k + j), false), sub[j].2.2, (freshVar 0, true))) →
        ∀ d ∈ toNAE sub k, nae3 σ' d := by
      intro k sub; induction sub generalizing k with
      | nil => simp [toNAE]
      | cons hd tl ih =>
        intro hj d hdmem
        rcases hd with ⟨a, b, c⟩
        simp only [toNAE, List.mem_cons] at hdmem
        rcases hdmem with rfl | rfl | hdmem
        · have h0 := (hj 0 (Nat.succ_pos _)).1; rw [Nat.add_zero] at h0; exact h0
        · have h0 := (hj 0 (Nat.succ_pos _)).2; rw [Nat.add_zero] at h0; exact h0
        · refine ih (k + 1) (fun j hj' => ?_) d hdmem
          have hjj := hj (j + 1) (Nat.succ_lt_succ hj')
          rw [show k + (j + 1) = k + 1 + j by omega] at hjj
          exact hjj
    exact hlist fid cs hmem
  · rintro ⟨σ, hσ⟩
    let σ' : VTag → Bool := fun v => if σ (freshVar 0) = true then !σ v else σ v
    have hflip : ∀ l : Lit, evalLit σ' l =
        if σ (freshVar 0) = true then !evalLit σ l else evalLit σ l := by
      intro ⟨v, b⟩; simp only [evalLit, σ']
      cases σ (freshVar 0) <;> cases σ v <;> cases b <;> rfl
    have hnae' : ∀ d ∈ toNAE cs fid, nae3 σ' d := by
      intro d hd; have h := hσ d hd
      simp only [nae3, hflip] at h ⊢
      cases hs0 : σ (freshVar 0) <;> simp_all
    have hz' : evalLit σ' (freshVar 0, true) = false := by
      simp only [evalLit, σ']; cases σ (freshVar 0) <;> rfl
    refine ⟨σ', ?_⟩
    have go : ∀ (sub : List Clause3) (k : ℕ),
        (∀ d ∈ toNAE sub k, nae3 σ' d) → ∀ c ∈ sub, sat3 σ' c := by
      intro sub; induction sub with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨a, b, c⟩
        intro k hn x hx; simp only [toNAE, List.mem_cons, forall_eq_or_imp] at hn
        obtain ⟨h1, h2, hrest⟩ := hn
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [nae3, hz'] at h2; rw [nae3] at h1; rw [sat3]
          have hw : evalLit σ' (freshVar k, false) = !evalLit σ' (freshVar k, true) := by
            simp only [evalLit]; cases σ' (freshVar k) <;> rfl
          rw [hw] at h2
          have b3 : ∀ (x y z w : Bool), ¬(x = y ∧ y = w) → ¬((!w) = z ∧ z = false) →
              x = true ∨ y = true ∨ z = true := by
            intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> decide
          exact b3 _ _ _ _ h1 h2
        · exact ih (k + 1) hrest x hx
    exact go cs fid hnae'
private lemma splitAll_no0 (formula : CNF) :
    ∀ c ∈ (splitAll (formula.map tagClause) 1).1,
      c.1.1 ≠ freshVar 0 ∧ c.2.1.1 ≠ freshVar 0 ∧ c.2.2.1 ≠ freshVar 0 := by
  have hcl : ∀ (cl : List Lit) (fid : ℕ), 1 ≤ fid →
      (∀ l ∈ cl, l.1 ≠ freshVar 0) →
      ∀ c ∈ (splitClause cl fid).1,
        c.1.1 ≠ freshVar 0 ∧ c.2.1.1 ≠ freshVar 0 ∧ c.2.2.1 ≠ freshVar 0 := by
    intro cl fid; induction cl, fid using splitClause.induct with
    | case1 => simp [splitClause]
    | case2 a fid => intro _ h; simp [splitClause, h a (by simp)]
    | case3 a b fid => intro _ h; simp [splitClause, h a (by simp), h b (by simp)]
    | case4 a b c fid => intro _ h; simp [splitClause, h a (by simp), h b (by simp), h c (by simp)]
    | case5 a b c d rest fid fv ih =>
      intro hfid h x hx
      have hfv : freshVar fid ≠ freshVar 0 := fun e => by have := freshVar_inj e; omega
      simp only [splitClause, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨h a (by simp), h b (by simp), hfv⟩
      · refine ih (by omega) (fun l hl => ?_) x hx
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hfv
        · exact h l (by simp [hl])
  have hall : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ), 1 ≤ fid →
      ∀ c ∈ (splitAll (cls.map tagClause) fid).1,
        c.1.1 ≠ freshVar 0 ∧ c.2.1.1 ≠ freshVar 0 ∧ c.2.2.1 ≠ freshVar 0 := by
    intro cls; induction cls with
    | nil => simp [splitAll]
    | cons cl cls ih =>
      intro fid hfid c hc
      simp only [List.map_cons, splitAll, List.mem_append] at hc
      rcases hc with hc | hc
      · refine hcl (tagClause cl) fid hfid (fun l hl => ?_) c hc
        simp only [tagClause, List.mem_map] at hl; rcases hl with ⟨_, _, rfl⟩
        intro he; cases congrArg Prod.fst he
      · exact ih _ (le_trans hfid (fid_le_splitClause _ _)) c hc
  exact hall formula 1 le_rfl
private lemma splitAll_vars (formula : CNF) :
    let r := splitAll (formula.map tagClause) 1
    ∀ c ∈ r.1, belowFid r.2 c.1.1 ∧ belowFid r.2 c.2.1.1 ∧ belowFid r.2 c.2.2.1 := by
  have go : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ),
      ∀ c ∈ (splitAll (cls.map tagClause) fid).1,
        belowFid (splitAll (cls.map tagClause) fid).2 c.1.1 ∧
        belowFid (splitAll (cls.map tagClause) fid).2 c.2.1.1 ∧
        belowFid (splitAll (cls.map tagClause) fid).2 c.2.2.1 := by
    intro cls; induction cls with
    | nil => simp [splitAll]
    | cons cl cls ih =>
      intro fid c hc; simp only [List.map_cons, splitAll, List.mem_append] at hc ⊢
      rcases hc with hc | hc
      · have hbf : ∀ l ∈ tagClause cl, belowFid fid l.1 := by
          intro l hl; simp only [tagClause, List.mem_map] at hl
          rcases hl with ⟨_, _, rfl⟩; intro h; cases h
        obtain ⟨a, b, d⟩ := splitClause_vars (tagClause cl) fid hbf c hc
        have hle := fid_le_splitAll (cls.map tagClause) (splitClause (tagClause cl) fid).2
        exact ⟨fun ht => lt_of_lt_of_le (a ht) hle, fun ht => lt_of_lt_of_le (b ht) hle,
               fun ht => lt_of_lt_of_le (d ht) hle⟩
      · exact ih _ c hc
  exact go formula 1
def flattenNAE (nae : List Clause3) : List Lit :=
  nae.flatMap (fun c => [c.1, c.2.1, c.2.2])
lemma flattenNAE_length (nae : List Clause3) : (flattenNAE nae).length = 3 * nae.length := by
  induction nae with | nil => rfl | cons _ _ ih => simp only [flattenNAE, List.flatMap_cons,
    List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
def nextOcc (occs : List Lit) (t : ℕ) : ℕ :=
  let M := occs.length
  let vt := (occs.getD t ((false, []), false)).1
  match ((List.range M).map (fun s => (t + 1 + s) % M)).find?
      (fun j => (occs.getD j ((false, []), false)).1 == vt) with
  | some j => j
  | none => t
lemma nextOcc_lt {occs : List Lit} {t : ℕ} (ht : t < occs.length) :
    nextOcc occs t < occs.length := by
  unfold nextOcc; dsimp only
  split
  · next j hj =>
    have hmem := List.mem_of_find?_eq_some hj
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact Nat.mod_lt _ (by omega)
  · exact ht
lemma nextOcc_var {occs : List Lit} (t : ℕ) :
    (occs.getD (nextOcc occs t) ((false, []), false)).1 =
      (occs.getD t ((false, []), false)).1 := by
  unfold nextOcc; dsimp only
  split
  · next j hj => simpa using List.find?_some hj
  · rfl
private lemma circ_dist_mod {M : ℕ} (hM : 0 < M) {a b : ℕ} (hb : b < M) :
    (a + 1 + (b + M - (a + 1) % M) % M) % M = b := by
  have hrm : (a + 1) % M < M := Nat.mod_lt _ hM
  calc (a + 1 + (b + M - (a + 1) % M) % M) % M
      = ((a + 1) % M + (b + M - (a + 1) % M) % M % M) % M := Nat.add_mod _ _ _
    _ = ((a + 1) % M + (b + M - (a + 1) % M) % M) % M := by rw [Nat.mod_mod]
    _ = ((a + 1) % M + (b + M - (a + 1) % M)) % M := Nat.add_mod_mod _ _ _
    _ = (b + M) % M := by rw [show (a + 1) % M + (b + M - (a + 1) % M) = b + M by omega]
    _ = b := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]
private lemma circ_cancel_left {M : ℕ} (c x y : ℕ) (hx : x < M) (hy : y < M)
    (h : (c + x) % M = (c + y) % M) : x = y := by
  have hm : x ≡ y [MOD M] := Nat.ModEq.add_left_cancel' c h
  change x % M = y % M at hm
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
lemma nextOcc_minimal {occs : List Lit} {t s : ℕ} (hs : s < occs.length)
    (heq : (occs.getD ((t + 1 + s) % occs.length) ((false, []), false)).1 =
           (occs.getD t ((false, []), false)).1) :
    ∃ s' ≤ s, nextOcc occs t = (t + 1 + s') % occs.length := by
  let p : ℕ → Bool := fun j =>
    (occs.getD j ((false, []), false)).1 == (occs.getD t ((false, []), false)).1
  have hps : p ((t + 1 + s) % occs.length) = true := beq_iff_eq.mpr heq
  rcases hfind : ((List.range occs.length).map (fun r => (t + 1 + r) % occs.length)).find? p
    with _ | j
  · exfalso
    have := List.find?_eq_none.mp hfind ((t + 1 + s) % occs.length)
      (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
    rw [hps] at this; exact this rfl
  · have hget : nextOcc occs t = j := by
      unfold nextOcc; dsimp only
      have hf' : List.find? p (List.map (fun r => (t + 1 + r) % occs.length)
          (List.range occs.length)) = some j := hfind
      dsimp only [p] at hf'; rw [hf']
    rw [List.find?_map] at hfind
    rcases Option.map_eq_some_iff.mp hfind with ⟨s', hfs', rfl⟩
    refine ⟨s', ?_, hget⟩
    by_contra hgt
    have hs_lt : s < s' := by omega
    rcases (List.find?_eq_some_iff_append.mp hfs').2 with ⟨xs, ys, hxs, hnone⟩
    have hnd : (xs ++ s' :: ys).Nodup := hxs ▸ List.nodup_range
    have hmem_s : s ∈ xs ++ s' :: ys := hxs ▸ List.mem_range.mpr hs
    have hlen : xs.length = s' := by
      have hget' : (xs ++ s' :: ys)[xs.length]'(by simp) = s' := by simp
      have hget'' : (List.range occs.length)[xs.length]'(by rw [hxs]; simp) = xs.length :=
        List.getElem_range _
      simp only [hxs] at hget''; exact hget''.symm.trans hget'
    have htake : xs = (List.range occs.length).take s' := by rw [← hlen, hxs, List.take_left]
    have hmem_xs : s ∈ xs := by rw [htake, List.take_range]; exact List.mem_range.mpr (by omega)
    have hns := hnone s hmem_xs
    simp [Function.comp, hps] at hns
lemma nextOcc_inj {occs : List Lit} {t1 t2 : ℕ}
    (h1 : t1 < occs.length) (h2 : t2 < occs.length)
    (heq : nextOcc occs t1 = nextOcc occs t2) : t1 = t2 := by
  by_contra hne
  set M := occs.length
  have hM : 0 < M := by omega
  set j := nextOcc occs t1
  have hj : j < M := nextOcc_lt h1
  have hv1 : (occs.getD j ((false, []), false)).1 = (occs.getD t1 ((false, []), false)).1 :=
    nextOcc_var t1
  have hv2 : (occs.getD j ((false, []), false)).1 = (occs.getD t2 ((false, []), false)).1 :=
    heq ▸ nextOcc_var t2
  let dist (a b : ℕ) : ℕ := (b + M - (a + 1) % M) % M
  have hmin : ∀ a < M, nextOcc occs a = j → ∀ s < dist a j,
      (occs.getD ((a + 1 + s) % M) ((false, []), false)).1 ≠
        (occs.getD a ((false, []), false)).1 := by
    intro a _ haj s hs he
    obtain ⟨s', hs', hjs'⟩ := nextOcc_minimal (lt_trans hs (Nat.mod_lt _ hM)) he
    have := circ_cancel_left (a + 1) s' (dist a j)
      (lt_trans (lt_of_le_of_lt hs' hs) (Nat.mod_lt _ hM)) (Nat.mod_lt _ hM)
      (by rw [← hjs', haj, circ_dist_mod hM hj])
    omega
  have hsplit : ∀ a b, a < M → b < M → a ≠ b → dist a j < dist b j → dist b a < dist b j := by
    intro a b ha hb _ hlt
    have hdba : dist b a < M := Nat.mod_lt _ hM
    have hdaj : dist a j < M := Nat.mod_lt _ hM
    have hdbj : dist b j < M := Nat.mod_lt _ hM
    have hsum : (b + 1 + (dist b a + 1 + dist a j)) % M = (b + 1 + dist b j) % M := by
      have hba : (b + 1 + dist b a) % M = a := circ_dist_mod hM ha
      calc (b + 1 + (dist b a + 1 + dist a j)) % M
          = (b + 1 + dist b a + (1 + dist a j)) % M := by congr 1; omega
        _ = ((b + 1 + dist b a) % M + (1 + dist a j) % M) % M := Nat.add_mod _ _ _
        _ = (a + (1 + dist a j) % M) % M := by rw [hba]
        _ = (a + (1 + dist a j)) % M := Nat.add_mod_mod _ _ _
        _ = (a + 1 + dist a j) % M := by rw [Nat.add_assoc]
        _ = j := circ_dist_mod hM hj
        _ = (b + 1 + dist b j) % M := (circ_dist_mod hM hj).symm
    have hm : (dist b a + 1 + dist a j) % M = dist b j := by
      have h0 : dist b a + 1 + dist a j ≡ dist b j [MOD M] :=
        Nat.ModEq.add_left_cancel' (b + 1) hsum
      change (dist b a + 1 + dist a j) % M = dist b j % M at h0
      rwa [Nat.mod_eq_of_lt hdbj] at h0
    by_cases hltM : dist b a + 1 + dist a j < M
    · rw [Nat.mod_eq_of_lt hltM] at hm; omega
    · have hsub : (dist b a + 1 + dist a j) % M = dist b a + 1 + dist a j - M := by
        have hk : dist b a + 1 + dist a j = (dist b a + 1 + dist a j - M) + M := by omega
        rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      omega
  have hne_d : dist t1 j ≠ dist t2 j := fun hd => hne <|
    circ_cancel_left (1 + dist t1 j) t1 t2 h1 h2 (by
      rw [Nat.add_comm (1 + dist t1 j) t1, ← Nat.add_assoc, circ_dist_mod hM hj,
          hd, Nat.add_comm (1 + dist t2 j) t2, ← Nat.add_assoc, circ_dist_mod hM hj])
  rcases lt_or_gt_of_ne hne_d with hlt | hgt
  · exact hmin t2 h2 heq.symm (dist t2 t1) (hsplit t1 t2 h1 h2 hne hlt)
      (by rw [circ_dist_mod hM h1, ← hv1, hv2])
  · exact hmin t1 h1 rfl (dist t1 t2) (hsplit t2 t1 h2 h1 (Ne.symm hne) hgt)
      (by rw [circ_dist_mod hM h2, ← hv2, hv1])
def litVert (occs : List Lit) (t : ℕ) : ℕ :=
  2 * t + if (occs.getD t ((false, []), false)).2 then 0 else 1
def buildEdges (nae : List Clause3) : List (ℕ × ℕ) :=
  let C := nae.length
  let occs := flattenNAE nae
  ((List.range (3 * C)).flatMap (fun t => [(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)])) ++
  ((List.range C).flatMap (fun c =>
    let v0 := litVert occs (3 * c)
    let v1 := litVert occs (3 * c + 1)
    let v2 := litVert occs (3 * c + 2)
    [(v0, v1), (v1, v2), (v2, v0)]))
def edgeCut (edges : List (ℕ × ℕ)) (S : ℕ → Bool) : ℕ :=
  edges.countP (fun e => S e.1 != S e.2)
def edgeDeg (edges : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  edges.countP (fun e => e.1 == w) + edges.countP (fun e => e.2 == w)
lemma buildEdges_props (nae : List Clause3) :
    let C := nae.length
    let es := buildEdges nae
    es.length = 9 * C ∧
    (∀ e ∈ es, e.1 < 6 * C ∧ e.2 < 6 * C ∧ e.1 ≠ e.2) ∧
    (∀ w < 6 * C, edgeDeg es w ≤ 4) := by
  intro C es
  have hlen_o : (flattenNAE nae).length = 3 * C := flattenNAE_length nae
  have h1 : es.length = 9 * C := by
    have hf : ∀ (α : Type) (l : List α) (f : α → List (ℕ × ℕ)) (k : ℕ),
        (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
      intro α l f k hk; induction l with
      | nil => simp
      | cons a as ih =>
        simp [List.flatMap_cons, hk a (by simp), ih (fun x hx => hk x (by simp [hx]))]; ring
    simp only [es, buildEdges, List.length_append]
    rw [hf _ (List.range (3 * C)) _ 2 (fun _ _ => rfl),
        hf _ (List.range C) _ 3 (fun _ _ => rfl)]
    simp; omega
  have h2 : ∀ e ∈ es, e.1 < 6 * C ∧ e.2 < 6 * C ∧ e.1 ≠ e.2 := by
    intro e he; simp only [es, buildEdges, List.mem_append, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨t, ht, he⟩ | ⟨c, hc, he⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hnt : nextOcc (flattenNAE nae) t < 3 * C := hlen_o ▸ nextOcc_lt (hlen_o.symm ▸ ht)
      rcases he with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hlv : ∀ r < 3, 2 * (3 * c + r) ≤ litVert (flattenNAE nae) (3 * c + r) ∧
          litVert (flattenNAE nae) (3 * c + r) ≤ 2 * (3 * c + r) + 1 := by
        intro r _; simp [litVert]; split <;> omega
      obtain ⟨a0, b0⟩ := hlv 0 (by omega); simp only [Nat.add_zero] at a0 b0
      obtain ⟨a1, b1⟩ := hlv 1 (by omega)
      obtain ⟨a2, b2⟩ := hlv 2 (by omega)
      rcases he with rfl | rfl | rfl <;> omega
  have h3 : ∀ w < 6 * C, edgeDeg es w ≤ 4 := by
    intro w hw
    have countP_flat : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
        ((List.range n).flatMap f).countP p = ∑ i ∈ Finset.range n, (f i).countP p := by
      intro n f p; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.flatMap_append, List.countP_append, Finset.sum_range_succ, ih]
    have hsum_le1 : ∀ (n : ℕ) (g : ℕ → ℕ),
        (∀ i < n, ∀ j < n, g i = g j → i = j) →
        ∑ i ∈ Finset.range n, (if g i = w then (1 : ℕ) else 0) ≤ 1 := by
      intro n g hinj
      rw [← Finset.card_filter]
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    simp only [edgeDeg, es, buildEdges, List.countP_append, countP_flat]
    let cyc1 := ∑ t ∈ Finset.range (3 * C),
      ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc (flattenNAE nae) t)]).countP (fun e => e.1 == w)
    let cyc2 := ∑ t ∈ Finset.range (3 * C),
      ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc (flattenNAE nae) t)]).countP (fun e => e.2 == w)
    let tri1 := ∑ c ∈ Finset.range C,
      ([(litVert (flattenNAE nae) (3 * c), litVert (flattenNAE nae) (3 * c + 1)),
        (litVert (flattenNAE nae) (3 * c + 1), litVert (flattenNAE nae) (3 * c + 2)),
        (litVert (flattenNAE nae) (3 * c + 2), litVert (flattenNAE nae) (3 * c))]).countP (fun e => e.1 == w)
    let tri2 := ∑ c ∈ Finset.range C,
      ([(litVert (flattenNAE nae) (3 * c), litVert (flattenNAE nae) (3 * c + 1)),
        (litVert (flattenNAE nae) (3 * c + 1), litVert (flattenNAE nae) (3 * c + 2)),
        (litVert (flattenNAE nae) (3 * c + 2), litVert (flattenNAE nae) (3 * c))]).countP (fun e => e.2 == w)
    have hc1 : cyc1 ≤ 1 := by
      have : cyc1 = ∑ t ∈ Finset.range (3 * C),
          ((if 2 * t = w then 1 else 0) + (if 2 * t + 1 = w then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp [List.countP_cons, beq_iff_eq]; omega
      rw [this, Finset.sum_add_distrib]
      rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
      · have h0 : ∑ t ∈ Finset.range (3 * C), (if 2 * t + 1 = 2 * k then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (by omega))
        rw [h0, add_zero]; exact hsum_le1 _ _ (fun i _ j _ h => by omega)
      · have h0 : ∑ t ∈ Finset.range (3 * C), (if 2 * t = 2 * k + 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (by omega))
        rw [h0, zero_add]; exact hsum_le1 _ _ (fun i _ j _ h => by omega)
    have hc2 : cyc2 ≤ 1 := by
      have : cyc2 = ∑ t ∈ Finset.range (3 * C),
          ((if 2 * t + 1 = w then 1 else 0) +
           (if 2 * nextOcc (flattenNAE nae) t = w then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp [List.countP_cons, beq_iff_eq]; omega
      rw [this, Finset.sum_add_distrib]
      rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
      · have h0 : ∑ t ∈ Finset.range (3 * C), (if 2 * t + 1 = 2 * k then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (by omega))
        rw [h0, zero_add]
        exact hsum_le1 _ _ (fun i hi j hj h =>
          nextOcc_inj (hlen_o.symm ▸ hi) (hlen_o.symm ▸ hj) (by omega))
      · have h0 : ∑ t ∈ Finset.range (3 * C),
            (if 2 * nextOcc (flattenNAE nae) t = 2 * k + 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (by omega))
        rw [h0, add_zero]; exact hsum_le1 _ _ (fun i _ j _ h => by omega)
    have ht12 : tri1 ≤ 1 ∧ tri2 ≤ 1 := by
      let c0 := w / 6
      have hvan : ∀ c ∈ Finset.range C, c ≠ c0 →
          litVert (flattenNAE nae) (3 * c) ≠ w ∧
          litVert (flattenNAE nae) (3 * c + 1) ≠ w ∧
          litVert (flattenNAE nae) (3 * c + 2) ≠ w := by
        intro c _ hne; simp only [litVert]
        refine ⟨?_, ?_, ?_⟩ <;> (split <;> omega)
      have hpair : ∀ c : ℕ,
          litVert (flattenNAE nae) (3 * c) ≠ litVert (flattenNAE nae) (3 * c + 1) ∧
          litVert (flattenNAE nae) (3 * c + 1) ≠ litVert (flattenNAE nae) (3 * c + 2) ∧
          litVert (flattenNAE nae) (3 * c + 2) ≠ litVert (flattenNAE nae) (3 * c) := by
        intro c; simp only [litVert]; refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
      have hle1 : ∀ (a b c : ℕ), a ≠ b → b ≠ c → c ≠ a →
          ([(a, b), (b, c), (c, a)]).countP (fun e => e.1 == w) ≤ 1 ∧
          ([(a, b), (b, c), (c, a)]).countP (fun e => e.2 == w) ≤ 1 := by
        intro a b c hab hbc hca
        simp only [List.countP_cons, List.countP_nil]
        by_cases ha : a = w <;> by_cases hb : b = w <;> by_cases hc : c = w <;> simp_all
      obtain ⟨d01, d12, d20⟩ := hpair c0
      have hc0 := hle1 _ _ _ d01 d12 d20
      constructor
      · dsimp only [tri1]
        by_cases hmem : c0 ∈ Finset.range C
        · rw [Finset.sum_eq_single c0 (fun c hc hne => by
            obtain ⟨n0, n1, n2⟩ := hvan c hc hne
            simp [n0, n1, n2]) (fun h => absurd hmem h)]
          exact hc0.1
        · rw [Finset.sum_eq_zero (fun c hc => by
            have hne : c ≠ c0 := fun h => hmem (h ▸ hc)
            obtain ⟨n0, n1, n2⟩ := hvan c hc hne
            simp [n0, n1, n2])]; omega
      · dsimp only [tri2]
        by_cases hmem : c0 ∈ Finset.range C
        · rw [Finset.sum_eq_single c0 (fun c hc hne => by
            obtain ⟨n0, n1, n2⟩ := hvan c hc hne
            simp [n0, n1, n2]) (fun h => absurd hmem h)]
          exact hc0.2
        · rw [Finset.sum_eq_zero (fun c hc => by
            have hne : c ≠ c0 := fun h => hmem (h ▸ hc)
            obtain ⟨n0, n1, n2⟩ := hvan c hc hne
            simp [n0, n1, n2])]; omega
    change (cyc1 + tri1) + (cyc2 + tri2) ≤ 4
    omega
  exact ⟨h1, h2, h3⟩
lemma nae_iff_maxCut (nae : List Clause3) :
    (∃ σ : VTag → Bool, ∀ c ∈ nae, nae3 σ c) ↔
      ∃ S : ℕ → Bool, 8 * nae.length ≤ edgeCut (buildEdges nae) S := by
  set C := nae.length
  set occs := flattenNAE nae
  have hlen : occs.length = 3 * C := flattenNAE_length nae
  have countP_flat : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
      ((List.range n).flatMap f).countP p = ∑ i ∈ Finset.range n, (f i).countP p := by
    intro n f p; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.flatMap_append, List.countP_append, Finset.sum_range_succ, ih]
  have hocc_get : ∀ c (hc : c < C),
      occs.getD (3 * c) ((false, []), false) = nae[c].1 ∧
      occs.getD (3 * c + 1) ((false, []), false) = nae[c].2.1 ∧
      occs.getD (3 * c + 2) ((false, []), false) = nae[c].2.2 := by
    intro c hc
    have go : ∀ (l : List Clause3) (i : ℕ) (hi : i < l.length),
        (flattenNAE l).getD (3 * i) ((false, []), false) = l[i].1 ∧
        (flattenNAE l).getD (3 * i + 1) ((false, []), false) = l[i].2.1 ∧
        (flattenNAE l).getD (3 * i + 2) ((false, []), false) = l[i].2.2 := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons hd tl ih =>
        intro i hi; cases i with
        | zero => simp [flattenNAE]
        | succ j =>
          have := ih j (by simp at hi; omega)
          simp only [flattenNAE, List.flatMap_cons, List.cons_append, List.nil_append]
          rw [show 3 * (j + 1) = 3 * j + 3 by omega,
              show 3 * j + 3 + 1 = 3 * j + 1 + 3 by omega,
              show 3 * j + 3 + 2 = 3 * j + 2 + 3 by omega]
          exact this
    exact go nae c hc
  constructor
  · rintro ⟨σ, hσ⟩
    let S : ℕ → Bool := fun w =>
      let v := (occs.getD (w / 2) ((false, []), false)).1
      if w % 2 = 0 then σ v else !σ v
    refine ⟨S, ?_⟩
    simp only [edgeCut, buildEdges, List.countP_append, countP_flat]
    have hcyc : ∑ t ∈ Finset.range (3 * C),
        ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP
          (fun e => S e.1 != S e.2) = 6 * C := by
      have : ∀ t ∈ Finset.range (3 * C),
          ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP
            (fun e => S e.1 != S e.2) = 2 := by
        intro t ht; simp only [Finset.mem_range] at ht
        have hv := nextOcc_var (occs := occs) t
        simp only [List.countP_cons, List.countP_nil, S,
          show 2 * t / 2 = t by omega, show (2 * t + 1) / 2 = t by omega,
          show 2 * nextOcc occs t / 2 = nextOcc occs t by omega,
          show 2 * t % 2 = 0 by omega, show (2 * t + 1) % 2 = 1 by omega,
          show 2 * nextOcc occs t % 2 = 0 by omega, hv]
        cases σ (occs.getD t ((false, []), false)).1 <;> rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]; simp; omega
    have htri : ∑ c ∈ Finset.range C,
        ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
          (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
          (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP
          (fun e => S e.1 != S e.2) = 2 * C := by
      have hSlv : ∀ t, S (litVert occs t) = evalLit σ (occs.getD t ((false, []), false)) := by
        intro t; dsimp only [S, litVert, evalLit]
        rcases h : occs.getD t ((false, []), false) with ⟨v, b⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte,
            show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega,
            one_ne_zero, h]; cases σ v <;> rfl
        · simp only [↓reduceIte, Nat.add_zero,
            show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega, h]; cases σ v <;> rfl
      have : ∀ c ∈ Finset.range C,
          ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
            (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
            (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP
            (fun e => S e.1 != S e.2) = 2 := by
        intro c hc; simp only [Finset.mem_range] at hc
        obtain ⟨g0, g1, g2⟩ := hocc_get c hc
        have hn := hσ nae[c] (List.getElem_mem hc)
        have tri2 : ∀ (x y z : Bool), ¬(x = y ∧ y = z) →
            ((if (x != y) = true then 1 else 0) +
             ((if (y != z) = true then 1 else 0) +
              (if (z != x) = true then 1 else 0))) = 2 := by
          intro x y z; cases x <;> cases y <;> cases z <;> decide
        rw [nae3] at hn
        simp only [List.countP_cons, List.countP_nil, hSlv, g0, g1, g2]
        have := tri2 (evalLit σ nae[c].1) (evalLit σ nae[c].2.1) (evalLit σ nae[c].2.2) hn
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]; simp; omega
    change 8 * C ≤ _ + _; rw [hcyc, htri]; omega
  · rintro ⟨S, hS⟩
    simp only [edgeCut, buildEdges, List.countP_append, countP_flat] at hS
    change 8 * C ≤
      (∑ t ∈ Finset.range (3 * C),
        ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP (fun e => S e.1 != S e.2)) +
      (∑ c ∈ Finset.range C,
        ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
          (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
          (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP (fun e => S e.1 != S e.2)) at hS
    have hcyc_ub : ∀ t ∈ Finset.range (3 * C),
        ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP
          (fun e => S e.1 != S e.2) ≤ 2 := fun _ _ => List.countP_le_length
    have htri_ub : ∀ c ∈ Finset.range C,
        ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
          (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
          (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP
          (fun e => S e.1 != S e.2) ≤ 2 := by
      intro c _; simp only [List.countP_cons, List.countP_nil]
      cases S (litVert occs (3 * c)) <;> cases S (litVert occs (3 * c + 1)) <;>
        cases S (litVert occs (3 * c + 2)) <;> decide
    have hsum1 : ∑ t ∈ Finset.range (3 * C),
        ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP
          (fun e => S e.1 != S e.2) ≤ 6 * C := by
      calc _ ≤ ∑ _ ∈ Finset.range (3 * C), 2 := Finset.sum_le_sum hcyc_ub
        _ = 6 * C := by simp; omega
    have hsum2 : ∑ c ∈ Finset.range C,
        ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
          (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
          (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP
          (fun e => S e.1 != S e.2) ≤ 2 * C := by
      calc _ ≤ ∑ _ ∈ Finset.range C, 2 := Finset.sum_le_sum htri_ub
        _ = 2 * C := by simp; omega
    have hpair2 : ∀ (x y z : Bool),
        ([(x, y), (y, z)]).countP (fun p => p.1 != p.2) = 2 → y = !x ∧ z = x := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    have hcyc_eq : ∀ t < 3 * C,
        S (2 * t + 1) = !S (2 * t) ∧ S (2 * nextOcc occs t) = S (2 * t) := by
      intro t ht
      have heq : ([(2 * t, 2 * t + 1), (2 * t + 1, 2 * nextOcc occs t)]).countP
          (fun e => S e.1 != S e.2) = 2 := by
        by_contra hne
        have hlt := lt_of_le_of_ne (hcyc_ub t (Finset.mem_range.mpr ht)) hne
        have hlt' := Finset.sum_lt_sum hcyc_ub ⟨t, Finset.mem_range.mpr ht, hlt⟩
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt'
        omega
      apply hpair2
      simpa only [List.countP_cons, List.countP_nil] using heq
    have hsame : ∀ t1 < 3 * C, ∀ t2 < 3 * C,
        (occs.getD t1 ((false, []), false)).1 = (occs.getD t2 ((false, []), false)).1 →
        S (2 * t1) = S (2 * t2) := by
      intro t1 ht1 t2 ht2 hveq
      have hM : 0 < occs.length := by omega
      let dist (a b : ℕ) : ℕ := (b + occs.length - (a + 1) % occs.length) % occs.length
      suffices ∀ (d : ℕ) (a : ℕ), a < 3 * C → dist a t2 = d →
          (occs.getD a ((false, []), false)).1 = (occs.getD t2 ((false, []), false)).1 →
          S (2 * a) = S (2 * t2) from this (dist t1 t2) t1 ht1 rfl hveq
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        intro a ha rfl hva
        by_cases hat : a = t2
        · rw [hat]
        · have hd_lt : dist a t2 < occs.length := Nat.mod_lt _ hM
          have hmod : (a + 1 + dist a t2) % occs.length = t2 :=
            circ_dist_mod hM (by omega)
          obtain ⟨s', hs', hna⟩ := nextOcc_minimal (occs := occs) hd_lt (by rw [hmod, hva])
          set a' := nextOcc occs a
          have ha' : a' < 3 * C := hlen ▸ nextOcc_lt (occs := occs) (by omega)
          have hstep : S (2 * a) = S (2 * a') := (hcyc_eq a ha).2.symm
          by_cases ha't : a' = t2
          · rw [hstep, ha't]
          · have hs'_lt : s' < dist a t2 :=
              lt_of_le_of_ne hs' (fun he => ha't (by rw [show a' = _ from hna, he, hmod]))
            have hda' : dist a' t2 < dist a t2 := by
              have hval : dist a t2 - s' - 1 < occs.length := by omega
              have h1 : (a' + 1 + (dist a t2 - s' - 1)) % occs.length = t2 := by
                have heq1 : a' = (a + 1 + s') % occs.length := hna
                rw [heq1, Nat.add_assoc ((a + 1 + s') % occs.length), Nat.mod_add_mod,
                    show a + 1 + s' + (1 + (dist a t2 - s' - 1)) = a + 1 + dist a t2 by omega, hmod]
              have heq_d := circ_cancel_left (a' + 1) (dist a' t2) (dist a t2 - s' - 1)
                (Nat.mod_lt _ hM) hval ((circ_dist_mod hM (by omega)).trans h1.symm)
              omega
            rw [hstep]
            exact ih (dist a' t2) hda' a' ha' rfl (by rw [nextOcc_var a, hva])
    let σ : VTag → Bool := fun v =>
      match (List.range (3 * C)).find? (fun t => (occs.getD t ((false, []), false)).1 == v) with
      | some t => S (2 * t)
      | none => false
    have hSlv : ∀ t < 3 * C, S (litVert occs t) = evalLit σ (occs.getD t ((false, []), false)) := by
      intro t ht
      have hσt : σ (occs.getD t ((false, []), false)).1 = S (2 * t) := by
        dsimp only [σ]
        rcases hf : (List.range (3 * C)).find?
            (fun j => (occs.getD j ((false, []), false)).1 == (occs.getD t ((false, []), false)).1)
          with _ | j
        · have hfn := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
          exact absurd (beq_self_eq_true (occs.getD t ((false, []), false)).1) hfn
        · have hjlt : j < 3 * C := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hfs := List.find?_some hf
          exact hsame j hjlt t ht (beq_iff_eq.mp hfs)
      rw [litVert, evalLit, hσt]
      cases hb : (occs.getD t ((false, []), false)).2
      · simp only [Bool.false_eq_true, ↓reduceIte, (hcyc_eq t ht).1]; cases S (2 * t) <;> rfl
      · simp only [↓reduceIte, Nat.add_zero]; cases S (2 * t) <;> rfl
    refine ⟨σ, ?_⟩
    intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcl
    have hteq : ([(litVert occs (3 * c), litVert occs (3 * c + 1)),
        (litVert occs (3 * c + 1), litVert occs (3 * c + 2)),
        (litVert occs (3 * c + 2), litVert occs (3 * c))]).countP
        (fun e => S e.1 != S e.2) = 2 := by
      by_contra hne
      have hlt := lt_of_le_of_ne (htri_ub c (Finset.mem_range.mpr hc)) hne
      have hlt' := Finset.sum_lt_sum htri_ub ⟨c, Finset.mem_range.mpr hc, hlt⟩
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt'
      omega
    obtain ⟨g0, g1, g2⟩ := hocc_get c hc
    have htri2' : ∀ (x y z : Bool),
        ([(x, y), (y, z), (z, x)]).countP (fun p => p.1 != p.2) = 2 → ¬(x = y ∧ y = z) := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    rw [nae3]
    apply htri2'
    simp only [List.countP_cons, List.countP_nil,
      hSlv (3 * c) (by omega), hSlv (3 * c + 1) (by omega), hSlv (3 * c + 2) (by omega),
      g0, g1, g2] at hteq ⊢
    exact hteq
def adjPairs {α : Type} (l : List α) : List (α × α) := l.zip (l.drop 1)
def listCost (pi : List ℕ) (B : ℕ → Bool) : ℕ :=
  (adjPairs (List.range pi.length)).countP (fun p => !B p.1 && !B p.2) +
  (adjPairs pi).countP (fun p => B p.1 && B p.2)
def pathCut (l : List ℕ) (B : ℕ → Bool) : ℕ :=
  (adjPairs l).countP (fun p => B p.1 != B p.2)
private lemma path_identity_one : ∀ (l : List ℕ) (f : ℕ → Bool),
    l ≠ [] →
    2 * (adjPairs l).countP (fun p => f p.1 && f p.2) +
      (adjPairs l).countP (fun p => f p.1 != f p.2) +
      (if f (l.headD 0) then 1 else 0) + (if f (l.getLastD 0) then 1 else 0) =
    2 * l.countP f
  | [], _, h => absurd rfl h
  | [a], f, _ => by
    have h1 : adjPairs [a] = [] := rfl
    have h2 : [a].headD 0 = a := rfl
    have h3 : [a].getLastD 0 = a := rfl
    rw [h1, h2, h3, List.countP_nil, List.countP_nil, List.countP_cons, List.countP_nil]
    cases f a <;> rfl
  | a :: b :: rest, f, _ => by
    have ih := path_identity_one (b :: rest) f (List.cons_ne_nil _ _)
    have h1 : adjPairs (a :: b :: rest) = (a, b) :: adjPairs (b :: rest) := rfl
    have h2 : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := rfl
    have h3 : (a :: b :: rest).headD 0 = a := rfl
    have h4 : (b :: rest).headD 0 = b := rfl
    have hstep : ∀ x y : Bool,
        2 * (if (x && y) = true then 1 else 0) + (if (x != y) = true then 1 else 0) +
          (if x = true then 1 else 0) =
        2 * (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
      intro x y; cases x <;> cases y <;> decide
    have hs := hstep (f a) (f b)
    rw [h1, h2, h3, List.countP_cons, List.countP_cons, List.countP_cons]
    rw [h4] at ih; dsimp only at hs ih ⊢
    generalize (if (f a && f b) = true then 1 else 0) = u1 at hs ⊢
    generalize (if (f a != f b) = true then 1 else 0) = u2 at hs ⊢
    generalize (if f a = true then 1 else 0) = u3 at hs ⊢
    generalize (if f b = true then 1 else 0) = u4 at hs ih ⊢
    generalize (adjPairs (b :: rest)).countP (fun p => f p.1 && f p.2) = c1 at ih ⊢
    generalize (adjPairs (b :: rest)).countP (fun p => f p.1 != f p.2) = c2 at ih ⊢
    generalize (if f ((b :: rest).getLastD 0) = true then 1 else 0) = c3 at ih ⊢
    generalize (b :: rest).countP f = c4 at ih ⊢
    omega
lemma cost_cut_identity {pi : List ℕ} (B : ℕ → Bool)
    (hn : 1 ≤ pi.length) (hperm : pi.Perm (List.range pi.length))
    (hhead : pi.headD 0 = 0) (hlast : pi.getLastD 0 = pi.length - 1) :
    2 * listCost pi B + (pathCut (List.range pi.length) B + pathCut pi B) =
      2 * (pi.length - 1) := by
  have hr_ne : List.range pi.length ≠ [] := List.range_eq_nil.not.mpr (by omega)
  have hp_ne : pi ≠ [] := by intro h; rw [h] at hn; cases hn
  have hr := path_identity_one (List.range pi.length) (fun x => !B x) hr_ne
  have hp := path_identity_one pi B hp_ne
  have hnb : (adjPairs (List.range pi.length)).countP (fun p => (!B p.1) != (!B p.2)) =
      (adjPairs (List.range pi.length)).countP (fun p => B p.1 != B p.2) :=
    List.countP_congr fun ⟨x, y⟩ _ => by dsimp only; cases B x <;> cases B y <;> rfl
  rw [hnb] at hr
  have hr_head : (List.range pi.length).headD 0 = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show pi.length ≠ 0 by omega)
    rw [hm, List.range_eq_range', List.range'_succ]; rfl
  have hr_last : (List.range pi.length).getLastD 0 = pi.length - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show pi.length ≠ 0 by omega)
    rw [hm, List.range_succ, List.getLastD_eq_getLast?,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m [])]; rfl
  rw [hr_head, hr_last] at hr
  rw [hhead, hlast, hperm.countP_eq] at hp
  have hpart : (List.range pi.length).countP (fun x => !B x) + (List.range pi.length).countP B =
      pi.length := by
    have : ∀ l : List ℕ, l.countP (fun x => !B x) + l.countP B = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.countP_cons, List.length_cons]; cases B x <;> simp <;> omega
    exact (this (List.range pi.length)).trans List.length_range
  have hb0 : (if (!B 0) = true then 1 else 0) + (if B 0 = true then 1 else 0) = 1 := by
    cases B 0 <;> rfl
  have hbn : (if (!B (pi.length - 1)) = true then 1 else 0) +
      (if B (pi.length - 1) = true then 1 else 0) = 1 := by
    cases B (pi.length - 1) <;> rfl
  dsimp only [listCost, pathCut]; omega
def pathEdges (l : List ℕ) : Multiset (Sym2 ℕ) :=
  Multiset.ofList ((adjPairs l).map (fun p => s(p.1, p.2)))
lemma pathCut_eq_edges (l : List ℕ) (B : ℕ → Bool) :
    pathCut l B = Multiset.card (Multiset.filter
      (fun e => (Sym2.lift ⟨fun a b => B a != B b,
        fun a b => by dsimp only; cases B a <;> cases B b <;> rfl⟩ e) = true) (pathEdges l)) := by
  unfold pathCut pathEdges
  induction (adjPairs l) with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, ← Multiset.cons_coe, Multiset.filter_cons, List.countP_cons]
    by_cases h : (B a != B b) = true <;> simp [h, ih, Nat.add_comm]
private lemma adjPairs_append_cons (xs : List ℕ) (a : ℕ) (ys : List ℕ) :
    adjPairs (xs ++ a :: ys) =
      (match xs.getLast? with
       | none => adjPairs (a :: ys)
       | some x => adjPairs xs ++ (x, a) :: adjPairs (a :: ys)) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      have hgl : (u :: v :: vs).getLast? = (v :: vs).getLast? := List.getLast?_cons_cons
      rw [hgl]; change (u, v) :: adjPairs ((v :: vs) ++ a :: ys) = _
      rw [ih]; cases h : (v :: vs).getLast?
      · exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil _ _)
      · rfl
private lemma pathEdges_reverse : ∀ l : List ℕ, pathEdges l.reverse = pathEdges l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := pathEdges_reverse (b :: rest)
    have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := List.reverse_cons
    have hlast : (b :: rest).reverse.getLast? = some b := by simp
    rw [hrev]; unfold pathEdges
    rw [adjPairs_append_cons, hlast]
    simp only [adjPairs, List.drop_succ_cons, List.drop_nil, List.zip_nil_right,
      List.map_append, List.map_cons, List.map_nil, Sym2.eq_swap (a := b) (b := a)]
    change (pathEdges (b :: rest).reverse) + {s(a, b)} = s(a, b) ::ₘ pathEdges (b :: rest)
    rw [ih, Multiset.add_comm]; rfl
def twoOpt (pi : List ℕ) (pu pv : ℕ) : List ℕ :=
  pi.take (pu + 1) ++ ((pi.drop (pu + 1)).take (pv - pu)).reverse ++ pi.drop (pv + 1)
lemma twoOpt_props {pi : List ℕ} {pu pv : ℕ}
    (h1 : 0 < pu) (h2 : pu + 1 < pv) (h3 : pv + 1 < pi.length) :
    let pi' := twoOpt pi pu pv
    pi'.length = pi.length ∧
    pi'.Perm pi ∧
    pi'.headD 0 = pi.headD 0 ∧
    pi'.getLastD 0 = pi.getLastD 0 ∧
    pathEdges pi' + ({s(pi[pu]'(by omega), pi[pu + 1]'(by omega)),
                      s(pi[pv]'(by omega), pi[pv + 1]'(by omega))} : Multiset (Sym2 ℕ)) =
      pathEdges pi + ({s(pi[pu]'(by omega), pi[pv]'(by omega)),
                       s(pi[pu + 1]'(by omega), pi[pv + 1]'(by omega))} : Multiset (Sym2 ℕ)) := by
  set L1 := pi.take (pu + 1)
  set M := (pi.drop (pu + 1)).take (pv - pu)
  set L3 := pi.drop (pv + 1)
  have hdecomp : pi = L1 ++ M ++ L3 := by
    simp only [L1, M, L3, List.append_assoc]
    have hm : (pi.drop (pu + 1)).take (pv - pu) ++ pi.drop (pv + 1) = pi.drop (pu + 1) := by
      rw [show pi.drop (pv + 1) = (pi.drop (pu + 1)).drop (pv - pu) by
        rw [List.drop_drop, show pu + 1 + (pv - pu) = pv + 1 by omega]]
      exact List.take_append_drop _ _
    rw [hm, List.take_append_drop]
  have hL1_len : L1.length = pu + 1 := by simp [L1]; omega
  have hM_len : M.length = pv - pu := by simp [M]; omega
  have hL3_len : L3.length = pi.length - (pv + 1) := by simp [L3]
  have hperm : (twoOpt pi pu pv).Perm pi := by
    unfold twoOpt
    conv_rhs => rw [hdecomp]
    exact ((List.Perm.refl L1).append (List.reverse_perm M)).append (List.Perm.refl L3)
  have hlen : (twoOpt pi pu pv).length = pi.length := hperm.length_eq
  have hhead : (twoOpt pi pu pv).headD 0 = pi.headD 0 := by
    have hget : ∀ ys, (L1 ++ ys).headD 0 = L1.headD 0 := fun ys => by
      cases hl : L1 with
      | nil => rw [hl] at hL1_len; simp at hL1_len
      | cons x xs => rfl
    unfold twoOpt; rw [List.append_assoc, hget]
    conv_rhs => rw [hdecomp, List.append_assoc, hget]
  have hlast : (twoOpt pi pu pv).getLastD 0 = pi.getLastD 0 := by
    have hget : ∀ xs, (xs ++ L3).getLastD 0 = L3.getLastD 0 := fun xs => by
      cases hl : L3 with
      | nil => rw [hl] at hL3_len; simp at hL3_len; omega
      | cons x xs' =>
        simp [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs')]
    unfold twoOpt; rw [hget]; conv_rhs => rw [hdecomp, hget]
  have hL1_last : L1.getLast? = some (pi[pu]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, hL1_len, show pu + 1 - 1 = pu by omega,
        List.getElem?_eq_getElem (by rw [hL1_len]; omega)]; simp [L1]
  have hM_head : M[0]'(by omega) = pi[pu + 1]'(by omega) := by simp [M]
  have hM_last_el : M[pv - pu - 1]'(by omega) = pi[pv]'(by omega) := by
    simp [M, show pu + 1 + (pv - pu - 1) = pv by omega]
  have hL3_head : L3[0]'(by omega) = pi[pv + 1]'(by omega) := by simp [L3]
  have split3 : ∀ (A B C : List ℕ) (a b1 b2 c : ℕ),
      A.getLast? = some a → (∃ bs, B = b1 :: bs) → B.getLast? = some b2 → (∃ cs, C = c :: cs) →
      pathEdges (A ++ B ++ C) = pathEdges A + pathEdges B + pathEdges C +
        ({s(a, b1), s(b2, c)} : Multiset (Sym2 ℕ)) := by
    intro A B C a b1 b2 c hA ⟨bs, hb⟩ hB ⟨cs, hc⟩
    subst hb; subst hc
    have hAB_last : (A ++ b1 :: bs).getLast? = some b2 := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hB
    have step : ∀ (X : List ℕ) (y : ℕ) (ys : List ℕ) (x : ℕ), X.getLast? = some x →
        pathEdges (X ++ y :: ys) = pathEdges X + pathEdges (y :: ys) + {s(x, y)} := by
      intro X y ys x hX; unfold pathEdges
      rw [adjPairs_append_cons, hX, List.map_append, List.map_cons]
      change Multiset.ofList _ + (s(x, y) ::ₘ Multiset.ofList _) = _
      rw [← Multiset.singleton_add]; ac_rfl
    rw [step (A ++ b1 :: bs) c cs b2 hAB_last, step A b1 bs a hA]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  have hM_cons : ∃ bs, M = (pi[pu + 1]'(by omega)) :: bs := by
    cases hm : M with
    | nil => rw [hm] at hM_len; simp at hM_len; omega
    | cons x xs =>
      refine ⟨xs, congrArg (· :: xs) ?_⟩
      rw [← hM_head]; simp [hm]
  have hM_last : M.getLast? = some (pi[pv]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, hM_len, List.getElem?_eq_getElem (by omega), hM_last_el]
  have hMr_cons : ∃ bs, M.reverse = (pi[pv]'(by omega)) :: bs := by
    cases hmr : M.reverse with
    | nil => have := congrArg List.length hmr; simp [hM_len] at this; omega
    | cons x xs =>
      refine ⟨xs, ?_⟩
      have : some x = M.getLast? := by rw [← List.head?_reverse, hmr]; rfl
      rw [hM_last] at this; exact congrArg (· :: xs) (Option.some.inj this)
  have hMr_last : M.reverse.getLast? = some (pi[pu + 1]'(by omega)) := by
    rw [List.getLast?_reverse]
    rcases hM_cons with ⟨bs, hm⟩; rw [hm]; rfl
  have hL3_cons : ∃ cs, L3 = (pi[pv + 1]'(by omega)) :: cs := by
    cases hl : L3 with
    | nil => rw [hl] at hL3_len; simp at hL3_len; omega
    | cons x xs =>
      refine ⟨xs, congrArg (· :: xs) ?_⟩
      rw [← hL3_head]; simp [hl]
  have he1 := split3 L1 M.reverse L3 _ _ _ _ hL1_last hMr_cons hMr_last hL3_cons
  have he2 : pathEdges pi = pathEdges L1 + pathEdges M + pathEdges L3 +
      {s(pi[pu]'(by omega), pi[pu + 1]'(by omega)), s(pi[pv]'(by omega), pi[pv + 1]'(by omega))} := by
    rw [← split3 L1 M L3 _ _ _ _ hL1_last hM_cons hM_last hL3_cons, ← hdecomp]
  refine ⟨hlen, hperm, hhead, hlast, ?_⟩
  change pathEdges (L1 ++ M.reverse ++ L3) + _ = _
  rw [he1, he2, pathEdges_reverse]
  have hpr2 : ∀ x y : Sym2 ℕ, ({x, y} : Multiset (Sym2 ℕ)) = {x} + {y} :=
    fun x y => (Multiset.singleton_add x {y}).symm
  rw [hpr2, hpr2]; ac_rfl
def HasTriple (pi : List ℕ) (a b c : ℕ) : Prop :=
  ∃ (idx : ℕ) (h : idx + 3 < pi.length),
    0 < idx ∧ pi[idx + 1] = b ∧
    ((pi[idx] = a ∧ pi[idx + 2] = c) ∨ (pi[idx] = c ∧ pi[idx + 2] = a))
lemma hasTriple_twoOpt {pi : List ℕ} {pu pv a b c : ℕ}
    (h1 : 0 < pu) (h2 : pu + 1 < pv) (h3 : pv + 1 < pi.length)
    (_hnd : pi.Nodup) (ht : HasTriple pi a b c)
    (hdisj : ∀ x ∈ ([a, b, c] : List ℕ),
      x ≠ pi[pu]'(by omega) ∧ x ≠ pi[pu + 1]'(by omega) ∧
      x ≠ pi[pv]'(by omega) ∧ x ≠ pi[pv + 1]'(by omega)) :
    HasTriple (twoOpt pi pu pv) a b c := by
  rcases ht with ⟨idx, hlt, hpos, hb, hdir⟩
  have hne_idx : ∀ k (hk : k < pi.length), pi[k] ∈ ([a, b, c] : List ℕ) →
      k ≠ pu ∧ k ≠ pu + 1 ∧ k ≠ pv ∧ k ≠ pv + 1 := by
    intro k _ hmem
    obtain ⟨n1, n2, n3, n4⟩ := hdisj _ hmem
    exact ⟨fun e => n1 (by subst e; rfl), fun e => n2 (by subst e; rfl),
           fun e => n3 (by subst e; rfl), fun e => n4 (by subst e; rfl)⟩
  have h0 := hne_idx idx (by omega)
    (hdir.elim (fun ⟨ha, _⟩ => by rw [ha]; simp) (fun ⟨hc, _⟩ => by rw [hc]; simp))
  have h1' := hne_idx (idx + 1) (by omega) (by rw [hb]; simp)
  have h2' := hne_idx (idx + 2) (by omega)
    (hdir.elim (fun ⟨_, hc⟩ => by rw [hc]; simp) (fun ⟨_, ha⟩ => by rw [ha]; simp))
  have hlen : (twoOpt pi pu pv).length = pi.length := (twoOpt_props h1 h2 h3).1
  have hget_to : ∀ j (hj : j < pi.length),
      (twoOpt pi pu pv)[j]'(by omega) =
        if hle1 : j ≤ pu then pi[j]
        else if hle2 : j ≤ pv then pi[pu + 1 + pv - j]'(by omega)
        else pi[j] := by
    intro j hj; unfold twoOpt
    have hL1 : (pi.take (pu + 1)).length = pu + 1 := by simp; omega
    have hM : ((pi.drop (pu + 1)).take (pv - pu)).reverse.length = pv - pu := by simp; omega
    have hLM : (pi.take (pu + 1) ++ ((pi.drop (pu + 1)).take (pv - pu)).reverse).length = pv + 1 := by
      rw [List.length_append, hL1, hM]; omega
    by_cases c1 : j ≤ pu
    · rw [dif_pos c1, List.getElem_append_left (by rw [hLM]; omega),
          List.getElem_append_left (by rw [hL1]; omega)]; simp
    · rw [dif_neg c1]
      by_cases c2 : j ≤ pv
      · rw [dif_pos c2, List.getElem_append_left (by rw [hLM]; omega),
            List.getElem_append_right (by rw [hL1]; omega)]
        simp only [hL1, List.getElem_reverse, List.length_take, List.length_drop,
          Nat.min_eq_left (show pv - pu ≤ pi.length - (pu + 1) by omega),
          List.getElem_take, List.getElem_drop]
        congr 1; omega
      · rw [dif_neg c2, List.getElem_append_right (by rw [hLM]; omega)]
        simp only [hLM, List.getElem_drop]; congr 1; omega
  rcases (show idx + 2 < pu ∨ (pu + 1 < idx ∧ idx + 2 < pv) ∨ pv + 1 < idx by omega) with
    hcase | ⟨hc1, hc2⟩ | hcase
  · refine ⟨idx, by omega, hpos, ?_, ?_⟩
    · rw [hget_to (idx + 1) (by omega), dif_pos (by omega)]; exact hb
    · rw [hget_to idx (by omega), dif_pos (by omega),
          hget_to (idx + 2) (by omega), dif_pos (by omega)]; exact hdir
  · let idx' := pu + 1 + pv - (idx + 2)
    have hidx'_bound : idx' + 3 < pi.length ∧ 0 < idx' ∧ ¬(idx' ≤ pu) ∧ idx' ≤ pv ∧
        ¬(idx' + 1 ≤ pu) ∧ idx' + 1 ≤ pv ∧ ¬(idx' + 2 ≤ pu) ∧ idx' + 2 ≤ pv ∧
        pu + 1 + pv - (idx' + 1) = idx + 1 ∧ pu + 1 + pv - idx' = idx + 2 ∧
        pu + 1 + pv - (idx' + 2) = idx := by dsimp [idx']; omega
    refine ⟨idx', by omega, by omega, ?_, ?_⟩
    · rw [hget_to (idx' + 1) (by omega), dif_neg hidx'_bound.2.2.2.2.1, dif_pos hidx'_bound.2.2.2.2.2.1]
      simp only [hidx'_bound.2.2.2.2.2.2.2.2.1]; exact hb
    · rw [hget_to idx' (by omega), dif_neg hidx'_bound.2.2.1, dif_pos hidx'_bound.2.2.2.1,
          hget_to (idx' + 2) (by omega), dif_neg hidx'_bound.2.2.2.2.2.2.1, dif_pos hidx'_bound.2.2.2.2.2.2.2.1]
      simp only [hidx'_bound.2.2.2.2.2.2.2.2.2.1, hidx'_bound.2.2.2.2.2.2.2.2.2.2]
      exact hdir.elim (fun ⟨ha, hc⟩ => Or.inr ⟨hc, ha⟩) (fun ⟨hc, ha⟩ => Or.inl ⟨ha, hc⟩)
  · refine ⟨idx, by omega, by omega, ?_, ?_⟩
    · rw [hget_to (idx + 1) (by omega), dif_neg (by omega), dif_neg (by omega)]; exact hb
    · rw [hget_to idx (by omega), dif_neg (by omega), dif_neg (by omega),
          hget_to (idx + 2) (by omega), dif_neg (by omega), dif_neg (by omega)]; exact hdir
def blkLen : ℕ := 234
def blkTemplate : List ℕ :=
  ((List.range 4).flatMap fun pr =>
    (List.range 26).map (fun k => (2 * pr + 1) + 9 * k) ++
    ((List.range 26).reverse).map (fun k => (2 * pr) + 9 * k)) ++
  (List.range 26).map (fun k => 8 + 9 * k)
private def strand (r : ℕ) : List ℕ := (List.range 26).map (fun k => r + 9 * k)
private def strandEdges (r : ℕ) : List (Sym2 ℕ) :=
  (List.range 25).map (fun k => s(r + 9 * k, r + 9 * (k + 1)))
private def blkJumps : List (Sym2 ℕ) :=
  [s(6, 8), s(226, 225), s(0, 3), s(228, 227), s(2, 5), s(230, 229), s(4, 7), s(232, 231)]
private lemma pathEdges_append_ne {xs ys : List ℕ} {a b : ℕ}
    (ha : xs.getLast? = some a) (hb : ys.head? = some b) :
    pathEdges (xs ++ ys) = pathEdges xs + pathEdges ys + {s(a, b)} := by
  cases ys with
  | nil => cases hb
  | cons y ys' =>
    have hy : y = b := Option.some.inj hb; subst hy
    unfold pathEdges
    rw [adjPairs_append_cons, ha, List.map_append, List.map_cons]
    change Multiset.ofList (List.map _ (adjPairs xs)) +
      (s(a, y) ::ₘ Multiset.ofList (List.map _ (adjPairs (y :: ys')))) = _
    rw [← Multiset.singleton_add]; ac_rfl
private lemma strand_props (r : ℕ) :
    (strand r).length = 26 ∧
    (strand r).head? = some r ∧
    (strand r).getLast? = some (r + 225) ∧
    (strand r).reverse.head? = some (r + 225) ∧
    (strand r).reverse.getLast? = some r ∧
    pathEdges (strand r) = Multiset.ofList (strandEdges r) := by
  have hl : (strand r).length = 26 := by simp [strand]
  have hh : (strand r).head? = some r := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hl]; omega)]; simp [strand]
  have hg : (strand r).getLast? = some (r + 225) := by
    rw [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem (by rw [hl]; omega)]; simp [strand]
  have hpe : ∀ n, pathEdges ((List.range (n + 1)).map (fun k => r + 9 * k)) =
      Multiset.ofList ((List.range n).map (fun k => s(r + 9 * k, r + 9 * (k + 1)))) := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ (n := m + 1), List.map_append, List.map_singleton]
      have hgm : ((List.range (m + 1)).map (fun k => r + 9 * k)).getLast? = some (r + 9 * m) := by
        rw [List.getLast?_eq_getElem?, List.length_map, List.length_range,
            List.getElem?_eq_getElem (by simp)]; simp
      rw [pathEdges_append_ne hgm rfl, ih, show pathEdges [r + 9 * (m + 1)] = 0 from rfl,
          List.range_succ, List.map_append, List.map_singleton, add_zero, ← Multiset.coe_add]; rfl
  exact ⟨hl, hh, hg, by rwa [List.head?_reverse], by rwa [List.getLast?_reverse], hpe 25⟩
private lemma blkTemplate_eq_strands :
    blkTemplate = strand 1 ++ (strand 0).reverse ++ strand 3 ++ (strand 2).reverse ++
      strand 5 ++ (strand 4).reverse ++ strand 7 ++ (strand 6).reverse ++ strand 8 := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  simp only [blkTemplate, hr4, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    strand, List.map_reverse, List.append_assoc]
lemma blkTemplate_edges :
    pathEdges blkTemplate =
      Multiset.ofList (((List.range 8).flatMap strandEdges) ++ strandEdges 8 ++ blkJumps) := by
  have p := strand_props
  have hcat : ∀ (A B : List ℕ) (a b : ℕ), A.getLast? = some a → B.head? = some b →
      pathEdges (A ++ B) = pathEdges A + pathEdges B + {s(a, b)} ∧
      (A ++ B).getLast? = B.getLast? := fun A B a b ha hb =>
    ⟨pathEdges_append_ne ha hb,
     List.getLast?_append_of_ne_nil A (by intro h; rw [h] at hb; cases hb)⟩
  obtain ⟨e1, g1⟩ := hcat _ _ _ _ (p 1).2.2.1 (p 0).2.2.2.1
  obtain ⟨e2, g2⟩ := hcat _ _ _ _ (g1.trans (p 0).2.2.2.2.1) (p 3).2.1
  obtain ⟨e3, g3⟩ := hcat _ _ _ _ (g2.trans (p 3).2.2.1) (p 2).2.2.2.1
  obtain ⟨e4, g4⟩ := hcat _ _ _ _ (g3.trans (p 2).2.2.2.2.1) (p 5).2.1
  obtain ⟨e5, g5⟩ := hcat _ _ _ _ (g4.trans (p 5).2.2.1) (p 4).2.2.2.1
  obtain ⟨e6, g6⟩ := hcat _ _ _ _ (g5.trans (p 4).2.2.2.2.1) (p 7).2.1
  obtain ⟨e7, g7⟩ := hcat _ _ _ _ (g6.trans (p 7).2.2.1) (p 6).2.2.2.1
  obtain ⟨e8, _⟩ := hcat _ _ _ _ (g7.trans (p 6).2.2.2.2.1) (p 8).2.1
  rw [blkTemplate_eq_strands, e8, e7, e6, e5, e4, e3, e2, e1]
  simp only [pathEdges_reverse, (p _).2.2.2.2.2]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hrhs : Multiset.ofList (((List.range 8).flatMap strandEdges) ++ strandEdges 8 ++ blkJumps) =
      Multiset.ofList (strandEdges 0) + Multiset.ofList (strandEdges 1) +
      Multiset.ofList (strandEdges 2) + Multiset.ofList (strandEdges 3) +
      Multiset.ofList (strandEdges 4) + Multiset.ofList (strandEdges 5) +
      Multiset.ofList (strandEdges 6) + Multiset.ofList (strandEdges 7) +
      Multiset.ofList (strandEdges 8) +
      ({s(6, 8)} + {s(226, 225)} + {s(0, 3)} + {s(228, 227)} +
       {s(2, 5)} + {s(230, 229)} + {s(4, 7)} + {s(232, 231)}) := by
    have hbj : Multiset.ofList blkJumps =
        {s(6, 8)} + {s(226, 225)} + {s(0, 3)} + {s(228, 227)} +
        {s(2, 5)} + {s(230, 229)} + {s(4, 7)} + {s(232, 231)} := by
      dsimp only [blkJumps]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
      ac_rfl
    rw [← Multiset.coe_add, ← Multiset.coe_add, hbj]
    simp only [hr8, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    ac_rfl
  rw [hrhs]; ac_rfl
lemma blkTemplate_len : blkTemplate.length = 234 := by
  rw [blkTemplate_eq_strands]; simp [List.length_reverse, (strand_props _).1]
lemma blkTemplate_lt : ∀ x ∈ blkTemplate, x < 234 := by
  intro x hx; rw [blkTemplate_eq_strands] at hx
  simp only [List.mem_append, List.mem_reverse, strand, List.mem_map, List.mem_range] at hx
  rcases hx with ((((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
lemma blkTemplate_nodup : blkTemplate.Nodup := by
  have hs_nd : ∀ r, (strand r).Nodup := fun r =>
    List.nodup_range.map (fun a b h => by omega)
  have hs_mod : ∀ r < 9, ∀ x ∈ strand r, x % 9 = r := by
    intro r hr x hx; simp only [strand, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩; omega
  let segs : List (List ℕ) :=
    [strand 1, (strand 0).reverse, strand 3, (strand 2).reverse,
     strand 5, (strand 4).reverse, strand 7, (strand 6).reverse, strand 8]
  have hfl : blkTemplate = segs.flatten := by
    rw [blkTemplate_eq_strands]; simp [segs, List.append_assoc]
  rw [hfl, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl; simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [List.nodup_reverse] using hs_nd _
  · let mods : List ℕ := [1, 0, 3, 2, 5, 4, 7, 6, 8]
    have hmap : segs = mods.map (fun r => if r % 2 = 1 ∨ r = 8 then strand r else (strand r).reverse) := rfl
    rw [hmap, List.pairwise_map]
    refine (show mods.Nodup by decide).pairwise_of_forall_ne fun r1 hr1 r2 hr2 hne => ?_
    have h1 : r1 < 9 := by simp [mods] at hr1; omega
    have h2 : r2 < 9 := by simp [mods] at hr2; omega
    rw [List.disjoint_left]; intro z hz1 hz2
    have m1 : z ∈ strand r1 := by split_ifs at hz1 <;> simpa using hz1
    have m2 : z ∈ strand r2 := by split_ifs at hz2 <;> simpa using hz2
    exact hne ((hs_mod r1 h1 z m1).symm.trans (hs_mod r2 h2 z m2))
lemma blkTemplate_head : blkTemplate.headD 0 = 1 := by
  rw [blkTemplate_eq_strands, List.headD_eq_head?]
  simp only [List.append_assoc]
  rw [List.head?_append_of_ne_nil _ (by intro h; have := (strand_props 1).2.1; rw [h] at this; cases this),
      (strand_props 1).2.1]; rfl
lemma blkTemplate_last : blkTemplate.getLastD 0 = 233 := by
  rw [blkTemplate_eq_strands, List.getLastD_eq_getLast?,
      List.getLast?_append_of_ne_nil _ (by intro h; have := (strand_props 8).2.2.1; rw [h] at this; cases this),
      (strand_props 8).2.2.1]; rfl
lemma blkTemplate_strand8_get (k : ℕ) (hk : k < 26) :
    blkTemplate[208 + k]'(by rw [blkTemplate_len]; omega) = 8 + 9 * k := by
  set pre := strand 1 ++ (strand 0).reverse ++ strand 3 ++ (strand 2).reverse ++
      strand 5 ++ (strand 4).reverse ++ strand 7 ++ (strand 6).reverse
  have hpre : pre.length = 208 := by simp [pre, List.length_reverse, (strand_props _).1]
  have hget : (pre ++ strand 8)[208 + k]'(by rw [List.length_append, hpre, (strand_props 8).1]; omega) =
      (strand 8)[k]'(by rw [(strand_props 8).1]; exact hk) := by
    have heq_sub : 208 + k - pre.length = k := by rw [hpre]; omega
    rw [List.getElem_append_right (by rw [hpre]; omega)]
    have : ∀ {i j : ℕ} (hi : i < (strand 8).length) (hj : j < (strand 8).length),
        i = j → (strand 8)[i] = (strand 8)[j] := fun _ _ h => by subst h; rfl
    exact this _ _ heq_sub
  have heq : blkTemplate[208 + k]'(by rw [blkTemplate_len]; omega) =
      (pre ++ strand 8)[208 + k]'(by rw [List.length_append, hpre, (strand_props 8).1]; omega) := by
    have : ∀ (l1 l2 : List ℕ) (h1 : 208 + k < l1.length) (h2 : 208 + k < l2.length),
        l1 = l2 → l1[208 + k] = l2[208 + k] := fun _ _ _ _ h => by subst h; rfl
    exact this _ _ _ _ blkTemplate_eq_strands
  rw [heq, hget]; simp [strand]
lemma blkTemplate_parity_cut :
    (adjPairs blkTemplate).countP (fun p => (p.1 % 2) != (p.2 % 2)) = 232 := by
  let pB : Sym2 ℕ → Bool := Sym2.lift ⟨fun a b => a % 2 != b % 2, fun a b => by
    dsimp only; cases Nat.mod_two_eq_zero_or_one a <;> cases Nat.mod_two_eq_zero_or_one b <;> simp_all⟩
  have heq : (adjPairs blkTemplate).countP (fun p => (p.1 % 2) != (p.2 % 2)) =
      Multiset.card (Multiset.filter (fun e => pB e = true) (pathEdges blkTemplate)) := by
    unfold pathEdges; induction (adjPairs blkTemplate) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.filter_cons, List.countP_cons, ih]
      have hp : pB s(p.1, p.2) = (p.1 % 2 != p.2 % 2) := rfl
      rw [hp]; by_cases h : (p.1 % 2 != p.2 % 2) = true <;> simp [h, Nat.add_comm]
  have hs_cut : ∀ r, (strandEdges r).countP pB = 25 := by
    intro r; simp only [strandEdges, List.countP_map]
    have : List.countP (pB ∘ fun k => s(r + 9 * k, r + 9 * (k + 1)))
        (List.range 25) = (List.range 25).length :=
      List.countP_eq_length.mpr fun k _ => by
        simp only [Function.comp, pB, Sym2.lift_mk, bne_iff_ne]; omega
    rw [this, List.length_range]
  have hj_cut : blkJumps.countP pB = 7 := by decide
  have hflt : ∀ l : List (Sym2 ℕ),
      Multiset.card (Multiset.filter (fun e => pB e = true) (Multiset.ofList l)) = l.countP pB := by
    intro l; induction l with
    | nil => rfl
    | cons e es ih =>
      change Multiset.card (Multiset.filter _ (e ::ₘ Multiset.ofList es)) = _
      rw [Multiset.filter_cons, List.countP_cons, ← ih]
      by_cases h : pB e = true <;> simp [h, Nat.add_comm]
  rw [heq, blkTemplate_edges, hflt, List.countP_append, List.countP_append, hs_cut, hj_cut]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [hr8, hs_cut]
def tapBase (w bw : ℕ) : ℕ := 1 + blkLen * w + 8 + 9 * (10 + 4 * bw)
def findCut (pi : List ℕ) (w bw : ℕ) : ℕ :=
  let e1 := tapBase w bw
  let o1 := e1 + 9
  let e2 := e1 + 18
  let p1 := pi.idxOf e1
  let po := pi.idxOf o1
  if po = p1 + 1 then p1 else pi.idxOf e2
lemma findCut_spec {pi : List ℕ} {w bw : ℕ}
    (hnd : pi.Nodup) (ht : HasTriple pi (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18)) :
    let p := findCut pi w bw
    ∃ (hp : p + 1 < pi.length),
      0 < p ∧ p + 1 < pi.length - 1 ∧
      (pi[p] = tapBase w bw ∨ pi[p] = tapBase w bw + 18) ∧
      pi[p + 1] = tapBase w bw + 9 := by
  rcases ht with ⟨idx, hlt, hpos, hb, ⟨ha, hc⟩ | ⟨hc, ha⟩⟩
  · have hp1 : pi.idxOf (tapBase w bw) = idx := by
      rw [← ha]; exact List.Nodup.idxOf_getElem hnd idx (by omega)
    have hpo : pi.idxOf (tapBase w bw + 9) = idx + 1 := by
      rw [← hb]; exact List.Nodup.idxOf_getElem hnd (idx + 1) (by omega)
    have hfc : findCut pi w bw = idx := by simp [findCut, hp1, hpo]
    simp only [hfc]
    exact ⟨by omega, hpos, by omega, Or.inl ha, hb⟩
  · have hp1 : pi.idxOf (tapBase w bw) = idx + 2 := by
      rw [← ha]; exact List.Nodup.idxOf_getElem hnd (idx + 2) (by omega)
    have hpo : pi.idxOf (tapBase w bw + 9) = idx + 1 := by
      rw [← hb]; exact List.Nodup.idxOf_getElem hnd (idx + 1) (by omega)
    have hp2 : pi.idxOf (tapBase w bw + 18) = idx := by
      rw [← hc]; exact List.Nodup.idxOf_getElem hnd idx (by omega)
    have hfc : findCut pi w bw = idx := by simp [findCut, hp1, hpo, hp2]
    simp only [hfc]
    exact ⟨by omega, hpos, by omega, Or.inr hc, hb⟩
def initPi (m : ℕ) : List ℕ :=
  0 :: (List.range m).flatMap (fun i => blkTemplate.map (fun x => 1 + blkLen * i + x))
lemma initPi_props (m : ℕ) (hm : 1 ≤ m) :
    let n := 1 + blkLen * m
    (initPi m).length = n ∧
    (initPi m).Perm (List.range n) ∧
    (initPi m).headD 0 = 0 ∧
    (initPi m).getLastD 0 = n - 1 ∧
    (∀ w < m, ∀ bw < 4,
      HasTriple (initPi m) (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18)) := by
  intro n
  have hlen_flat : ∀ k, ((List.range k).flatMap
      (fun i => blkTemplate.map (fun x => 1 + blkLen * i + x))).length = blkLen * k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_map, ih, blkTemplate_len]; dsimp only [blkLen]; omega
  have hlen : (initPi m).length = n := by
    simp only [initPi, List.length_cons, hlen_flat]; dsimp only [n]; omega
  have hnd : (initPi m).Nodup := by
    rw [initPi, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map]; rintro ⟨_, _, _, _, h⟩; omega
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => blkTemplate_nodup.map (fun a b h => by omega), ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne (fun i _ j _ hij => ?_)
      change List.Disjoint _ _; rw [List.disjoint_left]; intro z hz1 hz2
      simp only [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨x1, hx1, rfl⟩; rcases hz2 with ⟨x2, hx2, heq⟩
      have := blkTemplate_lt x1 hx1; have := blkTemplate_lt x2 hx2
      dsimp [blkLen] at heq; omega
  have hlt_all : ∀ z ∈ initPi m, z < n := by
    intro z hz; simp only [initPi, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.mem_map] at hz
    rcases hz with rfl | ⟨i, hi, x, hx, rfl⟩
    · dsimp [n, blkLen]; omega
    · have := blkTemplate_lt x hx
      have : blkLen * (i + 1) ≤ blkLen * m := Nat.mul_le_mul_left _ hi
      dsimp [n, blkLen] at *; omega
  have hperm : (initPi m).Perm (List.range n) := by
    refine ((List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun z => ⟨fun hz =>
      List.mem_range.mpr (hlt_all z hz), fun hz => ?_⟩)
    by_contra hnm
    have hsub : Finset.card (initPi m).toFinset < Finset.card (List.range n).toFinset :=
      Finset.card_lt_card ⟨fun x hx => List.mem_toFinset.mpr
        (List.mem_range.mpr (hlt_all x (List.mem_toFinset.mp hx))),
        fun h => hnm (List.mem_toFinset.mp (h (List.mem_toFinset.mpr hz)))⟩
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
        hlen, List.length_range] at hsub
    exact Nat.lt_irrefl _ hsub
  have hlast : (initPi m).getLastD 0 = n - 1 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [initPi, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hbt_ne : blkTemplate ≠ [] := by intro h; have := blkTemplate_len; rw [h] at this; cases this
    have hmap_ne : List.map (fun x => 1 + blkLen * m' + x) blkTemplate ≠ [] := by simp [hbt_ne]
    rw [show (0 :: (_ ++ List.map (fun x => 1 + blkLen * m' + x) blkTemplate)) =
        (0 :: _) ++ List.map (fun x => 1 + blkLen * m' + x) blkTemplate from rfl,
        List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hmap_ne,
        List.getLast?_map]
    have hbl : blkTemplate.getLast? = some 233 := by
      have := blkTemplate_last; rw [List.getLastD_eq_getLast?] at this
      cases h : blkTemplate.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hbt_ne
      | some v => rw [h] at this; exact congrArg some this
    rw [hbl]; dsimp [n, blkLen]; simp; omega
  have hget_blk : ∀ w (hw : w < m) j (hj : j < 234),
      (initPi m)[1 + blkLen * w + j]'(by rw [hlen]; dsimp [n, blkLen]; omega) =
        1 + blkLen * w + blkTemplate[j]'(by rw [blkTemplate_len]; exact hj) := by
    intro w hw j hj
    have hsp : List.range m = List.range w ++ (w :: (List.range (m - w - 1)).map (w + 1 + ·)) := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2; simp only [List.getElem_range]
      by_cases hkw : k < w
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hke : k = w
        · subst hke; simp
        · rcases Nat.exists_eq_add_of_lt (show w < k by omega) with ⟨d, rfl⟩
          simp [show w + d + 1 - w = d + 1 by omega]; omega
    let tail := (List.range m).flatMap (fun i => blkTemplate.map (fun x => 1 + blkLen * i + x))
    have hcons : (initPi m)[1 + blkLen * w + j]'(by rw [hlen]; dsimp [n, blkLen]; omega) =
        tail[blkLen * w + j]'(by rw [hlen_flat]; dsimp [blkLen]; omega) := by
      have hi : 1 + blkLen * w + j = (blkLen * w + j) + 1 := by omega
      simp only [initPi, hi, List.getElem_cons_succ]; rfl
    rw [hcons]
    let A := (List.range w).flatMap (fun i => blkTemplate.map (fun x => 1 + blkLen * i + x))
    let B := blkTemplate.map (fun x => 1 + blkLen * w + x)
    let C := ((List.range (m - w - 1)).map (w + 1 + ·)).flatMap
      (fun i => blkTemplate.map (fun x => 1 + blkLen * i + x))
    have htail : tail = A ++ (B ++ C) := by
      simp only [tail, hsp, List.flatMap_append, List.flatMap_cons, A, B, C]
    have hA : A.length = blkLen * w := hlen_flat w
    have hB : B.length = 234 := by simp [B, blkTemplate_len]
    have heq1 : tail[blkLen * w + j]'(by rw [hlen_flat]; dsimp [blkLen]; omega) =
        (A ++ (B ++ C))[blkLen * w + j]'(by rw [← htail, hlen_flat]; dsimp [blkLen]; omega) := by
      congr 1
    rw [heq1, List.getElem_append_right (by rw [hA]; omega)]
    simp only [hA, add_tsub_cancel_left]
    rw [List.getElem_append_left (by rw [hB]; exact hj)]; simp [B]
  have htrip : ∀ w < m, ∀ bw < 4,
      HasTriple (initPi m) (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18) := by
    intro w hw bw hbw
    let j0 := 208 + (10 + 4 * bw)
    have hj_lt : j0 + 2 < 234 := by dsimp [j0]; omega
    have t0 := blkTemplate_strand8_get (10 + 4 * bw) (by omega)
    have t1 := blkTemplate_strand8_get (10 + 4 * bw + 1) (by omega)
    have t2 := blkTemplate_strand8_get (10 + 4 * bw + 2) (by omega)
    refine ⟨1 + blkLen * w + j0, by rw [hlen]; dsimp [n, blkLen, j0]; omega, by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
    · have e1 : 1 + blkLen * w + j0 + 1 = 1 + blkLen * w + (208 + (10 + 4 * bw + 1)) := by dsimp [j0]; omega
      simp only [e1, hget_blk w hw (208 + (10 + 4 * bw + 1)) (by omega), t1, tapBase]; omega
    · rw [hget_blk w hw j0 (by omega)]; dsimp [j0, tapBase]; rw [t0]; omega
    · have e2 : 1 + blkLen * w + j0 + 2 = 1 + blkLen * w + (208 + (10 + 4 * bw + 2)) := by dsimp [j0]; omega
      simp only [e2, hget_blk w hw (208 + (10 + 4 * bw + 2)) (by omega), t2, tapBase]; omega
  exact ⟨hlen, hperm, rfl, hlast, htrip⟩
def applyEdges : List ℕ → (ℕ → ℕ) → List (ℕ × ℕ) → List ℕ
  | pi, _, [] => pi
  | pi, used, (u, v) :: es =>
      let bu := used u
      let bv := used v
      let used' := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w
      let pu := findCut pi u bu
      let pv := findCut pi v bv
      let pLo := min pu pv
      let pHi := max pu pv
      applyEdges (twoOpt pi pLo pHi) used' es
structure TapRec where
  u : ℕ
  bu : ℕ
  eu : ℕ
  v : ℕ
  bv : ℕ
  ev : ℕ
private lemma tapBase_disj {w1 b1 w2 b2 : ℕ} (h : (w1, b1) ≠ (w2, b2))
    (hb1 : b1 < 4) (hb2 : b2 < 4) :
    ∀ x ∈ ([tapBase w1 b1, tapBase w1 b1 + 9, tapBase w1 b1 + 18] : List ℕ),
    ∀ y ∈ ([tapBase w2 b2, tapBase w2 b2 + 9, tapBase w2 b2 + 18] : List ℕ), x ≠ y := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  have hne : w1 ≠ w2 ∨ b1 ≠ b2 := by
    by_cases hw : w1 = w2
    · exact Or.inr (fun hb => h (Prod.ext hw hb))
    · exact Or.inl hw
  dsimp only [tapBase, blkLen] at hx hy
  rcases hne with hw | hb <;> rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> omega
lemma applyEdges_spec {m : ℕ} (hm : 1 ≤ m) :
    ∀ (es : List (ℕ × ℕ)) (pi : List ℕ) (used : ℕ → ℕ),
      pi.length = 1 + blkLen * m →
      pi.Perm (List.range (1 + blkLen * m)) →
      pi.headD 0 = 0 →
      pi.getLastD 0 = blkLen * m →
      (∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) →
      (∀ w < m, used w + edgeDeg es w ≤ 4) →
      (∀ w < m, ∀ bw, used w ≤ bw → bw < 4 →
        HasTriple pi (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18)) →
      let pi' := applyEdges pi used es
      pi'.length = 1 + blkLen * m ∧
      pi'.Perm (List.range (1 + blkLen * m)) ∧
      pi'.headD 0 = 0 ∧
      pi'.getLastD 0 = blkLen * m ∧
      ∃ recs : List TapRec,
        recs.length = es.length ∧
        (∀ i (hi : i < es.length),
          let r := recs.getD i ⟨0, 0, 0, 0, 0, 0⟩
          r.u = es[i].1 ∧ r.v = es[i].2 ∧
          used r.u ≤ r.bu ∧ r.bu < 4 ∧ used r.v ≤ r.bv ∧ r.bv < 4 ∧
          (r.eu = tapBase r.u r.bu ∨ r.eu = tapBase r.u r.bu + 18) ∧
          (r.ev = tapBase r.v r.bv ∨ r.ev = tapBase r.v r.bv + 18)) ∧
        (∀ i < recs.length, ∀ j < recs.length, i ≠ j →
          let ri := recs.getD i ⟨0, 0, 0, 0, 0, 0⟩
          let rj := recs.getD j ⟨0, 0, 0, 0, 0, 0⟩
          (ri.u, ri.bu) ≠ (rj.u, rj.bu) ∧
          (ri.u, ri.bu) ≠ (rj.v, rj.bv) ∧
          (ri.v, ri.bv) ≠ (rj.u, rj.bu) ∧
          (ri.v, ri.bv) ≠ (rj.v, rj.bv)) ∧
        pathEdges pi' + Multiset.ofList (recs.flatMap fun r =>
            [s(r.eu, tapBase r.u r.bu + 9), s(r.ev, tapBase r.v r.bv + 9)]) =
          pathEdges pi + Multiset.ofList (recs.flatMap fun r =>
            [s(r.eu, r.ev), s(tapBase r.u r.bu + 9, tapBase r.v r.bv + 9)])
  | [], pi, _, hlen, hperm, hh, hl, _, _, _ =>
      ⟨hlen, hperm, hh, hl, [], rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
       fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
  | (u, v) :: es, pi, used, hlen, hperm, hh, hl, he_ok, hdeg, htrip => by
      obtain ⟨hu, hv, huv⟩ := he_ok (u, v) List.mem_cons_self
      have hdu := hdeg u hu; have hdv := hdeg v hv
      have hbu : used u < 4 := by
        simp only [edgeDeg, List.countP_cons, beq_self_eq_true, ↓reduceIte] at hdu; omega
      have hbv : used v < 4 := by
        simp only [edgeDeg, List.countP_cons, beq_self_eq_true, ↓reduceIte] at hdv; omega
      have hnd : pi.Nodup := hperm.nodup_iff.mpr List.nodup_range
      set pu := findCut pi u (used u)
      set pv := findCut pi v (used v)
      obtain ⟨hpu_lt, hpu_pos, hpu_hi, hpu_e, hpu_o⟩ :=
        findCut_spec hnd (htrip u hu (used u) le_rfl hbu)
      obtain ⟨hpv_lt, hpv_pos, hpv_hi, hpv_e, hpv_o⟩ :=
        findCut_spec hnd (htrip v hv (used v) le_rfl hbv)
      have hmu1 : pi[pu] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
        rcases hpu_e with h | h <;> rw [h] <;> simp
      have hmu2 : pi[pu + 1] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
        rw [hpu_o]; simp
      have hmv1 : pi[pv] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
        rcases hpv_e with h | h <;> rw [h] <;> simp
      have hmv2 : pi[pv + 1] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
        rw [hpv_o]; simp
      have hsep : pu + 1 < pv ∨ pv + 1 < pu := by
        have hdis := tapBase_disj (w1 := u) (b1 := used u) (w2 := v) (b2 := used v)
          (fun h => huv (congrArg Prod.fst h)) hbu hbv
        have ne00 : pu ≠ pv := fun e => hdis pi[pu] hmu1 pi[pv] hmv1 (by simp only [e])
        have ne10 : pu + 1 ≠ pv := fun e => hdis pi[pu + 1] hmu2 pi[pv] hmv1 (by simp only [e])
        have ne01 : pu ≠ pv + 1 := fun e => hdis pi[pu] hmu1 pi[pv + 1] hmv2 (by simp only [e])
        omega
      set pLo := min pu pv
      set pHi := max pu pv
      have to1 : 0 < pLo := by omega
      have to2 : pLo + 1 < pHi := by omega
      have to3 : pHi + 1 < pi.length := by omega
      obtain ⟨hlen1, hperm1, hh1, hl1, hedges1⟩ := twoOpt_props to1 to2 to3
      let used' : ℕ → ℕ := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w
      have hdeg' : ∀ w < m, used' w + edgeDeg es w ≤ 4 := by
        intro w hw; have hdw := hdeg w hw
        simp only [used', edgeDeg, List.countP_cons] at hdw ⊢
        have cu : (if (u == w) = true then 1 else 0) = (if w = u then 1 else 0) := by
          by_cases h : w = u
          · rw [if_pos (beq_iff_eq.mpr h.symm), if_pos h]
          · rw [if_neg (fun e => h (beq_iff_eq.mp e).symm), if_neg h]
        have cv : (if (v == w) = true then 1 else 0) = (if w = v then 1 else 0) := by
          by_cases h : w = v
          · rw [if_pos (beq_iff_eq.mpr h.symm), if_pos h]
          · rw [if_neg (fun e => h (beq_iff_eq.mp e).symm), if_neg h]
        omega
      have htrip' : ∀ w < m, ∀ bw, used' w ≤ bw → bw < 4 →
          HasTriple (twoOpt pi pLo pHi) (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18) := by
        clear * - hbu hbv hnd htrip hpu_lt hpv_lt hpu_e hpu_o hpv_e hpv_o hsep to1 to2 to3 hmu1 hmu2 hmv1 hmv2
        intro w hw bw hbw1 hbw2
        have hnu : (w, bw) ≠ (u, used u) := by
          rw [ne_eq, Prod.mk.injEq]; rintro ⟨he1, he2⟩; subst he1; subst he2
          dsimp only [used'] at hbw1; simp only [↓reduceIte] at hbw1; omega
        have hnv : (w, bw) ≠ (v, used v) := by
          rw [ne_eq, Prod.mk.injEq]; rintro ⟨he1, he2⟩; subst he1; subst he2
          dsimp only [used'] at hbw1; simp only [↓reduceIte] at hbw1; omega
        refine hasTriple_twoOpt to1 to2 to3 hnd (htrip w hw bw (by dsimp [used'] at hbw1; omega) hbw2) ?_
        intro x hx
        have du := tapBase_disj hnu hbw2 hbu x hx
        have dv := tapBase_disj hnv hbw2 hbv x hx
        rcases hsep with hlt | hgt
        · have eL : pLo = pu := Nat.min_eq_left (by omega)
          have eH : pHi = pv := Nat.max_eq_right (by omega)
          simp only [eL, eH]
          exact ⟨du _ hmu1, du _ hmu2, dv _ hmv1, dv _ hmv2⟩
        · have eL : pLo = pv := Nat.min_eq_right (by omega)
          have eH : pHi = pu := Nat.max_eq_left (by omega)
          simp only [eL, eH]
          exact ⟨dv _ hmv1, dv _ hmv2, du _ hmu1, du _ hmu2⟩
      obtain ⟨hlen2, hperm2, hh2, hl2, recs, hrlen, hri, hrdisj, hredges⟩ :=
        applyEdges_spec hm es (twoOpt pi pLo pHi) used' (hlen1.trans hlen) (hperm1.trans hperm)
          (hh1.trans hh) (hl1.trans hl) (fun e he => he_ok e (List.mem_cons_of_mem _ he))
          hdeg' htrip'
      let r0 : TapRec := { u := u, bu := used u, eu := pi[pu], v := v, bv := used v, ev := pi[pv] }
      have he1_r0 : pathEdges (twoOpt pi pLo pHi) +
          ({s(r0.eu, tapBase r0.u r0.bu + 9), s(r0.ev, tapBase r0.v r0.bv + 9)} : Multiset (Sym2 ℕ)) =
          pathEdges pi +
          ({s(r0.eu, r0.ev), s(tapBase r0.u r0.bu + 9, tapBase r0.v r0.bv + 9)} : Multiset (Sym2 ℕ)) := by
        have eq_idx : ∀ {i j : ℕ} (hi : i < pi.length) (hj : j < pi.length), i = j → pi[i] = pi[j] :=
          fun _ _ h => by subst h; rfl
        rcases hsep with hlt | hgt
        · have eL : pLo = pu := Nat.min_eq_left (by omega)
          have eH : pHi = pv := Nat.max_eq_right (by omega)
          rw [eq_idx (by omega) (by omega) eL,
              eq_idx (by omega) (by omega) (show pLo + 1 = pu + 1 by omega),
              eq_idx (by omega) (by omega) eH,
              eq_idx (by omega) (by omega) (show pHi + 1 = pv + 1 by omega),
              hpu_o, hpv_o] at hedges1
          exact hedges1
        · have eL : pLo = pv := Nat.min_eq_right (by omega)
          have eH : pHi = pu := Nat.max_eq_left (by omega)
          rw [eq_idx (by omega) (by omega) eL,
              eq_idx (by omega) (by omega) (show pLo + 1 = pv + 1 by omega),
              eq_idx (by omega) (by omega) eH,
              eq_idx (by omega) (by omega) (show pHi + 1 = pu + 1 by omega),
              hpu_o, hpv_o] at hedges1
          dsimp only [r0]
          rw [Sym2.eq_swap (a := pi[pu]) (b := pi[pv]),
              Sym2.eq_swap (a := tapBase u (used u) + 9) (b := tapBase v (used v) + 9),
              Multiset.pair_comm (s(pi[pu], tapBase u (used u) + 9))]
          exact hedges1
      refine ⟨hlen2, hperm2, hh2, hl2, r0 :: recs, by simp [hrlen], ?_, ?_, ?_⟩
      · intro i hi; cases i with
        | zero => exact ⟨rfl, rfl, le_rfl, hbu, le_rfl, hbv, hpu_e, hpv_e⟩
        | succ j =>
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hri j (Nat.lt_of_succ_lt_succ hi)
          have hle_u : ∀ w, used w ≤ used' w := fun w => by dsimp [used']; omega
          exact ⟨a1, a2, le_trans (hle_u _) a3, a4, le_trans (hle_u _) a5, a6, a7, a8⟩
      · have hfresh : ∀ j (hj : j < recs.length),
            let rj := recs.getD j ⟨0, 0, 0, 0, 0, 0⟩
            (r0.u, r0.bu) ≠ (rj.u, rj.bu) ∧
            (r0.u, r0.bu) ≠ (rj.v, rj.bv) ∧
            (r0.v, r0.bv) ≠ (rj.u, rj.bu) ∧
            (r0.v, r0.bv) ≠ (rj.v, rj.bv) := by
          intro j hj; dsimp only
          obtain ⟨_, _, ule, _, vle, _, _, _⟩ := hri j (hrlen ▸ hj)
          have hu_lt : used u < used' u := by simp [used']
          have hv_lt : used v < used' v := by simp [used']
          dsimp only [r0]
          exact ⟨by rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; rw [← h1] at ule; omega,
                 by rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; rw [← h1] at vle; omega,
                 by rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; rw [← h1] at ule; omega,
                 by rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; rw [← h1] at vle; omega⟩
        intro i hi j hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j' => exact hfresh j' (Nat.lt_of_succ_lt_succ hj)
        | succ i' =>
          cases j with
          | zero =>
            obtain ⟨f1, f2, f3, f4⟩ := hfresh i' (Nat.lt_of_succ_lt_succ hi)
            exact ⟨f1.symm, f3.symm, f2.symm, f4.symm⟩
          | succ j' =>
            exact hrdisj i' (Nat.lt_of_succ_lt_succ hi) j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · simp only [List.flatMap_cons, ← Multiset.coe_add]
        calc pathEdges (applyEdges (twoOpt pi pLo pHi) used' es) +
              (Multiset.ofList [s(r0.eu, tapBase r0.u r0.bu + 9), s(r0.ev, tapBase r0.v r0.bv + 9)] +
               Multiset.ofList (recs.flatMap _))
            = (pathEdges (applyEdges (twoOpt pi pLo pHi) used' es) +
               Multiset.ofList (recs.flatMap _)) +
              {s(r0.eu, tapBase r0.u r0.bu + 9), s(r0.ev, tapBase r0.v r0.bv + 9)} := by
                change _ + ({_, _} + _) = _; ac_rfl
          _ = (pathEdges (twoOpt pi pLo pHi) +
               {s(r0.eu, tapBase r0.u r0.bu + 9), s(r0.ev, tapBase r0.v r0.bv + 9)}) +
              Multiset.ofList (recs.flatMap _) := by rw [hredges]; ac_rfl
          _ = pathEdges pi +
              (Multiset.ofList [s(r0.eu, r0.ev), s(tapBase r0.u r0.bu + 9, tapBase r0.v r0.bv + 9)] +
               Multiset.ofList (recs.flatMap _)) := by
                rw [he1_r0]; change _ = _ + ({_, _} + _); ac_rfl
private lemma bne_telescope (y : ℕ → Bool) (a : ℕ) (step : ℕ) :
    ∀ len : ℕ, (if y a != y (a + step * len) then 1 else 0) ≤
      ∑ k ∈ Finset.range len, (if y (a + step * k) != y (a + step * (k + 1)) then 1 else 0)
  | 0 => by simp
  | len + 1 => by
    rw [Finset.sum_range_succ]
    have ih := bne_telescope y a step len
    have tri : ∀ (p q r : Bool),
        (if p != r then 1 else 0) ≤ (if p != q then 1 else 0) + (if q != r then 1 else 0) := by
      intro p q r; cases p <;> cases q <;> cases r <;> decide
    exact le_trans (tri (y a) (y (a + step * len)) (y (a + step * (len + 1)))) (by omega)
lemma block_rigidity (y : ℕ → Bool) (sel : Fin 4 → Bool) :
    ∃ s : Bool,
      (if y 0 != y 1 then 1 else 0) +
      (if y 6 != y 8 then 1 else 0) +
      (∑ b : Fin 4,
        ((if y (8 + 9 * (10 + 4 * b.1 + if sel b then 2 else 0)) != s then 1 else 0) +
         (if y (8 + 9 * (10 + 4 * b.1 + 1)) != s then 1 else 0))) ≤
      (∑ k ∈ Finset.range 233, (if y k != y (k + 1) then 1 else 0)) +
      (∑ r ∈ Finset.range 8, ∑ k ∈ Finset.range 25,
        (if y (r + 9 * k) != y (r + 9 * (k + 1)) then 1 else 0)) := by
  by_cases hex : ∃ q : Fin 10, ∀ r < 8, y (9 * q.1 + r) = y (9 * q.1)
  · obtain ⟨q, hq⟩ := hex
    refine ⟨y (9 * q.1), ?_⟩
    have path_bound : ∀ (r k : ℕ), r < 8 → q.1 ≤ k → k ≤ 25 →
        (if y (8 + 9 * k) != y (9 * q.1) then 1 else 0) ≤
          (∑ j ∈ Finset.Ico (9 * k + r) (9 * k + 8), (if y j != y (j + 1) then 1 else 0)) +
          (∑ j ∈ Finset.range 25, (if y (r + 9 * j) != y (r + 9 * (j + 1)) then 1 else 0)) := by
      intro r k hr hqk hk25
      have h1 : (if y (9 * k + r) != y (8 + 9 * k) then 1 else 0) ≤
          ∑ j ∈ Finset.Ico (9 * k + r) (9 * k + 8), (if y j != y (j + 1) then 1 else 0) := by
        have ht := bne_telescope y (9 * k + r) 1 (8 - r)
        simp only [one_mul, show 9 * k + r + (8 - r) = 8 + 9 * k by omega] at ht
        refine le_trans ht ?_
        rw [Finset.sum_Ico_eq_sum_range, show 9 * k + 8 - (9 * k + r) = 8 - r by omega]
        exact Finset.sum_le_sum (fun j _ => by
          simp only [show 9 * k + r + (j + 1) = 9 * k + r + j + 1 by omega]; exact le_rfl)
      have h2 : (if y (9 * q.1 + r) != y (9 * k + r) then 1 else 0) ≤
          ∑ j ∈ Finset.range 25, (if y (r + 9 * j) != y (r + 9 * (j + 1)) then 1 else 0) := by
        have ht := bne_telescope y (r + 9 * q.1) 9 (k - q.1)
        have he2 : r + 9 * q.1 + 9 * (k - q.1) = 9 * k + r := by omega
        have he1 : r + 9 * q.1 = 9 * q.1 + r := by omega
        rw [he2, he1] at ht
        refine le_trans ht ?_
        have hsub : Finset.Ico q.1 k ⊆ Finset.range 25 := fun j hj => by
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        calc _ = ∑ j ∈ Finset.Ico q.1 k, (if y (r + 9 * j) != y (r + 9 * (j + 1)) then 1 else 0) := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have a1 : r + 9 * (q.1 + j) = 9 * q.1 + r + 9 * j := by ring
              have a2 : r + 9 * (q.1 + j + 1) = 9 * q.1 + r + 9 * (j + 1) := by ring
              rw [a1, a2]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      rw [hq r hr] at h2
      have tri : ∀ (a b c : Bool),
          (if c != a then 1 else 0) ≤ (if b != c then 1 else 0) + (if a != b then 1 else 0) := by
        intro a b c; cases a <;> cases b <;> cases c <;> decide
      have := tri (y (9 * q.1)) (y (9 * k + r)) (y (8 + 9 * k))
      omega
    let ke (b : Fin 4) : ℕ := 10 + 4 * b.1 + if sel b then 2 else 0
    let ko (b : Fin 4) : ℕ := 10 + 4 * b.1 + 1
    have hke : ∀ b : Fin 4, q.1 ≤ ke b ∧ ke b ≤ 25 := fun b => by
      dsimp [ke]; have := q.2; have := b.2; split <;> omega
    have hko : ∀ b : Fin 4, q.1 ≤ ko b ∧ ko b ≤ 25 := fun b => by
      dsimp [ko]; have := q.2; have := b.2; omega
    have hbnd_all : ∀ b : Fin 4,
        (if y (8 + 9 * ke b) != y (9 * q.1) then 1 else 0) +
        (if y (8 + 9 * ko b) != y (9 * q.1) then 1 else 0) ≤
          (∑ j ∈ Finset.Ico (9 * ke b + 2 * b.1) (9 * ke b + 8), (if y j != y (j + 1) then 1 else 0)) +
          (∑ j ∈ Finset.Ico (9 * ko b + (2 * b.1 + 1)) (9 * ko b + 8), (if y j != y (j + 1) then 1 else 0)) +
          ((∑ j ∈ Finset.range 25, (if y (2 * b.1 + 9 * j) != y (2 * b.1 + 9 * (j + 1)) then 1 else 0)) +
           (∑ j ∈ Finset.range 25, (if y (2 * b.1 + 1 + 9 * j) != y (2 * b.1 + 1 + 9 * (j + 1)) then 1 else 0))) := by
      intro b
      have p1 := path_bound (2 * b.1) (ke b) (by omega) (hke b).1 (hke b).2
      have p2 := path_bound (2 * b.1 + 1) (ko b) (by omega) (hko b).1 (hko b).2
      omega
    have hsum_tap := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hbnd_all b)
    have hred_sum :
        (if y 0 != y 1 then 1 else 0) + (if y 6 != y 8 then 1 else 0) +
        ∑ b : Fin 4,
          ((∑ j ∈ Finset.Ico (9 * ke b + 2 * b.1) (9 * ke b + 8), (if y j != y (j + 1) then 1 else 0)) +
           (∑ j ∈ Finset.Ico (9 * ko b + (2 * b.1 + 1)) (9 * ko b + 8), (if y j != y (j + 1) then 1 else 0))) ≤
        ∑ k ∈ Finset.range 233, (if y k != y (k + 1) then 1 else 0) := by
      let rowSum (row : ℕ) : ℕ :=
        ∑ j ∈ Finset.Ico (9 * row) (9 * row + 8), (if y j != y (j + 1) then 1 else 0)
      have hrows : ∑ row ∈ Finset.range 25, rowSum row ≤
          ∑ k ∈ Finset.range 233, (if y k != y (k + 1) then 1 else 0) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset (fun j hj => ?_)
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hj ⊢
          rcases hj with ⟨row, hrow, _, hhi⟩; omega
        · intro r1 _ r2 _ hne
          change Disjoint (Finset.Ico _ _) (Finset.Ico _ _)
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_Ico] at hj1 hj2; omega
      have h0_le : (if y 0 != y 1 then 1 else 0) + (if y 6 != y 8 then 1 else 0) ≤ rowSum 0 := by
        have htri : (if (y 6 != y 8) = true then 1 else 0) ≤
            (if (y 6 != y 7) = true then 1 else 0) + (if (y 7 != y 8) = true then 1 else 0) := by
          cases y 6 <;> cases y 7 <;> cases y 8 <;> decide
        have hsub : ({0, 6, 7} : Finset ℕ) ⊆ Finset.Ico 0 8 := by decide
        have hsum3 := Finset.sum_le_sum_of_subset
          (f := fun j => if (y j != y (j + 1)) = true then 1 else 0) hsub
        rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({6, 7} : Finset ℕ)),
            Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)),
            Finset.sum_singleton] at hsum3
        have hr0 : rowSum 0 = ∑ j ∈ Finset.Ico 0 8, (if (y j != y (j + 1)) = true then 1 else 0) := rfl
        rw [hr0]; exact le_trans (Nat.add_le_add_left htri _) hsum3
      have hke_le : ∀ b : Fin 4,
          ∑ j ∈ Finset.Ico (9 * ke b + 2 * b.1) (9 * ke b + 8), (if y j != y (j + 1) then 1 else 0) ≤
            rowSum (ke b) := fun b =>
        Finset.sum_le_sum_of_subset (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
      have hko_le : ∀ b : Fin 4,
          ∑ j ∈ Finset.Ico (9 * ko b + (2 * b.1 + 1)) (9 * ko b + 8), (if y j != y (j + 1) then 1 else 0) ≤
            rowSum (ko b) := fun b =>
        Finset.sum_le_sum_of_subset (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
      have hke_24 : ∀ b : Fin 4, 10 ≤ ke b ∧ ke b ≤ 24 ∧ ke b % 2 = 0 := fun b => by
        dsimp [ke]; have := b.2; split <;> omega
      have hko_24 : ∀ b : Fin 4, 11 ≤ ko b ∧ ko b ≤ 23 ∧ ko b % 2 = 1 := fun b => by
        dsimp [ko]; have := b.2; omega
      let Srows : Finset ℕ := insert 0
        (Finset.univ.image ke ∪ Finset.univ.image ko)
      have hS_sub : Srows ⊆ Finset.range 25 := by
        intro x hx; simp only [Srows, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
        rcases hx with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
        · omega
        · exact Nat.lt_succ_of_le (hke_24 b).2.1
        · exact lt_trans (Nat.lt_succ_of_le (hko_24 b).2.1) (by omega)
      have hke_inj : Function.Injective ke := fun b1 b2 h => by
        apply Fin.ext; dsimp [ke] at h; have := b1.2; have := b2.2
        revert h; split <;> split <;> omega
      have hko_inj : Function.Injective ko := fun b1 b2 h => by
        apply Fin.ext; dsimp [ko] at h; omega
      have hdis_eo : Disjoint (Finset.univ.image ke) (Finset.univ.image ko) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨b1, rfl⟩; rcases hx2 with ⟨b2, he⟩
        have := (hke_24 b1).2.2; have := (hko_24 b2).2.2; omega
      have h0_nm : (0 : ℕ) ∉ Finset.univ.image ke ∪ Finset.univ.image ko := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
        exact ⟨fun ⟨b, h⟩ => by have := (hke_24 b).1; omega,
               fun ⟨b, h⟩ => by have := (hko_24 b).1; omega⟩
      have hS_eq : ∑ x ∈ Srows, rowSum x =
          rowSum 0 + ∑ b : Fin 4, (rowSum (ke b) + rowSum (ko b)) := by
        simp only [Srows, Finset.sum_insert h0_nm, Finset.sum_union hdis_eo,
          Finset.sum_image (fun a _ b _ h => hke_inj h),
          Finset.sum_image (fun a _ b _ h => hko_inj h), Finset.sum_add_distrib]
      calc _ ≤ rowSum 0 + ∑ b : Fin 4, (rowSum (ke b) + rowSum (ko b)) :=
            Nat.add_le_add h0_le (Finset.sum_le_sum fun b _ => Nat.add_le_add (hke_le b) (hko_le b))
        _ = ∑ x ∈ Srows, rowSum x := hS_eq.symm
        _ ≤ ∑ row ∈ Finset.range 25, rowSum row := Finset.sum_le_sum_of_subset hS_sub
        _ ≤ _ := hrows
    have hblue_sum :
        ∑ b : Fin 4,
          ((∑ j ∈ Finset.range 25, (if y (2 * b.1 + 9 * j) != y (2 * b.1 + 9 * (j + 1)) then 1 else 0)) +
           (∑ j ∈ Finset.range 25, (if y (2 * b.1 + 1 + 9 * j) != y (2 * b.1 + 1 + 9 * (j + 1)) then 1 else 0))) =
        ∑ r ∈ Finset.range 8, ∑ j ∈ Finset.range 25,
          (if y (r + 9 * j) != y (r + 9 * (j + 1)) then 1 else 0) := by
      let g (r : ℕ) : ℕ := ∑ j ∈ Finset.range 25, (if y (r + 9 * j) != y (r + 9 * (j + 1)) then 1 else 0)
      change ∑ b : Fin 4, (g (2 * b.1) + g (2 * b.1 + 1)) = ∑ r ∈ Finset.range 8, g r
      simp [Fin.sum_univ_four, Finset.sum_range_succ]; ring
    have hst' := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hbnd_all b
    rw [← hblue_sum]
    refine le_trans (Nat.add_le_add_left hst'
      ((if (y 0 != y 1) = true then 1 else 0) + (if (y 6 != y 8) = true then 1 else 0))) ?_
    rw [Finset.sum_add_distrib, ← Nat.add_assoc]; exact Nat.add_le_add_right hred_sum _
  ·
    refine ⟨y 0, ?_⟩
    have hrow_ge1 : ∀ q ∈ Finset.range 10,
        1 ≤ ∑ j ∈ Finset.Ico (9 * q) (9 * q + 7), (if y j != y (j + 1) then 1 else 0) := by
      intro q hq; simp only [Finset.mem_range] at hq
      have hnc : ¬ ∀ r < 8, y (9 * q + r) = y (9 * q) := fun h => hex ⟨⟨q, hq⟩, h⟩
      push Not at hnc; obtain ⟨r, hr, hne⟩ := hnc
      have ht := bne_telescope y (9 * q) 1 r
      simp only [one_mul] at ht
      have h1 : (if y (9 * q) != y (9 * q + r) then 1 else 0) = 1 := by
        simp [bne_iff_ne, Ne.symm hne]
      rw [h1] at ht
      refine le_trans ht ?_
      rw [Finset.sum_Ico_eq_sum_range, show 9 * q + 7 - 9 * q = 7 by omega]
      refine le_trans (Finset.sum_le_sum (fun j _ => by
        simp only [show 9 * q + (j + 1) = 9 * q + j + 1 by omega]; exact le_rfl)) ?_
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h10 : 10 ≤ ∑ k ∈ Finset.range 233, (if y k != y (k + 1) then 1 else 0) := by
      calc 10 = ∑ _ ∈ Finset.range 10, 1 := by simp
        _ ≤ ∑ q ∈ Finset.range 10,
              ∑ j ∈ Finset.Ico (9 * q) (9 * q + 7), (if y j != y (j + 1) then 1 else 0) :=
            Finset.sum_le_sum hrow_ge1
        _ = ∑ j ∈ (Finset.range 10).biUnion (fun q => Finset.Ico (9 * q) (9 * q + 7)),
              (if y j != y (j + 1) then 1 else 0) := by
            rw [Finset.sum_biUnion]
            intro q1 _ q2 _ hne; change Disjoint (Finset.Ico _ _) (Finset.Ico _ _)
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_Ico] at h1 h2; omega
        _ ≤ _ := Finset.sum_le_sum_of_subset (fun j hj => by
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hj ⊢
            rcases hj with ⟨q, hq, _, hhi⟩; omega)
    have hlhs : (if y 0 != y 1 then 1 else 0) + (if y 6 != y 8 then 1 else 0) +
        ∑ b : Fin 4,
          ((if y (8 + 9 * (10 + 4 * b.1 + if sel b then 2 else 0)) != y 0 then 1 else 0) +
           (if y (8 + 9 * (10 + 4 * b.1 + 1)) != y 0 then 1 else 0)) ≤ 10 := by
      have h0 : (if y 0 != y 1 then 1 else 0) ≤ 1 := by split <;> omega
      have h6 : (if y 6 != y 8 then 1 else 0) ≤ 1 := by split <;> omega
      have hb : ∑ b : Fin 4,
          ((if y (8 + 9 * (10 + 4 * b.1 + if sel b then 2 else 0)) != y 0 then 1 else 0) +
           (if y (8 + 9 * (10 + 4 * b.1 + 1)) != y 0 then 1 else 0)) ≤ ∑ _ : Fin 4, 2 :=
        Finset.sum_le_sum fun b _ => by
          have c1 : (if y (8 + 9 * (10 + 4 * b.1 + if sel b then 2 else 0)) != y 0 then 1 else 0) ≤ 1 := by
            cases (y (8 + 9 * (10 + 4 * b.1 + if sel b then 2 else 0)) != y 0) <;> decide
          have c2 : (if y (8 + 9 * (10 + 4 * b.1 + 1)) != y 0 then 1 else 0) ≤ 1 := by
            cases (y (8 + 9 * (10 + 4 * b.1 + 1)) != y 0) <;> decide
          omega
      have h8 : (∑ _ : Fin 4, 2) = 8 := by decide
      omega
    omega
lemma maxCut_iff_listCost {m : ℕ} (hm : 1 ≤ m) (es : List (ℕ × ℕ)) (target : ℕ)
    (he_ok : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2)
    (hdeg : ∀ w < m, edgeDeg es w ≤ 4)
    (htgt : target ≤ m + es.length) :
    (∃ S : ℕ → Bool, target ≤ edgeCut es S) ↔
      ∃ B : ℕ → Bool, listCost (applyEdges (initPi m) (fun _ => 0) es) B ≤
        m + es.length - target := by
  obtain ⟨hi_len, hi_perm, hi_head, hi_last, hi_trip⟩ := initPi_props m hm
  obtain ⟨hp_len, hp_perm, hp_head, hp_last, recs, hr_len, hr_i, hr_disj, hr_edges⟩ :=
    applyEdges_spec hm es (initPi m) (fun _ => 0) hi_len hi_perm hi_head
      (by simpa using hi_last) he_ok (by simpa using hdeg) (fun w hw bw _ hbw => hi_trip w hw bw hbw)
  set pi := applyEdges (initPi m) (fun _ => 0) es
  set n := 1 + blkLen * m
  let cutBool (B : ℕ → Bool) : Sym2 ℕ → Bool :=
    Sym2.lift ⟨fun a b => B a != B b, fun a b => by dsimp only; cases B a <;> cases B b <;> rfl⟩
  let mCut (B : ℕ → Bool) (M : Multiset (Sym2 ℕ)) : ℕ :=
    Multiset.card (Multiset.filter (fun e => cutBool B e = true) M)
  have hmCut_add : ∀ B M1 M2, mCut B (M1 + M2) = mCut B M1 + mCut B M2 := fun B M1 M2 => by
    simp [mCut, Multiset.filter_add]
  have hmCut_pair : ∀ B a b, mCut B {s(a, b)} = if B a != B b then 1 else 0 := fun B a b => by
    dsimp only [mCut]; rw [Multiset.filter_singleton]
    have hcb : cutBool B s(a, b) = (B a != B b) := rfl
    by_cases h : (B a != B b) = true <;> simp [hcb, h]
  let rg (i : ℕ) : TapRec := recs.getD i ⟨0, 0, 0, 0, 0, 0⟩
  have hpi_eq : ∀ B : ℕ → Bool,
      pathCut pi B +
        ∑ i ∈ Finset.range recs.length,
          ((if B (rg i).eu != B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0) +
           (if B (rg i).ev != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) =
      pathCut (initPi m) B +
        ∑ i ∈ Finset.range recs.length,
          ((if B (rg i).eu != B (rg i).ev then 1 else 0) +
           (if B (tapBase (rg i).u (rg i).bu + 9) != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) := by
    intro B
    have hfl : ∀ (rs : List TapRec) (f1 f2 f3 f4 : TapRec → ℕ),
        mCut B (Multiset.ofList (rs.flatMap fun r => [s(f1 r, f2 r), s(f3 r, f4 r)])) =
          ∑ i ∈ Finset.range rs.length,
            ((if B (f1 (rs.getD i ⟨0, 0, 0, 0, 0, 0⟩)) != B (f2 (rs.getD i ⟨0, 0, 0, 0, 0, 0⟩)) then 1 else 0) +
             (if B (f3 (rs.getD i ⟨0, 0, 0, 0, 0, 0⟩)) != B (f4 (rs.getD i ⟨0, 0, 0, 0, 0, 0⟩)) then 1 else 0)) := by
      intro rs f1 f2 f3 f4; induction rs with
      | nil => simp [mCut]
      | cons r rs ih =>
        rw [List.flatMap_cons, show ([s(f1 r, f2 r), s(f3 r, f4 r)] : List (Sym2 ℕ)) =
            [s(f1 r, f2 r)] ++ [s(f3 r, f4 r)] from rfl,
            ← Multiset.coe_add, ← Multiset.coe_add, hmCut_add, hmCut_add]
        change mCut B {s(f1 r, f2 r)} + mCut B {s(f3 r, f4 r)} + _ = _
        rw [hmCut_pair, hmCut_pair, ih, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
    have hc := congrArg (mCut B) hr_edges
    simp only [hmCut_add] at hc
    have hp1 : mCut B (pathEdges pi) = pathCut pi B := (pathCut_eq_edges pi B).symm
    have hp2 : mCut B (pathEdges (initPi m)) = pathCut (initPi m) B := (pathCut_eq_edges (initPi m) B).symm
    rw [hp1, hp2, hfl, hfl] at hc
    exact hc
  have hinit_decomp : ∀ k : ℕ, 1 ≤ k →
      pathEdges (initPi k) =
        ({s(0, 2)} : Multiset (Sym2 ℕ)) +
        Multiset.ofList ((List.range (k - 1)).map
          (fun i => s(1 + blkLen * i + 233, 1 + blkLen * (i + 1) + 1))) +
        Multiset.ofList ((List.range k).flatMap (fun i =>
          (adjPairs blkTemplate).map (fun p => s(1 + blkLen * i + p.1, 1 + blkLen * i + p.2)))) := by
    have hmap_adj : ∀ (l : List ℕ) (f : ℕ → ℕ),
        adjPairs (l.map f) = (adjPairs l).map (fun p => (f p.1, f p.2)) := by
      intro l f; induction l with
      | nil => rfl
      | cons a as ihl => cases as with
        | nil => rfl
        | cons b bs =>
          change (f a, f b) :: adjPairs ((b :: bs).map f) =
            (f a, f b) :: (adjPairs (b :: bs)).map (fun p => (f p.1, f p.2))
          rw [ihl]
    have hbt_cons : ∃ ts, blkTemplate = 1 :: ts := by
      cases h : blkTemplate with
      | nil => have := blkTemplate_len; rw [h] at this; cases this
      | cons x xs => have := blkTemplate_head; rw [h] at this; exact ⟨xs, congrArg (· :: xs) this⟩
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk; induction d with
    | zero =>
      rcases hbt_cons with ⟨ts, hts⟩
      simp only [Nat.zero_add, initPi, List.range_one, List.flatMap_singleton, Nat.sub_self,
        List.range_zero, List.map_nil, Multiset.coe_nil, add_zero, Nat.mul_zero]
      have hhd : (blkTemplate.map (fun x => 1 + 0 + x)).head? = some 2 := by rw [hts]; rfl
      have h0 : pathEdges (0 :: blkTemplate.map (fun x => 1 + 0 + x)) =
          pathEdges [0] + pathEdges (blkTemplate.map (fun x => 1 + 0 + x)) + {s(0, 2)} :=
        pathEdges_append_ne (xs := [0]) rfl hhd
      rw [h0, show pathEdges [0] = 0 from rfl, zero_add, add_comm]
      unfold pathEdges; rw [hmap_adj, List.map_map]; rfl
    | succ d ih =>
      have hlast_prev : (initPi (d + 1)).getLast? = some (1 + blkLen * d + 233) := by
        have hp := (initPi_props (d + 1) (by omega)).2.2.2.1
        have hne : initPi (d + 1) ≠ [] := by simp [initPi]
        rw [List.getLastD_eq_getLast?] at hp
        cases h : (initPi (d + 1)).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
        | some v => rw [h] at hp; refine congrArg some ?_; dsimp [blkLen] at hp ⊢; omega
      have happ : initPi (d + 1 + 1) = initPi (d + 1) ++
          blkTemplate.map (fun x => 1 + blkLen * (d + 1) + x) := by
        simp [initPi, List.range_succ, List.flatMap_append]
      have hhd : (blkTemplate.map (fun x => 1 + blkLen * (d + 1) + x)).head? =
          some (1 + blkLen * (d + 1) + 1) := by rcases hbt_cons with ⟨ts, hts⟩; rw [hts]; rfl
      have hstep : pathEdges (initPi (d + 1 + 1)) = pathEdges (initPi (d + 1)) +
          {s(1 + blkLen * d + 233, 1 + blkLen * (d + 1) + 1)} +
          Multiset.ofList ((adjPairs blkTemplate).map
            (fun p => s(1 + blkLen * (d + 1) + p.1, 1 + blkLen * (d + 1) + p.2))) := by
        rw [happ, pathEdges_append_ne hlast_prev hhd]
        have hpe_m : pathEdges (blkTemplate.map (fun x => 1 + blkLen * (d + 1) + x)) =
            Multiset.ofList ((adjPairs blkTemplate).map
              (fun p => s(1 + blkLen * (d + 1) + p.1, 1 + blkLen * (d + 1) + p.2))) := by
          unfold pathEdges; rw [hmap_adj, List.map_map]; rfl
        rw [hpe_m]; ac_rfl
      rw [hstep, ih]
      simp only [Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_singleton,
        List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add]
      change _ = _ + (_ + {_}) + (_ + _)
      ac_rfl
  have hred_cut : ∀ B : ℕ → Bool,
      pathCut (List.range n) B =
        (if B 0 != B 1 then 1 else 0) +
        (∑ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1)) then 1 else 0)) +
        (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range 233,
          (if B (1 + blkLen * i + k) != B (1 + blkLen * i + (k + 1)) then 1 else 0)) := by
    intro B
    have hrange : pathCut (List.range n) B =
        ∑ x ∈ Finset.range (blkLen * m), (if B x != B (x + 1) then 1 else 0) := by
      have : ∀ K : ℕ, pathCut (List.range (K + 1)) B =
          ∑ x ∈ Finset.range K, (if B x != B (x + 1) then 1 else 0) := by
        intro K; induction K with
        | zero => rfl
        | succ K ih =>
          rw [Finset.sum_range_succ, ← ih]
          have happ : List.range (K + 1 + 1) = List.range (K + 1) ++ [K + 1] := List.range_succ
          have hl : (List.range (K + 1)).getLast? = some K := by simp [List.range_succ]
          unfold pathCut; rw [happ, adjPairs_append_cons, hl, List.countP_append, List.countP_cons]
          have hnil : (adjPairs [K + 1]).countP (fun p => B p.1 != B p.2) = 0 := rfl
          rw [hnil, zero_add]
      simpa [n, Nat.add_comm] using this (blkLen * m)
    rw [hrange]; clear * - hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction d with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        add_zero, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, blkLen]
      rw [Finset.sum_range_succ']; simp [Nat.add_comm]
    | succ d ih =>
      rw [show blkLen * (d + 1 + 1) = blkLen * (d + 1) + 234 by dsimp [blkLen]; omega,
          Finset.sum_range_add, ih (by omega),
          Finset.sum_range_succ' (fun k => if B (blkLen * (d + 1) + k) != B (blkLen * (d + 1) + k + 1) then 1 else 0)]
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ (n := d),
        Finset.sum_range_succ (n := d + 1)]
      have h1 : blkLen * (d + 1) = 1 + blkLen * d + 233 := by dsimp [blkLen]; omega
      have h2 : blkLen * (d + 1) + 1 = 1 + blkLen * (d + 1) := by omega
      have h3 : ∑ k ∈ Finset.range 233,
          (if B (blkLen * (d + 1) + (k + 1)) != B (blkLen * (d + 1) + (k + 1) + 1) then 1 else 0) =
          ∑ k ∈ Finset.range 233,
          (if B (1 + blkLen * (d + 1) + k) != B (1 + blkLen * (d + 1) + (k + 1)) then 1 else 0) :=
        Finset.sum_congr rfl fun k _ => by
          rw [show blkLen * (d + 1) + (k + 1) = 1 + blkLen * (d + 1) + k by omega,
              show 1 + blkLen * (d + 1) + k + 1 = 1 + blkLen * (d + 1) + (k + 1) by omega]
      have h0e : (if B (blkLen * (d + 1) + 0) != B (blkLen * (d + 1) + 0 + 1) then 1 else 0) =
          (if B (1 + blkLen * d + 233) != B (1 + blkLen * (d + 1)) then 1 else 0) := by
        rw [Nat.add_zero, h2, h1]
      rw [h3, h0e]; omega
  have hblue_init : ∀ B : ℕ → Bool,
      pathCut (initPi m) B =
        (if B 0 != B 2 then 1 else 0) +
        (∑ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1) + 1) then 1 else 0)) +
        (∑ i ∈ Finset.range m,
          (adjPairs blkTemplate).countP
            (fun p => B (1 + blkLen * i + p.1) != B (1 + blkLen * i + p.2))) := by
    intro B
    rw [pathCut_eq_edges, hinit_decomp m hm]
    change mCut B _ = _
    rw [hmCut_add, hmCut_add, hmCut_pair]
    have h1 : ∀ K (f : ℕ → Sym2 ℕ), mCut B (Multiset.ofList ((List.range K).map f)) =
        ∑ i ∈ Finset.range K, mCut B {f i} := by
      intro K f; induction K with
      | zero => simp [mCut]
      | succ K ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ← Multiset.coe_add,
            hmCut_add, ih, Finset.sum_range_succ]; rfl
    have h2 : ∀ K, mCut B (Multiset.ofList ((List.range K).flatMap (fun i =>
        (adjPairs blkTemplate).map (fun p => s(1 + blkLen * i + p.1, 1 + blkLen * i + p.2))))) =
        ∑ i ∈ Finset.range K, (adjPairs blkTemplate).countP
          (fun p => B (1 + blkLen * i + p.1) != B (1 + blkLen * i + p.2)) := by
      intro K; induction K with
      | zero => simp [mCut]
      | succ K ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add,
            hmCut_add, ih, Finset.sum_range_succ]
        congr 1
        induction (adjPairs blkTemplate) with
        | nil => rfl
        | cons p ps ihp =>
          rw [List.map_cons, ← Multiset.cons_coe, show s(1 + blkLen * K + p.1, 1 + blkLen * K + p.2) ::ₘ _ =
              {s(1 + blkLen * K + p.1, 1 + blkLen * K + p.2)} + _ from (Multiset.singleton_add _ _).symm,
              hmCut_add, hmCut_pair, ihp, List.countP_cons, Nat.add_comm]
    rw [h1, h2]
    simp only [hmCut_pair]
  have hcoupler : ∀ x y z : Bool,
      (if x != y then 1 else 0) + (if x != z then 1 else 0) =
        if y != z then 1 else if x != y then 2 else 0 := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have hcoupler_ub : ∀ x y z : Bool,
      (if x != y then 1 else 0) + (if x != z then 1 else 0) ≤
        1 + (if y == z then 1 else 0) := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have hcc : ∀ B : ℕ → Bool,
      2 * listCost pi B + (pathCut (List.range n) B + pathCut pi B) = 2 * (blkLen * m) := by
    intro B
    have h := cost_cut_identity B (by rw [hp_len]; dsimp [n]; omega)
      (by rwa [hp_len]) hp_head (by rw [hp_len, hp_last]; omega)
    simpa [hp_len, n] using h
  constructor
  ·
    rintro ⟨S, hS⟩
    let B : ℕ → Bool := fun z =>
      if z = 0 then false
      else xor (S ((z - 1) / blkLen)) (decide (((z - 1) % blkLen) % 2 = 1))
    have hB : ∀ i k, k < blkLen →
        B (1 + blkLen * i + k) = xor (S i) (decide (k % 2 = 1)) := by
      intro i k hk
      simp only [B, show 1 + blkLen * i + k ≠ 0 by omega, ↓reduceIte,
        show 1 + blkLen * i + k - 1 = k + blkLen * i by omega,
        Nat.add_mul_div_left k i (show 0 < blkLen by decide),
        Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    have hB_par : ∀ i a b, a < blkLen → b < blkLen →
        (B (1 + blkLen * i + a) != B (1 + blkLen * i + b)) = ((a % 2) != (b % 2)) := by
      intro i a b ha hb; rw [hB i a ha, hB i b hb]
      rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;>
      rcases Nat.mod_two_eq_zero_or_one b with eb | eb <;>
      cases S i <;> simp [ea, eb]
    have hrc : pathCut (List.range n) B + pathCut (initPi m) B = m * (2 * blkLen - 2) := by
      rw [hred_cut B, hblue_init B]
      have hc0 : (if B 0 != B 1 then 1 else 0) + (if B 0 != B 2 then 1 else 0) = 1 := by
        have e1 := hB 0 0 (by decide); have e2 := hB 0 1 (by decide)
        simp only [Nat.mul_zero, Nat.add_zero] at e1 e2
        rw [e1, e2, show B 0 = false from rfl]; cases S 0 <;> rfl
      have hci : ∀ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1)) then 1 else 0) +
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1) + 1) then 1 else 0) = 1 := by
        intro i _
        have e1 := hB (i + 1) 0 (by decide); have e2 := hB (i + 1) 1 (by decide)
        simp only [Nat.add_zero] at e1
        rw [e1, e2]; cases B (1 + blkLen * i + 233) <;> cases S (i + 1) <;> rfl
      have hri_sum : ∀ i ∈ Finset.range m,
          ∑ k ∈ Finset.range 233,
            (if B (1 + blkLen * i + k) != B (1 + blkLen * i + (k + 1)) then 1 else 0) = 233 := by
        intro i _; have : ∀ k ∈ Finset.range 233,
            (if B (1 + blkLen * i + k) != B (1 + blkLen * i + (k + 1)) then 1 else 0) = 1 := by
          intro k hk; simp only [Finset.mem_range] at hk
          rw [hB_par i k (k + 1) (by dsimp [blkLen]; omega) (by dsimp [blkLen]; omega)]
          rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]
        rw [Finset.sum_congr rfl this]; simp
      have hbi_sum : ∀ i ∈ Finset.range m,
          (adjPairs blkTemplate).countP
            (fun p => B (1 + blkLen * i + p.1) != B (1 + blkLen * i + p.2)) = 232 := by
        intro i _; rw [← blkTemplate_parity_cut]
        have hmem_adj : ∀ (l : List ℕ) (p : ℕ × ℕ), p ∈ adjPairs l → p.1 ∈ l ∧ p.2 ∈ l := by
          intro l; induction l with
          | nil => simp [adjPairs]
          | cons a as ih => cases as with
            | nil => simp [adjPairs]
            | cons b bs =>
              intro p hp; simp only [adjPairs, List.drop_succ_cons, List.drop_zero,
                List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨by simp, by simp⟩
              · obtain ⟨m1, m2⟩ := ih p hp
                exact ⟨List.mem_cons_of_mem _ m1, List.mem_cons_of_mem _ m2⟩
        refine List.countP_congr fun p hp => ?_
        obtain ⟨m1, m2⟩ := hmem_adj _ p hp
        rw [hB_par i p.1 p.2 (blkTemplate_lt p.1 m1) (blkTemplate_lt p.2 m2)]
      have hcs : (∑ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1)) then 1 else 0)) +
          (∑ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1) + 1) then 1 else 0)) = m - 1 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hci]; simp
      rw [Finset.sum_congr rfl hri_sum, Finset.sum_congr rfl hbi_sum]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      change _ + _ + m * 233 + (_ + _ + m * 232) = m * (2 * 234 - 2); omega
    have htap_lhs : ∑ i ∈ Finset.range recs.length,
        ((if B (rg i).eu != B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0) +
         (if B (rg i).ev != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) =
        2 * es.length := by
      have : ∀ i ∈ Finset.range recs.length,
          (if B (rg i).eu != B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0) +
          (if B (rg i).ev != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0) = 2 := by
        intro i hi; simp only [Finset.mem_range] at hi
        obtain ⟨_, _, _, hbu, _, hbv, heu, hev⟩ := hr_i i (hr_len ▸ hi)
        have hside : ∀ w bw e, bw < 4 → (e = tapBase w bw ∨ e = tapBase w bw + 18) →
            (B e != B (tapBase w bw + 9)) = true := by
          intro w bw e hbw he
          have ho : B (tapBase w bw + 9) = !S w := by
            have := hB w (8 + 9 * (10 + 4 * bw) + 9) (by dsimp [blkLen]; omega)
            rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 9) = tapBase w bw + 9 by
              dsimp [tapBase]; omega,
              show (8 + 9 * (10 + 4 * bw) + 9) % 2 = 1 by omega] at this
            simpa using this
          have hee : B e = S w := by
            rcases he with rfl | rfl
            · have := hB w (8 + 9 * (10 + 4 * bw)) (by dsimp [blkLen]; omega)
              rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw)) = tapBase w bw by
                dsimp [tapBase]; omega,
                show (8 + 9 * (10 + 4 * bw)) % 2 = 0 by omega] at this
              simpa using this
            · have := hB w (8 + 9 * (10 + 4 * bw) + 18) (by dsimp [blkLen]; omega)
              rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 18) = tapBase w bw + 18 by
                dsimp [tapBase]; omega,
                show (8 + 9 * (10 + 4 * bw) + 18) % 2 = 0 by omega] at this
              simpa using this
          rw [hee, ho]; cases S w <;> rfl
        rw [hside _ _ _ hbu heu, hside _ _ _ hbv hev]; rfl
      rw [Finset.sum_congr rfl this]; simp [hr_len, Nat.mul_comm]
    have htap_rhs : ∑ i ∈ Finset.range recs.length,
        ((if B (rg i).eu != B (rg i).ev then 1 else 0) +
         (if B (tapBase (rg i).u (rg i).bu + 9) != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) =
        2 * edgeCut es S := by
      have hec : edgeCut es S = ∑ i ∈ Finset.range es.length,
          (if S (es.getD i (0, 0)).1 != S (es.getD i (0, 0)).2 then 1 else 0) := by
        clear * -; induction es with
        | nil => rfl
        | cons e es ih =>
          rw [edgeCut, List.countP_cons, List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          change edgeCut es S + _ = (∑ k ∈ Finset.range es.length, _) + _; rw [ih]
      rw [hec, Finset.mul_sum, ← Finset.sum_congr (by rw [hr_len] : Finset.range recs.length = Finset.range es.length) (fun _ _ => rfl)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_range] at hi
      obtain ⟨hru, hrv, _, hbu, _, hbv, heu, hev⟩ := hr_i i (hr_len ▸ hi)
      have hev_fn : ∀ w bw e, bw < 4 → (e = tapBase w bw ∨ e = tapBase w bw + 18) →
          B e = S w ∧ B (tapBase w bw + 9) = !S w := by
        intro w bw e hbw he; constructor
        · rcases he with rfl | rfl
          · simpa [tapBase, Nat.add_assoc, show (8 + 9 * (10 + 4 * bw)) % 2 = 0 by omega] using
              hB w (8 + 9 * (10 + 4 * bw)) (by dsimp [blkLen]; omega)
          · have := hB w (8 + 9 * (10 + 4 * bw) + 18) (by dsimp [blkLen]; omega)
            rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 18) = tapBase w bw + 18 by
              dsimp [tapBase]; omega,
              show (8 + 9 * (10 + 4 * bw) + 18) % 2 = 0 by omega] at this; simpa using this
        · have := hB w (8 + 9 * (10 + 4 * bw) + 9) (by dsimp [blkLen]; omega)
          rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 9) = tapBase w bw + 9 by
            dsimp [tapBase]; omega,
            show (8 + 9 * (10 + 4 * bw) + 9) % 2 = 1 by omega] at this; simpa using this
      obtain ⟨eu1, ou1⟩ := hev_fn _ _ _ hbu heu
      obtain ⟨ev1, ov1⟩ := hev_fn _ _ _ hbv hev
      have hgd : es.getD i (0, 0) = es[i]'(hr_len ▸ hi) := List.getD_eq_getElem _ _ (hr_len ▸ hi)
      rw [eu1, ev1, ou1, ov1, hru, hrv, hgd]
      cases S (es[i]'(hr_len ▸ hi)).1 <;> cases S (es[i]'(hr_len ▸ hi)).2 <;> rfl
    refine ⟨B, ?_⟩
    have hpe := hpi_eq B; rw [htap_lhs, htap_rhs] at hpe
    have hccB := hcc B
    dsimp only [blkLen] at hrc hccB
    omega
  ·
    rintro ⟨B, hBcost⟩
    let y (w k : ℕ) : Bool := xor (B (1 + blkLen * w + k)) (decide (k % 2 = 1))
    have hy_step : ∀ w a b, a % 2 ≠ b % 2 →
        (B (1 + blkLen * w + a) != B (1 + blkLen * w + b)) = !(y w a != y w b) := by
      intro w a b hab; dsimp only [y]
      rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;>
      rcases Nat.mod_two_eq_zero_or_one b with eb | eb
      · omega
      · cases B (1 + blkLen * w + a) <;> cases B (1 + blkLen * w + b) <;> simp [ea, eb]
      · cases B (1 + blkLen * w + a) <;> cases B (1 + blkLen * w + b) <;> simp [ea, eb]
      · omega
    obtain ⟨sel, hsel_def⟩ : ∃ sel : ℕ → Fin 4 → Bool, ∀ w (b : Fin 4), sel w b =
        match (List.range recs.length).find?
            (fun i => (recs[i]?.map fun r => (r.u == w && r.bu == b.1) || (r.v == w && r.bv == b.1)).getD false) with
        | some i =>
            match recs[i]? with
            | some r =>
                if r.u == w && r.bu == b.1 then decide (r.eu = tapBase w b.1 + 18)
                else decide (r.ev = tapBase w b.1 + 18)
            | none => false
        | none => false := ⟨_, fun _ _ => rfl⟩
    obtain ⟨S, hrig⟩ := Classical.axiomOfChoice fun w : ℕ => block_rigidity (y w) (sel w)
    have hsel_u : ∀ i (hi : i < recs.length) (hbu : (rg i).bu < 4),
        1 + blkLen * (rg i).u + (8 + 9 * (10 + 4 * (rg i).bu +
          if sel (rg i).u ⟨(rg i).bu, hbu⟩ = true then 2 else 0)) = (rg i).eu := by
      intro i hi hbu
      obtain ⟨_, _, _, _, _, _, heu, _⟩ := hr_i i (hr_len ▸ hi)
      have hrg_eq : recs[i]? = some (rg i) := by
        simp only [rg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hsel_eq : sel (rg i).u ⟨(rg i).bu, hbu⟩ = decide ((rg i).eu = tapBase (rg i).u (rg i).bu + 18) := by
        rw [hsel_def]
        split
        · next j hj =>
          have hjlt : j < recs.length := List.mem_range.mp (List.mem_of_find?_eq_some hj)
          have hpred := List.find?_some hj
          have hrg_j : recs[j]? = some (rg j) := by
            simp only [rg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          simp only [hrg_j, Option.map_some, Option.getD_some,
            Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
          by_cases hij : i = j
          · subst hij; simp [hrg_eq]
          · obtain ⟨d1, d2, _, _⟩ := hr_disj i hi j hjlt hij
            rcases hpred with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact absurd (Prod.ext e1.symm e2.symm) d1
            · exact absurd (Prod.ext e1.symm e2.symm) d2
        · next hn =>
          have := List.find?_eq_none.mp hn i (List.mem_range.mpr hi)
          simp [hrg_eq] at this
      change (rg i).eu = tapBase (rg i).u (rg i).bu ∨
        (rg i).eu = tapBase (rg i).u (rg i).bu + 18 at heu
      rcases heu with heu | heu
      · have hs0 : sel (rg i).u ⟨(rg i).bu, hbu⟩ = false := by
          rw [hsel_eq]; exact decide_eq_false (by dsimp [tapBase] at heu ⊢; omega)
        rw [if_neg (by simp [hs0])]; dsimp [tapBase] at heu ⊢; omega
      · have hs1 : sel (rg i).u ⟨(rg i).bu, hbu⟩ = true := by rw [hsel_eq]; exact decide_eq_true heu
        rw [if_pos hs1]; dsimp [tapBase] at heu ⊢; omega
    have hsel_v : ∀ i (hi : i < recs.length) (hbv : (rg i).bv < 4),
        1 + blkLen * (rg i).v + (8 + 9 * (10 + 4 * (rg i).bv +
          if sel (rg i).v ⟨(rg i).bv, hbv⟩ = true then 2 else 0)) = (rg i).ev := by
      intro i hi hbv
      obtain ⟨hru, hrv, _, _, _, _, _, hev⟩ := hr_i i (hr_len ▸ hi)
      have huv : (rg i).u ≠ (rg i).v := by
        rw [hru, hrv]; exact (he_ok (es[i]'(hr_len ▸ hi)) (List.getElem_mem _)).2.2
      have hrg_eq : recs[i]? = some (rg i) := by
        simp only [rg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hsel_eq : sel (rg i).v ⟨(rg i).bv, hbv⟩ = decide ((rg i).ev = tapBase (rg i).v (rg i).bv + 18) := by
        rw [hsel_def]
        split
        · next j hj =>
          have hjlt : j < recs.length := List.mem_range.mp (List.mem_of_find?_eq_some hj)
          have hpred := List.find?_some hj
          have hrg_j : recs[j]? = some (rg j) := by
            simp only [rg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          simp only [hrg_j, Option.map_some, Option.getD_some,
            Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
          by_cases hij : i = j
          · subst hij; simp [hrg_eq, huv]
          · obtain ⟨_, _, d3, d4⟩ := hr_disj i hi j hjlt hij
            rcases hpred with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact absurd (Prod.ext e1.symm e2.symm) d3
            · exact absurd (Prod.ext e1.symm e2.symm) d4
        · next hn =>
          have := List.find?_eq_none.mp hn i (List.mem_range.mpr hi)
          simp [hrg_eq] at this
      change (rg i).ev = tapBase (rg i).v (rg i).bv ∨
        (rg i).ev = tapBase (rg i).v (rg i).bv + 18 at hev
      rcases hev with hev | hev
      · have hs0 : sel (rg i).v ⟨(rg i).bv, hbv⟩ = false := by
          rw [hsel_eq]; exact decide_eq_false (by dsimp [tapBase] at hev ⊢; omega)
        rw [if_neg (by simp [hs0])]; dsimp [tapBase] at hev ⊢; omega
      · have hs1 : sel (rg i).v ⟨(rg i).bv, hbv⟩ = true := by rw [hsel_eq]; exact decide_eq_true hev
        rw [if_pos hs1]; dsimp [tapBase] at hev ⊢; omega
    have hblue_blk : ∀ w < m,
        (adjPairs blkTemplate).countP (fun p => B (1 + blkLen * w + p.1) != B (1 + blkLen * w + p.2)) +
          (∑ r ∈ Finset.range 8, ∑ k ∈ Finset.range 25,
            (if y w (r + 9 * k) != y w (r + 9 * (k + 1)) then 1 else 0)) +
          (∑ i ∈ Finset.range recs.length,
            ((if (rg i).u = w then if B (rg i).eu = B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0 else 0) +
             (if (rg i).v = w then if B (rg i).ev = B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0 else 0))) ≤
        232 + (if y w 6 != y w 8 then 1 else 0) := by
      intro w _
      let fCut (e : Sym2 ℕ) : ℕ :=
        if (Sym2.lift ⟨fun a b => B (1 + blkLen * w + a) != B (1 + blkLen * w + b),
          fun a b => by dsimp only; cases B (1 + blkLen * w + a) <;> cases B (1 + blkLen * w + b) <;> rfl⟩ e) = true
        then 1 else 0
      have hfCut_mk : ∀ a b, fCut s(a, b) =
          if (B (1 + blkLen * w + a) != B (1 + blkLen * w + b)) = true then 1 else 0 :=
        fun _ _ => rfl
      let s07 : Finset (Sym2 ℕ) := (Finset.range 8 ×ˢ Finset.range 25).image
        (fun rk => s(rk.1 + 9 * rk.2, rk.1 + 9 * (rk.2 + 1)))
      let s8 : Finset (Sym2 ℕ) := (Finset.range 25).image (fun k => s(8 + 9 * k, 8 + 9 * (k + 1)))
      have hs8_inj : ∀ k1 ∈ Finset.range 25, ∀ k2 ∈ Finset.range 25,
          s(8 + 9 * k1, 8 + 9 * (k1 + 1)) = s(8 + 9 * k2, 8 + 9 * (k2 + 1)) → k1 = k2 := by
        intro k1 _ k2 _ he; rw [Sym2.eq_iff] at he; omega
      have hs_eq : ∀ r, ((strandEdges r).map fCut).sum =
          ∑ k ∈ Finset.range 25, fCut s(r + 9 * k, r + 9 * (k + 1)) := fun r => by
        have : ∀ n, (((List.range n).map (fun k => s(r + 9 * k, r + 9 * (k + 1)))).map fCut).sum =
            ∑ k ∈ Finset.range n, fCut s(r + 9 * k, r + 9 * (k + 1)) := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
                Finset.sum_range_succ, ih]; simp
        exact this 25
      have hs8_card : s8.card = 25 := by
        rw [Finset.card_image_of_injOn hs8_inj, Finset.card_range]
      have hs8_eq : ((strandEdges 8).map fCut).sum = ∑ e ∈ s8, fCut e := by
        rw [hs_eq 8]; exact (Finset.sum_image hs8_inj).symm
      have hs07_eq : (((List.range 8).flatMap strandEdges).map fCut).sum = ∑ e ∈ s07, fCut e := by
        have hinj07 : ∀ a ∈ Finset.range 8 ×ˢ Finset.range 25,
            ∀ b ∈ Finset.range 8 ×ˢ Finset.range 25,
            s(a.1 + 9 * a.2, a.1 + 9 * (a.2 + 1)) = s(b.1 + 9 * b.2, b.1 + 9 * (b.2 + 1)) → a = b := by
          intro ⟨r1, k1⟩ h1 ⟨r2, k2⟩ h2 he
          simp only [Finset.mem_product, Finset.mem_range] at h1 h2
          simp only [Sym2.eq_iff] at he; ext <;> omega
        rw [Finset.sum_image hinj07, Finset.sum_product]
        have : ∀ m, (((List.range m).flatMap strandEdges).map fCut).sum =
            ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range 25, fCut s(r + 9 * k, r + 9 * (k + 1)) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ih, hs_eq]
        exact this 8
      have hf68 : fCut s(6, 8) = (if y w 6 != y w 8 then 1 else 0) := by
        have hd6 : y w 6 = B (1 + blkLen * w + 6) := by simp [y]
        have hd8 : y w 8 = B (1 + blkLen * w + 8) := by simp [y]
        rw [hfCut_mk, hd6, hd8]
      have hfc_le : ∀ e, fCut e ≤ 1 := fun e => by dsimp only [fCut]; split <;> omega
      have htot_bt : (adjPairs blkTemplate).countP
          (fun p => B (1 + blkLen * w + p.1) != B (1 + blkLen * w + p.2)) ≤
          (∑ e ∈ s07, fCut e) + (∑ e ∈ s8, fCut e) + 7 + (if y w 6 != y w 8 then 1 else 0) := by
        have h1 : (adjPairs blkTemplate).countP
            (fun p => B (1 + blkLen * w + p.1) != B (1 + blkLen * w + p.2)) =
            Multiset.sum (Multiset.map fCut (pathEdges blkTemplate)) := by
          unfold pathEdges; induction (adjPairs blkTemplate) with
          | nil => rfl
          | cons p ps ih =>
            simp only [List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons,
              List.countP_cons, ih, hfCut_mk]; omega
        rw [h1, blkTemplate_edges, Multiset.map_coe, Multiset.sum_coe]
        simp only [List.map_append, List.sum_append, hs07_eq, hs8_eq, blkJumps, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, hf68]
        have := hfc_le s(226, 225); have := hfc_le s(0, 3); have := hfc_le s(228, 227)
        have := hfc_le s(2, 5); have := hfc_le s(230, 229); have := hfc_le s(4, 7)
        have := hfc_le s(232, 231); omega
      have hs07_sum : (∑ e ∈ s07, fCut e) +
          (∑ r ∈ Finset.range 8, ∑ k ∈ Finset.range 25,
            (if y w (r + 9 * k) != y w (r + 9 * (k + 1)) then 1 else 0)) = 200 := by
        have hinj : ∀ a ∈ Finset.range 8 ×ˢ Finset.range 25,
            ∀ b ∈ Finset.range 8 ×ˢ Finset.range 25,
            s(a.1 + 9 * a.2, a.1 + 9 * (a.2 + 1)) = s(b.1 + 9 * b.2, b.1 + 9 * (b.2 + 1)) → a = b := by
          intro ⟨r1, k1⟩ h1 ⟨r2, k2⟩ h2 he
          simp only [Finset.mem_product, Finset.mem_range] at h1 h2
          simp only [Sym2.eq_iff] at he; ext <;> omega
        rw [Finset.sum_image hinj, Finset.sum_product, ← Finset.sum_add_distrib]
        have : ∀ r ∈ Finset.range 8,
            (∑ k ∈ Finset.range 25, fCut s(r + 9 * k, r + 9 * (k + 1))) +
            (∑ k ∈ Finset.range 25, (if y w (r + 9 * k) != y w (r + 9 * (k + 1)) then 1 else 0)) = 25 := by
          intro r _; rw [← Finset.sum_add_distrib]
          have h1 : ∀ k ∈ Finset.range 25,
              fCut s(r + 9 * k, r + 9 * (k + 1)) +
              (if y w (r + 9 * k) != y w (r + 9 * (k + 1)) then 1 else 0) = 1 := by
            intro k _; rw [hfCut_mk, hy_step w (r + 9 * k) (r + 9 * (k + 1)) (by omega)]
            cases (y w (r + 9 * k) != y w (r + 9 * (k + 1))) <;> rfl
          rw [Finset.sum_congr rfl h1]; simp
        rw [Finset.sum_congr rfl this]; simp
      have hs8_sum : (∑ e ∈ s8, fCut e) +
          (∑ i ∈ Finset.range recs.length,
            ((if (rg i).u = w then if B (rg i).eu = B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0 else 0) +
             (if (rg i).v = w then if B (rg i).ev = B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0 else 0))) ≤ 25 := by
        let gUncut (e : Sym2 ℕ) : ℕ := 1 - fCut e
        have hf_add : ∀ e ∈ s8, fCut e + gUncut e = 1 := fun e _ => by
          dsimp [gUncut, fCut]; split <;> omega
        let mapE (bw : ℕ) (eu : ℕ) : Sym2 ℕ :=
          s(eu - (1 + blkLen * w), 8 + 9 * (10 + 4 * bw) + 9)
        have hmap_mem : ∀ bw eu, bw < 4 → (eu = tapBase w bw ∨ eu = tapBase w bw + 18) →
            mapE bw eu ∈ s8 ∧
            gUncut (mapE bw eu) = (if B eu = B (tapBase w bw + 9) then 1 else 0) := by
          intro bw eu hbw he
          rcases he with rfl | rfl
          · have hsub : tapBase w bw - (1 + blkLen * w) = 8 + 9 * (10 + 4 * bw) := by
              dsimp [tapBase]; omega
            refine ⟨Finset.mem_image.mpr ⟨10 + 4 * bw, Finset.mem_range.mpr (by omega), by
              dsimp only [mapE]; rw [hsub, show 8 + 9 * (10 + 4 * bw + 1) = 8 + 9 * (10 + 4 * bw) + 9 by omega]⟩, ?_⟩
            dsimp only [gUncut, mapE]; rw [hsub, hfCut_mk]
            rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw)) = tapBase w bw by dsimp [tapBase]; omega,
                show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 9) = tapBase w bw + 9 by dsimp [tapBase]; omega]
            cases B (tapBase w bw) <;> cases B (tapBase w bw + 9) <;> rfl
          · have hsub : tapBase w bw + 18 - (1 + blkLen * w) = 8 + 9 * (10 + 4 * bw + 2) := by
              dsimp [tapBase]; omega
            refine ⟨Finset.mem_image.mpr ⟨10 + 4 * bw + 1, Finset.mem_range.mpr (by omega), by
              dsimp only [mapE]; rw [hsub, Sym2.eq_swap,
                show 8 + 9 * (10 + 4 * bw + 1) = 8 + 9 * (10 + 4 * bw) + 9 by omega,
                show 8 + 9 * (10 + 4 * bw + 1 + 1) = 8 + 9 * (10 + 4 * bw + 2) by omega]⟩, ?_⟩
            dsimp only [gUncut, mapE]; rw [hsub, hfCut_mk]
            rw [show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw + 2)) = tapBase w bw + 18 by dsimp [tapBase]; omega,
                show 1 + blkLen * w + (8 + 9 * (10 + 4 * bw) + 9) = tapBase w bw + 9 by dsimp [tapBase]; omega]
            cases B (tapBase w bw + 18) <;> cases B (tapBase w bw + 9) <;> rfl
        have hmap_bw : ∀ bw1 eu1 bw2 eu2, bw1 < 4 → bw2 < 4 →
            (eu1 = tapBase w bw1 ∨ eu1 = tapBase w bw1 + 18) →
            (eu2 = tapBase w bw2 ∨ eu2 = tapBase w bw2 + 18) →
            mapE bw1 eu1 = mapE bw2 eu2 → bw1 = bw2 := by
          intro bw1 eu1 bw2 eu2 h1 h2 e1 e2 heq
          dsimp [mapE, tapBase] at e1 e2 heq
          simp only [Sym2.eq_iff] at heq
          rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> omega
        let idxSet : Finset (ℕ × Bool) :=
          ((Finset.range recs.length) ×ˢ Finset.univ).filter (fun ib =>
            if ib.2 then (rg ib.1).v = w else (rg ib.1).u = w)
        let toE (ib : ℕ × Bool) : Sym2 ℕ :=
          if ib.2 then mapE (rg ib.1).bv (rg ib.1).ev else mapE (rg ib.1).bu (rg ib.1).eu
        have htoE_inj : Set.InjOn toE idxSet := by
          rintro ⟨i1, b1⟩ hm1 ⟨i2, b2⟩ hm2 heq
          rcases Finset.mem_filter.mp hm1 with ⟨hp1, hw1⟩
          rcases Finset.mem_filter.mp hm2 with ⟨hp2, hw2⟩
          have hi1 : i1 < recs.length := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
          have hi2 : i2 < recs.length := Finset.mem_range.mp (Finset.mem_product.mp hp2).1
          dsimp only [toE] at hw1 hw2 heq
          obtain ⟨ru1, rv1, _, bu1, _, bv1, eu1, ev1⟩ := hr_i i1 (hr_len ▸ hi1)
          obtain ⟨_, _, _, bu2, _, bv2, eu2, ev2⟩ := hr_i i2 (hr_len ▸ hi2)
          by_cases hi : i1 = i2
          · subst hi
            have huv : (rg i1).u ≠ (rg i1).v := by
              rw [ru1, rv1]; exact (he_ok (es[i1]'(hr_len ▸ hi1)) (List.getElem_mem _)).2.2
            cases b1 <;> cases b2
            · rfl
            · exact absurd (hw1.trans hw2.symm) huv
            · exact absurd (hw2.trans hw1.symm) huv
            · rfl
          · exfalso
            obtain ⟨d1, d2, d3, d4⟩ := hr_disj i1 hi1 i2 hi2 hi
            cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1 hw2 heq
            · exact d1 (Prod.ext (hw1.trans hw2.symm)
                (hmap_bw _ _ _ _ bu1 bu2 (hw1 ▸ eu1) (hw2 ▸ eu2) heq))
            · exact d2 (Prod.ext (hw1.trans hw2.symm)
                (hmap_bw _ _ _ _ bu1 bv2 (hw1 ▸ eu1) (hw2 ▸ ev2) heq))
            · exact d3 (Prod.ext (hw1.trans hw2.symm)
                (hmap_bw _ _ _ _ bv1 bu2 (hw1 ▸ ev1) (hw2 ▸ eu2) heq))
            · exact d4 (Prod.ext (hw1.trans hw2.symm)
                (hmap_bw _ _ _ _ bv1 bv2 (hw1 ▸ ev1) (hw2 ▸ ev2) heq))
        have htoE_sub : idxSet.image toE ⊆ s8 := by
          intro e he; rcases Finset.mem_image.mp he with ⟨⟨i, b⟩, hm, rfl⟩
          rcases Finset.mem_filter.mp hm with ⟨hp, hwi⟩
          have hi : i < recs.length := Finset.mem_range.mp (Finset.mem_product.mp hp).1
          obtain ⟨_, _, _, bu, _, bv, eu, ev⟩ := hr_i i (hr_len ▸ hi)
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hwi
            exact (hmap_mem _ _ bu (hwi ▸ eu)).1
          · simp only [↓reduceIte] at hwi
            exact (hmap_mem _ _ bv (hwi ▸ ev)).1
        have hsum_idx : ∑ i ∈ Finset.range recs.length,
            ((if (rg i).u = w then if B (rg i).eu = B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0 else 0) +
             (if (rg i).v = w then if B (rg i).ev = B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0 else 0)) =
            ∑ e ∈ idxSet.image toE, gUncut e := by
          rw [Finset.sum_image htoE_inj]
          change _ = ∑ x ∈ ((Finset.range recs.length ×ˢ (Finset.univ : Finset Bool)).filter _), gUncut (toE x)
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hilt : i < recs.length := Finset.mem_range.mp hi
          obtain ⟨_, _, _, bu, _, bv, eu, ev⟩ := hr_i i (hr_len ▸ hilt)
          rw [Fintype.sum_bool]
          dsimp only [toE]; simp only [↓reduceIte, Bool.false_eq_true]
          conv_rhs => rw [Nat.add_comm]
          refine congrArg₂ (· + ·) ?_ ?_
          · by_cases h : (rg i).u = w
            · rw [if_pos h, if_pos h]; exact (h ▸ (hmap_mem _ _ bu (h ▸ eu)).2).symm
            · rw [if_neg h, if_neg h]
          · by_cases h : (rg i).v = w
            · rw [if_pos h, if_pos h]; exact (h ▸ (hmap_mem _ _ bv (h ▸ ev)).2).symm
            · rw [if_neg h, if_neg h]
        rw [hsum_idx]
        calc (∑ e ∈ s8, fCut e) + (∑ e ∈ idxSet.image toE, gUncut e)
            ≤ (∑ e ∈ s8, fCut e) + (∑ e ∈ s8, gUncut e) :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset htoE_sub) _
          _ = ∑ e ∈ s8, (fCut e + gUncut e) := (Finset.sum_add_distrib).symm
          _ = ∑ _ ∈ s8, 1 := Finset.sum_congr rfl hf_add
          _ = 25 := by simp [hs8_card]
      omega
    refine ⟨S, ?_⟩
    have hred_blk : ∀ w ∈ Finset.range m,
        (∑ k ∈ Finset.range 233, (if B (1 + blkLen * w + k) != B (1 + blkLen * w + (k + 1)) then 1 else 0)) +
        (∑ k ∈ Finset.range 233, (if y w k != y w (k + 1) then 1 else 0)) = 233 := by
      intro w _; rw [← Finset.sum_add_distrib]
      have : ∀ k ∈ Finset.range 233,
          (if B (1 + blkLen * w + k) != B (1 + blkLen * w + (k + 1)) then 1 else 0) +
          (if y w k != y w (k + 1) then 1 else 0) = 1 := by
        intro k _; rw [hy_step w k (k + 1) (by omega)]
        cases (y w k != y w (k + 1)) <;> rfl
      rw [Finset.sum_congr rfl this]; simp
    have hcoup_sum :
        ((if B 0 != B 1 then 1 else 0) + (if B 0 != B 2 then 1 else 0)) +
        ((∑ i ∈ Finset.range (m - 1), (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1)) then 1 else 0)) +
         (∑ i ∈ Finset.range (m - 1), (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1) + 1) then 1 else 0))) ≤
        m + ∑ w ∈ Finset.range m, (if y w 0 != y w 1 then 1 else 0) := by
      have hbeq_y : ∀ w, (if B (1 + blkLen * w) == B (1 + blkLen * w + 1) then 1 else 0) =
          (if y w 0 != y w 1 then 1 else 0) := by
        intro w; dsimp only [y]; simp only [Nat.add_zero]
        cases B (1 + blkLen * w) <;> cases B (1 + blkLen * w + 1) <;> rfl
      have h0 := hcoupler_ub (B 0) (B 1) (B 2)
      have h0y := hbeq_y 0; simp only [Nat.mul_zero, Nat.add_zero] at h0y; rw [h0y] at h0
      have hi : ∀ i ∈ Finset.range (m - 1),
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1)) then 1 else 0) +
          (if B (1 + blkLen * i + 233) != B (1 + blkLen * (i + 1) + 1) then 1 else 0) ≤
          1 + (if y (i + 1) 0 != y (i + 1) 1 then 1 else 0) := by
        intro i _; rw [← hbeq_y (i + 1)]; exact hcoupler_ub _ _ _
      have his := Finset.sum_le_sum hi
      simp only [Finset.sum_add_distrib] at his
      have hm' : ∃ d, m = d + 1 := Nat.exists_eq_add_of_le' hm
      rcases hm' with ⟨d, hd⟩; rw [hd] at his ⊢
      rw [Finset.sum_range_succ' (fun w => if y w 0 != y w 1 then 1 else 0)]
      simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_range, smul_eq_mul] at his ⊢
      omega
    have htap_dev :
        ∑ i ∈ Finset.range recs.length,
          (((if B (rg i).eu != S (rg i).u then 1 else 0) +
            (if (!B (tapBase (rg i).u (rg i).bu + 9)) != S (rg i).u then 1 else 0)) +
           ((if B (rg i).ev != S (rg i).v then 1 else 0) +
            (if (!B (tapBase (rg i).v (rg i).bv + 9)) != S (rg i).v then 1 else 0))) ≤
        ∑ w ∈ Finset.range m, ∑ b : Fin 4,
          ((if y w (8 + 9 * (10 + 4 * b.1 + if sel w b then 2 else 0)) != S w then 1 else 0) +
           (if y w (8 + 9 * (10 + 4 * b.1 + 1)) != S w then 1 else 0)) := by
      let cellCost (wb : ℕ × Fin 4) : ℕ :=
        (if y wb.1 (8 + 9 * (10 + 4 * wb.2.1 + if sel wb.1 wb.2 then 2 else 0)) != S wb.1 then 1 else 0) +
        (if y wb.1 (8 + 9 * (10 + 4 * wb.2.1 + 1)) != S wb.1 then 1 else 0)
      let dom : Finset (ℕ × Bool) := Finset.range recs.length ×ˢ Finset.univ
      let phi (ib : ℕ × Bool) : ℕ × Fin 4 :=
        if h : ib.1 < recs.length then
          if ib.2 then ((rg ib.1).v, ⟨(rg ib.1).bv, (hr_i ib.1 (hr_len ▸ h)).2.2.2.2.2.1⟩)
          else ((rg ib.1).u, ⟨(rg ib.1).bu, (hr_i ib.1 (hr_len ▸ h)).2.2.2.1⟩)
        else (0, ⟨0, by decide⟩)
      have hphi_inj : Set.InjOn phi dom := by
        rintro ⟨i1, b1⟩ h1 ⟨i2, b2⟩ h2 heq
        have hi1 : i1 < recs.length := Finset.mem_range.mp (Finset.mem_product.mp h1).1
        have hi2 : i2 < recs.length := Finset.mem_range.mp (Finset.mem_product.mp h2).1
        dsimp only [phi] at heq; rw [dif_pos hi1, dif_pos hi2] at heq
        by_cases hi : i1 = i2
        · subst hi
          obtain ⟨ru, rv, _⟩ := hr_i i1 (hr_len ▸ hi1)
          have huv : (rg i1).u ≠ (rg i1).v := by
            rw [ru, rv]; exact (he_ok (es[i1]'(hr_len ▸ hi1)) (List.getElem_mem _)).2.2
          cases b1 <;> cases b2
          · rfl
          · exact absurd (congrArg Prod.fst heq) huv
          · exact absurd (congrArg Prod.fst heq).symm huv
          · rfl
        · exfalso
          obtain ⟨d1, d2, d3, d4⟩ := hr_disj i1 hi1 i2 hi2 hi
          cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
            Fin.ext_iff] at heq
          · exact d1 (Prod.ext heq.1 heq.2)
          · exact d2 (Prod.ext heq.1 heq.2)
          · exact d3 (Prod.ext heq.1 heq.2)
          · exact d4 (Prod.ext heq.1 heq.2)
      have hphi_sub : dom.image phi ⊆ Finset.range m ×ˢ Finset.univ := by
        intro wb hwb; simp only [Finset.mem_image, dom, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true] at hwb ⊢
        rcases hwb with ⟨⟨i, b⟩, hi, rfl⟩
        obtain ⟨ru, rv, _⟩ := hr_i i (hr_len ▸ hi)
        obtain ⟨hu, hv, _⟩ := he_ok (es[i]'(hr_len ▸ hi)) (List.getElem_mem _)
        simp only [phi, dif_pos hi]
        cases b
        · change (rg i).u < m; change (rg i).u = es[i].1 at ru; omega
        · change (rg i).v < m; change (rg i).v = es[i].2 at rv; omega
      have hlhs_eq : ∑ i ∈ Finset.range recs.length,
          (((if B (rg i).eu != S (rg i).u then 1 else 0) +
            (if (!B (tapBase (rg i).u (rg i).bu + 9)) != S (rg i).u then 1 else 0)) +
           ((if B (rg i).ev != S (rg i).v then 1 else 0) +
            (if (!B (tapBase (rg i).v (rg i).bv + 9)) != S (rg i).v then 1 else 0))) =
          ∑ wb ∈ dom.image phi, cellCost wb := by
        rw [Finset.sum_image hphi_inj, Finset.sum_product]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hilt : i < recs.length := Finset.mem_range.mp hi
        simp only [Fintype.sum_bool, phi, dif_pos hilt, ↓reduceIte, Bool.false_eq_true, cellCost]
        rw [Nat.add_comm]
        have y_even : ∀ w k, k % 2 = 0 → y w k = B (1 + blkLen * w + k) := fun w k hk => by
          simp [y, hk]
        have y_odd : ∀ w k, k % 2 = 1 → y w k = !B (1 + blkLen * w + k) := fun w k hk => by
          dsimp [y]; simp [hk]
        have hu1 := hsel_u i hilt (hr_i i (hr_len ▸ hilt)).2.2.2.1
        have hv1 := hsel_v i hilt (hr_i i (hr_len ▸ hilt)).2.2.2.2.2.1
        have pe : ∀ (b : ℕ) (fl : Bool), (8 + 9 * (10 + 4 * b + if fl then 2 else 0)) % 2 = 0 :=
          fun b fl => by clear * -; cases fl <;> simp <;> omega
        have po : ∀ (b : ℕ), (8 + 9 * (10 + 4 * b + 1)) % 2 = 1 := fun b => by clear * -; omega
        have to_eq : ∀ w b, 1 + blkLen * w + (8 + 9 * (10 + 4 * b + 1)) = tapBase w b + 9 :=
          fun w b => by dsimp [tapBase]; omega
        rw [y_even _ _ (pe _ _), y_odd _ _ (po _), y_even _ _ (pe _ _), y_odd _ _ (po _),
            hu1, hv1, to_eq, to_eq]
      rw [hlhs_eq]
      change ∑ wb ∈ dom.image phi, cellCost wb ≤ ∑ w ∈ Finset.range m, ∑ b : Fin 4, cellCost (w, b)
      rw [← Finset.sum_product]
      exact Finset.sum_le_sum_of_subset hphi_sub
    have htap_cmp :
        ∑ i ∈ Finset.range recs.length,
          ((if B (rg i).eu != B (rg i).ev then 1 else 0) +
           (if B (tapBase (rg i).u (rg i).bu + 9) != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) ≤
        2 * edgeCut es S +
        ∑ i ∈ Finset.range recs.length,
          (((if B (rg i).eu != S (rg i).u then 1 else 0) +
            (if (!B (tapBase (rg i).u (rg i).bu + 9)) != S (rg i).u then 1 else 0)) +
           ((if B (rg i).ev != S (rg i).v then 1 else 0) +
            (if (!B (tapBase (rg i).v (rg i).bv + 9)) != S (rg i).v then 1 else 0))) := by
      have b4 : ∀ (eu ou ev ov su sv : Bool),
          (if eu != ev then 1 else 0) + (if ou != ov then 1 else 0) ≤
            2 * (if su != sv then 1 else 0) +
            (((if eu != su then 1 else 0) + (if (!ou) != su then 1 else 0)) +
             ((if ev != sv then 1 else 0) + (if (!ov) != sv then 1 else 0))) := by
        intro a b c d e f
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
      have hec : edgeCut es S = ∑ i ∈ Finset.range recs.length,
          (if S (rg i).u != S (rg i).v then 1 else 0) := by
        have h0 : ∀ l : List (ℕ × ℕ), edgeCut l S =
            ∑ i ∈ Finset.range l.length, (if S (l.getD i (0, 0)).1 != S (l.getD i (0, 0)).2 then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons e ls ih =>
            rw [edgeCut, List.countP_cons, List.length_cons, Finset.sum_range_succ']
            simp only [List.getD_cons_succ, List.getD_cons_zero]
            change edgeCut ls S + _ = (∑ k ∈ Finset.range ls.length, _) + _; rw [ih]
        rw [h0 es, show Finset.range es.length = Finset.range recs.length by rw [hr_len]]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hilt : i < recs.length := Finset.mem_range.mp hi
        obtain ⟨ru, rv, _⟩ := hr_i i (hr_len ▸ hilt)
        have hgd : es.getD i (0, 0) = es[i]'(hr_len ▸ hilt) := List.getD_eq_getElem _ _ (hr_len ▸ hilt)
        rw [hgd, ru, rv]
      rw [hec, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => b4 _ _ _ _ _ _)
    have huncut_tot :
        (∑ i ∈ Finset.range recs.length,
          ((if B (rg i).eu != B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0) +
           (if B (rg i).ev != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0))) +
        (∑ w ∈ Finset.range m, ∑ i ∈ Finset.range recs.length,
          ((if (rg i).u = w then if B (rg i).eu = B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0 else 0) +
           (if (rg i).v = w then if B (rg i).ev = B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0 else 0))) =
        2 * es.length := by
      rw [Finset.sum_comm (s := Finset.range m), ← Finset.sum_add_distrib]
      have : ∀ i ∈ Finset.range recs.length,
          ((if B (rg i).eu != B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0) +
           (if B (rg i).ev != B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0)) +
          ∑ w ∈ Finset.range m,
            ((if (rg i).u = w then if B (rg i).eu = B (tapBase (rg i).u (rg i).bu + 9) then 1 else 0 else 0) +
             (if (rg i).v = w then if B (rg i).ev = B (tapBase (rg i).v (rg i).bv + 9) then 1 else 0 else 0)) = 2 := by
        intro i hi; have hilt : i < recs.length := Finset.mem_range.mp hi
        obtain ⟨ru, rv, _⟩ := hr_i i (hr_len ▸ hilt)
        obtain ⟨hu, hv, _⟩ := he_ok (es[i]'(hr_len ▸ hilt)) (List.getElem_mem _)
        rw [Finset.sum_add_distrib,
            Finset.sum_ite_eq (Finset.range m) (rg i).u,
            Finset.sum_ite_eq (Finset.range m) (rg i).v,
            if_pos (Finset.mem_range.mpr (ru ▸ hu)),
            if_pos (Finset.mem_range.mpr (rv ▸ hv))]
        cases B (rg i).eu <;> cases B (tapBase (rg i).u (rg i).bu + 9) <;>
          cases B (rg i).ev <;> cases B (tapBase (rg i).v (rg i).bv + 9) <;> rfl
      rw [Finset.sum_congr rfl this]; simp [hr_len, Nat.mul_comm]
    have hs_red : ∑ w ∈ Finset.range m,
        ((∑ k ∈ Finset.range 233, (if B (1 + blkLen * w + k) != B (1 + blkLen * w + (k + 1)) then 1 else 0)) +
         (∑ k ∈ Finset.range 233, (if y w k != y w (k + 1) then 1 else 0))) =
        ∑ _ ∈ Finset.range m, 233 := Finset.sum_congr rfl hred_blk
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hs_red
    have hs_blue := Finset.sum_le_sum (s := Finset.range m) (fun w hw => hblue_blk w (Finset.mem_range.mp hw))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hs_blue
    have hs_rig := Finset.sum_le_sum (s := Finset.range m) (fun w _ => hrig w)
    simp only [Finset.sum_add_distrib] at hs_rig
    have hpe := hpi_eq B
    have hccB := hcc B
    have hrc := hred_cut B
    have hbi := hblue_init B
    simp only [Finset.sum_add_distrib] at htap_dev huncut_tot htap_cmp hpe
    dsimp only [blkLen] at hccB
    omega
def listToPerm {n : ℕ} (l : List ℕ) (h : l.length = n ∧ l.Perm (List.range n)) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨l[i.1]'(by have := i.2; have := h.1; omega),
    List.mem_range.mp (h.2.subset (List.getElem_mem _))⟩
  invFun j :=
    have hj : j.1 ∈ l := h.2.symm.subset (List.mem_range.mpr j.2)
    ⟨l.idxOf j.1, by have := List.idxOf_lt_length_of_mem hj; have := h.1; omega⟩
  left_inv i := Fin.ext (List.Nodup.idxOf_getElem (h.2.nodup_iff.mpr List.nodup_range) i.1
    (by have := i.2; have := h.1; omega))
  right_inv j := Fin.ext (List.getElem_idxOf _)
lemma listToPerm_cost {n k : ℕ} (l : List ℕ) (h : l.length = n ∧ l.Perm (List.range n)) :
    (∃ B : Fin n → Bool, cost (listToPerm l h) B ≤ k) ↔
      ∃ B : ℕ → Bool, listCost l B ≤ k := by
  have hcount_adj : ∀ (f : Fin n → ℕ) (g : ℕ × ℕ → Bool),
      ((List.finRange n).zip ((List.finRange n).drop 1)).countP (fun p => g (f p.1, f p.2)) =
        (adjPairs ((List.finRange n).map f)).countP g := by
    intro f g
    have : ∀ xs : List (Fin n), (xs.zip (xs.drop 1)).map (fun p => (f p.1, f p.2)) =
        adjPairs (xs.map f) := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih => cases as with
        | nil => rfl
        | cons b bs =>
          change (f a, f b) :: ((b :: bs).zip ((b :: bs).drop 1)).map (fun p => (f p.1, f p.2)) =
            (f a, f b) :: adjPairs ((b :: bs).map f)
          rw [ih]
    rw [← this (List.finRange n), List.countP_map]; rfl
  have hrange_eq : (List.finRange n).map (fun i : Fin n => i.1) = List.range l.length := by
    rw [h.1]; exact List.ext_getElem (by simp) (fun i _ _ => by simp)
  have hl_eq : (List.finRange n).map (fun i : Fin n => ((listToPerm l h) i).1) = l :=
    List.ext_getElem (by simp [h.1]) (fun i _ _ => by simp [listToPerm])
  have hcost_eq : ∀ B : ℕ → Bool,
      cost (listToPerm l h) (fun i => B i.1) = listCost l B := by
    intro B; unfold cost listCost
    have c1 := hcount_adj (fun i : Fin n => i.1) (fun p => !B p.1 && !B p.2)
    have c2 := hcount_adj (fun i : Fin n => ((listToPerm l h) i).1) (fun p => B p.1 && B p.2)
    rw [hrange_eq] at c1; rw [hl_eq] at c2
    exact congrArg₂ (· + ·) c1 c2
  constructor
  · rintro ⟨Bf, hBf⟩
    let B : ℕ → Bool := fun x => if hx : x < n then Bf ⟨x, hx⟩ else false
    have hBf_eq : (fun i : Fin n => B i.1) = Bf := funext fun i => dif_pos i.2
    exact ⟨B, by rw [← hcost_eq B, hBf_eq]; exact hBf⟩
  · rintro ⟨B, hB⟩; exact ⟨fun i => B i.1, by rw [hcost_eq B]; exact hB⟩
def diamondList : List ℕ := [0, 2, 1, 3]
lemma diamond_perm : diamondList.length = 4 ∧ diamondList.Perm (List.range 4) := by decide
lemma diamond_unsat : ¬ ∃ B : Fin 4 → Bool, cost (listToPerm diamondList diamond_perm) B ≤ 0 := by
  rintro ⟨B, hB⟩
  have e0 : listToPerm diamondList diamond_perm 0 = 0 := Fin.ext rfl
  have e1 : listToPerm diamondList diamond_perm 1 = 2 := Fin.ext rfl
  have e2 : listToPerm diamondList diamond_perm 2 = 1 := Fin.ext rfl
  have e3 : listToPerm diamondList diamond_perm 3 = 3 := Fin.ext rfl
  unfold cost at hB
  have hfr : (List.finRange 4).zip ((List.finRange 4).drop 1) = [(0, 1), (1, 2), (2, 3)] := by decide
  rw [hfr] at hB
  simp only [List.countP_cons, List.countP_nil, e0, e1, e2, e3] at hB
  cases h0 : B 0 <;> cases h1 : B 1 <;> cases h2 : B 2 <;> cases h3 : B 3 <;>
    simp [h0, h1, h2, h3] at hB
def reduceCNF (formula : CNF) : TaskInstance :=
  if hEmpty : formula.any (fun cl => cl.isEmpty) then
    { n := 4, pi := listToPerm diamondList diamond_perm, bound := 0 }
  else if hNil : formula = [] then
    { n := 0, pi := Equiv.refl (Fin 0), bound := 0 }
  else
    let sp := splitAll (formula.map tagClause) 1
    let nae := toNAE sp.1 sp.2
    let C := nae.length
    let m := 6 * C
    let es := buildEdges nae
    let piL := applyEdges (initPi m) (fun _ => 0) es
    have hC : 1 ≤ C := by
      have hne_cl : ∀ cl ∈ formula, cl ≠ [] := by
        intro cl hcl he; apply hEmpty
        exact List.any_eq_true.mpr ⟨cl, hcl, by simp [he]⟩
      have hsp_ne := splitAll_nonempty formula hNil hne_cl
      cases h : sp.1 with
      | nil => exact absurd h hsp_ne
      | cons hd tl => rcases hd with ⟨a, b, c⟩; simp [C, nae, h, toNAE]
    have hbp := buildEdges_props nae
    have hip := initPi_props m (by omega)
    have hap := applyEdges_spec (m := m) (by omega) es (initPi m) (fun _ => 0)
      hip.1 hip.2.1 hip.2.2.1 (by simpa using hip.2.2.2.1) hbp.2.1
      (by simpa using hbp.2.2) (fun w hw bw _ hbw => hip.2.2.2.2 w hw bw hbw)
    { n := 1 + blkLen * m, pi := listToPerm piL ⟨hap.1, hap.2.1⟩, bound := 7 * C }
theorem reduceCNF_correct (formula : CNF) :
    Satisfiable formula ↔ HasCostAtMost (reduceCNF formula) := by
  unfold reduceCNF
  by_cases hEmpty : (formula.any (fun cl => cl.isEmpty)) = true
  · rw [dif_pos hEmpty]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨cl, hcl, hemp⟩ := List.any_eq_true.mp hEmpty
      rw [List.isEmpty_iff] at hemp; subst hemp
      obtain ⟨_, h, _⟩ := hσ [] hcl; cases h
    · intro h; exact absurd h diamond_unsat
  · rw [dif_neg hEmpty]
    have hne_cl : ∀ cl ∈ formula, cl ≠ [] := fun cl hcl he =>
      hEmpty (List.any_eq_true.mpr ⟨cl, hcl, by simp [he]⟩)
    by_cases hNil : formula = []
    · rw [dif_pos hNil]
      exact ⟨fun _ => ⟨fun i => i.elim0, by simp [cost]⟩,
             fun _ => ⟨fun _ => false, by simp [hNil]⟩⟩
    · rw [dif_neg hNil]
      set sp := splitAll (formula.map tagClause) 1
      set nae := toNAE sp.1 sp.2
      set C := nae.length
      have hC : 1 ≤ C := by
        have hsp_ne := splitAll_nonempty formula hNil hne_cl
        cases h : sp.1 with
        | nil => exact absurd h hsp_ne
        | cons hd tl => rcases hd with ⟨a, b, c⟩; simp [C, nae, h, toNAE]
      obtain ⟨hes_len, hes_ok, hes_deg⟩ := buildEdges_props nae
      have h1 := splitAll_iff formula hne_cl
      have h2 := toNAE_iff sp.1 sp.2 (fid_le_splitAll _ 1) (splitAll_vars formula) (splitAll_no0 formula)
      have h3 := nae_iff_maxCut nae
      have h4 := maxCut_iff_listCost (m := 6 * C) (by omega) (buildEdges nae) (8 * C)
        hes_ok hes_deg (by omega)
      have h7 : 6 * C + (buildEdges nae).length - 8 * C = 7 * C := by omega
      rw [h7] at h4
      rw [h1, h2, h3, h4]
      dsimp only [HasCostAtMost]
      exact (listToPerm_cost (applyEdges (initPi (6 * C)) (fun _ => 0) (buildEdges nae)) _).symm
section PolyTimeTM
def RunsLe {K : Type} [DecidableEq K] (p : Prog K) (s s' : K → List Γ') (T : ℕ) : Prop :=
  ∃ t ≤ T, Prog.Runs p s s' t
private lemma runsLe_mono {K : Type} [DecidableEq K] {p : Prog K} {s s' : K → List Γ'}
    {T1 T2 : ℕ} (h : RunsLe p s s' T1) (hle : T1 ≤ T2) : RunsLe p s s' T2 :=
  let ⟨t, ht, hr⟩ := h; ⟨t, le_trans ht hle, hr⟩
private lemma runsLe_eq {K : Type} [DecidableEq K] {p : Prog K} {s1 s1' s2 s2' : K → List Γ'}
    {T : ℕ} (h1 : s1 = s1') (h2 : s2 = s2') (h : RunsLe p s1 s2 T) : RunsLe p s1' s2' T :=
  h1 ▸ h2 ▸ h
private lemma runsLe_skip {K : Type} [DecidableEq K] (s : K → List Γ') :
    RunsLe .skip s s 0 := ⟨0, le_rfl, Prog.runs_skip s⟩
private lemma runsLe_push {K : Type} [DecidableEq K] (k : K) (c : Γ') (s : K → List Γ') :
    RunsLe (.push k c) s (update s k (c :: s k)) 1 :=
  ⟨1, le_rfl, Prog.runs_push k c s⟩
private lemma runsLe_seq {K : Type} [DecidableEq K] {p q : Prog K} {s1 s2 s3 : K → List Γ'}
    {T1 T2 : ℕ} (h1 : RunsLe p s1 s2 T1) (h2 : RunsLe q s2 s3 T2) :
    RunsLe (.seq p q) s1 s3 (T1 + T2) := by
  rcases h1 with ⟨t1, l1, r1⟩; rcases h2 with ⟨t2, l2, r2⟩
  exact ⟨t1 + t2, Nat.add_le_add l1 l2, Prog.runs_seq r1 r2⟩
private lemma runsLe_pop {K : Type} [DecidableEq K] (k : K) (p0 p1 p2 p3 p4 p5 p6 : Prog K)
    {s s' : K → List Γ'} {T : ℕ}
    (h : RunsLe (Prog.selBranch p0 p1 p2 p3 p4 p5 p6 (s k).head?)
      (update s k (s k).tail) s' T) :
    RunsLe (.popCases k p0 p1 p2 p3 p4 p5 p6) s s' (T + 1) := by
  rcases h with ⟨t, lt, r⟩
  exact ⟨1 + t, by omega, Prog.runs_popCases k p0 p1 p2 p3 p4 p5 p6 s s' t r⟩
private lemma runsLe_while_nil {K : Type} [DecidableEq K] (k : K) (b : Prog K)
    (s : K → List Γ') {T : ℕ} (h : s k = []) (hT : 1 ≤ T := by first | omega | simp) :
    RunsLe (.whileNE k b) s s T :=
  ⟨1, hT, Prog.runs_whileNE_nil k b s h⟩
private lemma runsLe_while_cons {K : Type} [DecidableEq K] (k : K) (b : Prog K)
    {s s1 s2 : K → List Γ'} {T1 T2 : ℕ} (hne : s k ≠ [])
    (h1 : RunsLe b s s1 T1) (h2 : RunsLe (.whileNE k b) s1 s2 T2) :
    RunsLe (.whileNE k b) s s2 (1 + T1 + T2) := by
  rcases h1 with ⟨t1, l1, r1⟩; rcases h2 with ⟨t2, l2, r2⟩
  exact ⟨1 + t1 + t2, by omega, Prog.runs_whileNE_cons k b s s1 s2 t1 t2 hne r1 r2⟩
def seqL {K : Type} : List (Prog K) → Prog K
  | [] => .skip
  | p :: ps => .seq p (seqL ps)
def pPop1 {K : Type} (k : K) : Prog K :=
  .popCases k .skip .skip .skip .skip .skip .skip .skip
private lemma runs_pPop1 {K : Type} [DecidableEq K] (k : K) (s : K → List Γ') :
    RunsLe (pPop1 k) s (update s k (s k).tail) 1 := by
  refine runsLe_pop k _ _ _ _ _ _ _ (T := 0) ?_
  cases hs : (s k).head? with
  | none => exact runsLe_skip _
  | some c => cases c with
    | bit b => cases b <;> exact runsLe_skip _
    | _ => exact runsLe_skip _
def repPush {K : Type} (k : K) (c : Γ') : ℕ → Prog K
  | 0 => .skip
  | n + 1 => .seq (.push k c) (repPush k c n)
private lemma runs_repPush {K : Type} [DecidableEq K] (k : K) (c : Γ') :
    ∀ (n : ℕ) (s : K → List Γ'),
      RunsLe (repPush k c n) s (update s k (List.replicate n c ++ s k)) n
  | 0, s => runsLe_eq rfl (by simp) (runsLe_skip s)
  | n + 1, s => by
    refine runsLe_eq rfl ?_
      (runsLe_mono (runsLe_seq (runsLe_push k c s) (runs_repPush k c n _)) (by omega))
    simp [update_idem, List.replicate_succ', List.append_assoc]
def repPop {K : Type} (k : K) : ℕ → Prog K
  | 0 => .skip
  | n + 1 => .seq (pPop1 k) (repPop k n)
private lemma runs_repPop {K : Type} [DecidableEq K] (k : K) :
    ∀ (n : ℕ) (s : K → List Γ'),
      RunsLe (repPop k n) s (update s k ((s k).drop n)) n
  | 0, s => runsLe_eq rfl (by simp) (runsLe_skip s)
  | n + 1, s => by
    refine runsLe_eq rfl ?_
      (runsLe_mono (runsLe_seq (runs_pPop1 k s) (runs_repPop k n _)) (by omega))
    rw [update_idem, update_self, ← List.drop_one, List.drop_drop,
        Nat.add_comm 1 n]
def pPushList {K : Type} (k : K) : List Γ' → Prog K
  | [] => .skip
  | c :: cs => .seq (pPushList k cs) (.push k c)
private lemma runs_pPushList {K : Type} [DecidableEq K] (k : K) :
    ∀ (xs : List Γ') (s : K → List Γ'),
      RunsLe (pPushList k xs) s (update s k (xs ++ s k)) xs.length
  | [], s => runsLe_eq rfl (by simp) (runsLe_skip s)
  | c :: cs, s =>
    runsLe_eq rfl (by simp) (runsLe_seq (runs_pPushList k cs s) (runsLe_push k c _))
def pClear {K : Type} (k : K) : Prog K := .whileNE k (pPop1 k)
private lemma runs_pClear {K : Type} [DecidableEq K] (k : K) (s : K → List Γ') :
    RunsLe (pClear k) s (update s k []) (2 * (s k).length + 1) := by
  have go : ∀ (xs : List Γ') (s : K → List Γ'), s k = xs →
      RunsLe (pClear k) s (update s k []) (2 * xs.length + 1) := by
    intro xs; induction xs with
    | nil => intro s hs; exact runsLe_eq rfl (by simp [hs]) (runsLe_while_nil k _ s hs)
    | cons c cs ih =>
      intro s hs
      have h1 := runs_pPop1 k s
      have h2 := ih (update s k (s k).tail) (by simp [hs])
      simp only [update_idem] at h2
      exact runsLe_mono (runsLe_while_cons k _ (by simp [hs]) h1 h2) (by simp; omega)
  exact go (s k) s rfl
def pClearList {K : Type} : List K → Prog K
  | [] => .skip
  | k :: ks => .seq (pClear k) (pClearList ks)
def pClearAll (R : ℕ) (keep : Fin R) : Prog (Fin R) :=
  pClearList ((List.finRange R).filter (· ≠ keep))
private lemma runs_pClearAll {R : ℕ} (keep : Fin R) (s : Fin R → List Γ') :
    RunsLe (pClearAll R keep) s (fun k => if k = keep then s keep else [])
      (∑ k : Fin R, (2 * (s k).length + 1)) := by
  have go : ∀ (ks : List (Fin R)), ks.Nodup → ∀ (s : Fin R → List Γ'),
      RunsLe (pClearList ks) s (fun j => if j ∈ ks then [] else s j)
        ((ks.map (fun j => 2 * (s j).length + 1)).sum) := by
    intro ks; induction ks with
    | nil => intro _ s; exact runsLe_eq rfl (by funext j; simp) (runsLe_skip s)
    | cons k ks ih =>
      intro hnd s
      obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
      have h1 := runs_pClear k s
      have h2 := ih hnd' (update s k [])
      have hsum : (ks.map (fun j => 2 * (update s k [] j).length + 1)).sum =
          (ks.map (fun j => 2 * (s j).length + 1)).sum := by
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        rw [update_of_ne (fun (e : j = k) => hnm (e ▸ hj))]
      rw [hsum] at h2
      refine runsLe_eq rfl ?_ (runsLe_seq h1 h2)
      funext j; by_cases hjk : j = k
      · subst hjk; simp [hnm]
      · simp [hjk]
  let ks := (List.finRange R).filter (· ≠ keep)
  have hnd : ks.Nodup := (List.nodup_finRange R).filter _
  have hmem : ∀ j : Fin R, j ∈ ks ↔ j ≠ keep := fun j => by simp [ks]
  have hst : (fun j : Fin R => if j ∈ ks then ([] : List Γ') else s j) =
      (fun j => if j = keep then s keep else []) := by
    funext j; by_cases h : j = keep <;> simp [hmem, h]
  have hle : (ks.map (fun j => 2 * (s j).length + 1)).sum ≤
      ∑ j : Fin R, (2 * (s j).length + 1) := by
    rw [← ks.sum_toFinset _ hnd]
    exact Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
  exact runsLe_mono (runsLe_eq rfl hst (go ks hnd s)) hle
def pIfNE {K : Type} (k : K) (pT pF : Prog K) : Prog K :=
  .popCases k pF
    (.seq (.push k .blank) pT)
    (.seq (.push k (.bit false)) pT)
    (.seq (.push k (.bit true)) pT)
    (.seq (.push k .bra) pT)
    (.seq (.push k .ket) pT)
    (.seq (.push k .comma) pT)
private lemma runs_pIfNE_nil {K : Type} [DecidableEq K] {k : K} {pT pF : Prog K}
    {s s' : K → List Γ'} {T : ℕ} (h : s k = []) (hf : RunsLe pF s s' T) :
    RunsLe (pIfNE k pT pF) s s' (1 + T) := by
  refine runsLe_mono (runsLe_pop k _ _ _ _ _ _ _ (T := T) ?_) (by omega)
  have hupd : update s k (s k).tail = s := by simp [h]
  rw [hupd, h]; exact hf
private lemma runs_pIfNE_ne {K : Type} [DecidableEq K] {k : K} {pT pF : Prog K}
    {s s' : K → List Γ'} {T : ℕ} (h : s k ≠ []) (ht : RunsLe pT s s' T) :
    RunsLe (pIfNE k pT pF) s s' (2 + T) := by
  cases hs : s k with
  | nil => exact absurd hs h
  | cons c cs =>
    refine runsLe_mono (runsLe_pop k _ _ _ _ _ _ _ (T := 1 + T) ?_) (by omega)
    have hrest : update (update s k cs) k (c :: update s k cs k) = s := by
      simp [hs]
    have hpush : RunsLe (.seq (.push k c) pT) (update s k cs) s' (1 + T) :=
      runsLe_seq (runsLe_eq rfl hrest (runsLe_push k c _)) ht
    rw [hs]; dsimp only [List.head?_cons, List.tail_cons]
    cases c with
    | bit b => cases b <;> exact hpush
    | _ => exact hpush
def pRevMove {K : Type} (src dst : K) : Prog K :=
  .whileNE src (.popCases src .skip
    (.push dst .blank) (.push dst (.bit false)) (.push dst (.bit true))
    (.push dst .bra) (.push dst .ket) (.push dst .comma))
private lemma runs_pRevMove {K : Type} [DecidableEq K] {src dst : K} (hne : src ≠ dst)
    (s : K → List Γ') :
    RunsLe (pRevMove src dst) s
      (update (update s src []) dst ((s src).reverse ++ s dst))
      (3 * (s src).length + 1) := by
  have go : ∀ (xs : List Γ') (s : K → List Γ'), s src = xs →
      RunsLe (pRevMove src dst) s
        (update (update s src []) dst (xs.reverse ++ s dst))
        (3 * xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
      intro s hs; refine runsLe_eq rfl ?_ (runsLe_while_nil src _ s hs)
      funext j; by_cases h1 : j = dst <;> by_cases h2 : j = src <;> simp_all [update]
    | cons c cs ih =>
      intro s hs
      let s1 := update (update s src cs) dst (c :: s dst)
      have hbody : RunsLe (.popCases src .skip (.push dst .blank) (.push dst (.bit false))
          (.push dst (.bit true)) (.push dst .bra) (.push dst .ket) (.push dst .comma)) s s1 2 := by
        refine runsLe_pop src _ _ _ _ _ _ _ ?_
        have hp : RunsLe (.push dst c) (update s src cs) s1 1 :=
          runsLe_eq rfl (by simp [s1, hne.symm]) (runsLe_push dst c _)
        simp only [hs, List.head?_cons, List.tail_cons]
        cases c with
        | bit b => cases b <;> exact hp
        | _ => exact hp
      have h2 := ih s1 (by simp [s1, hne])
      refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_while_cons src _ (by simp [hs]) hbody h2)
        (by simp; omega))
      funext j; by_cases h1 : j = dst <;> by_cases h2 : j = src <;>
        simp_all [s1, update, List.reverse_cons, List.append_assoc]
  exact go (s src) s rfl
def pCopyBar {K : Type} (src dst tmp : K) : Prog K :=
  .seq (pRevMove src tmp)
    (.whileNE tmp (.popCases tmp .skip .skip
      (.seq (.push src (.bit false)) (.push dst (.bit false)))
      (.seq (.push src (.bit true)) (.push dst (.bit true)))
      .skip .skip .skip))
private lemma runs_pCopyBar {K : Type} [DecidableEq K] {src dst tmp : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h23 : dst ≠ tmp)
    {s : K → List Γ'} {bs : List Bool} (hsrc : s src = bs.map .bit) (htmp : s tmp = []) :
    RunsLe (pCopyBar src dst tmp) s
      (update s dst (bs.map .bit ++ s dst)) (7 * bs.length + 2) := by
  have h1 := runs_pRevMove h13 s
  rw [hsrc, htmp, List.append_nil, ← List.map_reverse] at h1
  let loop := Prog.whileNE tmp (.popCases tmp .skip .skip
    (.seq (.push src (.bit false)) (.push dst (.bit false)))
    (.seq (.push src (.bit true)) (.push dst (.bit true))) .skip .skip .skip)
  have go : ∀ (rs : List Bool) (st : K → List Γ'), st tmp = rs.map .bit →
      RunsLe loop st
        (update (update (update st tmp [])
          src (rs.reverse.map .bit ++ st src)) dst (rs.reverse.map .bit ++ st dst))
        (4 * rs.length + 1) := by
    intro rs; induction rs with
    | nil =>
      intro st hst; refine runsLe_eq rfl ?_ (runsLe_while_nil tmp _ st hst)
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
        simp_all [update]
    | cons b rs ih =>
      intro st hst
      let st1 := update (update (update st tmp (rs.map .bit))
        src (.bit b :: st src)) dst (.bit b :: st dst)
      have hb : RunsLe (.popCases tmp .skip .skip
          (.seq (.push src (.bit false)) (.push dst (.bit false)))
          (.seq (.push src (.bit true)) (.push dst (.bit true))) .skip .skip .skip) st st1 3 := by
        refine runsLe_pop tmp _ _ _ _ _ _ _ ?_
        have hp : RunsLe (.seq (.push src (.bit b)) (.push dst (.bit b)))
            (update st tmp (rs.map .bit)) st1 2 :=
          runsLe_eq rfl (by funext j; by_cases a : j = dst <;> by_cases c : j = src <;>
            by_cases d : j = tmp <;> simp_all [st1, update])
            (runsLe_seq (runsLe_push src (.bit b) _) (runsLe_push dst (.bit b) _))
        simp only [hst, List.map_cons, List.head?_cons, List.tail_cons]
        cases b <;> exact hp
      have h2 := ih st1 (by simp [st1, h13.symm, h23.symm])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons tmp _ (by simp [hst]) hb h2) (by simp; omega))
      funext j; by_cases a : j = dst <;> by_cases c : j = src <;> by_cases d : j = tmp <;>
        simp_all [st1, update, List.reverse_cons, List.append_assoc]
  let sm := update (update s src []) tmp (bs.reverse.map .bit)
  have h2 := go bs.reverse sm (by simp [sm])
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by simp; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
    simp_all [sm, update]
def uBar (x : ℕ) : List Γ' := (List.replicate x false).map .bit
def bTok (bs : List Bool) : List Γ' := bs.map .bit ++ [.comma]
def uTok (x : ℕ) : List Γ' := bTok (List.replicate x false)
private lemma uBar_zero : uBar 0 = [] := rfl
private lemma uBar_succ (x : ℕ) : uBar (x + 1) = .bit false :: uBar x := rfl
private lemma uBar_add (x y : ℕ) : uBar (x + y) = uBar x ++ uBar y := by
  unfold uBar; rw [List.replicate_add, List.map_append]
private lemma uBar_len (x : ℕ) : (uBar x).length = x := by simp [uBar]
private lemma uBar_rep (x : ℕ) : List.replicate x (Γ'.bit false) = uBar x := by simp [uBar]
private lemma uTok_len (x : ℕ) : (uTok x).length = x + 1 := by simp [uTok, bTok]
private lemma bTok_len (bs : List Bool) : (bTok bs).length = bs.length + 1 := by simp [bTok]
private lemma encodeNat_eq_bTok (n : ℕ) :
    OMA.S_mo_419290.encodeNat n = bTok (Computability.encodeNat n) := rfl
def pScaleBar {K : Type} (c : ℕ) (src dst cnt tmp : K) : Prog K :=
  .seq (pCopyBar src cnt tmp) (.whileNE cnt (.seq (pPop1 cnt) (repPush dst (.bit false) c)))
private lemma runs_pScaleBar {K : Type} [DecidableEq K] (c : ℕ) {src dst cnt tmp : K}
    (h13 : src ≠ cnt) (h14 : src ≠ tmp) (h23 : dst ≠ cnt) (h34 : cnt ≠ tmp)
    {s : K → List Γ'} {x : ℕ} (hsrc : s src = uBar x) (hcnt : s cnt = []) (htmp : s tmp = []) :
    RunsLe (pScaleBar c src dst cnt tmp) s
      (update s dst (uBar (c * x) ++ s dst)) ((c + 9) * x + 3) := by
  have h1 := runs_pCopyBar h13 h14 h34 (bs := List.replicate x false) hsrc htmp
  rw [hcnt, List.append_nil] at h1
  have go : ∀ (k : ℕ) (st : K → List Γ'), st cnt = uBar k →
      RunsLe (.whileNE cnt (.seq (pPop1 cnt) (repPush dst (.bit false) c))) st
        (update (update st cnt []) dst (uBar (c * k) ++ st dst))
        ((c + 2) * k + 1) := by
    intro k; induction k with
    | zero =>
      intro st hst; refine runsLe_eq rfl ?_ (runsLe_while_nil cnt _ st hst)
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update, uBar]
    | succ k ih =>
      intro st hst
      have hb := runsLe_seq (runs_pPop1 cnt st) (runs_repPush dst (.bit false) c _)
      rw [hst, uBar_succ, List.tail_cons, update_of_ne h23, uBar_rep] at hb
      have h2 := ih (update (update st cnt (uBar k)) dst (uBar c ++ st dst))
        (by simp [h23.symm])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons cnt _ (by simp [hst, uBar_succ]) hb h2)
          (by rw [Nat.mul_succ]; omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;>
        simp_all [update, Nat.mul_succ, uBar_add, List.append_assoc]
  have h2 := go x (update s cnt (uBar x)) (by simp)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by simp only [List.length_replicate]; ring_nf; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update]
def pRevTok {K : Type} (src dst fl : K) : Prog K :=
  .seq (.push fl .blank)
    (.whileNE fl (.popCases src (pPop1 fl) (pPop1 fl)
      (.push dst (.bit false)) (.push dst (.bit true))
      (pPop1 fl) (pPop1 fl) (pPop1 fl)))
private lemma runs_pRevTok {K : Type} [DecidableEq K] {src dst fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ fl) (h23 : dst ≠ fl)
    {s : K → List Γ'} {bs : List Bool} {rest : List Γ'}
    (hsrc : s src = bTok bs ++ rest) (hfl : s fl = []) :
    RunsLe (pRevTok src dst fl) s
      (update (update s src rest) dst (bs.reverse.map .bit ++ s dst))
      (3 * bs.length + 5) := by
  let loop := Prog.whileNE fl (.popCases src (pPop1 fl) (pPop1 fl)
    (.push dst (.bit false)) (.push dst (.bit true)) (pPop1 fl) (pPop1 fl) (pPop1 fl))
  have go : ∀ (xs : List Bool) (st : K → List Γ'),
      st src = bTok xs ++ rest → st fl = [.blank] →
      RunsLe loop st
        (update (update (update st fl []) src rest)
          dst (xs.reverse.map .bit ++ st dst))
        (3 * xs.length + 4) := by
    intro xs; induction xs with
    | nil =>
      intro st hst hfl'
      have hb : RunsLe (.popCases src (pPop1 fl) (pPop1 fl) (.push dst (.bit false))
          (.push dst (.bit true)) (pPop1 fl) (pPop1 fl) (pPop1 fl)) st
          (update (update st src rest) fl []) 2 := by
        refine runsLe_pop src _ _ _ _ _ _ _ ?_
        simp only [hst, bTok, List.map_nil, List.nil_append, List.singleton_append,
          List.head?_cons, List.tail_cons, Prog.selBranch]
        exact runsLe_eq rfl (by rw [update_of_ne h13.symm, hfl', List.tail_cons])
          (runs_pPop1 fl _)
      have hnil : RunsLe loop (update (update st src rest) fl [])
          (update (update st src rest) fl []) 1 :=
        runsLe_while_nil fl _ _ (by simp)
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons fl _ (by simp [hfl']) hb hnil) (by omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = fl <;>
        simp_all [update]
    | cons x xs ih =>
      intro st hst hfl'
      let st1 := update (update st src (bTok xs ++ rest)) dst (.bit x :: st dst)
      have hb : RunsLe (.popCases src (pPop1 fl) (pPop1 fl) (.push dst (.bit false))
          (.push dst (.bit true)) (pPop1 fl) (pPop1 fl) (pPop1 fl)) st st1 2 := by
        refine runsLe_pop src _ _ _ _ _ _ _ ?_
        simp only [hst, bTok, List.map_cons, List.cons_append, List.head?_cons, List.tail_cons]
        have hp : RunsLe (.push dst (.bit x)) (update st src (bTok xs ++ rest)) st1 1 :=
          runsLe_eq rfl (by simp [st1, bTok, update_of_ne h12.symm]) (runsLe_push dst _ _)
        cases x <;> exact hp
      have h2 := ih st1 (by simp [st1, h12]) (by simp [st1, h13.symm, h23.symm, hfl'])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons fl _ (by simp [hfl']) hb h2) (by simp; omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = fl <;>
        simp_all [st1, update, List.reverse_cons, List.append_assoc]
  have h1 := runsLe_push fl .blank s
  rw [hfl] at h1
  have h2 := go bs (update s fl [.blank]) (by simp [h13, hsrc]) (by simp)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = fl <;>
    simp_all [update]
def pMoveTok {K : Type} (src dst tmp fl : K) : Prog K :=
  .seq (pRevTok src tmp fl) (.seq (.push dst .comma) (pRevMove tmp dst))
private lemma runs_pMoveTok {K : Type} [DecidableEq K] {src dst tmp fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h14 : src ≠ fl)
    (h23 : dst ≠ tmp) (h34 : tmp ≠ fl)
    {s : K → List Γ'} {bs : List Bool} {rest : List Γ'}
    (hsrc : s src = bTok bs ++ rest) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pMoveTok src dst tmp fl) s
      (update (update s src rest) dst (bTok bs ++ s dst))
      (6 * bs.length + 7) := by
  have h1 := runs_pRevTok h13 h14 h34 hsrc hfl
  rw [htmp, List.append_nil] at h1
  let s1 := update (update s src rest) tmp (bs.reverse.map .bit)
  have h2 := runsLe_push dst .comma s1
  have h3 := runs_pRevMove h23.symm (update s1 dst (.comma :: s1 dst))
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 (runsLe_seq h2 h3))
    (by simp [s1, h23.symm]; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
    simp_all [s1, h23.symm, update, bTok, ← List.map_reverse, List.append_assoc]
def pReadTok {K : Type} (src dst tmp fl : K) : Prog K :=
  .seq (pRevTok src tmp fl) (pRevMove tmp dst)
private lemma runs_pReadTok {K : Type} [DecidableEq K] {src dst tmp fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h14 : src ≠ fl)
    (h23 : dst ≠ tmp) (h34 : tmp ≠ fl)
    {s : K → List Γ'} {bs : List Bool} {rest : List Γ'}
    (hsrc : s src = bTok bs ++ rest) (hdst : s dst = []) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pReadTok src dst tmp fl) s
      (update (update s src rest) dst (bs.map .bit))
      (6 * bs.length + 6) := by
  have h1 := runs_pRevTok h13 h14 h34 hsrc hfl
  rw [htmp, List.append_nil] at h1
  have h2 := runs_pRevMove h23.symm (update (update s src rest) tmp (bs.reverse.map .bit))
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by simp; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
    simp_all [update, ← List.map_reverse]
def pDropTok {K : Type} (src tmp fl : K) : Prog K :=
  .seq (pRevTok src tmp fl) (pClear tmp)
private lemma runs_pDropTok {K : Type} [DecidableEq K] {src tmp fl : K}
    (h12 : src ≠ tmp) (h13 : src ≠ fl) (h23 : tmp ≠ fl)
    {s : K → List Γ'} {bs : List Bool} {rest : List Γ'}
    (hsrc : s src = bTok bs ++ rest) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pDropTok src tmp fl) s (update s src rest) (5 * bs.length + 6) := by
  have h1 := runs_pRevTok h12 h13 h23 hsrc hfl
  rw [htmp, List.append_nil] at h1
  have h2 := runs_pClear tmp (update (update s src rest) tmp (bs.reverse.map .bit))
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by simp; omega))
  funext j; by_cases a : j = src <;> by_cases b : j = tmp <;> simp_all [update]
def pCopyTok {K : Type} (src dst tmp fl : K) : Prog K :=
  .seq (pRevTok src tmp fl)
    (.seq (.push src .comma)
      (.seq (.push dst .comma)
        (.whileNE tmp (.popCases tmp .skip .skip
          (.seq (.push src (.bit false)) (.push dst (.bit false)))
          (.seq (.push src (.bit true)) (.push dst (.bit true)))
          .skip .skip .skip))))
private lemma runs_pCopyTok {K : Type} [DecidableEq K] {src dst tmp fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h14 : src ≠ fl)
    (h23 : dst ≠ tmp) (h34 : tmp ≠ fl)
    {s : K → List Γ'} {bs : List Bool} {rest : List Γ'}
    (hsrc : s src = bTok bs ++ rest) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pCopyTok src dst tmp fl) s
      (update s dst (bTok bs ++ s dst)) (7 * bs.length + 8) := by
  have h1 := runs_pRevTok h13 h14 h34 hsrc hfl
  rw [htmp, List.append_nil] at h1
  let s1 := update (update s src rest) tmp (bs.reverse.map .bit)
  have h2 := runsLe_push src .comma s1
  have h3 := runsLe_push dst .comma (update s1 src (.comma :: s1 src))
  let loop := Prog.whileNE tmp (.popCases tmp .skip .skip
    (.seq (.push src (.bit false)) (.push dst (.bit false)))
    (.seq (.push src (.bit true)) (.push dst (.bit true))) .skip .skip .skip)
  have go : ∀ (rs : List Bool) (st : K → List Γ'), st tmp = rs.map .bit →
      RunsLe loop st
        (update (update (update st tmp [])
          src (rs.reverse.map .bit ++ st src)) dst (rs.reverse.map .bit ++ st dst))
        (4 * rs.length + 1) := by
    intro rs; induction rs with
    | nil =>
      intro st hst; refine runsLe_eq rfl ?_ (runsLe_while_nil tmp _ st hst)
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
        simp_all [update]
    | cons b rs ih =>
      intro st hst
      let st1 := update (update (update st tmp (rs.map .bit))
        src (.bit b :: st src)) dst (.bit b :: st dst)
      have hb : RunsLe (.popCases tmp .skip .skip
          (.seq (.push src (.bit false)) (.push dst (.bit false)))
          (.seq (.push src (.bit true)) (.push dst (.bit true))) .skip .skip .skip) st st1 3 := by
        refine runsLe_pop tmp _ _ _ _ _ _ _ ?_
        have hp : RunsLe (.seq (.push src (.bit b)) (.push dst (.bit b)))
            (update st tmp (rs.map .bit)) st1 2 :=
          runsLe_eq rfl (by funext j; by_cases a : j = dst <;> by_cases c : j = src <;>
            by_cases d : j = tmp <;> simp_all [st1, update])
            (runsLe_seq (runsLe_push src (.bit b) _) (runsLe_push dst (.bit b) _))
        simp only [hst, List.map_cons, List.head?_cons, List.tail_cons]
        cases b <;> exact hp
      have h4 := ih st1 (by simp [st1, h13.symm, h23.symm])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons tmp _ (by simp [hst]) hb h4) (by simp; omega))
      funext j; by_cases a : j = dst <;> by_cases c : j = src <;> by_cases d : j = tmp <;>
        simp_all [st1, update, List.reverse_cons, List.append_assoc]
  let s3 := update (update s1 src (.comma :: s1 src))
    dst (.comma :: update s1 src (.comma :: s1 src) dst)
  have h4 := go bs.reverse s3 (by simp [s3, s1, h13.symm, h23.symm])
  refine runsLe_eq rfl ?_
    (runsLe_mono (runsLe_seq h1 (runsLe_seq h2 (runsLe_seq h3 h4))) (by simp; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = tmp <;>
    simp_all [s3, s1, update, bTok, List.append_assoc]
def pRevToks {K : Type} (src dst tmp fl : K) : Prog K :=
  .whileNE src (pMoveTok src dst tmp fl)
private lemma runs_pRevToks {K : Type} [DecidableEq K] {src dst tmp fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h14 : src ≠ fl)
    (h23 : dst ≠ tmp) (h24 : dst ≠ fl) (h34 : tmp ≠ fl)
    {s : K → List Γ'} {tss : List (List Bool)}
    (hsrc : s src = tss.flatMap bTok) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pRevToks src dst tmp fl) s
      (update (update s src []) dst (tss.reverse.flatMap bTok ++ s dst))
      (8 * (s src).length + 1) := by
  have go : ∀ (xs : List (List Bool)) (st : K → List Γ'),
      st src = xs.flatMap bTok → st tmp = [] → st fl = [] →
      RunsLe (pRevToks src dst tmp fl) st
        (update (update st src []) dst (xs.reverse.flatMap bTok ++ st dst))
        (8 * (xs.flatMap bTok).length + 1) := by
    intro xs; induction xs with
    | nil =>
      intro st hst _ _; refine runsLe_eq rfl ?_ (runsLe_while_nil src _ st hst)
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> simp_all [update]
    | cons bs xs ih =>
      intro st hst ht hf
      have hne : st src ≠ [] := by simp [hst, bTok]
      have h1 := runs_pMoveTok h12 h13 h14 h23 h34 (bs := bs) (rest := xs.flatMap bTok)
        (by simpa [List.flatMap_cons] using hst) ht hf
      have h2 := ih (update (update st src (xs.flatMap bTok))
          dst (bTok bs ++ st dst))
        (by simp [h12]) (by simp [h13.symm, h23.symm, ht]) (by simp [h14.symm, h24.symm, hf])
      refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_while_cons src _ hne h1 h2)
        (by simp [List.flatMap_cons, bTok_len]; omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;>
        simp_all [update, List.reverse_cons, List.flatMap_append, List.append_assoc]
  rw [hsrc]; exact go tss s hsrc htmp hfl
def pCopyToks {K : Type} (src dst buf tmp fl : K) : Prog K :=
  .seq (pRevToks src buf tmp fl)
    (.whileNE buf (.seq (pCopyTok buf src tmp fl) (pMoveTok buf dst tmp fl)))
private lemma runs_pCopyToks {K : Type} [DecidableEq K] {src dst buf tmp fl : K}
    (h12 : src ≠ dst) (h13 : src ≠ buf) (h14 : src ≠ tmp) (h15 : src ≠ fl)
    (h23 : dst ≠ buf) (h24 : dst ≠ tmp) (h25 : dst ≠ fl)
    (h34 : buf ≠ tmp) (h35 : buf ≠ fl) (h45 : tmp ≠ fl)
    {s : K → List Γ'} {tss : List (List Bool)}
    (hsrc : s src = tss.flatMap bTok) (hbuf : s buf = []) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pCopyToks src dst buf tmp fl) s
      (update s dst (tss.flatMap bTok ++ s dst))
      (24 * (s src).length + 2) := by
  have h1 := runs_pRevToks h13 h14 h15 h34 h35 h45 hsrc htmp hfl
  rw [hbuf, List.append_nil] at h1
  have go : ∀ (rs : List (List Bool)) (st : K → List Γ'),
      st buf = rs.flatMap bTok → st tmp = [] → st fl = [] →
      RunsLe (.whileNE buf (.seq (pCopyTok buf src tmp fl) (pMoveTok buf dst tmp fl))) st
        (update (update (update st buf [])
          src (rs.reverse.flatMap bTok ++ st src)) dst (rs.reverse.flatMap bTok ++ st dst))
        (16 * (rs.flatMap bTok).length + 1) := by
    intro rs; induction rs with
    | nil =>
      intro st hst _ _; refine runsLe_eq rfl ?_ (runsLe_while_nil buf _ st hst)
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = buf <;>
        simp_all [update]
    | cons bs rs ih =>
      intro st hst ht hf
      have hc := runs_pCopyTok h13.symm h34 h35 h14 h45 (bs := bs) (rest := rs.flatMap bTok)
        (by simpa [List.flatMap_cons] using hst) ht hf
      let stc := update st src (bTok bs ++ st src)
      have hm := runs_pMoveTok h23.symm h34 h35 h24 h45 (bs := bs) (rest := rs.flatMap bTok)
        (s := stc) (by simp [stc, h13.symm, hst, List.flatMap_cons])
        (by simp [stc, h14.symm, ht]) (by simp [stc, h15.symm, hf])
      have h2 := ih (update (update stc buf (rs.flatMap bTok))
          dst (bTok bs ++ stc dst))
        (by simp [h23.symm]) (by simp [stc, h24.symm, h34.symm, h14.symm, ht])
        (by simp [stc, h25.symm, h35.symm, h15.symm, hf])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons buf _ (by simp [hst, bTok]) (runsLe_seq hc hm) h2)
          (by simp [List.flatMap_cons, bTok_len]; omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = buf <;>
        simp_all [stc, update, List.reverse_cons, List.flatMap_append, List.append_assoc]
  have h2 := go tss.reverse
    (update (update s src []) buf (tss.reverse.flatMap bTok))
    (by simp) (by simp [h14.symm, h34.symm, htmp]) (by simp [h15.symm, h35.symm, hfl])
  have hlen_rev : (tss.reverse.flatMap bTok).length = (tss.flatMap bTok).length := by
    induction tss with
    | nil => rfl
    | cons x xs ih => simp [List.reverse_cons, List.flatMap_append, List.flatMap_cons, Nat.add_comm]
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by rw [hsrc, hlen_rev]; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = buf <;>
    simp_all [update]
def pEqBits {K : Type} (a b res : K) : Prog K :=
  .seq (.push res (.bit true))
    (.seq
      (.whileNE a (.popCases a .skip .skip
        (.popCases b (pClear res) .skip .skip (pClear res) .skip .skip .skip)
        (.popCases b (pClear res) .skip (pClear res) .skip .skip .skip .skip)
        .skip .skip .skip))
      (pIfNE b (.seq (pClear res) (pClear b)) .skip))
private lemma runs_pEqBits {K : Type} [DecidableEq K] {a b res : K}
    (hab : a ≠ b) (har : a ≠ res) (hbr : b ≠ res)
    {s : K → List Γ'} {xs ys : List Bool}
    (ha : s a = xs.map .bit) (hb : s b = ys.map .bit) (hr : s res = []) :
    RunsLe (pEqBits a b res) s
      (update (update (update s a []) b [])
        res (if xs == ys then [.bit true] else []))
      (6 * xs.length + 2 * ys.length + 9) := by
  let flag (ok : Bool) : List Γ' := if ok then [.bit true] else []
  have hclr_len : ∀ ok, (flag ok).length ≤ 1 := fun ok => by cases ok <;> simp [flag]
  let step := Prog.popCases a .skip .skip
    (.popCases b (pClear res) .skip .skip (pClear res) .skip .skip .skip)
    (.popCases b (pClear res) .skip (pClear res) .skip .skip .skip .skip) .skip .skip .skip
  have goW : ∀ (u v : List Bool) (ok : Bool) (st : K → List Γ'),
      st a = u.map .bit → st b = v.map .bit → st res = flag ok →
      RunsLe (.whileNE a step) st
        (update (update (update st a []) b ((v.drop u.length).map .bit))
          res (flag (ok && decide (u.length ≤ v.length ∧ u = v.take u.length))))
        (6 * u.length + 1) := by
    intro u; induction u with
    | nil =>
      intro v ok st hu hv hok; refine runsLe_eq rfl ?_ (runsLe_while_nil a step st hu)
      funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
        simp_all [update]
    | cons x xs ih =>
      intro v ok st hu hv hok
      have hcl := hclr_len ok
      cases v with
      | nil =>
        let st1 := update (update st a (xs.map .bit)) res (flag false)
        have hs1 : RunsLe step st st1 5 := by
          refine runsLe_pop a _ _ _ _ _ _ _ ?_
          simp only [hu, List.map_cons, List.head?_cons, List.tail_cons]
          have hp : RunsLe (pClear res)
              (update (update st a (xs.map .bit)) b []) st1 3 := by
            refine runsLe_eq rfl ?_
              (runsLe_mono (runs_pClear res _) (by simp [har.symm, hbr.symm, hok]; omega))
            funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
              simp_all [st1, flag, update]
          cases x
          · refine runsLe_pop b _ _ _ _ _ _ _ ?_
            simp only [update_of_ne hab.symm, hv, List.map_nil, List.head?_nil,
              List.tail_nil, Prog.selBranch]; exact hp
          · refine runsLe_pop b _ _ _ _ _ _ _ ?_
            simp only [update_of_ne hab.symm, hv, List.map_nil, List.head?_nil,
              List.tail_nil, Prog.selBranch]; exact hp
        have h2 := ih [] false st1 (by simp [st1, har]) (by simp [st1, hab.symm, hbr, hv])
          (by simp [st1])
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons a step (by simp [hu]) hs1 h2) (by simp; omega))
        funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
          simp_all [st1, update]
      | cons y ys =>
        let ok' := ok && (x == y)
        let st1 := update (update (update st a (xs.map .bit))
          b (ys.map .bit)) res (flag ok')
        have hs1 : RunsLe step st st1 5 := by
          refine runsLe_pop a _ _ _ _ _ _ _ ?_
          simp only [hu, List.map_cons, List.head?_cons, List.tail_cons]
          have heq_br : x = y → RunsLe .skip
              (update (update st a (xs.map .bit)) b (ys.map .bit)) st1 3 :=
            fun hxy => runsLe_mono (runsLe_eq rfl (by
              funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
                simp_all [st1, ok', update]) (runsLe_skip _)) (by omega)
          have hne_br : x ≠ y → RunsLe (pClear res)
              (update (update st a (xs.map .bit)) b (ys.map .bit)) st1 3 :=
            fun hxy => runsLe_eq rfl (by
              have : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
              funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
                simp_all [st1, ok', flag, update])
              (runsLe_mono (runs_pClear res _) (by simp [har.symm, hbr.symm, hok]; omega))
          cases x
          · refine runsLe_pop b _ _ _ _ _ _ _ (T := 3) ?_
            simp only [update_of_ne hab.symm, hv, List.map_cons, List.head?_cons,
              List.tail_cons, Prog.selBranch]
            cases y
            · exact heq_br rfl
            · exact hne_br (by decide)
          · refine runsLe_pop b _ _ _ _ _ _ _ (T := 3) ?_
            simp only [update_of_ne hab.symm, hv, List.map_cons, List.head?_cons,
              List.tail_cons, Prog.selBranch]
            cases y
            · exact hne_br (by decide)
            · exact heq_br rfl
        have h2 := ih ys ok' st1 (by simp [st1, hab, har]) (by simp [st1, hbr]) (by simp [st1])
        have hbool : (ok' && decide (xs.length ≤ ys.length ∧ xs = ys.take xs.length)) =
            (ok && decide ((x :: xs).length ≤ (y :: ys).length ∧
              (x :: xs) = (y :: ys).take (x :: xs).length)) := by
          dsimp only [ok']; cases ok
          · rfl
          · simp only [Bool.true_and, List.length_cons, Nat.add_le_add_iff_right,
              List.take_succ_cons, List.cons.injEq]
            by_cases hxy : x = y <;> by_cases hlen : xs.length ≤ ys.length
            · by_cases he : xs = ys.take xs.length
              · rw [decide_eq_true ⟨hlen, he⟩, decide_eq_true ⟨hlen, hxy, he⟩]; simp [hxy]
              · rw [decide_eq_false (fun h => he h.2), decide_eq_false (fun h => he h.2.2)]; simp
            · simp [hxy, hlen]
            · simp [hxy, hlen]
            · simp [hxy, hlen]
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons a step (by simp [hu]) hs1 h2) (by simp; omega))
        rw [hbool]
        funext j; by_cases c : j = res <;> by_cases d : j = b <;> by_cases e : j = a <;>
          simp_all [st1, update]
  have h0 := runsLe_push res (.bit true) s
  rw [hr] at h0
  have h1 := goW xs ys true (update s res [.bit true])
    (by simp [har, ha]) (by simp [hbr, hb]) (by simp [flag])
  let sm := update (update (update (update s res [.bit true])
    a []) b ((ys.drop xs.length).map .bit))
    res (flag (true && decide (xs.length ≤ ys.length ∧ xs = ys.take xs.length)))
  have h2 : RunsLe (pIfNE b (.seq (pClear res) (pClear b)) .skip) sm
      (update (update (update s a []) b [])
        res (if xs == ys then [.bit true] else [])) (2 * ys.length + 7) := by
    by_cases hdrop : ys.drop xs.length = []
    · have hle_yx : ys.length ≤ xs.length := List.drop_eq_nil_iff.mp hdrop
      have hb_nil : sm b = [] := by simp [sm, hbr, hdrop]
      have hiff : (xs.length ≤ ys.length ∧ xs = ys.take xs.length) ↔ xs = ys := by
        constructor
        · rintro ⟨hxy, he⟩; rw [he, List.take_of_length_le hle_yx]
        · rintro rfl; simp
      refine runsLe_eq rfl ?_ (runsLe_mono (runs_pIfNE_nil hb_nil (runsLe_skip sm)) (by omega))
      have hres : sm res = (if xs == ys then [.bit true] else []) := by
        simp only [sm, update_self, Bool.true_and, flag]
        by_cases hxy : xs = ys
        · rw [if_pos (decide_eq_true (hiff.mpr hxy)), if_pos (beq_iff_eq.mpr hxy)]
        · rw [if_neg (by simpa [hiff] using hxy), if_neg (by simpa [beq_iff_eq] using hxy)]
      funext j; by_cases c : j = res
      · subst c; simpa using hres
      · by_cases d : j = b
        · subst d; simp [c, hb_nil]
        · by_cases e : j = a <;> simp [sm, update, c, d, e, har, hab]
    · have hlt : xs.length < ys.length := by
        by_contra hge; exact hdrop (List.drop_eq_nil_iff.mpr (by omega))
      have hne_xy : (xs == ys) = false := beq_eq_false_iff_ne.mpr (fun e => by subst e; omega)
      have hb_ne : sm b ≠ [] := by simp [sm, hbr, hlt]
      have hc := runsLe_seq (runs_pClear res sm) (runs_pClear b (update sm res []))
      have hsr : (sm res).length ≤ 1 := by simp only [sm, update_self]; exact hclr_len _
      have hsb : (update sm res [] b).length ≤ ys.length := by simp [sm, hbr]
      refine runsLe_eq rfl ?_ (runsLe_mono (runs_pIfNE_ne hb_ne hc) (by omega))
      rw [hne_xy, if_neg Bool.false_ne_true]
      funext j; by_cases c : j = res
      · subst c; simp [hbr.symm]
      · by_cases d : j = b
        · subst d; simp [c]
        · by_cases e : j = a <;> simp [sm, update, c, d, e, har, hab]
  exact runsLe_mono (runsLe_seq h0 (runsLe_seq h1 h2)) (by omega)
private def incBL : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBL bs
private def decBL : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: decBL bs
private lemma encNat_zero : Computability.encodeNat 0 = [] := rfl
private lemma encNat_bit (b : Bool) (n : ℕ) :
    Computability.encodeNat (Nat.bit b n) =
      if b = false ∧ n = 0 then [] else b :: Computability.encodeNat n := by
  have hnum : ∀ (c : Bool) (m : Num),
      Computability.encodeNum (m.bit c) =
        if c = false ∧ m = 0 then [] else c :: Computability.encodeNum m := by
    intro c m; cases c <;> cases m <;> rfl
  have hrt : ∀ m : Num, ((m : ℕ) : Num) = m := by
    have hadd : ∀ p : PosNum, p + p = p.bit0 := fun p => by
      induction p with
      | one => rfl
      | bit0 p ih => show PosNum.bit0 (p + p) = _; rw [ih]
      | bit1 p ih => show PosNum.bit0 (p + p).succ = _; rw [ih]; rfl
    have hpos : ∀ p : PosNum, ((p : ℕ) : Num) = Num.pos p := fun p => by
      induction p with
      | one => rfl
      | bit0 p ih =>
        rw [show ((p.bit0 : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) by simp [PosNum.cast_bit0],
            Nat.cast_add, ih]; exact congrArg Num.pos (hadd p)
      | bit1 p ih =>
        rw [show ((p.bit1 : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) + 1 by simp [PosNum.cast_bit1],
            Nat.cast_add, Nat.cast_add, ih]
        change Num.pos (p + p) + 1 = Num.pos p.bit1; rw [hadd p]; rfl
    intro m; cases m with | zero => rfl | pos p => exact hpos p
  have hcast : ((Nat.bit b n : ℕ) : Num) = (n : Num).bit b := by
    have heq : ((Nat.bit b n : ℕ) : ℕ) = (((n : Num).bit b : Num) : ℕ) := by
      cases b <;> simp [Nat.bit, Num.bit, Num.cast_bit0, Num.cast_bit1, two_mul]
    rw [heq, hrt]
  have h0 : ((n : Num) = 0) ↔ n = 0 := by
    constructor
    · intro h; have := congrArg (fun x : Num => (x : ℕ)) h; simpa using this
    · rintro rfl; rfl
  unfold Computability.encodeNat; rw [hcast, hnum]
  by_cases hb : b = false ∧ n = 0
  · rw [if_pos ⟨hb.1, h0.mpr hb.2⟩, if_pos hb]
  · rw [if_neg (fun h => hb ⟨h.1, h0.mp h.2⟩), if_neg hb]
private lemma encNat_eq_nil (n : ℕ) : Computability.encodeNat n = [] ↔ n = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp [encNat_zero]
  | bit b n _ =>
    rw [encNat_bit]; cases b <;> cases n <;> simp [Nat.bit]
private lemma encNat_len_le (n : ℕ) : (Computability.encodeNat n).length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp [encNat_zero]
  | bit b n ih =>
    rw [encNat_bit]; split_ifs with h
    · simp
    · simp only [List.length_cons]; cases b <;> simp [Nat.bit] at h ⊢ <;> omega
private lemma encNat_mono {a b : ℕ} (h : a ≤ b) :
    (Computability.encodeNat a).length ≤ (Computability.encodeNat b).length := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp [encNat_zero]
  | bit ba na ih =>
    induction b using Nat.binaryRec with
    | zero =>
      have : Nat.bit ba na = 0 := by omega
      rw [this]
    | bit bb nb _ =>
      rw [encNat_bit ba na, encNat_bit bb nb]
      by_cases ha0 : ba = false ∧ na = 0
      · simp [ha0]
      · have hb0 : ¬(bb = false ∧ nb = 0) := by
          rintro ⟨rfl, rfl⟩; cases ba <;> simp_all [Nat.bit]
        rw [if_neg ha0, if_neg hb0, List.length_cons, List.length_cons]
        exact Nat.succ_le_succ (ih (by cases ba <;> cases bb <;> simp [Nat.bit] at h <;> omega))
private lemma incBL_encNat (n : ℕ) :
    incBL (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    cases b
    · cases m with
      | zero => rfl
      | succ k =>
        have h1 : Nat.bit false (k + 1) + 1 = Nat.bit true (k + 1) := by simp [Nat.bit]
        rw [h1, encNat_bit, encNat_bit]; simp [incBL]
    · have h1 : Nat.bit true m + 1 = Nat.bit false (m + 1) := by simp [Nat.bit]; omega
      rw [h1, encNat_bit, encNat_bit]; simp [incBL, ih]
private lemma decBL_encNat (n : ℕ) :
    decBL (Computability.encodeNat (n + 1)) = Computability.encodeNat n := by
  rw [← incBL_encNat]
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    rw [encNat_bit]
    cases b
    · cases m with
      | zero => rfl
      | succ k =>
        have hne : Computability.encodeNat (k + 1) ≠ [] := (encNat_eq_nil _).not.mpr (by omega)
        cases h : Computability.encodeNat (k + 1) with
        | nil => exact absurd h hne
        | cons c cs => rfl
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, incBL, decBL, ih]
def pIncBits {K : Type} (bits tmp fl : K) : Prog K :=
  .seq (.push fl .blank)
    (.seq
      (.whileNE fl (.popCases bits
        (.seq (.push bits (.bit true)) (pPop1 fl))
        (pPop1 fl)
        (.seq (.push bits (.bit true)) (pPop1 fl))
        (.push tmp (.bit false))
        (pPop1 fl) (pPop1 fl) (pPop1 fl)))
      (pRevMove tmp bits))
private lemma runs_pIncBits {K : Type} [DecidableEq K] {bits tmp fl : K}
    (h12 : bits ≠ tmp) (h13 : bits ≠ fl) (h23 : tmp ≠ fl)
    {s : K → List Γ'} {n : ℕ}
    (hb : s bits = (Computability.encodeNat n).map .bit) (ht : s tmp = []) (hf : s fl = []) :
    RunsLe (pIncBits bits tmp fl) s
      (update s bits ((Computability.encodeNat (n + 1)).map .bit))
      (6 * (Computability.encodeNat n).length + 7) := by
  let body := Prog.popCases bits
    (.seq (.push bits (.bit true)) (pPop1 fl)) (pPop1 fl)
    (.seq (.push bits (.bit true)) (pPop1 fl)) (.push tmp (.bit false))
    (pPop1 fl) (pPop1 fl) (pPop1 fl)
  let loop := Prog.whileNE fl body
  have goL : ∀ (bs : List Bool) (acc : List Γ') (st : K → List Γ'),
      st bits = bs.map .bit → st tmp = acc → st fl = [.blank] →
      ∃ pfx sfx, (incBL bs).map .bit = pfx.reverse ++ sfx ∧ pfx.length ≤ bs.length ∧
        RunsLe loop st
          (update (update (update st fl []) bits sfx) tmp (pfx ++ acc))
          (3 * bs.length + 5) := by
    intro bs; induction bs with
    | nil =>
      intro acc st hst hta hfl'
      refine ⟨[], [.bit true], rfl, le_rfl, ?_⟩
      let st1 := update (update st bits [.bit true]) fl []
      have hs1 : RunsLe body st st1 3 := by
        refine runsLe_pop bits _ _ _ _ _ _ _ (T := 2) ?_
        simp only [hst, List.map_nil, List.head?_nil, List.tail_nil, Prog.selBranch]
        exact runsLe_eq rfl (by simp [st1, h13.symm, hfl'])
          (runsLe_seq (runsLe_push bits (.bit true) _) (runs_pPop1 fl _))
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons fl _ (by simp [hfl']) hs1 (runsLe_while_nil fl body st1 (T := 1) (by simp [st1])))
        (by omega))
      funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
        simp_all [st1, update]
    | cons x xs ih =>
      intro acc st hst hta hfl'
      cases x with
      | false =>
        refine ⟨[], .bit true :: xs.map .bit, rfl, Nat.zero_le _, ?_⟩
        let st1 := update (update st bits (.bit true :: xs.map .bit)) fl []
        have hs1 : RunsLe body st st1 3 := by
          refine runsLe_pop bits _ _ _ _ _ _ _ (T := 2) ?_
          simp only [hst, List.map_cons, List.head?_cons, List.tail_cons, Prog.selBranch]
          exact runsLe_eq rfl (by simp [st1, h13.symm, hfl'])
            (runsLe_seq (runsLe_push bits (.bit true) _) (runs_pPop1 fl _))
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons fl _ (by simp [hfl']) hs1 (runsLe_while_nil fl body st1 (T := 1) (by simp [st1])))
          (by simp))
        funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
          simp_all [st1, update]
      | true =>
        let st1 := update (update st bits (xs.map .bit)) tmp (.bit false :: acc)
        have hs1 : RunsLe body st st1 2 := by
          refine runsLe_pop bits _ _ _ _ _ _ _ (T := 1) ?_
          simp only [hst, List.map_cons, List.head?_cons, List.tail_cons, Prog.selBranch]
          exact runsLe_eq rfl (by simp [st1, h12.symm, hta]) (runsLe_push tmp (.bit false) _)
        obtain ⟨pfx, sfx, heq, hpl, hr⟩ := ih (.bit false :: acc) st1
          (by simp [st1, h12]) (by simp [st1]) (by simp [st1, h13.symm, h23.symm, hfl'])
        refine ⟨pfx ++ [.bit false], sfx, by simp [incBL, heq], by simp; omega, ?_⟩
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons fl _ (by simp [hfl']) hs1 hr) (by simp; omega))
        funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
          simp_all [st1, update, List.append_assoc]
  have h0 := runsLe_push fl .blank s; rw [hf] at h0
  obtain ⟨pfx, sfx, heq, hpl, h1⟩ := goL (Computability.encodeNat n) []
    (update s fl [.blank]) (by simp [h13, hb]) (by simp [h23, ht]) (by simp)
  rw [List.append_nil] at h1
  have h2 := runs_pRevMove h12.symm
    (update (update (update (update s fl [.blank]) fl [])
      bits sfx) tmp pfx)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h0 (runsLe_seq h1 h2)) (by simp; omega))
  rw [incBL_encNat] at heq
  funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
    simp_all [update]
def pDecBits {K : Type} (bits tmp fl : K) : Prog K :=
  .seq (.push fl .blank)
    (.seq
      (.whileNE fl (.popCases bits
        (pPop1 fl) (pPop1 fl)
        (.push tmp (.bit true))
        (.seq (pIfNE bits (.push bits (.bit false)) .skip) (pPop1 fl))
        (pPop1 fl) (pPop1 fl) (pPop1 fl)))
      (pRevMove tmp bits))
private lemma runs_pDecBits {K : Type} [DecidableEq K] {bits tmp fl : K}
    (h12 : bits ≠ tmp) (h13 : bits ≠ fl) (h23 : tmp ≠ fl)
    {s : K → List Γ'} {n : ℕ}
    (hb : s bits = (Computability.encodeNat (n + 1)).map .bit) (ht : s tmp = []) (hf : s fl = []) :
    RunsLe (pDecBits bits tmp fl) s
      (update s bits ((Computability.encodeNat n).map .bit))
      (6 * (Computability.encodeNat (n + 1)).length + 9) := by
  let body := Prog.popCases bits
    (pPop1 fl) (pPop1 fl) (.push tmp (.bit true))
    (.seq (pIfNE bits (.push bits (.bit false)) .skip) (pPop1 fl))
    (pPop1 fl) (pPop1 fl) (pPop1 fl)
  let loop := Prog.whileNE fl body
  have goL : ∀ (bs : List Bool) (acc : List Γ') (st : K → List Γ'),
      st bits = bs.map .bit → st tmp = acc → st fl = [.blank] →
      ∃ pfx sfx, (decBL bs).map .bit = pfx.reverse ++ sfx ∧ pfx.length ≤ bs.length ∧
        RunsLe loop st
          (update (update (update st fl []) bits sfx) tmp (pfx ++ acc))
          (3 * bs.length + 7) := by
    intro bs; induction bs with
    | nil =>
      intro acc st hst hta hfl'
      refine ⟨[], [], rfl, le_rfl, ?_⟩
      let st1 := update (update st bits []) fl []
      have hs1 : RunsLe body st st1 2 := by
        refine runsLe_pop bits _ _ _ _ _ _ _ (T := 1) ?_
        simp only [hst, List.map_nil, List.head?_nil, List.tail_nil, Prog.selBranch]
        exact runsLe_eq rfl (by simp [st1, h13.symm, hfl']) (runs_pPop1 fl _)
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons fl _ (by simp [hfl']) hs1 (runsLe_while_nil fl body st1 (T := 1) (by simp [st1])))
        (by omega))
      funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
        simp_all [st1, update]
    | cons x xs ih =>
      intro acc st hst hta hfl'
      cases x with
      | true =>
        let sfx : List Γ' := match xs with | [] => [] | y :: ys => (.bit false :: .bit y :: ys.map .bit)
        have hdec : (decBL (true :: xs)).map .bit = sfx := by cases xs <;> rfl
        refine ⟨[], sfx, hdec, Nat.zero_le _, ?_⟩
        let st1 := update (update st bits sfx) fl []
        have hs1 : RunsLe body st st1 5 := by
          refine runsLe_pop bits _ _ _ _ _ _ _ (T := 4) ?_
          simp only [hst, List.map_cons, List.head?_cons, List.tail_cons, Prog.selBranch]
          have hif : RunsLe (pIfNE bits (.push bits (.bit false)) .skip)
              (update st bits (xs.map .bit)) (update st bits sfx) 3 := by
            cases xs with
            | nil =>
              exact runsLe_mono (runs_pIfNE_nil (by simp) (runsLe_skip _)) (by omega)
            | cons y ys =>
              exact runsLe_eq rfl (by simp [sfx])
                (runs_pIfNE_ne (by simp) (runsLe_push bits (.bit false) _))
          exact runsLe_eq rfl (by simp [st1, h13.symm, hfl']) (runsLe_seq hif (runs_pPop1 fl _))
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons fl _ (by simp [hfl']) hs1 (runsLe_while_nil fl body st1 (T := 1) (by simp [st1])))
          (by simp))
        funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
          simp_all [st1, update]
      | false =>
        let st1 := update (update st bits (xs.map .bit)) tmp (.bit true :: acc)
        have hs1 : RunsLe body st st1 2 := by
          refine runsLe_pop bits _ _ _ _ _ _ _ (T := 1) ?_
          simp only [hst, List.map_cons, List.head?_cons, List.tail_cons, Prog.selBranch]
          exact runsLe_eq rfl (by simp [st1, h12.symm, hta]) (runsLe_push tmp (.bit true) _)
        obtain ⟨pfx, sfx, heq, hpl, hr⟩ := ih (.bit true :: acc) st1
          (by simp [st1, h12]) (by simp [st1]) (by simp [st1, h13.symm, h23.symm, hfl'])
        refine ⟨pfx ++ [.bit true], sfx, by simp [decBL, heq], by simp; omega, ?_⟩
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons fl _ (by simp [hfl']) hs1 hr) (by simp; omega))
        funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
          simp_all [st1, update, List.append_assoc]
  have h0 := runsLe_push fl .blank s; rw [hf] at h0
  obtain ⟨pfx, sfx, heq, hpl, h1⟩ := goL (Computability.encodeNat (n + 1)) []
    (update s fl [.blank]) (by simp [h13, hb]) (by simp [h23, ht]) (by simp)
  rw [List.append_nil] at h1
  have h2 := runs_pRevMove h12.symm
    (update (update (update (update s fl [.blank]) fl [])
      bits sfx) tmp pfx)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h0 (runsLe_seq h1 h2)) (by simp; omega))
  rw [decBL_encNat] at heq
  funext j; by_cases a : j = bits <;> by_cases b : j = tmp <;> by_cases c : j = fl <;>
    simp_all [update]
def pBarToEnc {K : Type} (bar dst bits tmp fl : K) : Prog K :=
  .seq (.whileNE bar (.seq (pPop1 bar) (pIncBits bits tmp fl)))
    (.seq (.push dst .comma) (.seq (pRevMove bits tmp) (pRevMove tmp dst)))
private lemma runs_pBarToEnc {K : Type} [DecidableEq K] {bar dst bits tmp fl : K}
    (h12 : bar ≠ dst) (h13 : bar ≠ bits) (h14 : bar ≠ tmp) (h15 : bar ≠ fl)
    (h23 : dst ≠ bits) (h24 : dst ≠ tmp)
    (h34 : bits ≠ tmp) (h35 : bits ≠ fl) (h45 : tmp ≠ fl)
    {s : K → List Γ'} {x : ℕ}
    (hbar : s bar = uBar x) (hbits : s bits = []) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pBarToEnc bar dst bits tmp fl) s
      (update (update s bar []) dst (OMA.S_mo_419290.encodeNat x ++ s dst))
      (12 * (x + 1) * (x + 1)) := by
  have go : ∀ (k acc : ℕ) (st : K → List Γ'),
      st bar = uBar k → st bits = (Computability.encodeNat acc).map .bit →
      st tmp = [] → st fl = [] →
      RunsLe (.whileNE bar (.seq (pPop1 bar) (pIncBits bits tmp fl))) st
        (update (update st bar [])
          bits ((Computability.encodeNat (acc + k)).map .bit))
        (k * (6 * (acc + k) + 9) + 1) := by
    intro k; induction k with
    | zero =>
      intro acc st hb hbi _ _
      refine runsLe_eq rfl ?_ (runsLe_while_nil bar _ st hb)
      funext j; by_cases a : j = bits <;> by_cases b : j = bar <;> simp_all [update, uBar]
    | succ k ih =>
      intro acc st hb hbi ht hf
      have hp := runs_pPop1 bar st
      rw [hb, uBar_succ, List.tail_cons] at hp
      have hi := runs_pIncBits h34 h35 h45 (n := acc) (s := update st bar (uBar k))
        (by simp [h13.symm, hbi]) (by simp [h14.symm, ht]) (by simp [h15.symm, hf])
      have h2 := ih (acc + 1) (update (update st bar (uBar k))
          bits ((Computability.encodeNat (acc + 1)).map .bit))
        (by simp [h13]) (by simp)
        (by simp [h34.symm, h14.symm, ht]) (by simp [h35.symm, h15.symm, hf])
      have hle_l : (Computability.encodeNat acc).length ≤ acc + (k + 1) :=
        le_trans (encNat_len_le acc) (by omega)
      have htime : 1 + (1 + (6 * (Computability.encodeNat acc).length + 7)) +
          (k * (6 * (acc + 1 + k) + 9) + 1) ≤ (k + 1) * (6 * (acc + (k + 1)) + 9) + 1 := by
        rw [show acc + 1 + k = acc + (k + 1) by omega, Nat.add_one_mul]; linarith
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons bar _ (by simp [hb, uBar_succ]) (runsLe_seq hp hi) h2) htime)
      rw [show acc + 1 + k = acc + (k + 1) by omega]
      funext j; by_cases a : j = bits <;> by_cases b : j = bar <;> simp_all [update]
  have h1 := go x 0 s hbar (by simp [hbits, encNat_zero]) htmp hfl
  simp only [Nat.zero_add] at h1
  let sm := update (update s bar []) bits ((Computability.encodeNat x).map .bit)
  have h2 := runsLe_push dst .comma sm
  have h3 := runs_pRevMove h34 (update sm dst (.comma :: sm dst))
  have h4 := runs_pRevMove h24.symm
    (update (update (update sm dst (.comma :: sm dst)) bits [])
      tmp ((update sm dst (.comma :: sm dst) bits).reverse ++
        update sm dst (.comma :: sm dst) tmp))
  have hxl := encNat_len_le x
  have htot : x * (6 * x + 9) + 1 +
      (1 + (3 * (Computability.encodeNat x).length + 1 +
        (3 * (Computability.encodeNat x).length + 1))) ≤ 12 * (x + 1) * (x + 1) := by
    nlinarith
  refine runsLe_eq rfl ?_
    (runsLe_mono (runsLe_seq h1 (runsLe_seq h2 (runsLe_seq h3 h4)))
      (by simp [sm, h23.symm, h24.symm, h34.symm, h14.symm, htmp]; exact htot))
  funext j; by_cases a : j = dst <;> by_cases b : j = bar <;> by_cases c : j = bits <;>
    by_cases d : j = tmp <;>
    simp_all [sm, h23.symm, h24.symm, h34.symm, h14.symm, update,
      OMA.S_mo_419290.encodeNat, ← List.map_reverse, List.append_assoc]
def verifyTask (pair : TaskInstance × List Bool) : Bool :=
  let inst := pair.1
  let w := pair.2
  decide (w.length = inst.n) &&
    decide (listCost (List.ofFn fun i : Fin inst.n => (inst.pi i : ℕ))
      (fun i => w.getD i false) ≤ inst.bound)
private lemma cost_eq_listCost_ofFn (inst : TaskInstance) (w : List Bool) (hw : w.length = inst.n) :
    cost inst.pi (fun i : Fin inst.n => w.getD i.1 false) =
      listCost (List.ofFn fun i : Fin inst.n => (inst.pi i : ℕ)) (fun i => w.getD i false) := by
  have hcnt : ∀ (f : Fin inst.n → ℕ) (g : ℕ × ℕ → Bool),
      ((List.finRange inst.n).zip ((List.finRange inst.n).drop 1)).countP
        (fun p => g (f p.1, f p.2)) =
      (adjPairs ((List.finRange inst.n).map f)).countP g := by
    intro f g
    have : ∀ xs : List (Fin inst.n), (xs.zip (xs.drop 1)).map (fun p => (f p.1, f p.2)) =
        adjPairs (xs.map f) := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih => cases as with
        | nil => rfl
        | cons b bs =>
          change (f a, f b) :: ((b :: bs).zip ((b :: bs).drop 1)).map (fun p => (f p.1, f p.2)) =
            (f a, f b) :: adjPairs ((b :: bs).map f)
          rw [ih]
    rw [← this (List.finRange inst.n), List.countP_map]; rfl
  have _ := hw
  unfold cost listCost
  have c1 := hcnt (fun i : Fin inst.n => i.1) (fun p => !w.getD p.1 false && !w.getD p.2 false)
  have c2 := hcnt (fun i : Fin inst.n => (inst.pi i : ℕ))
    (fun p => w.getD p.1 false && w.getD p.2 false)
  have hr : (List.finRange inst.n).map (fun i : Fin inst.n => i.1) = List.range inst.n :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  have ho : (List.finRange inst.n).map (fun i : Fin inst.n => (inst.pi i : ℕ)) =
      List.ofFn (fun i : Fin inst.n => (inst.pi i : ℕ)) :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hr] at c1; rw [ho] at c2; simp only [List.length_ofFn]
  exact congrArg₂ (· + ·) c1 c2
private lemma encodeInstance_len_ge_n (inst : TaskInstance) :
    inst.n ≤ (encodeInstance inst).length := by
  have hfl : ∀ l : List ℕ, l.length ≤ (l.flatMap OMA.S_mo_419290.encodeNat).length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [OMA.S_mo_419290.encodeNat]; omega
  have := hfl (List.ofFn fun i : Fin inst.n => (inst.pi i : ℕ))
  simp only [List.length_ofFn] at this
  simp only [encodeInstance, List.length_append]; omega
def pAdjCount {K : Type} (src cost prev tmp fl : K) (want : Bool) : Prog K :=
  let onBit (b : Bool) : Prog K :=
    .seq (.popCases prev .skip .skip
      (if (!want) && (b == want) then pIncBits cost tmp fl else .skip)
      (if want && (b == want) then pIncBits cost tmp fl else .skip)
      .skip .skip .skip)
      (.push prev (.bit b))
  .seq (.whileNE src (.popCases src .skip .skip (onBit false) (onBit true) .skip .skip .skip))
    (pClear prev)
private lemma runs_pAdjCount {K : Type} [DecidableEq K] {src cost prev tmp fl : K}
    (h12 : src ≠ cost) (h13 : src ≠ prev) (h14 : src ≠ tmp) (h15 : src ≠ fl)
    (h23 : cost ≠ prev) (h24 : cost ≠ tmp) (h25 : cost ≠ fl)
    (h34 : prev ≠ tmp) (h35 : prev ≠ fl) (h45 : tmp ≠ fl)
    (want : Bool) {s : K → List Γ'} {bs : List Bool} {c0 : ℕ}
    (hsrc : s src = bs.map .bit) (hcost : s cost = (Computability.encodeNat c0).map .bit)
    (hprev : s prev = []) (htmp : s tmp = []) (hfl : s fl = []) :
    RunsLe (pAdjCount src cost prev tmp fl want) s
      (update (update s src []) cost
        ((Computability.encodeNat
          (c0 + (adjPairs bs).countP (fun p => (p.1 == want) && (p.2 == want)))).map .bit))
      ((bs.length + 1) * (6 * (c0 + bs.length) + 14)) := by
  let onBit (b : Bool) : Prog K :=
    .seq (.popCases prev .skip .skip
      (if (!want) && (b == want) then pIncBits cost tmp fl else .skip)
      (if want && (b == want) then pIncBits cost tmp fl else .skip)
      .skip .skip .skip) (.push prev (.bit b))
  let body := Prog.popCases src .skip .skip (onBit false) (onBit true) .skip .skip .skip
  have go : ∀ (xs : List Bool) (pr : Option Bool) (c : ℕ) (st : K → List Γ'),
      st src = xs.map .bit → st cost = (Computability.encodeNat c).map .bit →
      st prev = (match pr with | none => [] | some b => [.bit b]) →
      st tmp = [] → st fl = [] →
      ∃ pr' : Option Bool,
        RunsLe (.whileNE src body) st
          (update (update (update st src []) cost
            ((Computability.encodeNat (c + (match pr with
              | none => (adjPairs xs).countP (fun p => (p.1 == want) && (p.2 == want))
              | some a => (adjPairs (a :: xs)).countP
                  (fun p => (p.1 == want) && (p.2 == want))))).map .bit))
            prev (match pr' with | none => [] | some b => [.bit b]))
          (xs.length * (6 * (c + xs.length) + 12) + 1) := by
    intro xs; induction xs with
    | nil =>
      intro pr c st hs hc hp _ _
      refine ⟨pr, runsLe_eq rfl ?_ (runsLe_while_nil src _ st hs)⟩
      cases pr <;> (funext j; by_cases a : j = prev <;> by_cases b : j = cost <;>
        by_cases d : j = src <;> simp_all [adjPairs, update])
    | cons x xs ih =>
      intro pr c st hs hc hp ht hf
      let hit : Bool := match pr with | none => false | some a => (a == want) && (x == want)
      let c1 : ℕ := c + if hit then 1 else 0
      let st1 := update (update (update st src (xs.map .bit))
        cost ((Computability.encodeNat c1).map .bit)) prev [.bit x]
      have hcl : (Computability.encodeNat c).length ≤ c := encNat_len_le c
      have hstep : RunsLe body st st1 (6 * c + 11) := by
        refine runsLe_mono (runsLe_pop src _ _ _ _ _ _ _ (T := 6 * c + 9) ?_) (by omega)
        simp only [hs, List.map_cons, List.head?_cons, List.tail_cons]
        have hob : RunsLe (onBit x) (update st src (xs.map .bit)) st1 (6 * c + 9) := by
          let sm := update (update (update st src (xs.map .bit))
            prev []) cost ((Computability.encodeNat c1).map .bit)
          have hpr : RunsLe (.popCases prev .skip .skip
              (if (!want) && (x == want) then pIncBits cost tmp fl else .skip)
              (if want && (x == want) then pIncBits cost tmp fl else .skip)
              .skip .skip .skip) (update st src (xs.map .bit)) sm (6 * c + 8) := by
            refine runsLe_pop prev _ _ _ _ _ _ _ (T := 6 * c + 7) ?_
            simp only [update_of_ne h13.symm, hp]
            cases pr with
            | none =>
              exact runsLe_mono (runsLe_eq rfl (by
                funext j; by_cases a : j = cost <;> by_cases b : j = prev <;> by_cases d : j = src <;>
                  simp_all [sm, c1, hit, update]) (runsLe_skip _)) (by omega)
            | some a =>
              have hbr : RunsLe (if (a == want) && (x == want) then pIncBits cost tmp fl else .skip)
                  (update (update st src (xs.map .bit)) prev []) sm (6 * c + 7) := by
                cases hcond : ((a == want) && (x == want))
                · exact runsLe_mono (runsLe_eq rfl (by
                    funext j; by_cases u : j = cost
                    · subst u; simp [sm, c1, hit, hcond, h12.symm, h23, hc]
                    · by_cases v : j = prev <;> by_cases d : j = src <;>
                        simp [sm, update, u, v, d, h12, h13, h23.symm])
                    (runsLe_skip _)) (by omega)
                · refine runsLe_eq rfl (by simp [sm, c1, hit, hcond])
                    (runsLe_mono (runs_pIncBits h24 h25 h45 (n := c)
                      (by simp [h12.symm, h23, hc]) (by simp [h14.symm, h34.symm, ht])
                      (by simp [h15.symm, h35.symm, hf])) (by omega))
              cases a
              · simp only [List.head?_cons, List.tail_cons, Prog.selBranch]
                have he : ((!want) && (x == want)) = ((false == want) && (x == want)) := by
                  cases want <;> rfl
                rwa [he]
              · simp only [List.head?_cons, List.tail_cons, Prog.selBranch]
                have he : (want && (x == want)) = ((true == want) && (x == want)) := by
                  cases want <;> rfl
                rwa [he]
          exact runsLe_eq rfl (by
            funext j; by_cases a : j = prev <;> by_cases b : j = cost <;> by_cases d : j = src <;>
              simp_all [sm, st1, update])
            (runsLe_mono (runsLe_seq hpr (runsLe_push prev (.bit x) sm)) (by omega))
        cases x <;> exact hob
      obtain ⟨pr', h2⟩ := ih (some x) c1 st1 (by simp [st1, h12, h13])
        (by simp [st1, h23]) (by simp [st1])
        (by simp [st1, h14.symm, h24.symm, h34.symm, ht])
        (by simp [st1, h15.symm, h25.symm, h35.symm, hf])
      have hcnt_eq : c1 + (adjPairs (x :: xs)).countP (fun p => (p.1 == want) && (p.2 == want)) =
          c + (match pr with
            | none => (adjPairs (x :: xs)).countP (fun p => (p.1 == want) && (p.2 == want))
            | some a => (adjPairs (a :: x :: xs)).countP
                (fun p => (p.1 == want) && (p.2 == want))) := by
        cases pr with
        | none => simp [c1, hit]
        | some a =>
          dsimp only
          change c1 + (adjPairs (x :: xs)).countP _ =
            c + ((a, x) :: adjPairs (x :: xs)).countP _
          rw [List.countP_cons]; dsimp only [c1, hit]; omega
      have hc1_le : c1 ≤ c + 1 := by dsimp [c1]; split <;> omega
      have htm : 1 + (6 * c + 11) + (xs.length * (6 * (c1 + xs.length) + 12) + 1) ≤
          (xs.length + 1) * (6 * (c + (xs.length + 1)) + 12) + 1 := by
        have hm : xs.length * (6 * (c1 + xs.length) + 12) ≤
            xs.length * (6 * (c + (xs.length + 1)) + 12) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_one_mul]; linarith
      refine ⟨pr', runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons src _ (by simp [hs]) hstep h2) htm)⟩
      funext j; by_cases a : j = prev
      · subst a; simp
      · by_cases b : j = cost
        · subst b
          simp only [st1, update_of_ne a, update_self]
          exact congrArg (fun k => (Computability.encodeNat k).map Γ'.bit)
            (by cases pr <;> simpa using hcnt_eq)
        · by_cases d : j = src
          · subst d; simp [st1, a, b]
          · simp [st1, update, a, b, d]
  obtain ⟨pr', h1⟩ := go bs none c0 s hsrc hcost hprev htmp hfl
  let stn (pt : List Γ') := update (update (update s src [])
    cost ((Computability.encodeNat
      (c0 + (adjPairs bs).countP (fun p => (p.1 == want) && (p.2 == want)))).map .bit)) prev pt
  cases pr' with
  | none =>
    dsimp only at h1
    have h2 := runs_pClear prev (stn [])
    refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2)
      (by simp only [stn, update_self, List.length_nil, Nat.add_one_mul]; nlinarith))
    funext j; by_cases a : j = prev <;> by_cases b : j = cost <;> by_cases d : j = src <;>
      simp_all [stn, update]
  | some bv =>
    dsimp only at h1
    have h2 := runs_pClear prev (stn [.bit bv])
    refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2)
      (by simp only [stn, update_self, List.length_singleton, Nat.add_one_mul]; nlinarith))
    funext j; by_cases a : j = prev <;> by_cases b : j = cost <;> by_cases d : j = src <;>
      simp_all [stn, update]
private lemma adjPairs_reverse_countP (bs : List Bool) (want : Bool) :
    (adjPairs bs.reverse).countP (fun p => (p.1 == want) && (p.2 == want)) =
      (adjPairs bs).countP (fun p => (p.1 == want) && (p.2 == want)) := by
  have happ : ∀ (xs : List Bool) (a b : Bool),
      (adjPairs (xs ++ [a, b])).countP (fun p => (p.1 == want) && (p.2 == want)) =
        (adjPairs (xs ++ [a])).countP (fun p => (p.1 == want) && (p.2 == want)) +
        (if ((a == want) && (b == want)) = true then 1 else 0) := by
    intro xs a b; induction xs with
    | nil =>
      change List.countP _ [(a, b)] = 0 + _; simp
    | cons u us ih =>
      cases us with
      | nil =>
        change List.countP _ [(u, a), (a, b)] = List.countP _ [(u, a)] + _
        simp [List.countP_cons, Nat.add_comm]
      | cons v vs =>
        have e1 : adjPairs (u :: v :: vs ++ [a, b]) = (u, v) :: adjPairs (v :: vs ++ [a, b]) := rfl
        have e2 : adjPairs (u :: v :: vs ++ [a]) = (u, v) :: adjPairs (v :: vs ++ [a]) := rfl
        rw [e1, e2, List.countP_cons, List.countP_cons, ih]; omega
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    cases bs with
    | nil => rfl
    | cons b cs =>
      have hrev : (a :: b :: cs).reverse = cs.reverse ++ [b, a] := by
        simp [List.reverse_cons, List.append_assoc]
      have hrev1 : (b :: cs).reverse = cs.reverse ++ [b] := List.reverse_cons
      have hcons : adjPairs (a :: b :: cs) = (a, b) :: adjPairs (b :: cs) := rfl
      rw [hrev, happ, ← hrev1, ih, hcons, List.countP_cons, Bool.and_comm]
def verifyProg : Prog (Fin 12) :=
  let k0 : Fin 12 := 0; let k1 : Fin 12 := 1; let k2 : Fin 12 := 2; let k3 : Fin 12 := 3
  let k4 : Fin 12 := 4; let k5 : Fin 12 := 5; let k6 : Fin 12 := 6; let k7 : Fin 12 := 7
  let k8 : Fin 12 := 8; let k9 : Fin 12 := 9; let k10 : Fin 12 := 10; let k11 : Fin 12 := 11
  let okBranch : Prog (Fin 12) :=
    seqL [pPop1 k9, pCopyBar k6 k7 k10,
      pAdjCount k6 k8 k9 k10 k11 false,
      .whileNE k4 (seqL [pReadTok k4 k2 k10 k11, pCopyBar k7 k6 k10,
        .whileNE k2 (.seq (pDecBits k2 k10 k11) (pPop1 k6)),
        .popCases k6 .skip .skip (.push k3 (.bit false)) (.push k3 (.bit true)) .skip .skip .skip,
        pClear k6]),
      pAdjCount k3 k8 k9 k10 k11 true,
      .push k1 (.bit true),
      .whileNE k8 (pIfNE k5 (.seq (pDecBits k8 k10 k11) (pDecBits k5 k10 k11))
        (seqL [pClear k8, pClear k1, .push k1 (.bit false)])),
      pClearAll 12 k1]
  seqL [pReadTok k0 k2 k10 k11, pCopyBar k2 k3 k10,
    .whileNE k2 (.seq (pDecBits k2 k10 k11) (pMoveTok k0 k9 k10 k11)),
    pRevToks k9 k4 k10 k11,
    pReadTok k0 k5 k10 k11,
    .whileNE k0 (.popCases k0 .skip .skip
      (.seq (.push k9 (.bit false)) (pIncBits k2 k10 k11))
      (.seq (.push k9 (.bit true)) (pIncBits k2 k10 k11))
      .skip .skip .skip),
    pRevMove k9 k6,
    pEqBits k2 k3 k9,
    pIfNE k9 okBranch (.seq (pClearAll 12 k1) (.push k1 (.bit false)))]
private lemma runsLe_seq_cons {K : Type} [DecidableEq K] {p : Prog K} {ps : List (Prog K)}
    {s1 s2 s3 : K → List Γ'} {T1 T2 : ℕ}
    (h1 : RunsLe p s1 s2 T1) (h2 : RunsLe (seqL ps) s2 s3 T2) :
    RunsLe (seqL (p :: ps)) s1 s3 (T1 + T2) := runsLe_seq h1 h2
private lemma runsLe_seq_one {K : Type} [DecidableEq K] {p : Prog K} {s1 s2 : K → List Γ'}
    {T : ℕ} (h : RunsLe p s1 s2 T) : RunsLe (seqL [p]) s1 s2 (T + 0) :=
  runsLe_seq h (runsLe_skip s2)
private lemma range1_eq_map (n : ℕ) : List.range' 1 n = (List.range n).map (· + 1) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [Nat.add_comm]
theorem taskInNP_proof : TaskInNP := by
  refine ⟨Polynomial.X, verifyTask, ?_, ?_⟩
  · refine Prog.toPolyTimeBool (0 : Fin 12) (1 : Fin 12) verifyProg encodeWithWitness verifyTask
      (Polynomial.C 400 * (Polynomial.X + 2) ^ 3) ?_
    rintro ⟨inst, w⟩
    set L := (encodeWithWitness (inst, w)).length
    let piL : List ℕ := List.ofFn fun i : Fin inst.n => (inst.pi i : ℕ)
    have hpi_len : piL.length = inst.n := List.length_ofFn
    have hpi_lt : ∀ x ∈ piL, x < inst.n := by
      intro x hx; simp only [piL, List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact (inst.pi i).2
    have hn_le : inst.n ≤ L := le_trans (encodeInstance_len_ge_n inst)
      (by simp [L, encodeWithWitness])
    have hw_le : w.length ≤ L := by simp [L, encodeWithWitness]
    have hpi_flat_le : (piL.flatMap OMA.S_mo_419290.encodeNat).length ≤ L := by
      simp [L, encodeWithWitness, encodeInstance, piL]; omega
    have hbnd_le : (Computability.encodeNat inst.bound).length ≤ L := by
      simp [L, encodeWithWitness, encodeInstance, OMA.S_mo_419290.encodeNat]; omega
    have hnl_le : (Computability.encodeNat inst.n).length ≤ L :=
      le_trans (encNat_len_le _) hn_le
    let s0 : Fin 12 → List Γ' := fun k => if k = 0 then encodeWithWitness (inst, w) else []
    have hs0 : s0 0 = bTok (Computability.encodeNat inst.n) ++
        (piL.flatMap OMA.S_mo_419290.encodeNat ++
          (bTok (Computability.encodeNat inst.bound) ++ w.map .bit)) := by
      simp [s0, encodeWithWitness, encodeInstance, piL, encodeNat_eq_bTok, List.append_assoc]
    have r1 := runs_pReadTok (dst := (2 : Fin 12)) (tmp := 10) (fl := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) hs0 rfl rfl rfl
    set s1 := update (update s0 0
      (piL.flatMap OMA.S_mo_419290.encodeNat ++
        (bTok (Computability.encodeNat inst.bound) ++ w.map .bit)))
      2 ((Computability.encodeNat inst.n).map .bit)
    have r2 := runs_pCopyBar (src := (2 : Fin 12)) (dst := 3) (tmp := 10)
      (by decide) (by decide) (by decide) (s := s1) rfl rfl
    rw [show s1 3 = [] from rfl, List.append_nil] at r2
    set s2 := update s1 3 ((Computability.encodeNat inst.n).map .bit)
    have hmoveN : ∀ (xs : List ℕ) (tail : List Γ') (st : Fin 12 → List Γ'),
        st 2 = (Computability.encodeNat xs.length).map .bit →
        st 0 = xs.flatMap OMA.S_mo_419290.encodeNat ++ tail →
        st 10 = [] → st 11 = [] →
        RunsLe (.whileNE 2 (.seq (pDecBits 2 10 11) (pMoveTok 0 9 10 11))) st
          (update (update (update st 2 []) 0 tail)
            9 ((xs.reverse.map Computability.encodeNat).flatMap bTok ++ st 9))
          (xs.length * (6 * xs.length + 11) + 8 * (xs.flatMap OMA.S_mo_419290.encodeNat).length + 1) := by
      intro xs; induction xs with
      | nil =>
        intro tail st h2 h0 _ _
        refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st (by simpa [encNat_zero] using h2))
        funext j; fin_cases j <;> simp_all [update, encNat_zero]
      | cons x xs ih =>
        intro tail st h2 h0 h10 h11
        have hne : st 2 ≠ [] := by
          simp [h2, (encNat_eq_nil (xs.length + 1)).not.mpr (by omega)]
        have hd := runs_pDecBits (bits := (2 : Fin 12)) (tmp := 10) (fl := 11)
          (by decide) (by decide) (by decide) (n := xs.length) (by simpa using h2) h10 h11
        have hm := runs_pMoveTok (src := (0 : Fin 12)) (dst := 9) (tmp := 10) (fl := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (s := update st 2 ((Computability.encodeNat xs.length).map .bit))
          (bs := Computability.encodeNat x)
          (rest := xs.flatMap OMA.S_mo_419290.encodeNat ++ tail)
          (by simpa [List.flatMap_cons, encodeNat_eq_bTok, List.append_assoc] using h0) h10 h11
        have hrec := ih tail
          (update (update (update st 2
            ((Computability.encodeNat xs.length).map .bit))
            0 (xs.flatMap OMA.S_mo_419290.encodeNat ++ tail))
            9 (bTok (Computability.encodeNat x) ++ st 9))
          rfl rfl h10 h11
        have hcl := encNat_len_le (xs.length + 1)
        have htm : 1 + (6 * (Computability.encodeNat (xs.length + 1)).length + 9 +
            (6 * (Computability.encodeNat x).length + 7)) +
            (xs.length * (6 * xs.length + 11) +
              8 * (xs.flatMap OMA.S_mo_419290.encodeNat).length + 1) ≤
            (xs.length + 1) * (6 * (xs.length + 1) + 11) +
              8 * ((x :: xs).flatMap OMA.S_mo_419290.encodeNat).length + 1 := by
          simp only [List.flatMap_cons, List.length_append, encodeNat_eq_bTok, bTok_len]; nlinarith
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons 2 _ hne (runsLe_seq hd hm) hrec) htm)
        funext j; fin_cases j <;>
          simp [update, List.reverse_cons, List.flatMap_append, List.append_assoc]
    have r3 := hmoveN piL (bTok (Computability.encodeNat inst.bound) ++ w.map .bit) s2
      (by simp [s2, s1, hpi_len]) rfl rfl rfl
    rw [show s2 9 = [] from rfl, List.append_nil] at r3
    set s3 := update (update (update s2 2 []) 0
      (bTok (Computability.encodeNat inst.bound) ++ w.map .bit))
      9 ((piL.reverse.map Computability.encodeNat).flatMap bTok)
    have h9_len : (s3 9).length ≤ L := by
      have : ∀ xs : List ℕ, ((xs.reverse.map Computability.encodeNat).flatMap bTok).length =
          (xs.flatMap OMA.S_mo_419290.encodeNat).length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.reverse_cons, List.map_append, List.flatMap_append, List.length_append, ih]
          simp [List.flatMap_cons, encodeNat_eq_bTok, Nat.add_comm]
      dsimp only [s3]; rw [update_self, this]; exact hpi_flat_le
    have r4 := runs_pRevToks (src := (9 : Fin 12)) (dst := 4) (tmp := 10) (fl := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := s3) (tss := piL.reverse.map Computability.encodeNat) rfl rfl rfl
    rw [← List.map_reverse, List.reverse_reverse, show s3 4 = [] from rfl, List.append_nil] at r4
    set s4 := update (update s3 9 []) 4
      ((piL.map Computability.encodeNat).flatMap bTok)
    have r5 := runs_pReadTok (src := (0 : Fin 12)) (dst := 5) (tmp := 10) (fl := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (s := s4) rfl rfl rfl rfl
    set s5 := update (update s4 0 (w.map .bit)) 5
      ((Computability.encodeNat inst.bound).map .bit)
    have hreadW : ∀ (xs : List Bool) (acc : ℕ) (st : Fin 12 → List Γ'),
        st 0 = xs.map .bit → st 2 = (Computability.encodeNat acc).map .bit →
        st 10 = [] → st 11 = [] →
        RunsLe (.whileNE 0 (.popCases 0 .skip .skip
          (.seq (.push 9 (.bit false)) (pIncBits 2 10 11))
          (.seq (.push 9 (.bit true)) (pIncBits 2 10 11)) .skip .skip .skip)) st
          (update (update (update st 0 [])
            9 (xs.reverse.map .bit ++ st 9))
            2 ((Computability.encodeNat (acc + xs.length)).map .bit))
          (xs.length * (6 * (acc + xs.length) + 10) + 1) := by
      intro xs; induction xs with
      | nil =>
        intro acc st h0 h2 _ _
        refine runsLe_eq rfl ?_ (runsLe_while_nil 0 _ st h0)
        funext j; fin_cases j <;> simp_all [update]
      | cons b xs ih =>
        intro acc st h0 h2 h10 h11
        let st1 := update (update (update st 0 (xs.map .bit))
          9 (.bit b :: st 9)) 2 ((Computability.encodeNat (acc + 1)).map .bit)
        have hb : RunsLe (.popCases 0 .skip .skip
            (.seq (.push 9 (.bit false)) (pIncBits 2 10 11))
            (.seq (.push 9 (.bit true)) (pIncBits 2 10 11))
            .skip .skip .skip) st st1 (6 * (Computability.encodeNat acc).length + 9) := by
          refine runsLe_pop 0 _ _ _ _ _ _ _ (T := 6 * (Computability.encodeNat acc).length + 8) ?_
          simp only [h0, List.map_cons, List.head?_cons, List.tail_cons]
          have hp := runsLe_mono (T1 := 1 + (6 * (Computability.encodeNat acc).length + 7))
            (T2 := 6 * (Computability.encodeNat acc).length + 8)
            (runsLe_seq (runsLe_push (9 : Fin 12) (.bit b) (update st 0 (xs.map .bit)))
              (runs_pIncBits (bits := (2 : Fin 12)) (tmp := 10) (fl := 11)
                (by decide) (by decide) (by decide) (n := acc) h2 h10 h11)) (by omega)
          cases b <;> exact hp
        have hrec := ih (acc + 1) st1 rfl rfl h10 h11
        have hal := encNat_len_le acc
        have htm : 1 + (6 * (Computability.encodeNat acc).length + 9) +
            (xs.length * (6 * (acc + 1 + xs.length) + 10) + 1) ≤
            (xs.length + 1) * (6 * (acc + (xs.length + 1)) + 10) + 1 := by
          rw [show acc + 1 + xs.length = acc + (xs.length + 1) by omega, Nat.add_one_mul]; linarith
        refine runsLe_eq rfl ?_
          (runsLe_mono (runsLe_while_cons 0 _ (by simp [h0]) hb hrec) htm)
        rw [show acc + 1 + xs.length = acc + (xs.length + 1) by omega]
        funext j; fin_cases j <;> simp [st1, update, List.reverse_cons, List.append_assoc]
    have r6 := hreadW w 0 s5 rfl (by simp [s5, s4, s3, encNat_zero]) rfl rfl
    simp only [Nat.zero_add, show s5 9 = [] from rfl, List.append_nil] at r6
    set s6 := update (update (update s5 0 []) 9 (w.reverse.map .bit))
      2 ((Computability.encodeNat w.length).map .bit)
    have r7 := runs_pRevMove (src := (9 : Fin 12)) (dst := 6) (by decide) s6
    set s7 := update (update s6 9 []) 6 ((s6 9).reverse ++ s6 6)
    have hs7_6 : s7 6 = w.map .bit := by simp [s7, s6, s5, s4, s3, s2, s1, s0, ← List.map_reverse]
    have r8 := runs_pEqBits (a := (2 : Fin 12)) (b := 3) (res := 9)
      (by decide) (by decide) (by decide) (s := s7)
      (xs := Computability.encodeNat w.length) (ys := Computability.encodeNat inst.n) rfl rfl rfl
    have heq_len : (Computability.encodeNat w.length == Computability.encodeNat inst.n) =
        decide (w.length = inst.n) := by
      have hinj : ∀ a b, Computability.encodeNat a = Computability.encodeNat b → a = b := fun a b h => by
        have := congrArg Computability.decodeNat h
        simpa [Computability.decodeNat, Computability.encodeNat] using this
      by_cases h : w.length = inst.n
      · simp [h]
      · simp [h, beq_eq_false_iff_ne.mpr (fun e => h (hinj _ _ e))]
    rw [heq_len] at r8
    set s8 := update (update (update s7 2 []) 3 [])
      9 (if decide (w.length = inst.n) then [.bit true] else [])
    let sFin : Fin 12 → List Γ' := fun k => if k = 1 then [.bit (verifyTask (inst, w))] else []
    let okBr : Prog (Fin 12) := seqL [pPop1 9, pCopyBar 6 7 10,
      pAdjCount 6 8 9 10 11 false,
      .whileNE 4 (seqL [pReadTok 4 2 10 11, pCopyBar 7 6 10,
        .whileNE 2 (.seq (pDecBits 2 10 11) (pPop1 6)),
        .popCases 6 .skip .skip (.push 3 (.bit false)) (.push 3 (.bit true)) .skip .skip .skip,
        pClear 6]),
      pAdjCount 3 8 9 10 11 true, .push 1 (.bit true),
      .whileNE 8 (pIfNE 5 (.seq (pDecBits 8 10 11) (pDecBits 5 10 11))
        (seqL [pClear 8, pClear 1, .push 1 (.bit false)])),
      pClearAll 12 1]
    have r9 : RunsLe (pIfNE 9 okBr (.seq (pClearAll 12 1) (.push 1 (.bit false)))) s8 sFin
        (120 * (L + 1) ^ 3) := by
      by_cases hwn : w.length = inst.n
      · have h9ne : s8 9 ≠ [] := by simp [s8, hwn]
        have o1 := runs_pPop1 (9 : Fin 12) s8
        set u1 := update s8 9 (s8 9).tail
        have hu1_9 : u1 9 = [] := by simp [u1, s8, hwn]
        have o2 := runs_pCopyBar (src := (6 : Fin 12)) (dst := 7) (tmp := 10)
          (by decide) (by decide) (by decide) (s := u1) hs7_6 rfl
        rw [show u1 7 = [] from rfl, List.append_nil] at o2
        set u2 := update u1 7 (w.map .bit)
        let redC := (adjPairs w).countP (fun p => (p.1 == false) && (p.2 == false))
        have hred_eq : redC = (adjPairs (List.range piL.length)).countP
            (fun p => !w.getD p.1 false && !w.getD p.2 false) := by
          have hw_map : (List.range w.length).map (fun i => w.getD i false) = w :=
            List.ext_getElem (by simp) (fun i _ hi => by simp [hi])
          have hma : ∀ l : List ℕ, (adjPairs l).map (fun p => (w.getD p.1 false, w.getD p.2 false)) =
              adjPairs (l.map (fun i => w.getD i false)) := by
            intro l; induction l with
            | nil => rfl
            | cons a as ih => cases as with
              | nil => rfl
              | cons b bs =>
                change (w.getD a false, w.getD b false) ::
                    (adjPairs (b :: bs)).map (fun p => (w.getD p.1 false, w.getD p.2 false)) =
                  (w.getD a false, w.getD b false) ::
                    adjPairs ((b :: bs).map (fun i => w.getD i false))
                rw [ih]
          dsimp only [redC]; rw [hpi_len, ← hwn]
          conv_lhs => rw [← hw_map]
          rw [← hma, List.countP_map]
          refine List.countP_congr fun ⟨a, b⟩ _ => ?_
          dsimp only [Function.comp]; cases w.getD a false <;> cases w.getD b false <;> rfl
        have hred_le : redC ≤ L := le_trans List.countP_le_length
          (by simp [adjPairs]; omega)
        have o3 := runs_pAdjCount (src := (6 : Fin 12)) (cost := 8) (prev := 9) (tmp := 10) (fl := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) false (s := u2) (bs := w) (c0 := 0)
          hs7_6 (by simp [u2, u1, s8, s7, s6, s5, s4, s3, s2, s1, s0, encNat_zero]) hu1_9 rfl rfl
        simp only [Nat.zero_add] at o3
        set u3 := update (update u2 6 []) 8 ((Computability.encodeNat redC).map .bit)
        have hdropLoop : ∀ (idx : ℕ) (st : Fin 12 → List Γ'),
            st 2 = (Computability.encodeNat idx).map .bit → st 10 = [] → st 11 = [] →
            RunsLe (.whileNE 2 (.seq (pDecBits 2 10 11) (pPop1 6))) st
              (update (update st 2 []) 6 ((st 6).drop idx))
              (idx * (6 * idx + 11) + 1) := by
          clear * -
          intro idx; induction idx with
          | zero =>
            intro st h2 _ _
            refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st (by simpa [encNat_zero] using h2))
            funext j; fin_cases j <;> simp_all [update, encNat_zero]
          | succ idx ih =>
            intro st h2 h10 h11
            have hd := runs_pDecBits (bits := (2 : Fin 12)) (tmp := 10) (fl := 11)
              (by decide) (by decide) (by decide) (n := idx) h2 h10 h11
            let std := update st 2 ((Computability.encodeNat idx).map .bit)
            have hp := runs_pPop1 (6 : Fin 12) std
            have hrec := ih (update std 6 (std 6).tail) rfl h10 h11
            have hcl := encNat_len_le (idx + 1)
            have hne2 : st 2 ≠ [] := by
              rw [h2]; simp [(encNat_eq_nil (idx + 1)).not.mpr (by omega)]
            have htm_d : 1 + (6 * (Computability.encodeNat (idx + 1)).length + 9 + 1) +
                (idx * (6 * idx + 11) + 1) ≤ (idx + 1) * (6 * (idx + 1) + 11) + 1 := by
              clear * - hcl; rw [Nat.add_one_mul]; nlinarith
            refine runsLe_eq rfl ?_ (runsLe_mono
              (runsLe_while_cons 2 (.seq (pDecBits 2 10 11) (pPop1 6)) hne2 (runsLe_seq hd hp) hrec)
              htm_d)
            funext j; by_cases h2j : j = 2
            · subst h2j; simp
            · by_cases h6j : j = 6
              · subst h6j
                simp only [std, update_self, update_of_ne h2j,
                  ← List.drop_one, List.drop_drop, Nat.add_comm 1 idx]
              · dsimp only [std]
                simp only [update_of_ne h6j, update_of_ne h2j]
        have hblueLoop : ∀ (xs : List ℕ), (∀ x ∈ xs, x < w.length) →
            ∀ (st : Fin 12 → List Γ'),
            st 4 = (xs.map Computability.encodeNat).flatMap bTok →
            st 7 = w.map .bit → st 2 = [] → st 6 = [] → st 10 = [] → st 11 = [] →
            RunsLe (.whileNE 4 (seqL [pReadTok 4 2 10 11, pCopyBar 7 6 10,
              .whileNE 2 (.seq (pDecBits 2 10 11) (pPop1 6)),
              .popCases 6 .skip .skip (.push 3 (.bit false)) (.push 3 (.bit true)) .skip .skip .skip,
              pClear 6])) st
              (update (update st 4 [])
                3 (((xs.map (fun x => w.getD x false)).reverse).map .bit ++ st 3))
              (xs.length * (10 * (L + 1) * (L + 1) + 20) + 1) := by
          have hwL : w.length ≤ L := hw_le
          clear * - hdropLoop hwL
          intro xs; induction xs with
          | nil =>
            intro _ st h4 _ _ _ _ _
            refine runsLe_eq rfl ?_ (runsLe_while_nil 4 _ st h4)
            funext j; fin_cases j <;> simp_all [update]
          | cons x xs ih =>
            intro hlt st h4 h7 h2 h6 h10 h11
            have hx : x < w.length := hlt x List.mem_cons_self
            have hxl : x ≤ L := by omega
            have b1 := runs_pReadTok (src := (4 : Fin 12)) (dst := 2) (tmp := 10) (fl := 11)
              (by decide) (by decide) (by decide) (by decide) (by decide) (s := st)
              (bs := Computability.encodeNat x)
              (rest := (xs.map Computability.encodeNat).flatMap bTok)
              (by simpa [List.flatMap_cons] using h4) h2 h10 h11
            let sb1 := update (update st 4
              ((xs.map Computability.encodeNat).flatMap bTok))
              2 ((Computability.encodeNat x).map .bit)
            have b2 := runs_pCopyBar (src := (7 : Fin 12)) (dst := 6) (tmp := 10)
              (by decide) (by decide) (by decide) (s := sb1) (bs := w) h7 h10
            rw [show sb1 6 = [] from h6, List.append_nil] at b2
            have b3 := hdropLoop x (update sb1 6 (w.map .bit)) rfl h10 h11
            let sm3 := update (update (update
              (update (update st 4 ((xs.map Computability.encodeNat).flatMap bTok))
                2 ((Computability.encodeNat x).map .bit)) 6 (w.map .bit)) 2 []) 6 ((w.map .bit).drop x)
            have hdrop_cons : (w.map Γ'.bit).drop x =
                Γ'.bit (w.getD x false) :: (w.drop (x + 1)).map Γ'.bit := by
              rw [← List.map_drop, List.drop_eq_getElem_cons hx, List.map_cons,
                  List.getD_eq_getElem _ _ hx]
            have b4 : RunsLe (.popCases 6 .skip .skip (.push 3 (.bit false)) (.push 3 (.bit true))
                .skip .skip .skip) sm3
                (update (update sm3 6 ((w.drop (x + 1)).map .bit))
                  3 (.bit (w.getD x false) :: st 3)) 2 := by
              refine runsLe_pop 6 _ _ _ _ _ _ _ ?_
              have hsm6 : sm3 6 = .bit (w.getD x false) :: (w.drop (x + 1)).map .bit := by
                simp [sm3, hdrop_cons]
              rw [hsm6]; simp only [List.head?_cons, List.tail_cons]
              cases w.getD x false <;> exact runsLe_push 3 _ _
            let sm4 := update (update sm3 6 ((w.drop (x + 1)).map .bit))
              3 (.bit (w.getD x false) :: st 3)
            have b5 := runs_pClear (6 : Fin 12) sm4
            have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3
              (runsLe_seq_cons b4 (runsLe_seq_one b5))))
            have hrec := ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
              (update sm4 6 []) rfl h7 rfl rfl h10 h11
            have hcl := encNat_len_le x
            have hsm4_6 : (sm4 6).length ≤ L := by
              simp only [sm4, update_of_ne (by decide : (6 : Fin 12) ≠ 3),
                update_self, List.length_map, List.length_drop]; omega
            have hstep_le : 1 + (6 * (Computability.encodeNat x).length + 6 +
                (7 * w.length + 2 + (x * (6 * x + 11) + 1 +
                  (2 + (2 * (sm4 6).length + 1 + 0))))) ≤
                10 * (L + 1) * (L + 1) + 20 := by nlinarith
            refine runsLe_eq rfl ?_ (runsLe_mono
              (runsLe_while_cons 4 _ (by simp [h4, bTok]) bseq hrec)
              (by rw [List.length_cons, Nat.add_one_mul]; linarith))
            funext j; fin_cases j <;>
              simp [sm4, sm3, h2, h6, update, List.reverse_cons, List.append_assoc]
        have hu3_4 : u3 4 = (piL.map Computability.encodeNat).flatMap bTok := by
          simp only [u3, u2, u1, s8, s7, s6, s5, s4, ne_eq, Fin.reduceEq, not_false_eq_true,
            update_of_ne, update_self]
        have hu3_7 : u3 7 = w.map .bit := by
          simp only [u3, u2, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self]
        have hu3_2 : u3 2 = [] := by
          simp only [u3, u2, u1, s8, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self]
        have hu3_3 : u3 3 = [] := by
          simp only [u3, u2, u1, s8, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self]
        have hu3_6 : u3 6 = [] := by
          simp only [u3, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self]
        have hu3_10 : u3 10 = [] := by
          simp only [u3, u2, u1, s8, s7, s6, s5, s4, s3, s2, s1, s0, ne_eq, Fin.reduceEq,
            not_false_eq_true, update_of_ne, ↓reduceIte]
        have hu3_11 : u3 11 = [] := by
          simp only [u3, u2, u1, s8, s7, s6, s5, s4, s3, s2, s1, s0, ne_eq, Fin.reduceEq,
            not_false_eq_true, update_of_ne, ↓reduceIte]
        have o4 := hblueLoop piL (fun x hx => hwn.symm ▸ hpi_lt x hx) u3
          hu3_4 hu3_7 hu3_2 hu3_6 hu3_10 hu3_11
        rw [hu3_3, List.append_nil] at o4
        let bw := piL.map (fun x => w.getD x false)
        set u4 := update (update u3 4 []) 3 (bw.reverse.map .bit)
        have o5 := runs_pAdjCount (src := (3 : Fin 12)) (cost := 8) (prev := 9) (tmp := 10) (fl := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) true (s := u4) (bs := bw.reverse) (c0 := redC)
          rfl rfl hu1_9 rfl rfl
        have htotC : redC + (adjPairs bw.reverse).countP (fun p => (p.1 == true) && (p.2 == true)) =
            listCost piL (fun i => w.getD i false) := by
          rw [adjPairs_reverse_countP, hred_eq]; unfold listCost; congr 1
          have hma : ∀ l : List ℕ, (adjPairs l).map (fun p => (w.getD p.1 false, w.getD p.2 false)) =
              adjPairs (l.map (fun i => w.getD i false)) := by
            intro l; induction l with
            | nil => rfl
            | cons a as ih => cases as with
              | nil => rfl
              | cons b bs =>
                change (w.getD a false, w.getD b false) ::
                    (adjPairs (b :: bs)).map (fun p => (w.getD p.1 false, w.getD p.2 false)) =
                  (w.getD a false, w.getD b false) ::
                    adjPairs ((b :: bs).map (fun i => w.getD i false))
                rw [ih]
          dsimp only [bw]; rw [← hma, List.countP_map]
          refine List.countP_congr fun ⟨a, b⟩ _ => ?_
          dsimp only [Function.comp]; cases w.getD a false <;> cases w.getD b false <;> rfl
        rw [htotC] at o5
        let totC := listCost piL (fun i => w.getD i false)
        have htot_le : totC ≤ 2 * L := by
          have : (adjPairs bw).countP (fun p => (p.1 == true) && (p.2 == true)) ≤ L :=
            le_trans List.countP_le_length (by simp [adjPairs, bw, hpi_len]; omega)
          have := adjPairs_reverse_countP bw true; omega
        set u5 := update (update u4 3 []) 8
          ((Computability.encodeNat totC).map .bit)
        have o6 := runsLe_push (1 : Fin 12) (.bit true) u5
        set u6 := update u5 1 [.bit true]
        have hcmp : ∀ (a b : ℕ) (st : Fin 12 → List Γ'),
            a ≤ 2 * L → (Computability.encodeNat b).length ≤ L →
            st 8 = (Computability.encodeNat a).map .bit →
            st 5 = (Computability.encodeNat b).map .bit →
            st 1 = [.bit true] → st 10 = [] → st 11 = [] →
            ∃ rem : ℕ, rem ≤ b ∧
              RunsLe (.whileNE 8 (pIfNE 5 (.seq (pDecBits 8 10 11) (pDecBits 5 10 11))
                (seqL [pClear 8, pClear 1, .push 1 (.bit false)]))) st
                (update (update (update st 8 [])
                  5 ((Computability.encodeNat rem).map .bit)) 1 [.bit (decide (a ≤ b))])
                ((a + 1) * (18 * L + 24)) := by
          clear * -
          intro a; induction a with
          | zero =>
            intro b st _ _ h8 h5 h1 _ _
            refine ⟨b, le_rfl, runsLe_eq rfl ?_
              (runsLe_while_nil 8 _ st (T := (0 + 1) * (18 * L + 24))
                (by simpa [encNat_zero] using h8) (by omega))⟩
            funext j; fin_cases j <;> simp [update, h8, h5, h1, encNat_zero]
          | succ a ih =>
            intro b st ha hb h8 h5 h1 h10 h11
            have h8ne : st 8 ≠ [] := by
              rw [h8]; simp [(encNat_eq_nil (a + 1)).not.mpr (by omega)]
            have hal : (Computability.encodeNat (a + 1)).length ≤ 2 * L :=
              le_trans (encNat_len_le _) ha
            cases b with
            | zero =>
              have h5nil : st 5 = [] := by simpa [encNat_zero] using h5
              have c1 := runs_pClear (8 : Fin 12) st
              have c2 := runs_pClear (1 : Fin 12) (update st 8 [])
              have c3 := runsLe_push (1 : Fin 12) (.bit false)
                (update (update st 8 []) 1 [])
              have hbr := runs_pIfNE_nil (pT := .seq (pDecBits 8 10 11) (pDecBits 5 10 11)) h5nil
                (runsLe_seq_cons c1 (runsLe_seq_cons c2 (runsLe_seq_one c3)))
              have hnil := runsLe_while_nil (8 : Fin 12)
                (pIfNE 5 (.seq (pDecBits 8 10 11) (pDecBits 5 10 11))
                  (seqL [pClear 8, pClear 1, .push 1 (.bit false)]))
                (update (update (update st 8 []) 1 []) 1 [.bit false])
                (T := 1) (by simp)
              refine ⟨0, le_rfl, runsLe_eq rfl ?_
                (runsLe_mono (runsLe_while_cons 8 _ h8ne hbr hnil)
                  (by simp [h8, h1, Nat.add_one_mul]; omega))⟩
              funext j; fin_cases j <;> simp [update, h5, encNat_zero]
            | succ b =>
              have h5ne : st 5 ≠ [] := by
                rw [h5]; simp [(encNat_eq_nil (b + 1)).not.mpr (by omega)]
              have d1 := runs_pDecBits (bits := (8 : Fin 12)) (tmp := 10) (fl := 11)
                (by decide) (by decide) (by decide) (n := a) h8 h10 h11
              have d2 := runs_pDecBits (bits := (5 : Fin 12)) (tmp := 10) (fl := 11)
                (by decide) (by decide) (by decide) (n := b)
                (s := update st 8 ((Computability.encodeNat a).map .bit)) h5 h10 h11
              have hbr := runs_pIfNE_ne
                (pF := seqL [pClear 8, pClear 1, .push 1 (.bit false)]) h5ne (runsLe_seq d1 d2)
              have hbl : (Computability.encodeNat (b + 1)).length ≤ L := hb
              obtain ⟨rem, hrem, hrec⟩ := ih b
                (update (update st 8 ((Computability.encodeNat a).map .bit))
                  5 ((Computability.encodeNat b).map .bit))
                (by omega) (le_trans (encNat_mono (Nat.le_succ b)) hb) rfl rfl h1 h10 h11
              refine ⟨rem, le_trans hrem (Nat.le_succ b), runsLe_eq rfl ?_
                (runsLe_mono (runsLe_while_cons 8 _ h8ne hbr hrec)
                  (by rw [Nat.add_one_mul]; linarith))⟩
              funext j; fin_cases j <;> simp [update]
        obtain ⟨rem, hrem, o7⟩ := hcmp totC inst.bound u6 htot_le hbnd_le rfl rfl rfl rfl rfl
        have hrem_l : (Computability.encodeNat rem).length ≤ L :=
          le_trans (encNat_mono hrem) hbnd_le
        obtain ⟨u7, hu7_def⟩ : ∃ u7 : Fin 12 → List Γ',
            u7 = update (update (update u6 8 [])
              5 ((Computability.encodeNat rem).map .bit)) 1 [.bit (decide (totC ≤ inst.bound))] :=
          ⟨_, rfl⟩
        rw [← hu7_def] at o7
        have o8 := runs_pClearAll (1 : Fin 12) u7
        have hu7_sum : (∑ k : Fin 12, (2 * (u7 k).length + 1)) ≤ 4 * L + 16 := by
          have hkl : ∀ k : Fin 12, (u7 k).length ≤
              (if k = 1 then 1 else if k = 5 then L else if k = 7 then L else 0) := fun k => by
            rw [hu7_def]; fin_cases k
            · rfl
            · simp
            · rfl
            · rfl
            · rfl
            · simpa using hrem_l
            · rfl
            · simpa [u6, u5, u4, u3, u2] using hw_le
            · simp
            · have : u6 9 = u1 9 := rfl; simp [this, hu1_9]
            · rfl
            · rfl
          refine le_trans (Finset.sum_le_sum fun k _ =>
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hkl k)) 1) ?_
          clear * -
          have hexp : ∀ f : Fin 12 → ℕ, (∑ k : Fin 12, f k) =
              f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
                (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) := fun f => by
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
          rw [hexp]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega
        have hu7_fin : (fun k : Fin 12 => if k = 1 then u7 1 else []) = sFin := by
          funext k; by_cases hk : k = 1
          · subst hk; simp [sFin, hu7_def, verifyTask, hwn, totC, piL]
          · simp [sFin, hk]
        have oall := runsLe_seq_cons o1 (runsLe_seq_cons o2 (runsLe_seq_cons o3
          (runsLe_seq_cons o4 (runsLe_seq_cons o5 (runsLe_seq_cons o6
            (runsLe_seq_cons o7 (runsLe_seq_one (runsLe_eq rfl hu7_fin o8))))))))
        have htm_ok : ∀ (wl nl rl tl su : ℕ), wl ≤ L → nl ≤ L → rl ≤ L → tl ≤ 2 * L →
            su ≤ 4 * L + 16 →
            2 + (1 + (7 * wl + 2 + ((wl + 1) * (6 * wl + 14) +
              (nl * (10 * (L + 1) * (L + 1) + 20) + 1 +
                ((nl + 1) * (6 * (rl + nl) + 14) +
                  (1 + ((tl + 1) * (18 * L + 24) + (su + 0)))))))) ≤
              120 * (L + 1) ^ 3 := by
          clear * -; intros; nlinarith [sq_nonneg L]
        have hsum7 : 2 + (1 + (7 * w.length + 2 + ((w.length + 1) * (6 * w.length + 14) +
            (piL.length * (10 * (L + 1) * (L + 1) + 20) + 1 +
              ((bw.reverse.length + 1) * (6 * (redC + bw.reverse.length) + 14) +
                (1 + ((totC + 1) * (18 * L + 24) + ((∑ k : Fin 12, (2 * (u7 k).length + 1)) + 0)))))))) ≤
            120 * (L + 1) ^ 3 := by
          have hbw_l : bw.reverse.length = inst.n := by simp [bw, hpi_len]
          rw [hbw_l, hpi_len]
          exact htm_ok w.length inst.n redC totC _ hw_le hn_le hred_le htot_le hu7_sum
        exact runsLe_mono
          (runs_pIfNE_ne (pF := .seq (pClearAll 12 1) (.push 1 (.bit false))) h9ne oall) hsum7
      · have h9nil : s8 9 = [] := by simp [s8, hwn]
        have c1 := runs_pClearAll (1 : Fin 12) s8
        have c2 := runsLe_push (1 : Fin 12) (.bit false) (fun k => if k = 1 then s8 1 else [])
        have hs8_sum : (∑ k : Fin 12, (2 * (s8 k).length + 1)) ≤ 8 * L + 16 := by
          have hs4_4 : (s4 4).length ≤ L := by
            have : ∀ xs : List ℕ, ((xs.map Computability.encodeNat).flatMap bTok).length =
                (xs.flatMap OMA.S_mo_419290.encodeNat).length := by
              intro xs; induction xs with
              | nil => rfl
              | cons x xs ih => simp [List.flatMap_cons, encodeNat_eq_bTok, ih]
            simpa [s4, this] using hpi_flat_le
          have hkl : ∀ k : Fin 12, (s8 k).length ≤
              (if k = 4 then L else if k = 5 then L else if k = 6 then L else 0) := fun k => by
            fin_cases k
            · rfl
            · rfl
            · rfl
            · rfl
            · exact hs4_4
            · simpa [s8, s7, s6, s5] using hbnd_le
            · have : (s8 6).length = w.length := by
                change (s7 6).length = w.length; rw [hs7_6, List.length_map]
              simpa [this] using hw_le
            · rfl
            · rfl
            · simp [h9nil]
            · rfl
            · rfl
          refine le_trans (Finset.sum_le_sum fun k _ =>
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hkl k)) 1) ?_
          clear * -
          have hexp : ∀ f : Fin 12 → ℕ, (∑ k : Fin 12, f k) =
              f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
                (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) := fun f => by
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
          rw [hexp]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega
        refine runsLe_eq rfl ?_
          (runsLe_mono (runs_pIfNE_nil (pT := okBr) h9nil (runsLe_seq c1 c2))
            (by clear * - hs8_sum; nlinarith [sq_nonneg L]))
        funext k; by_cases hk : k = 1
        · subst hk; simp [sFin, verifyTask, hwn, show s8 1 = [] from rfl]
        · simp [hk, sFin]
    have rall := runsLe_seq_cons r1 (runsLe_seq_cons r2 (runsLe_seq_cons r3
      (runsLe_seq_cons r4 (runsLe_seq_cons r5 (runsLe_seq_cons r6
        (runsLe_seq_cons r7 (runsLe_seq_cons r8 (runsLe_seq_one r9))))))))
    rcases rall with ⟨t, ht, hrun⟩
    refine ⟨t, ?_, hrun⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hs3_9 : (s3 9).length ≤ L := by
      have heq : ∀ xs : List ℕ, ((xs.map Computability.encodeNat).flatMap bTok).length =
          (xs.flatMap OMA.S_mo_419290.encodeNat).length := fun xs => by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, encodeNat_eq_bTok, ih]
      have hrev : ∀ xs : List ℕ, (xs.reverse.flatMap OMA.S_mo_419290.encodeNat).length =
          (xs.flatMap OMA.S_mo_419290.encodeNat).length := fun xs => by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_append, ih, Nat.add_comm]
      dsimp only [s3]; rw [update_self, heq, hrev]; exact hpi_flat_le
    have hs6_9 : (s6 9).length = w.length := by simp [s6]
    have hwl_le : (Computability.encodeNat w.length).length ≤ L :=
      le_trans (encNat_len_le _) hw_le
    rw [hpi_len, hs6_9] at ht
    have htm_all : ∀ (t0 nl n pif s39 bl wl wll : ℕ),
        nl ≤ L → n ≤ L → pif ≤ L → s39 ≤ L → bl ≤ L → wl ≤ L → wll ≤ L →
        t0 ≤ 6 * nl + 6 + (7 * nl + 2 + (n * (6 * n + 11) + 8 * pif + 1 +
          (8 * s39 + 1 + (6 * bl + 6 + (wl * (6 * wl + 10) + 1 + (3 * wl + 1 +
            (6 * wll + 2 * nl + 9 + (120 * (L + 1) ^ 3 + 0)))))))) →
        t0 + 3 ≤ 400 * (L + 2) ^ 3 := by
      clear * -; intros; nlinarith [sq_nonneg L]
    exact htm_all t _ _ _ _ _ _ _ hnl_le hn_le hpi_flat_le hs3_9 hbnd_le hw_le hwl_le ht
  · intro inst; constructor
    · rintro ⟨B, hB⟩
      let w := List.ofFn B
      have hw : w.length = inst.n := List.length_ofFn
      have hB_eq : (fun i : Fin inst.n => w.getD i.1 false) = B :=
        funext fun i => by simp [w, List.getD_eq_getElem?_getD, i.2]
      refine ⟨w, by simpa [hw] using encodeInstance_len_ge_n inst, ?_⟩
      simp only [verifyTask, hw, decide_true, Bool.true_and, decide_eq_true_eq]
      rw [← cost_eq_listCost_ofFn inst w hw, hB_eq]; exact hB
    · rintro ⟨w, _, hv⟩
      simp only [verifyTask, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨fun i => w.getD i.1 false, by rw [cost_eq_listCost_ofFn inst w hv.1]; exact hv.2⟩
private def endSt {K : Type} [DecidableEq K] {p : Prog K} {s1 s2 : K → List Γ'}
    {T : ℕ} (_ : RunsLe p s1 s2 T) : K → List Γ' := s2
@[simp] private lemma endSt_eq {K : Type} [DecidableEq K] {p : Prog K} {s1 s2 : K → List Γ'}
    {T : ℕ} (h : RunsLe p s1 s2 T) : endSt h = s2 := rfl
private def vBits (v : VTag) : List Bool := v.1 :: v.2
private def litBits (l : Lit) : List Bool := l.2 :: l.1.1 :: l.1.2
private def encLit (l : Lit) : List Γ' := bTok (litBits l)
private lemma vBits_inj {v1 v2 : VTag} : (vBits v1 == vBits v2) = (v1 == v2) := by
  rcases v1 with ⟨a1, b1⟩; rcases v2 with ⟨a2, b2⟩
  by_cases h : a1 = a2 ∧ b1 = b2
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h1 : (vBits (a1, b1) == vBits (a2, b2)) = false :=
      beq_eq_false_iff_ne.mpr (by simp [vBits]; tauto)
    have h2 : ((a1, b1) == (a2, b2)) = false :=
      beq_eq_false_iff_ne.mpr (by simp; tauto)
    rw [h1, h2]
private def pEmitFresh {K : Type} (fid dst tmp : K) (pol : Bool) : Prog K :=
  seqL [.push dst .comma, pCopyBar fid dst tmp, .push dst (.bit true), .push dst (.bit pol)]
private lemma runs_pEmitFresh {K : Type} [DecidableEq K] {fid dst tmp : K}
    (h12 : fid ≠ dst) (h13 : fid ≠ tmp) (h23 : dst ≠ tmp) (pol : Bool)
    {s : K → List Γ'} {k : ℕ}
    (hfid : s fid = (List.replicate k true).map .bit) (htmp : s tmp = []) :
    RunsLe (pEmitFresh fid dst tmp pol) s
      (update s dst (encLit (freshVar k, pol) ++ s dst)) (7 * k + 5) := by
  have a1 := runsLe_push dst .comma s
  have a2 := runs_pCopyBar h12 h13 h23 (bs := List.replicate k true)
    (s := update s dst (.comma :: s dst))
    (by simp only [update_of_ne h12, hfid]) (by simp [h23.symm, htmp])
  have a3 := runsLe_push dst (.bit true) (endSt a2)
  have a4 := runsLe_push dst (.bit pol) (endSt a3)
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3 (runsLe_seq_one a4))))
    (by simp; omega))
  funext j; by_cases h : j = dst <;>
    simp_all [update, encLit, bTok, litBits, freshVar, List.append_assoc]
private def pEmitFresh0 {K : Type} (dst : K) (pol : Bool) : Prog K :=
  seqL [.push dst .comma, .push dst (.bit true), .push dst (.bit pol)]
private lemma runs_pEmitFresh0 {K : Type} [DecidableEq K] (dst : K) (pol : Bool)
    (s : K → List Γ') :
    RunsLe (pEmitFresh0 dst pol) s
      (update s dst (encLit (freshVar 0, pol) ++ s dst)) 3 := by
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq_cons (runsLe_push dst .comma s)
    (runsLe_seq_cons (runsLe_push dst (.bit true) _)
      (runsLe_seq (runsLe_push dst (.bit pol) _) (runsLe_skip _)))) (by omega))
  funext j; by_cases h : j = dst <;> simp_all [update, encLit, bTok, litBits, freshVar]
private def pEmitUTok2 {K : Type} (src dst tmp : K) (odd : Bool) : Prog K :=
  seqL [.push dst .comma, pCopyBar src dst tmp, pCopyBar src dst tmp,
    if odd then .push dst (.bit false) else .skip]
private lemma runs_pEmitUTok2 {K : Type} [DecidableEq K] {src dst tmp : K}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h23 : dst ≠ tmp) (odd : Bool)
    {s : K → List Γ'} {x : ℕ} (hsrc : s src = uBar x) (htmp : s tmp = []) :
    RunsLe (pEmitUTok2 src dst tmp odd) s
      (update s dst (uTok (2 * x + if odd then 1 else 0) ++ s dst)) (14 * x + 6) := by
  have a1 := runsLe_push dst .comma s
  let s1 := update s dst (.comma :: s dst)
  have a2 := runs_pCopyBar h12 h13 h23 (bs := List.replicate x false) (s := s1)
    (by simp only [s1, update_of_ne h12, hsrc]; rfl) (by simp [s1, h23.symm, htmp])
  let s2 := update s1 dst ((List.replicate x false).map .bit ++ s1 dst)
  have a3 := runs_pCopyBar h12 h13 h23 (bs := List.replicate x false) (s := s2)
    (by simp only [s2, s1, update_of_ne h12, hsrc]; rfl) (by simp [s2, s1, h23.symm, htmp])
  have a4 : RunsLe (if odd then .push dst (.bit false) else .skip) (endSt a3)
      (update s dst (uTok (2 * x + if odd then 1 else 0) ++ s dst)) 1 := by
    cases odd
    · refine runsLe_mono (runsLe_eq rfl ?_ (runsLe_skip _)) (by omega)
      simp only [endSt_eq, s2, s1, update_idem, update_self, uTok, bTok,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.two_mul, List.append_assoc,
        List.singleton_append]
      rw [List.replicate_add, List.map_append, List.append_assoc]
    · refine runsLe_eq rfl ?_ (runsLe_push dst (.bit false) _)
      funext j; by_cases h : j = dst
      · subst h; dsimp only [endSt, s2, s1]
        simp only [update_self, uTok, bTok, ↓reduceIte]
        rw [show 2 * x + 1 = 1 + (x + x) by omega, List.replicate_add, List.replicate_one,
            List.replicate_add]
        simp only [List.map_cons, List.nil_append, List.map_append, List.cons_append,
          List.append_assoc]
      · rw [update_of_ne h]; dsimp only [endSt, s2, s1]
        simp only [update_of_ne h]
  exact runsLe_mono (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3
    (runsLe_seq_one a4)))) (by simp; omega)
private def pPush225 {K : Type} (dst cnt : K) : Prog K :=
  .seq (repPush cnt (.bit false) 25) (.whileNE cnt (.seq (pPop1 cnt) (repPush dst (.bit false) 9)))
private lemma runs_pPush225 {K : Type} [DecidableEq K] {dst cnt : K} (hne : dst ≠ cnt)
    {s : K → List Γ'} (hcnt : s cnt = []) :
    RunsLe (pPush225 dst cnt) s (update s dst (uBar 225 ++ s dst)) 310 := by
  have h1 := runs_repPush cnt (.bit false) 25 s
  rw [hcnt, List.append_nil, uBar_rep] at h1
  have go : ∀ (k : ℕ) (st : K → List Γ'), st cnt = uBar k →
      RunsLe (.whileNE cnt (.seq (pPop1 cnt) (repPush dst (.bit false) 9))) st
        (update (update st cnt []) dst (uBar (9 * k) ++ st dst)) (11 * k + 1) := by
    intro k; induction k with
    | zero =>
      intro st h; refine runsLe_eq rfl ?_ (runsLe_while_nil cnt _ st h)
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update, uBar]
    | succ k ih =>
      intro st h
      have hb := runsLe_seq (runs_pPop1 cnt st) (runs_repPush dst (.bit false) 9 _)
      rw [h, uBar_succ, List.tail_cons, update_of_ne hne, uBar_rep] at hb
      have h2 := ih (endSt hb) (by simp [hne.symm])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons cnt _ (by simp [h, uBar_succ]) hb h2) (by omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;>
        simp_all [update, Nat.mul_succ, uBar_add, List.append_assoc]
  have h2 := go 25 (update s cnt (uBar 25)) (by simp)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update]
private def pPush234 {K : Type} (dst cnt : K) : Prog K :=
  .seq (pPush225 dst cnt) (repPush dst (.bit false) 9)
private lemma runs_pPush234 {K : Type} [DecidableEq K] {dst cnt : K} (hne : dst ≠ cnt)
    {s : K → List Γ'} (hcnt : s cnt = []) :
    RunsLe (pPush234 dst cnt) s (update s dst (uBar 234 ++ s dst)) 320 := by
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq (runs_pPush225 hne hcnt) (runs_repPush dst (.bit false) 9 _)) (by omega))
  rw [update_idem, update_self, uBar_rep, ← List.append_assoc, ← uBar_add]
private def pScale234 {K : Type} (src dst cnt c2 tmp : K) : Prog K :=
  .seq (pCopyBar src cnt tmp) (.whileNE cnt (.seq (pPop1 cnt) (pPush234 dst c2)))
private lemma runs_pScale234 {K : Type} [DecidableEq K] {src dst cnt c2 tmp : K}
    (h13 : src ≠ cnt) (h15 : src ≠ tmp) (h23 : dst ≠ cnt) (h24 : dst ≠ c2)
    (h34 : cnt ≠ c2) (h35 : cnt ≠ tmp)
    {s : K → List Γ'} {x : ℕ}
    (hsrc : s src = uBar x) (hcnt : s cnt = []) (hc2 : s c2 = []) (htmp : s tmp = []) :
    RunsLe (pScale234 src dst cnt c2 tmp) s
      (update s dst (uBar (234 * x) ++ s dst)) (330 * x + 3) := by
  have h1 := runs_pCopyBar h13 h15 h35 (bs := List.replicate x false) hsrc htmp
  rw [hcnt, List.append_nil] at h1
  have go : ∀ (k : ℕ) (st : K → List Γ'), st cnt = uBar k → st c2 = [] →
      RunsLe (.whileNE cnt (.seq (pPop1 cnt) (pPush234 dst c2))) st
        (update (update st cnt []) dst (uBar (234 * k) ++ st dst))
        (322 * k + 1) := by
    intro k; induction k with
    | zero =>
      intro st h _; refine runsLe_eq rfl ?_ (runsLe_while_nil cnt _ st h)
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update, uBar]
    | succ k ih =>
      intro st h hc
      have hp := runs_pPop1 cnt st; rw [h, uBar_succ, List.tail_cons] at hp
      have hb := runs_pPush234 h24 (s := update st cnt (uBar k)) (by simp [h34.symm, hc])
      have h2 := ih (endSt hb) (by simp [h23.symm]) (by simp [h24.symm, h34.symm, hc])
      refine runsLe_eq rfl ?_
        (runsLe_mono (runsLe_while_cons cnt _ (by simp [h, uBar_succ]) (runsLe_seq hp hb) h2)
          (by omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;>
        simp_all [update, Nat.mul_succ, uBar_add, List.append_assoc]
  have h2 := go x (update s cnt (uBar x)) (by simp) (by simp [h34.symm, hc2])
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq h1 h2) (by simp; omega))
  funext j; by_cases a : j = dst <;> by_cases b : j = cnt <;> simp_all [update]
private def pSplitStep : Prog (Fin 19) :=
  let k4 : Fin 19 := 4; let k6 : Fin 19 := 6; let k7 : Fin 19 := 7
  let k14 : Fin 19 := 14; let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  .whileNE k14 (.seq (pPop1 k14) (pIfNE k14
    (.seq (pPop1 k14) (pIfNE k14
      (.seq (pPop1 k14) (pIfNE k14
        (seqL [pMoveTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18,
               pEmitFresh k4 k7 k16 true, pEmitFresh k4 k6 k16 false,
               .push k4 (.bit true), repPush k14 (.bit false) 2])
        (seqL [pMoveTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18])))
      (seqL [pMoveTok k6 k7 k16 k18, pCopyTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18])))
    (seqL [pCopyTok k6 k7 k16 k18, pCopyTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18])))
private def pPhase2a : Prog (Fin 19) :=
  let k0 : Fin 19 := 0; let k2 : Fin 19 := 2; let k3 : Fin 19 := 3; let k4 : Fin 19 := 4
  let k5 : Fin 19 := 5; let k6 : Fin 19 := 6; let k13 : Fin 19 := 13; let k14 : Fin 19 := 14
  let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  let readCl := seqL [
    .whileNE k3 (seqL [pDecBits k3 k16 k18, pRevTok k0 k16 k18,
      .popCases k0 .skip .skip
        (seqL [.push k13 .comma, pRevMove k16 k13, .push k13 (.bit false), .push k13 (.bit false)])
        (seqL [.push k13 .comma, pRevMove k16 k13, .push k13 (.bit false), .push k13 (.bit true)])
        .skip .skip .skip,
      .push k14 (.bit false)]),
    pRevToks k13 k6 k16 k18,
    pSplitStep]
  seqL [.push k4 (.bit true),
    .whileNE k2 (seqL [pDecBits k2 k16 k18, pReadTok k0 k3 k16 k18,
      pIfNE k3 readCl (.seq (pClear k5) (.push k5 (.bit true)))])]
private def pPhase2b : Prog (Fin 19) :=
  let k4 : Fin 19 := 4; let k6 : Fin 19 := 6; let k7 : Fin 19 := 7; let k8 : Fin 19 := 8
  let k9 : Fin 19 := 9; let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  seqL [pRevToks k7 k6 k16 k18,
    .whileNE k6 (seqL [pMoveTok k6 k7 k16 k18, pMoveTok k6 k7 k16 k18,
      pEmitFresh k4 k7 k16 true, pEmitFresh k4 k7 k16 false,
      pMoveTok k6 k7 k16 k18, pEmitFresh0 k7 true,
      .push k4 (.bit true), repPush k9 (.bit false) 2]),
    pClear k4, pRevToks k7 k8 k16 k18]
private def pEmitLitV : Prog (Fin 19) :=
  let k3 : Fin 19 := 3; let k8 : Fin 19 := 8; let k12 : Fin 19 := 12; let k13 : Fin 19 := 13
  let k15 : Fin 19 := 15; let k16 : Fin 19 := 16; let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  seqL [pCopyToks k8 k12 k16 k17 k18, pCopyBar k3 k15 k16,
    .whileNE k15 (.seq (pPop1 k15) (pDropTok k12 k16 k18)),
    .popCases k12 .skip .skip (pEmitUTok2 k3 k13 k16 true) (pEmitUTok2 k3 k13 k16 false)
      .skip .skip .skip,
    pClear k12]
private def pPhase3 : Prog (Fin 19) :=
  let k2 : Fin 19 := 2; let k3 : Fin 19 := 3; let k4 : Fin 19 := 4; let k5 : Fin 19 := 5
  let k6 : Fin 19 := 6; let k7 : Fin 19 := 7; let k8 : Fin 19 := 8; let k9 : Fin 19 := 9
  let k10 : Fin 19 := 10; let k12 : Fin 19 := 12; let k13 : Fin 19 := 13; let k14 : Fin 19 := 14
  let k15 : Fin 19 := 15; let k16 : Fin 19 := 16; let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  let findNext := seqL [
    pCopyToks k8 k12 k16 k17 k18, pCopyToks k8 k12 k16 k17 k18,
    pCopyBar k3 k15 k16, .whileNE k15 (.seq (pPop1 k15) (pDropTok k12 k16 k18)),
    pReadTok k12 k14 k16 k18, pPop1 k14,
    pCopyBar k3 k6 k16, pScaleBar 3 k9 k7 k16 k17,
    .whileNE k7 (seqL [pPop1 k7, .push k6 (.bit false),
      pCopyBar k6 k16 k17, pScaleBar 3 k9 k17 k15 k18, pEqBits k16 k17 k15,
      pIfNE k15 (.seq (pPop1 k15) (pClear k6)) .skip,
      pReadTok k12 k16 k17 k18, pPop1 k16,
      pIfNE k5 (pClear k16)
        (seqL [pCopyBar k14 k17 k18, pEqBits k16 k17 k15,
          pIfNE k15 (seqL [pPop1 k15, .push k5 (.bit true), pCopyBar k6 k4 k16]) .skip])]),
    pClear k12, pClear k14, pClear k6, pClear k5]
  seqL [pScaleBar 3 k9 k2 k16 k17,
    .whileNE k2 (seqL [pPop1 k2,
      pEmitUTok2 k3 k13 k16 false, pEmitUTok2 k3 k13 k16 true, pEmitUTok2 k3 k13 k16 true,
      findNext, pEmitUTok2 k4 k13 k16 false, pClear k4, .push k3 (.bit false)]),
    pClear k3,
    pCopyBar k9 k2 k16,
    .whileNE k2 (seqL [pPop1 k2,
      pEmitLitV, .push k3 (.bit false), pEmitLitV,
      pEmitLitV, .push k3 (.bit false), pEmitLitV,
      pEmitLitV, repPop k3 2, pEmitLitV, repPush k3 (.bit false) 3]),
    pClear k3, pClear k8, pRevToks k13 k10 k16 k18]
private def pStrandUp (r : ℕ) : Prog (Fin 19) :=
  let k3 : Fin 19 := 3; let k4 : Fin 19 := 4; let k6 : Fin 19 := 6
  let k13 : Fin 19 := 13; let k16 : Fin 19 := 16
  seqL [repPush k4 (.bit false) r, repPush k6 (.bit false) 26,
    .whileNE k6 (seqL [pPop1 k6, .push k13 .comma, pCopyBar k3 k13 k16,
      pCopyBar k4 k13 k16, repPush k4 (.bit false) 9]),
    pClear k4]
private def pStrandDn (r : ℕ) : Prog (Fin 19) :=
  let k3 : Fin 19 := 3; let k4 : Fin 19 := 4; let k6 : Fin 19 := 6
  let k13 : Fin 19 := 13; let k16 : Fin 19 := 16
  seqL [pPush225 k4 k6, repPush k4 (.bit false) r, repPush k6 (.bit false) 26,
    .whileNE k6 (seqL [pPop1 k6, .push k13 .comma, pCopyBar k3 k13 k16,
      pCopyBar k4 k13 k16, repPop k4 9]),
    pClear k4]
private def pPhase4 : Prog (Fin 19) :=
  let k2 : Fin 19 := 2; let k3 : Fin 19 := 3; let k9 : Fin 19 := 9; let k11 : Fin 19 := 11
  let k12 : Fin 19 := 12; let k13 : Fin 19 := 13; let k16 : Fin 19 := 16
  let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  let emitBlk := seqL [pStrandUp 1, pStrandDn 0, pStrandUp 3, pStrandDn 2,
    pStrandUp 5, pStrandDn 4, pStrandUp 7, pStrandDn 6, pStrandUp 8]
  seqL [.push k13 .comma, .push k3 (.bit false), pScaleBar 6 k9 k2 k16 k17,
    .whileNE k2 (seqL [pPop1 k2, emitBlk, pPush234 k3 k16, .push k12 .comma]),
    pClear k3, pRevToks k13 k11 k16 k18]
private def pReadIncUsed (w bw : Fin 19) : Prog (Fin 19) :=
  let k12 : Fin 19 := 12; let k13 : Fin 19 := 13; let k15 : Fin 19 := 15
  let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  seqL [pCopyBar w k15 k16,
    .whileNE k15 (.seq (pPop1 k15) (pMoveTok k12 k13 k16 k18)),
    pReadTok k12 bw k16 k18,
    .push k13 .comma, pCopyBar bw k13 k16, .push k13 (.bit false),
    pRevToks k12 k13 k16 k18, pRevToks k13 k12 k16 k18]
private def pIdxOf (tgt out : Fin 19) : Prog (Fin 19) :=
  let k11 : Fin 19 := 11; let k13 : Fin 19 := 13; let k15 : Fin 19 := 15
  let k16 : Fin 19 := 16; let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  seqL [pCopyToks k11 k13 k16 k17 k18,
    .whileNE k13 (seqL [pReadTok k13 k16 k17 k18, pCopyBar tgt k17 k18,
      pEqBits k16 k17 k15,
      pIfNE k15 (.seq (pPop1 k15) (pClear k13)) (.push out (.bit false))])]
private def pFindCut (w bw out : Fin 19) : Prog (Fin 19) :=
  let k2 : Fin 19 := 2; let k14 : Fin 19 := 14; let k15 : Fin 19 := 15
  let k16 : Fin 19 := 16; let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  seqL [pScale234 w k14 k16 k17 k18, pScaleBar 36 bw k14 k16 k17, repPush k14 (.bit false) 99,
    pIdxOf k14 out,
    repPush k14 (.bit false) 9, pIdxOf k14 k2,
    pCopyBar out k16 k17, .push k16 (.bit false), pEqBits k2 k16 k15,
    pIfNE k15 (pPop1 k15) (seqL [pClear out, repPush k14 (.bit false) 9, pIdxOf k14 out]),
    pClear k14]
private def pPhase5 : Prog (Fin 19) :=
  let k3 : Fin 19 := 3; let k4 : Fin 19 := 4; let k5 : Fin 19 := 5; let k6 : Fin 19 := 6
  let k7 : Fin 19 := 7; let k8 : Fin 19 := 8; let k10 : Fin 19 := 10; let k11 : Fin 19 := 11
  let k12 : Fin 19 := 12; let k13 : Fin 19 := 13; let k14 : Fin 19 := 14; let k15 : Fin 19 := 15
  let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  seqL [
    .whileNE k10 (seqL [pReadTok k10 k3 k16 k18, pReadTok k10 k4 k16 k18,
      pReadIncUsed k3 k5, pReadIncUsed k4 k6,
      pFindCut k3 k5 k7, pFindCut k4 k6 k8,
      pClear k3, pClear k4, pClear k5, pClear k6,
      .whileNE k7 (pIfNE k8 (seqL [pPop1 k7, pPop1 k8, .push k3 (.bit false)]) (pRevMove k7 k4)),
      pRevMove k8 k4,
      .push k3 (.bit false),
      .whileNE k3 (.seq (pPop1 k3) (pMoveTok k11 k13 k16 k18)),
      .whileNE k4 (.seq (pPop1 k4) (pMoveTok k11 k14 k16 k18)),
      pRevToks k14 k15 k16 k18, pRevToks k15 k11 k16 k18, pRevToks k13 k11 k16 k18]),
    pClear k12]
private def pPhase6 : Prog (Fin 19) :=
  let k1 : Fin 19 := 1; let k2 : Fin 19 := 2; let k3 : Fin 19 := 3; let k9 : Fin 19 := 9
  let k11 : Fin 19 := 11; let k13 : Fin 19 := 13; let k15 : Fin 19 := 15
  let k16 : Fin 19 := 16; let k17 : Fin 19 := 17; let k18 : Fin 19 := 18
  seqL [pScaleBar 7 k9 k3 k16 k17, pBarToEnc k3 k1 k15 k16 k18,
    pRevToks k11 k13 k16 k18,
    .whileNE k13 (.seq (pReadTok k13 k3 k16 k18) (pBarToEnc k3 k1 k15 k16 k18)),
    pScaleBar 6 k9 k2 k16 k17, pScale234 k2 k3 k16 k17 k18, .push k3 (.bit false),
    pBarToEnc k3 k1 k15 k16 k18,
    pClearAll 19 k1]
def diamondInst : TaskInstance := { n := 4, pi := listToPerm diamondList diamond_perm, bound := 0 }
def reduceProg : Prog (Fin 19) :=
  let k0 : Fin 19 := 0; let k1 : Fin 19 := 1; let k2 : Fin 19 := 2; let k5 : Fin 19 := 5
  let k16 : Fin 19 := 16; let k18 : Fin 19 := 18
  .seq (pReadTok k0 k2 k16 k18)
    (pIfNE k2
      (.seq pPhase2a
        (pIfNE k5
          (.seq (pClearAll 19 k1) (pPushList k1 (encodeInstance diamondInst)))
          (seqL [pPhase2b, pPhase3, pPhase4, pPhase5, pPhase6])))
      (seqL [pClearAll 19 k1, .push k1 .comma, .push k1 .comma]))
private def mkS : List (Fin 19 × List Γ') → Fin 19 → List Γ'
  | [], _ => []
  | (i, v) :: ps, k => if k = i then v else mkS ps k
private lemma flat_bTok_rev (xs : List (List Bool)) :
    (xs.reverse.flatMap bTok).length = (xs.flatMap bTok).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, List.flatMap_append, List.flatMap_cons, ih, Nat.add_comm]
private lemma splitClause_size : ∀ (cl : List Lit) (fid : ℕ),
    (splitClause cl fid).1.length ≤ cl.length ∧
    (splitClause cl fid).2 ≤ fid + cl.length
  | [], _ => by simp [splitClause]
  | [_], _ => by simp [splitClause]
  | [_, _], _ => by simp [splitClause]
  | [_, _, _], _ => by simp [splitClause]
  | a :: b :: c :: d :: rest, fid => by
    obtain ⟨h1, h2⟩ := splitClause_size ((freshVar fid, false) :: c :: d :: rest) (fid + 1)
    rw [splitClause]; simp only [List.length_cons] at h1 h2 ⊢; exact ⟨by omega, by omega⟩
termination_by l _ => l.length
private def encCl (cl : List (ℕ × Bool)) : List Γ' :=
  encodeList (fun lit => OMA.S_mo_419290.encodeNat lit.1 ++ [.bit lit.2]) cl
private lemma runs_pSplitStep (cl : List Lit) (fid L : ℕ) (hne : cl ≠ [])
    (hvar : ∀ l ∈ cl, l.1.2.length ≤ L) (hfid : fid + cl.length ≤ L)
    (s : Fin 19 → List Γ')
    (h4 : s 4 = (List.replicate fid true).map .bit)
    (h6 : s 6 = (cl.map litBits).flatMap bTok)
    (h14 : s 14 = uBar cl.length) (h16 : s 16 = []) (h18 : s 18 = []) :
    let res := splitClause cl fid
    RunsLe pSplitStep s
      (update (update (update (update s 14 []) 6 [])
        4 ((List.replicate res.2 true).map .bit))
        7 (((flattenNAE res.1).reverse.map litBits).flatMap bTok ++ s 7))
      (cl.length * (40 * L + 80)) := by
  induction cl, fid using splitClause.induct generalizing s with
  | case1 => exact absurd rfl hne
  | case2 a fid =>
    have ha : (litBits a).length ≤ L + 2 := by
      have := hvar a List.mem_cons_self; simp [litBits]; omega
    have p1 := runs_pPop1 (14 : Fin 19) s; rw [h14] at p1
    have b1 := runs_pCopyTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := update s 14 []) (bs := litBits a) (rest := []) (by simpa using h6) h16 h18
    have b2 := runs_pCopyTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b1) (bs := litBits a) (rest := []) (by simpa using h6) h16 h18
    have b3 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b2) (bs := litBits a) (rest := []) (by simpa using h6) h16 h18
    have br := runs_pIfNE_nil (k := (14 : Fin 19))
      (pT := .seq (pPop1 14) (pIfNE 14
        (.seq (pPop1 14) (pIfNE 14
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pEmitFresh 4 7 16 true,
            pEmitFresh 4 6 16 false, .push 4 (.bit true), repPush 14 (.bit false) 2])
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pMoveTok 6 7 16 18])))
        (seqL [pMoveTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])))
      (by simp) (runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_one b3)))
    have wn : RunsLe pSplitStep (endSt br) (endSt br) 1 :=
      runsLe_while_nil (14 : Fin 19) _ (endSt br) (T := 1) (by simp)
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_while_cons 14 _ (by simp [h14, uBar]) (runsLe_seq p1 br) wn) (by simp; omega))
    funext j; by_cases hj7 : j = 7
    · subst hj7; simp [endSt, splitClause, flattenNAE, List.append_assoc]
    · by_cases hj6 : j = 6
      · subst hj6; simp [endSt]
      · by_cases hj14 : j = 14
        · subst hj14; simp [endSt]
        · by_cases hj4 : j = 4
          · subst hj4; dsimp only [endSt]; simp [splitClause, h4]
          · dsimp only [endSt]
            simp only [update_of_ne hj7, update_of_ne hj6,
              update_of_ne hj14, update_of_ne hj4]
  | case3 a b fid =>
    have ha : (litBits a).length ≤ L + 2 := by have := hvar a (by simp); simp [litBits]; omega
    have hb : (litBits b).length ≤ L + 2 := by have := hvar b (by simp); simp [litBits]; omega
    have p1 := runs_pPop1 (14 : Fin 19) s; rw [h14] at p1
    have p2 := runs_pPop1 (14 : Fin 19) (update s 14 (uBar 1))
    have b1 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := update (update s 14 (uBar 1)) 14 []) (bs := litBits a)
      (rest := bTok (litBits b)) (by simpa [List.append_assoc] using h6) h16 h18
    have b2 := runs_pCopyTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b1) (bs := litBits b) (rest := []) (by simp) h16 h18
    have b3 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b2) (bs := litBits b) (rest := []) (by simp) h16 h18
    have br := runs_pIfNE_ne (k := (14 : Fin 19))
      (pF := seqL [pCopyTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])
      (by simp [uBar])
      (runsLe_seq p2 (runs_pIfNE_nil (k := (14 : Fin 19))
        (pT := .seq (pPop1 14) (pIfNE 14
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pEmitFresh 4 7 16 true,
            pEmitFresh 4 6 16 false, .push 4 (.bit true), repPush 14 (.bit false) 2])
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pMoveTok 6 7 16 18])))
        (by simp [uBar]) (runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_one b3)))))
    have wn := runsLe_while_nil (14 : Fin 19)
      (.seq (pPop1 14) (pIfNE 14 (.seq (pPop1 14) (pIfNE 14
        (.seq (pPop1 14) (pIfNE 14
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pEmitFresh 4 7 16 true,
            pEmitFresh 4 6 16 false, .push 4 (.bit true), repPush 14 (.bit false) 2])
          (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pMoveTok 6 7 16 18])))
        (seqL [pMoveTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])))
        (seqL [pCopyTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])))
      (endSt br) (T := 1) (by simp [uBar])
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_while_cons 14 _ (by simp [h14, uBar]) (runsLe_seq p1 br) wn) (by simp; omega))
    funext j; fin_cases j <;> simp_all [update, splitClause, flattenNAE, List.append_assoc]
  | case4 a b c fid =>
    have ha : (litBits a).length ≤ L + 2 := by have := hvar a (by simp); simp [litBits]; omega
    have hb : (litBits b).length ≤ L + 2 := by have := hvar b (by simp); simp [litBits]; omega
    have hc : (litBits c).length ≤ L + 2 := by have := hvar c (by simp); simp [litBits]; omega
    have p1 := runs_pPop1 (14 : Fin 19) s; rw [h14] at p1
    have p2 := runs_pPop1 (14 : Fin 19) (update s 14 (uBar 2))
    have p3 := runs_pPop1 (14 : Fin 19) (update (update s 14 (uBar 2)) 14 (uBar 1))
    have b1 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := update (update (update s 14 (uBar 2)) 14 (uBar 1)) 14 [])
      (bs := litBits a) (rest := bTok (litBits b) ++ bTok (litBits c))
      (by simpa [List.append_assoc] using h6) h16 h18
    have b2 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b1) (bs := litBits b) (rest := bTok (litBits c)) (by simp) h16 h18
    have b3 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b2) (bs := litBits c) (rest := []) (by simp) h16 h18
    have br := runs_pIfNE_ne (k := (14 : Fin 19))
      (pF := seqL [pCopyTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])
      (by simp [uBar])
      (runsLe_seq p2 (runs_pIfNE_ne (k := (14 : Fin 19))
        (pF := seqL [pMoveTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])
        (by simp [uBar])
        (runsLe_seq p3 (runs_pIfNE_nil (k := (14 : Fin 19))
          (pT := seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pEmitFresh 4 7 16 true,
            pEmitFresh 4 6 16 false, .push 4 (.bit true), repPush 14 (.bit false) 2])
          (by simp [uBar]) (runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_one b3)))))))
    have wn : RunsLe pSplitStep (endSt br) (endSt br) 1 :=
      runsLe_while_nil (14 : Fin 19) _ (endSt br) (T := 1) (by simp)
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_while_cons 14 _ (by simp [h14, uBar]) (runsLe_seq p1 br) wn) (by simp; omega))
    funext j; dsimp only [endSt]
    by_cases hj7 : j = 7
    · subst hj7; simp [splitClause, flattenNAE, List.append_assoc]
    · by_cases hj6 : j = 6
      · subst hj6; simp
      · by_cases hj14 : j = 14
        · subst hj14; simp
        · by_cases hj4 : j = 4
          · subst hj4; simp [splitClause, h4]
          · simp only [update_of_ne hj7, update_of_ne hj6,
              update_of_ne hj14, update_of_ne hj4]
  | case5 a b c d rest fid fv ih =>
    have ha : (litBits a).length ≤ L + 2 := by have := hvar a (by simp); simp [litBits]; omega
    have hb : (litBits b).length ≤ L + 2 := by have := hvar b (by simp); simp [litBits]; omega
    have p1 := runs_pPop1 (14 : Fin 19) s
    rw [h14, show (a :: b :: c :: d :: rest).length = rest.length + 4 by simp] at p1
    have p2 := runs_pPop1 (14 : Fin 19) (update s 14 (uBar (rest.length + 3)))
    have p3 := runs_pPop1 (14 : Fin 19)
      (update (update s 14 (uBar (rest.length + 3))) 14 (uBar (rest.length + 2)))
    let sp3 := update s 14 (uBar (rest.length + 1))
    have b1 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := sp3) (bs := litBits a)
      (rest := bTok (litBits b) ++ (((c :: d :: rest).map litBits).flatMap bTok))
      (by simpa [sp3, List.append_assoc] using h6) h16 h18
    have b2 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt b1) (bs := litBits b) (rest := ((c :: d :: rest).map litBits).flatMap bTok)
      rfl h16 h18
    have b3 := runs_pEmitFresh (fid := (4 : Fin 19)) (dst := 7) (tmp := 16)
      (by decide) (by decide) (by decide) true (s := endSt b2) (by simpa [sp3] using h4) h16
    have b4 := runs_pEmitFresh (fid := (4 : Fin 19)) (dst := 6) (tmp := 16)
      (by decide) (by decide) (by decide) false (s := endSt b3) (by simpa [sp3] using h4) h16
    have b5 := runsLe_push (4 : Fin 19) (.bit true) (endSt b4)
    have b6 := runs_repPush (14 : Fin 19) (.bit false) 2 (endSt b5)
    have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3
      (runsLe_seq_cons b4 (runsLe_seq_cons b5 (runsLe_seq_one b6)))))
    have br := runs_pIfNE_ne (k := (14 : Fin 19))
      (pF := seqL [pCopyTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])
      (by simp [uBar_succ])
      (runsLe_seq p2 (runs_pIfNE_ne (k := (14 : Fin 19))
        (pF := seqL [pMoveTok 6 7 16 18, pCopyTok 6 7 16 18, pMoveTok 6 7 16 18])
        (by simp [uBar_succ])
        (runsLe_seq (runsLe_eq rfl (by simp [sp3, uBar_succ]) p3)
          (runs_pIfNE_ne (k := (14 : Fin 19))
            (pF := seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18, pMoveTok 6 7 16 18])
            (by simp [sp3, uBar_succ]) bseq))))
    have hrec := ih (List.cons_ne_nil _ _)
      (fun l hl => by
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [fv, freshVar] at hfid ⊢; omega
        · exact hvar l (by simp [hl]))
      (by simp at hfid ⊢; omega) (endSt bseq)
      (by simp [sp3, h4, List.replicate_succ])
      (by simp [sp3, encLit, fv])
      (by simp [sp3, uBar_succ]) h16 h18
    have htm : 1 + (1 + (2 + (1 + (2 + (1 + (2 + (6 * (litBits a).length + 7 +
        (6 * (litBits b).length + 7 + (7 * fid + 5 + (7 * fid + 5 + (1 + (2 + 0)))))))))))) +
        (((fv, false) :: c :: d :: rest).length * (40 * L + 80)) ≤
        (a :: b :: c :: d :: rest).length * (40 * L + 80) := by
      simp only [List.length_cons] at hfid ⊢
      have : (rest.length + 1 + 1 + 1 + 1) * (40 * L + 80) =
          (rest.length + 1 + 1 + 1) * (40 * L + 80) + (40 * L + 80) := by ring
      omega
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_while_cons 14 _ (by simp [h14, uBar_succ]) (runsLe_seq p1 br) hrec) htm)
    rw [splitClause]
    funext j; fin_cases j <;>
      simp [sp3, fv, encLit, flattenNAE, update, List.append_assoc]
private lemma runs_pReadLits (L : ℕ) :
    ∀ (xs : List (ℕ × Bool)) (tail : List Γ') (st : Fin 19 → List Γ'),
      xs.length ≤ L → (∀ l ∈ xs, (Computability.encodeNat l.1).length ≤ L) →
      st 3 = (Computability.encodeNat xs.length).map .bit →
      st 0 = (xs.flatMap fun l => OMA.S_mo_419290.encodeNat l.1 ++ [.bit l.2]) ++ tail →
      st 16 = [] → st 18 = [] →
      RunsLe (.whileNE 3 (seqL [pDecBits 3 16 18, pRevTok 0 16 18,
        .popCases 0 .skip .skip
          (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit false)])
          (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit true)])
          .skip .skip .skip, .push 14 (.bit false)])) st
        (update (update (update (update st 3 []) 0 tail)
          13 ((((tagClause xs).reverse).map litBits).flatMap bTok ++ st 13))
          14 (uBar xs.length ++ st 14))
        (xs.length * (12 * L + 26) + 1) := by
    intro xs; induction xs with
    | nil =>
      intro tail st _ _ h3 h0 _ _
      refine runsLe_eq rfl ?_ (runsLe_while_nil 3 _ st (by simpa [encNat_zero] using h3))
      funext j; fin_cases j <;> simp_all [update, tagClause, uBar, encNat_zero]
    | cons l xs ih =>
      intro tail st hlen hvl h3 h0 h16 h18
      have hll : (Computability.encodeNat l.1).length ≤ L := hvl l List.mem_cons_self
      have hcl := le_trans (encNat_len_le (xs.length + 1)) (by simp at hlen; omega)
      have b1 := runs_pDecBits (bits := (3 : Fin 19)) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (n := xs.length) (by simpa using h3) h16 h18
      have b2 := runs_pRevTok (src := (0 : Fin 19)) (dst := 16) (fl := 18)
        (by decide) (by decide) (by decide)
        (s := update st 3 ((Computability.encodeNat xs.length).map .bit))
        (bs := Computability.encodeNat l.1)
        (by simpa [List.flatMap_cons, encodeNat_eq_bTok, List.append_assoc] using h0) h18
      rw [show update st 3 _ 16 = [] from h16, List.append_nil] at b2
      let sm2 := update (update (update st 3
        ((Computability.encodeNat xs.length).map .bit)) 0
        (.bit l.2 :: ((xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [.bit x.2]) ++ tail)))
        16 ((Computability.encodeNat l.1).reverse.map .bit)
      let sm3 := update (update (update sm2 0
        ((xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [.bit x.2]) ++ tail)) 16 [])
        13 (bTok (litBits ((false, Computability.encodeNat l.1), l.2)) ++ st 13)
      have b3 : RunsLe (.popCases 0 .skip .skip
          (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit false)])
          (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit true)])
          .skip .skip .skip) sm2 sm3 (3 * (Computability.encodeNat l.1).length + 5) := by
        refine runsLe_pop 0 _ _ _ _ _ _ _ (T := 3 * (Computability.encodeNat l.1).length + 4) ?_
        have hsm0 : sm2 0 = .bit l.2 :: _ := rfl
        rw [hsm0]; simp only [List.head?_cons, List.tail_cons]
        have hp : RunsLe (seqL [.push 13 .comma, pRevMove 16 13,
            .push 13 (.bit false), .push 13 (.bit l.2)])
            (update sm2 0 ((xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [.bit x.2]) ++ tail))
            sm3 (3 * (Computability.encodeNat l.1).length + 4) := by
          have q1 := runsLe_push (13 : Fin 19) .comma
            (update sm2 0 ((xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [.bit x.2]) ++ tail))
          have q2 := runs_pRevMove (src := (16 : Fin 19)) (dst := 13) (by decide) (endSt q1)
          have q3 := runsLe_push (13 : Fin 19) (.bit false) (endSt q2)
          have q4 := runsLe_push (13 : Fin 19) (.bit l.2) (endSt q3)
          refine runsLe_eq rfl ?_ (runsLe_mono
            (runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_cons q3 (runsLe_seq_one q4))))
            (by simp [sm2]; omega))
          dsimp only [endSt]; funext j; fin_cases j <;>
            simp [sm2, sm3, update, bTok, litBits, ← List.map_reverse, List.append_assoc]
        cases hb : l.2 <;> simpa [hb, Prog.selBranch] using hp
      have b4 := runsLe_push (14 : Fin 19) (.bit false) sm3
      have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3 (runsLe_seq_one b4)))
      have hrec := ih tail (endSt b4) (by simp at hlen; omega)
        (fun x hx => hvl x (List.mem_cons_of_mem _ hx)) rfl rfl rfl h18
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 3 _ (by simp [h3, (encNat_eq_nil (xs.length + 1)).not.mpr (by omega)])
          bseq hrec) (by simp only [List.length_cons, Nat.add_one_mul]; linarith))
      have h14_cat : uBar xs.length ++ .bit false :: st 14 = .bit false :: (uBar xs.length ++ st 14) := by
        rw [← List.singleton_append, ← List.append_assoc]
        simp [uBar, ← List.replicate_succ', List.replicate_succ]
      funext j; fin_cases j <;>
        simp [endSt, sm2, sm3, h16, update, tagClause, List.reverse_cons,
          List.flatMap_append, uBar_succ, h14_cat, List.append_assoc]
private lemma runs_pPhase2a (formula : CNF) (L : ℕ)
    (hL : (encodeCNF formula).length ≤ L)
    (s : Fin 19 → List Γ')
    (h0 : s 0 = formula.flatMap encCl)
    (h2 : s 2 = (Computability.encodeNat formula.length).map .bit)
    (hrest : ∀ k : Fin 19, k ≠ 0 → k ≠ 2 → s k = []) :
    let sp := splitAll (formula.map tagClause) 1
    let emp := formula.any (fun cl => cl.isEmpty)
    RunsLe pPhase2a s
      (mkS [(4, (List.replicate sp.2 true).map .bit),
            (5, if emp then [.bit true] else []),
            (7, ((flattenNAE sp.1).reverse.map litBits).flatMap bTok)])
      (60 * (L + 1) * (L + 1)) := by
  have hcl_len : ∀ cl : List (ℕ × Bool), 2 * cl.length + 1 ≤ (encCl cl).length := by
    intro cl; simp only [encCl, encodeList, OMA.S_mo_419290.encodeNat, List.length_append,
      List.length_map, List.length_singleton]
    have : ∀ xs : List (ℕ × Bool),
        2 * xs.length ≤ (xs.flatMap fun l => (Computability.encodeNat l.1).map Γ'.bit ++
          [Γ'.comma] ++ [Γ'.bit l.2]).length := by
      intro xs; induction xs with | nil => simp | cons _ _ ih => simp; omega
    have := this cl; omega
  have hflat_le : (formula.flatMap encCl).length ≤ L := by
    simp only [encodeCNF, encodeList, List.length_append] at hL
    change (_ + (formula.flatMap encCl).length) ≤ L at hL; omega
  have hclLoop : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ) (emp : Bool) (acc : List Γ')
      (st : Fin 19 → List Γ'),
      fid + (cls.flatMap encCl).length ≤ L + 1 →
      st 0 = cls.flatMap encCl →
      st 2 = (Computability.encodeNat cls.length).map .bit →
      st 4 = (List.replicate fid true).map .bit →
      st 5 = (if emp then [.bit true] else []) →
      st 7 = acc →
      (∀ k : Fin 19, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → k ≠ 7 → st k = []) →
      let sp := splitAll (cls.map tagClause) fid
      let emp' := emp || cls.any (fun cl => cl.isEmpty)
      RunsLe (.whileNE 2 (seqL [pDecBits 2 16 18, pReadTok 0 3 16 18,
        pIfNE 3 (seqL [
          .whileNE 3 (seqL [pDecBits 3 16 18, pRevTok 0 16 18,
            .popCases 0 .skip .skip
              (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit false)])
              (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit true)])
              .skip .skip .skip,
            .push 14 (.bit false)]),
          pRevToks 13 6 16 18, pSplitStep])
          (.seq (pClear 5) (.push 5 (.bit true)))])) st
        (mkS [(4, (List.replicate sp.2 true).map .bit),
              (5, if emp' then [.bit true] else []),
              (7, ((flattenNAE sp.1).reverse.map litBits).flatMap bTok ++ acc)])
        ((cls.flatMap encCl).length * (58 * L + 110) + 1) := by
    intro cls; induction cls with
    | nil =>
      intro fid emp acc st _ h0 h2 h4 h5 h7 hr
      have h2nil : st 2 = [] := by simpa [encNat_zero] using h2
      refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st h2nil)
      funext j; by_cases j4 : j = 4
      · subst j4; simpa [mkS, splitAll] using h4
      · by_cases j5 : j = 5
        · subst j5; simpa [mkS] using h5
        · by_cases j7 : j = 7
          · subst j7; simpa [mkS, splitAll, flattenNAE] using h7
          · by_cases j0 : j = 0
            · subst j0; simpa [mkS] using h0
            · by_cases j2 : j = 2
              · subst j2; simpa [mkS] using h2nil
              · rw [hr j j0 j2 j4 j5 j7]; dsimp only [mkS]
                rw [if_neg j4, if_neg j5, if_neg j7]
    | cons cl cls ih =>
      intro fid emp acc st hbound h0 h2 h4 h5 h7 hr
      have hce := hcl_len cl
      have hce_pos : 1 ≤ (encCl cl).length := by omega
      have hcls_le : cls.length + 1 ≤ L + 1 := by
        have : ∀ xs : List (List (ℕ × Bool)), xs.length ≤ (xs.flatMap encCl).length := by
          intro xs; induction xs with
          | nil => simp
          | cons c cs ihc =>
            have := hcl_len c; simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega
        have := this cls; simp only [List.flatMap_cons, List.length_append] at hbound; omega
      have hcl_L : cl.length ≤ L := by
        simp only [List.flatMap_cons, List.length_append] at hbound; omega
      have hc1 := runs_pDecBits (bits := (2 : Fin 19)) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (n := cls.length) (by simpa using h2)
        (hr 16 (by decide) (by decide) (by decide) (by decide) (by decide))
        (hr 18 (by decide) (by decide) (by decide) (by decide) (by decide))
      have hc2 := runs_pReadTok (src := (0 : Fin 19)) (dst := 3) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := update st 2 ((Computability.encodeNat cls.length).map .bit))
        (bs := Computability.encodeNat cl.length)
        (rest := (cl.flatMap fun l => OMA.S_mo_419290.encodeNat l.1 ++ [Γ'.bit l.2]) ++ cls.flatMap encCl)
        (by simpa [List.flatMap_cons, encCl, encodeList, encodeNat_eq_bTok, List.append_assoc] using h0)
        (hr 3 (by decide) (by decide) (by decide) (by decide) (by decide))
        (hr 16 (by decide) (by decide) (by decide) (by decide) (by decide))
        (hr 18 (by decide) (by decide) (by decide) (by decide) (by decide))
      let sm := update (update (update st 2
        ((Computability.encodeNat cls.length).map .bit)) 0
        ((cl.flatMap fun l => OMA.S_mo_419290.encodeNat l.1 ++ [.bit l.2]) ++ cls.flatMap encCl))
        3 ((Computability.encodeNat cl.length).map .bit)
      have hc1l := le_trans (encNat_len_le (cls.length + 1)) (by omega)
      have hc2l := le_trans (encNat_len_le cl.length) hcl_L
      by_cases hcl0 : cl = []
      · subst hcl0
        have h3nil : sm 3 = [] := by simp [sm, encNat_zero]
        have he1 := runs_pClear (5 : Fin 19) sm
        have he2 := runsLe_push (5 : Fin 19) (.bit true) (update sm 5 [])
        have hbr := runs_pIfNE_nil
          (pT := seqL [
            .whileNE 3 (seqL [pDecBits 3 16 18, pRevTok 0 16 18,
              .popCases 0 .skip .skip
                (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit false)])
                (seqL [.push 13 .comma, pRevMove 16 13, .push 13 (.bit false), .push 13 (.bit true)])
                .skip .skip .skip,
              .push 14 (.bit false)]),
            pRevToks 13 6 16 18, pSplitStep]) h3nil (runsLe_seq he1 he2)
        have h5l : (sm 5).length ≤ 1 := by simp [sm, h5]; cases emp <;> simp
        have hrec := ih fid true acc (endSt he2)
          (by simp only [List.flatMap_cons, List.length_append] at hbound; omega)
          rfl rfl h4 rfl h7 (fun k a b c d e => by
            by_cases hk3 : k = 3
            · subst hk3; simp [endSt, sm, encNat_zero]
            · simpa [endSt, sm, hk3, a, b, c, d, e, update] using hr k a b c d e)
        have htm : 1 + (6 * (Computability.encodeNat (cls.length + 1)).length + 9 +
            (6 * (Computability.encodeNat ([] : List (ℕ × Bool)).length).length + 6 +
              (1 + (2 * (sm 5).length + 1 + 1) + 0))) +
            ((cls.flatMap encCl).length * (58 * L + 110) + 1) ≤
            ((([] :: cls).flatMap encCl).length * (58 * L + 110) + 1) := by
          simp only [List.flatMap_cons, List.length_append, List.length_nil, encNat_zero,
            Nat.add_mul]
          have : 1 * (58 * L + 110) ≤ (encCl []).length * (58 * L + 110) :=
            Nat.mul_le_mul_right _ hce_pos
          omega
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 2 _ (by simp [h2, (encNat_eq_nil (cls.length + 1)).not.mpr (by omega)])
            (runsLe_seq_cons hc1 (runsLe_seq_cons hc2 (runsLe_seq_one hbr))) hrec) htm)
        simp [tagClause, splitAll, splitClause, flattenNAE]
      · have h3ne : sm 3 ≠ [] := by
          have : cl.length ≠ 0 := by intro h; exact hcl0 (List.eq_nil_of_length_eq_zero h)
          simp [sm, (encNat_eq_nil cl.length).not.mpr this]
        have hvl : ∀ l ∈ cl, (Computability.encodeNat l.1).length ≤ L := by
          intro l hl
          have hmem : (OMA.S_mo_419290.encodeNat l.1 ++ [Γ'.bit l.2]).length ≤ (encCl cl).length := by
            have hsub : ∀ xs : List (ℕ × Bool), l ∈ xs →
                (OMA.S_mo_419290.encodeNat l.1 ++ [Γ'.bit l.2]).length ≤
                  (xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [Γ'.bit x.2]).length := by
              intro xs; induction xs with
              | nil => simp
              | cons x xs ihx =>
                intro hmx; rcases List.mem_cons.mp hmx with rfl | h
                · rw [List.flatMap_cons]; conv_rhs => rw [List.length_append]
                  exact Nat.le_add_right _ _
                · rw [List.flatMap_cons]; conv_rhs => rw [List.length_append]
                  exact le_trans (ihx h) (Nat.le_add_left _ _)
            dsimp only [encCl, encodeList]; conv_rhs => rw [List.length_append]
            exact le_trans (hsub cl hl) (Nat.le_add_left _ _)
          simp only [List.flatMap_cons, List.length_append] at hbound
          simp only [OMA.S_mo_419290.encodeNat, List.length_append, List.length_map,
            List.length_singleton] at hmem
          omega
        have hr16 : st 16 = [] := hr 16 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hr18 : st 18 = [] := hr 18 (by decide) (by decide) (by decide) (by decide) (by decide)
        have rl := runs_pReadLits L cl (cls.flatMap encCl) sm hcl_L hvl rfl rfl hr16 hr18
        have hsm13 : sm 13 = [] := hr 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hsm14 : sm 14 = [] := hr 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [hsm13, hsm14, List.append_nil, List.append_nil] at rl
        have rv := runs_pRevToks (src := (13 : Fin 19)) (dst := 6) (tmp := 16) (fl := 18)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt rl)
          (tss := (tagClause cl).reverse.map litBits) rfl hr16 hr18
        rw [← List.map_reverse, List.reverse_reverse,
            show endSt rl 6 = [] from
              hr 6 (by decide) (by decide) (by decide) (by decide) (by decide),
            List.append_nil] at rv
        have h13_len : ((((tagClause cl).reverse).map litBits).flatMap bTok).length ≤
            2 * (encCl cl).length := by
          rw [List.map_reverse, flat_bTok_rev]
          simp only [encCl, encodeList, List.length_append]
          have : ∀ xs : List (ℕ × Bool),
              (((tagClause xs).map litBits).flatMap bTok).length ≤
                2 * (xs.flatMap fun x => OMA.S_mo_419290.encodeNat x.1 ++ [Γ'.bit x.2]).length := by
            intro xs; induction xs with
            | nil => simp [tagClause]
            | cons x xs ihx =>
              simp only [tagClause, List.map_cons, List.flatMap_cons, List.length_append,
                bTok_len, litBits, OMA.S_mo_419290.encodeNat, List.length_map,
                List.length_cons, List.length_nil] at ihx ⊢; omega
          have := this cl; omega
        have hfid_cl : fid + (tagClause cl).length ≤ L := by
          simp only [tagClause, List.length_map]
          simp only [List.flatMap_cons, List.length_append] at hbound; omega
        have rsp := runs_pSplitStep (tagClause cl) fid L (by simp [tagClause, hcl0])
          (fun l hl => by
            simp only [tagClause, List.mem_map] at hl; rcases hl with ⟨x, hx, rfl⟩
            exact hvl x hx) hfid_cl (endSt rv)
          (by dsimp only [endSt, sm]
              simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact h4)
          rfl
          (by dsimp only [endSt]
              simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
                update_self, tagClause, List.length_map])
          (by dsimp only [endSt, sm]
              simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hr16)
          (by dsimp only [endSt, sm]
              simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hr18)
        have hbr := runs_pIfNE_ne (pF := .seq (pClear 5) (.push 5 (.bit true))) h3ne
          (runsLe_seq_cons rl (runsLe_seq_cons rv (runsLe_seq_one rsp)))
        have hsp_sz := (splitClause_size (tagClause cl) fid).2
        rw [show (tagClause cl).length = cl.length from List.length_map _] at hsp_sz
        have hrec := ih (splitClause (tagClause cl) fid).2 emp
          (((flattenNAE (splitClause (tagClause cl) fid).1).reverse.map litBits).flatMap bTok ++ acc)
          (endSt rsp)
          (by simp only [List.flatMap_cons, List.length_append] at hbound; omega)
          rfl rfl rfl h5 (by simp [sm, h7])
          (fun k a b c d e => by
            by_cases k3 : k = 3; · subst k3; rfl
            by_cases k6 : k = 6; · subst k6; rfl
            by_cases k13 : k = 13; · subst k13; rfl
            by_cases k14 : k = 14; · subst k14; rfl
            simpa [endSt, sm, update, a, b, c, d, e, k3, k6, k13, k14]
              using hr k a b c d e)
        have hcl_pos : 1 ≤ cl.length :=
          Nat.pos_of_ne_zero (fun h => hcl0 (List.eq_nil_of_length_eq_zero h))
        have hstep_t : 1 + (6 * (Computability.encodeNat (cls.length + 1)).length + 9 +
            (6 * (Computability.encodeNat cl.length).length + 6 +
              (2 + (cl.length * (12 * L + 26) + 1 +
                (8 * ((((tagClause cl).reverse).map litBits).flatMap bTok).length + 1 +
                  (cl.length * (40 * L + 80) + 0))) + 0))) ≤
            (encCl cl).length * (58 * L + 110) := by
          have hm : (2 * cl.length + 1) * (58 * L + 110) ≤ (encCl cl).length * (58 * L + 110) :=
            Nat.mul_le_mul_right _ hce
          nlinarith
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 2 _ (by simp [h2, (encNat_eq_nil (cls.length + 1)).not.mpr (by omega)])
            (runsLe_seq_cons hc1 (runsLe_seq_cons hc2 (runsLe_seq_one hbr))) hrec)
          (by have hrl13 : (endSt rl 13).length =
                  (((tagClause cl).reverse.map litBits).flatMap bTok).length := rfl
              rw [hrl13, show (tagClause cl).length = cl.length from List.length_map _,
                  List.flatMap_cons, List.length_append, Nat.add_mul]
              clear * - hstep_t; omega))
        have hemp_cl : cl.isEmpty = false := by cases cl with | nil => contradiction | cons _ _ => rfl
        simp [splitAll, flattenNAE, List.flatMap_append, List.reverse_append, List.append_assoc,
          hemp_cl]
  have p0 := runsLe_push (4 : Fin 19) (.bit true) s
  rw [hrest 4 (by decide) (by decide)] at p0
  have p1 := hclLoop formula 1 false [] (update s 4 [.bit true])
    (by clear * - hflat_le; omega) h0 h2 rfl
    (hrest 5 (by decide) (by decide)) (hrest 7 (by decide) (by decide))
    (fun k a b c _ _ => by rw [update_of_ne c]; exact hrest k a b)
  simp only [Bool.false_or, List.append_nil] at p1
  have hp_tm : 1 + ((formula.flatMap encCl).length * (58 * L + 110) + 1 + 0) ≤
      60 * (L + 1) * (L + 1) := by clear * - hflat_le; nlinarith
  exact runsLe_mono (runsLe_seq_cons p0 (runsLe_seq_one p1)) hp_tm
private lemma runs_pPhase2b (cs : List Clause3) (fid L : ℕ)
    (hcs : cs.length ≤ L) (hfid : fid ≤ L + 1)
    (hvl : ∀ c ∈ cs, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) :
    let nae := toNAE cs fid
    RunsLe pPhase2b
      (mkS [(4, (List.replicate fid true).map .bit),
            (7, ((flattenNAE cs).reverse.map litBits).flatMap bTok)])
      (mkS [(8, ((flattenNAE nae).map litBits).flatMap bTok),
            (9, uBar nae.length)])
      (500 * (L + 1) * (L + 1)) := by
  have hsp_len : (((flattenNAE cs).map litBits).flatMap bTok).length ≤ 3 * cs.length * (L + 3) := by
    induction cs with
    | nil => simp [flattenNAE]
    | cons c cs ih =>
      obtain ⟨l1, l2, l3⟩ := hvl c List.mem_cons_self
      have ih' := ih (by simp at hcs; omega) (fun x hx => hvl x (List.mem_cons_of_mem _ hx))
      simp only [flattenNAE, List.flatMap_cons, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.length_append, List.length_nil, bTok_len, litBits, List.length_cons] at ih' ⊢
      nlinarith
  set s0 := mkS [(4, (List.replicate fid true).map .bit),
                 (7, ((flattenNAE cs).reverse.map litBits).flatMap bTok)]
  have r1 := runs_pRevToks (src := (7 : Fin 19)) (dst := 6) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (s := s0) (tss := (flattenNAE cs).reverse.map litBits) rfl rfl rfl
  rw [← List.map_reverse, List.reverse_reverse, show s0 6 = [] from rfl, List.append_nil] at r1
  have hs0_7 : (s0 7).length ≤ 3 * L * (L + 3) := by
    have heq : (s0 7).length = (((flattenNAE cs).map litBits).flatMap bTok).length := by
      change (((flattenNAE cs).reverse.map litBits).flatMap bTok).length = _
      rw [List.map_reverse, flat_bTok_rev]
    rw [heq]; nlinarith
  have go : ∀ (xs : List Clause3) (k cacc : ℕ) (acc : List Γ') (st : Fin 19 → List Γ'),
      k + xs.length ≤ 2 * L + 1 →
      (∀ c ∈ xs, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) →
      st 6 = ((flattenNAE xs).map litBits).flatMap bTok →
      st 4 = (List.replicate k true).map .bit →
      st 7 = acc → st 9 = uBar cacc → st 16 = [] → st 18 = [] →
      RunsLe (.whileNE 6 (seqL [pMoveTok 6 7 16 18, pMoveTok 6 7 16 18,
        pEmitFresh 4 7 16 true, pEmitFresh 4 7 16 false,
        pMoveTok 6 7 16 18, pEmitFresh0 7 true,
        .push 4 (.bit true), repPush 9 (.bit false) 2])) st
        (update (update (update (update st 6 [])
          4 ((List.replicate (k + xs.length) true).map .bit))
          7 (((flattenNAE (toNAE xs k)).reverse.map litBits).flatMap bTok ++ acc))
          9 (uBar (cacc + 2 * xs.length)))
        (xs.length * (50 * L + 80) + 1) := by
    intro xs; induction xs with
    | nil =>
      intro k cacc acc st _ _ h6 h4 h7 h9 _ _
      refine runsLe_eq rfl ?_ (runsLe_while_nil 6 _ st (by simpa [flattenNAE] using h6))
      have htn : toNAE [] k = [] := rfl
      rw [htn]; simp only [Nat.add_zero, Nat.mul_zero, List.length_nil, flattenNAE,
        List.flatMap_nil, List.reverse_nil, List.map_nil, List.nil_append]
      funext j; fin_cases j <;> simp [update, h4, h6, h7, h9, flattenNAE]
    | cons cl xs ih =>
      intro k cacc acc st hkb hv h6 h4 h7 h9 h16 h18
      rcases cl with ⟨a, b, c⟩
      obtain ⟨la, lb, lc⟩ := hv (a, b, c) List.mem_cons_self
      have m1 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := st) (bs := litBits a)
        (rest := bTok (litBits b) ++ bTok (litBits c) ++ ((flattenNAE xs).map litBits).flatMap bTok)
        (by simpa [flattenNAE, List.append_assoc] using h6) h16 h18
      have m2 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := endSt m1) (bs := litBits b)
        (rest := bTok (litBits c) ++ ((flattenNAE xs).map litBits).flatMap bTok)
        (by simp [List.append_assoc]) h16 h18
      have m3 := runs_pEmitFresh (fid := (4 : Fin 19)) (dst := 7) (tmp := 16)
        (by decide) (by decide) (by decide) true (s := endSt m2) h4 h16
      have m4 := runs_pEmitFresh (fid := (4 : Fin 19)) (dst := 7) (tmp := 16)
        (by decide) (by decide) (by decide) false (s := endSt m3) h4 h16
      have m5 := runs_pMoveTok (src := (6 : Fin 19)) (dst := 7) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := endSt m4) (bs := litBits c)
        (rest := ((flattenNAE xs).map litBits).flatMap bTok) (by simp) h16 h18
      have m6 := runs_pEmitFresh0 (7 : Fin 19) true (endSt m5)
      have m7 := runsLe_push (4 : Fin 19) (.bit true) (endSt m6)
      have m8 := runs_repPush (9 : Fin 19) (.bit false) 2 (endSt m7)
      have mseq := runsLe_seq_cons m1 (runsLe_seq_cons m2 (runsLe_seq_cons m3
        (runsLe_seq_cons m4 (runsLe_seq_cons m5 (runsLe_seq_cons m6
          (runsLe_seq_cons m7 (runsLe_seq_one m8)))))))
      have hrec := ih (k + 1) (cacc + 2) _ (endSt m8) (by simp at hkb ⊢; omega)
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) rfl
        (by simp [h4, List.replicate_succ]) rfl
        (by simp [h9, uBar_rep, ← uBar_add, Nat.add_comm]) h16 h18
      have htm : 1 + (6 * (litBits a).length + 7 + (6 * (litBits b).length + 7 +
          (7 * k + 5 + (7 * k + 5 + (6 * (litBits c).length + 7 + (3 + (1 + (2 + 0)))))))) +
          (xs.length * (50 * L + 80) + 1) ≤ (xs.length + 1) * (50 * L + 80) + 1 := by
        simp only [litBits, List.length_cons, Nat.add_one_mul] at hkb ⊢; linarith
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 6 _ (by simp [h6, flattenNAE, bTok]) mseq hrec) htm)
      rw [show k + 1 + xs.length = k + (xs.length + 1) by omega,
          show cacc + 2 + 2 * xs.length = cacc + 2 * (xs.length + 1) by omega]
      funext j; fin_cases j <;>
        simp [h7, update, toNAE, flattenNAE, encLit, List.append_assoc]
  have r2 := go cs fid 0 [] (endSt r1) (by omega) hvl rfl rfl rfl rfl rfl rfl
  simp only [Nat.zero_add, List.append_nil] at r2
  have hnae_len : (toNAE cs fid).length = 2 * cs.length := by
    clear * -; induction cs generalizing fid with
    | nil => rfl
    | cons c cs ih => rcases c with ⟨a, b, d⟩; simp [toNAE, ih]; omega
  have r3 := runs_pClear (4 : Fin 19) (endSt r2)
  have r4 := runs_pRevToks (src := (7 : Fin 19)) (dst := 8) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (s := endSt r3) (tss := (flattenNAE (toNAE cs fid)).reverse.map litBits) rfl rfl rfl
  rw [← List.map_reverse, List.reverse_reverse] at r4
  have hnae_flat : (((flattenNAE (toNAE cs fid)).map litBits).flatMap bTok).length ≤
      6 * cs.length * (2 * L + 4) := by
    have : ∀ (xs : List Clause3) (k : ℕ), k + xs.length ≤ 2 * L + 1 →
        (∀ c ∈ xs, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) →
        (((flattenNAE (toNAE xs k)).map litBits).flatMap bTok).length ≤
          6 * xs.length * (2 * L + 4) := by
      intro xs; induction xs with
      | nil => simp [toNAE, flattenNAE]
      | cons c xs ih =>
        intro k hk hv; rcases c with ⟨a, b, d⟩
        obtain ⟨la, lb, ld⟩ := hv (a, b, d) List.mem_cons_self
        have ih' := ih (k + 1) (by simp at hk; omega) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
        simp only [toNAE, flattenNAE, List.flatMap_cons, List.map_append, List.flatMap_append,
          List.map_cons, List.map_nil, List.flatMap_nil, List.length_append, List.length_nil,
          bTok_len, litBits, freshVar, List.length_cons, List.length_replicate] at ih' hk ⊢
        linarith
    exact this cs fid (by omega) hvl
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq_cons r1 (runsLe_seq_cons r2 (runsLe_seq_cons r3 (runsLe_seq_one r4)))) ?_)
  · funext j; by_cases j8 : j = 8
    · subst j8; simp [endSt, s0, mkS]
    · by_cases j9 : j = 9
      · subst j9; simp [endSt, s0, mkS, hnae_len]
      · by_cases j7 : j = 7
        · subst j7; simp [endSt, s0, mkS]
        · by_cases j6 : j = 6
          · subst j6; simp [endSt, s0, mkS]
          · by_cases j4 : j = 4
            · subst j4; simp [endSt, s0, mkS]
            · rw [update_of_ne j8, update_of_ne j7]; dsimp only [endSt]
              simp only [update_of_ne j4, update_of_ne j9,
                update_of_ne j7, update_of_ne j6]
              dsimp only [s0, mkS]; rw [if_neg j4, if_neg j7, if_neg j8, if_neg j9]
  · have h3_4 : (endSt r2 4).length = fid + cs.length := by simp
    have h4_7 : (endSt r3 7).length ≤ 6 * cs.length * (2 * L + 4) := by
      simpa [List.map_reverse, flat_bTok_rev] using hnae_flat
    have htm : ∀ x1 x2 x3 : ℕ, x1 ≤ 3 * L * (L + 3) → x2 = fid + cs.length →
        x3 ≤ 6 * cs.length * (2 * L + 4) →
        8 * x1 + 1 + (cs.length * (50 * L + 80) + 1 + (2 * x2 + 1 + (8 * x3 + 1 + 0))) ≤
          500 * (L + 1) * (L + 1) := by
      clear * - hcs hfid; intros; nlinarith
    exact htm _ _ _ hs0_7 h3_4 h4_7
private lemma runs_pDrop12 (L : ℕ) :
    ∀ (k : ℕ) (xs : List Lit) (st : Fin 19 → List Γ'),
      k ≤ xs.length → (∀ l ∈ xs, (litBits l).length ≤ 2 * L + 3) →
      st 15 = uBar k → st 12 = (xs.map litBits).flatMap bTok → st 16 = [] → st 18 = [] →
      RunsLe (.whileNE 15 (.seq (pPop1 15) (pDropTok 12 16 18))) st
        (update (update st 15 []) 12 (((xs.drop k).map litBits).flatMap bTok))
        (k * (10 * L + 24) + 1) := by
  intro k; induction k with
  | zero =>
    intro xs st _ _ h15 h12 _ _
    refine runsLe_eq rfl ?_ (runsLe_while_nil 15 _ st h15)
    funext j; by_cases a : j = 12 <;> by_cases b : j = 15 <;> simp_all [update, uBar]
  | succ k ih =>
    intro xs st hk hv h15 h12 h16 h18
    cases xs with
    | nil => simp at hk
    | cons l xs =>
      have hl := hv l List.mem_cons_self
      have p1 := runs_pPop1 (15 : Fin 19) st; rw [h15, uBar_succ, List.tail_cons] at p1
      have p2 := runs_pDropTok (src := (12 : Fin 19)) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide)
        (s := update st 15 (uBar k)) (bs := litBits l)
        (rest := (xs.map litBits).flatMap bTok)
        (by simpa [List.flatMap_cons] using h12) h16 h18
      have hrec := ih xs (endSt p2) (by simp at hk; omega)
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) rfl rfl h16 h18
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 15 _ (by simp [h15, uBar_succ]) (runsLe_seq p1 p2) hrec)
        (by rw [Nat.add_one_mul]; linarith))
      funext j; dsimp only [endSt]
      by_cases a : j = 12 <;> by_cases b : j = 15 <;> simp_all [update]
private lemma runs_pFindNextScan (occs : List Lit) (C L : ℕ) (vt : VTag)
    (hM : occs.length = 3 * C) (hCL : C ≤ 2 * L)
    (hlt_lb : ∀ l ∈ occs, (litBits l).length ≤ 2 * L + 3)
    (hvt_l : (vBits vt).length ≤ 2 * L + 2) :
    ∀ (rem : ℕ) (cur : ℕ) (res : Option ℕ) (xs : List Lit) (su : Fin 19 → List Γ'),
        (hrem : rem ≤ 3 * C) → (hrx : rem ≤ xs.length) → (hcur : cur < 3 * C) →
        (∀ s (hs : s < rem), xs[s]'(lt_of_lt_of_le hs hrx) =
          occs[(cur + 1 + s) % (3 * C)]'(by rw [hM]; exact Nat.mod_lt _ (by omega))) →
        su 7 = uBar rem → su 6 = uBar cur → su 9 = uBar C →
        su 12 = (xs.map litBits).flatMap bTok →
        su 14 = (vBits vt).map .bit →
        su 5 = (if res.isSome then [.bit true] else []) →
        su 4 = (match res with | none => [] | some j => uBar j) →
        su 15 = [] → su 16 = [] → su 17 = [] → su 18 = [] →
        let res' : Option ℕ := match res with
          | some j => some j
          | none => ((List.range rem).map (fun s => (cur + 1 + s) % (3 * C))).find?
              (fun j => (occs.getD j ((false, []), false)).1 == vt)
        ∃ cur' < 3 * C,
          RunsLe (.whileNE 7 (seqL [pPop1 7, .push 6 (.bit false),
            pCopyBar 6 16 17, pScaleBar 3 9 17 15 18, pEqBits 16 17 15,
            pIfNE 15 (.seq (pPop1 15) (pClear 6)) .skip,
            pReadTok 12 16 17 18, pPop1 16,
            pIfNE 5 (pClear 16)
              (seqL [pCopyBar 14 17 18, pEqBits 16 17 15,
                pIfNE 15 (seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16]) .skip])])) su
            (update (update (update (update
              (update su 7 []) 6 (uBar cur'))
              12 (((xs.drop rem).map litBits).flatMap bTok))
              5 (if res'.isSome then [.bit true] else []))
              4 (match res' with | none => [] | some j => uBar j))
            (rem * (220 * L + 120) + 1) := by
      intro rem; induction rem with
      | zero =>
        intro cur res xs su _ _ hcur _ h7 h6 _ h12 _ h5 h4 _ _ _ _
        refine ⟨cur, hcur, runsLe_eq rfl ?_ (runsLe_while_nil 7 _ su h7)⟩
        funext j
        by_cases j4 : j = 4; · subst j4; cases res <;> simpa using h4
        by_cases j5 : j = 5; · subst j5; cases res <;> simpa using h5
        by_cases j12 : j = 12; · subst j12; simpa [j4, j5] using h12
        by_cases j6 : j = 6; · subst j6; simpa [j4, j5, j12] using h6
        by_cases j7 : j = 7; · subst j7; simpa [j4, j5, j12, j6, uBar] using h7
        simp only [update_of_ne j4, update_of_ne j5, update_of_ne j12,
          update_of_ne j6, update_of_ne j7]
      | succ rem ih =>
        intro cur res xs su hrem hrx hcur hxs h7 h6 h9 h12 h14 h5 h4 h15 h16 h17 h18
        cases xs with
        | nil => simp at hrx
        | cons lx xs =>
          let nxt := (cur + 1) % (3 * C)
          have hnxt_lt : nxt < 3 * C := Nat.mod_lt _ (by omega)
          have hlx : lx = occs[nxt]'(hM.symm ▸ hnxt_lt) := by
            simpa [nxt, Nat.add_zero] using hxs 0 (Nat.zero_lt_succ _)
          have hlx_l : (litBits lx).length ≤ 2 * L + 3 :=
            hlx ▸ hlt_lb _ (List.getElem_mem _)
          have hlx_v : (vBits lx.1).length ≤ 2 * L + 2 := by
            simp only [litBits, vBits, List.length_cons] at hlx_l ⊢; omega
          have s1 := runs_pPop1 (7 : Fin 19) su; rw [h7, uBar_succ, List.tail_cons] at s1
          have s2 := runsLe_push (6 : Fin 19) (.bit false) (update su 7 (uBar rem))
          rw [show update su 7 (uBar rem) 6 = uBar cur from h6, ← uBar_succ] at s2
          have s3 := runs_pCopyBar (src := (6 : Fin 19)) (dst := 16) (tmp := 17)
            (by decide) (by decide) (by decide) (s := endSt s2)
            (bs := List.replicate (cur + 1) false) rfl h17
          rw [show endSt s2 16 = [] from h16, List.append_nil] at s3
          have s4 := runs_pScaleBar 3 (src := (9 : Fin 19)) (dst := 17) (cnt := 15) (tmp := 18)
            (by decide) (by decide) (by decide) (by decide) (s := endSt s3) h9 h15 h18
          rw [show endSt s3 17 = [] from h17, List.append_nil] at s4
          have s5 := runs_pEqBits (a := (16 : Fin 19)) (b := 17) (res := 15)
            (by decide) (by decide) (by decide) (s := endSt s4)
            (xs := List.replicate (cur + 1) false) (ys := List.replicate (3 * C) false) rfl rfl h15
          have hrep_eq : (List.replicate (cur + 1) false == List.replicate (3 * C) false) =
              decide (cur + 1 = 3 * C) := by
            by_cases he : cur + 1 = 3 * C
            · simp [he]
            · simp [he, beq_eq_false_iff_ne.mpr
                (fun (h : List.replicate (cur + 1) false = List.replicate (3 * C) false) =>
                  he (by simpa using congrArg List.length h))]
          rw [hrep_eq] at s5
          let sw := update (update su 7 (uBar rem)) 6 (uBar nxt)
          have s6 : RunsLe (pIfNE 15 (.seq (pPop1 15) (pClear 6)) .skip) (endSt s5) sw
              (2 * (cur + 1) + 4) := by
            by_cases he : cur + 1 = 3 * C
            · have hnxt0 : nxt = 0 := by simp [nxt, he]
              have sp := runs_pPop1 (15 : Fin 19) (endSt s5)
              have sc := runs_pClear (6 : Fin 19) (endSt sp)
              refine runsLe_eq rfl ?_ (runsLe_mono
                (runs_pIfNE_ne (pF := .skip) (by dsimp only [endSt]; simp [he]) (runsLe_seq sp sc))
                (by dsimp only [endSt]; simp [uBar_len]; omega))
              funext j; dsimp only [endSt]
              by_cases j6 : j = 6; · subst j6; simp [sw, hnxt0, uBar]
              by_cases j15 : j = 15; · subst j15; simp [sw, he, h15]
              by_cases j17 : j = 17; · subst j17; simp [sw, h17]
              by_cases j16 : j = 16; · subst j16; simp [sw, h16]
              by_cases j7 : j = 7; · subst j7; simp [sw]
              simp only [sw, update_of_ne j6, update_of_ne j15,
                update_of_ne j17, update_of_ne j16, update_of_ne j7]
            · have hnxt1 : nxt = cur + 1 := Nat.mod_eq_of_lt (by omega)
              refine runsLe_eq rfl ?_ (runsLe_mono
                (runs_pIfNE_nil (pT := .seq (pPop1 15) (pClear 6))
                  (by dsimp only [endSt]; simp [he]) (runsLe_skip (endSt s5))) (by omega))
              funext j; dsimp only [endSt]
              by_cases j15 : j = 15; · subst j15; simp [sw, he, h15]
              by_cases j17 : j = 17; · subst j17; simp [sw, h17]
              by_cases j16 : j = 16; · subst j16; simp [sw, h16]
              by_cases j6 : j = 6; · subst j6; simp [sw, hnxt1]
              by_cases j7 : j = 7; · subst j7; simp [sw]
              simp only [sw, update_of_ne j15, update_of_ne j17,
                update_of_ne j16, update_of_ne j6, update_of_ne j7]
          have s7 := runs_pReadTok (src := (12 : Fin 19)) (dst := 16) (tmp := 17) (fl := 18)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (s := sw) (bs := litBits lx) (rest := (xs.map litBits).flatMap bTok)
            (by simpa [sw, List.flatMap_cons] using h12) h16 h17 h18
          have s8 := runs_pPop1 (16 : Fin 19) (endSt s7)
          let res1 : Option ℕ := match res with
            | some j => some j
            | none => if lx.1 == vt then some nxt else none
          let sw2 := update (update (update sw
            12 ((xs.map litBits).flatMap bTok))
            5 (if res1.isSome then [.bit true] else []))
            4 (match res1 with | none => [] | some j => uBar j)
          have s9 : RunsLe (pIfNE 5 (pClear 16)
              (seqL [pCopyBar 14 17 18, pEqBits 16 17 15,
                pIfNE 15 (seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16]) .skip])) (endSt s8)
              sw2 (32 * L + 21 * C + 55) := by
            cases res with
            | some j =>
              refine runsLe_eq rfl ?_ (runsLe_mono
                (runs_pIfNE_ne
                  (pF := seqL [pCopyBar 14 17 18, pEqBits 16 17 15,
                    pIfNE 15 (seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16]) .skip])
                  (by dsimp only [endSt]; simp [sw, h5]) (runs_pClear 16 (endSt s8)))
                (by dsimp only [endSt]; simp [litBits, vBits] at hlx_v ⊢; omega))
              funext i; dsimp only [endSt]
              by_cases i16 : i = 16; · subst i16; simp [sw, sw2, h16]
              by_cases i4 : i = 4; · subst i4; simp [sw, sw2, res1, h4]
              by_cases i5 : i = 5; · subst i5; simp [sw, sw2, res1, h5]
              by_cases i12 : i = 12; · subst i12; simp [sw2]
              simp only [sw2, update_of_ne i16, update_of_ne i4,
                update_of_ne i5, update_of_ne i12]
            | none =>
              have q1 := runs_pCopyBar (src := (14 : Fin 19)) (dst := 17) (tmp := 18)
                (by decide) (by decide) (by decide) (s := endSt s8) (bs := vBits vt) h14 h18
              rw [show endSt s8 17 = [] from h17, List.append_nil] at q1
              have q2 := runs_pEqBits (a := (16 : Fin 19)) (b := 17) (res := 15)
                (by decide) (by decide) (by decide) (s := endSt q1) (xs := vBits lx.1) (ys := vBits vt)
                (by dsimp only [endSt]; simp [litBits, vBits]) rfl h15
              rw [vBits_inj] at q2
              have q3 : RunsLe (pIfNE 15 (seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16])
                  .skip) (endSt q2) sw2 (7 * nxt + 7) := by
                by_cases hmv : (lx.1 == vt) = true
                · have w1 := runs_pPop1 (15 : Fin 19) (endSt q2)
                  have w2 := runsLe_push (5 : Fin 19) (.bit true) (endSt w1)
                  have w3 := runs_pCopyBar (src := (6 : Fin 19)) (dst := 4) (tmp := 16)
                    (by decide) (by decide) (by decide) (s := endSt w2)
                    (bs := List.replicate nxt false) rfl rfl
                  refine runsLe_eq rfl ?_ (runsLe_mono
                    (runs_pIfNE_ne (pF := .skip) (by dsimp only [endSt]; simp [hmv])
                      (runsLe_seq_cons w1 (runsLe_seq_cons w2 (runsLe_seq_one w3))))
                    (by simp; omega))
                  funext i; dsimp only [endSt]
                  by_cases i4 : i = 4; · subst i4; simp [sw, sw2, res1, hmv, h4, uBar]
                  by_cases i5 : i = 5; · subst i5; simp [sw, sw2, res1, hmv, h5]
                  by_cases i15 : i = 15; · subst i15; simp [sw, sw2, hmv, h15]
                  by_cases i17 : i = 17; · subst i17; simp [sw, sw2, h17]
                  by_cases i16 : i = 16; · subst i16; simp [sw, sw2, h16]
                  by_cases i12 : i = 12; · subst i12; simp [sw2]
                  simp only [sw2, update_of_ne i4, update_of_ne i5,
                    update_of_ne i15, update_of_ne i17,
                    update_of_ne i16, update_of_ne i12]
                · have hmf : (lx.1 == vt) = false := Bool.eq_false_iff.mpr hmv
                  refine runsLe_eq rfl ?_
                    (runsLe_mono (runs_pIfNE_nil
                      (pT := seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16])
                      (by dsimp only [endSt]; simp [hmf]) (runsLe_skip (endSt q2))) (by omega))
                  funext i; dsimp only [endSt]
                  by_cases i15 : i = 15; · subst i15; simp [sw, sw2, hmf, h15]
                  by_cases i17 : i = 17; · subst i17; simp [sw, sw2, h17]
                  by_cases i16 : i = 16; · subst i16; simp [sw, sw2, h16]
                  by_cases i4 : i = 4; · subst i4; simp [sw, sw2, res1, hmf, h4]
                  by_cases i5 : i = 5; · subst i5; simp [sw, sw2, res1, hmf, h5]
                  by_cases i12 : i = 12; · subst i12; simp [sw2]
                  simp only [sw2, update_of_ne i15, update_of_ne i17,
                    update_of_ne i16, update_of_ne i4,
                    update_of_ne i5, update_of_ne i12]
              refine runsLe_mono
                (runs_pIfNE_nil (pT := pClear 16) (by dsimp only [endSt]; simp [sw, h5])
                  (runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_one q3))))
                (by clear * - hlx_v hvt_l hnxt_lt; omega)
          have sseq := runsLe_seq_cons s1 (runsLe_seq_cons s2 (runsLe_seq_cons s3
            (runsLe_seq_cons s4 (runsLe_seq_cons s5 (runsLe_seq_cons s6
              (runsLe_seq_cons s7 (runsLe_seq_cons s8 (runsLe_seq_one s9))))))))
          have hmod_step : ∀ s, (nxt + 1 + s) % (3 * C) = (cur + 1 + (s + 1)) % (3 * C) := fun s => by
            dsimp only [nxt]
            rw [Nat.add_assoc ((cur + 1) % (3 * C)), Nat.mod_add_mod,
                show cur + 1 + (1 + s) = cur + 1 + (s + 1) by omega]
          obtain ⟨cur', hcur', hrec⟩ := ih nxt res1 xs sw2 (by omega) (by simp at hrx; omega)
            hnxt_lt (fun s hs => by
              have hxs1 := hxs (s + 1) (by omega)
              simp only [List.getElem_cons_succ, ← hmod_step] at hxs1; exact hxs1)
            rfl rfl h9 rfl h14 rfl rfl h15 h16 h17 h18
          have hres_eq : (match res1 with
              | some j => some j
              | none => ((List.range rem).map (fun s => (nxt + 1 + s) % (3 * C))).find?
                  (fun j => (occs.getD j ((false, []), false)).1 == vt)) =
              (match res with
              | some j => some j
              | none => ((List.range (rem + 1)).map (fun s => (cur + 1 + s) % (3 * C))).find?
                  (fun j => (occs.getD j ((false, []), false)).1 == vt)) := by
            cases res with
            | some j => rfl
            | none =>
              conv_rhs => rw [List.range_eq_range', List.range'_succ, List.map_cons, List.find?_cons]
              have h0m : (occs.getD ((cur + 1 + 0) % (3 * C)) ((false, []), false)).1 = lx.1 := by
                rw [hlx, Nat.add_zero, List.getD_eq_getElem _ _ (by omega)]
              have htl_map : List.map (fun s => (cur + 1 + s) % (3 * C))
                  (List.map (· + 1) (List.range rem)) =
                  List.map (fun s => (nxt + 1 + s) % (3 * C)) (List.range rem) := by
                rw [List.map_map]; refine List.map_congr_left fun s _ => (hmod_step s).symm
              dsimp only [res1]; rw [h0m, range1_eq_map, htl_map]
              cases (lx.1 == vt) <;> rfl
          have hstep_b : 1 + (1 + (1 + (7 * (cur + 1) + 2 + ((3 + 9) * C + 3 +
              (6 * (cur + 1) + 2 * (3 * C) + 9 + (2 * (cur + 1) + 4 +
                (6 * (litBits lx).length + 6 + (1 + (32 * L + 21 * C + 55 + 0))))))))) ≤
              220 * L + 120 := by clear * - hCL hcur hlx_l; omega
          refine ⟨cur', hcur', runsLe_eq rfl ?_ (runsLe_mono
            (runsLe_while_cons 7 _ (by simp [h7, uBar_succ]) sseq hrec)
            (by rw [Nat.add_one_mul]; simp only [List.length_replicate]
                clear * - hstep_b; linarith))⟩
          funext i
          by_cases i4 : i = 4
          · subst i4; simp only [update_self]
            refine Eq.trans (congrArg (fun r : Option ℕ => match r with | none => [] | some j => uBar j) hres_eq) ?_
            cases res <;> rfl
          by_cases i5 : i = 5
          · subst i5
            simp only [update_of_ne (by decide : (5 : Fin 19) ≠ 4), update_self]
            refine Eq.trans (congrArg (fun r : Option ℕ => if r.isSome then [Γ'.bit true] else []) hres_eq) ?_
            cases res <;> rfl
          by_cases i12 : i = 12; · subst i12; simp
          by_cases i6 : i = 6; · subst i6; simp
          by_cases i7 : i = 7; · subst i7; simp
          simp only [sw, sw2, update_of_ne i4, update_of_ne i5,
            update_of_ne i12, update_of_ne i6, update_of_ne i7]
private def pFindNext : Prog (Fin 19) := seqL [
    pCopyToks (8 : Fin 19) 12 16 17 18, pCopyToks 8 12 16 17 18,
    pCopyBar 3 15 16, .whileNE 15 (.seq (pPop1 15) (pDropTok 12 16 18)),
    pReadTok 12 14 16 18, pPop1 14,
    pCopyBar 3 6 16, pScaleBar 3 9 7 16 17,
    .whileNE 7 (seqL [pPop1 7, .push 6 (.bit false),
      pCopyBar 6 16 17, pScaleBar 3 9 17 15 18, pEqBits 16 17 15,
      pIfNE 15 (.seq (pPop1 15) (pClear 6)) .skip,
      pReadTok 12 16 17 18, pPop1 16,
      pIfNE 5 (pClear 16)
        (seqL [pCopyBar 14 17 18, pEqBits 16 17 15,
          pIfNE 15 (seqL [pPop1 15, .push 5 (.bit true), pCopyBar 6 4 16]) .skip])]),
    pClear 12, pClear 14, pClear 6, pClear 5]
private lemma runs_pFindNext (occs : List Lit) (C L : ℕ)
    (hC1 : 1 ≤ C) (hCL : C ≤ 2 * L) (hM : occs.length = 3 * C)
    (hvl : ∀ l ∈ occs, l.1.2.length ≤ 2 * L + 1)
    (hlt_lb : ∀ l ∈ occs, (litBits l).length ≤ 2 * L + 3)
    (hocc_flat : ((occs.map litBits).flatMap bTok).length ≤ 3 * C * (2 * L + 4)) :
    ∀ (t : ℕ) (st : Fin 19 → List Γ'),
      t < 3 * C →
      st 3 = uBar t → st 8 = (occs.map litBits).flatMap bTok → st 9 = uBar C →
      (∀ k : Fin 19, k ≠ 2 → k ≠ 3 → k ≠ 8 → k ≠ 9 → k ≠ 13 → st k = []) →
      RunsLe pFindNext st (update st 4 (uBar (nextOcc occs t)))
        (2500 * (L + 1) * (L + 1)) := by
    intro t st ht h3 h8 h9 hr
    have hdrop12 := runs_pDrop12 L
    have hdec_14 : st 14 = [] := hr 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hdec_16 : st 16 = [] := hr 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hdec_17 : st 17 = [] := hr 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hdec_18 : st 18 = [] := hr 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcp812 : ∀ (u : Fin 19 → List Γ'),
        u 8 = (occs.map litBits).flatMap bTok → u 16 = [] → u 17 = [] → u 18 = [] →
        RunsLe (pCopyToks 8 12 16 17 18) u
          (update u 12 ((occs.map litBits).flatMap bTok ++ u 12))
          (24 * ((occs.map litBits).flatMap bTok).length + 2) := by
      clear * -; intro u u8 u16 u17 u18
      have h := runs_pCopyToks (src := (8 : Fin 19)) (dst := 12) (buf := 16) (tmp := 17) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (s := u) (tss := occs.map litBits) u8 u16 u17 u18
      rwa [u8] at h
    have f1 := runsLe_eq rfl
      (by rw [hr 12 (by decide) (by decide) (by decide) (by decide) (by decide), List.append_nil])
      (hcp812 st h8 hdec_16 hdec_17 hdec_18)
    have f2 := runsLe_eq rfl
      (s2' := update st 12 (((occs ++ occs).map litBits).flatMap bTok))
      (by simp [update_idem, List.flatMap_append])
      (hcp812 (update st 12 ((occs.map litBits).flatMap bTok)) h8 hdec_16 hdec_17 hdec_18)
    have f3 := runs_pCopyBar (src := (3 : Fin 19)) (dst := 15) (tmp := 16)
      (by decide) (by decide) (by decide) (bs := List.replicate t false)
      (s := update st 12 (((occs ++ occs).map litBits).flatMap bTok)) h3 hdec_16
    have hf3_15 : update st 12 (((occs ++ occs).map litBits).flatMap bTok) 15 = [] :=
      hr 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hf3_15, List.append_nil] at f3
    have hlt2 : ∀ l ∈ occs ++ occs, (litBits l).length ≤ 2 * L + 3 := by
      intro l hl; rcases List.mem_append.mp hl with h | h <;> exact hlt_lb l h
    have ht2 : t ≤ (occs ++ occs).length := by rw [List.length_append, hM]; omega
    have f4 := hdrop12 t (occs ++ occs)
      (update (update st 12 (((occs ++ occs).map litBits).flatMap bTok))
        15 (uBar t)) ht2 hlt2 rfl rfl hdec_16 hdec_18
    have hdt : (occs ++ occs).drop t = occs[t]'(by omega) :: (occs ++ occs).drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hM]; omega),
          List.getElem_append_left (by omega)]
    have f5 := runs_pReadTok (src := (12 : Fin 19)) (dst := 14) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := endSt f4) (bs := litBits (occs[t]'(by omega)))
      (rest := (((occs ++ occs).drop (t + 1)).map litBits).flatMap bTok)
      (by dsimp only [endSt]; simp only [update_self, hdt, List.map_cons, List.flatMap_cons])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_14)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_16)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_18)
    have f6 := runs_pPop1 (14 : Fin 19) (endSt f5)
    let vt := (occs[t]'(by omega)).1
    have hvt_l : (vBits vt).length ≤ 2 * L + 2 := by
      have := hvl (occs[t]'(by omega)) (List.getElem_mem _); simp [vBits, vt]; omega
    have f7 := runs_pCopyBar (src := (3 : Fin 19)) (dst := 6) (tmp := 16)
      (by decide) (by decide) (by decide) (s := endSt f6) (bs := List.replicate t false)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact h3)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_16)
    rw [show endSt f6 6 = [] from
      hr 6 (by decide) (by decide) (by decide) (by decide) (by decide), List.append_nil] at f7
    have f8 := runs_pScaleBar 3 (src := (9 : Fin 19)) (dst := 7) (cnt := 16) (tmp := 17)
      (by decide) (by decide) (by decide) (by decide) (s := endSt f7)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact h9)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_16)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_17)
    rw [show endSt f7 7 = [] from
      hr 7 (by decide) (by decide) (by decide) (by decide) (by decide), List.append_nil] at f8
    have hscan := runs_pFindNextScan occs C L vt hM hCL hlt_lb hvt_l
    have hxs_get : ∀ s (hs : s < 3 * C),
        ((occs ++ occs).drop (t + 1))[s]'(by simp [hM]; omega) =
          occs[(t + 1 + s) % (3 * C)]'(by rw [hM]; exact Nat.mod_lt _ (by omega)) := by
      intro s hs; rw [List.getElem_drop]
      by_cases hlt : t + 1 + s < 3 * C
      · rw [List.getElem_append_left (by omega)]
        simp only [Nat.mod_eq_of_lt hlt]
      · have hsub : (t + 1 + s) % (3 * C) = t + 1 + s - 3 * C := by
          conv_lhs => rw [show t + 1 + s = (t + 1 + s - 3 * C) + 3 * C by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [List.getElem_append_right (by omega)]
        simp only [hM, hsub]
    obtain ⟨cur', hcur', f9⟩ := hscan (3 * C) t none ((occs ++ occs).drop (t + 1)) (endSt f8)
      le_rfl (by simp [hM]; omega) ht hxs_get rfl rfl
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact h9)
      rfl
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self, litBits, vBits, vt, List.map_cons, List.tail_cons])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          exact hr 5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          exact hr 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      rfl
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_16)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_17)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]; exact hdec_18)
    have hvt_eq : (occs.getD t ((false, []), false)).1 = vt := by
      rw [List.getD_eq_getElem _ _ (by omega : t < occs.length)]
    have hres_some : (((List.range (3 * C)).map (fun s => (t + 1 + s) % (3 * C))).find?
        (fun j => (occs.getD j ((false, []), false)).1 == vt)) = some (nextOcc occs t) := by
      have hex : ∃ j ∈ (List.range (3 * C)).map (fun s => (t + 1 + s) % (3 * C)),
          ((occs.getD j ((false, []), false)).1 == vt) = true := by
        refine ⟨t, List.mem_map.mpr ⟨3 * C - 1, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · rw [show t + 1 + (3 * C - 1) = t + 3 * C by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt ht]
        · rw [hvt_eq]; exact beq_self_eq_true _
      unfold nextOcc; dsimp only; rw [hM, hvt_eq]
      rcases hf : List.find? (fun j => (occs.getD j ((false, []), false)).1 == vt)
          (List.map (fun s => (t + 1 + s) % (3 * C)) (List.range (3 * C))) with _ | j
      · rcases hex with ⟨x, hx1, hx2⟩
        have hfx := List.find?_eq_none.mp hf x hx1
        simp only [Bool.not_eq_true] at hfx; rw [hx2] at hfx; cases hfx
      · rfl
    simp only [hres_some, Option.isSome_some, ↓reduceIte] at f9
    have f10 := runs_pClear (12 : Fin 19) (endSt f9)
    have f11 := runs_pClear (14 : Fin 19) (endSt f10)
    have f12 := runs_pClear (6 : Fin 19) (endSt f11)
    have f13 := runs_pClear (5 : Fin 19) (endSt f12)
    have hrem12 : ((((occs ++ occs).drop (t + 1) |>.drop (3 * C)).map litBits).flatMap bTok).length ≤
        2 * (3 * C * (2 * L + 4)) := by
      have hdl : ∀ (xs : List Lit) (d : ℕ),
          (((xs.drop d).map litBits).flatMap bTok).length ≤ ((xs.map litBits).flatMap bTok).length := by
        intro xs d; conv_rhs => rw [← List.take_append_drop d xs]
        rw [List.map_append, List.flatMap_append, List.length_append]
        exact Nat.le_add_left _ _
      refine le_trans (hdl _ _) (le_trans (hdl _ _) ?_)
      rw [List.map_append, List.flatMap_append, List.length_append]
      clear * - hocc_flat; omega
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons f1 (runsLe_seq_cons f2 (runsLe_seq_cons f3 (runsLe_seq_cons f4
        (runsLe_seq_cons f5 (runsLe_seq_cons f6 (runsLe_seq_cons f7 (runsLe_seq_cons f8
          (runsLe_seq_cons f9 (runsLe_seq_cons f10 (runsLe_seq_cons f11
            (runsLe_seq_cons f12 (runsLe_seq_one f13))))))))))))) ?_)
    · funext j; dsimp only [endSt]
      by_cases j4 : j = 4; · subst j4; simp
      by_cases j5 : j = 5
      · subst j5; simp [hr 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
      by_cases j6 : j = 6
      · subst j6; simp [hr 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
      by_cases j7 : j = 7
      · subst j7; simp [hr 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
      by_cases j12 : j = 12
      · subst j12; simp [hr 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
      by_cases j14 : j = 14
      · subst j14; simp [hdec_14]
      by_cases j15 : j = 15
      · subst j15; simp [hr 15 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [update_of_ne j4, update_of_ne j5, update_of_ne j6,
        update_of_ne j7, update_of_ne j12, update_of_ne j14,
        update_of_ne j15]
    · have hlbt : (litBits (occs[t]'(by omega))).length ≤ 2 * L + 3 :=
        hlt_lb _ (List.getElem_mem _)
      have hf9_12 : (endSt f9 12).length ≤ 2 * (3 * C * (2 * L + 4)) := by
        dsimp only [endSt]; simpa only [ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, update_self] using hrem12
      have hf10_14 : (endSt f10 14).length ≤ 2 * L + 2 := by
        dsimp only [endSt]
        simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
          update_self, List.length_tail, List.length_map]; omega
      have hf11_6 : (endSt f11 6).length = cur' := by dsimp only [endSt]; simp [uBar_len]
      have hf12_5 : (endSt f12 5).length = 1 := rfl
      have htm_fn : ∀ (l8 lb l12 l14 l6 l5 : ℕ),
          l8 ≤ 3 * C * (2 * L + 4) → lb ≤ 2 * L + 3 →
          l12 ≤ 2 * (3 * C * (2 * L + 4)) → l14 ≤ 2 * L + 2 → l6 < 3 * C → l5 = 1 →
          24 * l8 + 2 + (24 * l8 + 2 + (7 * t + 2 + (t * (10 * L + 24) + 1 +
            (6 * lb + 6 + (1 + (7 * t + 2 + ((3 + 9) * C + 3 +
              (3 * C * (220 * L + 120) + 1 + (2 * l12 + 1 + (2 * l14 + 1 +
                (2 * l6 + 1 + (2 * l5 + 1 + 0)))))))))))) ≤
            2500 * (L + 1) * (L + 1) := by
        clear * - hCL ht; intros; nlinarith [sq_nonneg L]
      simp only [List.length_replicate]
      exact htm_fn _ _ _ _ _ _ hocc_flat hlbt hf9_12 hf10_14 (hf11_6.symm ▸ hcur') hf12_5
private lemma runs_pEmitLitV (occs : List Lit) (C L : ℕ)
    (hCL : C ≤ 2 * L) (hM : occs.length = 3 * C)
    (hlt_lb : ∀ l ∈ occs, (litBits l).length ≤ 2 * L + 3)
    (hocc_flat : ((occs.map litBits).flatMap bTok).length ≤ 3 * C * (2 * L + 4)) :
    ∀ (k : ℕ) (st : Fin 19 → List Γ'),
      k < 3 * C →
      st 3 = uBar k → st 8 = (occs.map litBits).flatMap bTok →
      st 12 = [] → st 15 = [] → st 16 = [] → st 17 = [] → st 18 = [] →
      RunsLe pEmitLitV st (update st 13 (uTok (litVert occs k) ++ st 13))
        (600 * (L + 1) * (L + 1)) := by
    intro k st hk h3 h8 h12 h15 h16 h17 h18
    have hdrop12 := runs_pDrop12 L
    have a1 := runs_pCopyToks (src := (8 : Fin 19)) (dst := 12) (buf := 16) (tmp := 17) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h8 h16 h17 h18
    rw [h12, List.append_nil] at a1
    have a2 := runs_pCopyBar (src := (3 : Fin 19)) (dst := 15) (tmp := 16)
      (by decide) (by decide) (by decide) (bs := List.replicate k false)
      (s := update st 12 ((occs.map litBits).flatMap bTok)) h3 h16
    rw [show update st 12 _ 15 = [] from h15, List.append_nil] at a2
    have a3 := hdrop12 k occs (endSt a2) (by omega) hlt_lb rfl rfl h16 h18
    have hk_lt : k < occs.length := by omega
    have hdk : occs.drop k = occs[k] :: occs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    let sm := update (update (update (update st
      12 ((occs.map litBits).flatMap bTok)) 15 (uBar k)) 15 [])
      12 (((occs.drop k).map litBits).flatMap bTok)
    have hhd : sm 12 = .bit occs[k].2 ::
        ((occs[k].1.1 :: occs[k].1.2).map .bit ++ [.comma] ++
          (((occs.drop (k + 1)).map litBits).flatMap bTok)) := by
      simp only [sm, update_self]; rw [hdk, List.map_cons, List.flatMap_cons]
      simp [bTok, litBits, List.append_assoc]
    let tail12 := (occs[k].1.1 :: occs[k].1.2).map .bit ++ [.comma] ++
      (((occs.drop (k + 1)).map litBits).flatMap bTok)
    have a4 : RunsLe (.popCases 12 .skip .skip (pEmitUTok2 3 13 16 true)
        (pEmitUTok2 3 13 16 false) .skip .skip .skip) sm
        (update (update sm 12 tail12)
          13 (uTok (litVert occs k) ++ st 13)) (14 * k + 7) := by
      refine runsLe_pop 12 _ _ _ _ _ _ _ ?_
      rw [hhd]; simp only [List.head?_cons, List.tail_cons]
      have hlv : litVert occs k = 2 * k + if (!occs[k].2) then 1 else 0 := by
        simp only [litVert, List.getD_eq_getElem _ _ hk_lt]; cases occs[k].2 <;> rfl
      rw [hlv]
      cases hb : occs[k].2 <;>
        exact runs_pEmitUTok2 (by decide) (by decide) (by decide) _ h3 h16
    have a5 := runs_pClear (12 : Fin 19)
      (update (update sm 12 tail12) 13 (uTok (litVert occs k) ++ st 13))
    have htl_len : tail12.length ≤ ((occs.map litBits).flatMap bTok).length := by
      have : ((occs.map litBits).flatMap bTok).length =
          (((occs.take k).map litBits).flatMap bTok).length + (1 + tail12.length) := by
        conv_lhs => rw [← List.take_append_drop k occs, hdk]
        simp only [List.map_append, List.flatMap_append, List.map_cons, List.flatMap_cons,
          List.length_append, bTok, litBits, tail12, List.length_cons]; omega
      omega
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3
        (runsLe_seq_cons a4 (runsLe_seq_one a5)))))
      (by simp only [h8, List.length_replicate, update_self,
            update_of_ne (by decide : (12 : Fin 19) ≠ 13)]; nlinarith))
    funext j; by_cases j13 : j = 13
    · subst j13; simp [sm]
    · by_cases j12 : j = 12
      · subst j12; simp [h12]
      · by_cases j15 : j = 15
        · subst j15; simp [sm, h15]
        · simp only [sm, update_of_ne j13, update_of_ne j12,
            update_of_ne j15]
private lemma runs_pPhase3 (nae : List Clause3) (L : ℕ)
    (hC1 : 1 ≤ nae.length) (hCL : nae.length ≤ 2 * L)
    (hvl : ∀ l ∈ flattenNAE nae, l.1.2.length ≤ 2 * L + 1) :
    RunsLe pPhase3
      (mkS [(8, ((flattenNAE nae).map litBits).flatMap bTok), (9, uBar nae.length)])
      (mkS [(9, uBar nae.length),
            (10, ((buildEdges nae).flatMap fun e => [e.1, e.2]).flatMap uTok)])
      (50000 * (L + 1) ^ 3) := by
  set C := nae.length
  set occs := flattenNAE nae
  have hM : occs.length = 3 * C := flattenNAE_length nae
  have hlt_lb : ∀ l ∈ occs, (litBits l).length ≤ 2 * L + 3 := fun l hl => by
    have := hvl l hl; simp [litBits]; omega
  have hocc_flat : ((occs.map litBits).flatMap bTok).length ≤ 3 * C * (2 * L + 4) := by
    have : ∀ xs : List Lit, (∀ l ∈ xs, (litBits l).length ≤ 2 * L + 3) →
        ((xs.map litBits).flatMap bTok).length ≤ xs.length * (2 * L + 4) := by
      intro xs; induction xs with
      | nil => simp
      | cons l xs ih =>
        intro h; have hl := h l List.mem_cons_self
        have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.flatMap_cons, List.length_append, bTok_len,
          List.length_cons, Nat.add_one_mul]; linarith
    simpa [hM] using this occs hlt_lb
  have hdrop12 := runs_pDrop12 L
  have hlitV := runs_pEmitLitV occs C L hCL hM hlt_lb hocc_flat
  let findNext := pFindNext
  have hfindNext := runs_pFindNext occs C L hC1 hCL hM hvl hlt_lb hocc_flat
  let s0 := mkS [(8, (occs.map litBits).flatMap bTok), (9, uBar C)]
  have c0 := runs_pScaleBar 3 (src := (9 : Fin 19)) (dst := 2) (cnt := 16) (tmp := 17)
    (by decide) (by decide) (by decide) (by decide) (s := s0) rfl rfl rfl
  rw [show s0 2 = [] from rfl, List.append_nil] at c0
  let cycList (k t : ℕ) : List ℕ :=
    ((List.range k).map (t + ·)).flatMap fun i => [2 * i, 2 * i + 1, 2 * i + 1, 2 * nextOcc occs i]
  have hcyc : ∀ (rem t : ℕ) (acc : List Γ') (st : Fin 19 → List Γ'),
      t + rem = 3 * C →
      st 2 = uBar rem → st 3 = uBar t → st 8 = (occs.map litBits).flatMap bTok →
      st 9 = uBar C → st 13 = acc →
      (∀ k : Fin 19, k ≠ 2 → k ≠ 3 → k ≠ 8 → k ≠ 9 → k ≠ 13 → st k = []) →
      RunsLe (.whileNE 2 (seqL [pPop1 2, pEmitUTok2 3 13 16 false,
        pEmitUTok2 3 13 16 true, pEmitUTok2 3 13 16 true, findNext,
        pEmitUTok2 4 13 16 false, pClear 4, .push 3 (.bit false)])) st
        (update (update (update st 2 []) 3 (uBar (3 * C)))
          13 (((cycList rem t).reverse).flatMap uTok ++ acc))
        (rem * (3000 * (L + 1) * (L + 1)) + 1) := by
    intro rem; induction rem with
    | zero =>
      intro t acc st htr h2 h3 _ _ h13 _
      have ht3 : t = 3 * C := by omega
      refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st h2)
      funext j
      by_cases j13 : j = 13; · subst j13; simpa [cycList] using h13
      by_cases j3 : j = 3; · subst j3; simpa [j13, ht3] using h3
      by_cases j2 : j = 2; · subst j2; simpa [j13, j3, uBar] using h2
      simp only [update_of_ne j13, update_of_ne j3, update_of_ne j2]
    | succ rem ih =>
      intro t acc st htr h2 h3 h8 h9 h13 hr
      have hr16 : st 16 = [] := hr 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      have w1 := runs_pPop1 (2 : Fin 19) st; rw [h2, uBar_succ, List.tail_cons] at w1
      have w2 := runs_pEmitUTok2 (src := (3 : Fin 19)) (dst := 13) (tmp := 16)
        (by decide) (by decide) (by decide) false (s := endSt w1) h3 hr16
      have w3 := runs_pEmitUTok2 (src := (3 : Fin 19)) (dst := 13) (tmp := 16)
        (by decide) (by decide) (by decide) true (s := endSt w2) h3 hr16
      have w4 := runs_pEmitUTok2 (src := (3 : Fin 19)) (dst := 13) (tmp := 16)
        (by decide) (by decide) (by decide) true (s := endSt w3) h3 hr16
      have w5 := hfindNext t (endSt w4) (by omega) h3 h8 h9
        (fun k a b c d e => by dsimp only [endSt]; simp [a, e, hr k a b c d e])
      have w6 := runs_pEmitUTok2 (src := (4 : Fin 19)) (dst := 13) (tmp := 16)
        (by decide) (by decide) (by decide) false (s := endSt w5) rfl hr16
      have w7 := runs_pClear (4 : Fin 19) (endSt w6)
      have w8 := runsLe_push (3 : Fin 19) (.bit false) (endSt w7)
      have wseq := runsLe_seq_cons w1 (runsLe_seq_cons w2 (runsLe_seq_cons w3
        (runsLe_seq_cons w4 (runsLe_seq_cons w5 (runsLe_seq_cons w6
          (runsLe_seq_cons w7 (runsLe_seq_one w8)))))))
      have hrec := ih (t + 1) _ (endSt w8) (by omega) rfl
        (by dsimp only [endSt]; simp [h3, uBar_succ]) h8 h9 rfl
        (fun k a b c d e => by
          by_cases h4k : k = 4
          · subst h4k; rfl
          · dsimp only [endSt]; simp [h4k, a, b, e, hr k a b c d e])
      have hno_lt : nextOcc occs t < 3 * C := hM ▸ nextOcc_lt (by omega)
      have hcyc_cons : cycList (rem + 1) t =
          [2 * t, 2 * t + 1, 2 * t + 1, 2 * nextOcc occs t] ++ cycList rem (t + 1) := by
        dsimp only [cycList]
        rw [List.range_eq_range', List.range'_succ, List.map_cons, List.flatMap_cons, Nat.add_zero]
        congr 1
        have : List.map (t + ·) (List.range' 1 rem) = List.map (t + 1 + ·) (List.range rem) := by
          rw [range1_eq_map, List.map_map]
          exact List.map_congr_left fun x _ => by dsimp; omega
        rw [this]
      have hw6_4 : (endSt w6 4).length = nextOcc occs t := by dsimp only [endSt]; simp [uBar_len]
      have htm_cy : ∀ l4 : ℕ, l4 = nextOcc occs t →
          1 + (1 + (14 * t + 6 + (14 * t + 6 + (14 * t + 6 +
            (2500 * (L + 1) * (L + 1) + (14 * nextOcc occs t + 6 + (2 * l4 + 1 + (1 + 0)))))))) +
            (rem * (3000 * (L + 1) * (L + 1)) + 1) ≤
            (rem + 1) * (3000 * (L + 1) * (L + 1)) + 1 := by
        clear * - hCL htr hno_lt; rintro _ rfl; rw [Nat.add_one_mul]; nlinarith
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 2 _ (by simp [h2, uBar_succ]) wseq hrec) (htm_cy _ hw6_4))
      rw [hcyc_cons]
      funext j; dsimp only [endSt]
      by_cases j13 : j = 13
      · subst j13; simp [h13, List.flatMap_append, List.append_assoc]
      · by_cases j3 : j = 3; · subst j3; simp
        by_cases j2 : j = 2; · subst j2; simp
        by_cases j4 : j = 4
        · subst j4; simp [hr 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [update_of_ne j13, update_of_ne j3,
          update_of_ne j2, update_of_ne j4]
  have c1 := hcyc (3 * C) 0 [] (update s0 2 (uBar (3 * C))) (by omega)
    rfl rfl rfl rfl rfl (fun k a _ c d _ => by
      rw [update_of_ne a]; dsimp only [s0, mkS]; rw [if_neg c, if_neg d])
  have c2 := runs_pClear (3 : Fin 19) (endSt c1)
  have c3 := runs_pCopyBar (src := (9 : Fin 19)) (dst := 2) (tmp := 16)
    (by decide) (by decide) (by decide) (s := endSt c2) (bs := List.replicate C false) rfl rfl
  let triList (k c : ℕ) : List ℕ :=
    ((List.range k).map (c + ·)).flatMap fun i =>
      [litVert occs (3 * i), litVert occs (3 * i + 1),
       litVert occs (3 * i + 1), litVert occs (3 * i + 2),
       litVert occs (3 * i + 2), litVert occs (3 * i)]
  have htri : ∀ (rem c : ℕ) (acc : List Γ') (st : Fin 19 → List Γ'),
      c + rem = C →
      st 2 = uBar rem → st 3 = uBar (3 * c) → st 8 = (occs.map litBits).flatMap bTok →
      st 9 = uBar C → st 13 = acc →
      (∀ k : Fin 19, k ≠ 2 → k ≠ 3 → k ≠ 8 → k ≠ 9 → k ≠ 13 → st k = []) →
      RunsLe (.whileNE 2 (seqL [pPop1 2,
        pEmitLitV, .push 3 (.bit false), pEmitLitV,
        pEmitLitV, .push 3 (.bit false), pEmitLitV,
        pEmitLitV, repPop 3 2, pEmitLitV, repPush 3 (.bit false) 3])) st
        (update (update (update st 2 []) 3 (uBar (3 * C)))
          13 (((triList rem c).reverse).flatMap uTok ++ acc))
        (rem * (4000 * (L + 1) * (L + 1)) + 1) := by
    intro rem; induction rem with
    | zero =>
      intro c acc st hcr h2 h3 _ _ h13 _
      have hcC : c = C := by omega
      refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st h2)
      funext j
      by_cases j13 : j = 13; · subst j13; simpa [triList] using h13
      by_cases j3 : j = 3; · subst j3; simpa [j13, hcC] using h3
      by_cases j2 : j = 2; · subst j2; simpa [j13, j3, uBar] using h2
      simp only [update_of_ne j13, update_of_ne j3, update_of_ne j2]
    | succ rem ih =>
      intro c acc st hcr h2 h3 h8 h9 h13 hr
      have h12 := hr 12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h15 := hr 15 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h16 := hr 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h17 := hr 17 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h18 := hr 18 (by decide) (by decide) (by decide) (by decide) (by decide)
      have t1 := runs_pPop1 (2 : Fin 19) st; rw [h2, uBar_succ, List.tail_cons] at t1
      have t2 := hlitV (3 * c) (endSt t1) (by omega) h3 h8 h12 h15 h16 h17 h18
      have t3 := runsLe_push (3 : Fin 19) (.bit false) (endSt t2)
      have t4 := hlitV (3 * c + 1) (endSt t3) (by omega)
        (by dsimp only [endSt]; simp [h3, uBar_succ]) h8 h12 h15 h16 h17 h18
      have t5 := hlitV (3 * c + 1) (endSt t4) (by omega)
        (by dsimp only [endSt]; simp [h3, uBar_succ]) h8 h12 h15 h16 h17 h18
      have t6 := runsLe_push (3 : Fin 19) (.bit false) (endSt t5)
      have t7 := hlitV (3 * c + 2) (endSt t6) (by omega)
        (by dsimp only [endSt]; simp [h3, uBar_succ]) h8 h12 h15 h16 h17 h18
      have t8 := hlitV (3 * c + 2) (endSt t7) (by omega)
        (by dsimp only [endSt]; simp [h3, uBar_succ]) h8 h12 h15 h16 h17 h18
      have t9 := runs_repPop (3 : Fin 19) 2 (endSt t8)
      have t10 := hlitV (3 * c) (endSt t9) (by omega)
        (by dsimp only [endSt]; simp [h3]) h8 h12 h15 h16 h17 h18
      have t11 := runs_repPush (3 : Fin 19) (.bit false) 3 (endSt t10)
      have tseq := runsLe_seq_cons t1 (runsLe_seq_cons t2 (runsLe_seq_cons t3
        (runsLe_seq_cons t4 (runsLe_seq_cons t5 (runsLe_seq_cons t6 (runsLe_seq_cons t7
          (runsLe_seq_cons t8 (runsLe_seq_cons t9 (runsLe_seq_cons t10
            (runsLe_seq_one t11))))))))))
      have hrec := ih (c + 1) _ (endSt t11) (by omega) rfl
        (by dsimp only [endSt]; simp [h3, uBar_succ, Nat.mul_succ]) h8 h9 rfl
        (fun k a b d e f => by dsimp only [endSt]; simp [a, b, f, hr k a b d e f])
      have htri_cons : triList (rem + 1) c =
          [litVert occs (3 * c), litVert occs (3 * c + 1),
           litVert occs (3 * c + 1), litVert occs (3 * c + 2),
           litVert occs (3 * c + 2), litVert occs (3 * c)] ++ triList rem (c + 1) := by
        dsimp only [triList]
        rw [List.range_eq_range', List.range'_succ, List.map_cons, List.flatMap_cons, Nat.add_zero]
        congr 1
        have : List.map (c + ·) (List.range' 1 rem) = List.map (c + 1 + ·) (List.range rem) := by
          rw [range1_eq_map, List.map_map]
          exact List.map_congr_left fun x _ => by dsimp; omega
        rw [this]
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 2 _ (by simp [h2, uBar_succ]) tseq hrec)
        (by rw [Nat.add_one_mul]; clear * -; nlinarith))
      rw [htri_cons]
      funext j; dsimp only [endSt]
      by_cases j13 : j = 13
      · subst j13; simp [h13, List.flatMap_append, List.append_assoc]
      · by_cases j3 : j = 3
        · subst j3; simp
        · by_cases j2 : j = 2
          · subst j2; simp
          · simp only [update_of_ne j13, update_of_ne j3,
              update_of_ne j2]
  have c4 := htri C 0 (((cycList (3 * C) 0).reverse).flatMap uTok) (endSt c3) (by omega)
    (by dsimp only [endSt]; simp [uBar]) rfl rfl rfl (by dsimp only [endSt]; simp)
    (fun k a b d e f => by
      dsimp only [endSt]
      simp only [update_of_ne a, update_of_ne b, update_of_ne f]
      dsimp only [s0, mkS]; rw [if_neg d, if_neg e])
  have c5 := runs_pClear (3 : Fin 19) (endSt c4)
  have c6 := runs_pClear (8 : Fin 19) (endSt c5)
  let allE := (buildEdges nae).flatMap fun e => [e.1, e.2]
  have hallE : (triList C 0).reverse ++ (cycList (3 * C) 0).reverse = allE.reverse := by
    rw [← List.reverse_append]; congr 1
    have hm0 : ∀ n, (List.range n).map (0 + ·) = List.range n := fun n => by simp
    have hff : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
        (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := fun l f g => by
      induction l with | nil => rfl | cons a as ih => simp [ih]
    dsimp only [cycList, triList, allE, buildEdges]
    rw [hm0, hm0, List.flatMap_append, hff, hff]; rfl
  have h13_eq : (((triList C 0).reverse).flatMap uTok ++ ((cycList (3 * C) 0).reverse).flatMap uTok) =
      ((allE.reverse.map (fun x => List.replicate x false)).flatMap bTok) := by
    rw [← List.flatMap_append, hallE]
    clear * -; induction allE.reverse with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, uTok, ih]
  have c7 := runs_pRevToks (src := (13 : Fin 19)) (dst := 10) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt c6)
    (tss := allE.reverse.map (fun x => List.replicate x false))
    (by dsimp only [endSt]
        simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
          update_self, h13_eq]) rfl rfl
  have hallE_len : ((allE.reverse.map (fun x => List.replicate x false)).flatMap bTok).length ≤
      18 * C * (6 * C + 1) := by
    rw [List.map_reverse, flat_bTok_rev]
    obtain ⟨hl, hok, _⟩ := buildEdges_props nae
    have hall_lt : ∀ x ∈ allE, x < 6 * C := by
      intro x hx; simp only [allE, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨e, he, rfl | rfl⟩
      · exact (hok e he).1
      · exact (hok e he).2.1
    have hall_c : allE.length = 18 * C := by
      have : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
        intro es; induction es with | nil => rfl | cons _ _ ih => simp [ih]; omega
      rw [this, hl]; omega
    have hbd : ∀ (M : ℕ) (xs : List ℕ), (∀ x ∈ xs, x ≤ M) →
        ((xs.map (fun x => List.replicate x false)).flatMap bTok).length ≤ xs.length * (M + 1) := by
      clear * -; intro M xs; induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h; have hx := h x List.mem_cons_self
        have hi := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.flatMap_cons, List.length_append, bTok_len,
          List.length_replicate, List.length_cons, Nat.add_one_mul]; omega
    rw [← hall_c]
    exact hbd (6 * C) allE fun x hx => le_of_lt (hall_lt x hx)
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq_cons c0 (runsLe_seq_cons c1 (runsLe_seq_cons c2 (runsLe_seq_cons c3
      (runsLe_seq_cons c4 (runsLe_seq_cons c5 (runsLe_seq_cons c6 (runsLe_seq_one c7)))))))) ?_)
  · have hmap_ut : ((allE.map (fun x => List.replicate x false)).flatMap bTok) =
        allE.flatMap uTok := by
      clear * -; induction allE with | nil => rfl | cons _ _ ih => simp [uTok, ih]
    funext j; dsimp only [endSt]
    by_cases j10 : j = 10
    · subst j10
      simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
      have hs10 : s0 10 = [] := rfl
      rw [hs10, List.append_nil, ← List.map_reverse, List.reverse_reverse, hmap_ut]; rfl
    · by_cases j9 : j = 9; · subst j9; simp; rfl
      have hmk0 : mkS [(9, uBar C), (10, allE.flatMap uTok)] j = [] := by
        dsimp only [mkS]; rw [if_neg j9, if_neg j10]
      rw [hmk0]
      by_cases j13 : j = 13; · subst j13; simp
      by_cases j8 : j = 8; · subst j8; simp
      by_cases j3 : j = 3; · subst j3; simp
      by_cases j2 : j = 2; · subst j2; simp
      simp only [update_of_ne j10, update_of_ne j13, update_of_ne j8,
        update_of_ne j3, update_of_ne j2]
      dsimp only [s0, mkS]; rw [if_neg j8, if_neg j9]
  · have hc1_3 : (endSt c1 3).length = 3 * C := by dsimp only [endSt]; simp [uBar_len]
    have hc4_3 : (endSt c4 3).length = 3 * C := by dsimp only [endSt]; simp [uBar_len]
    have hc5_8 : (endSt c5 8).length ≤ 3 * C * (2 * L + 4) := hocc_flat
    have hc6_13 : (endSt c6 13).length ≤ 18 * C * (6 * C + 1) := by
      dsimp only [endSt]
      simpa only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
        update_self, h13_eq] using hallE_len
    have htm_p3 : ∀ (l1 l4 l8 l13 : ℕ), l1 = 3 * C → l4 = 3 * C →
        l8 ≤ 3 * C * (2 * L + 4) → l13 ≤ 18 * C * (6 * C + 1) →
        (3 + 9) * C + 3 + (3 * C * (3000 * (L + 1) * (L + 1)) + 1 +
          (2 * l1 + 1 + (7 * C + 2 + (C * (4000 * (L + 1) * (L + 1)) + 1 +
            (2 * l4 + 1 + (2 * l8 + 1 + (8 * l13 + 1 + 0))))))) ≤
          50000 * (L + 1) ^ 3 := by
      clear * - hCL; rintro _ _ l8 l13 rfl rfl h8 h13; nlinarith [sq_nonneg L]
    simp only [List.length_replicate]
    exact htm_p3 _ _ _ _ hc1_3 hc4_3 hc5_8 hc6_13
private lemma runs_pStrandUp (C : ℕ) :
    ∀ (r base : ℕ) (st : Fin 19 → List Γ'),
      r < 9 → base ≤ 1500 * C + 1 →
      st 3 = uBar base → st 4 = [] → st 6 = [] → st 16 = [] →
      RunsLe (pStrandUp r) st
        (update st 13 ((((strand r).map (base + ·)).reverse).flatMap uTok ++ st 13))
        (400000 * (C + 1)) := by
    intro r base st hr hbase h3 h4 h6 h16
    have a1 := runs_repPush (4 : Fin 19) (.bit false) r st
    rw [h4, List.append_nil, uBar_rep] at a1
    have a2 := runs_repPush (6 : Fin 19) (.bit false) 26 (update st 4 (uBar r))
    rw [show update st 4 (uBar r) 6 = [] from h6, List.append_nil, uBar_rep] at a2
    have go : ∀ (rem k : ℕ) (su : Fin 19 → List Γ'),
        k + rem = 26 → su 3 = uBar base → su 4 = uBar (r + 9 * k) →
        su 6 = uBar rem → su 16 = [] →
        RunsLe (.whileNE 6 (seqL [pPop1 6, .push 13 .comma, pCopyBar 3 13 16,
          pCopyBar 4 13 16, repPush 4 (.bit false) 9])) su
          (update (update (update su 6 []) 4 (uBar (r + 9 * 26)))
            13 (((((List.range rem).map (fun j => base + (r + 9 * (k + j)))).reverse).flatMap uTok) ++ su 13))
          (rem * (12000 * (C + 1)) + 1) := by
      intro rem; induction rem with
      | zero =>
        intro k su hkr _ h4' h6' _
        have hk : k = 26 := by omega
        refine runsLe_eq rfl ?_ (runsLe_while_nil 6 _ su h6')
        funext j; fin_cases j <;> simp_all [update, uBar]
      | succ rem ih =>
        intro k su hkr h3' h4' h6' h16'
        have b1 := runs_pPop1 (6 : Fin 19) su; rw [h6', uBar_succ, List.tail_cons] at b1
        have b2 := runsLe_push (13 : Fin 19) .comma (endSt b1)
        have b3 := runs_pCopyBar (src := (3 : Fin 19)) (dst := 13) (tmp := 16)
          (by decide) (by decide) (by decide) (s := endSt b2)
          (bs := List.replicate base false) h3' h16'
        have b4 := runs_pCopyBar (src := (4 : Fin 19)) (dst := 13) (tmp := 16)
          (by decide) (by decide) (by decide) (s := endSt b3)
          (bs := List.replicate (r + 9 * k) false) h4' h16'
        have b5 := runs_repPush (4 : Fin 19) (.bit false) 9 (endSt b4)
        have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3
          (runsLe_seq_cons b4 (runsLe_seq_one b5))))
        have hrec := ih (k + 1) (endSt b5) (by omega) h3'
          (by simp [h4', uBar_rep, ← uBar_add]; congr 1; omega) rfl h16'
        have hrng : (List.range (rem + 1)).map (fun j => base + (r + 9 * (k + j))) =
            (base + (r + 9 * k)) :: (List.range rem).map (fun j => base + (r + 9 * (k + 1 + j))) := by
          rw [List.range_eq_range', List.range'_succ, List.map_cons, Nat.add_zero]
          congr 1; rw [range1_eq_map, List.map_map]
          exact List.map_congr_left fun x _ => by dsimp; ring
        have hut : (List.replicate (r + 9 * k) false).map Γ'.bit ++
              ((List.replicate base false).map Γ'.bit ++ (.comma :: su 13)) =
            uTok (base + (r + 9 * k)) ++ su 13 := by
          rw [uTok, bTok, Nat.add_comm base, List.replicate_add (r + 9 * k) base, List.map_append]
          simp only [List.append_assoc, List.singleton_append]
        have htm_u : 1 + (1 + (1 + (7 * base + 2 + (7 * (r + 9 * k) + 2 + (9 + 0))))) +
            (rem * (12000 * (C + 1)) + 1) ≤ (rem + 1) * (12000 * (C + 1)) + 1 := by
          rw [Nat.add_one_mul rem]; clear * - hr hbase hkr; omega
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 6 _ (by rw [h6', uBar_succ]; exact List.cons_ne_nil _ _) bseq hrec)
          (by simpa only [List.length_replicate] using htm_u))
        rw [hrng]
        funext j; dsimp only [endSt]
        by_cases j13 : j = 13
        · subst j13
          simp only [update_self, List.reverse_cons,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          rw [hut]
        · by_cases j4 : j = 4
          · subst j4; simp
          · by_cases j6 : j = 6
            · subst j6; simp
            · simp only [update_of_ne j13, update_of_ne j4,
                update_of_ne j6]
    have a3 := go 26 0 (endSt a2) rfl h3 (by simp) rfl h16
    have a4 := runs_pClear (4 : Fin 19) (endSt a3)
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3 (runsLe_seq_one a4))))
      (by dsimp only [endSt]; simp [uBar_len]; omega))
    have hstr : (List.range 26).map (fun j => base + (r + 9 * (0 + j))) =
        (strand r).map (base + ·) := by simp [strand]
    funext j; dsimp only [endSt]
    by_cases j13 : j = 13
    · subst j13
      simp only [update_of_ne (by decide : (13 : Fin 19) ≠ 4), update_self,
        update_of_ne (by decide : (13 : Fin 19) ≠ 6)]
      rw [hstr]
    · by_cases j4 : j = 4
      · subst j4; simp [h4]
      · by_cases j6 : j = 6
        · subst j6; simp [h6]
        · simp only [update_of_ne j13, update_of_ne j4, update_of_ne j6]
private lemma runs_pStrandDn (C : ℕ) :
    ∀ (r base : ℕ) (st : Fin 19 → List Γ'),
      r < 9 → base ≤ 1500 * C + 1 →
      st 3 = uBar base → st 4 = [] → st 6 = [] → st 16 = [] →
      RunsLe (pStrandDn r) st
        (update st 13 (((((strand r).reverse).map (base + ·)).reverse).flatMap uTok ++ st 13))
        (400000 * (C + 1)) := by
    intro r base st hr hbase h3 h4 h6 h16
    have a0 := runs_pPush225 (dst := (4 : Fin 19)) (cnt := 6) (by decide) (s := st) h6
    rw [h4, List.append_nil] at a0
    have a1 := runs_repPush (4 : Fin 19) (.bit false) r (update st 4 (uBar 225))
    rw [update_self, uBar_rep, ← uBar_add] at a1
    have a2 := runs_repPush (6 : Fin 19) (.bit false) 26 (endSt a1)
    rw [show endSt a1 6 = [] from h6, List.append_nil, uBar_rep] at a2
    have go : ∀ (rem : ℕ) (su : Fin 19 → List Γ'),
        rem ≤ 26 → su 3 = uBar base →
        su 4 = uBar (if rem = 0 then 0 else r + 9 * (rem - 1)) →
        su 6 = uBar rem → su 16 = [] →
        RunsLe (.whileNE 6 (seqL [pPop1 6, .push 13 .comma, pCopyBar 3 13 16,
          pCopyBar 4 13 16, repPop 4 9])) su
          (update (update (update su 6 []) 4 [])
            13 (((List.range rem).map (fun j => base + (r + 9 * j))).flatMap uTok ++ su 13))
          (rem * (12000 * (C + 1)) + 1) := by
      intro rem; induction rem with
      | zero =>
        intro su _ _ h4' h6' _
        refine runsLe_eq rfl ?_ (runsLe_while_nil 6 _ su h6')
        funext j
        by_cases j13 : j = 13; · subst j13; simp
        by_cases j4 : j = 4; · subst j4; simpa [uBar] using h4'.symm
        by_cases j6 : j = 6; · subst j6; simpa [uBar] using h6'.symm
        simp only [update_of_ne j13, update_of_ne j4, update_of_ne j6]
      | succ rem ih =>
        intro su hrem h3' h4' h6' h16'
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h4'
        have b1 := runs_pPop1 (6 : Fin 19) su; rw [h6', uBar_succ, List.tail_cons] at b1
        have b2 := runsLe_push (13 : Fin 19) .comma (endSt b1)
        have b3 := runs_pCopyBar (src := (3 : Fin 19)) (dst := 13) (tmp := 16)
          (by decide) (by decide) (by decide) (s := endSt b2)
          (bs := List.replicate base false) h3' h16'
        have b4 := runs_pCopyBar (src := (4 : Fin 19)) (dst := 13) (tmp := 16)
          (by decide) (by decide) (by decide) (s := endSt b3)
          (bs := List.replicate (r + 9 * rem) false) h4' h16'
        have b5 := runs_repPop (4 : Fin 19) 9 (endSt b4)
        have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3
          (runsLe_seq_cons b4 (runsLe_seq_one b5))))
        have hdrop9 : (uBar (r + 9 * rem)).drop 9 =
            uBar (if rem = 0 then 0 else r + 9 * (rem - 1)) := by
          simp only [uBar, ← List.map_drop, List.drop_replicate]; congr 2
          cases rem <;> simp <;> omega
        have hrec := ih (endSt b5) (by omega) h3' (by dsimp only [endSt]; simp [h4', hdrop9]) rfl h16'
        have hut : (List.replicate (r + 9 * rem) false).map Γ'.bit ++
              ((List.replicate base false).map Γ'.bit ++ (.comma :: su 13)) =
            uTok (base + (r + 9 * rem)) ++ su 13 := by
          rw [uTok, bTok, Nat.add_comm base, List.replicate_add (r + 9 * rem) base, List.map_append]
          simp only [List.append_assoc, List.singleton_append]
        have htm_dn : 1 + (1 + (1 + (7 * base + 2 + (7 * (r + 9 * rem) + 2 + (9 + 0))))) +
            (rem * (12000 * (C + 1)) + 1) ≤ (rem + 1) * (12000 * (C + 1)) + 1 := by
          rw [Nat.add_one_mul]; clear * - hr hbase hrem; linarith
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 6 _ (by rw [h6', uBar_succ]; exact List.cons_ne_nil _ _) bseq hrec)
          (by simpa only [List.length_replicate] using htm_dn))
        funext j; dsimp only [endSt]
        by_cases j13 : j = 13
        · subst j13
          simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
            update_of_ne]
          rw [List.range_succ, List.map_append, List.flatMap_append, List.append_assoc]; congr 1
          simpa using hut
        · by_cases j4 : j = 4
          · subst j4; simp
          · by_cases j6 : j = 6
            · subst j6; simp
            · simp only [update_of_ne j13, update_of_ne j4,
                update_of_ne j6]
    have a3 := go 26 (endSt a2) le_rfl h3 (by dsimp only [endSt]; simp) rfl h16
    have a4 := runs_pClear (4 : Fin 19) (endSt a3)
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons a0 (runsLe_seq_cons a1 (runsLe_seq_cons a2
        (runsLe_seq_cons a3 (runsLe_seq_one a4))))) (by dsimp only [endSt]; simp; omega))
    have hstr : ((strand r).reverse.map (base + ·)).reverse =
        (List.range 26).map (fun j => base + (r + 9 * j)) := by
      simp [← List.map_reverse, strand]
    funext j; dsimp only [endSt]
    by_cases j13 : j = 13
    · subst j13; simp [← hstr]
    · by_cases j4 : j = 4
      · subst j4; simp [h4]
      · by_cases j6 : j = 6
        · subst j6; simp [h6]
        · simp only [update_of_ne j13, update_of_ne j4, update_of_ne j6]
private lemma runs_pPhase4 (C L : ℕ) (hCL : C ≤ 2 * L) (edges : List Γ') :
    let m := 6 * C
    RunsLe pPhase4
      (mkS [(9, uBar C), (10, edges)])
      (mkS [(9, uBar C), (10, edges),
            (11, (initPi m).flatMap uTok),
            (12, ((List.range m).map (fun _ => 0)).flatMap uTok)])
      (100000000 * (L + 1) ^ 3) := by
  have hup := runs_pStrandUp C
  have hdn := runs_pStrandDn C
  let s0 := mkS [(9, uBar C), (10, edges)]
  have p1 := runsLe_push (13 : Fin 19) .comma s0
  have p2 := runsLe_push (3 : Fin 19) (.bit false) (update s0 13 [.comma])
  have p3 := runs_pScaleBar 6 (src := (9 : Fin 19)) (dst := 2) (cnt := 16) (tmp := 17)
    (by decide) (by decide) (by decide) (by decide) (s := endSt p2) rfl rfl rfl
  let blks (k idx : ℕ) : List ℕ :=
    ((List.range k).map (idx + ·)).flatMap fun i => blkTemplate.map (fun x => 1 + blkLen * i + x)
  let emitBlk : Prog (Fin 19) := seqL [pStrandUp 1, pStrandDn 0, pStrandUp 3, pStrandDn 2,
    pStrandUp 5, pStrandDn 4, pStrandUp 7, pStrandDn 6, pStrandUp 8]
  have hloop : ∀ (rem idx : ℕ) (acc13 acc12 : List Γ') (st : Fin 19 → List Γ'),
      idx + rem = 6 * C →
      st 2 = uBar rem → st 3 = uBar (1 + blkLen * idx) →
      st 4 = [] → st 6 = [] → st 12 = acc12 → st 13 = acc13 → st 16 = [] →
      RunsLe (.whileNE 2 (seqL [pPop1 2, emitBlk, pPush234 3 16, .push 12 .comma])) st
        (update (update (update (update st 2 [])
          3 (uBar (1 + blkLen * (6 * C))))
          12 (List.replicate rem .comma ++ acc12))
          13 ((blks rem idx).reverse.flatMap uTok ++ acc13))
        (rem * (4000000 * (C + 1)) + 1) := by
    intro rem; induction rem with
    | zero =>
      intro idx a13 a12 st hir h2 h3 _ _ h12 h13 _
      have hi : idx = 6 * C := by omega
      refine runsLe_eq rfl ?_ (runsLe_while_nil 2 _ st h2)
      funext j; fin_cases j <;> simp_all [blks, update, uBar]
    | succ rem ih =>
      intro idx a13 a12 st hir h2 h3 h4 h6 h12 h13 h16
      have hb_le : 1 + blkLen * idx ≤ 1500 * C + 1 := by dsimp [blkLen]; omega
      have q0 := runs_pPop1 (2 : Fin 19) st; rw [h2, uBar_succ, List.tail_cons] at q0
      have e1 := hup 1 (1 + blkLen * idx) (endSt q0) (by omega) hb_le h3 h4 h6 h16
      have e2 := hdn 0 (1 + blkLen * idx) (endSt e1) (by omega) hb_le h3 h4 h6 h16
      have e3 := hup 3 (1 + blkLen * idx) (endSt e2) (by omega) hb_le h3 h4 h6 h16
      have e4 := hdn 2 (1 + blkLen * idx) (endSt e3) (by omega) hb_le h3 h4 h6 h16
      have e5 := hup 5 (1 + blkLen * idx) (endSt e4) (by omega) hb_le h3 h4 h6 h16
      have e6 := hdn 4 (1 + blkLen * idx) (endSt e5) (by omega) hb_le h3 h4 h6 h16
      have e7 := hup 7 (1 + blkLen * idx) (endSt e6) (by omega) hb_le h3 h4 h6 h16
      have e8 := hdn 6 (1 + blkLen * idx) (endSt e7) (by omega) hb_le h3 h4 h6 h16
      have e9 := hup 8 (1 + blkLen * idx) (endSt e8) (by omega) hb_le h3 h4 h6 h16
      have eb := runsLe_seq_cons e1 (runsLe_seq_cons e2 (runsLe_seq_cons e3
        (runsLe_seq_cons e4 (runsLe_seq_cons e5 (runsLe_seq_cons e6 (runsLe_seq_cons e7
          (runsLe_seq_cons e8 (runsLe_seq_one e9))))))))
      have q2 := runs_pPush234 (dst := (3 : Fin 19)) (cnt := 16) (by decide) (s := endSt e9) h16
      have q3 := runsLe_push (12 : Fin 19) .comma (endSt q2)
      have qseq := runsLe_seq_cons q0 (runsLe_seq_cons eb (runsLe_seq_cons q2
        (runsLe_seq_one q3)))
      have h3_nxt : uBar 234 ++ uBar (1 + blkLen * idx) = uBar (1 + blkLen * (idx + 1)) := by
        rw [← uBar_add]; congr 1; dsimp [blkLen]; omega
      have hbt_rev : (blkTemplate.map (1 + blkLen * idx + ·)).reverse.flatMap uTok =
          ((strand 8).map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 6).reverse.map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 7).map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 4).reverse.map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 5).map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 2).reverse.map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 3).map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          (((strand 0).reverse.map (1 + blkLen * idx + ·)).reverse.flatMap uTok ++
          ((strand 1).map (1 + blkLen * idx + ·)).reverse.flatMap uTok))))))) := by
        rw [blkTemplate_eq_strands]
        simp [List.map_append, List.reverse_append, List.flatMap_append, List.append_assoc]
      have hrec := ih (idx + 1) _ (.comma :: a12) (endSt q3) (by omega) rfl
        (by dsimp only [endSt]
            simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
              update_self, h3, h3_nxt])
        h4 h6
        (by dsimp only [endSt]
            simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
              update_of_ne, h12])
        rfl h16
      have hblks_c : blks (rem + 1) idx =
          blkTemplate.map (1 + blkLen * idx + ·) ++ blks rem (idx + 1) := by
        dsimp only [blks]
        rw [List.range_eq_range', List.range'_succ, List.map_cons, List.flatMap_cons, Nat.add_zero]
        have hrng1 : ((List.range rem).map (· + 1)).map (idx + ·) =
            (List.range rem).map (idx + 1 + ·) := by
          rw [List.map_map]; exact List.map_congr_left fun x _ => by dsimp; omega
        congr 1; rw [range1_eq_map, hrng1]
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 2 _ (by rw [h2, uBar_succ]; exact List.cons_ne_nil _ _) qseq hrec)
        (by rw [Nat.add_one_mul rem]; clear * -; omega))
      funext j; dsimp only [endSt]
      by_cases j13 : j = 13
      · subst j13
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, h13]
        rw [hblks_c, List.reverse_append, List.flatMap_append, hbt_rev]
        simp only [List.append_assoc]
      · by_cases j12 : j = 12
        · subst j12
          rw [List.replicate_succ']
          simp only [update_of_ne j13, update_self, List.append_assoc,
            List.singleton_append]
        · by_cases j3 : j = 3
          · subst j3; simp
          · by_cases j2 : j = 2
            · subst j2; simp
            · simp only [update_of_ne j13, update_of_ne j12,
                update_of_ne j3, update_of_ne j2]
  have p4 := hloop (6 * C) 0 [.comma] [] (endSt p3) (by omega) (by simp [s0, mkS])
    rfl rfl rfl rfl rfl rfl
  have p5 := runs_pClear (3 : Fin 19) (endSt p4)
  have h13_init : (blks (6 * C) 0).reverse.flatMap uTok ++ [.comma] =
      (((initPi (6 * C)).reverse.map (fun x => List.replicate x false)).flatMap bTok) := by
    have hinit : initPi (6 * C) = 0 :: blks (6 * C) 0 := by simp [initPi, blks]
    have hmu : ∀ xs : List ℕ, xs.flatMap uTok =
        (xs.map (fun x => List.replicate x false)).flatMap bTok := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [uTok, ih]
    rw [hinit, List.reverse_cons, List.map_append, List.flatMap_append, ← hmu]; rfl
  have p6 := runs_pRevToks (src := (13 : Fin 19)) (dst := 11) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt p5)
    (tss := (initPi (6 * C)).reverse.map (fun x => List.replicate x false))
    (by dsimp only [endSt]
        simp only [update_of_ne (by decide : (13 : Fin 19) ≠ 3), update_self]
        exact h13_init) rfl rfl
  have h13_l : (((initPi (6 * C)).reverse.map (fun x => List.replicate x false)).flatMap bTok).length ≤
      (1404 * C + 1) * (1404 * C + 2) := by
    rw [List.map_reverse, flat_bTok_rev]
    by_cases hC0 : C = 0
    · subst hC0; simp [initPi, bTok]
    · obtain ⟨hlen, hperm, _⟩ := initPi_props (6 * C) (by omega)
      have hlt : ∀ x ∈ initPi (6 * C), x < 1 + 1404 * C := fun x hx => by
        have := List.mem_range.mp (hperm.subset hx); dsimp [blkLen] at this; omega
      have : ∀ xs : List ℕ, (∀ x ∈ xs, x < 1 + 1404 * C) →
          ((xs.map (fun x => List.replicate x false)).flatMap bTok).length ≤
            xs.length * (1404 * C + 2) := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          intro h; have hx := h x List.mem_cons_self
          have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          rw [List.map_cons, List.flatMap_cons, List.length_append, bTok_len,
              List.length_replicate, List.length_cons, Nat.add_one_mul]
          clear * - hx hi; omega
      refine le_trans (this _ hlt) ?_
      rw [hlen]; dsimp [blkLen]; rw [show 1 + 234 * (6 * C) = 1404 * C + 1 by omega]
  have h12_eq : List.replicate (6 * C) Γ'.comma =
      ((List.range (6 * C)).map (fun _ => 0)).flatMap uTok := by
    have : ∀ n, List.replicate n Γ'.comma = ((List.range n).map (fun _ => 0)).flatMap uTok := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ', List.range_succ, List.flatMap_append, ih, uTok, bTok]
    exact this (6 * C)
  have hmu : ∀ xs : List ℕ, (xs.map (fun x => List.replicate x false)).flatMap bTok =
      xs.flatMap uTok := by intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [uTok, ih]
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq_cons p1 (runsLe_seq_cons p2 (runsLe_seq_cons p3
      (runsLe_seq_cons p4 (runsLe_seq_cons p5 (runsLe_seq_one p6)))))) ?_)
  · funext j; dsimp only [endSt]
    by_cases j11 : j = 11
    · subst j11
      simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        update_of_ne]
      have hs11 : s0 11 = [] := rfl
      rw [hs11, List.append_nil, ← List.map_reverse, List.reverse_reverse, hmu]; rfl
    · by_cases j13 : j = 13
      · subst j13; simp; rfl
      · by_cases j3 : j = 3
        · subst j3; simp; rfl
        · by_cases j12 : j = 12
          · subst j12
            simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
              update_self, List.append_nil, h12_eq]; rfl
          · by_cases j2 : j = 2
            · subst j2; simp; rfl
            · simp only [update_of_ne j11, update_of_ne j13,
                update_of_ne j3, update_of_ne j12, update_of_ne j2]
              dsimp only [s0, mkS]
              by_cases j9 : j = 9; · subst j9; rfl
              by_cases j10 : j = 10; · subst j10; rfl
              simp [j9, j10, j11, j12]
  · dsimp only [endSt]
    simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
      uBar_len, h13_init]
    have hbl : blkLen = 234 := rfl; rw [hbl]
    clear * - hCL h13_l; nlinarith [sq_nonneg L]
private lemma flat_uTok_eq (xs : List ℕ) :
    xs.flatMap uTok = (xs.map (fun x => List.replicate x false)).flatMap bTok := by
  induction xs with | nil => rfl | cons _ _ ih => simp [uTok, ih]
private lemma flat_uTok_bound {xs : List ℕ} {M : ℕ} (h : ∀ x ∈ xs, x ≤ M) :
    (xs.flatMap uTok).length ≤ xs.length * (M + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, uTok_len, List.length_cons, Nat.add_one_mul]
    omega
private lemma runs_pMoveKToks (cnt src dst : Fin 19)
    (h12 : cnt ≠ src) (h13 : cnt ≠ dst) (h16 : cnt ≠ 16) (h18 : cnt ≠ 18)
    (h23 : src ≠ dst) (h26 : src ≠ 16) (h28 : src ≠ 18) (h36 : dst ≠ 16) (h38 : dst ≠ 18) :
    ∀ (k : ℕ) (xs : List ℕ) (M : ℕ) (st : Fin 19 → List Γ'),
      k ≤ xs.length → (∀ x ∈ xs, x ≤ M) →
      st cnt = uBar k → st src = xs.flatMap uTok → st 16 = [] → st 18 = [] →
      RunsLe (.whileNE cnt (.seq (pPop1 cnt) (pMoveTok src dst 16 18))) st
        (update (update (update st cnt [])
          src ((xs.drop k).flatMap uTok))
          dst ((xs.take k).reverse.flatMap uTok ++ st dst))
        (k * (6 * M + 10) + 1) := by
  intro k; induction k with
  | zero =>
    intro xs M st _ _ hc hs _ _
    refine runsLe_eq rfl ?_ (runsLe_while_nil cnt _ st hc)
    funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = cnt <;>
      simp_all [update, uBar]
  | succ k ih =>
    intro xs M st hk hM hc hs s16 s18
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      have hx := hM x List.mem_cons_self
      have p1 := runs_pPop1 cnt st; rw [hc, uBar_succ, List.tail_cons] at p1
      have p2 := runs_pMoveTok h23 h26 h28 h36 (by decide)
        (s := update st cnt (uBar k)) (bs := List.replicate x false)
        (rest := xs.flatMap uTok)
        (by simp [h12.symm, hs, uTok]) (by simp [h16.symm, s16]) (by simp [h18.symm, s18])
      have hrec := ih xs M (endSt p2) (by simp at hk; omega)
        (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        (by simp [h12, h13]) (by simp [h23])
        (by simp [h36.symm, h26.symm, h16.symm, s16])
        (by simp [h38.symm, h28.symm, h18.symm, s18])
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons cnt _ (by simp [hc, uBar_succ]) (runsLe_seq p1 p2) hrec)
        (by simp only [List.length_replicate, Nat.add_one_mul]; omega))
      funext j; by_cases a : j = dst <;> by_cases b : j = src <;> by_cases c : j = cnt <;>
        simp_all [update, List.reverse_cons, List.flatMap_append, uTok, List.append_assoc]
private lemma runs_pReadIncUsed (C : ℕ) :
    let m := 6 * C
    ∀ (w bw : Fin 19),
      w ∈ ([(3 : Fin 19), 4] : List (Fin 19)) → bw ∈ ([(5 : Fin 19), 6] : List (Fin 19)) →
      ∀ (x : ℕ) (used : ℕ → ℕ) (st : Fin 19 → List Γ'),
      x < m → (∀ z < m, used z ≤ 4) →
      st w = uBar x → st bw = [] →
      st 12 = ((List.range m).map used).flatMap uTok →
      st 13 = [] → st 15 = [] → st 16 = [] → st 18 = [] →
      RunsLe (pReadIncUsed w bw) st
        (update (update st bw (uBar (used x)))
          12 (((List.range m).map (fun z => (if z = x then 1 else 0) + used z)).flatMap uTok))
        (2000 * C + 50) := by
    intro m w bw hw hbw x used st hx hu sw sbw s12 s13 s15 s16 s18
    have hdis : w ≠ bw ∧ w ≠ 12 ∧ w ≠ 13 ∧ w ≠ 15 ∧ w ≠ 16 ∧ w ≠ 18 ∧
        bw ≠ 12 ∧ bw ≠ 13 ∧ bw ≠ 15 ∧ bw ≠ 16 ∧ bw ≠ 18 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hbw
      rcases hw with rfl | rfl <;> rcases hbw with rfl | rfl <;> decide
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hdis
    have hus_le : ∀ v ∈ (List.range m).map used, v ≤ 4 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩; exact hu z (List.mem_range.mp hz)
    have a1 := runs_pCopyBar d4 d5 (by decide) (bs := List.replicate x false) sw s16
    rw [s15, List.append_nil] at a1
    have a2 := runs_pMoveKToks 15 12 13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      x ((List.range m).map used) 4 (update st 15 (uBar x))
      (by simp; omega) hus_le (by simp) (by simp [s12]) (by simp [s16]) (by simp [s18])
    rw [show update st 15 (uBar x) 13 = [] from s13, List.append_nil] at a2
    have hdrop_x : ((List.range m).map used).drop x =
        used x :: (((List.range m).map used).drop (x + 1)) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    have a3 := runs_pReadTok (src := (12 : Fin 19)) (dst := bw) (tmp := 16) (fl := 18)
      d7.symm (by decide) (by decide) d10 (by decide)
      (s := endSt a2) (bs := List.replicate (used x) false)
      (rest := (((List.range m).map used).drop (x + 1)).flatMap uTok)
      (by simp [hdrop_x, uTok]) (by simp [d9, d8, d7, sbw]) (by simp [s16]) (by simp [s18])
    have a4 := runsLe_push (13 : Fin 19) .comma (endSt a3)
    have a5 := runs_pCopyBar d8 d10 (by decide) (s := endSt a4)
      (bs := List.replicate (used x) false) (by simp [d8]) (by simp [d10.symm, s16])
    have a6 := runsLe_push (13 : Fin 19) (.bit false) (endSt a5)
    have a7 := runs_pRevToks (src := (12 : Fin 19)) (dst := 13) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt a6)
      (tss := (((List.range m).map used).drop (x + 1)).map (fun v => List.replicate v false))
      (by simp only [endSt_eq, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            d7.symm, update_self, flat_uTok_eq])
      (by simp [d10.symm, s16]) (by simp [d11.symm, s18])
    let updL := (List.range m).map (fun z => (if z = x then 1 else 0) + used z)
    have h13_upd : (((((List.range m).map used).drop (x + 1)).map
          (fun v => List.replicate v false)).reverse.flatMap bTok ++
        (.bit false :: (uBar (used x) ++ (.comma ::
          (((List.range m).map used).take x).reverse.flatMap uTok)))) =
        (updL.reverse.map (fun v => List.replicate v false)).flatMap bTok := by
      have htok : .bit false :: (uBar (used x) ++ (.comma ::
          (((List.range m).map used).take x).reverse.flatMap uTok)) =
          uTok (1 + used x) ++ (((List.range m).map used).take x).reverse.flatMap uTok := by
        simp [uBar, uTok, bTok, Nat.add_comm 1, List.replicate_succ, List.append_assoc]
      have hsp : updL = ((List.range m).map used).take x ++
          (1 + used x) :: ((List.range m).map used).drop (x + 1) := by
        refine List.ext_getElem (by simp [updL]; omega) fun i hi1 hi2 => ?_
        simp only [updL, List.getElem_map, List.getElem_range]
        by_cases hix : i < x
        · rw [if_neg (by omega), List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have htl : (((List.range m).map used).take x).length = x := by simp; omega
          simp only [htl]
          by_cases hie : i = x
          · subst hie; simp
          · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show i - x ≠ 0 by omega)
            simp only [hd, List.getElem_cons_succ, List.getElem_drop]
            rw [if_neg (by omega)]; simp [show x + 1 + d = i by omega]
      rw [htok, ← List.map_reverse, ← flat_uTok_eq, ← flat_uTok_eq, hsp]
      simp [List.reverse_append, List.flatMap_append, List.append_assoc]
    have a8 := runs_pRevToks (src := (13 : Fin 19)) (dst := 12) (tmp := 16) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt a7)
      (tss := updL.reverse.map (fun v => List.replicate v false))
      (by simp only [endSt_eq, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self, d8.symm]; exact h13_upd)
      (by simp [d10.symm, s16]) (by simp [d11.symm, s18])
    have hux : used x ≤ 4 := hu x hx
    have h12_rem : ((((List.range m).map used).drop (x + 1)).flatMap uTok).length ≤ m * 5 :=
      le_trans (flat_uTok_bound (fun v hv => hus_le v (List.mem_of_mem_drop hv)))
        (Nat.mul_le_mul_right _ (by simp))
    have h13_l : ((updL.reverse.map (fun v => List.replicate v false)).flatMap bTok).length ≤
        m * 6 := by
      rw [List.map_reverse, flat_bTok_rev, ← flat_uTok_eq]
      refine le_trans (flat_uTok_bound (M := 5) fun v hv => ?_) (by simp [updL])
      rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
      have := hu z (List.mem_range.mp hz); split <;> omega
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3 (runsLe_seq_cons a4
        (runsLe_seq_cons a5 (runsLe_seq_cons a6 (runsLe_seq_cons a7 (runsLe_seq_one a8)))))))) ?_)
    · funext j; dsimp only [endSt]; by_cases h12j : j = 12
      · subst h12j
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, ← List.map_reverse, List.reverse_reverse,
          ← flat_uTok_eq, List.append_nil]; rfl
      · by_cases hbwj : j = bw
        · subst hbwj
          simp only [update_of_ne h12j, update_self,
            update_of_ne d8, uBar]
        · by_cases h13j : j = 13
          · subst h13j; simp [s13, d8.symm]
          · by_cases h15j : j = 15
            · subst h15j; simp [s15, d9.symm]
            · simp only [update_of_ne h12j, update_of_ne hbwj,
                update_of_ne h13j, update_of_ne h15j]
    · have ha6_12 : (endSt a6 12).length ≤ m * 5 := by
        dsimp only [endSt]
        simpa only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, d7.symm,
          update_self] using h12_rem
      have ha7_13 : (endSt a7 13).length ≤ m * 6 := by
        dsimp only [endSt]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, d8.symm]
        dsimp only [uBar] at h13_upd; rw [h13_upd]; exact h13_l
      have htm_riu : ∀ (x0 u0 l12 l13 : ℕ), x0 < 6 * C → u0 ≤ 4 → l12 ≤ 6 * C * 5 →
          l13 ≤ 6 * C * 6 →
          7 * x0 + 2 + (x0 * (6 * 4 + 10) + 1 + (6 * u0 + 6 + (1 + (7 * u0 + 2 +
            (1 + (8 * l12 + 1 + (8 * l13 + 1 + 0))))))) ≤ 2000 * C + 50 := by
        clear * -; intros; omega
      simp only [List.length_replicate]
      exact htm_riu x (used x) (endSt a6 12).length (endSt a7 13).length hx hux ha6_12 ha7_13
private lemma runs_pIdxOf (N : ℕ) :
    ∀ (out : Fin 19), out ∈ ([(2 : Fin 19), 7, 8] : List (Fin 19)) →
      ∀ (val : ℕ) (pi : List ℕ) (st : Fin 19 → List Γ'),
      val < N → pi.length = N → (∀ z ∈ pi, z < N) →
      st 14 = uBar val → st out = [] → st 11 = pi.flatMap uTok →
      st 13 = [] → st 15 = [] → st 16 = [] → st 17 = [] → st 18 = [] →
      RunsLe (pIdxOf 14 out) st (update st out (uBar (pi.idxOf val)))
        (50 * (N + 1) * (N + 1)) := by
    intro out hout val pi st hval hplen hplt s14 sout s11 s13 s15 s16 s17 s18
    have hd : out ≠ 11 ∧ out ≠ 13 ∧ out ≠ 14 ∧ out ≠ 15 ∧ out ≠ 16 ∧ out ≠ 17 ∧ out ≠ 18 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
      rcases hout with rfl | rfl | rfl <;> decide
    obtain ⟨d11, d13, d14, d15, d16, d17, d18⟩ := hd
    have a1 := runs_pCopyToks (src := (11 : Fin 19)) (dst := 13) (buf := 16) (tmp := 17) (fl := 18)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (tss := pi.map (fun z => List.replicate z false)) (by rw [s11, flat_uTok_eq]) s16 s17 s18
    rw [s13, List.append_nil, ← flat_uTok_eq] at a1
    have go : ∀ (xs : List ℕ) (acc : ℕ) (su : Fin 19 → List Γ'),
        (∀ z ∈ xs, z < N) →
        su 13 = xs.flatMap uTok → su 14 = uBar val → su out = uBar acc →
        su 15 = [] → su 16 = [] → su 17 = [] → su 18 = [] →
        RunsLe (.whileNE 13 (seqL [pReadTok 13 16 17 18, pCopyBar 14 17 18,
          pEqBits 16 17 15,
          pIfNE 15 (.seq (pPop1 15) (pClear 13)) (.push out (.bit false))])) su
          (update (update su 13 []) out (uBar (acc + xs.idxOf val)))
          (xs.length * (22 * N + 25) + 1) := by
      intro xs; induction xs with
      | nil =>
        intro acc su _ h13 _ ho _ _ _ _
        refine runsLe_eq rfl ?_ (runsLe_while_nil 13 _ su h13)
        funext j; by_cases a : j = out <;> by_cases b : j = 13 <;> simp_all [update]
      | cons z xs ih =>
        intro acc su hlt h13 h14 ho u15 u16 u17 u18
        have hz : z < N := hlt z List.mem_cons_self
        have q1 := runs_pReadTok (src := (13 : Fin 19)) (dst := 16) (tmp := 17) (fl := 18)
          (by decide) (by decide) (by decide) (by decide) (by decide) (s := su)
          (bs := List.replicate z false) (rest := xs.flatMap uTok)
          (by simpa [uTok] using h13) u16 u17 u18
        have q2 := runs_pCopyBar (src := (14 : Fin 19)) (dst := 17) (tmp := 18)
          (by decide) (by decide) (by decide) (s := endSt q1)
          (bs := List.replicate val false) h14 u18
        rw [show endSt q1 17 = [] from u17, List.append_nil] at q2
        have q3 := runs_pEqBits (a := (16 : Fin 19)) (b := 17) (res := 15)
          (by decide) (by decide) (by decide) (s := endSt q2)
          (xs := List.replicate z false) (ys := List.replicate val false) rfl rfl u15
        have hreq : (List.replicate z false == List.replicate val false) = (z == val) := by
          by_cases he : z = val
          · simp [he]
          · simp [he, beq_eq_false_iff_ne.mpr
              (fun (h : List.replicate z false = List.replicate val false) =>
                he (by simpa using congrArg List.length h))]
        rw [hreq] at q3
        by_cases he : z = val
        · have qp := runs_pPop1 (15 : Fin 19) (endSt q3)
          have qc := runs_pClear (13 : Fin 19) (endSt qp)
          have q4 := runs_pIfNE_ne (k := (15 : Fin 19)) (pF := .push out (.bit false))
            (by simp [he]) (runsLe_seq qp qc)
          have qseq := runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_cons q3
            (runsLe_seq_one q4)))
          have wn := runsLe_while_nil (13 : Fin 19)
            (seqL [pReadTok 13 16 17 18, pCopyBar 14 17 18, pEqBits 16 17 15,
              pIfNE 15 (.seq (pPop1 15) (pClear 13)) (.push out (.bit false))])
            (endSt qseq) (T := 1) (by simp)
          have hxs_l : (xs.flatMap uTok).length ≤ xs.length * N := by
            have := flat_uTok_bound (M := N - 1)
              (fun y hy => by have := hlt y (List.mem_cons_of_mem _ hy); omega)
            rwa [show N - 1 + 1 = N by omega] at this
          refine runsLe_eq rfl ?_ (runsLe_mono
            (runsLe_while_cons 13 _ (by simp [h13, uTok, bTok]) qseq wn)
            (by dsimp only [endSt]
                simp only [List.length_replicate, ne_eq, Fin.reduceEq, not_false_eq_true,
                  update_of_ne, update_self, List.length_cons, Nat.add_one_mul]
                clear * - hz hval hxs_l; nlinarith))
          subst he; simp only [List.idxOf_cons_self, Nat.add_zero]
          funext j; dsimp only [endSt]
          by_cases jo : j = out
          · subst jo; simp [d13, d15, d16, d17, ho]
          · by_cases j13 : j = 13
            · subst j13; simp [d13.symm]
            · by_cases j15 : j = 15
              · subst j15; simp [d15.symm, u15]
              · by_cases j17 : j = 17
                · subst j17; simp [d17.symm, u17]
                · by_cases j16 : j = 16
                  · subst j16; simp [d16.symm, u16]
                  · simp only [update_of_ne jo, update_of_ne j13,
                      update_of_ne j15, update_of_ne j17,
                      update_of_ne j16]
        · have hbf : (z == val) = false := beq_eq_false_iff_ne.mpr he
          have q4 := runs_pIfNE_nil (k := (15 : Fin 19)) (pT := .seq (pPop1 15) (pClear 13))
            (by simp [hbf]) (runsLe_push out (.bit false) (endSt q3))
          have qseq := runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_cons q3
            (runsLe_seq_one q4)))
          have hrec := ih (acc + 1) (endSt qseq) (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
            (by dsimp only [endSt]; simp [d13.symm]) (by dsimp only [endSt]; simp [d14.symm, h14])
            (by dsimp only [endSt]; simp [d15, d16, d17, d13, ho, uBar_succ])
            (by dsimp only [endSt]; simp [d15.symm, hbf]) (by dsimp only [endSt]; simp [d16.symm])
            (by dsimp only [endSt]; simp [d17.symm]) (by dsimp only [endSt]; simp [d18.symm, u18])
          have htm_idx : 1 + (6 * z + 6 + (7 * val + 2 + (6 * z + 2 * val + 9 + (1 + 1 + 0)))) +
              (xs.length * (22 * N + 25) + 1) ≤ (xs.length + 1) * (22 * N + 25) + 1 := by
            rw [Nat.add_one_mul]; clear * - hz hval; linarith
          refine runsLe_eq rfl ?_ (runsLe_mono
            (runsLe_while_cons 13 _ (by simp [h13, uTok, bTok]) qseq hrec)
            (by simpa only [List.length_replicate, List.length_cons] using htm_idx))
          have hidx_c : (z :: xs).idxOf val = xs.idxOf val + 1 := List.idxOf_cons_ne _ he
          rw [hidx_c, show acc + 1 + xs.idxOf val = acc + (xs.idxOf val + 1) by omega]
          funext j; dsimp only [endSt]
          by_cases jo : j = out
          · subst jo; simp
          · by_cases j13 : j = 13
            · subst j13; simp [d13.symm]
            · by_cases j15 : j = 15
              · subst j15; simp [d15.symm, hbf, u15]
              · by_cases j17 : j = 17
                · subst j17; simp [d17.symm, u17]
                · by_cases j16 : j = 16
                  · subst j16; simp [d16.symm, u16]
                  · simp only [update_of_ne jo, update_of_ne j13,
                      update_of_ne j15, update_of_ne j17,
                      update_of_ne j16]
    have a2 := go pi 0 (update st 13 (pi.flatMap uTok)) hplt (by simp)
      (by simp [s14]) (by simp [d13, sout, uBar]) (by simp [s15]) (by simp [s16])
      (by simp [s17]) (by simp [s18])
    have hpi_fl : (pi.flatMap uTok).length ≤ N * (N + 1) := by
      have := flat_uTok_bound (M := N) (fun z hz => le_of_lt (hplt z hz))
      rwa [hplen] at this
    refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq_cons a1 (runsLe_seq_one a2))
      (by have hs11_l : (st 11).length ≤ N * (N + 1) := s11.symm ▸ hpi_fl
          simp only [hplen]; clear * - hs11_l; nlinarith))
    funext j; by_cases a : j = out <;> by_cases b : j = 13 <;> simp_all [update]
private lemma runs_pFindCut (C : ℕ) (hC1 : 1 ≤ C) :
    ∀ (w bw out : Fin 19),
      (w = 3 ∧ bw = 5 ∧ out = 7 ∨ w = 4 ∧ bw = 6 ∧ out = 8) →
      ∀ (x bx : ℕ) (pi : List ℕ) (st : Fin 19 → List Γ'),
      x < 6 * C → bx < 4 → pi.length = 1 + blkLen * (6 * C) →
      (∀ z ∈ pi, z < 1 + blkLen * (6 * C)) →
      st w = uBar x → st bw = uBar bx → st out = [] → st 2 = [] →
      st 11 = pi.flatMap uTok →
      st 13 = [] → st 14 = [] → st 15 = [] → st 16 = [] → st 17 = [] → st 18 = [] →
      RunsLe (pFindCut w bw out) st (update st out (uBar (findCut pi x bx)))
        (160 * (1 + blkLen * (6 * C) + 1) * (1 + blkLen * (6 * C) + 1)) := by
    intro w bw out hwo x bx pi st hx hbx hplen hplt sw sbw so s2 s11 s13 s14 s15 s16 s17 s18
    set m := 6 * C
    set N := 1 + blkLen * m
    have hidx := runs_pIdxOf N
    have hd : w ≠ 14 ∧ w ≠ 16 ∧ w ≠ 18 ∧ bw ≠ 14 ∧ bw ≠ 16 ∧ bw ≠ 17 ∧
        out ≠ 2 ∧ out ≠ 14 ∧ out ≠ 15 ∧ out ≠ 16 ∧ out ≠ 17 ∧ out ∈ ([(2 : Fin 19), 7, 8] : List (Fin 19)) := by
      rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    obtain ⟨w14, w16, w18, b14, b16, b17, o2, o14, o15, o16, o17, omem⟩ := hd
    have he1_eq : 99 + (36 * bx + 234 * x) = tapBase x bx := by dsimp [tapBase, blkLen]; omega
    have he18_lt : tapBase x bx + 18 < N := by
      have : blkLen * (x + 1) ≤ blkLen * m := Nat.mul_le_mul_left _ hx
      dsimp [tapBase, N, blkLen] at *; omega
    have a1 := runs_pScale234 (dst := (14 : Fin 19)) (cnt := 16) (c2 := 17) (tmp := 18)
      w16 w18 (by decide) (by decide) (by decide) (by decide) sw s16 s17 s18
    rw [s14, List.append_nil] at a1
    have a2 := runs_pScaleBar 36 (src := bw) (dst := (14 : Fin 19)) (cnt := 16) (tmp := 17)
      b16 b17 (by decide) (by decide) (s := endSt a1) (x := bx)
      (by simp [b14, sbw]) (by simp [s16]) (by simp [s17])
    have a3 := runs_repPush (14 : Fin 19) (.bit false) 99 (endSt a2)
    have h14_e1 : List.replicate 99 (Γ'.bit false) ++ (uBar (36 * bx) ++ uBar (234 * x)) =
        uBar (tapBase x bx) := by rw [uBar_rep, ← uBar_add, ← uBar_add, he1_eq]
    have a4 := hidx out omem (tapBase x bx) pi (endSt a3) (by omega) hplen hplt
      (by dsimp only [endSt]; simp only [update_self, h14_e1])
      (by dsimp only [endSt]; simp only [update_of_ne o14, so])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s11])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s13])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s15])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s16])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s17])
      (by dsimp only [endSt]; simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, s18])
    have a5 := runs_repPush (14 : Fin 19) (.bit false) 9 (endSt a4)
    have h14_o : List.replicate 9 (Γ'.bit false) ++ uBar (tapBase x bx) =
        uBar (tapBase x bx + 9) := by rw [uBar_rep, ← uBar_add, Nat.add_comm]
    have a6 := hidx 2 (by simp) (tapBase x bx + 9) pi (endSt a5) (by omega) hplen hplt
      (by dsimp only [endSt]
          simp only [update_self, update_of_ne o14.symm, h14_e1, h14_o])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o2.symm, s2])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            show (11 : Fin 19) ≠ out by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide, s11])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            show (13 : Fin 19) ≠ out by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide, s13])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o15.symm, s15])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o16.symm, s16])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o17.symm, s17])
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            show (18 : Fin 19) ≠ out by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide, s18])
    let p1 := pi.idxOf (tapBase x bx)
    let po := pi.idxOf (tapBase x bx + 9)
    have hp1_le : p1 ≤ N := hplen ▸ List.idxOf_le_length
    have hpo_le : po ≤ N := hplen ▸ List.idxOf_le_length
    have a7 := runs_pCopyBar (src := out) (dst := (16 : Fin 19)) (tmp := 17)
      o16 o17 (by decide) (s := endSt a6) (bs := List.replicate p1 false)
      (by dsimp only [endSt]
          simp only [update_of_ne o2, update_of_ne o14, update_self]; rfl)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o17.symm, s17])
    have a8 := runsLe_push (16 : Fin 19) (.bit false) (endSt a7)
    have a9 := runs_pEqBits (a := (2 : Fin 19)) (b := 16) (res := 15)
      (by decide) (by decide) (by decide) (s := endSt a8)
      (xs := List.replicate po false) (ys := List.replicate (p1 + 1) false)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self]; rfl)
      (by dsimp only [endSt]
          simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
            update_of_ne, o16.symm, s16, List.append_nil]; rfl)
      (by dsimp only [endSt]
          simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, o15.symm, s15])
    have hreq : (List.replicate po false == List.replicate (p1 + 1) false) =
        decide (po = p1 + 1) := by
      by_cases h : po = p1 + 1
      · simp [h]
      · simp [h, beq_eq_false_iff_ne.mpr
          (fun (e : List.replicate po false = List.replicate (p1 + 1) false) =>
            h (by simpa using congrArg List.length e))]
    rw [hreq] at a9
    let sa9 := update (update (update st 14 (uBar (tapBase x bx + 9)))
      out (uBar p1)) 15 (if decide (po = p1 + 1) then [.bit true] else [])
    have ha9_eq : endSt a9 = sa9 := by
      funext j; dsimp only [endSt, sa9]
      by_cases j15 : j = 15
      · subst j15; simp
      · by_cases j16 : j = 16
        · subst j16; simp [o16.symm, s16]
        · by_cases j2 : j = 2
          · subst j2; simp [o2.symm, s2]
          · by_cases j14 : j = 14
            · subst j14
              simp only [ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
                o14.symm, update_self, h14_e1, h14_o]
            · by_cases jo : j = out
              · subst jo
                simp only [update_of_ne o15, update_of_ne o16,
                  update_of_ne o2, update_of_ne o14, update_self]; rfl
              · simp only [update_of_ne j15, update_of_ne j16,
                  update_of_ne j2, update_of_ne j14, update_of_ne jo]
    have hN10 : 200 ≤ N := by dsimp [N, blkLen, m]; omega
    have a9' := runsLe_eq rfl ha9_eq a9
    have a10 : RunsLe (pIfNE 15 (pPop1 15)
        (seqL [pClear out, repPush 14 (.bit false) 9, pIdxOf 14 out])) sa9
        (update (update st out (uBar (findCut pi x bx)))
          14 (if po = p1 + 1 then uBar (tapBase x bx + 9) else uBar (tapBase x bx + 18)))
        (51 * (N + 1) * (N + 1)) := by
      by_cases h : po = p1 + 1
      · have hfc_eq : findCut pi x bx = p1 := by simp [findCut, p1, po, h]
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runs_pIfNE_ne
            (pF := seqL [pClear out, repPush 14 (.bit false) 9, pIdxOf 14 out])
            (by simp [sa9, h]) (runs_pPop1 15 sa9))
          (by clear * -; nlinarith))
        rw [hfc_eq]; funext j; dsimp only [sa9]
        by_cases j15 : j = 15
        · subst j15; simp [h, o15.symm, s15]
        · by_cases j14 : j = 14
          · subst j14; simp [h, o14.symm]
          · by_cases jo : j = out
            · subst jo; simp only [update_of_ne o15, update_of_ne o14,
                update_self]
            · simp only [update_of_ne j15, update_of_ne j14,
                update_of_ne jo]
      · have hfc_eq : findCut pi x bx = pi.idxOf (tapBase x bx + 18) := by
          simp [findCut, p1, po, h]
        have q1 := runs_pClear out sa9
        have q2 := runs_repPush (14 : Fin 19) (.bit false) 9 (update sa9 out [])
        have h14_e2 : List.replicate 9 (Γ'.bit false) ++ uBar (tapBase x bx + 9) =
            uBar (tapBase x bx + 18) := by
          rw [uBar_rep, ← uBar_add]; congr 1; omega
        have ho11 : (11 : Fin 19) ≠ out := by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
        have ho13 : (13 : Fin 19) ≠ out := by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
        have ho18 : (18 : Fin 19) ≠ out := by rcases hwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
        have q3 := hidx out omem (tapBase x bx + 18) pi (endSt q2) he18_lt hplen hplt
          (by dsimp only [endSt, sa9]
              simp only [update_self, update_of_ne o14.symm,
                update_of_ne (by decide : (14 : Fin 19) ≠ 15), h14_e2])
          (by dsimp only [endSt, sa9]; simp [o14])
          (by dsimp only [endSt, sa9]; simp [ho11, s11])
          (by dsimp only [endSt, sa9]; simp [ho13, s13])
          (by dsimp only [endSt, sa9]; simp [o15.symm, h])
          (by dsimp only [endSt, sa9]; simp [o16.symm, s16])
          (by dsimp only [endSt, sa9]; simp [o17.symm, s17])
          (by dsimp only [endSt, sa9]; simp [ho18, s18])
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runs_pIfNE_nil (pT := pPop1 15) (by simp [sa9, h])
            (runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_one q3))))
          (by dsimp only [sa9]
              simp only [update_of_ne o15, update_self, uBar_len]
              clear * - hN10 hp1_le; nlinarith))
        rw [hfc_eq]; funext j; dsimp only [endSt, sa9]
        by_cases jo : j = out
        · subst jo; simp [o14]
        · by_cases j14 : j = 14
          · subst j14
            simp only [if_neg h, update_of_ne o14.symm, update_self,
              update_of_ne (by decide : (14 : Fin 19) ≠ 15), h14_e2]
          · by_cases j15 : j = 15
            · subst j15; simp [h, o15.symm, s15]
            · simp only [update_of_ne jo, update_of_ne j14,
                update_of_ne j15]
    have a11 := runs_pClear (14 : Fin 19) (endSt a10)
    have h14_bd : (if po = p1 + 1 then uBar (tapBase x bx + 9)
                   else uBar (tapBase x bx + 18)).length ≤ N := by split <;> simp [uBar_len] <;> omega
    refine runsLe_eq rfl ?_ (runsLe_mono
      (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3 (runsLe_seq_cons a4
        (runsLe_seq_cons a5 (runsLe_seq_cons a6 (runsLe_seq_cons a7 (runsLe_seq_cons a8
          (runsLe_seq_cons a9' (runsLe_seq_cons a10 (runsLe_seq_one a11))))))))))) ?_)
    · funext j; dsimp only [endSt]
      by_cases j14 : j = 14
      · subst j14; simp [o14.symm, s14]
      · by_cases jo : j = out
        · subst jo; simp only [update_of_ne o14, update_self]
        · simp only [update_of_ne j14, update_of_ne jo]
    · dsimp only [endSt]; simp only [update_self, List.length_replicate]
      have hxN : x < N := by dsimp [N, blkLen] at *; omega
      clear * - hN10 hxN hbx hp1_le hpo_le h14_bd; nlinarith
private lemma runs_pMinDiff : ∀ (a b acc : ℕ) (st : Fin 19 → List Γ'),
      st 7 = uBar a → st 8 = uBar b → st 3 = uBar acc → st 4 = [] →
      RunsLe (.whileNE 7 (pIfNE 8 (seqL [pPop1 7, pPop1 8, .push 3 (.bit false)])
        (pRevMove 7 4))) st
        (update (update (update (update st 7 [])
          8 (uBar (b - a))) 3 (uBar (acc + min a b))) 4 (uBar (a - b)))
        (7 * a + 5) := by
    have hrev : ∀ k, (uBar k).reverse = uBar k := fun k => by simp [uBar]
    intro a; induction a with
    | zero =>
      intro b acc st h7 h8 h3 h4
      refine runsLe_eq rfl ?_ (runsLe_while_nil 7 _ st (T := 7 * 0 + 5) h7 (by omega))
      simp only [Nat.sub_zero, Nat.zero_min, Nat.add_zero, Nat.zero_sub]
      funext j
      by_cases j4 : j = 4; · subst j4; simpa [uBar] using h4
      by_cases j3 : j = 3; · subst j3; simpa [j4] using h3
      by_cases j8 : j = 8; · subst j8; simpa [j4, j3] using h8
      by_cases j7 : j = 7; · subst j7; simpa [j4, j3, j8, uBar] using h7
      simp only [update_of_ne j4, update_of_ne j3,
        update_of_ne j8, update_of_ne j7]
    | succ a ih =>
      intro b acc st h7 h8 h3 h4
      cases b with
      | zero =>
        have br := runs_pIfNE_nil (pT := seqL [pPop1 7, pPop1 8, .push 3 (.bit false)]) h8
          (runs_pRevMove (src := (7 : Fin 19)) (dst := 4) (by decide) st)
        have wn := runsLe_while_nil (7 : Fin 19)
          (pIfNE 8 (seqL [pPop1 7, pPop1 8, .push 3 (.bit false)]) (pRevMove 7 4))
          (endSt br) (T := 1) (by simp)
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 7 _ (by simp [h7, uBar_succ]) br wn)
          (by simp [h7, uBar_len]; omega))
        funext j; dsimp only [endSt]
        by_cases j4 : j = 4
        · subst j4; simp [h7, h4, hrev]
        · by_cases j3 : j = 3
          · subst j3; simp [h3]
          · by_cases j8 : j = 8
            · subst j8; simp [h8, uBar]
            · by_cases j7 : j = 7
              · subst j7; simp
              · simp only [update_of_ne j4, update_of_ne j3,
                  update_of_ne j8, update_of_ne j7]
      | succ b =>
        have q1 := runs_pPop1 (7 : Fin 19) st; rw [h7, uBar_succ, List.tail_cons] at q1
        have q2 := runs_pPop1 (8 : Fin 19) (update st 7 (uBar a))
        rw [show update st 7 (uBar a) 8 = uBar (b + 1) from h8, uBar_succ, List.tail_cons] at q2
        have q3 := runsLe_push (3 : Fin 19) (.bit false) (endSt q2)
        have br := runs_pIfNE_ne (k := (8 : Fin 19)) (pF := pRevMove 7 4) (by simp [h8, uBar_succ])
          (runsLe_seq_cons q1 (runsLe_seq_cons q2 (runsLe_seq_one q3)))
        have hrec := ih b (acc + 1) (endSt q3) rfl rfl (by dsimp only [endSt]; simp [h3, uBar_succ]) h4
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runsLe_while_cons 7 _ (by simp [h7, uBar_succ]) br hrec) (by omega))
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ,
            show min (a + 1) (b + 1) = min a b + 1 by omega,
            show acc + 1 + min a b = acc + (min a b + 1) by omega]
        funext j; dsimp only [endSt]
        by_cases j4 : j = 4; · subst j4; simp
        by_cases j3 : j = 3; · subst j3; simp
        by_cases j8 : j = 8; · subst j8; simp
        by_cases j7 : j = 7; · subst j7; simp
        simp only [update_of_ne j4, update_of_ne j3,
          update_of_ne j8, update_of_ne j7]
private lemma hasTriple_step {m u v pu pv : ℕ} {pi : List ℕ} {used : ℕ → ℕ}
    (hbu : used u < 4) (hbv : used v < 4) (hnd : pi.Nodup)
    (htrip : ∀ w < m, ∀ bw, used w ≤ bw → bw < 4 →
      HasTriple pi (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18))
    (hpu_lt : pu + 1 < pi.length) (hpv_lt : pv + 1 < pi.length)
    (hpu_e : pi[pu] = tapBase u (used u) ∨ pi[pu] = tapBase u (used u) + 18)
    (hpu_o : pi[pu + 1] = tapBase u (used u) + 9)
    (hpv_e : pi[pv] = tapBase v (used v) ∨ pi[pv] = tapBase v (used v) + 18)
    (hpv_o : pi[pv + 1] = tapBase v (used v) + 9)
    (hto1 : 0 < min pu pv) (hsep : pu + 1 < pv ∨ pv + 1 < pu) :
    ∀ w < m, ∀ bw, (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w ≤ bw → bw < 4 →
      HasTriple (twoOpt pi (min pu pv) (max pu pv))
        (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18) := by
  intro w hw bw hbw1 hbw2
  have hnu : (w, bw) ≠ (u, used u) := by
    rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; subst h1; rw [if_pos rfl] at hbw1; omega
  have hnv : (w, bw) ≠ (v, used v) := by
    rw [ne_eq, Prod.mk.injEq]; rintro ⟨h1, h2⟩; subst h1; rw [if_pos rfl] at hbw1; omega
  have hbw0 : used w ≤ bw := Nat.le_of_add_left_le hbw1
  refine hasTriple_twoOpt hto1 (by rcases hsep with h | h <;> omega)
    (by rcases hsep with h | h <;> omega) hnd
    (htrip w hw bw hbw0 hbw2) fun x hx => ?_
  have du := tapBase_disj hnu hbw2 hbu x hx
  have dv := tapBase_disj hnv hbw2 hbv x hx
  have mu1 : pi[pu] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
    rcases hpu_e with h | h <;> rw [h] <;> simp
  have mu2 : pi[pu + 1] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
    rw [hpu_o]; simp
  have mv1 : pi[pv] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
    rcases hpv_e with h | h <;> rw [h] <;> simp
  have mv2 : pi[pv + 1] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
    rw [hpv_o]; simp
  rcases hsep with hlt | hgt
  · have eL : min pu pv = pu := Nat.min_eq_left (by omega)
    have eH : max pu pv = pv := Nat.max_eq_right (by omega)
    simp only [eL, eH]
    exact ⟨du _ mu1, du _ mu2, dv _ mv1, dv _ mv2⟩
  · have eL : min pu pv = pv := Nat.min_eq_right (by omega)
    have eH : max pu pv = pu := Nat.max_eq_left (by omega)
    simp only [eL, eH]
    exact ⟨dv _ mv1, dv _ mv2, du _ mu1, du _ mu2⟩
private lemma edgeBody_bound {u v C N uu uv pu pv a b lM lL : ℕ}
    (h1 : a ≤ N) (h2 : b ≤ N) (h3 : 2000 * C ≤ 10 * N) (h4 : u < N) (h5 : v < N)
    (h6 : uu ≤ 4) (h7 : uv ≤ 4) (h8 : pu < N) (h9 : pv < N)
    (hM : lM ≤ N * (N + 1)) (hL : lL ≤ N * (N + 1)) :
    (6 * u + 6 + (6 * v + 6 + (2000 * C + 50 + (2000 * C + 50 +
      (160 * (N + 1) * (N + 1) + (160 * (N + 1) * (N + 1) +
        (2 * u + 1 + (2 * v + 1 + (2 * uu + 1 + (2 * uv + 1 +
          (7 * pu + 5 + (3 * (pv - pu) + 1 + (1 +
            (a * (6 * N + 10) + 1 + (b * (6 * N + 10) + 1 +
              (8 * lM + 1 + (8 * lM + 1 + (8 * lL + 1 + 0)))))))))))))))))) ≤
    399 * (N + 1) * (N + 1) := by
  have : pv - pu ≤ N := by omega
  nlinarith
private lemma pEdgeBody_run (C : ℕ) (hC1 : 1 ≤ C) (u v : ℕ) (xs : List (ℕ × ℕ))
    (pi : List ℕ) (used : ℕ → ℕ) (st : Fin 19 → List Γ')
    (hu : u < 6 * C) (hv : v < 6 * C) (huv : u ≠ v)
    (hplen : pi.length = 1 + blkLen * (6 * C))
    (hplt : ∀ z ∈ pi, z < 1 + blkLen * (6 * C))
    (hus4 : ∀ w < 6 * C, used w ≤ 4) (hbu : used u < 4) (hbv : used v < 4)
    (hpu_lt : findCut pi u (used u) + 1 < pi.length)
    (hpv_lt : findCut pi v (used v) + 1 < pi.length)
    (hsep : findCut pi u (used u) + 1 < findCut pi v (used v) ∨
            findCut pi v (used v) + 1 < findCut pi u (used u))
    (s9 : st 9 = uBar C)
    (s10 : st 10 = (((u, v) :: xs).flatMap fun e => [e.1, e.2]).flatMap uTok)
    (s11 : st 11 = pi.flatMap uTok)
    (s12 : st 12 = ((List.range (6 * C)).map used).flatMap uTok)
    (sr : ∀ k : Fin 19, k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 → st k = []) :
    let N := 1 + blkLen * (6 * C)
    let pLo := min (findCut pi u (used u)) (findCut pi v (used v))
    let pHi := max (findCut pi u (used u)) (findCut pi v (used v))
    let used' := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w
    ∃ st' : Fin 19 → List Γ',
      st' 9 = uBar C ∧ st' 10 = (xs.flatMap fun e => [e.1, e.2]).flatMap uTok ∧
      st' 11 = (twoOpt pi pLo pHi).flatMap uTok ∧
      st' 12 = ((List.range (6 * C)).map used').flatMap uTok ∧
      (∀ k : Fin 19, k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 → st' k = []) ∧
      RunsLe (seqL [pReadTok 10 3 16 18, pReadTok 10 4 16 18,
        pReadIncUsed 3 5, pReadIncUsed 4 6, pFindCut 3 5 7, pFindCut 4 6 8,
        pClear 3, pClear 4, pClear 5, pClear 6,
        .whileNE 7 (pIfNE 8 (seqL [pPop1 7, pPop1 8, .push 3 (.bit false)]) (pRevMove 7 4)),
        pRevMove 8 4, .push 3 (.bit false),
        .whileNE 3 (.seq (pPop1 3) (pMoveTok 11 13 16 18)),
        .whileNE 4 (.seq (pPop1 4) (pMoveTok 11 14 16 18)),
        pRevToks 14 15 16 18, pRevToks 15 11 16 18, pRevToks 13 11 16 18]) st st'
        (399 * (N + 1) * (N + 1)) := by
  set m := 6 * C; set N := 1 + blkLen * m
  set pu := findCut pi u (used u); set pv := findCut pi v (used v)
  let pLo := min pu pv; let pHi := max pu pv
  have z : ∀ k : Fin 19, k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 → st k = [] := sr
  have hriu := runs_pReadIncUsed C; have hfc := runs_pFindCut C hC1; have hmdW := runs_pMinDiff
  have b1 := runs_pReadTok (src := (10 : Fin 19)) (dst := 3) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (s := st)
    (bs := List.replicate u false)
    (rest := uTok v ++ (xs.flatMap fun e => [e.1, e.2]).flatMap uTok)
    (by simpa [uTok, List.append_assoc] using s10)
    (z 3 (by decide) (by decide) (by decide) (by decide))
    (z 16 (by decide) (by decide) (by decide) (by decide))
    (z 18 (by decide) (by decide) (by decide) (by decide))
  have b2 := runs_pReadTok (src := (10 : Fin 19)) (dst := 4) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt b1)
    (bs := List.replicate v false) (rest := (xs.flatMap fun e => [e.1, e.2]).flatMap uTok)
    rfl (z 4 (by decide) (by decide) (by decide) (by decide))
    (z 16 (by decide) (by decide) (by decide) (by decide))
    (z 18 (by decide) (by decide) (by decide) (by decide))
  let used1 := fun w => (if w = u then 1 else 0) + used w
  let used' := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w
  have hus1 : ∀ w < m, used1 w ≤ 4 := fun w hw => by
    dsimp only [used1]
    by_cases h : w = u
    · subst h; rw [if_pos rfl]; omega
    · rw [if_neg h, Nat.zero_add]; exact hus4 w hw
  have z13 := z 13 (by decide) (by decide) (by decide) (by decide)
  have z14 := z 14 (by decide) (by decide) (by decide) (by decide)
  have z15 := z 15 (by decide) (by decide) (by decide) (by decide)
  have z16 := z 16 (by decide) (by decide) (by decide) (by decide)
  have z17 := z 17 (by decide) (by decide) (by decide) (by decide)
  have z18 := z 18 (by decide) (by decide) (by decide) (by decide)
  have b3 := hriu 3 5 (by simp) (by simp) u used (endSt b2) hu hus4 rfl
    (z 5 (by decide) (by decide) (by decide) (by decide)) s12 z13 z15 z16 z18
  have b4 := hriu 4 6 (by simp) (by simp) v used1 (endSt b3) hv hus1 rfl
    (z 6 (by decide) (by decide) (by decide) (by decide)) rfl z13 z15 z16 z18
  have hused1_v : used1 v = used v := by simp [used1, Ne.symm huv]
  have hused'_eq : (fun w => (if w = v then 1 else 0) + used1 w) = used' := by
    funext w; dsimp [used1, used']; omega
  rw [hused1_v, hused'_eq] at b4
  have b5 := hfc 3 5 7 (Or.inl ⟨rfl, rfl, rfl⟩) u (used u) pi (endSt b4) hu hbu hplen hplt
    rfl rfl (z 7 (by decide) (by decide) (by decide) (by decide))
    (z 2 (by decide) (by decide) (by decide) (by decide)) s11 z13 z14 z15 z16 z17 z18
  have b6 := hfc 4 6 8 (Or.inr ⟨rfl, rfl, rfl⟩) v (used v) pi (endSt b5) hv hbv hplen hplt
    rfl rfl (z 8 (by decide) (by decide) (by decide) (by decide))
    (z 2 (by decide) (by decide) (by decide) (by decide)) s11 z13 z14 z15 z16 z17 z18
  have b7 := runs_pClear (3 : Fin 19) (endSt b6)
  have b8 := runs_pClear (4 : Fin 19) (endSt b7)
  have b9 := runs_pClear (5 : Fin 19) (endSt b8)
  have b10 := runs_pClear (6 : Fin 19) (endSt b9)
  let sb10 := update (update (update (update st
    10 ((xs.flatMap fun e => [e.1, e.2]).flatMap uTok))
    12 (((List.range m).map used').flatMap uTok))
    7 (uBar pu)) 8 (uBar pv)
  have hb10_eq : endSt b10 = sb10 := by
    funext k; dsimp only [endSt, sb10]
    have uo : ∀ {i j : Fin 19} (h : i ≠ j) (f : Fin 19 → List Γ') (v : List Γ'),
        update f j v i = f i := fun h f v => update_of_ne h v f
    by_cases k6 : k = 6; · subst k6; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo, z 6 (by decide) (by decide) (by decide) (by decide)]
    by_cases k5 : k = 5; · subst k5; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo, z 5 (by decide) (by decide) (by decide) (by decide)]
    by_cases k4 : k = 4; · subst k4; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo, z 4 (by decide) (by decide) (by decide) (by decide)]
    by_cases k3 : k = 3; · subst k3; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo, z 3 (by decide) (by decide) (by decide) (by decide)]
    by_cases k8 : k = 8; · subst k8; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo]; rfl
    by_cases k7 : k = 7; · subst k7; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo]; rfl
    by_cases k12 : k = 12; · subst k12; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo]; rfl
    by_cases k10 : k = 10; · subst k10; simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, uo]
    simp only [update_of_ne k6, update_of_ne k5, update_of_ne k4,
      update_of_ne k3, update_of_ne k8, update_of_ne k7,
      update_of_ne k12, update_of_ne k10]
  have b10' := runsLe_eq rfl hb10_eq b10
  have b11 := hmdW pu pv 0 sb10 rfl rfl (z 3 (by decide) (by decide) (by decide) (by decide))
    (z 4 (by decide) (by decide) (by decide) (by decide))
  have b12 := runs_pRevMove (src := (8 : Fin 19)) (dst := 4) (by decide) (endSt b11)
  have hdiff_eq : (uBar (pv - pu)).reverse ++ uBar (pu - pv) = uBar (pHi - pLo) := by
    have : (uBar (pv - pu)).reverse = uBar (pv - pu) := by simp [uBar]
    rw [this, ← uBar_add]; congr 1; dsimp [pLo, pHi]; omega
  have b13 := runsLe_push (3 : Fin 19) (.bit false) (endSt b12)
  have b14 := runs_pMoveKToks 3 11 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pLo + 1) pi N (endSt b13) (by omega) (fun x hx => le_of_lt (hplt x hx))
    (by dsimp only [endSt]; simp [uBar_succ, pLo]) s11 z16 z18
  have b15 := runs_pMoveKToks 4 11 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pHi - pLo) (pi.drop (pLo + 1)) N (endSt b14) (by simp; omega)
    (fun x hx => le_of_lt (hplt x (List.mem_of_mem_drop hx)))
    (by dsimp only [endSt]; simp [hdiff_eq]) rfl z16 z18
  let M := (pi.drop (pLo + 1)).take (pHi - pLo)
  have b16 := runs_pRevToks (src := (14 : Fin 19)) (dst := 15) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt b15)
    (tss := M.reverse.map (fun x => List.replicate x false))
    (by dsimp only [endSt, sb10]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, z14, List.append_nil, M, flat_uTok_eq]) z16 z18
  have b17 := runs_pRevToks (src := (15 : Fin 19)) (dst := 11) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt b16)
    (tss := M.map (fun x => List.replicate x false))
    (by dsimp only [endSt, sb10]; simp [← List.map_reverse, z15]) z16 z18
  have b18 := runs_pRevToks (src := (13 : Fin 19)) (dst := 11) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt b17)
    (tss := (pi.take (pLo + 1)).reverse.map (fun x => List.replicate x false))
    (by dsimp only [endSt, sb10]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
          z13, List.append_nil, flat_uTok_eq]) z16 z18
  have bseq := runsLe_seq_cons b1 (runsLe_seq_cons b2 (runsLe_seq_cons b3
    (runsLe_seq_cons b4 (runsLe_seq_cons b5 (runsLe_seq_cons b6 (runsLe_seq_cons b7
      (runsLe_seq_cons b8 (runsLe_seq_cons b9 (runsLe_seq_cons b10' (runsLe_seq_cons b11
        (runsLe_seq_cons b12 (runsLe_seq_cons b13 (runsLe_seq_cons b14 (runsLe_seq_cons b15
          (runsLe_seq_cons b16 (runsLe_seq_cons b17 (runsLe_seq_one b18)))))))))))))))))
  have hto_eq : ((pi.take (pLo + 1)).reverse.map (fun x => List.replicate x false)).reverse.flatMap bTok ++
      ((M.map (fun x => List.replicate x false)).reverse.flatMap bTok ++
        ((pi.drop (pLo + 1)).drop (pHi - pLo)).flatMap uTok) =
      (twoOpt pi pLo pHi).flatMap uTok := by
    simp only [← List.map_reverse, List.reverse_reverse, ← flat_uTok_eq, List.drop_drop,
      show pLo + 1 + (pHi - pLo) = pHi + 1 by omega, twoOpt, M, List.flatMap_append,
      List.append_assoc]
  have hM_fl : (M.flatMap uTok).length ≤ N * (N + 1) :=
    le_trans (flat_uTok_bound (M := N) fun x hx =>
      le_of_lt (hplt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))))
      (Nat.mul_le_mul_right _ (by simp [M]; omega))
  have hL1_fl : ((pi.take (pLo + 1)).flatMap uTok).length ≤ N * (N + 1) :=
    le_trans (flat_uTok_bound (M := N) fun x hx => le_of_lt (hplt x (List.mem_of_mem_take hx)))
      (Nat.mul_le_mul_right _ (by simp; omega))
  have hstep_b := edgeBody_bound (u := u) (v := v) (C := C) (N := N)
    (uu := used u) (uv := used v) (pu := pu) (pv := pv) (a := pLo + 1) (b := pHi - pLo)
    (lM := (M.flatMap uTok).length) (lL := ((pi.take (pLo + 1)).flatMap uTok).length)
    (by omega) (by omega) (by dsimp [N, blkLen, m]; omega)
    (by dsimp [N, blkLen]; omega) (by dsimp [N, blkLen]; omega)
    (le_of_lt hbu) (le_of_lt hbv) (by omega) (by omega) hM_fl hL1_fl
  refine ⟨endSt b18, s9, rfl, by dsimp only [endSt]; simpa only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne] using hto_eq, rfl, fun k a b c d => by
    dsimp only [endSt, sb10]
    by_cases k13 : k = 13; · subst k13; simp
    by_cases k15 : k = 15; · subst k15; simp
    by_cases k14 : k = 14; · subst k14; simp
    by_cases k4 : k = 4; · subst k4; simp
    by_cases k3 : k = 3; · subst k3; simp
    by_cases k8 : k = 8; · subst k8; simp
    by_cases k7 : k = 7; · subst k7; simp
    simp only [update_of_ne k13, update_of_ne k15, update_of_ne k14,
      update_of_ne k4, update_of_ne k3, update_of_ne k8,
      update_of_ne k7, update_of_ne b, update_of_ne c,
      update_of_ne d]
    exact sr k a b c d, runsLe_mono bseq ?_⟩
  have hrlen : ∀ (xs : List ℕ), (xs.reverse.flatMap uTok).length = (xs.flatMap uTok).length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_append, ih, Nat.add_comm]

  refine le_trans (le_of_eq ?_) hstep_b
  dsimp only [endSt, sb10]
  simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
    z13, z14, z15, List.append_nil, ← List.map_reverse, List.reverse_reverse,
    ← flat_uTok_eq, hrlen, M, uBar_len, List.length_map, List.length_replicate]; rfl
private lemma runs_pPhase5 (C L : ℕ) (hC1 : 1 ≤ C) (hCL : C ≤ 2 * L)
    (es : List (ℕ × ℕ)) (hes_l : es.length = 9 * C)
    (he_ok : ∀ e ∈ es, e.1 < 6 * C ∧ e.2 < 6 * C ∧ e.1 ≠ e.2)
    (hdeg : ∀ w < 6 * C, edgeDeg es w ≤ 4) :
    let m := 6 * C
    RunsLe pPhase5
      (mkS [(9, uBar C), (10, (es.flatMap fun e => [e.1, e.2]).flatMap uTok),
            (11, (initPi m).flatMap uTok),
            (12, ((List.range m).map (fun _ => 0)).flatMap uTok)])
      (mkS [(9, uBar C), (11, (applyEdges (initPi m) (fun _ => 0) es).flatMap uTok)])
      (57000000000 * (L + 1) ^ 3) := by
  set m := 6 * C
  set N := 1 + blkLen * m
  have hN_le : N ≤ 1404 * C + 1 := by dsimp [N, blkLen, m]; omega
  have hriu := runs_pReadIncUsed C
  have hidx := runs_pIdxOf N
  have hfc := runs_pFindCut C hC1
  have hmdW := runs_pMinDiff
  have heloop : ∀ (xs : List (ℕ × ℕ)) (pi : List ℕ) (used : ℕ → ℕ) (st : Fin 19 → List Γ'),
      pi.length = N → pi.Perm (List.range N) →
      (∀ e ∈ xs, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) →
      (∀ w < m, used w + edgeDeg xs w ≤ 4) →
      (∀ w < m, ∀ bw, used w ≤ bw → bw < 4 →
        HasTriple pi (tapBase w bw) (tapBase w bw + 9) (tapBase w bw + 18)) →
      st 9 = uBar C →
      st 10 = (xs.flatMap fun e => [e.1, e.2]).flatMap uTok →
      st 11 = pi.flatMap uTok →
      st 12 = ((List.range m).map used).flatMap uTok →
      (∀ k : Fin 19, k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 12 → st k = []) →
      ∃ usedF : ℕ → ℕ, (∀ w < m, usedF w ≤ 4) ∧
        RunsLe (.whileNE 10 (seqL [pReadTok 10 3 16 18, pReadTok 10 4 16 18,
          pReadIncUsed 3 5, pReadIncUsed 4 6,
          pFindCut 3 5 7, pFindCut 4 6 8,
          pClear 3, pClear 4, pClear 5, pClear 6,
          .whileNE 7 (pIfNE 8 (seqL [pPop1 7, pPop1 8, .push 3 (.bit false)]) (pRevMove 7 4)),
          pRevMove 8 4, .push 3 (.bit false),
          .whileNE 3 (.seq (pPop1 3) (pMoveTok 11 13 16 18)),
          .whileNE 4 (.seq (pPop1 4) (pMoveTok 11 14 16 18)),
          pRevToks 14 15 16 18, pRevToks 15 11 16 18, pRevToks 13 11 16 18])) st
          (mkS [(9, uBar C), (11, (applyEdges pi used xs).flatMap uTok),
                (12, ((List.range m).map usedF).flatMap uTok)])
          (xs.length * (400 * (N + 1) * (N + 1)) + 1) := by
    intro xs; induction xs with
    | nil =>
      intro pi used st _ _ _ hdu _ s9 s10 s11 s12 sr
      refine ⟨used, fun w hw => by have := hdu w hw; simp [edgeDeg] at this; omega,
        runsLe_eq rfl ?_ (runsLe_while_nil 10 _ st s10)⟩
      funext j; dsimp only [applyEdges, mkS]
      by_cases j9 : j = 9; · subst j9; simpa using s9
      by_cases j11 : j = 11; · subst j11; simpa [j9] using s11
      by_cases j12 : j = 12; · subst j12; simpa [j9, j11] using s12
      rw [if_neg j9, if_neg j11, if_neg j12]
      by_cases j10 : j = 10; · subst j10; simpa using s10
      exact sr j j9 j10 j11 j12
    | cons e xs ih =>
      rcases e with ⟨u, v⟩
      intro pi used st hplen hperm hok hdu htrip s9 s10 s11 s12 sr
      obtain ⟨hu, hv, huv⟩ := hok (u, v) List.mem_cons_self
      have hplt : ∀ z ∈ pi, z < N := fun z hz => List.mem_range.mp (hperm.subset hz)
      have hus4 : ∀ w < m, used w ≤ 4 := fun w hw => le_trans (Nat.le_add_right _ _) (hdu w hw)
      have hbu : used u < 4 := by
        have := hdu u hu; simp only [edgeDeg, List.countP_cons, beq_self_eq_true, ↓reduceIte] at this; omega
      have hbv : used v < 4 := by
        have := hdu v hv; simp only [edgeDeg, List.countP_cons, beq_self_eq_true, ↓reduceIte] at this; omega
      have hnd : pi.Nodup := hperm.nodup_iff.mpr List.nodup_range
      set pu := findCut pi u (used u)
      set pv := findCut pi v (used v)
      obtain ⟨hpu_lt, hpu_pos, _, hpu_e, hpu_o⟩ := findCut_spec hnd (htrip u hu (used u) le_rfl hbu)
      obtain ⟨hpv_lt, hpv_pos, _, hpv_e, hpv_o⟩ := findCut_spec hnd (htrip v hv (used v) le_rfl hbv)
      have hsep : pu + 1 < pv ∨ pv + 1 < pu := by
        have hdis := tapBase_disj (w1 := u) (b1 := used u) (w2 := v) (b2 := used v)
          (fun h => huv (congrArg Prod.fst h)) hbu hbv
        have m1 : pi[pu] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
          rcases hpu_e with h | h <;> rw [h] <;> simp
        have m2 : pi[pu + 1] ∈ ([tapBase u (used u), tapBase u (used u) + 9, tapBase u (used u) + 18] : List ℕ) := by
          rw [hpu_o]; simp
        have n1 : pi[pv] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
          rcases hpv_e with h | h <;> rw [h] <;> simp
        have n2 : pi[pv + 1] ∈ ([tapBase v (used v), tapBase v (used v) + 9, tapBase v (used v) + 18] : List ℕ) := by
          rw [hpv_o]; simp
        have : pu ≠ pv := fun h => hdis _ m1 _ n1 (by simp only [h])
        have : pu + 1 ≠ pv := fun h => hdis _ m2 _ n1 (by simp only [h])
        have : pu ≠ pv + 1 := fun h => hdis _ m1 _ n2 (by simp only [h])
        omega
      set pLo := min pu pv; set pHi := max pu pv
      let used' := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0) + used w
      obtain ⟨st', t9, t10, t11, t12, tr, bseq⟩ := pEdgeBody_run C hC1 u v xs pi used st
        hu hv huv hplen hplt hus4 hbu hbv hpu_lt hpv_lt hsep s9 s10 s11 s12 sr
      obtain ⟨hlen1, hperm1, _⟩ := twoOpt_props (pi := pi) (pu := pLo) (pv := pHi)
        (by omega) (by omega) (by omega)
      have hdu' : ∀ w < m, used' w + edgeDeg xs w ≤ 4 := by
        intro w hw; have hdw := hdu w hw
        simp only [used', edgeDeg, List.countP_cons] at hdw ⊢
        have cu : (if (u == w) = true then 1 else 0) = (if w = u then 1 else 0) := by
          by_cases h : w = u
          · rw [if_pos (beq_iff_eq.mpr h.symm), if_pos h]
          · rw [if_neg (fun e => h (beq_iff_eq.mp e).symm), if_neg h]
        have cv : (if (v == w) = true then 1 else 0) = (if w = v then 1 else 0) := by
          by_cases h : w = v
          · rw [if_pos (beq_iff_eq.mpr h.symm), if_pos h]
          · rw [if_neg (fun e => h (beq_iff_eq.mp e).symm), if_neg h]
        omega
      have htrip' := hasTriple_step hbu hbv hnd htrip hpu_lt hpv_lt hpu_e hpu_o hpv_e hpv_o (by omega) hsep
      obtain ⟨usedF, husF, hrec⟩ := ih (twoOpt pi pLo pHi) used' st' (hlen1.trans hplen)
        (hperm1.trans hperm) (fun e he => hok e (List.mem_cons_of_mem _ he)) hdu' htrip'
        t9 t10 t11 t12 tr
      refine ⟨usedF, husF, runsLe_eq rfl rfl (runsLe_mono
        (runsLe_while_cons 10 _ (by simp [s10, uTok, bTok]) bseq hrec)
        (by
          have hgoal : ∀ (M a : ℕ), 0 < M →
              1 + 399 * M * M + (a * (400 * M * M) + 1) ≤ (a + 1) * (400 * M * M) + 1 :=
            fun M a hM => by have := Nat.mul_pos hM hM; nlinarith
          exact hgoal (N + 1) xs.length (Nat.succ_pos N)))⟩
  obtain ⟨hi_len, hi_perm, _, _, hi_trip⟩ := initPi_props m (by omega)
  let s05 := mkS [(9, uBar C), (10, (es.flatMap fun e => [e.1, e.2]).flatMap uTok),
    (11, (initPi m).flatMap uTok), (12, ((List.range m).map (fun _ => 0)).flatMap uTok)]
  obtain ⟨usedF, husF, r1⟩ := heloop es (initPi m) (fun _ => 0) s05 hi_len hi_perm he_ok
    (by simpa using hdeg) (fun w hw bw _ hbw => hi_trip w hw bw hbw) rfl rfl rfl rfl
    (fun k a b c d => by dsimp only [s05, mkS]; rw [if_neg a, if_neg b, if_neg c, if_neg d])
  have r2 := runs_pClear (12 : Fin 19) (endSt r1)
  have h12_f : (((List.range m).map usedF).flatMap uTok).length ≤ m * 5 :=
    le_trans (flat_uTok_bound (M := 4) fun v hv => by
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩; exact husF w (List.mem_range.mp hw))
      (by simp)
  refine runsLe_eq rfl ?_ (runsLe_mono (runsLe_seq_cons r1 (runsLe_seq_one r2)) ?_)
  · funext j; dsimp only [endSt, mkS]
    by_cases j12 : j = 12; · subst j12; simp
    by_cases j9 : j = 9; · subst j9; simp
    by_cases j11 : j = 11; · subst j11; simp
    simp only [update_of_ne j12, if_neg j9, if_neg j11, if_neg j12]
  · have hN2 : N + 1 ≤ 2810 * (L + 1) := by omega
    have h9C : es.length ≤ 18 * (L + 1) := by omega
    have hk : (endSt r1 12).length ≤ 60 * (L + 1) := le_trans h12_f (by dsimp [m]; omega)
    have hprod : es.length * (400 * (N + 1) * (N + 1)) ≤ 56851920000 * (L + 1) ^ 3 :=
      le_trans (Nat.mul_le_mul h9C (Nat.mul_le_mul (Nat.mul_le_mul_left 400 hN2) hN2))
        (le_of_eq (by ring))
    have hc1 : L + 1 ≤ (L + 1) ^ 3 := by nlinarith [sq_nonneg L]
    have hc0 : 1 ≤ (L + 1) ^ 3 := le_trans (Nat.succ_pos L) hc1
    exact le_trans (Nat.add_le_add (Nat.succ_le_succ hprod)
      (Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hk)) 0)) (by omega)
private lemma runs_pPhase6 (C L : ℕ) (hCL : C ≤ 2 * L) (piL : List ℕ)
    (hplen : piL.length = 1 + blkLen * (6 * C))
    (hplt : ∀ x ∈ piL, x < 1 + blkLen * (6 * C)) :
    RunsLe pPhase6
      (mkS [(9, uBar C), (11, piL.flatMap uTok)])
      (fun k => if k = 1 then
        OMA.S_mo_419290.encodeNat (1 + blkLen * (6 * C)) ++
          piL.flatMap OMA.S_mo_419290.encodeNat ++
          OMA.S_mo_419290.encodeNat (7 * C) else [])
      (500000000000 * (L + 1) ^ 3) := by
  set N := 1 + blkLen * (6 * C)
  have hN_eq : N = 1 + 234 * (6 * C) := rfl
  have hN_bd : N + 1 ≤ 2810 * (L + 1) := by omega
  let s0 := mkS [(9, uBar C), (11, piL.flatMap uTok)]
  have a1 := runs_pScaleBar 7 (src := (9 : Fin 19)) (dst := 3) (cnt := 16) (tmp := 17)
    (by decide) (by decide) (by decide) (by decide) (s := s0) rfl rfl rfl
  rw [show s0 3 = [] from rfl, List.append_nil] at a1
  have a2 := runs_pBarToEnc (bar := (3 : Fin 19)) (dst := 1) (bits := 15) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (s := endSt a1) rfl rfl rfl rfl
  rw [show endSt a1 1 = [] from rfl, List.append_nil] at a2
  have a3 := runs_pRevToks (src := (11 : Fin 19)) (dst := 13) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s := endSt a2)
    (tss := piL.map (fun x => List.replicate x false)) (by simp [s0, mkS, flat_uTok_eq]) rfl rfl
  have hencLoop : ∀ (rs : List ℕ) (st : Fin 19 → List Γ'),
      (∀ x ∈ rs, x < N) →
      st 13 = rs.flatMap uTok → st 3 = [] → st 15 = [] → st 16 = [] → st 18 = [] →
      RunsLe (.whileNE 13 (.seq (pReadTok 13 3 16 18) (pBarToEnc 3 1 15 16 18))) st
        (update (update st 13 [])
          1 (rs.reverse.flatMap OMA.S_mo_419290.encodeNat ++ st 1))
        (rs.length * (14 * (N + 1) * (N + 1)) + 1) := by
    intro rs; induction rs with
    | nil =>
      intro st _ h13 _ _ _ _
      refine runsLe_eq rfl ?_ (runsLe_while_nil 13 _ st h13)
      funext j; fin_cases j <;> simp_all [update]
    | cons x rs ih =>
      intro st hlt h13 h3 h15 h16 h18
      have hx : x < N := hlt x List.mem_cons_self
      have q1 := runs_pReadTok (src := (13 : Fin 19)) (dst := 3) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide) (s := st)
        (bs := List.replicate x false) (rest := rs.flatMap uTok)
        (by simpa [uTok] using h13) h3 h16 h18
      have q2 := runs_pBarToEnc (bar := (3 : Fin 19)) (dst := 1) (bits := 15) (tmp := 16) (fl := 18)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (s := endSt q1) rfl h15 h16 h18
      have hrec := ih (endSt q2) (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) rfl rfl h15 h16 h18
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runsLe_while_cons 13 _ (by simp [h13, uTok, bTok]) (runsLe_seq q1 q2) hrec)
        (by simp only [List.length_replicate, List.length_cons, Nat.add_one_mul]; nlinarith))
      funext j; fin_cases j <;>
        simp [h3, update, List.reverse_cons, List.flatMap_append, List.append_assoc]
  have a4 := hencLoop piL.reverse (endSt a3) (fun x hx => hplt x (List.mem_reverse.mp hx))
    (by dsimp only [endSt, s0, mkS]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, ↓reduceIte, List.append_nil, ← List.map_reverse, ← flat_uTok_eq])
    rfl rfl rfl rfl
  rw [List.reverse_reverse] at a4
  have a5 := runs_pScaleBar 6 (src := (9 : Fin 19)) (dst := 2) (cnt := 16) (tmp := 17)
    (by decide) (by decide) (by decide) (by decide) (s := endSt a4) rfl rfl rfl
  have a6 := runs_pScale234 (src := (2 : Fin 19)) (dst := 3) (cnt := 16) (c2 := 17) (tmp := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (s := endSt a5) (x := 6 * C)
    (by dsimp only [endSt, s0, mkS]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, ↓reduceIte, List.append_nil]) rfl rfl rfl
  have a7 := runsLe_push (3 : Fin 19) (.bit false) (endSt a6)
  have h3_N : .bit false :: (uBar (234 * (6 * C)) ++ []) = uBar N := by
    rw [List.append_nil, ← uBar_succ, hN_eq, Nat.add_comm]
  have a8 := runs_pBarToEnc (bar := (3 : Fin 19)) (dst := 1) (bits := 15) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (s := endSt a7) (x := N)
    (by dsimp only [endSt, s0, mkS]
        simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne, h3_N]) rfl rfl rfl
  have a9 := runs_pClearAll (1 : Fin 19) (endSt a8)
  have hpi_fl : (piL.flatMap uTok).length ≤ N * (N + 1) := by
    have := flat_uTok_bound (M := N) (fun x hx => le_of_lt (hplt x hx)); rwa [hplen] at this
  have hout_l : (OMA.S_mo_419290.encodeNat N ++
      (piL.flatMap OMA.S_mo_419290.encodeNat ++ OMA.S_mo_419290.encodeNat (7 * C))).length ≤
      N * (N + 1) + N + 7 * C + 4 := by
    have h1 : (OMA.S_mo_419290.encodeNat N).length ≤ N + 1 := by
      simp [OMA.S_mo_419290.encodeNat]; exact encNat_len_le N
    have h2 : (OMA.S_mo_419290.encodeNat (7 * C)).length ≤ 7 * C + 1 := by
      simp [OMA.S_mo_419290.encodeNat]; exact encNat_len_le (7 * C)
    have h3 : (piL.flatMap OMA.S_mo_419290.encodeNat).length ≤ N * (N + 1) := by
      have : ∀ xs : List ℕ, (∀ x ∈ xs, x < N) →
          (xs.flatMap OMA.S_mo_419290.encodeNat).length ≤ xs.length * (N + 1) := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          intro h; have hx := le_trans (encNat_len_le x) (le_of_lt (h x List.mem_cons_self))
          have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          have hxl : (OMA.S_mo_419290.encodeNat x).length =
              (Computability.encodeNat x).length + 1 := by simp [OMA.S_mo_419290.encodeNat]
          rw [List.flatMap_cons, List.length_append, hxl, List.length_cons, Nat.add_one_mul]
          clear * - hx hi; omega
      simpa [hplen] using this piL hplt
    simp only [List.length_append]; omega
  refine runsLe_eq rfl ?_ (runsLe_mono
    (runsLe_seq_cons a1 (runsLe_seq_cons a2 (runsLe_seq_cons a3 (runsLe_seq_cons a4
      (runsLe_seq_cons a5 (runsLe_seq_cons a6 (runsLe_seq_cons a7
        (runsLe_seq_cons a8 (runsLe_seq_one a9))))))))) ?_)
  · funext j; dsimp only [endSt]
    by_cases hj : j = 1 <;> simp [hj, List.append_assoc]
  · have hsum_le : (∑ k : Fin 19, (2 * (endSt a8 k).length + 1)) ≤
        2 * (N * (N + 1) + N + 7 * C + 4) + 14 * C + 25 := by
      have hkl : ∀ k : Fin 19, (endSt a8 k).length ≤
          (if k = 1 then N * (N + 1) + N + 7 * C + 4
           else if k = 2 then 6 * C else if k = 9 then C else 0) := fun k => by
        by_cases k1 : k = 1
        · subst k1; dsimp only [endSt]
          simpa only [↓reduceIte, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne,
            update_self, List.append_assoc] using hout_l
        · by_cases k2 : k = 2
          · subst k2; dsimp only [endSt, s0, mkS]
            simp [uBar_len]
          · by_cases k9 : k = 9
            · subst k9; dsimp only [endSt, s0, mkS]; simp [uBar_len]
            · have hz : endSt a8 k = [] := by
                dsimp only [endSt, s0, mkS]
                by_cases k3 : k = 3; · subst k3; simp
                by_cases k11 : k = 11; · subst k11; simp
                by_cases k13 : k = 13; · subst k13; simp
                simp [k1, k2, k3, k9, k11, k13]
              rw [hz]; simp [k1, k2, k9]
      refine le_trans (Finset.sum_le_sum fun k _ =>
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hkl k)) 1) ?_
      clear * -
      have hexp : ∀ f : Fin 19 → ℕ, (∑ k : Fin 19, f k) =
          f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
            (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 +
              (f 18 + 0)))))))))))))))))) := fun f => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
      rw [hexp]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega
    have ha2_11 : (endSt a2 11).length ≤ N * (N + 1) := by
      have : endSt a2 11 = piL.flatMap uTok := rfl
      rw [this]; exact hpi_fl
    have hprod : N * (14 * (N + 1) * (N + 1)) ≤
        2810 * (L + 1) * (14 * (2810 * (L + 1)) * (2810 * (L + 1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left 14 hN_bd) hN_bd)
    have hN2 : (N + 1) * (N + 1) ≤ (2810 * (L + 1)) * (2810 * (L + 1)) :=
      Nat.mul_le_mul hN_bd hN_bd
    have htm6 : ∀ (la2 prl sa8 : ℕ),
        la2 ≤ N * (N + 1) → prl = N → sa8 ≤ 2 * (N * (N + 1) + N + 7 * C + 4) + 14 * C + 25 →
        (7 + 9) * C + 3 + (12 * (7 * C + 1) * (7 * C + 1) +
          (8 * la2 + 1 + (prl * (14 * (N + 1) * (N + 1)) + 1 +
            ((6 + 9) * C + 3 + (330 * (6 * C) + 3 +
              (1 + (12 * (N + 1) * (N + 1) + (sa8 + 0)))))))) ≤
          500000000000 * (L + 1) ^ 3 := by
      clear * - hCL hN_bd hprod hN2
      rintro la2 _ sa8 h1 rfl h3; nlinarith [sq_nonneg L]
    exact htm6 (endSt a2 11).length piL.reverse.length _ ha2_11
      (by rw [List.length_reverse, hplen]) hsum_le
theorem taskNPHard_proof : TaskNPHard := by
  refine ⟨reduceCNF, ?_, reduceCNF_correct⟩
  refine Prog.toPolyTime (0 : Fin 19) (1 : Fin 19) reduceProg encodeCNF encodeInstance reduceCNF
    (Polynomial.C 600000000000 * (Polynomial.X + 2) ^ 3) ?_
  intro formula
  set L := (encodeCNF formula).length
  let s0 : Fin 19 → List Γ' := fun k => if k = 0 then encodeCNF formula else []
  have hfl_le : (Computability.encodeNat formula.length).length ≤ L := by
    simp [L, encodeCNF, encodeList, OMA.S_mo_419290.encodeNat]
  have r0 := runs_pReadTok (src := (0 : Fin 19)) (dst := 2) (tmp := 16) (fl := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (s := s0) (bs := Computability.encodeNat formula.length) (rest := formula.flatMap encCl)
    (by simp only [s0, ↓reduceIte, encodeCNF, encodeList, encodeNat_eq_bTok]; rfl) rfl rfl rfl
  set s1 := update (update s0 0 (formula.flatMap encCl))
    2 ((Computability.encodeNat formula.length).map .bit)
  let sFin : Fin 19 → List Γ' := fun k => if k = 1 then encodeInstance (reduceCNF formula) else []
  have rmain : RunsLe (pIfNE 2
      (.seq pPhase2a (pIfNE 5
        (.seq (pClearAll 19 1) (pPushList 1 (encodeInstance diamondInst)))
        (seqL [pPhase2b, pPhase3, pPhase4, pPhase5, pPhase6])))
      (seqL [pClearAll 19 1, .push 1 .comma, .push 1 .comma])) s1 sFin
      (560000000000 * (L + 1) ^ 3) := by
    by_cases hNil : formula = []
    · have h2nil : s1 2 = [] := by simp [s1, hNil, encNat_zero]
      have c1 := runs_pClearAll (1 : Fin 19) s1
      have c2 := runsLe_push (1 : Fin 19) .comma (endSt c1)
      have c3 := runsLe_push (1 : Fin 19) .comma (endSt c2)
      have hsum : (∑ k : Fin 19, (2 * (s1 k).length + 1)) = 19 := by
        have : ∀ k : Fin 19, s1 k = [] := fun k => by
          fin_cases k <;> simp [s1, s0, hNil, encNat_zero]
        simp [this]
      have hred : encodeInstance (reduceCNF formula) = [.comma, .comma] := by
        simp [hNil, reduceCNF, encodeInstance, OMA.S_mo_419290.encodeNat, encNat_zero]
      refine runsLe_eq rfl ?_ (runsLe_mono
        (runs_pIfNE_nil
          (pT := .seq pPhase2a (pIfNE 5
            (.seq (pClearAll 19 1) (pPushList 1 (encodeInstance diamondInst)))
            (seqL [pPhase2b, pPhase3, pPhase4, pPhase5, pPhase6])))
          h2nil (runsLe_seq_cons c1 (runsLe_seq_cons c2 (runsLe_seq_one c3))))
        (by rw [hsum]; have : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos L); omega))
      funext k; by_cases hk : k = 1 <;> simp [hk, sFin, hred, s1, s0, update]
    · have h2ne : s1 2 ≠ [] := by
        have : formula.length ≠ 0 := fun h => hNil (List.eq_nil_of_length_eq_zero h)
        simp [s1, (encNat_eq_nil formula.length).not.mpr this]
      have p2a := runs_pPhase2a formula L le_rfl s1 rfl rfl
        (fun k a b => by simp [s1, s0, a, b])
      set sp := splitAll (formula.map tagClause) 1
      have hsp_sz : sp.1.length ≤ L ∧ sp.2 ≤ L + 1 ∧
          (∀ c ∈ sp.1, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) := by
        have hfl : (formula.flatMap encCl).length ≤ L := by
          have : L = (OMA.S_mo_419290.encodeNat formula.length).length +
              (formula.flatMap encCl).length := by
            simp only [L, encodeCNF, encodeList, List.length_append]; rfl
          omega
        have go : ∀ (cls : List (List (ℕ × Bool))) (fid : ℕ),
            fid + (cls.flatMap encCl).length ≤ L + 1 →
            (splitAll (cls.map tagClause) fid).1.length ≤ (cls.flatMap encCl).length ∧
            (splitAll (cls.map tagClause) fid).2 ≤ fid + (cls.flatMap encCl).length ∧
            (∀ c ∈ (splitAll (cls.map tagClause) fid).1,
              c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) := by
          intro cls; induction cls with
          | nil => simp [splitAll]
          | cons cl cls ih =>
            intro fid hb
            have hcl_e : cl.length ≤ (encCl cl).length := by
              simp only [encCl, encodeList, List.length_append]
              have : ∀ xs : List (ℕ × Bool), xs.length ≤
                  (xs.flatMap fun l => OMA.S_mo_419290.encodeNat l.1 ++ [.bit l.2]).length := by
                intro xs; induction xs with | nil => simp | cons _ _ i => simp; omega
              have := this cl; omega
            have hce1 : 1 ≤ (encCl cl).length := by
              simp [encCl, encodeList, OMA.S_mo_419290.encodeNat]; omega
            obtain ⟨s1l, s1f⟩ := splitClause_size (tagClause cl) fid
            rw [show (tagClause cl).length = cl.length from List.length_map _] at s1l s1f
            simp only [List.flatMap_cons, List.length_append] at hb
            obtain ⟨s2l, s2f, s2v⟩ := ih (splitClause (tagClause cl) fid).2 (by omega)
            have hclv : ∀ c ∈ (splitClause (tagClause cl) fid).1,
                c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L := by
              have hvl : ∀ l ∈ tagClause cl, l.1.2.length ≤ L := by
                intro l hl; simp only [tagClause, List.mem_map] at hl
                rcases hl with ⟨x, hx, rfl⟩
                have : ∀ xs : List (ℕ × Bool), x ∈ xs →
                    (Computability.encodeNat x.1).length + 1 ≤
                      (xs.flatMap fun y => OMA.S_mo_419290.encodeNat y.1 ++ [.bit y.2]).length := by
                  intro xs; induction xs with
                  | nil => simp
                  | cons y xs i =>
                    intro hmx; rcases List.mem_cons.mp hmx with rfl | h
                    · simp [OMA.S_mo_419290.encodeNat]
                    · rw [List.flatMap_cons, List.length_append]
                      exact le_trans (i h) (Nat.le_add_left _ _)
                have hxc := this cl hx
                have hce2 : (cl.flatMap fun y => OMA.S_mo_419290.encodeNat y.1 ++ [Γ'.bit y.2]).length ≤
                    (encCl cl).length := by
                  dsimp only [encCl, encodeList]; rw [List.length_append]; exact Nat.le_add_left _ _
                have hxc2 : (Computability.encodeNat x.1).length + 1 ≤ (encCl cl).length :=
                  le_trans hxc hce2
                have hleL : (Computability.encodeNat x.1).length ≤ L := by omega
                exact hleL
              have : ∀ (ls : List Lit) (k : ℕ), k + ls.length ≤ L + 1 →
                  (∀ l ∈ ls, l.1.2.length ≤ L) →
                  ∀ c ∈ (splitClause ls k).1,
                    c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L := by
                intro ls k; induction ls, k using splitClause.induct with
                | case1 => simp [splitClause]
                | case2 a => intro _ h; simp [splitClause, h a (by simp)]
                | case3 a b => intro _ h; simp [splitClause, h a (by simp), h b (by simp)]
                | case4 a b d =>
                  intro _ h; simp [splitClause, h a (by simp), h b (by simp), h d (by simp)]
                | case5 a b d e rs k fv i =>
                  intro hk h c hc; simp only [splitClause, List.mem_cons] at hc
                  have hfv : (fv).2.length ≤ L := by simp [fv, freshVar] at hk ⊢; omega
                  rcases hc with rfl | hc
                  · exact ⟨h a (by simp), h b (by simp), hfv⟩
                  · exact i (by simp at hk ⊢; omega) (fun l hl => by
                      rcases List.mem_cons.mp hl with rfl | hl
                      · exact hfv
                      · exact h l (by simp [hl])) c hc
              exact this (tagClause cl) fid (by simp [tagClause]; omega) hvl
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_cons, splitAll, List.length_append, List.flatMap_cons, List.length_append]
              omega
            · rw [List.map_cons, splitAll, List.flatMap_cons, List.length_append]; omega
            · intro c hc; rw [List.map_cons, splitAll] at hc
              rcases List.mem_append.mp hc with h | h
              · exact hclv c h
              · exact s2v c h
        obtain ⟨a, b, d⟩ := go formula 1 (by omega)
        exact ⟨le_trans a hfl, le_trans b (by omega), d⟩
      by_cases hEmpty : (formula.any (fun cl => cl.isEmpty)) = true
      · have hred : reduceCNF formula = diamondInst := by simp [reduceCNF, hEmpty, diamondInst]
        let s2a := mkS [(4, (List.replicate sp.2 true).map .bit),
                        (5, if formula.any (fun cl => cl.isEmpty) then [.bit true] else []),
                        (7, ((flattenNAE sp.1).reverse.map litBits).flatMap bTok)]
        have c1 := runs_pClearAll (1 : Fin 19) s2a
        have c2 := runs_pPushList (1 : Fin 19) (encodeInstance diamondInst) (endSt c1)
        have hs7_l : (s2a 7).length ≤ 3 * L * (L + 3) := by
          have hs7_eq : s2a 7 = ((flattenNAE sp.1).reverse.map litBits).flatMap bTok := rfl
          rw [hs7_eq, List.map_reverse, flat_bTok_rev]
          obtain ⟨hl, _, hv⟩ := hsp_sz
          have : ∀ xs : List Clause3,
              (∀ c ∈ xs, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) →
              (((flattenNAE xs).map litBits).flatMap bTok).length ≤ 3 * xs.length * (L + 3) := by
            intro xs; induction xs with
            | nil => simp [flattenNAE]
            | cons c xs i =>
              intro h; obtain ⟨x1, x2, x3⟩ := h c List.mem_cons_self
              have hi := i (fun y hy => h y (List.mem_cons_of_mem _ hy))
              have hstep : (((flattenNAE (c :: xs)).map litBits).flatMap bTok).length =
                  (bTok (litBits c.1)).length + (bTok (litBits c.2.1)).length +
                  (bTok (litBits c.2.2)).length +
                  (((flattenNAE xs).map litBits).flatMap bTok).length := by
                simp [flattenNAE, Nat.add_assoc]
              have hc1 : (bTok (litBits c.1)).length ≤ L + 3 := by simp [bTok_len, litBits]; omega
              have hc2 : (bTok (litBits c.2.1)).length ≤ L + 3 := by simp [bTok_len, litBits]; omega
              have hc3 : (bTok (litBits c.2.2)).length ≤ L + 3 := by simp [bTok_len, litBits]; omega
              rw [hstep, List.length_cons]
              clear * - hi hc1 hc2 hc3; nlinarith
          exact le_trans (this sp.1 hv) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hl))
        have hsum : (∑ k : Fin 19, (2 * (s2a k).length + 1)) ≤ 6 * L * (L + 3) + 2 * (L + 1) + 25 := by
          have h4l : (s2a 4).length ≤ L + 1 := by
            change ((List.replicate sp.2 true).map Γ'.bit).length ≤ L + 1
            simpa using hsp_sz.2.1
          have h5l : (s2a 5).length ≤ 1 := by
            change (if (formula.any fun cl => cl.isEmpty) = true then [Γ'.bit true] else []).length ≤ 1
            simp [hEmpty]
          have hkl : ∀ k : Fin 19, (s2a k).length ≤
              (if k = 4 then L + 1 else if k = 5 then 1 else if k = 7 then 3 * L * (L + 3) else 0) :=
            fun k => by
              by_cases k4 : k = 4; · subst k4; simpa using h4l
              by_cases k5 : k = 5; · subst k5; simpa using h5l
              by_cases k7 : k = 7; · subst k7; simpa using hs7_l
              have hz : s2a k = [] := by
                dsimp only [s2a, mkS]; rw [if_neg k4, if_neg k5, if_neg k7]
              simp [hz, k4, k5, k7]
          refine le_trans (Finset.sum_le_sum fun k _ =>
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hkl k)) 1) ?_
          clear * -
          have hexp : ∀ f : Fin 19 → ℕ, (∑ k : Fin 19, f k) =
              f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
                (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 +
                  (f 18 + 0)))))))))))))))))) := fun f => by
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
          rw [hexp]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring_nf; omega
        have hdi_l : (encodeInstance diamondInst).length = 14 := by decide
        refine runsLe_eq rfl ?_ (runsLe_mono
          (runs_pIfNE_ne
            (pF := seqL [pClearAll 19 1, .push 1 .comma, .push 1 .comma]) h2ne
            (runsLe_seq p2a (runs_pIfNE_ne
              (pF := seqL [pPhase2b, pPhase3, pPhase4, pPhase5, pPhase6])
              (by simp [mkS, hEmpty]) (runsLe_seq c1 c2))))
          (by rw [hdi_l]; clear * - hsum; nlinarith [sq_nonneg L]))
        funext k; dsimp only [endSt]
        by_cases hk : k = 1
        · subst hk
          have hs2a1 : s2a 1 = [] := rfl
          simp [sFin, hred, hs2a1]
        · simp [hk, sFin]
      · have hemp_f : formula.any (fun cl => cl.isEmpty) = false :=
          Bool.eq_false_iff.mpr hEmpty
        set nae := toNAE sp.1 sp.2
        set C := nae.length
        have hC_eq : C = 2 * sp.1.length := by
          have : ∀ (xs : List Clause3) (k : ℕ), (toNAE xs k).length = 2 * xs.length := by
            intro xs; induction xs with
            | nil => simp [toNAE]
            | cons c xs i => rcases c with ⟨a, b, d⟩; intro k; simp [toNAE, i]; omega
          exact this sp.1 sp.2
        have hC1 : 1 ≤ C := by
          have hne_cl : ∀ cl ∈ formula, cl ≠ [] := fun cl hcl he =>
            hEmpty (List.any_eq_true.mpr ⟨cl, hcl, by simp [he]⟩)
          cases h : sp.1 with
          | nil => exact absurd h (splitAll_nonempty formula hNil hne_cl)
          | cons _ _ => rw [hC_eq, h, List.length_cons]; omega
        have hCL : C ≤ 2 * L := by have := hsp_sz.1; omega
        have hnae_vl : ∀ l ∈ flattenNAE nae, l.1.2.length ≤ 2 * L + 1 := by
          have : ∀ (xs : List Clause3) (k : ℕ), k + xs.length ≤ 2 * L + 1 →
              (∀ c ∈ xs, c.1.1.2.length ≤ L ∧ c.2.1.1.2.length ≤ L ∧ c.2.2.1.2.length ≤ L) →
              ∀ l ∈ flattenNAE (toNAE xs k), l.1.2.length ≤ 2 * L + 1 := by
            intro xs; induction xs with
            | nil => simp [toNAE, flattenNAE]
            | cons c xs i =>
              rcases c with ⟨a, b, d⟩; intro k hk hv l hl
              obtain ⟨la, lb, ld⟩ := hv (a, b, d) List.mem_cons_self
              simp only [toNAE, flattenNAE, List.flatMap_cons, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with (rfl | rfl | rfl) | ((rfl | rfl | rfl) | hl)
              · exact le_trans la (by omega)
              · exact le_trans lb (by omega)
              · simp [freshVar] at hk ⊢; omega
              · simp [freshVar] at hk ⊢; omega
              · exact le_trans ld (by omega)
              · simp [freshVar]
              · exact i (k + 1) (by simp at hk; omega)
                  (fun y hy => hv y (List.mem_cons_of_mem _ hy)) l hl
          exact this sp.1 sp.2 (by have := hsp_sz.1; have := hsp_sz.2.1; omega) hsp_sz.2.2
        have hmk_eq : mkS [(4, (List.replicate sp.2 true).map .bit),
            (5, if formula.any (fun cl => cl.isEmpty) then [.bit true] else []),
            (7, ((flattenNAE sp.1).reverse.map litBits).flatMap bTok)] =
            mkS [(4, (List.replicate sp.2 true).map .bit),
                 (7, ((flattenNAE sp.1).reverse.map litBits).flatMap bTok)] := by
          funext j; fin_cases j <;> simp [mkS, hemp_f]
        dsimp only at p2a; rw [hmk_eq] at p2a
        have p2b := runs_pPhase2b sp.1 sp.2 L hsp_sz.1 hsp_sz.2.1 hsp_sz.2.2
        have p3 := runs_pPhase3 nae L hC1 hCL hnae_vl
        obtain ⟨hes_l, hes_ok, hes_deg⟩ := buildEdges_props nae
        have p4 := runs_pPhase4 C L hCL (((buildEdges nae).flatMap fun e => [e.1, e.2]).flatMap uTok)
        have p5 := runs_pPhase5 C L hC1 hCL (buildEdges nae) hes_l hes_ok hes_deg
        obtain ⟨hi_len, hi_perm, hi_h, hi_last, hi_trip⟩ := initPi_props (6 * C) (by omega)
        obtain ⟨ha_len, ha_perm, _⟩ := applyEdges_spec (m := 6 * C) (by omega)
          (buildEdges nae) (initPi (6 * C)) (fun _ => 0) hi_len hi_perm hi_h
          (by simpa using hi_last) hes_ok (by simpa using hes_deg)
          (fun w hw bw _ hbw => hi_trip w hw bw hbw)
        let piL := applyEdges (initPi (6 * C)) (fun _ => 0) (buildEdges nae)
        have p6 := runs_pPhase6 C L hCL piL ha_len
          (fun x hx => List.mem_range.mp (ha_perm.subset hx))
        have henc_eq : encodeInstance (reduceCNF formula) =
            OMA.S_mo_419290.encodeNat (1 + blkLen * (6 * C)) ++
              piL.flatMap OMA.S_mo_419290.encodeNat ++
              OMA.S_mo_419290.encodeNat (7 * C) := by
          unfold reduceCNF; rw [dif_neg hEmpty, dif_neg hNil]
          simp only [encodeInstance]
          have hpi_of : (List.ofFn fun i : Fin (1 + blkLen * (6 * C)) =>
              ((listToPerm piL ⟨ha_len, ha_perm⟩) i : ℕ)) = piL :=
            List.ext_getElem (by simp [piL, ha_len]) fun i _ _ => by simp [listToPerm]
          change OMA.S_mo_419290.encodeNat (1 + blkLen * (6 * C)) ++
              (List.ofFn fun i : Fin (1 + blkLen * (6 * C)) =>
                ((listToPerm piL ⟨ha_len, ha_perm⟩) i : ℕ)).flatMap OMA.S_mo_419290.encodeNat ++
              OMA.S_mo_419290.encodeNat (7 * C) = _
          rw [hpi_of]
        have pall := runsLe_seq_cons p2b (runsLe_seq_cons p3 (runsLe_seq_cons p4
          (runsLe_seq_cons p5 (runsLe_seq_one p6))))
        refine runsLe_eq rfl (by funext k; simp [sFin, henc_eq, List.append_assoc])
          (runsLe_mono
            (runs_pIfNE_ne
              (pF := seqL [pClearAll 19 1, .push 1 .comma, .push 1 .comma]) h2ne
              (runsLe_seq p2a (runs_pIfNE_nil
                (pT := .seq (pClearAll 19 1) (pPushList 1 (encodeInstance diamondInst)))
                (by simp [mkS]) pall)))
            (by clear * -; nlinarith [sq_nonneg L]))
  have rall := runsLe_seq r0 rmain
  rcases rall with ⟨t, ht, hrun⟩
  refine ⟨t, ?_, hrun⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  clear * - ht hfl_le; nlinarith [sq_nonneg L]
end PolyTimeTM
end Mo419290Proof

theorem OMA.solution : type_of% @OMA.S_mo_419290.main :=
  ⟨Mo419290Proof.taskInNP_proof, Mo419290Proof.taskNPHard_proof⟩

import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H3`:
proves that bounded recursion on notation preserves `TM2ComputableInPolyTime`.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H3

open Computability Turing StateTransition BitstringEncoding ComplexityTheory Function
open OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1

/- ### Section 1: Reachability, frame with background, growth, and list helpers -/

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

noncomputable def rIn_to_outputsInTime (M : FinTM2) (s : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (m : ℕ)
    (h : RIn M.step (initList M s) (some (haltList M out)) m) :
    TM2OutputsInTime M s (some out) m :=
  Classical.choice (by
    obtain ⟨n, hn, hexec⟩ := h
    exact ⟨⟨⟨n, hexec⟩, hn⟩⟩)

lemma run_map {X Y : Type} (f : X → Option X) (g : Y → Option Y) (e : X → Y)
    (step : ∀ {x z}, f x = some z → g (e x) = some (e z)) (n : ℕ) {x z : X}
    (run : (flip bind f)^[n] (some x) = some z) :
    (flip bind g)^[n] (some (e x)) = some (e z) := by
  induction n generalizing x with
  | zero => exact congrArg (Option.map e) run
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (flip bind f)^[n] (f x) = some z at run
    change (flip bind g)^[n] (g (e x)) = _
    cases h : f x with
    | none =>
      rw [h, Function.iterate_fixed (f := flip bind f) rfl] at run
      contradiction
    | some y => rw [step h]; exact ih (h ▸ run)

lemma rIn_map {X Y : Type} (f : X → Option X) (g : Y → Option Y) (e : X → Y)
    (step : ∀ {x z}, f x = some z → g (e x) = some (e z)) {x z : X} {m : ℕ}
    (h : RIn f x (some z) m) : RIn g (e x) (some (e z)) m := by
  obtain ⟨n, hn, hr⟩ := h
  exact ⟨n, hn, run_map f g e step n hr⟩

lemma init_stk (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = update (fun _ => []) M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList, h]

lemma halt_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = update (fun _ => []) M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

lemma cfg_ext {ι Λ σ : Type} {Γ : ι → Type} {c d : TM2.Cfg Γ Λ σ}
    (h : c.l = d.l) (v : c.var = d.var) (s : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

theorem frameBg (M : FinTM2) {I Q V : Type} {A : I → Type} [DecidableEq I]
    (loc : M.K ↪ I) (sym : ∀ k, M.Γ k ≃ A (loc k))
    (into : M.σ → V) (out : V → M.σ) (retract : ∀ v, out (into v) = v)
    (tag : M.Λ → Q) (stop : Option Q) :
    ∃ (compile : M.Λ → TM2.Stmt A Q V) (cfg : (∀ j : I, List (A j)) → M.Cfg → TM2.Cfg A Q V),
      (∀ (bg : ∀ j : I, List (A j)) (P : Q → TM2.Stmt A Q V), (∀ l, P (tag l) = compile l) →
        ∀ {c d : M.Cfg}, M.step c = some d → TM2.step P (cfg bg c) = some (cfg bg d)) ∧
      (∀ (bg : ∀ j : I, List (A j)), (∀ k, bg (loc k) = []) →
        ∀ xs, cfg bg (initList M xs) = ⟨some (tag M.main), into M.initialState,
          update bg (loc M.k₀) (xs.map (sym M.k₀))⟩) ∧
      (∀ (bg : ∀ j : I, List (A j)), (∀ k, bg (loc k) = []) →
        ∀ ys, cfg bg (haltList M ys) = ⟨stop, into M.initialState,
          update bg (loc M.k₁) (ys.map (sym M.k₁))⟩) := by
  classical
  let storeMap (bg : ∀ j : I, List (A j)) (s : ∀ k, List (M.Γ k)) (j : I) : List (A j) :=
    if h : ∃ k, loc k = j then h.choose_spec ▸ (s h.choose).map (sym h.choose) else bg j
  have storeMap_at (bg : ∀ j : I, List (A j)) (s : ∀ k, List (M.Γ k)) (k) :
      storeMap bg s (loc k) = (s k).map (sym k) := by
    unfold storeMap
    split
    · rename_i h
      have aux (i : M.K) (e : loc i = loc k) : (e ▸ (s i).map (sym i)) = (s k).map (sym k) := by
        obtain rfl := loc.injective e
        rfl
      exact aux h.choose h.choose_spec
    · rename_i h
      exact (h ⟨k, rfl⟩).elim
  have storeMap_update (bg : ∀ j : I, List (A j)) (s : ∀ k, List (M.Γ k)) (k) (xs : List (M.Γ k)) :
      storeMap bg (update s k xs) = update (storeMap bg s) (loc k) (xs.map (sym k)) := by
    funext j
    by_cases h : ∃ i, loc i = j
    · obtain ⟨i, rfl⟩ := h
      by_cases hi : i = k
      · subst i; simp [storeMap_at]
      · simp [storeMap_at, update_of_ne hi, update_of_ne (loc.injective.ne hi)]
    · simp [storeMap, h, update_of_ne (show j ≠ loc k from fun e => h ⟨k, e.symm⟩)]
  let lab (q : Option M.Λ) : Option Q := q.elim stop (fun l => some (tag l))
  let cfg (bg : ∀ j : I, List (A j)) (c : M.Cfg) : TM2.Cfg A Q V :=
    ⟨lab c.l, into c.var, storeMap bg c.stk⟩
  let stmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt A Q V :=
    TM2.Stmt.rec (motive := fun _ => TM2.Stmt A Q V)
      (fun k f _ t => .push (loc k) (fun v => sym k (f (out v))) t)
      (fun k f _ t => .peek (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun k f _ t => .pop (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun f _ t => .load (fun v => into (f (out v))) t)
      (fun f _ _ t u => .branch (fun v => f (out v)) t u)
      (fun l => .goto (fun v => tag (l (out v))))
      (match stop with | none => .halt | some l => .goto (fun _ => l))
  have sim_aux (bg : ∀ j : I, List (A j)) (t : TM2.Stmt M.Γ M.Λ M.σ) (v s) :
      TM2.stepAux (stmt t) (into v) (storeMap bg s) = cfg bg (TM2.stepAux t v s) := by
    have top (k) (s : ∀ j, List (M.Γ j)) :
        ((storeMap bg s (loc k)).head?).map (sym k).symm = (s k).head? := by
      rw [storeMap_at]
      cases s k <;> simp
    induction t generalizing v s with
    | push k f t ih =>
      simpa only [stmt, TM2.stepAux, retract, storeMap_at, List.map_cons, storeMap_update] using
        ih v (update s k (f v :: s k))
    | peek k f t ih => simp only [stmt, TM2.stepAux, retract, top, ih]
    | pop k f t ih =>
      simp only [stmt, TM2.stepAux, retract, top]
      simpa only [storeMap_at, List.map_tail, storeMap_update] using
        ih (f v (s k).head?) (update s k (s k).tail)
    | load f t ih => simp only [stmt, TM2.stepAux, retract, ih]
    | branch f t u ht hu => cases h : f v <;> simp [stmt, TM2.stepAux, retract, h, ht, hu]
    | goto f => simp [stmt, TM2.stepAux, cfg, lab, retract]
    | halt => cases h : stop <;> simp [stmt, TM2.stepAux, cfg, lab, h]
  have sim_step (bg : ∀ j : I, List (A j)) (P : Q → TM2.Stmt A Q V)
      (hp : ∀ l, P (tag l) = stmt (M.m l)) {c d : M.Cfg} (h : M.step c = some d) :
      TM2.step P (cfg bg c) = some (cfg bg d) := by
    rcases c with ⟨l, v, s⟩
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (P (tag l)) (into v) (storeMap bg s)) = _
      rw [hp, sim_aux]
  have store_nil (bg : ∀ j : I, List (A j)) (hbg : ∀ k, bg (loc k) = []) :
      storeMap bg (fun _ => []) = bg := by
    funext j
    by_cases h : ∃ k, loc k = j
    · obtain ⟨k, rfl⟩ := h
      exact (storeMap_at bg (fun _ => []) k).trans (by simp [hbg k])
    · simp [storeMap, h]
  have store_one (bg : ∀ j : I, List (A j)) (hbg : ∀ k, bg (loc k) = []) (k) (xs : List (M.Γ k)) :
      storeMap bg (update (fun _ => []) k xs) =
        update bg (loc k) (xs.map (sym k)) := by
    rw [storeMap_update, store_nil bg hbg]
  refine ⟨fun l => stmt (M.m l), cfg, fun bg P hp _ _ h => sim_step bg P hp h, ?_, ?_⟩
  · intro bg hbg xs
    apply cfg_ext <;> try rfl
    exact (congrArg (storeMap bg) (init_stk M xs)).trans (store_one bg hbg _ _)
  · intro bg hbg ys
    apply cfg_ext <;> try rfl
    exact (congrArg (storeMap bg) (halt_stk M ys)).trans (store_one bg hbg _ _)

theorem growth (M : FinTM2) : ∃ C : ℕ, ∀ {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {n : ℕ},
    (flip bind M.step)^[n] (some (initList M xs)) = some (haltList M ys) →
    ys.length ≤ xs.length + n * C := by
  let weight : TM2.Stmt M.Γ M.Λ M.σ → ℕ :=
    TM2.Stmt.rec (motive := fun _ => ℕ) (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n) (fun _ _ _ n => n) (fun _ _ n => n)
      (fun _ _ _ m n => max m n) (fun _ => 0) 0
  have aux (t : TM2.Stmt M.Γ M.Λ M.σ) (v s) (k : M.K) :
      ((TM2.stepAux t v s).stk k).length ≤ (s k).length + weight t := by
    induction t generalizing v s with
    | push j f t ih =>
      have h := ih v (update s j (f v :: s j))
      by_cases e : k = j
      · subst k
        change _ ≤ (s j).length + (weight t + 1)
        simp only [update_self, List.length_cons] at h
        simp only [TM2.stepAux]
        omega
      · simpa [TM2.stepAux, weight, update_of_ne e, Nat.add_assoc] using (Nat.le_succ_of_le h)
    | peek j f t ih => exact ih _ _
    | pop j f t ih =>
      have h := ih (f v (s j).head?) (update s j (s j).tail)
      change _ ≤ (s k).length + weight t
      refine h.trans (Nat.add_le_add_right ?_ _)
      by_cases e : k = j
      · subst k; simp
      · simp [update_of_ne e]
    | load f t ih => exact ih _ _
    | branch f t u ht hu =>
      cases e : f v <;> simp only [TM2.stepAux, e, cond_true, cond_false, weight]
      · exact (hu _ _).trans (Nat.add_le_add_left (le_max_right ..) _)
      · exact (ht _ _).trans (Nat.add_le_add_left (le_max_left ..) _)
    | goto f => simp [TM2.stepAux, weight]
    | halt => simp [TM2.stepAux, weight]
  let cap : ℕ := by
    letI := M.ΛFin
    exact Finset.univ.sup (fun l => weight (M.m l))
  have step_bound {c d : M.Cfg} (k : M.K) (h : M.step c = some d) :
      (d.stk k).length ≤ (c.stk k).length + cap := by
    obtain ⟨l, v, s⟩ := c
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      letI := M.ΛFin
      exact (aux (M.m l) v s k).trans <|
        Nat.add_le_add_left (Finset.le_sup (f := fun l => weight (M.m l)) (Finset.mem_univ l)) _
  have run_bound {c d : M.Cfg} (k : M.K) (n : ℕ)
      (hr : (flip bind M.step)^[n] (some c) = some d) :
      (d.stk k).length ≤ (c.stk k).length + n * cap := by
    induction n generalizing c with
    | zero => obtain rfl := Option.some.inj hr; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hr
      change (flip bind M.step)^[n] (M.step c) = some d at hr
      cases e : M.step c with
      | none =>
        rw [e, Function.iterate_fixed (f := flip bind M.step) rfl] at hr
        contradiction
      | some c' =>
        have h := ih (e ▸ hr)
        have h' := step_bound k e
        rw [Nat.succ_mul]
        omega
  have encoded {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {n : ℕ}
      (hr : (flip bind M.step)^[n] (some (initList M xs)) = some (haltList M ys)) :
      ys.length ≤ xs.length + n * cap := by
    have h := run_bound M.k₁ n hr
    rw [halt_stk, init_stk, update_self] at h
    by_cases e : M.k₁ = M.k₀
    · have q (j : M.K) (hj : j = M.k₀) : ((update (fun _ => []) M.k₀ xs) j).length = xs.length := by
        subst j; simp
      rwa [q _ e] at h
    · simp [update_of_ne e] at h
      omega
  exact ⟨cap, fun h => encoded h⟩

lemma foldl_rev_eq_foldr {α β : Type} (f : α → β → β) (r : List α) (acc : β) :
    r.foldl (fun a b => f b a) acc = r.reverse.foldr f acc := by
  induction r generalizing acc with
  | nil => rfl
  | cons b r ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    exact ih (f b acc)

/- ### Section 2: Bounded recursion machine `recTM` and simulation -/

inductive RecAux
  | inp | rev | xSave | xIter | bnd | bndTmp | acc | revAcc | out
  deriving DecidableEq

instance : Fintype RecAux :=
  ⟨{.inp, .rev, .xSave, .xIter, .bnd, .bndTmp, .acc, .revAcc, .out},
    by intro k; cases k <;> simp⟩

inductive RecPh
  | initRev | loadB | drainB | copyXIter | loadM | takeM | drainM | restoreBnd0 | revAcc0
  | loopHead | prepAcc | copyX | feedX | feedDelim | takeN | drainN | restoreBnd | revAccN
  | accToRev | revToOut | clearXSave | clearBnd
  deriving DecidableEq

instance : Fintype RecPh :=
  ⟨{.initRev, .loadB, .drainB, .copyXIter, .loadM, .takeM, .drainM, .restoreBnd0, .revAcc0,
    .loopHead, .prepAcc, .copyX, .feedX, .feedDelim, .takeN, .drainN, .restoreBnd, .revAccN,
    .accToRev, .revToOut, .clearXSave, .clearBnd},
    by intro k; cases k <;> simp⟩

lemma poly_boundedRec (base step bound : List Bool → List Bool)
    (hbase : Nonempty (TM2ComputableInPolyTime id id base))
    (hstep : Nonempty (TM2ComputableInPolyTime id id step))
    (hbound : Nonempty (TM2ComputableInPolyTime id id bound)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x =>
      x.foldr (fun b acc => (step (b :: delimit acc ++ x)).take (bound x).length)
        ((base x).take (bound x).length))) := by
  obtain ⟨F⟩ := hbase
  obtain ⟨G⟩ := hstep
  obtain ⟨H⟩ := hbound
  let M := F.tm
  let N := G.tm
  let B := H.tm
  letI := M.kDecidableEq
  letI := N.kDecidableEq
  letI := B.kDecidableEq
  let I := RecAux ⊕ (M.K ⊕ (N.K ⊕ B.K))
  let A : I → Type
    | .inl _ => Bool
    | .inr (.inl k) => M.Γ k
    | .inr (.inr (.inl k)) => N.Γ k
    | .inr (.inr (.inr k)) => B.Γ k
  let Q := RecPh ⊕ (M.Λ ⊕ (N.Λ ⊕ B.Λ))
  let V := Option Bool × Option Bool × (M.σ × (N.σ × B.σ))
  let LM : M.K ↪ I := ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let LN : N.K ↪ I :=
    ⟨fun k => .inr (.inr (.inl k)), fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  let LB : B.K ↪ I :=
    ⟨fun k => .inr (.inr (.inr k)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  letI decI : DecidableEq I := inferInstanceAs (DecidableEq (RecAux ⊕ (M.K ⊕ (N.K ⊕ B.K))))
  let baseState : M.σ × (N.σ × B.σ) := (M.initialState, (N.initialState, B.initialState))
  obtain ⟨pM, cM, sM, iM, hM⟩ := frameBg M (A := A) (Q := Q) (V := V) LM (fun _ => Equiv.refl _)
    (fun v => (none, none, (v, (N.initialState, B.initialState)))) (fun v => v.2.2.1) (fun _ => rfl)
    (fun l => .inr (.inl l)) (some (.inl .takeM))
  obtain ⟨pN, cN, sN, iN, hN⟩ := frameBg N (A := A) (Q := Q) (V := V) LN (fun _ => Equiv.refl _)
    (fun v => (none, none, (M.initialState, (v, B.initialState)))) (fun v => v.2.2.2.1) (fun _ => rfl)
    (fun l => .inr (.inr (.inl l))) (some (.inl .takeN))
  obtain ⟨pB, cB, sB, iB, hB⟩ := frameBg B (A := A) (Q := Q) (V := V) LB (fun _ => Equiv.refl _)
    (fun v => (none, none, (M.initialState, (N.initialState, v)))) (fun v => v.2.2.2.2) (fun _ => rfl)
    (fun l => .inr (.inr (.inr l))) (some (.inl .drainB))
  let phStmt : RecPh → TM2.Stmt A Q V
    | .initRev => .pop (.inl .inp) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .initRev)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loadB)))
    | .loadB => .pop (.inl .rev) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .xSave) (fun v => v.1.getD false)
            (.push (LB B.k₀) (fun v => H.inputAlphabet.invFun (v.1.getD false))
              (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loadB))))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inr (.inr (.inr B.main)))))
    | .drainB => .pop (LB B.k₁) (fun v o => (o.map (fun a => H.outputAlphabet a), v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .bnd) (fun _ => true)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .drainB)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .copyXIter)))
    | .copyXIter => .pop (.inl .xSave) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .rev) (fun v => v.1.getD false)
            (.push (.inl .xIter) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .copyXIter))))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loadM)))
    | .loadM => .pop (.inl .rev) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .xSave) (fun v => v.1.getD false)
            (.push (LM M.k₀) (fun v => F.inputAlphabet.invFun (v.1.getD false))
              (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loadM))))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inr (.inl M.main))))
    | .takeM => .pop (LM M.k₁) (fun v o => (o.map (fun a => F.outputAlphabet a), v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.pop (.inl .bnd) (fun v o => (v.1, o, v.2.2))
            (.branch (fun v => v.2.1.isSome)
              (.push (.inl .revAcc) (fun v => v.1.getD false)
                (.push (.inl .bndTmp) (fun _ => true)
                  (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .takeM))))
              (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .drainM))))
          (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .restoreBnd0)))
    | .drainM => .pop (LM M.k₁) (fun v o => (o.map (fun a => F.outputAlphabet a), v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .drainM))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .restoreBnd0)))
    | .restoreBnd0 => .pop (.inl .bndTmp) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .bnd) (fun _ => true)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .restoreBnd0)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revAcc0)))
    | .revAcc0 => .pop (.inl .revAcc) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .acc) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revAcc0)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loopHead)))
    | .loopHead => .pop (.inl .xIter) (fun v o => (none, o, v.2.2))
        (.branch (fun v => v.2.1.isSome)
          (.goto fun _ => .inl .prepAcc)
          (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .accToRev)))
    | .prepAcc => .pop (.inl .acc) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .revAcc) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .prepAcc)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .copyX)))
    | .copyX => .pop (.inl .xSave) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .copyX)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .feedX)))
    | .feedX => .pop (.inl .rev) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .xSave) (fun v => v.1.getD false)
            (.push (LN N.k₀) (fun v => G.inputAlphabet.invFun (v.1.getD false))
              (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .feedX))))
          (.push (LN N.k₀) (fun _ => G.inputAlphabet.invFun false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .feedDelim))))
    | .feedDelim => .pop (.inl .revAcc) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (LN N.k₀) (fun v => G.inputAlphabet.invFun (v.1.getD false))
            (.push (LN N.k₀) (fun _ => G.inputAlphabet.invFun true)
              (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .feedDelim))))
          (.push (LN N.k₀) (fun v => G.inputAlphabet.invFun (v.2.1.getD false))
            (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inr (.inr (.inl N.main))))))
    | .takeN => .pop (LN N.k₁) (fun v o => (o.map (fun a => G.outputAlphabet a), v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.pop (.inl .bnd) (fun v o => (v.1, o, v.2.2))
            (.branch (fun v => v.2.1.isSome)
              (.push (.inl .revAcc) (fun v => v.1.getD false)
                (.push (.inl .bndTmp) (fun _ => true)
                  (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .takeN))))
              (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .drainN))))
          (.load (fun v => (none, none, v.2.2)) (.goto fun _ => .inl .restoreBnd)))
    | .drainN => .pop (LN N.k₁) (fun v o => (o.map (fun a => G.outputAlphabet a), v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .drainN))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .restoreBnd)))
    | .restoreBnd => .pop (.inl .bndTmp) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .bnd) (fun _ => true)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .restoreBnd)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revAccN)))
    | .revAccN => .pop (.inl .revAcc) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .acc) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revAccN)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .loopHead)))
    | .accToRev => .pop (.inl .acc) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .accToRev)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revToOut)))
    | .revToOut => .pop (.inl .rev) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push (.inl .out) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .revToOut)))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .clearXSave)))
    | .clearXSave => .pop (.inl .xSave) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .clearXSave))
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .clearBnd)))
    | .clearBnd => .pop (.inl .bnd) (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2.1, v.2.2)) (.goto fun _ => .inl .clearBnd))
          (.load (fun v => (none, v.2.1, v.2.2)) .halt))
  let prog : Q → TM2.Stmt A Q V := Sum.elim phStmt (Sum.elim pM (Sum.elim pN pB))
  let P : FinTM2 := {
    K := I, kDecidableEq := decI,
    kFin := by
      letI := M.kFin; letI := N.kFin; letI := B.kFin
      exact inferInstanceAs (Fintype (RecAux ⊕ (M.K ⊕ (N.K ⊕ B.K))))
    k₀ := .inl .inp, k₁ := .inl .out, Γ := A, Λ := Q, main := .inl .initRev
    ΛFin := by
      letI := M.ΛFin; letI := N.ΛFin; letI := B.ΛFin
      exact inferInstanceAs (Fintype (RecPh ⊕ (M.Λ ⊕ (N.Λ ⊕ B.Λ))))
    σ := V, initialState := (none, none, baseState)
    σFin := by
      letI := M.σFin; letI := N.σFin; letI := B.σFin
      exact inferInstanceAs (Fintype (Option Bool × Option Bool × (M.σ × (N.σ × B.σ))))
    Γk₀Fin := Bool.fintype, m := prog }
  obtain ⟨CM, growM⟩ := growth M
  obtain ⟨CN, growN⟩ := growth N
  obtain ⟨CB, growB⟩ := growth B
  let recStk (i r xs xi b bt a ra o : List Bool) : ∀ j : I, List (A j)
    | .inl .inp => i
    | .inl .rev => r
    | .inl .xSave => xs
    | .inl .xIter => xi
    | .inl .bnd => b
    | .inl .bndTmp => bt
    | .inl .acc => a
    | .inl .revAcc => ra
    | .inl .out => o
    | .inr _ => []
  have recStk_inp_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .inp) = i := rfl
  have recStk_rev_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .rev) = r := rfl
  have recStk_xSave_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .xSave) = xs := rfl
  have recStk_xIter_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .xIter) = xi := rfl
  have recStk_bnd_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .bnd) = b := rfl
  have recStk_bndTmp_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .bndTmp) = bt := rfl
  have recStk_acc_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .acc) = a := rfl
  have recStk_revAcc_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .revAcc) = ra := rfl
  have recStk_out_at (i r xs xi b bt a ra o) : recStk i r xs xi b bt a ra o (.inl .out) = o := rfl
  have recStk_inp (i r xs xi b bt a ra o i') :
      update (recStk i r xs xi b bt a ra o) (.inl .inp) i' = recStk i' r xs xi b bt a ra o := by
    funext j; by_cases h1 : j = .inl .inp
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_rev (i r xs xi b bt a ra o r') :
      update (recStk i r xs xi b bt a ra o) (.inl .rev) r' = recStk i r' xs xi b bt a ra o := by
    funext j; by_cases h1 : j = .inl .rev
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_xSave (i r xs xi b bt a ra o xs') :
      update (recStk i r xs xi b bt a ra o) (.inl .xSave) xs' = recStk i r xs' xi b bt a ra o := by
    funext j; by_cases h1 : j = .inl .xSave
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_xIter (i r xs xi b bt a ra o xi') :
      update (recStk i r xs xi b bt a ra o) (.inl .xIter) xi' = recStk i r xs xi' b bt a ra o := by
    funext j; by_cases h1 : j = .inl .xIter
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_bnd (i r xs xi b bt a ra o b') :
      update (recStk i r xs xi b bt a ra o) (.inl .bnd) b' = recStk i r xs xi b' bt a ra o := by
    funext j; by_cases h1 : j = .inl .bnd
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_bndTmp (i r xs xi b bt a ra o bt') :
      update (recStk i r xs xi b bt a ra o) (.inl .bndTmp) bt' = recStk i r xs xi b bt' a ra o := by
    funext j; by_cases h1 : j = .inl .bndTmp
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_acc (i r xs xi b bt a ra o a') :
      update (recStk i r xs xi b bt a ra o) (.inl .acc) a' = recStk i r xs xi b bt a' ra o := by
    funext j; by_cases h1 : j = .inl .acc
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_revAcc (i r xs xi b bt a ra o ra') :
      update (recStk i r xs xi b bt a ra o) (.inl .revAcc) ra' = recStk i r xs xi b bt a ra' o := by
    funext j; by_cases h1 : j = .inl .revAcc
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have recStk_out (i r xs xi b bt a ra o o') :
      update (recStk i r xs xi b bt a ra o) (.inl .out) o' = recStk i r xs xi b bt a ra o' := by
    funext j; by_cases h1 : j = .inl .out
    · subst h1; dsimp only [recStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have hLM_bg (i r xs xi b bt a ra o) (k : M.K) : recStk i r xs xi b bt a ra o (LM k) = [] := rfl
  have hLN_bg (i r xs xi b bt a ra o) (k : N.K) : recStk i r xs xi b bt a ra o (LN k) = [] := rfl
  have hLB_bg (i r xs xi b bt a ra o) (k : B.K) : recStk i r xs xi b bt a ra o (LB k) = [] := rfl
  have hLB_ne (a : RecAux) (k : B.K) : LB k ≠ .inl a := by intro h; cases h
  have hLM_ne (a : RecAux) (k : M.K) : LM k ≠ .inl a := by intro h; cases h
  have hLN_ne (a : RecAux) (k : N.K) : LN k ≠ .inl a := by intro h; cases h
  have upd_swap {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) {a₁ a₂ : α}
      (hne : a₁ ≠ a₂) (v₁ : β a₁) (v₂ : β a₂) :
      update (update f a₁ v₁) a₂ v₂ = update (update f a₂ v₂) a₁ v₁ := by
    funext j
    by_cases h₂ : j = a₂
    · subst j; simp [update, hne.symm]
    · by_cases h₁ : j = a₁
      · subst j; simp [update, hne]
      · simp [update, h₁, h₂]
  have upd_rec_LB (i r xs xi b bt a ra o) (aux : RecAux) (v) (k : B.K) (w) :
      update (update (recStk i r xs xi b bt a ra o) (LB k) w) (.inl aux) v =
      update (update (recStk i r xs xi b bt a ra o) (.inl aux) v) (LB k) w :=
    upd_swap _ (hLB_ne aux k) _ _
  have upd_rec_LM (i r xs xi b bt a ra o) (aux : RecAux) (v) (k : M.K) (w) :
      update (update (recStk i r xs xi b bt a ra o) (LM k) w) (.inl aux) v =
      update (update (recStk i r xs xi b bt a ra o) (.inl aux) v) (LM k) w :=
    upd_swap _ (hLM_ne aux k) _ _
  have upd_rec_LN (i r xs xi b bt a ra o) (aux : RecAux) (v) (k : N.K) (w) :
      update (update (recStk i r xs xi b bt a ra o) (LN k) w) (.inl aux) v =
      update (update (recStk i r xs xi b bt a ra o) (.inl aux) v) (LN k) w :=
    upd_swap _ (hLN_ne aux k) _ _
  -- Phase run lemmas
  have hrep_step : ∀ (n : ℕ) (a : Bool) (l : List Bool),
      List.replicate (n + 1) a ++ l = List.replicate n a ++ a :: l := by
    intro n a l; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (a :: ·) ih
  have initRev_run (x r : List Bool) :
      RIn P.step ⟨some (.inl .initRev), (none, none, baseState), recStk x r [] [] [] [] [] [] []⟩
        (some ⟨some (.inl .loadB), (none, none, baseState),
          recStk [] (x.reverse ++ r) [] [] [] [] [] [] []⟩) (x.length + 1) := by
    induction x generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .initRev)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_inp_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_inp, List.reverse_nil,
        List.nil_append]; rfl
    | cons c x ih =>
      have hs : P.step ⟨some (.inl .initRev), (none, none, baseState),
          recStk (c :: x) r [] [] [] [] [] [] []⟩ =
          some ⟨some (.inl .initRev), (none, none, baseState),
            recStk x (c :: r) [] [] [] [] [] [] []⟩ := by
        show some (TM2.stepAux (prog (.inl .initRev)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_inp_at, recStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_inp, recStk_rev]; rfl
      have hrest := ih (c :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have loadB_run (r xs : List Bool) (bs : List (B.Γ B.k₀)) :
      RIn P.step ⟨some (.inl .loadB), (none, none, baseState),
        update (recStk [] r xs [] [] [] [] [] []) (LB B.k₀) bs⟩
        (some (cB (recStk [] [] (r.reverse ++ xs) [] [] [] [] [] [])
          (initList B (r.reverse.map H.inputAlphabet.invFun ++ bs)))) (r.length + 1) := by
    induction r generalizing xs bs with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .loadB)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne (hLB_ne .rev B.k₀).symm,
        recStk_rev_at, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_rec_LB, recStk_rev, List.reverse_nil, List.nil_append, List.map_nil]
      rw [iB _ (hLB_bg _ _ _ _ _ _ _ _ _)]
      simp only [Equiv.coe_refl, List.map_id]
      rfl
    | cons c r ih =>
      have hs : P.step ⟨some (.inl .loadB), (none, none, baseState),
          update (recStk [] (c :: r) xs [] [] [] [] [] []) (LB B.k₀) bs⟩ =
          some ⟨some (.inl .loadB), (none, none, baseState),
            update (recStk [] r (c :: xs) [] [] [] [] [] []) (LB B.k₀)
              (H.inputAlphabet.invFun c :: bs)⟩ := by
        show some (TM2.stepAux (prog (.inl .loadB)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux,
          update_of_ne (hLB_ne .rev B.k₀).symm, recStk_rev_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons, update_idem,
          recStk_rev, upd_rec_LB, recStk_xSave, update_self]; rfl
      have hrest := ih (c :: xs) (H.inputAlphabet.invFun c :: bs)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have drainB_run (xs bnd outB : List Bool) :
      RIn P.step ⟨some (.inl .drainB), (none, none, baseState),
        update (recStk [] [] xs [] bnd [] [] [] []) (LB B.k₁) (outB.map H.outputAlphabet.invFun)⟩
        (some ⟨some (.inl .copyXIter), (none, none, baseState),
          recStk [] [] xs [] (List.replicate outB.length true ++ bnd) [] [] [] []⟩)
        (outB.length + 1) := by
    induction outB generalizing bnd with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .drainB)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_nil, update_self,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
        update_idem, List.length_nil, List.replicate_zero, List.nil_append]
      apply congrArg some
      apply cfg_ext <;> try rfl
      rw [update_eq_self_iff]
      exact hLB_bg [] [] xs [] bnd [] [] [] [] B.k₁
    | cons y outB ih =>
      have hs : P.step ⟨some (.inl .drainB), (none, none, baseState),
          update (recStk [] [] xs [] bnd [] [] [] []) (LB B.k₁)
            ((y :: outB).map H.outputAlphabet.invFun)⟩ =
          some ⟨some (.inl .drainB), (none, none, baseState),
            update (recStk [] [] xs [] (true :: bnd) [] [] [] []) (LB B.k₁)
              (outB.map H.outputAlphabet.invFun)⟩ := by
        show some (TM2.stepAux (prog (.inl .drainB)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
          List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
          Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem,
          update_of_ne (hLB_ne .bnd B.k₁).symm, recStk_bnd_at, upd_rec_LB, recStk_bnd]; rfl
      have hrest := ih (true :: bnd)
      rw [List.length_cons, hrep_step]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have copyXIter_run (xs r xi bnd : List Bool) :
      RIn P.step ⟨some (.inl .copyXIter), (none, none, baseState),
        recStk [] r xs xi bnd [] [] [] []⟩
        (some ⟨some (.inl .loadM), (none, none, baseState),
          recStk [] (xs.reverse ++ r) [] (xs.reverse ++ xi) bnd [] [] [] []⟩)
        (xs.length + 1) := by
    induction xs generalizing r xi with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .copyXIter)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_xSave, List.reverse_nil,
        List.nil_append]; rfl
    | cons c xs ih =>
      have hs : P.step ⟨some (.inl .copyXIter), (none, none, baseState),
          recStk [] r (c :: xs) xi bnd [] [] [] []⟩ =
          some ⟨some (.inl .copyXIter), (none, none, baseState),
            recStk [] (c :: r) xs (c :: xi) bnd [] [] [] []⟩ := by
        show some (TM2.stepAux (prog (.inl .copyXIter)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, recStk_rev_at,
          recStk_xIter_at, List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          List.tail_cons, recStk_xSave, recStk_rev, recStk_xIter]; rfl
      have hrest := ih (c :: r) (c :: xi)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have loadM_run (r xs xi bnd : List Bool) (ms : List (M.Γ M.k₀)) :
      RIn P.step ⟨some (.inl .loadM), (none, none, baseState),
        update (recStk [] r xs xi bnd [] [] [] []) (LM M.k₀) ms⟩
        (some (cM (recStk [] [] (r.reverse ++ xs) xi bnd [] [] [] [])
          (initList M (r.reverse.map F.inputAlphabet.invFun ++ ms)))) (r.length + 1) := by
    induction r generalizing xs ms with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .loadM)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne (hLM_ne .rev M.k₀).symm,
        recStk_rev_at, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_rec_LM, recStk_rev, List.reverse_nil, List.nil_append, List.map_nil]
      rw [iM _ (hLM_bg _ _ _ _ _ _ _ _ _)]
      simp only [Equiv.coe_refl, List.map_id]
      rfl
    | cons c r ih =>
      have hs : P.step ⟨some (.inl .loadM), (none, none, baseState),
          update (recStk [] (c :: r) xs xi bnd [] [] [] []) (LM M.k₀) ms⟩ =
          some ⟨some (.inl .loadM), (none, none, baseState),
            update (recStk [] r (c :: xs) xi bnd [] [] [] []) (LM M.k₀)
              (F.inputAlphabet.invFun c :: ms)⟩ := by
        show some (TM2.stepAux (prog (.inl .loadM)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux,
          update_of_ne (hLM_ne .rev M.k₀).symm, recStk_rev_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons, update_idem,
          recStk_rev, upd_rec_LM, recStk_xSave, update_self]; rfl
      have hrest := ih (c :: xs) (F.inputAlphabet.invFun c :: ms)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have drainM_run (xs xi bnd bt ra : List Bool) (outM : List Bool) :
      RIn P.step ⟨some (.inl .drainM), (none, none, baseState),
        update (recStk [] [] xs xi bnd bt [] ra []) (LM M.k₁) (outM.map F.outputAlphabet.invFun)⟩
        (some ⟨some (.inl .restoreBnd0), (none, none, baseState),
          recStk [] [] xs xi bnd bt [] ra []⟩) (outM.length + 1) := by
    induction outM with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .drainM)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_nil, update_self,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
        update_idem]
      apply congrArg some
      apply cfg_ext <;> try rfl
      dsimp only; rw [update_eq_self_iff]
      exact hLM_bg [] [] xs xi bnd bt [] ra [] M.k₁
    | cons y outM ih =>
      have hs : P.step ⟨some (.inl .drainM), (none, none, baseState),
          update (recStk [] [] xs xi bnd bt [] ra []) (LM M.k₁)
            ((y :: outM).map F.outputAlphabet.invFun)⟩ =
          some ⟨some (.inl .drainM), (none, none, baseState),
            update (recStk [] [] xs xi bnd bt [] ra []) (LM M.k₁)
              (outM.map F.outputAlphabet.invFun)⟩ := by
        show some (TM2.stepAux (prog (.inl .drainM)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
          List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
          Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem]; rfl
      exact ((RIn.single hs).trans ih).mono (by (try simp only [List.length_cons]); omega)
  have takeM_run (xs xi bnd bt ra outM : List Bool) :
      RIn P.step ⟨some (.inl .takeM), (none, none, baseState),
        update (recStk [] [] xs xi bnd bt [] ra []) (LM M.k₁) (outM.map F.outputAlphabet.invFun)⟩
        (some ⟨some (.inl .restoreBnd0), (none, none, baseState),
          recStk [] [] xs xi (bnd.drop outM.length)
            (List.replicate (min outM.length bnd.length) true ++ bt) []
            ((outM.take bnd.length).reverse ++ ra) []⟩)
        (outM.length + 2) := by
    induction outM generalizing bnd bt ra with
    | nil =>
      refine RIn.single ?_ |>.mono (by (try simp only [List.length_cons]); omega)
      show some (TM2.stepAux (prog (.inl .takeM)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_nil, update_self,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
        update_idem, List.length_nil, List.drop_zero, Nat.zero_min, List.replicate_zero,
        List.nil_append, List.take_nil, List.reverse_nil]
      apply congrArg some
      apply cfg_ext <;> try rfl
      dsimp only; rw [update_eq_self_iff]
      exact hLM_bg [] [] xs xi bnd bt [] ra [] M.k₁
    | cons y outM ih =>
      cases bnd with
      | nil =>
        have hs : P.step ⟨some (.inl .takeM), (none, none, baseState),
            update (recStk [] [] xs xi [] bt [] ra []) (LM M.k₁)
              ((y :: outM).map F.outputAlphabet.invFun)⟩ =
            some ⟨some (.inl .drainM), (none, none, baseState),
              update (recStk [] [] xs xi [] bt [] ra []) (LM M.k₁)
                (outM.map F.outputAlphabet.invFun)⟩ := by
          show some (TM2.stepAux (prog (.inl .takeM)) _ _) = _
          simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
            List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
            Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem,
            update_of_ne (hLM_ne .bnd M.k₁).symm, recStk_bnd_at, List.head?_nil,
            Option.isSome_none, Bool.cond_false, List.tail_nil, upd_rec_LM, recStk_bnd]; rfl
        have hdr := drainM_run xs xi [] bt ra outM
        simp only [List.drop_nil, List.length_nil, Nat.min_zero, List.replicate_zero,
          List.nil_append, List.take_nil, List.reverse_nil]
        exact ((RIn.single hs).trans hdr).mono (by (try simp only [List.length_cons]); omega)
      | cons d bnd =>
        have hs : P.step ⟨some (.inl .takeM), (none, none, baseState),
            update (recStk [] [] xs xi (d :: bnd) bt [] ra []) (LM M.k₁)
              ((y :: outM).map F.outputAlphabet.invFun)⟩ =
            some ⟨some (.inl .takeM), (none, none, baseState),
              update (recStk [] [] xs xi bnd (true :: bt) [] (y :: ra) []) (LM M.k₁)
                (outM.map F.outputAlphabet.invFun)⟩ := by
          show some (TM2.stepAux (prog (.inl .takeM)) _ _) = _
          simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
            List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
            Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem,
            update_of_ne (hLM_ne .bnd M.k₁).symm, recStk_bnd_at,
            upd_rec_LM, recStk_bnd, recStk_revAcc_at, recStk_revAcc, recStk_bndTmp_at,
            recStk_bndTmp]; rfl
        have hrest := ih bnd (true :: bt) (y :: ra)
        rw [List.length_cons, List.drop_succ_cons, List.length_cons, Nat.succ_min_succ,
          hrep_step, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have restoreBnd0_run (xs xi bnd bt ra : List Bool) :
      RIn P.step ⟨some (.inl .restoreBnd0), (none, none, baseState),
        recStk [] [] xs xi bnd bt [] ra []⟩
        (some ⟨some (.inl .revAcc0), (none, none, baseState),
          recStk [] [] xs xi (List.replicate bt.length true ++ bnd) [] [] ra []⟩)
        (bt.length + 1) := by
    induction bt generalizing bnd with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .restoreBnd0)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bndTmp_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_bndTmp, List.length_nil,
        List.replicate_zero, List.nil_append]; rfl
    | cons d bt ih =>
      have hs : P.step ⟨some (.inl .restoreBnd0), (none, none, baseState),
          recStk [] [] xs xi bnd (d :: bt) [] ra []⟩ =
          some ⟨some (.inl .restoreBnd0), (none, none, baseState),
            recStk [] [] xs xi (true :: bnd) bt [] ra []⟩ := by
        show some (TM2.stepAux (prog (.inl .restoreBnd0)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bndTmp_at, recStk_bnd_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, recStk_bndTmp,
          recStk_bnd]; rfl
      have hrest := ih (true :: bnd)
      rw [List.length_cons, hrep_step]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have revAcc0_run (xs xi bnd a ra : List Bool) :
      RIn P.step ⟨some (.inl .revAcc0), (none, none, baseState),
        recStk [] [] xs xi bnd [] a ra []⟩
        (some ⟨some (.inl .loopHead), (none, none, baseState),
          recStk [] [] xs xi bnd [] (ra.reverse ++ a) [] []⟩) (ra.length + 1) := by
    induction ra generalizing a with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .revAcc0)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_revAcc_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_revAcc, List.reverse_nil,
        List.nil_append]; rfl
    | cons c ra ih =>
      have hs : P.step ⟨some (.inl .revAcc0), (none, none, baseState),
          recStk [] [] xs xi bnd [] a (c :: ra) []⟩ =
          some ⟨some (.inl .revAcc0), (none, none, baseState),
            recStk [] [] xs xi bnd [] (c :: a) ra []⟩ := by
        show some (TM2.stepAux (prog (.inl .revAcc0)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_revAcc_at, recStk_acc_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_revAcc, recStk_acc]; rfl
      have hrest := ih (c :: a)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  -- Loop body lemmas
  have prepAcc_run (b : Bool) (xs xi bnd a ra : List Bool) :
      RIn P.step ⟨some (.inl .prepAcc), (none, some b, baseState),
        recStk [] [] xs xi bnd [] a ra []⟩
        (some ⟨some (.inl .copyX), (none, some b, baseState),
          recStk [] [] xs xi bnd [] [] (a.reverse ++ ra) []⟩) (a.length + 1) := by
    induction a generalizing ra with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .prepAcc)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_acc_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_acc, List.reverse_nil,
        List.nil_append]; rfl
    | cons c a ih =>
      have hs : P.step ⟨some (.inl .prepAcc), (none, some b, baseState),
          recStk [] [] xs xi bnd [] (c :: a) ra []⟩ =
          some ⟨some (.inl .prepAcc), (none, some b, baseState),
            recStk [] [] xs xi bnd [] a (c :: ra) []⟩ := by
        show some (TM2.stepAux (prog (.inl .prepAcc)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_acc_at, recStk_revAcc_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_acc, recStk_revAcc]; rfl
      have hrest := ih (c :: ra)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have copyX_run (b : Bool) (r xs xi bnd ra : List Bool) :
      RIn P.step ⟨some (.inl .copyX), (none, some b, baseState),
        recStk [] r xs xi bnd [] [] ra []⟩
        (some ⟨some (.inl .feedX), (none, some b, baseState),
          recStk [] (xs.reverse ++ r) [] xi bnd [] [] ra []⟩) (xs.length + 1) := by
    induction xs generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .copyX)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_xSave, List.reverse_nil,
        List.nil_append]; rfl
    | cons c xs ih =>
      have hs : P.step ⟨some (.inl .copyX), (none, some b, baseState),
          recStk [] r (c :: xs) xi bnd [] [] ra []⟩ =
          some ⟨some (.inl .copyX), (none, some b, baseState),
            recStk [] (c :: r) xs xi bnd [] [] ra []⟩ := by
        show some (TM2.stepAux (prog (.inl .copyX)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, recStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_xSave, recStk_rev]; rfl
      have hrest := ih (c :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have feedX_run (b : Bool) (r xs xi bnd ra : List Bool) (ns : List (N.Γ N.k₀)) :
      RIn P.step ⟨some (.inl .feedX), (none, some b, baseState),
        update (recStk [] r xs xi bnd [] [] ra []) (LN N.k₀) ns⟩
        (some ⟨some (.inl .feedDelim), (none, some b, baseState),
          update (recStk [] [] (r.reverse ++ xs) xi bnd [] [] ra []) (LN N.k₀)
            (G.inputAlphabet.invFun false :: r.reverse.map G.inputAlphabet.invFun ++ ns)⟩)
        (r.length + 1) := by
    induction r generalizing xs ns with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .feedX)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne (hLN_ne .rev N.k₀).symm,
        recStk_rev_at, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_rec_LN, recStk_rev, update_self, update_idem, List.reverse_nil, List.nil_append,
        List.map_nil, List.singleton_append]; rfl
    | cons c r ih =>
      have hs : P.step ⟨some (.inl .feedX), (none, some b, baseState),
          update (recStk [] (c :: r) xs xi bnd [] [] ra []) (LN N.k₀) ns⟩ =
          some ⟨some (.inl .feedX), (none, some b, baseState),
            update (recStk [] r (c :: xs) xi bnd [] [] ra []) (LN N.k₀)
              (G.inputAlphabet.invFun c :: ns)⟩ := by
        show some (TM2.stepAux (prog (.inl .feedX)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux,
          update_of_ne (hLN_ne .rev N.k₀).symm, recStk_rev_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons, update_idem,
          recStk_rev, upd_rec_LN, recStk_xSave, update_self]; rfl
      have hrest := ih (c :: xs) (G.inputAlphabet.invFun c :: ns)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_append,
        List.map_cons, List.map_nil, List.cons_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have feedDelim_run (b : Bool) (xs xi bnd ra u x : List Bool) :
      RIn P.step ⟨some (.inl .feedDelim), (none, some b, baseState),
        update (recStk [] [] xs xi bnd [] [] ra []) (LN N.k₀)
          ((delimit u ++ x).map G.inputAlphabet.invFun)⟩
        (some (cN (recStk [] [] xs xi bnd [] [] [] [])
          (initList N ((b :: delimit (ra.reverse ++ u) ++ x).map G.inputAlphabet.invFun))))
        (ra.length + 1) := by
    induction ra generalizing u with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .feedDelim)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux,
        update_of_ne (hLN_ne .revAcc N.k₀).symm, recStk_revAcc_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, upd_rec_LN, recStk_revAcc,
        update_self, update_idem, Option.getD_some, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons]
      rw [iN _ (hLN_bg _ _ _ _ _ _ _ _ _)]
      simp only [Equiv.coe_refl, List.map_id]
      dsimp only [baseState]
      rfl
    | cons c ra ih =>
      have hs : P.step ⟨some (.inl .feedDelim), (none, some b, baseState),
          update (recStk [] [] xs xi bnd [] [] (c :: ra) []) (LN N.k₀)
            ((delimit u ++ x).map G.inputAlphabet.invFun)⟩ =
          some ⟨some (.inl .feedDelim), (none, some b, baseState),
            update (recStk [] [] xs xi bnd [] [] ra []) (LN N.k₀)
              ((delimit (c :: u) ++ x).map G.inputAlphabet.invFun)⟩ := by
        show some (TM2.stepAux (prog (.inl .feedDelim)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux,
          update_of_ne (hLN_ne .revAcc N.k₀).symm, recStk_revAcc_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons, update_idem,
          recStk_revAcc, upd_rec_LN, update_self, delimit, List.cons_append, List.map_cons]; rfl
      have hrest := ih (c :: u)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have drainN_run (xs xi bnd bt ra outN : List Bool) :
      RIn P.step ⟨some (.inl .drainN), (none, none, baseState),
        update (recStk [] [] xs xi bnd bt [] ra []) (LN N.k₁) (outN.map G.outputAlphabet.invFun)⟩
        (some ⟨some (.inl .restoreBnd), (none, none, baseState),
          recStk [] [] xs xi bnd bt [] ra []⟩) (outN.length + 1) := by
    induction outN with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .drainN)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_nil, update_self,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
        update_idem]
      apply congrArg some
      apply cfg_ext <;> try rfl
      dsimp only; rw [update_eq_self_iff]
      exact hLN_bg [] [] xs xi bnd bt [] ra [] N.k₁
    | cons y outN ih =>
      have hs : P.step ⟨some (.inl .drainN), (none, none, baseState),
          update (recStk [] [] xs xi bnd bt [] ra []) (LN N.k₁)
            ((y :: outN).map G.outputAlphabet.invFun)⟩ =
          some ⟨some (.inl .drainN), (none, none, baseState),
            update (recStk [] [] xs xi bnd bt [] ra []) (LN N.k₁)
              (outN.map G.outputAlphabet.invFun)⟩ := by
        show some (TM2.stepAux (prog (.inl .drainN)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
          List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
          Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem]; rfl
      exact ((RIn.single hs).trans ih).mono (by (try simp only [List.length_cons]); omega)
  have takeN_run (xs xi bnd bt ra outN : List Bool) :
      RIn P.step ⟨some (.inl .takeN), (none, none, baseState),
        update (recStk [] [] xs xi bnd bt [] ra []) (LN N.k₁) (outN.map G.outputAlphabet.invFun)⟩
        (some ⟨some (.inl .restoreBnd), (none, none, baseState),
          recStk [] [] xs xi (bnd.drop outN.length)
            (List.replicate (min outN.length bnd.length) true ++ bt) []
            ((outN.take bnd.length).reverse ++ ra) []⟩)
        (outN.length + 2) := by
    induction outN generalizing bnd bt ra with
    | nil =>
      refine RIn.single ?_ |>.mono (by (try simp only [List.length_cons]); omega)
      show some (TM2.stepAux (prog (.inl .takeN)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_nil, update_self,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
        update_idem, List.length_nil, List.drop_zero, Nat.zero_min, List.replicate_zero,
        List.nil_append, List.take_nil, List.reverse_nil]
      apply congrArg some
      apply cfg_ext <;> try rfl
      dsimp only; rw [update_eq_self_iff]
      exact hLN_bg [] [] xs xi bnd bt [] ra [] N.k₁
    | cons y outN ih =>
      cases bnd with
      | nil =>
        have hs : P.step ⟨some (.inl .takeN), (none, none, baseState),
            update (recStk [] [] xs xi [] bt [] ra []) (LN N.k₁)
              ((y :: outN).map G.outputAlphabet.invFun)⟩ =
            some ⟨some (.inl .drainN), (none, none, baseState),
              update (recStk [] [] xs xi [] bt [] ra []) (LN N.k₁)
                (outN.map G.outputAlphabet.invFun)⟩ := by
          show some (TM2.stepAux (prog (.inl .takeN)) _ _) = _
          simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
            List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
            Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem,
            update_of_ne (hLN_ne .bnd N.k₁).symm, recStk_bnd_at, List.head?_nil,
            Option.isSome_none, Bool.cond_false, List.tail_nil, upd_rec_LN, recStk_bnd]; rfl
        have hdr := drainN_run xs xi [] bt ra outN
        simp only [List.drop_nil, List.length_nil, Nat.min_zero, List.replicate_zero,
          List.nil_append, List.take_nil, List.reverse_nil]
        exact ((RIn.single hs).trans hdr).mono (by (try simp only [List.length_cons]); omega)
      | cons d bnd =>
        have hs : P.step ⟨some (.inl .takeN), (none, none, baseState),
            update (recStk [] [] xs xi (d :: bnd) bt [] ra []) (LN N.k₁)
              ((y :: outN).map G.outputAlphabet.invFun)⟩ =
            some ⟨some (.inl .takeN), (none, none, baseState),
              update (recStk [] [] xs xi bnd (true :: bt) [] (y :: ra) []) (LN N.k₁)
                (outN.map G.outputAlphabet.invFun)⟩ := by
          show some (TM2.stepAux (prog (.inl .takeN)) _ _) = _
          simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, List.map_cons, update_self,
            List.head?_cons, Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
            Option.isSome_some, Bool.cond_true, List.tail_cons, update_idem,
            update_of_ne (hLN_ne .bnd N.k₁).symm, recStk_bnd_at,
            upd_rec_LN, recStk_bnd, recStk_revAcc_at, recStk_revAcc, recStk_bndTmp_at,
            recStk_bndTmp]; rfl
        have hrest := ih bnd (true :: bt) (y :: ra)
        rw [List.length_cons, List.drop_succ_cons, List.length_cons, Nat.succ_min_succ,
          hrep_step, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have restoreBnd_run (xs xi bnd bt ra : List Bool) :
      RIn P.step ⟨some (.inl .restoreBnd), (none, none, baseState),
        recStk [] [] xs xi bnd bt [] ra []⟩
        (some ⟨some (.inl .revAccN), (none, none, baseState),
          recStk [] [] xs xi (List.replicate bt.length true ++ bnd) [] [] ra []⟩)
        (bt.length + 1) := by
    induction bt generalizing bnd with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .restoreBnd)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bndTmp_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_bndTmp, List.length_nil,
        List.replicate_zero, List.nil_append]; rfl
    | cons d bt ih =>
      have hs : P.step ⟨some (.inl .restoreBnd), (none, none, baseState),
          recStk [] [] xs xi bnd (d :: bt) [] ra []⟩ =
          some ⟨some (.inl .restoreBnd), (none, none, baseState),
            recStk [] [] xs xi (true :: bnd) bt [] ra []⟩ := by
        show some (TM2.stepAux (prog (.inl .restoreBnd)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bndTmp_at, recStk_bnd_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, recStk_bndTmp,
          recStk_bnd]; rfl
      have hrest := ih (true :: bnd)
      rw [List.length_cons, hrep_step]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have revAccN_run (xs xi bnd a ra : List Bool) :
      RIn P.step ⟨some (.inl .revAccN), (none, none, baseState),
        recStk [] [] xs xi bnd [] a ra []⟩
        (some ⟨some (.inl .loopHead), (none, none, baseState),
          recStk [] [] xs xi bnd [] (ra.reverse ++ a) [] []⟩) (ra.length + 1) := by
    induction ra generalizing a with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .revAccN)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_revAcc_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_revAcc, List.reverse_nil,
        List.nil_append]; rfl
    | cons c ra ih =>
      have hs : P.step ⟨some (.inl .revAccN), (none, none, baseState),
          recStk [] [] xs xi bnd [] a (c :: ra) []⟩ =
          some ⟨some (.inl .revAccN), (none, none, baseState),
            recStk [] [] xs xi bnd [] (c :: a) ra []⟩ := by
        show some (TM2.stepAux (prog (.inl .revAccN)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_revAcc_at, recStk_acc_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_revAcc, recStk_acc]; rfl
      have hrest := ih (c :: a)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  -- Teardown lemmas
  have accToRev_run (r xs bnd a : List Bool) :
      RIn P.step ⟨some (.inl .accToRev), (none, none, baseState),
        recStk [] r xs [] bnd [] a [] []⟩
        (some ⟨some (.inl .revToOut), (none, none, baseState),
          recStk [] (a.reverse ++ r) xs [] bnd [] [] [] []⟩) (a.length + 1) := by
    induction a generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .accToRev)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_acc_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_acc, List.reverse_nil,
        List.nil_append]; rfl
    | cons c a ih =>
      have hs : P.step ⟨some (.inl .accToRev), (none, none, baseState),
          recStk [] r xs [] bnd [] (c :: a) [] []⟩ =
          some ⟨some (.inl .accToRev), (none, none, baseState),
            recStk [] (c :: r) xs [] bnd [] a [] []⟩ := by
        show some (TM2.stepAux (prog (.inl .accToRev)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_acc_at, recStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_acc, recStk_rev]; rfl
      have hrest := ih (c :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have revToOut_run (r xs bnd o : List Bool) :
      RIn P.step ⟨some (.inl .revToOut), (none, none, baseState),
        recStk [] r xs [] bnd [] [] [] o⟩
        (some ⟨some (.inl .clearXSave), (none, none, baseState),
          recStk [] [] xs [] bnd [] [] [] (r.reverse ++ o)⟩) (r.length + 1) := by
    induction r generalizing o with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .revToOut)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_rev_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_rev, List.reverse_nil,
        List.nil_append]; rfl
    | cons c r ih =>
      have hs : P.step ⟨some (.inl .revToOut), (none, none, baseState),
          recStk [] (c :: r) xs [] bnd [] [] [] o⟩ =
          some ⟨some (.inl .revToOut), (none, none, baseState),
            recStk [] r xs [] bnd [] [] [] (c :: o)⟩ := by
        show some (TM2.stepAux (prog (.inl .revToOut)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_rev_at, recStk_out_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          recStk_rev, recStk_out]; rfl
      have hrest := ih (c :: o)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by (try simp only [List.length_cons]); omega)
  have clearXSave_run (xs bnd o : List Bool) :
      RIn P.step ⟨some (.inl .clearXSave), (none, none, baseState),
        recStk [] [] xs [] bnd [] [] [] o⟩
        (some ⟨some (.inl .clearBnd), (none, none, baseState),
          recStk [] [] [] [] bnd [] [] [] o⟩) (xs.length + 1) := by
    induction xs with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .clearXSave)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_xSave]; rfl
    | cons c xs ih =>
      have hs : P.step ⟨some (.inl .clearXSave), (none, none, baseState),
          recStk [] [] (c :: xs) [] bnd [] [] [] o⟩ =
          some ⟨some (.inl .clearXSave), (none, none, baseState),
            recStk [] [] xs [] bnd [] [] [] o⟩ := by
        show some (TM2.stepAux (prog (.inl .clearXSave)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xSave_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, List.tail_cons, recStk_xSave]; rfl
      exact ((RIn.single hs).trans ih).mono (by (try simp only [List.length_cons]); omega)
  have clearBnd_run (bnd o : List Bool) :
      RIn P.step ⟨some (.inl .clearBnd), (none, none, baseState),
        recStk [] [] [] [] bnd [] [] [] o⟩
        (some (haltList P o)) (bnd.length + 1) := by
    induction bnd with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (.inl .clearBnd)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bnd_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_bnd, haltList]
      apply congrArg some
      apply cfg_ext <;> try rfl
      funext j
      by_cases h1 : j = .inl .out
      · subst h1; simp [P, recStk]
      · dsimp only [update]; rw [dif_neg h1]
        rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
    | cons d bnd ih =>
      have hs : P.step ⟨some (.inl .clearBnd), (none, none, baseState),
          recStk [] [] [] [] (d :: bnd) [] [] [] o⟩ =
          some ⟨some (.inl .clearBnd), (none, none, baseState),
            recStk [] [] [] [] bnd [] [] [] o⟩ := by
        show some (TM2.stepAux (prog (.inl .clearBnd)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_bnd_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, List.tail_cons, recStk_bnd]; rfl
      exact ((RIn.single hs).trans ih).mono (by (try simp only [List.length_cons]); omega)
  -- Polynomial bounds
  let lbPoly : Polynomial ℕ := Polynomial.X + Polynomial.C CB * H.time
  let lmPoly : Polynomial ℕ := Polynomial.X + Polynomial.C CM * F.time
  let sPoly : Polynomial ℕ := Polynomial.C 2 * lbPoly + Polynomial.X + Polynomial.C 2
  let tnPoly : Polynomial ℕ := G.time.comp sPoly
  let lnPoly : Polynomial ℕ := sPoly + Polynomial.C CN * tnPoly
  let iterPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 5 * lbPoly + tnPoly + lnPoly + Polynomial.C 14
  let totalPoly : Polynomial ℕ :=
    Polynomial.C 5 * Polynomial.X + H.time + F.time + Polynomial.C 7 * lbPoly + lmPoly +
      Polynomial.X * iterPoly + Polynomial.C 18
  refine ⟨{
    tm := P
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun x => ?_ }⟩
  simp only [Equiv.invFun_as_coe, id_eq]
  let target := x.foldr (fun b acc => (step (b :: delimit acc ++ x)).take (bound x).length)
    ((base x).take (bound x).length)
  rw [show List.map (⇑(Equiv.refl Bool).symm) x = x from List.map_id x,
    show List.map (⇑(Equiv.refl Bool).symm) target = target from List.map_id _]
  refine rIn_to_outputsInTime P _ _ _ ?_
  have hinit : initList P x =
      ⟨some (.inl .initRev), (none, none, baseState), recStk x [] [] [] [] [] [] [] []⟩ := by
    apply cfg_ext <;> try rfl
    funext j
    by_cases h1 : j = .inl .inp
    · subst h1; simp [initList, P, recStk]
    · dsimp only [initList, P, update]; rw [dif_neg h1]
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl h1
  have hHB := H.outputsFun x
  simp only [id_eq] at hHB
  obtain ⟨⟨iB_steps, hiB⟩, hiBL⟩ := hHB
  have hlenB := growB (xs := x.map H.inputAlphabet.invFun)
    (ys := (bound x).map H.outputAlphabet.invFun) (n := iB_steps) hiB
  simp only [List.length_map] at hlenB
  have hlenB_le : (bound x).length ≤ lbPoly.eval x.length := by
    simp only [lbPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    exact hlenB.trans (Nat.add_le_add_left (by nlinarith) _)
  have hFM := F.outputsFun x
  simp only [id_eq] at hFM
  obtain ⟨⟨iM_steps, hiM⟩, hiML⟩ := hFM
  have hlenM := growM (xs := x.map F.inputAlphabet.invFun)
    (ys := (base x).map F.outputAlphabet.invFun) (n := iM_steps) hiM
  simp only [List.length_map] at hlenM
  have hlenM_le : (base x).length ≤ lmPoly.eval x.length := by
    simp only [lmPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    exact hlenM.trans (Nat.add_le_add_left (by nlinarith) _)
  -- Steps 1-9: setup
  have h1 := initRev_run x []
  simp only [List.append_nil] at h1
  rw [← hinit] at h1
  have h2 := loadB_run x.reverse [] []
  simp only [List.reverse_reverse, List.append_nil] at h2
  have heq12 : update (recStk [] x.reverse [] [] [] [] [] [] []) (LB B.k₀) [] =
      recStk [] x.reverse [] [] [] [] [] [] [] := by
    rw [update_eq_self_iff]; exact hLB_bg [] x.reverse [] [] [] [] [] [] [] B.k₀
  rw [heq12] at h2
  have h3 : RIn P.step (cB (recStk [] [] x [] [] [] [] [] [])
      (initList B (x.map H.inputAlphabet.invFun)))
      (some (cB (recStk [] [] x [] [] [] [] [] [])
        (haltList B ((bound x).map H.outputAlphabet.invFun)))) (H.time.eval x.length) :=
    rIn_map B.step P.step (cB (recStk [] [] x [] [] [] [] [] []))
      (fun h => sB _ prog (fun _ => rfl) h) ⟨iB_steps, hiBL, hiB⟩
  have heq34 : cB (recStk [] [] x [] [] [] [] [] [])
      (haltList B ((bound x).map H.outputAlphabet.invFun)) =
      ⟨some (.inl .drainB), (none, none, baseState),
        update (recStk [] [] x [] [] [] [] [] []) (LB B.k₁)
          ((bound x).map H.outputAlphabet.invFun)⟩ := by
    rw [hB _ (hLB_bg _ _ _ _ _ _ _ _ _)]
    simp only [Equiv.coe_refl, List.map_id]
    rfl
  have h4 := drainB_run x [] (bound x)
  simp only [List.append_nil] at h4
  rw [← heq34] at h4
  have h5 := copyXIter_run x [] [] (List.replicate (bound x).length true)
  simp only [List.append_nil] at h5
  have h6 := loadM_run x.reverse [] x.reverse (List.replicate (bound x).length true) []
  simp only [List.reverse_reverse, List.append_nil] at h6
  have heq56 : update (recStk [] x.reverse [] x.reverse (List.replicate (bound x).length true) [] [] [] [])
      (LM M.k₀) [] =
      recStk [] x.reverse [] x.reverse (List.replicate (bound x).length true) [] [] [] [] := by
    rw [update_eq_self_iff]; exact hLM_bg [] x.reverse [] x.reverse (List.replicate (bound x).length true) [] [] [] [] M.k₀
  rw [heq56] at h6
  have h7 : RIn P.step
      (cM (recStk [] [] x x.reverse (List.replicate (bound x).length true) [] [] [] [])
        (initList M (x.map F.inputAlphabet.invFun)))
      (some (cM (recStk [] [] x x.reverse (List.replicate (bound x).length true) [] [] [] [])
        (haltList M ((base x).map F.outputAlphabet.invFun)))) (F.time.eval x.length) :=
    rIn_map M.step P.step
      (cM (recStk [] [] x x.reverse (List.replicate (bound x).length true) [] [] [] []))
      (fun h => sM _ prog (fun _ => rfl) h) ⟨iM_steps, hiML, hiM⟩
  have heq78 : cM (recStk [] [] x x.reverse (List.replicate (bound x).length true) [] [] [] [])
      (haltList M ((base x).map F.outputAlphabet.invFun)) =
      ⟨some (.inl .takeM), (none, none, baseState),
        update (recStk [] [] x x.reverse (List.replicate (bound x).length true) [] [] [] [])
          (LM M.k₁) ((base x).map F.outputAlphabet.invFun)⟩ := by
    rw [hM _ (hLM_bg _ _ _ _ _ _ _ _ _)]
    simp only [Equiv.coe_refl, List.map_id]
    rfl
  have h8 := takeM_run x x.reverse (List.replicate (bound x).length true) [] [] (base x)
  simp only [List.append_nil, List.length_replicate] at h8
  rw [← heq78] at h8
  have h9 := restoreBnd0_run x x.reverse
    ((List.replicate (bound x).length true).drop (base x).length)
    (List.replicate (min (base x).length (List.replicate (bound x).length true).length) true)
    ((base x).take (List.replicate (bound x).length true).length).reverse
  have hrep : List.replicate (List.replicate (min (base x).length
      (List.replicate (bound x).length true).length) true).length true ++
      (List.replicate (bound x).length true).drop (base x).length =
      List.replicate (bound x).length true := by
    simp only [List.drop_replicate, List.length_replicate, ← List.replicate_add]
    congr 1; omega
  rw [hrep] at h9
  have h10 := revAcc0_run x x.reverse (List.replicate (bound x).length true) []
    ((base x).take (bound x).length).reverse
  simp only [List.length_replicate, List.reverse_reverse, List.append_nil] at h9 h10
  have hsetup := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10)
  -- Loop invariant
  have hloop : ∀ (xi acc : List Bool), acc.length ≤ (bound x).length →
      RIn P.step ⟨some (.inl .loopHead), (none, none, baseState),
        recStk [] [] x xi (List.replicate (bound x).length true) [] acc [] []⟩
        (some ⟨some (.inl .accToRev), (none, none, baseState),
          recStk [] [] x [] (List.replicate (bound x).length true) []
            (xi.foldl (fun a b => (step (b :: delimit a ++ x)).take (bound x).length) acc) [] []⟩)
        (xi.length * iterPoly.eval x.length + 1) := by
    intro xi
    induction xi with
    | nil =>
      intro acc _
      refine (RIn.single ?_).mono (by simp)
      show some (TM2.stepAux (prog (.inl .loopHead)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xIter_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, recStk_xIter, List.foldl_nil]; rfl
    | cons b xi ih =>
      intro acc hacc
      have hs : P.step ⟨some (.inl .loopHead), (none, none, baseState),
          recStk [] [] x (b :: xi) (List.replicate (bound x).length true) [] acc [] []⟩ =
          some ⟨some (.inl .prepAcc), (none, some b, baseState),
            recStk [] [] x xi (List.replicate (bound x).length true) [] acc [] []⟩ := by
        show some (TM2.stepAux (prog (.inl .loopHead)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, recStk_xIter_at, List.head?_cons,
          Option.isSome_some, Bool.cond_true, List.tail_cons, recStk_xIter]; rfl
      have ha1 := prepAcc_run b x xi (List.replicate (bound x).length true) acc []
      simp only [List.append_nil] at ha1
      have ha2 := copyX_run b [] x xi (List.replicate (bound x).length true) acc.reverse
      simp only [List.append_nil] at ha2
      have ha3 := feedX_run b x.reverse [] xi (List.replicate (bound x).length true) acc.reverse []
      simp only [List.reverse_reverse, List.append_nil] at ha3
      have heq_fx : update (recStk [] x.reverse [] xi (List.replicate (bound x).length true) [] [] acc.reverse [])
          (LN N.k₀) [] =
          recStk [] x.reverse [] xi (List.replicate (bound x).length true) [] [] acc.reverse [] := by
        rw [update_eq_self_iff]; exact hLN_bg [] x.reverse [] xi (List.replicate (bound x).length true) [] [] acc.reverse [] N.k₀
      rw [heq_fx] at ha3
      have ha4 := feedDelim_run b x xi (List.replicate (bound x).length true) acc.reverse [] x
      simp only [delimit, List.singleton_append, List.map_cons, List.reverse_reverse, List.append_nil] at ha4
      let inp_N := b :: delimit acc ++ x
      have hinp_len : inp_N.length ≤ sPoly.eval x.length := by
        simp only [inp_N, List.length_cons, List.length_append, length_delimit, sPoly,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hGN := G.outputsFun inp_N
      simp only [id_eq] at hGN
      obtain ⟨⟨jN_steps, hjN⟩, hjNL⟩ := hGN
      have hlenN := growN (xs := inp_N.map G.inputAlphabet.invFun)
        (ys := (step inp_N).map G.outputAlphabet.invFun) (n := jN_steps) hjN
      simp only [List.length_map] at hlenN
      have hjNL_s : jN_steps ≤ tnPoly.eval x.length := by
        simp only [tnPoly, Polynomial.eval_comp]
        exact hjNL.trans (eval_mono G.time hinp_len)
      have hlenN_le : (step inp_N).length ≤ lnPoly.eval x.length := by
        simp only [lnPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        exact hlenN.trans (Nat.add_le_add hinp_len (by nlinarith))
      have ha5 : RIn P.step
          (cN (recStk [] [] x xi (List.replicate (bound x).length true) [] [] [] [])
            (initList N (inp_N.map G.inputAlphabet.invFun)))
          (some (cN (recStk [] [] x xi (List.replicate (bound x).length true) [] [] [] [])
            (haltList N ((step inp_N).map G.outputAlphabet.invFun))))
          (tnPoly.eval x.length) :=
        rIn_map N.step P.step
          (cN (recStk [] [] x xi (List.replicate (bound x).length true) [] [] [] []))
          (fun h => sN _ prog (fun _ => rfl) h) ⟨jN_steps, hjNL_s, hjN⟩
      have heq_n1 : cN (recStk [] [] x xi (List.replicate (bound x).length true) [] [] [] [])
          (haltList N ((step inp_N).map G.outputAlphabet.invFun)) =
          ⟨some (.inl .takeN), (none, none, baseState),
            update (recStk [] [] x xi (List.replicate (bound x).length true) [] [] [] [])
              (LN N.k₁) ((step inp_N).map G.outputAlphabet.invFun)⟩ := by
        rw [hN _ (hLN_bg _ _ _ _ _ _ _ _ _)]
        simp only [Equiv.coe_refl, List.map_id]
        rfl
      have ha6 := takeN_run x xi (List.replicate (bound x).length true) [] [] (step inp_N)
      simp only [List.append_nil, List.length_replicate] at ha6
      rw [← heq_n1] at ha6
      have ha7 := restoreBnd_run x xi
        ((List.replicate (bound x).length true).drop (step inp_N).length)
        (List.replicate (min (step inp_N).length (List.replicate (bound x).length true).length) true)
        ((step inp_N).take (List.replicate (bound x).length true).length).reverse
      have hrepN : List.replicate (List.replicate (min (step inp_N).length
          (List.replicate (bound x).length true).length) true).length true ++
          (List.replicate (bound x).length true).drop (step inp_N).length =
          List.replicate (bound x).length true := by
        simp only [List.drop_replicate, List.length_replicate, ← List.replicate_add]
        congr 1; omega
      rw [hrepN] at ha7
      have ha8 := revAccN_run x xi (List.replicate (bound x).length true) []
        ((step inp_N).take (bound x).length).reverse
      simp only [List.length_replicate, List.reverse_reverse, List.append_nil] at ha7 ha8
      let nextAcc := (step inp_N).take (bound x).length
      have hnext_len : nextAcc.length ≤ (bound x).length := by simp [nextAcc]
      have hrest := ih nextAcc hnext_len
      have hone := ((((((((RIn.single hs).trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans ha8
      have hfull := hone.trans hrest
      simp only [List.foldl_cons]
      refine hfull.mono ?_
      simp only [List.length_cons, List.length_reverse, List.length_take, Nat.min_le_right,
        iterPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Nat.succ_mul]
      have hacc_b : acc.length ≤ lbPoly.eval x.length := hacc.trans hlenB_le
      have hmin_b : min (step inp_N).length (bound x).length ≤ lbPoly.eval x.length :=
        (Nat.min_le_right _ _).trans hlenB_le
      omega
  have hacc0_len : ((base x).take (bound x).length).length ≤ (bound x).length := by simp
  have hloop_run := hloop x.reverse ((base x).take (bound x).length) hacc0_len
  rw [foldl_rev_eq_foldr, List.reverse_reverse] at hloop_run
  change RIn P.step _ (some ⟨some (.inl .accToRev), (none, none, baseState),
    recStk [] [] x [] (List.replicate (bound x).length true) [] target [] []⟩) _ at hloop_run
  -- Teardown
  have ht1 := accToRev_run [] x (List.replicate (bound x).length true) target
  simp only [List.append_nil] at ht1
  have ht2 := revToOut_run target.reverse x (List.replicate (bound x).length true) []
  simp only [List.reverse_reverse, List.append_nil] at ht2
  have ht3 := clearXSave_run x (List.replicate (bound x).length true) target
  have ht4 := clearBnd_run (List.replicate (bound x).length true) target
  have hcomb := ((((hsetup.trans hloop_run).trans ht1).trans ht2).trans ht3).trans ht4
  refine hcomb.mono ?_
  have htarget_len : target.length ≤ lbPoly.eval x.length := by
    cases x with
    | nil =>
      simp only [target, List.foldr_nil, List.length_take]
      exact (Nat.min_le_left _ _).trans hlenB_le
    | cons b xs =>
      simp only [target, List.foldr_cons, List.length_take]
      exact (Nat.min_le_left _ _).trans hlenB_le
  simp only [List.length_reverse, List.length_take, List.length_replicate,
    totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmin0 : min (base x).length (bound x).length ≤ lbPoly.eval x.length :=
    (Nat.min_le_right _ _).trans hlenB_le
  omega

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H3

open OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H3
open OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1.H3 :=
  fun base step bound hbase hstep hbound => poly_boundedRec base step bound hbase hstep hbound

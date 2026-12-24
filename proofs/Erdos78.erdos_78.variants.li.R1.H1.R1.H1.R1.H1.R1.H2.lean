import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H2`:
proves that all base primitives (`id`, `nil`, `cons`, `tail`, `delimit`,
`undelimitFst`, `undelimitSnd`, `sq`), combinators (`comp`, `append`,
`branch`), and `headD` extraction preserve `TM2ComputableInPolyTime`.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H2

open Computability Turing StateTransition BitstringEncoding ComplexityTheory Function
open OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1

/- ### Section 1: Reachability, monotonicity, frame with background, growth, and serial composition -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.refl {σ : Type} {f : σ → Option σ} (a : σ) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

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

lemma outputsInTime_to_rIn (M : FinTM2) (s : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (m : ℕ)
    (h : TM2OutputsInTime M s (some out) m) :
    RIn M.step (initList M s) (some (haltList M out)) m := by
  obtain ⟨⟨n, hexec⟩, hn⟩ := h
  exact ⟨n, hn, hexec⟩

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
  · simp [initList, h, update_of_ne h]

lemma halt_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = update (fun _ => []) M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h, update_of_ne h]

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

theorem frame (M : FinTM2) {I Q V : Type} {A : I → Type} [DecidableEq I]
    (loc : M.K ↪ I) (sym : ∀ k, M.Γ k ≃ A (loc k))
    (into : M.σ → V) (out : V → M.σ) (retract : ∀ v, out (into v) = v)
    (tag : M.Λ → Q) (stop : Option Q) :
    ∃ (compile : M.Λ → TM2.Stmt A Q V) (cfg : M.Cfg → TM2.Cfg A Q V),
      (∀ (P : Q → TM2.Stmt A Q V), (∀ l, P (tag l) = compile l) →
        ∀ {c d : M.Cfg}, M.step c = some d → TM2.step P (cfg c) = some (cfg d)) ∧
      (∀ xs, cfg (initList M xs) = ⟨some (tag M.main), into M.initialState,
        update (fun _ => []) (loc M.k₀) (xs.map (sym M.k₀))⟩) ∧
      (∀ ys, cfg (haltList M ys) = ⟨stop, into M.initialState,
        update (fun _ => []) (loc M.k₁) (ys.map (sym M.k₁))⟩) := by
  obtain ⟨comp, cfgBg, hstep, hi, hh⟩ := frameBg M loc sym into out retract tag stop
  exact ⟨comp, cfgBg (fun _ => []), fun P hp _ _ h => hstep (fun _ => []) P hp h,
    hi (fun _ => []) (fun _ => rfl), hh (fun _ => []) (fun _ => rfl)⟩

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
        nlinarith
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
        nlinarith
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
      nlinarith
  exact ⟨cap, fun h => encoded h⟩

theorem serial {α β γ U V W : Type} {ea : α → List U}
    {eb : β → List V} {ec : γ → List W} {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let M := F.tm
  let N := G.tm
  let I := M.K ⊕ N.K
  let A : I → Type := Sum.elim M.Γ N.Γ
  let Q := M.Λ ⊕ N.Λ
  let V' := M.σ × N.σ
  let b := G.inputAlphabet.trans F.outputAlphabet.symm
  let loc (k : N.K) : I := if k = N.k₀ then .inl M.k₁ else .inr k
  have inj : Injective loc := by
    intro i j h
    by_cases hi : i = N.k₀ <;> by_cases hj : j = N.k₀ <;> simp_all [loc] <;> exact Sum.inr.inj h
  let retype (k : N.K) : N.Γ k ≃ A (loc k) := by
    by_cases h : k = N.k₀
    · subst k
      let e : (Sum.inl M.k₁ : I) = loc N.k₀ := by simp [loc]
      exact b.trans (Equiv.cast (congrArg A e))
    · unfold loc
      rw [if_neg h]
      exact Equiv.refl _
  let L : M.K ↪ I := ⟨Sum.inl, Sum.inl_injective⟩
  let R : N.K ↪ I := ⟨loc, inj⟩
  letI dec : DecidableEq I := inferInstanceAs (DecidableEq (M.K ⊕ N.K))
  obtain ⟨pl, cl, sl, il, hl⟩ := frame M (A := A) (Q := Q) (V := V') L
    (fun _ => Equiv.refl _) (fun v => (v, N.initialState)) Prod.fst (fun _ => rfl)
    Sum.inl (some (.inr N.main))
  obtain ⟨pr, cr, sr, ir, hr⟩ := frame N (A := A) (Q := Q) (V := V') R retype
    (fun v => (M.initialState, v)) Prod.snd (fun _ => rfl) Sum.inr none
  let prog : Q → TM2.Stmt A Q V' := Sum.elim pl pr
  let P : FinTM2 := {
    K := I, kDecidableEq := dec,
    kFin := by letI := M.kFin; letI := N.kFin; exact inferInstanceAs (Fintype (M.K ⊕ N.K))
    k₀ := Sum.inl M.k₀, k₁ := loc N.k₁, Γ := A, Λ := Q, main := Sum.inl M.main
    ΛFin := by letI := M.ΛFin; letI := N.ΛFin; exact inferInstanceAs (Fintype (M.Λ ⊕ N.Λ))
    σ := V', initialState := (M.initialState, N.initialState)
    σFin := @instFintypeProd _ _ M.σFin N.σFin
    Γk₀Fin := M.Γk₀Fin, m := prog }
  have start (xs : List (M.Γ M.k₀)) : cl (initList M xs) = initList P xs := by
    rw [il]
    apply cfg_ext <;> try rfl
    refine Eq.trans ?_ (init_stk P xs).symm
    exact congrArg (fun ys : List (M.Γ M.k₀) => update (fun i : I => ([] : List (A i))) (.inl M.k₀) ys)
      (List.map_id xs)
  have handoff (xs : List (N.Γ N.k₀)) : cl (haltList M (xs.map b)) = cr (initList N xs) := by
    rw [hl, ir]
    apply cfg_ext <;> try rfl
    let z : I := .inl M.k₁
    have e : z = loc N.k₀ := by simp [z, loc]
    have aux (j : I) (h : z = j) :
        update (fun i : I => ([] : List (A i))) z (xs.map b) =
        update (fun i => ([] : List (A i))) j
          (xs.map (b.trans (Equiv.cast (congrArg A h)))) := by
      cases h
      rfl
    refine (congrArg (fun ys : List (M.Γ M.k₁) => update (fun i : I => ([] : List (A i))) z ys)
      (List.map_id (xs.map b))).trans ?_
    refine (aux _ e).trans ?_
    congr 2
    simp [R, retype]
  have finish (xs : List (N.Γ N.k₁)) : cr (haltList N xs) = haltList P (xs.map (retype N.k₁)) := by
    rw [hr]
    apply cfg_ext <;> try rfl
    exact (halt_stk P _).symm
  obtain ⟨C, grow⟩ := growth M
  let oa := (retype N.k₁).symm.trans G.outputAlphabet
  refine ⟨{
    tm := P
    inputAlphabet := F.inputAlphabet
    outputAlphabet := oa
    time := G.time.comp (Polynomial.X + F.time * Polynomial.C C) + F.time
    outputsFun := ?_ }⟩
  intro x
  obtain ⟨⟨i, hi⟩, hiL⟩ := F.outputsFun x
  obtain ⟨⟨j, hj⟩, hjL⟩ := G.outputsFun (f x)
  let src := (ea x).map F.inputAlphabet.invFun
  let mid := (eb (f x)).map G.inputAlphabet.invFun
  let dst := (ec (g (f x))).map G.outputAlphabet.invFun
  have bits : mid.map b = (eb (f x)).map F.outputAlphabet.invFun := by
    simp [mid, b, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  have outbits : dst.map (retype N.k₁) = (ec (g (f x))).map oa.invFun := by
    simp [dst, oa, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
  have hlen := grow (xs := src) (ys := (eb (f x)).map F.outputAlphabet.invFun) (n := i) hi
  simp only [src, List.length_map] at hlen
  have h₁ := run_map M.step P.step cl
    (fun h => sl prog (fun _ => rfl) h) i
    (x := initList M src) (z := haltList M ((eb (f x)).map F.outputAlphabet.invFun)) hi
  have h₂ := run_map N.step P.step cr
    (fun h => sr prog (fun _ => rfl) h) j
    (x := initList N mid) (z := haltList N dst) hj
  rw [start, ← bits, handoff] at h₁
  rw [finish] at h₂
  refine ⟨⟨j + i, ?_⟩, ?_⟩
  · change (flip bind P.step)^[j + i] (some (initList P src)) = _
    rw [Function.iterate_add_apply]
    exact ((congrArg ((flip bind P.step)^[j]) h₁).trans h₂).trans
      (congrArg (fun ys : List (P.Γ P.k₁) => some (haltList P ys)) outbits)
  · simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.add_le_add
      (hjL.trans (eval_mono _ (hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hiL) _))))
      hiL

/- ### Section 2: Simple Primitive Machines (`nil`, `cons`, `tail`, `headD`) -/

@[simp] lemma map_refl_inv (l : List Bool) : List.map (Equiv.refl Bool).invFun l = l := List.map_id l

lemma map_cast_inv {α β : Type} (e : α = β) (x : List β) :
    List.map (Equiv.cast e).invFun x = cast (congrArg List e.symm) x := by
  cases e; exact List.map_id x

noncomputable def poly_id_mk (M : FinTM2) (h0 : M.Γ M.k₀ = Bool) (h1 : M.Γ M.k₁ = Bool)
    (f : List Bool → List Bool) (p : Polynomial ℕ)
    (h : ∀ x : List Bool,
      RIn M.step (initList M (cast (congrArg List h0.symm) x))
        (some (haltList M (cast (congrArg List h1.symm) (f x)))) (p.eval x.length)) :
    Nonempty (TM2ComputableInPolyTime id id f) :=
  ⟨{ tm := M
     inputAlphabet := Equiv.cast h0
     outputAlphabet := Equiv.cast h1
     time := p
     outputsFun := fun x => by
       have hm0 : List.map (Equiv.cast h0).invFun x = cast (congrArg List h0.symm) x :=
         map_cast_inv h0 x
       have hm1 : List.map (Equiv.cast h1).invFun (f x) = cast (congrArg List h1.symm) (f x) :=
         map_cast_inv h1 (f x)
       simpa only [id_eq, hm0, hm1] using rIn_to_outputsInTime M _ _ _ (h x) }⟩

noncomputable def poly_head_mk (M : FinTM2) (h0 : M.Γ M.k₀ = Bool) (h1 : M.Γ M.k₁ = Bool)
    (f : List Bool → Bool) (p : Polynomial ℕ)
    (h : ∀ x : List Bool,
      RIn M.step (initList M (cast (congrArg List h0.symm) x))
        (some (haltList M (cast (congrArg List h1.symm) [f x]))) (p.eval x.length)) :
    TM2ComputableInPolyTime id (fun b : Bool => [b]) f where
  tm := M
  inputAlphabet := Equiv.cast h0
  outputAlphabet := Equiv.cast h1
  time := p
  outputsFun := fun x => by
    have hm0 : List.map (Equiv.cast h0).invFun x = cast (congrArg List h0.symm) x :=
      map_cast_inv h0 x
    have hm1 : List.map (Equiv.cast h1).invFun [f x] = cast (congrArg List h1.symm) [f x] :=
      map_cast_inv h1 [f x]
    simpa only [id_eq, hm0, hm1] using rIn_to_outputsInTime M _ _ _ (h x)

section Primitives

def nilTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .pop () (fun _ o => o)
    (.branch (fun v => v.isSome) (.load (fun _ => none) (.goto fun _ => ())) (.load (fun _ => none) .halt))

lemma nilTM_run (x : List Bool) :
    RIn nilTM.step ⟨some (), none, fun _ => x⟩ (some (haltList nilTM [])) (x.length + 1) := by
  induction x with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (nilTM.m ()) none (fun _ => [])) = _
    simp only [nilTM, TM2.stepAux, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.tail_nil, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
  | cons b x ih =>
    have hs : nilTM.step ⟨some (), none, fun _ => b :: x⟩ = some ⟨some (), none, fun _ => x⟩ := by
      change some (TM2.stepAux (nilTM.m ()) none (fun _ => b :: x)) = _
      simp only [nilTM, TM2.stepAux, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
    exact ((RIn.single hs).trans ih).mono (by simp; omega)

lemma poly_nil : Nonempty (TM2ComputableInPolyTime id id (fun _ : List Bool => ([] : List Bool))) :=
  poly_id_mk nilTM rfl rfl _ (Polynomial.X + Polynomial.C 1) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hinit : initList nilTM x = ⟨some (), none, fun _ => x⟩ := by
      apply cfg_ext <;> try rfl
    have h := nilTM_run x
    rw [← hinit] at h
    exact h

def consTM (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .push () (fun _ => b) .halt

lemma poly_cons (b : Bool) :
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => b :: x)) :=
  poly_id_mk (consTM b) rfl rfl _ 1 fun x => by
    simp only [Polynomial.eval_one]
    refine RIn.single ?_
    change some (TM2.stepAux ((consTM b).m ()) () (initList (consTM b) x).stk) = _
    simp only [consTM, TM2.stepAux, initList, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl

def tailTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun _ _ => ()) .halt

lemma poly_tail : Nonempty (TM2ComputableInPolyTime id id (List.tail : List Bool → List Bool)) :=
  poly_id_mk tailTM rfl rfl _ 1 fun x => by
    simp only [Polynomial.eval_one]
    refine RIn.single ?_
    change some (TM2.stepAux (tailTM.m ()) () (initList tailTM x).stk) = _
    simp only [tailTM, TM2.stepAux, initList, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl

inductive HeadL | init | drain deriving DecidableEq
instance : Fintype HeadL := ⟨{.init, .drain}, by intro x; cases x <;> simp⟩

def headTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := HeadL
  main := .init
  σ := Option Bool × Option Bool
  initialState := (none, none)
  m
    | .init => .pop () (fun _ o => (o, none)) (.goto fun _ => .drain)
    | .drain => .pop () (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.load (fun v => (v.1, none)) (.goto fun _ => .drain))
          (.push () (fun v => v.1.getD false) (.load (fun _ => (none, none)) .halt)))

lemma headTM_drain (b : Bool) (r : List Bool) :
    RIn headTM.step ⟨some .drain, (some b, none), fun _ => r⟩
      (some (haltList headTM [b])) (r.length + 1) := by
  induction r with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (headTM.m .drain) (some b, none) (fun _ => [])) = _
    simp only [headTM, TM2.stepAux, List.head?_nil, Option.isSome_none, Bool.cond_false,
      Option.getD_some, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
  | cons c r ih =>
    have hs : headTM.step ⟨some .drain, (some b, none), fun _ => c :: r⟩ =
        some ⟨some .drain, (some b, none), fun _ => r⟩ := by
      change some (TM2.stepAux (headTM.m .drain) (some b, none) (fun _ => c :: r)) = _
      simp only [headTM, TM2.stepAux, List.head?_cons, Option.isSome_some, Bool.cond_true]
      apply congrArg some; apply cfg_ext <;> try rfl
    exact ((RIn.single hs).trans ih).mono (by simp; omega)

lemma headTM_run (x : List Bool) :
    RIn headTM.step (initList headTM x) (some (haltList headTM [x.headD false])) (x.length + 2) := by
  cases x with
  | nil =>
    have h1 : headTM.step (initList headTM []) = some ⟨some .drain, (none, none), fun _ => []⟩ := by
      change some (TM2.stepAux (headTM.m .init) (none, none) (initList headTM []).stk) = _
      simp only [headTM, TM2.stepAux, initList, List.head?_nil]
      apply congrArg some; apply cfg_ext <;> try rfl
    have h2 : headTM.step ⟨some .drain, (none, none), fun _ => []⟩ =
        some (haltList headTM [false]) := by
      change some (TM2.stepAux (headTM.m .drain) (none, none) (fun _ => [])) = _
      simp only [headTM, TM2.stepAux, List.head?_nil, Option.isSome_none, Bool.cond_false,
        Option.getD_none, haltList]
      apply congrArg some; apply cfg_ext <;> try rfl
    exact ((RIn.single h1).trans (RIn.single h2)).mono (by simp)
  | cons b r =>
    have h1 : headTM.step (initList headTM (b :: r)) =
        some ⟨some .drain, (some b, none), fun _ => r⟩ := by
      change some (TM2.stepAux (headTM.m .init) (none, none) (initList headTM (b :: r)).stk) = _
      simp only [headTM, TM2.stepAux, initList, List.head?_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
    exact ((RIn.single h1).trans (headTM_drain b r)).mono (by simp; omega)

noncomputable def headTMPoly : TM2ComputableInPolyTime id (fun b : Bool => [b]) (fun x : List Bool => x.headD false) :=
  poly_head_mk headTM rfl rfl _ (Polynomial.X + Polynomial.C 2) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact headTM_run x

end Primitives

/- ### Section 3: `delimit`, `undelimitFst`, `undelimitSnd`, and `sq` -/

section DelimitAndSq

inductive DelimK | inp | rev | out deriving DecidableEq
instance : Fintype DelimK := ⟨{.inp, .rev, .out}, by intro k; cases k <;> simp⟩

inductive DelimL | rev | emit deriving DecidableEq
instance : Fintype DelimL := ⟨{.rev, .emit}, by intro l; cases l <;> simp⟩

def delimStk (i r o : List Bool) : DelimK → List Bool
  | .inp => i
  | .rev => r
  | .out => o

@[simp] lemma delimStk_inp (i r o : List Bool) : delimStk i r o .inp = i := rfl
@[simp] lemma delimStk_rev (i r o : List Bool) : delimStk i r o .rev = r := rfl
@[simp] lemma delimStk_out (i r o : List Bool) : delimStk i r o .out = o := rfl

@[simp] lemma delim_upd_inp (i r o i' : List Bool) :
    update (delimStk i r o) .inp i' = delimStk i' r o := by
  funext k; cases k <;> simp [delimStk, update]

@[simp] lemma delim_upd_rev (i r o r' : List Bool) :
    update (delimStk i r o) .rev r' = delimStk i r' o := by
  funext k; cases k <;> simp [delimStk, update]

@[simp] lemma delim_upd_out (i r o o' : List Bool) :
    update (delimStk i r o) .out o' = delimStk i r o' := by
  funext k; cases k <;> simp [delimStk, update]

def delimTM : FinTM2 where
  K := DelimK
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := DelimL
  main := .rev
  σ := Option Bool
  initialState := none
  m
    | .rev => .pop .inp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push .rev (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => .rev)))
          (.push .out (fun _ => false) (.load (fun _ => none) (.goto fun _ => .emit))))
    | .emit => .pop .rev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push .out (fun v => v.getD false)
            (.push .out (fun _ => true) (.load (fun _ => none) (.goto fun _ => .emit))))
          (.load (fun _ => none) .halt))

lemma delimTM_rev (x r : List Bool) :
    RIn delimTM.step ⟨some .rev, none, delimStk x r []⟩
      (some ⟨some .emit, none, delimStk [] (x.reverse ++ r) [false]⟩) (x.length + 1) := by
  induction x generalizing r with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (delimTM.m .rev) none (delimStk [] r [])) = _
    simp only [delimTM, TM2.stepAux, delimStk_inp, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b x ih =>
    have hs : delimTM.step ⟨some .rev, none, delimStk (b :: x) r []⟩ =
        some ⟨some .rev, none, delimStk x (b :: r) []⟩ := by
      change some (TM2.stepAux (delimTM.m .rev) none (delimStk (b :: x) r [])) = _
      simp only [delimTM, TM2.stepAux, delimStk_inp, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (b :: r)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by simp; omega)

lemma delimTM_emit (r a : List Bool) :
    RIn delimTM.step ⟨some .emit, none, delimStk [] r (delimit a)⟩
      (some (haltList delimTM (delimit (r.reverse ++ a)))) (r.length + 1) := by
  induction r generalizing a with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (delimTM.m .emit) none (delimStk [] [] (delimit a))) = _
    simp only [delimTM, TM2.stepAux, delimStk_rev, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b r ih =>
    have hs : delimTM.step ⟨some .emit, none, delimStk [] (b :: r) (delimit a)⟩ =
        some ⟨some .emit, none, delimStk [] r (delimit (b :: a))⟩ := by
      change some (TM2.stepAux (delimTM.m .emit) none (delimStk [] (b :: r) (delimit a))) = _
      simp only [delimTM, TM2.stepAux, delimStk_rev, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons, delimit]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (b :: a)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by simp; omega)

lemma poly_delimit : Nonempty (TM2ComputableInPolyTime id id delimit) :=
  poly_id_mk delimTM rfl rfl delimit (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := delimTM_rev x []
    simp only [List.append_nil] at h1
    have h2 := delimTM_emit x.reverse []
    simp only [List.reverse_reverse, List.append_nil] at h2
    have hcomb := h1.trans h2
    have hinit : initList delimTM x = ⟨some .rev, none, delimStk x [] []⟩ := by
      apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    rw [← hinit] at hcomb
    exact hcomb.mono (by simp only [List.length_reverse]; omega)

inductive UfK | inp | rev | out deriving DecidableEq
instance : Fintype UfK := ⟨{.inp, .rev, .out}, by intro k; cases k <;> simp⟩

inductive UfL | scan | drain | emit | clear deriving DecidableEq
instance : Fintype UfL := ⟨{.scan, .drain, .emit, .clear}, by intro l; cases l <;> simp⟩

def ufStk (i r o : List Bool) : UfK → List Bool
  | .inp => i
  | .rev => r
  | .out => o

@[simp] lemma ufStk_inp (i r o : List Bool) : ufStk i r o .inp = i := rfl
@[simp] lemma ufStk_rev (i r o : List Bool) : ufStk i r o .rev = r := rfl
@[simp] lemma ufStk_out (i r o : List Bool) : ufStk i r o .out = o := rfl

@[simp] lemma uf_upd_inp (i r o i' : List Bool) :
    update (ufStk i r o) .inp i' = ufStk i' r o := by
  funext k; cases k <;> simp [ufStk, update]

@[simp] lemma uf_upd_rev (i r o r' : List Bool) :
    update (ufStk i r o) .rev r' = ufStk i r' o := by
  funext k; cases k <;> simp [ufStk, update]

@[simp] lemma uf_upd_out (i r o o' : List Bool) :
    update (ufStk i r o) .out o' = ufStk i r o' := by
  funext k; cases k <;> simp [ufStk, update]

def ufTM : FinTM2 where
  K := UfK
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := UfL
  main := .scan
  σ := Option Bool × Option Bool
  initialState := (none, none)
  m
    | .scan => .pop .inp (fun _ o => (o, none))
        (.branch (fun v => v.1 == some true)
          (.pop .inp (fun v o => (v.1, o))
            (.branch (fun v => v.2.isSome)
              (.push .rev (fun v => v.2.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => .scan)))
              (.load (fun _ => (none, none)) (.goto fun _ => .clear))))
          (.branch (fun v => v.1 == some false)
            (.load (fun _ => (none, none)) (.goto fun _ => .drain))
            (.load (fun _ => (none, none)) (.goto fun _ => .clear))))
    | .drain => .pop .inp (fun _ o => (o, none))
        (.branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) (.goto fun _ => .drain))
          (.load (fun _ => (none, none)) (.goto fun _ => .emit)))
    | .emit => .pop .rev (fun _ o => (o, none))
        (.branch (fun v => v.1.isSome)
          (.push .out (fun v => v.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => .emit)))
          (.load (fun _ => (none, none)) .halt))
    | .clear => .pop .rev (fun _ o => (o, none))
        (.branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) (.goto fun _ => .clear))
          (.load (fun _ => (none, none)) .halt))

lemma ufTM_drain (rest rev : List Bool) :
    RIn ufTM.step ⟨some .drain, (none, none), ufStk rest rev []⟩
      (some ⟨some .emit, (none, none), ufStk [] rev []⟩) (rest.length + 1) := by
  induction rest with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (ufTM.m .drain) (none, none) (ufStk [] rev [])) = _
    simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_nil, Option.isSome_none, Bool.cond_false]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b rest ih =>
    have hs : ufTM.step ⟨some .drain, (none, none), ufStk (b :: rest) rev []⟩ =
        some ⟨some .drain, (none, none), ufStk rest rev []⟩ := by
      change some (TM2.stepAux (ufTM.m .drain) (none, none) (ufStk (b :: rest) rev [])) = _
      simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    exact ((RIn.single hs).trans ih).mono (by simp; omega)

lemma ufTM_emit (r o : List Bool) :
    RIn ufTM.step ⟨some .emit, (none, none), ufStk [] r o⟩
      (some (haltList ufTM (r.reverse ++ o))) (r.length + 1) := by
  induction r generalizing o with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (ufTM.m .emit) (none, none) (ufStk [] [] o)) = _
    simp only [ufTM, TM2.stepAux, ufStk_rev, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.nil_append, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b r ih =>
    have hs : ufTM.step ⟨some .emit, (none, none), ufStk [] (b :: r) o⟩ =
        some ⟨some .emit, (none, none), ufStk [] r (b :: o)⟩ := by
      change some (TM2.stepAux (ufTM.m .emit) (none, none) (ufStk [] (b :: r) o)) = _
      simp only [ufTM, TM2.stepAux, ufStk_rev, List.head?_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (b :: o)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by simp; omega)

lemma ufTM_clear (r : List Bool) :
    RIn ufTM.step ⟨some .clear, (none, none), ufStk [] r []⟩
      (some (haltList ufTM [])) (r.length + 1) := by
  induction r with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (ufTM.m .clear) (none, none) (ufStk [] [] [])) = _
    simp only [ufTM, TM2.stepAux, ufStk_rev, List.head?_nil, Option.isSome_none, Bool.cond_false,
      haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b r ih =>
    have hs : ufTM.step ⟨some .clear, (none, none), ufStk [] (b :: r) []⟩ =
        some ⟨some .clear, (none, none), ufStk [] r []⟩ := by
      change some (TM2.stepAux (ufTM.m .clear) (none, none) (ufStk [] (b :: r) [])) = _
      simp only [ufTM, TM2.stepAux, ufStk_rev, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    exact ((RIn.single hs).trans ih).mono (by simp; omega)

lemma ufTM_scan (n : ℕ) (x acc : List Bool) (hx : x.length ≤ n) :
    RIn ufTM.step ⟨some .scan, (none, none), ufStk x acc []⟩
      (some (haltList ufTM (match undelimit x with | some p => acc.reverse ++ p.1 | none => [])))
      (2 * x.length + acc.length + 3) := by
  induction n generalizing x acc with
  | zero =>
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    have hs : ufTM.step ⟨some .scan, (none, none), ufStk [] acc []⟩ =
        some ⟨some .clear, (none, none), ufStk [] acc []⟩ := by
      change some (TM2.stepAux (ufTM.m .scan) (none, none) (ufStk [] acc [])) = _
      simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_nil]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    exact ((RIn.single hs).trans (ufTM_clear acc)).mono (by simp; omega)
  | succ n ih =>
    cases x with
    | nil =>
      have hs : ufTM.step ⟨some .scan, (none, none), ufStk [] acc []⟩ =
          some ⟨some .clear, (none, none), ufStk [] acc []⟩ := by
        change some (TM2.stepAux (ufTM.m .scan) (none, none) (ufStk [] acc [])) = _
        simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_nil]
        apply congrArg some; apply cfg_ext <;> try rfl
        funext k; cases k <;> rfl
      exact ((RIn.single hs).trans (ufTM_clear acc)).mono (by simp; omega)
    | cons a rest =>
      cases a with
      | false =>
        have hs : ufTM.step ⟨some .scan, (none, none), ufStk (false :: rest) acc []⟩ =
            some ⟨some .drain, (none, none), ufStk rest acc []⟩ := by
          change some (TM2.stepAux (ufTM.m .scan) (none, none) (ufStk (false :: rest) acc [])) = _
          simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_cons, List.tail_cons]
          apply congrArg some; apply cfg_ext <;> try rfl
          funext k; cases k <;> rfl
        have hd := ufTM_drain rest acc
        have he := ufTM_emit acc []
        simp only [List.append_nil] at he
        have hcomb := ((RIn.single hs).trans hd).trans he
        erw [show (match undelimit (false :: rest) with | some p => acc.reverse ++ p.1 | none => []) =
          acc.reverse from by dsimp only [undelimit]; rw [List.append_nil]]
        exact hcomb.mono (by simp; omega)
      | true =>
        cases rest with
        | nil =>
          have hs : ufTM.step ⟨some .scan, (none, none), ufStk [true] acc []⟩ =
              some ⟨some .clear, (none, none), ufStk [] acc []⟩ := by
            change some (TM2.stepAux (ufTM.m .scan) (none, none) (ufStk [true] acc [])) = _
            simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_cons, List.tail_cons,
              List.head?_nil, Option.isSome_none, Bool.cond_false]
            apply congrArg some; apply cfg_ext <;> try rfl
            funext k; cases k <;> rfl
          exact ((RIn.single hs).trans (ufTM_clear acc)).mono (by simp; omega)
        | cons b rest' =>
          have hs : ufTM.step ⟨some .scan, (none, none), ufStk (true :: b :: rest') acc []⟩ =
              some ⟨some .scan, (none, none), ufStk rest' (b :: acc) []⟩ := by
            change some (TM2.stepAux (ufTM.m .scan) (none, none) (ufStk (true :: b :: rest') acc [])) = _
            simp only [ufTM, TM2.stepAux, ufStk_inp, List.head?_cons, List.tail_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some]
            apply congrArg some; apply cfg_ext <;> try rfl
            funext k; cases k <;> rfl
          have hrest := ih rest' (b :: acc) (by simp only [List.length_cons] at hx; omega)
          have hcomb := (RIn.single hs).trans hrest
          cases hu : undelimit rest' with
          | none =>
            simp only [undelimit, hu, Option.map_none]
            rw [hu] at hcomb
            exact hcomb.mono (by simp; omega)
          | some p =>
            simp only [undelimit, hu, Option.map_some, List.reverse_cons, List.append_assoc,
              List.singleton_append] at hcomb ⊢
            exact hcomb.mono (by simp; omega)

lemma poly_undelimitFst :
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.fst)) :=
  poly_id_mk ufTM rfl rfl _ (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := ufTM_scan x.length x [] le_rfl
    have hinit : initList ufTM x = ⟨some .scan, (none, none), ufStk x [] []⟩ := by
      apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    rw [← hinit] at h
    have hout : (match undelimit x with | some p => ([] : List Bool).reverse ++ p.1 | none => []) =
        (undelimit x).elim [] Prod.fst := by
      cases hux : undelimit x <;> try simp [hux]
    erw [hout] at h
    exact h.mono (by simp)

def usTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Option Bool
  initialState := (none, none)
  m _ := .pop () (fun _ o => (o, none))
    (.branch (fun v => v.1 == some true)
      (.pop () (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) (.goto fun _ => ()))
          (.load (fun _ => (none, none)) .halt)))
      (.load (fun _ => (none, none)) .halt))

lemma usTM_run (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    RIn usTM.step ⟨some (), (none, none), fun _ => x⟩
      (some (haltList usTM ((undelimit x).elim [] Prod.snd))) (x.length + 1) := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    refine RIn.single ?_
    change some (TM2.stepAux (usTM.m ()) (none, none) (fun _ => [])) = _
    simp [usTM, TM2.stepAux, undelimit, haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
  | succ n ih =>
    cases x with
    | nil =>
      refine (RIn.single ?_).mono (by simp)
      change some (TM2.stepAux (usTM.m ()) (none, none) (fun _ => [])) = _
      simp [usTM, TM2.stepAux, undelimit, haltList]
      apply congrArg some; apply cfg_ext <;> try rfl
    | cons a rest =>
      cases a with
      | false =>
        refine (RIn.single ?_).mono (by omega)
        change some (TM2.stepAux (usTM.m ()) (none, none) (fun _ => false :: rest)) = _
        simp [usTM, TM2.stepAux, undelimit, haltList]
        apply congrArg some; apply cfg_ext <;> try rfl
      | true =>
        cases rest with
        | nil =>
          refine (RIn.single ?_).mono (by simp)
          change some (TM2.stepAux (usTM.m ()) (none, none) (fun _ => [true])) = _
          simp [usTM, TM2.stepAux, undelimit, haltList, update_self]
          apply congrArg some; apply cfg_ext <;> try rfl
        | cons b rest' =>
          have hs : usTM.step ⟨some (), (none, none), fun _ => true :: b :: rest'⟩ =
              some ⟨some (), (none, none), fun _ => rest'⟩ := by
            change some (TM2.stepAux (usTM.m ()) (none, none) (fun _ => true :: b :: rest')) = _
            simp [usTM, TM2.stepAux, update_self]
            apply congrArg some; apply cfg_ext <;> try rfl
          have hrest := ih rest' (by simp only [List.length_cons] at hx; omega)
          have heq : (undelimit (true :: b :: rest')).elim [] Prod.snd =
              (undelimit rest').elim [] Prod.snd := by
            cases hu : undelimit rest'
            · simp only [undelimit, hu, Option.map_none, Option.elim_none]
            · simp only [undelimit, hu, Option.map_some, Option.elim_some]
          erw [heq]
          exact ((RIn.single hs).trans hrest).mono (by simp; omega)

lemma poly_undelimitSnd :
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.snd)) :=
  poly_id_mk usTM rfl rfl _ (Polynomial.X + Polynomial.C 1) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hinit : initList usTM x = ⟨some (), (none, none), fun _ => x⟩ := by
      apply cfg_ext <;> try rfl
    have h := usTM_run x.length x le_rfl
    rw [← hinit] at h
    exact h

inductive SqK | inp | cnt | tmp | tmp2 | out deriving DecidableEq
instance : Fintype SqK := ⟨{.inp, .cnt, .tmp, .tmp2, .out}, by intro k; cases k <;> simp⟩

inductive SqL | copy | outer | inner | restore | drain deriving DecidableEq
instance : Fintype SqL := ⟨{.copy, .outer, .inner, .restore, .drain}, by intro l; cases l <;> simp⟩

def sqStk (i c t t2 o : List Bool) : SqK → List Bool
  | .inp => i
  | .cnt => c
  | .tmp => t
  | .tmp2 => t2
  | .out => o

@[simp] lemma sqStk_inp (i c t t2 o : List Bool) : sqStk i c t t2 o .inp = i := rfl
@[simp] lemma sqStk_cnt (i c t t2 o : List Bool) : sqStk i c t t2 o .cnt = c := rfl
@[simp] lemma sqStk_tmp (i c t t2 o : List Bool) : sqStk i c t t2 o .tmp = t := rfl
@[simp] lemma sqStk_tmp2 (i c t t2 o : List Bool) : sqStk i c t t2 o .tmp2 = t2 := rfl
@[simp] lemma sqStk_out (i c t t2 o : List Bool) : sqStk i c t t2 o .out = o := rfl

@[simp] lemma sq_upd_inp (i c t t2 o i' : List Bool) :
    update (sqStk i c t t2 o) .inp i' = sqStk i' c t t2 o := by
  funext k; cases k <;> simp [sqStk, update]

@[simp] lemma sq_upd_cnt (i c t t2 o c' : List Bool) :
    update (sqStk i c t t2 o) .cnt c' = sqStk i c' t t2 o := by
  funext k; cases k <;> simp [sqStk, update]

@[simp] lemma sq_upd_tmp (i c t t2 o t' : List Bool) :
    update (sqStk i c t t2 o) .tmp t' = sqStk i c t' t2 o := by
  funext k; cases k <;> simp [sqStk, update]

@[simp] lemma sq_upd_tmp2 (i c t t2 o t2' : List Bool) :
    update (sqStk i c t t2 o) .tmp2 t2' = sqStk i c t t2' o := by
  funext k; cases k <;> simp [sqStk, update]

@[simp] lemma sq_upd_out (i c t t2 o o' : List Bool) :
    update (sqStk i c t t2 o) .out o' = sqStk i c t t2 o' := by
  funext k; cases k <;> simp [sqStk, update]

def sqTM : FinTM2 where
  K := SqK
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := SqL
  main := .copy
  σ := Option Bool
  initialState := none
  m
    | .copy => .pop .inp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push .cnt (fun _ => false)
            (.push .tmp (fun _ => false) (.load (fun _ => none) (.goto fun _ => .copy))))
          (.load (fun _ => none) (.goto fun _ => .outer)))
    | .outer => .pop .cnt (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto fun _ => .inner))
          (.load (fun _ => none) (.goto fun _ => .drain)))
    | .inner => .pop .tmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push .out (fun _ => false)
            (.push .tmp2 (fun _ => false) (.load (fun _ => none) (.goto fun _ => .inner))))
          (.load (fun _ => none) (.goto fun _ => .restore)))
    | .restore => .pop .tmp2 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push .tmp (fun _ => false) (.load (fun _ => none) (.goto fun _ => .restore)))
          (.load (fun _ => none) (.goto fun _ => .outer)))
    | .drain => .pop .tmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto fun _ => .drain))
          (.load (fun _ => none) .halt))

lemma sqTM_copy (x c t : List Bool) :
    RIn sqTM.step ⟨some .copy, none, sqStk x c t [] []⟩
      (some ⟨some .outer, none, sqStk [] (List.replicate x.length false ++ c)
        (List.replicate x.length false ++ t) [] []⟩) (x.length + 1) := by
  induction x generalizing c t with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (sqTM.m .copy) none (sqStk [] c t [] [])) = _
    simp only [sqTM, TM2.stepAux, sqStk_inp, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.length_nil, List.replicate_zero, List.nil_append]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b x ih =>
    have hs : sqTM.step ⟨some .copy, none, sqStk (b :: x) c t [] []⟩ =
        some ⟨some .copy, none, sqStk x (false :: c) (false :: t) [] []⟩ := by
      change some (TM2.stepAux (sqTM.m .copy) none (sqStk (b :: x) c t [] [])) = _
      simp only [sqTM, TM2.stepAux, sqStk_inp, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (false :: c) (false :: t)
    have hrep1 : List.replicate 1 false = [false] := rfl
    erw [List.length_cons, List.replicate_add, hrep1, List.append_assoc, List.append_assoc,
      List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by omega)

lemma sqTM_inner (c t t2 o : List Bool) :
    RIn sqTM.step ⟨some .inner, none, sqStk [] c t t2 o⟩
      (some ⟨some .restore, none, sqStk [] c [] (List.replicate t.length false ++ t2)
        (List.replicate t.length false ++ o)⟩) (t.length + 1) := by
  induction t generalizing t2 o with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (sqTM.m .inner) none (sqStk [] c [] t2 o)) = _
    simp only [sqTM, TM2.stepAux, sqStk_tmp, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.length_nil, List.replicate_zero, List.nil_append]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b t ih =>
    have hs : sqTM.step ⟨some .inner, none, sqStk [] c (b :: t) t2 o⟩ =
        some ⟨some .inner, none, sqStk [] c t (false :: t2) (false :: o)⟩ := by
      change some (TM2.stepAux (sqTM.m .inner) none (sqStk [] c (b :: t) t2 o)) = _
      simp only [sqTM, TM2.stepAux, sqStk_tmp, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (false :: t2) (false :: o)
    have hrep1 : List.replicate 1 false = [false] := rfl
    erw [List.length_cons, List.replicate_add, hrep1, List.append_assoc, List.append_assoc,
      List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by omega)

lemma sqTM_restore (c t t2 o : List Bool) :
    RIn sqTM.step ⟨some .restore, none, sqStk [] c t t2 o⟩
      (some ⟨some .outer, none, sqStk [] c (List.replicate t2.length false ++ t) [] o⟩)
      (t2.length + 1) := by
  induction t2 generalizing t with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (sqTM.m .restore) none (sqStk [] c t [] o)) = _
    simp only [sqTM, TM2.stepAux, sqStk_tmp2, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.length_nil, List.replicate_zero, List.nil_append]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b t2 ih =>
    have hs : sqTM.step ⟨some .restore, none, sqStk [] c t (b :: t2) o⟩ =
        some ⟨some .restore, none, sqStk [] c (false :: t) t2 o⟩ := by
      change some (TM2.stepAux (sqTM.m .restore) none (sqStk [] c t (b :: t2) o)) = _
      simp only [sqTM, TM2.stepAux, sqStk_tmp2, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hrest := ih (false :: t)
    have hrep1 : List.replicate 1 false = [false] := rfl
    erw [List.length_cons, List.replicate_add, hrep1, List.append_assoc, List.singleton_append]
    exact ((RIn.single hs).trans hrest).mono (by omega)

lemma sqTM_drain (t o : List Bool) :
    RIn sqTM.step ⟨some .drain, none, sqStk [] [] t [] o⟩
      (some (haltList sqTM o)) (t.length + 1) := by
  induction t with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (sqTM.m .drain) none (sqStk [] [] [] [] o)) = _
    simp only [sqTM, TM2.stepAux, sqStk_tmp, List.head?_nil, Option.isSome_none, Bool.cond_false,
      haltList]
    apply congrArg some; apply cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  | cons b t ih =>
    have hs : sqTM.step ⟨some .drain, none, sqStk [] [] (b :: t) [] o⟩ =
        some ⟨some .drain, none, sqStk [] [] t [] o⟩ := by
      change some (TM2.stepAux (sqTM.m .drain) none (sqStk [] [] (b :: t) [] o)) = _
      simp only [sqTM, TM2.stepAux, sqStk_tmp, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    exact ((RIn.single hs).trans ih).mono (by simp; omega)

lemma sqTM_outer (c : List Bool) (n : ℕ) (o : List Bool) :
    RIn sqTM.step ⟨some .outer, none, sqStk [] c (List.replicate n false) [] o⟩
      (some (haltList sqTM (List.replicate (c.length * n) false ++ o)))
      (c.length * (2 * n + 3) + n + 2) := by
  induction c generalizing o with
  | nil =>
    have hs : sqTM.step ⟨some .outer, none, sqStk [] [] (List.replicate n false) [] o⟩ =
        some ⟨some .drain, none, sqStk [] [] (List.replicate n false) [] o⟩ := by
      change some (TM2.stepAux (sqTM.m .outer) none (sqStk [] [] (List.replicate n false) [] o)) = _
      simp only [sqTM, TM2.stepAux, sqStk_cnt, List.head?_nil, Option.isSome_none, Bool.cond_false]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hd := sqTM_drain (List.replicate n false) o
    simp only [List.length_nil, zero_mul, List.replicate_zero, List.nil_append]
    exact ((RIn.single hs).trans hd).mono (by simp only [List.length_replicate]; omega)
  | cons b c ih =>
    have hs : sqTM.step ⟨some .outer, none, sqStk [] (b :: c) (List.replicate n false) [] o⟩ =
        some ⟨some .inner, none, sqStk [] c (List.replicate n false) [] o⟩ := by
      change some (TM2.stepAux (sqTM.m .outer) none (sqStk [] (b :: c) (List.replicate n false) [] o)) = _
      simp only [sqTM, TM2.stepAux, sqStk_cnt, List.head?_cons, Option.isSome_some, Bool.cond_true,
        List.tail_cons]
      apply congrArg some; apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    have hi := sqTM_inner c (List.replicate n false) [] o
    simp only [List.length_replicate, List.append_nil] at hi
    have hr := sqTM_restore c [] (List.replicate n false) (List.replicate n false ++ o)
    simp only [List.length_replicate, List.append_nil] at hr
    have hnext := ih (List.replicate n false ++ o)
    have hcomb := (((RIn.single hs).trans hi).trans hr).trans hnext
    erw [← List.append_assoc, ← List.replicate_add] at hcomb
    rw [List.length_cons, add_mul, one_mul]
    have hm : 1 + (n + 1) + (n + 1) + (c.length * (2 * n + 3) + n + 2) ≤
        (c.length + 1) * (2 * n + 3) + n + 2 := by
      ring_nf; omega
    exact hcomb.mono hm

lemma poly_sq :
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => List.replicate (x.length * x.length) false)) :=
  poly_id_mk sqTM rfl rfl _
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h1 := sqTM_copy x [] []
    simp only [List.append_nil] at h1
    have h2 := sqTM_outer (List.replicate x.length false) x.length []
    simp only [List.length_replicate, List.append_nil] at h2
    have hinit : initList sqTM x = ⟨some .copy, none, sqStk x [] [] [] []⟩ := by
      apply cfg_ext <;> try rfl
      funext k; cases k <;> rfl
    rw [← hinit] at h1
    have hcomb := h1.trans h2
    exact hcomb.mono (by ring_nf; omega)

end DelimitAndSq

/- ### Section 4: `branch` and `append` combinators -/

section Combinators

inductive BrAux | inp | rev | out deriving DecidableEq
instance : Fintype BrAux := ⟨{.inp, .rev, .out}, by intro k; cases k <;> simp⟩

inductive BrPh | peekInp | copyRev | emitT | emitE deriving DecidableEq
instance : Fintype BrPh := ⟨{.peekInp, .copyRev, .emitT, .emitE}, by intro l; cases l <;> simp⟩

lemma poly_branch (t e : List Bool → List Bool)
    (ht : Nonempty (TM2ComputableInPolyTime id id t))
    (he : Nonempty (TM2ComputableInPolyTime id id e)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => if x.headD false then t x else e x)) := by
  obtain ⟨T⟩ := ht
  obtain ⟨E⟩ := he
  let M := T.tm
  let N := E.tm
  letI := M.kDecidableEq
  letI := N.kDecidableEq
  let I := BrAux ⊕ (M.K ⊕ N.K)
  let A : I → Type
    | .inl _ => Bool
    | .inr (.inl k) => M.Γ k
    | .inr (.inr k) => N.Γ k
  let Q := BrPh ⊕ (M.Λ ⊕ N.Λ)
  let V := (Option Bool × Bool) × (M.σ × N.σ)
  let locM (k : M.K) : I := if k = M.k₁ then Sum.inl .out else Sum.inr (Sum.inl k)
  have injM : Injective locM := by
    intro i j h
    by_cases hi : i = M.k₁ <;> by_cases hj : j = M.k₁ <;> simp_all [locM] <;> try exact Sum.inl.inj (Sum.inr.inj h)
  let symM (k : M.K) : M.Γ k ≃ A (locM k) := by
    by_cases h : k = M.k₁
    · subst k
      let eqv : (Sum.inl .out : I) = locM M.k₁ := by simp [locM]
      exact T.outputAlphabet.trans (Equiv.cast (congrArg A eqv))
    · unfold locM; rw [if_neg h]
  let locN (k : N.K) : I := if k = N.k₁ then Sum.inl .out else Sum.inr (Sum.inr k)
  have injN : Injective locN := by
    intro i j h
    by_cases hi : i = N.k₁ <;> by_cases hj : j = N.k₁ <;> simp_all [locN] <;> try exact Sum.inr.inj (Sum.inr.inj h)
  let symN (k : N.K) : N.Γ k ≃ A (locN k) := by
    by_cases h : k = N.k₁
    · subst k
      let eqv : (Sum.inl .out : I) = locN N.k₁ := by simp [locN]
      exact E.outputAlphabet.trans (Equiv.cast (congrArg A eqv))
    · unfold locN; rw [if_neg h]
  let LM : M.K ↪ I := ⟨locM, injM⟩
  let LN : N.K ↪ I := ⟨locN, injN⟩
  letI decI : DecidableEq I := inferInstanceAs (DecidableEq (BrAux ⊕ (M.K ⊕ N.K)))
  obtain ⟨pM, cM, sM, iM, hM⟩ := frame M (A := A) (Q := Q) (V := V) LM symM
    (fun v => ((none, false), (v, N.initialState))) (fun v => v.2.1) (fun _ => rfl)
    (fun l => Sum.inr (Sum.inl l)) none
  obtain ⟨pN, cN, sN, iN, hN⟩ := frame N (A := A) (Q := Q) (V := V) LN symN
    (fun v => ((none, false), (M.initialState, v))) (fun v => v.2.2) (fun _ => rfl)
    (fun l => Sum.inr (Sum.inr l)) none
  let phStmt : BrPh → TM2.Stmt A Q V
    | .peekInp => .peek (Sum.inl .inp) (fun v o => ((none, o.getD false), v.2))
        (.goto fun _ => Sum.inl .copyRev)
    | .copyRev => .pop (Sum.inl .inp) (fun v o => ((o, v.1.2), v.2))
        (.branch (fun v => v.1.1.isSome)
          (.push (Sum.inl .rev) (fun v => v.1.1.getD false)
            (.load (fun v => ((none, v.1.2), v.2)) (.goto fun _ => Sum.inl .copyRev)))
          (.branch (fun v => v.1.2)
            (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inl .emitT))
            (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inl .emitE))))
    | .emitT => .pop (Sum.inl .rev) (fun v o => ((o, false), v.2))
        (.branch (fun v => v.1.1.isSome)
          (.push (LM M.k₀) (fun v => symM M.k₀ (T.inputAlphabet.invFun (v.1.1.getD false)))
            (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inl .emitT)))
          (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inr (Sum.inl M.main))))
    | .emitE => .pop (Sum.inl .rev) (fun v o => ((o, false), v.2))
        (.branch (fun v => v.1.1.isSome)
          (.push (LN N.k₀) (fun v => symN N.k₀ (E.inputAlphabet.invFun (v.1.1.getD false)))
            (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inl .emitE)))
          (.load (fun v => ((none, false), v.2)) (.goto fun _ => Sum.inr (Sum.inr N.main))))
  let prog : Q → TM2.Stmt A Q V := Sum.elim phStmt (Sum.elim pM pN)
  let P : FinTM2 := {
    K := I, kDecidableEq := decI,
    kFin := by letI := M.kFin; letI := N.kFin; exact inferInstanceAs (Fintype (BrAux ⊕ (M.K ⊕ N.K)))
    k₀ := Sum.inl .inp, k₁ := Sum.inl .out, Γ := A, Λ := Q, main := Sum.inl .peekInp
    ΛFin := by letI := M.ΛFin; letI := N.ΛFin; exact inferInstanceAs (Fintype (BrPh ⊕ (M.Λ ⊕ N.Λ)))
    σ := V, initialState := ((none, false), (M.initialState, N.initialState))
    σFin := by
      letI := M.σFin; letI := N.σFin
      exact inferInstanceAs (Fintype ((Option Bool × Bool) × (M.σ × N.σ)))
    Γk₀Fin := Bool.fintype, m := prog }
  let brStk (i r o : List Bool) : ∀ j : I, List (A j)
    | Sum.inl .inp => i
    | Sum.inl .rev => r
    | Sum.inl .out => o
    | Sum.inr _ => []
  have brStk_inp_at (i r o : List Bool) : brStk i r o (Sum.inl .inp) = i := rfl
  have brStk_rev_at (i r o : List Bool) : brStk i r o (Sum.inl .rev) = r := rfl
  have brStk_inp (i r o i' : List Bool) :
      update (brStk i r o) (Sum.inl .inp) i' = brStk i' r o := by
    funext j; by_cases h1 : j = Sum.inl .inp
    · subst h1; dsimp only [brStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have brStk_rev (i r o r' : List Bool) :
      update (brStk i r o) (Sum.inl .rev) r' = brStk i r' o := by
    funext j; by_cases h1 : j = Sum.inl .rev
    · subst h1; dsimp only [brStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have hLM_inp : LM M.k₀ ≠ Sum.inl .inp := by
    change locM M.k₀ ≠ _; unfold locM; split <;> (first | decide | (intro h; cases h))
  have hLM_rev : LM M.k₀ ≠ Sum.inl .rev := by
    change locM M.k₀ ≠ _; unfold locM; split <;> (first | decide | (intro h; cases h))
  have hLN_inp : LN N.k₀ ≠ Sum.inl .inp := by
    change locN N.k₀ ≠ _; unfold locN; split <;> (first | decide | (intro h; cases h))
  have hLN_rev : LN N.k₀ ≠ Sum.inl .rev := by
    change locN N.k₀ ≠ _; unfold locN; split <;> (first | decide | (intro h; cases h))
  have upd_swap {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) {a₁ a₂ : α}
      (hne : a₁ ≠ a₂) (v₁ : β a₁) (v₂ : β a₂) :
      update (update f a₁ v₁) a₂ v₂ = update (update f a₂ v₂) a₁ v₁ := by
    funext j
    by_cases h₂ : j = a₂
    · subst j; simp [update, hne.symm]
    · by_cases h₁ : j = a₁
      · subst j; simp [update, hne]
      · simp [update, h₁, h₂]
  have copyRev_run (x r : List Bool) (flag : Bool) :
      RIn P.step ⟨some (Sum.inl .copyRev), ((none, flag), (M.initialState, N.initialState)),
        brStk x r []⟩
        (some ⟨some (Sum.inl (if flag then .emitT else .emitE)),
          ((none, false), (M.initialState, N.initialState)),
          brStk [] (x.reverse ++ r) []⟩) (x.length + 1) := by
    induction x generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .copyRev)) _ _) = _
      cases flag <;>
        (simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, brStk_inp_at, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
          List.nil_append, brStk_inp, if_true, if_false]; rfl)
    | cons b x ih =>
      have hs : P.step ⟨some (Sum.inl .copyRev), ((none, flag), (M.initialState, N.initialState)),
          brStk (b :: x) r []⟩ =
          some ⟨some (Sum.inl .copyRev), ((none, flag), (M.initialState, N.initialState)),
          brStk x (b :: r) []⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .copyRev)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, brStk_inp_at, brStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          brStk_inp, brStk_rev]; rfl
      have hrest := ih (b :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have br_nil_eq : brStk [] [] [] = (fun _ : I => []) := by
    funext j; rcases j with (_ | _ | _) | _ <;> rfl
  have br_rev_nil (f : ∀ j : I, List (A j)) (hf : f (.inl .rev) = []) :
      update f (.inl .rev) [] = f := update_eq_self_iff.mpr hf.symm
  have emitT_run (r acc : List Bool) :
      RIn P.step ⟨some (Sum.inl .emitT), ((none, false), (M.initialState, N.initialState)),
        update (brStk [] r []) (LM M.k₀) (acc.map (fun b => symM M.k₀ (T.inputAlphabet.invFun b)))⟩
        (some (cM (initList M (((r.reverse ++ acc).map T.inputAlphabet.invFun))))) (r.length + 1) := by
    induction r generalizing acc with
    | nil =>
      rw [iM, List.reverse_nil, List.nil_append, List.map_map]
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .emitT)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLM_rev.symm, brStk_rev_at,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_swap _ hLM_rev, brStk_rev, br_nil_eq, br_rev_nil (fun _ : I => []) rfl]
      simp only [Function.comp_def]; rfl
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .emitT), ((none, false), (M.initialState, N.initialState)),
          update (brStk [] (b :: r) []) (LM M.k₀)
            (acc.map (fun b => symM M.k₀ (T.inputAlphabet.invFun b)))⟩ =
          some ⟨some (Sum.inl .emitT), ((none, false), (M.initialState, N.initialState)),
          update (brStk [] r []) (LM M.k₀)
            ((b :: acc).map (fun b => symM M.k₀ (T.inputAlphabet.invFun b)))⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .emitT)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLM_rev.symm, brStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          upd_swap _ hLM_rev, brStk_rev, update_self, update_idem, List.map_cons, Function.comp_def]
        rfl
      have hrest := ih (b :: acc)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have emitE_run (r acc : List Bool) :
      RIn P.step ⟨some (Sum.inl .emitE), ((none, false), (M.initialState, N.initialState)),
        update (brStk [] r []) (LN N.k₀) (acc.map (fun b => symN N.k₀ (E.inputAlphabet.invFun b)))⟩
        (some (cN (initList N (((r.reverse ++ acc).map E.inputAlphabet.invFun))))) (r.length + 1) := by
    induction r generalizing acc with
    | nil =>
      rw [iN, List.reverse_nil, List.nil_append, List.map_map]
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .emitE)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLN_rev.symm, brStk_rev_at,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_swap _ hLN_rev, brStk_rev, br_nil_eq, br_rev_nil (fun _ : I => []) rfl]
      simp only [Function.comp_def]; rfl
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .emitE), ((none, false), (M.initialState, N.initialState)),
          update (brStk [] (b :: r) []) (LN N.k₀)
            (acc.map (fun b => symN N.k₀ (E.inputAlphabet.invFun b)))⟩ =
          some ⟨some (Sum.inl .emitE), ((none, false), (M.initialState, N.initialState)),
          update (brStk [] r []) (LN N.k₀)
            ((b :: acc).map (fun b => symN N.k₀ (E.inputAlphabet.invFun b)))⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .emitE)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLN_rev.symm, brStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          upd_swap _ hLN_rev, brStk_rev, update_self, update_idem, List.map_cons, Function.comp_def]
        rfl
      have hrest := ih (b :: acc)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  refine ⟨{
    tm := P
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + T.time + E.time
    outputsFun := fun x => ?_ }⟩
  simp only [Equiv.invFun_as_coe, id_eq]
  rw [show List.map (⇑(Equiv.refl Bool).symm) x = x from List.map_id x,
    show List.map (⇑(Equiv.refl Bool).symm) (if x.headD false then t x else e x) =
      (if x.headD false then t x else e x) from List.map_id _]
  refine rIn_to_outputsInTime P _ _ _ ?_
  have hp : P.step (initList P x) =
      some ⟨some (Sum.inl .copyRev), ((none, x.headD false), (M.initialState, N.initialState)),
        brStk x [] []⟩ := by
    have hinit : initList P x = ⟨some (Sum.inl .peekInp), ((none, false), (M.initialState, N.initialState)),
        brStk x [] []⟩ := by
      apply cfg_ext <;> try rfl
      funext j
      by_cases hj : j = Sum.inl .inp
      · subst hj; simp [initList, P, brStk]
      · dsimp only [initList, P, update]; rw [dif_neg hj]; rcases j with (_ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl hj
    rw [hinit]
    show some (TM2.stepAux (prog (Sum.inl .peekInp)) _ _) = _
    simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, brStk_inp_at]
    apply congrArg some
    refine cfg_ext rfl ?_ rfl
    cases x <;> rfl
  have hcr := copyRev_run x [] (x.headD false)
  simp only [List.append_nil] at hcr
  cases hhd : x.headD false
  · rw [hhd] at hp
    simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hcr
    have he := emitE_run x.reverse []
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil, List.map_nil] at he
    have heq : update (brStk [] x.reverse []) (LN N.k₀) [] = brStk [] x.reverse [] := by
      rw [update_eq_self_iff]
      have gen : ∀ j : I, j ≠ Sum.inl .rev →
          brStk [] x.reverse [] j = ([] : List (A j)) := by
        intro j hr
        rcases j with (_ | _ | _) | _ <;> first | rfl | exact absurd rfl hr
      exact (gen (LN N.k₀) hLN_rev).symm
    rw [heq] at he
    have hrunE := outputsInTime_to_rIn N _ _ _ (E.outputsFun x)
    have hrunP := rIn_map N.step P.step cN (fun h => sN prog (fun _ => rfl) h) hrunE
    simp only [id_eq] at hrunP
    have hLN1 : LN N.k₁ = Sum.inl .out := by change locN N.k₁ = _; simp [locN]
    have hfin : cN (haltList N (List.map E.outputAlphabet.invFun (e x))) = haltList P (e x) := by
      rw [hN]
      apply cfg_ext <;> try rfl
      have aux (j : I) (hj : LN N.k₁ = j) (ys : List (A (LN N.k₁))) :
          update (fun k : I => ([] : List (A k))) (LN N.k₁) ys =
          update (fun k : I => ([] : List (A k))) j (ys.map (Equiv.cast (congrArg A hj))) := by
        cases hj; exact (congrArg (update (fun k : I => ([] : List (A k))) (LN N.k₁)) (List.map_id ys)).symm
      rw [aux (Sum.inl .out) hLN1 _]
      have hex : List.map (Equiv.cast (congrArg A hLN1))
          (List.map (symN N.k₁) (List.map E.outputAlphabet.invFun (e x))) = e x := by
        simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
        conv_rhs => rw [← List.map_id (e x)]
        congr 1; funext b; dsimp [symN]; rw [dif_pos rfl]; simp [Equiv.invFun_as_coe]
      rw [hex]; dsimp only
      funext j; by_cases hj : j = Sum.inl .out
      · subst hj; simp [P, haltList]
      · dsimp only [P, haltList, update]; rw [dif_neg hj, dif_neg hj]
    have hcomb := (((RIn.single hp).trans hcr).trans he).trans hrunP
    rw [hfin] at hcomb
    simp only [hhd, Bool.false_eq_true, ↓reduceIte, List.length_reverse, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hcomb.mono (by omega)
  · rw [hhd] at hp
    simp only [hhd, ↓reduceIte] at hcr
    have ht' := emitT_run x.reverse []
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil, List.map_nil] at ht'
    have heq : update (brStk [] x.reverse []) (LM M.k₀) [] = brStk [] x.reverse [] := by
      rw [update_eq_self_iff]
      have gen : ∀ j : I, j ≠ Sum.inl .rev →
          brStk [] x.reverse [] j = ([] : List (A j)) := by
        intro j hr
        rcases j with (_ | _ | _) | _ <;> first | rfl | exact absurd rfl hr
      exact (gen (LM M.k₀) hLM_rev).symm
    rw [heq] at ht'
    have hrunT := outputsInTime_to_rIn M _ _ _ (T.outputsFun x)
    have hrunP := rIn_map M.step P.step cM (fun h => sM prog (fun _ => rfl) h) hrunT
    simp only [id_eq] at hrunP
    have hLM1 : LM M.k₁ = Sum.inl .out := by change locM M.k₁ = _; simp [locM]
    have hfin : cM (haltList M (List.map T.outputAlphabet.invFun (t x))) = haltList P (t x) := by
      rw [hM]
      apply cfg_ext <;> try rfl
      have aux (j : I) (hj : LM M.k₁ = j) (ys : List (A (LM M.k₁))) :
          update (fun k : I => ([] : List (A k))) (LM M.k₁) ys =
          update (fun k : I => ([] : List (A k))) j (ys.map (Equiv.cast (congrArg A hj))) := by
        cases hj; exact (congrArg (update (fun k : I => ([] : List (A k))) (LM M.k₁)) (List.map_id ys)).symm
      rw [aux (Sum.inl .out) hLM1 _]
      have htx : List.map (Equiv.cast (congrArg A hLM1))
          (List.map (symM M.k₁) (List.map T.outputAlphabet.invFun (t x))) = t x := by
        simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
        conv_rhs => rw [← List.map_id (t x)]
        congr 1; funext b; dsimp [symM]; rw [dif_pos rfl]; simp [Equiv.invFun_as_coe]
      rw [htx]; dsimp only
      funext j; by_cases hj : j = Sum.inl .out
      · subst hj; simp [P, haltList]
      · dsimp only [P, haltList, update]; rw [dif_neg hj, dif_neg hj]
    have hcomb := (((RIn.single hp).trans hcr).trans ht').trans hrunP
    rw [hfin] at hcomb
    simp only [hhd, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact hcomb.mono (by omega)

inductive AppAux | inp | rev | save | outM | outN | out deriving DecidableEq
instance : Fintype AppAux := ⟨{.inp, .rev, .save, .outM, .outN, .out}, by intro k; cases k <;> simp⟩

inductive AppPh | revInp | dupInp | prepG | emitG | drainN | revN | drainM | revM deriving DecidableEq
instance : Fintype AppPh :=
  ⟨{.revInp, .dupInp, .prepG, .emitG, .drainN, .revN, .drainM, .revM}, by intro l; cases l <;> simp⟩

lemma poly_append (f g : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hg : Nonempty (TM2ComputableInPolyTime id id g)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => f x ++ g x)) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let M := F.tm
  let N := G.tm
  letI := M.kDecidableEq
  letI := N.kDecidableEq
  let I := AppAux ⊕ (M.K ⊕ N.K)
  let A : I → Type
    | .inl _ => Bool
    | .inr (.inl k) => M.Γ k
    | .inr (.inr k) => N.Γ k
  let Q := AppPh ⊕ (M.Λ ⊕ N.Λ)
  let V := Option Bool × (M.σ × N.σ)
  let locM (k : M.K) : I := if k = M.k₁ then Sum.inl .outM else Sum.inr (Sum.inl k)
  have injM : Injective locM := by
    intro i j h
    by_cases hi : i = M.k₁ <;> by_cases hj : j = M.k₁ <;> simp_all [locM] <;> try exact Sum.inl.inj (Sum.inr.inj h)
  let symM (k : M.K) : M.Γ k ≃ A (locM k) := by
    by_cases h : k = M.k₁
    · subst k
      let eqv : (Sum.inl .outM : I) = locM M.k₁ := by simp [locM]
      exact F.outputAlphabet.trans (Equiv.cast (congrArg A eqv))
    · unfold locM; rw [if_neg h]
  let locN (k : N.K) : I := if k = N.k₁ then Sum.inl .outN else Sum.inr (Sum.inr k)
  have injN : Injective locN := by
    intro i j h
    by_cases hi : i = N.k₁ <;> by_cases hj : j = N.k₁ <;> simp_all [locN] <;> try exact Sum.inr.inj (Sum.inr.inj h)
  let symN (k : N.K) : N.Γ k ≃ A (locN k) := by
    by_cases h : k = N.k₁
    · subst k
      let eqv : (Sum.inl .outN : I) = locN N.k₁ := by simp [locN]
      exact G.outputAlphabet.trans (Equiv.cast (congrArg A eqv))
    · unfold locN; rw [if_neg h]
  let LM : M.K ↪ I := ⟨locM, injM⟩
  let LN : N.K ↪ I := ⟨locN, injN⟩
  letI decI : DecidableEq I := inferInstanceAs (DecidableEq (AppAux ⊕ (M.K ⊕ N.K)))
  obtain ⟨pM, cM, sM, iM, hM⟩ := frameBg M (A := A) (Q := Q) (V := V) LM symM
    (fun v => (none, (v, N.initialState))) (fun v => v.2.1) (fun _ => rfl)
    (fun l => Sum.inr (Sum.inl l)) (some (Sum.inl .prepG))
  obtain ⟨pN, cN, sN, iN, hN⟩ := frameBg N (A := A) (Q := Q) (V := V) LN symN
    (fun v => (none, (M.initialState, v))) (fun v => v.2.2) (fun _ => rfl)
    (fun l => Sum.inr (Sum.inr l)) (some (Sum.inl .drainN))
  let phStmt : AppPh → TM2.Stmt A Q V
    | .revInp => .pop (Sum.inl .inp) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .revInp)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .dupInp)))
    | .dupInp => .pop (Sum.inl .rev) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .save) (fun v => v.1.getD false)
            (.push (LM M.k₀) (fun v => symM M.k₀ (F.inputAlphabet.invFun (v.1.getD false)))
              (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .dupInp))))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inr (Sum.inl M.main))))
    | .prepG => .pop (Sum.inl .save) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .prepG)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .emitG)))
    | .emitG => .pop (Sum.inl .rev) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (LN N.k₀) (fun v => symN N.k₀ (G.inputAlphabet.invFun (v.1.getD false)))
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .emitG)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inr (Sum.inr N.main))))
    | .drainN => .pop (Sum.inl .outN) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .drainN)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .revN)))
    | .revN => .pop (Sum.inl .rev) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .out) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .revN)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .drainM)))
    | .drainM => .pop (Sum.inl .outM) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .rev) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .drainM)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .revM)))
    | .revM => .pop (Sum.inl .rev) (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push (Sum.inl .out) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inl .revM)))
          (.load (fun v => (none, v.2)) .halt))
  let prog : Q → TM2.Stmt A Q V := Sum.elim phStmt (Sum.elim pM pN)
  let P : FinTM2 := {
    K := I, kDecidableEq := decI,
    kFin := by letI := M.kFin; letI := N.kFin; exact inferInstanceAs (Fintype (AppAux ⊕ (M.K ⊕ N.K)))
    k₀ := Sum.inl .inp, k₁ := Sum.inl .out, Γ := A, Λ := Q, main := Sum.inl .revInp
    ΛFin := by letI := M.ΛFin; letI := N.ΛFin; exact inferInstanceAs (Fintype (AppPh ⊕ (M.Λ ⊕ N.Λ)))
    σ := V, initialState := (none, (M.initialState, N.initialState))
    σFin := by
      letI := M.σFin; letI := N.σFin
      exact inferInstanceAs (Fintype (Option Bool × (M.σ × N.σ)))
    Γk₀Fin := Bool.fintype, m := prog }
  obtain ⟨CM, growM⟩ := growth M
  obtain ⟨CN, growN⟩ := growth N
  let bgSave (x : List Bool) : ∀ j : I, List (A j) :=
    update (fun _ => []) (Sum.inl .save) x
  let bgOutM (fx : List Bool) : ∀ j : I, List (A j) :=
    update (fun _ => []) (Sum.inl .outM) fx
  have hbgSave (x : List Bool) : ∀ k, bgSave x (LM k) = [] := by
    intro k
    have hne : LM k ≠ Sum.inl .save := by
      change locM k ≠ _; unfold locM; split <;> (first | decide | (intro h; cases h))
    dsimp only [bgSave]; rw [update_of_ne hne]
  have hbgOutM (fx : List Bool) : ∀ k, bgOutM fx (LN k) = [] := by
    intro k
    have hne : LN k ≠ Sum.inl .outM := by
      change locN k ≠ _; unfold locN; split <;> (first | decide | (intro h; cases h))
    dsimp only [bgOutM]; rw [update_of_ne hne]
  let appStk (i r s om on_ o : List Bool) : ∀ j : I, List (A j)
    | Sum.inl .inp => i
    | Sum.inl .rev => r
    | Sum.inl .save => s
    | Sum.inl .outM => om
    | Sum.inl .outN => on_
    | Sum.inl .out => o
    | Sum.inr _ => []
  have appStk_inp_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .inp) = i := rfl
  have appStk_rev_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .rev) = r := rfl
  have appStk_save_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .save) = s := rfl
  have appStk_outM_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .outM) = om := rfl
  have appStk_outN_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .outN) = on_ := rfl
  have appStk_out_at (i r s om on_ o : List Bool) : appStk i r s om on_ o (Sum.inl .out) = o := rfl
  have appStk_inp (i r s om on_ o i' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .inp) i' = appStk i' r s om on_ o := by
    funext j; by_cases h1 : j = Sum.inl .inp
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have appStk_rev (i r s om on_ o r' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .rev) r' = appStk i r' s om on_ o := by
    funext j; by_cases h1 : j = Sum.inl .rev
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have appStk_save (i r s om on_ o s' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .save) s' = appStk i r s' om on_ o := by
    funext j; by_cases h1 : j = Sum.inl .save
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have appStk_outM (i r s om on_ o om' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .outM) om' = appStk i r s om' on_ o := by
    funext j; by_cases h1 : j = Sum.inl .outM
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have appStk_outN (i r s om on_ o on' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .outN) on' = appStk i r s om on' o := by
    funext j; by_cases h1 : j = Sum.inl .outN
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have appStk_out (i r s om on_ o o' : List Bool) :
      update (appStk i r s om on_ o) (Sum.inl .out) o' = appStk i r s om on_ o' := by
    funext j; by_cases h1 : j = Sum.inl .out
    · subst h1; dsimp only [appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
  have hLM_rev : LM M.k₀ ≠ Sum.inl .rev := by
    change locM M.k₀ ≠ _; unfold locM; split <;> (first | decide | (intro h; cases h))
  have hLM_save : LM M.k₀ ≠ Sum.inl .save := by
    change locM M.k₀ ≠ _; unfold locM; split <;> (first | decide | (intro h; cases h))
  have hLN_rev : LN N.k₀ ≠ Sum.inl .rev := by
    change locN N.k₀ ≠ _; unfold locN; split <;> (first | decide | (intro h; cases h))
  have hLN_outM : LN N.k₀ ≠ Sum.inl .outM := by
    change locN N.k₀ ≠ _; unfold locN; split <;> (first | decide | (intro h; cases h))
  have upd_swap {α : Type} {β : α → Type} [DecidableEq α] (f : ∀ a, β a) {a₁ a₂ : α}
      (hne : a₁ ≠ a₂) (v₁ : β a₁) (v₂ : β a₂) :
      update (update f a₁ v₁) a₂ v₂ = update (update f a₂ v₂) a₁ v₁ := by
    funext j
    by_cases h₂ : j = a₂
    · subst j; simp [update, hne.symm]
    · by_cases h₁ : j = a₁
      · subst j; simp [update, hne]
      · simp [update, h₁, h₂]
  have app_save_eq (s : List Bool) : appStk [] [] s [] [] [] = bgSave s := by
    funext j
    by_cases hj : j = Sum.inl .save
    · subst hj; simp [appStk, bgSave]
    · dsimp only [bgSave]; rw [update_of_ne hj]; rcases j with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl hj
  have app_outM_eq (fx : List Bool) : appStk [] [] [] fx [] [] = bgOutM fx := by
    funext j
    by_cases hj : j = Sum.inl .outM
    · subst hj; simp [appStk, bgOutM]
    · dsimp only [bgOutM]; rw [update_of_ne hj]; rcases j with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl hj
  have revInp_run (x r : List Bool) :
      RIn P.step ⟨some (Sum.inl .revInp), (none, (M.initialState, N.initialState)),
        appStk x r [] [] [] []⟩
        (some ⟨some (Sum.inl .dupInp), (none, (M.initialState, N.initialState)),
          appStk [] (x.reverse ++ r) [] [] [] []⟩) (x.length + 1) := by
    induction x generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .revInp)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_inp_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
        appStk_inp]; rfl
    | cons b x ih =>
      have hs : P.step ⟨some (Sum.inl .revInp), (none, (M.initialState, N.initialState)),
          appStk (b :: x) r [] [] [] []⟩ =
          some ⟨some (Sum.inl .revInp), (none, (M.initialState, N.initialState)),
          appStk x (b :: r) [] [] [] []⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .revInp)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_inp_at, appStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_inp, appStk_rev]; rfl
      have hrest := ih (b :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have dupInp_run (r acc : List Bool) :
      RIn P.step ⟨some (Sum.inl .dupInp), (none, (M.initialState, N.initialState)),
        update (appStk [] r acc [] [] []) (LM M.k₀)
          (acc.map (fun b => symM M.k₀ (F.inputAlphabet.invFun b)))⟩
        (some (cM (bgSave (r.reverse ++ acc)) (initList M ((r.reverse ++ acc).map F.inputAlphabet.invFun))))
        (r.length + 1) := by
    induction r generalizing acc with
    | nil =>
      rw [iM _ (hbgSave _), List.reverse_nil, List.nil_append, List.map_map]
      rw [← app_save_eq acc]
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .dupInp)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLM_rev.symm,
        appStk_rev_at, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_swap _ hLM_rev, appStk_rev, Function.comp_def]
      rfl
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .dupInp), (none, (M.initialState, N.initialState)),
          update (appStk [] (b :: r) acc [] [] []) (LM M.k₀)
            (acc.map (fun b => symM M.k₀ (F.inputAlphabet.invFun b)))⟩ =
          some ⟨some (Sum.inl .dupInp), (none, (M.initialState, N.initialState)),
          update (appStk [] r (b :: acc) [] [] []) (LM M.k₀)
            ((b :: acc).map (fun b => symM M.k₀ (F.inputAlphabet.invFun b)))⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .dupInp)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLM_rev.symm,
          appStk_rev_at, List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          List.tail_cons, upd_swap _ hLM_rev, appStk_rev, update_of_ne hLM_save.symm,
          appStk_save_at, upd_swap _ hLM_save, appStk_save, update_self, update_idem,
          List.map_cons, Function.comp_def]
        rfl
      have hrest := ih (b :: acc)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have prepG_run (s r fx : List Bool) :
      RIn P.step ⟨some (Sum.inl .prepG), (none, (M.initialState, N.initialState)),
        appStk [] r s fx [] []⟩
        (some ⟨some (Sum.inl .emitG), (none, (M.initialState, N.initialState)),
          appStk [] (s.reverse ++ r) [] fx [] []⟩) (s.length + 1) := by
    induction s generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .prepG)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_save_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
        appStk_save]; rfl
    | cons b s ih =>
      have hs : P.step ⟨some (Sum.inl .prepG), (none, (M.initialState, N.initialState)),
          appStk [] r (b :: s) fx [] []⟩ =
          some ⟨some (Sum.inl .prepG), (none, (M.initialState, N.initialState)),
          appStk [] (b :: r) s fx [] []⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .prepG)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_save_at, appStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_save, appStk_rev]; rfl
      have hrest := ih (b :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have emitG_run (r acc fx : List Bool) :
      RIn P.step ⟨some (Sum.inl .emitG), (none, (M.initialState, N.initialState)),
        update (appStk [] r [] fx [] []) (LN N.k₀)
          (acc.map (fun b => symN N.k₀ (G.inputAlphabet.invFun b)))⟩
        (some (cN (bgOutM fx) (initList N ((r.reverse ++ acc).map G.inputAlphabet.invFun))))
        (r.length + 1) := by
    induction r generalizing acc with
    | nil =>
      rw [iN _ (hbgOutM _), List.reverse_nil, List.nil_append, List.map_map]
      rw [← app_outM_eq fx]
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .emitG)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLN_rev.symm,
        appStk_rev_at, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
        upd_swap _ hLN_rev, appStk_rev, Function.comp_def]
      rfl
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .emitG), (none, (M.initialState, N.initialState)),
          update (appStk [] (b :: r) [] fx [] []) (LN N.k₀)
            (acc.map (fun b => symN N.k₀ (G.inputAlphabet.invFun b)))⟩ =
          some ⟨some (Sum.inl .emitG), (none, (M.initialState, N.initialState)),
          update (appStk [] r [] fx [] []) (LN N.k₀)
            ((b :: acc).map (fun b => symN N.k₀ (G.inputAlphabet.invFun b)))⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .emitG)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, update_of_ne hLN_rev.symm,
          appStk_rev_at, List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
          List.tail_cons, upd_swap _ hLN_rev, appStk_rev, update_self, update_idem,
          List.map_cons, Function.comp_def]
        rfl
      have hrest := ih (b :: acc)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have drainN_run (gx r fx : List Bool) :
      RIn P.step ⟨some (Sum.inl .drainN), (none, (M.initialState, N.initialState)),
        appStk [] r [] fx gx []⟩
        (some ⟨some (Sum.inl .revN), (none, (M.initialState, N.initialState)),
          appStk [] (gx.reverse ++ r) [] fx [] []⟩) (gx.length + 1) := by
    induction gx generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .drainN)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_outN_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
        appStk_outN]; rfl
    | cons b gx ih =>
      have hs : P.step ⟨some (Sum.inl .drainN), (none, (M.initialState, N.initialState)),
          appStk [] r [] fx (b :: gx) []⟩ =
          some ⟨some (Sum.inl .drainN), (none, (M.initialState, N.initialState)),
          appStk [] (b :: r) [] fx gx []⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .drainN)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_outN_at, appStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_outN, appStk_rev]; rfl
      have hrest := ih (b :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have revN_run (r o fx : List Bool) :
      RIn P.step ⟨some (Sum.inl .revN), (none, (M.initialState, N.initialState)),
        appStk [] r [] fx [] o⟩
        (some ⟨some (Sum.inl .drainM), (none, (M.initialState, N.initialState)),
          appStk [] [] [] fx [] (r.reverse ++ o)⟩) (r.length + 1) := by
    induction r generalizing o with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .revN)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_rev_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
        appStk_rev]; rfl
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .revN), (none, (M.initialState, N.initialState)),
          appStk [] (b :: r) [] fx [] o⟩ =
          some ⟨some (Sum.inl .revN), (none, (M.initialState, N.initialState)),
          appStk [] r [] fx [] (b :: o)⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .revN)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_rev_at, appStk_out_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_rev, appStk_out]; rfl
      have hrest := ih (b :: o)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have drainM_run (fx r o : List Bool) :
      RIn P.step ⟨some (Sum.inl .drainM), (none, (M.initialState, N.initialState)),
        appStk [] r [] fx [] o⟩
        (some ⟨some (Sum.inl .revM), (none, (M.initialState, N.initialState)),
          appStk [] (fx.reverse ++ r) [] [] [] o⟩) (fx.length + 1) := by
    induction fx generalizing r with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .drainM)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_outM_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
        appStk_outM]; rfl
    | cons b fx ih =>
      have hs : P.step ⟨some (Sum.inl .drainM), (none, (M.initialState, N.initialState)),
          appStk [] r [] (b :: fx) [] o⟩ =
          some ⟨some (Sum.inl .drainM), (none, (M.initialState, N.initialState)),
          appStk [] (b :: r) [] fx [] o⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .drainM)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_outM_at, appStk_rev_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_outM, appStk_rev]; rfl
      have hrest := ih (b :: r)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  have revM_run (r o : List Bool) :
      RIn P.step ⟨some (Sum.inl .revM), (none, (M.initialState, N.initialState)),
        appStk [] r [] [] [] o⟩
        (some (haltList P (r.reverse ++ o))) (r.length + 1) := by
    induction r generalizing o with
    | nil =>
      refine RIn.single ?_
      show some (TM2.stepAux (prog (Sum.inl .revM)) _ _) = _
      simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_rev_at, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, appStk_rev, List.reverse_nil,
        List.nil_append, haltList]
      apply congrArg some
      apply cfg_ext <;> try rfl
      funext j
      by_cases h1 : j = Sum.inl .out
      · subst h1; simp [P, appStk]
      · dsimp only [update]; rw [dif_neg h1]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl h1
    | cons b r ih =>
      have hs : P.step ⟨some (Sum.inl .revM), (none, (M.initialState, N.initialState)),
          appStk [] (b :: r) [] [] [] o⟩ =
          some ⟨some (Sum.inl .revM), (none, (M.initialState, N.initialState)),
          appStk [] r [] [] [] (b :: o)⟩ := by
        show some (TM2.stepAux (prog (Sum.inl .revM)) _ _) = _
        simp only [A, prog, Sum.elim_inl, phStmt, TM2.stepAux, appStk_rev_at, appStk_out_at,
          List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          appStk_rev, appStk_out]; rfl
      have hrest := ih (b :: o)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ((RIn.single hs).trans hrest).mono (by simp; omega)
  refine ⟨{
    tm := P
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 8 +
      Polynomial.C (2 * CM + 1) * F.time + Polynomial.C (2 * CN + 1) * G.time
    outputsFun := fun x => ?_ }⟩
  simp only [Equiv.invFun_as_coe, id_eq]
  rw [show List.map (⇑(Equiv.refl Bool).symm) x = x from List.map_id x,
    show List.map (⇑(Equiv.refl Bool).symm) (f x ++ g x) = f x ++ g x from List.map_id _]
  refine rIn_to_outputsInTime P _ _ _ ?_
  have h1 := revInp_run x []
  simp only [List.append_nil] at h1
  have hinit : initList P x = ⟨some (Sum.inl .revInp), (none, (M.initialState, N.initialState)),
      appStk x [] [] [] [] []⟩ := by
    apply cfg_ext <;> try rfl
    funext j
    by_cases hj : j = Sum.inl .inp
    · subst hj; simp [initList, P, appStk]
    · simp [initList, P, appStk, hj]; rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;> first | rfl | exact absurd rfl hj
  rw [← hinit] at h1
  have h2 := dupInp_run x.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.map_nil] at h2
  have heq12 : update (appStk [] x.reverse [] [] [] []) (LM M.k₀) [] =
      appStk [] x.reverse [] [] [] [] := by
    rw [update_eq_self_iff]
    have gen : ∀ j : I, j ≠ Sum.inl .rev →
        ([] : List (A j)) = appStk [] x.reverse [] [] [] [] j := by
      intro j hr
      rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;>
        first | rfl | exact absurd rfl hr
    exact gen (LM M.k₀) hLM_rev
  rw [heq12] at h2
  have hFM := F.outputsFun x
  simp only [id_eq] at hFM
  obtain ⟨⟨iM_steps, hiM⟩, hiML⟩ := hFM
  have hlenM := growM (xs := x.map F.inputAlphabet.invFun)
    (ys := (f x).map F.outputAlphabet.invFun) (n := iM_steps) hiM
  simp only [List.length_map] at hlenM
  have h3 : RIn P.step (cM (bgSave x) (initList M (x.map F.inputAlphabet.invFun)))
      (some (cM (bgSave x) (haltList M ((f x).map F.outputAlphabet.invFun)))) (F.time.eval x.length) :=
    rIn_map M.step P.step (cM (bgSave x)) (fun h => sM (bgSave x) prog (fun _ => rfl) h)
      ⟨iM_steps, hiML, hiM⟩
  have hLM1 : LM M.k₁ = Sum.inl .outM := by change locM M.k₁ = _; simp [locM]
  have heq34 : cM (bgSave x) (haltList M ((f x).map F.outputAlphabet.invFun)) =
      ⟨some (Sum.inl .prepG), (none, (M.initialState, N.initialState)),
        appStk [] [] x (f x) [] []⟩ := by
    rw [hM _ (hbgSave x)]
    apply cfg_ext <;> try rfl
    have aux (j : I) (hj : LM M.k₁ = j) (ys : List (A (LM M.k₁))) :
        update (bgSave x) (LM M.k₁) ys =
        update (bgSave x) j (ys.map (Equiv.cast (congrArg A hj))) := by
      cases hj; exact (congrArg (update (bgSave x) (LM M.k₁)) (List.map_id ys)).symm
    rw [aux (Sum.inl .outM) hLM1 _]
    have hfx : List.map (Equiv.cast (congrArg A hLM1))
        (List.map (symM M.k₁) (List.map F.outputAlphabet.invFun (f x))) = f x := by
      simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
      conv_rhs => rw [← List.map_id (f x)]
      congr 1; funext b; dsimp [symM]; rw [dif_pos rfl]; simp [Equiv.invFun_as_coe]
    rw [hfx]
    dsimp only; funext j
    by_cases h1 : j = Sum.inl .outM
    · subst h1; dsimp only [bgSave, appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      by_cases h2 : j = Sum.inl .save
      · subst h2; dsimp only [bgSave, appStk, update]; rw [dif_pos rfl]
      · dsimp only [bgSave, update]; rw [dif_neg h2]
        rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;>
          first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  have h4 := prepG_run x [] (f x)
  simp only [List.append_nil] at h4
  rw [← heq34] at h4
  have h5 := emitG_run x.reverse [] (f x)
  simp only [List.reverse_reverse, List.append_nil, List.map_nil] at h5
  have heq45 : update (appStk [] x.reverse [] (f x) [] []) (LN N.k₀) [] =
      appStk [] x.reverse [] (f x) [] [] := by
    rw [update_eq_self_iff]
    have gen : ∀ j : I, j ≠ Sum.inl .rev → j ≠ Sum.inl .outM →
        appStk [] x.reverse [] (f x) [] [] j = ([] : List (A j)) := by
      intro j hr hm
      rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;>
        first | rfl | exact absurd rfl hr | exact absurd rfl hm
    exact (gen (LN N.k₀) hLN_rev hLN_outM).symm
  rw [heq45] at h5
  have hGN := G.outputsFun x
  simp only [id_eq] at hGN
  obtain ⟨⟨jN_steps, hjN⟩, hjNL⟩ := hGN
  have hlenN := growN (xs := x.map G.inputAlphabet.invFun)
    (ys := (g x).map G.outputAlphabet.invFun) (n := jN_steps) hjN
  simp only [List.length_map] at hlenN
  have h6 : RIn P.step (cN (bgOutM (f x)) (initList N (x.map G.inputAlphabet.invFun)))
      (some (cN (bgOutM (f x)) (haltList N ((g x).map G.outputAlphabet.invFun)))) (G.time.eval x.length) :=
    rIn_map N.step P.step (cN (bgOutM (f x))) (fun h => sN (bgOutM (f x)) prog (fun _ => rfl) h)
      ⟨jN_steps, hjNL, hjN⟩
  have hLN1 : LN N.k₁ = Sum.inl .outN := by change locN N.k₁ = _; simp [locN]
  have heq67 : cN (bgOutM (f x)) (haltList N ((g x).map G.outputAlphabet.invFun)) =
      ⟨some (Sum.inl .drainN), (none, (M.initialState, N.initialState)),
        appStk [] [] [] (f x) (g x) []⟩ := by
    rw [hN _ (hbgOutM (f x))]
    apply cfg_ext <;> try rfl
    have aux (j : I) (hj : LN N.k₁ = j) (ys : List (A (LN N.k₁))) :
        update (bgOutM (f x)) (LN N.k₁) ys =
        update (bgOutM (f x)) j (ys.map (Equiv.cast (congrArg A hj))) := by
      cases hj; exact (congrArg (update (bgOutM (f x)) (LN N.k₁)) (List.map_id ys)).symm
    rw [aux (Sum.inl .outN) hLN1 _]
    have hgx : List.map (Equiv.cast (congrArg A hLN1))
        (List.map (symN N.k₁) (List.map G.outputAlphabet.invFun (g x))) = g x := by
      simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
      conv_rhs => rw [← List.map_id (g x)]
      congr 1; funext b; dsimp [symN]; rw [dif_pos rfl]; simp [Equiv.invFun_as_coe]
    rw [hgx]
    dsimp only; funext j
    by_cases h1 : j = Sum.inl .outN
    · subst h1; dsimp only [bgOutM, appStk, update]; rw [dif_pos rfl]
    · dsimp only [update]; rw [dif_neg h1]
      by_cases h2 : j = Sum.inl .outM
      · subst h2; dsimp only [bgOutM, appStk, update]; rw [dif_pos rfl]
      · dsimp only [bgOutM, update]; rw [dif_neg h2]
        rcases j with (_ | _ | _ | _ | _ | _) | (_ | _) <;>
          first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  have h7 := drainN_run (g x) [] (f x)
  simp only [List.append_nil] at h7
  rw [← heq67] at h7
  have h8 := revN_run (g x).reverse [] (f x)
  simp only [List.reverse_reverse, List.append_nil] at h8
  have h9 := drainM_run (f x) [] (g x)
  simp only [List.append_nil] at h9
  have h10 := revM_run (f x).reverse (g x)
  simp only [List.reverse_reverse] at h10
  have hcomb := ((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10
  refine hcomb.mono ?_
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hfbd : (f x).length ≤ x.length + F.time.eval x.length * CM :=
    hlenM.trans (Nat.add_le_add_left (Nat.mul_le_mul_right CM hiML) _)
  have hgbd : (g x).length ≤ x.length + G.time.eval x.length * CN :=
    hlenN.trans (Nat.add_le_add_left (Nat.mul_le_mul_right CN hjNL) _)
  nlinarith

end Combinators

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H2
open OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1
open Computability ComplexityTheory BitstringEncoding Turing

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨⟨idComputableInPolyTime id⟩, poly_nil, poly_cons, poly_tail, poly_delimit,
    poly_undelimitFst, poly_undelimitSnd, poly_sq, ?_, poly_append, poly_branch, ?_⟩
  · rintro g f ⟨G⟩ ⟨F⟩
    exact serial F G
  · rintro f ⟨F⟩
    exact serial F headTMPoly

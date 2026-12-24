import OMAReductions.R_ComplexityTheory_P_ne_NP_R20
import Mathlib

/-!
Proof of `OMA.R_ComplexityTheory_P_ne_NP_R20.H1`:
for polynomial-time `π : List Bool → List Bool` and `Q : List Bool × List Bool → Bool`,
`fun xw => Q (xw.1, π xw.2)` is polynomial-time computable.

We first build a `FinTM2` for `fun xw => (xw.1, π xw.2)` by moving the self-delimiting
first block `delimit (bitEncode xw.1)` onto an auxiliary stack, executing `π`'s machine on
the remaining input `bitEncode xw.2`, and prepending the saved block back onto the output.
We then compose sequentially with `Q`'s machine.
-/

open Turing Function ComplexityTheory BitstringEncoding
open scoped Classical

private theorem run_map {X Y : Type} (f : X → Option X) (g : Y → Option Y) (e : X → Y)
    (step : ∀ {x z}, f x = some z → g (e x) = some (e z)) (n : ℕ) {x z : X}
    (run : (fun o : Option X => o.bind f)^[n] (some x) = some z) :
    (fun o : Option Y => o.bind g)^[n] (some (e x)) = some (e z) := by
  induction n generalizing x with
  | zero => exact congrArg (Option.map e) run
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (fun o : Option X => o.bind f)^[n] (f x) = some z at run
    change (fun o : Option Y => o.bind g)^[n] (g (e x)) = _
    cases h : f x with
    | none =>
      rw [h, Function.iterate_fixed (f := fun o : Option X => o.bind f) rfl] at run
      contradiction
    | some y =>
      rw [step h]
      exact ih (h ▸ run)

private lemma init_stk (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = update (fun _ => []) M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList, h]

private lemma halt_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = update (fun _ => []) M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

private theorem cfg_ext {ι Λ σ : Type} {Γ : ι → Type} {c d : TM2.Cfg Γ Λ σ}
    (h : c.l = d.l) (v : c.var = d.var) (s : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

private theorem mono_eval (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem frame (M : FinTM2) {I Q V : Type} {A : I → Type} [DecidableEq I]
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
  let storeMap (s : ∀ k, List (M.Γ k)) (j : I) : List (A j) :=
    if h : ∃ k, loc k = j then h.choose_spec ▸ (s h.choose).map (sym h.choose) else []
  have storeMap_at (s : ∀ k, List (M.Γ k)) (k) : storeMap s (loc k) = (s k).map (sym k) := by
    unfold storeMap
    split
    · rename_i h
      have aux (i : M.K) (e : loc i = loc k) : (e ▸ (s i).map (sym i)) = (s k).map (sym k) := by
        obtain rfl := loc.injective e
        rfl
      exact aux h.choose h.choose_spec
    · rename_i h
      exact (h ⟨k, rfl⟩).elim
  have storeMap_update (s : ∀ k, List (M.Γ k)) (k) (xs : List (M.Γ k)) :
      storeMap (update s k xs) = update (storeMap s) (loc k) (xs.map (sym k)) := by
    funext j
    by_cases h : ∃ i, loc i = j
    · obtain ⟨i, rfl⟩ := h
      by_cases hi : i = k
      · subst i; simp [storeMap_at]
      · simp [storeMap_at, update_of_ne hi, update_of_ne (loc.injective.ne hi)]
    · simp [storeMap, h, update_of_ne (show j ≠ loc k from fun e => h ⟨k, e.symm⟩)]
  let lab (q : Option M.Λ) : Option Q := q.elim stop (fun l => some (tag l))
  let cfg (c : M.Cfg) : TM2.Cfg A Q V := ⟨lab c.l, into c.var, storeMap c.stk⟩
  let stmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt A Q V :=
    TM2.Stmt.rec (motive := fun _ => TM2.Stmt A Q V)
      (fun k f _ t => .push (loc k) (fun v => sym k (f (out v))) t)
      (fun k f _ t => .peek (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun k f _ t => .pop (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun f _ t => .load (fun v => into (f (out v))) t)
      (fun f _ _ t u => .branch (fun v => f (out v)) t u)
      (fun l => .goto (fun v => tag (l (out v))))
      (match stop with | none => .halt | some l => .goto (fun _ => l))
  have sim_aux (t : TM2.Stmt M.Γ M.Λ M.σ) (v s) :
      TM2.stepAux (stmt t) (into v) (storeMap s) = cfg (TM2.stepAux t v s) := by
    have top (k) (s : ∀ j, List (M.Γ j)) :
        ((storeMap s (loc k)).head?).map (sym k).symm = (s k).head? := by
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
  have sim_step (P : Q → TM2.Stmt A Q V)
      (hp : ∀ l, P (tag l) = stmt (M.m l)) {c d : M.Cfg} (h : M.step c = some d) :
      TM2.step P (cfg c) = some (cfg d) := by
    rcases c with ⟨l, v, s⟩
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (P (tag l)) (into v) (storeMap s)) = _
      rw [hp, sim_aux]
  have store_nil : storeMap (fun _ => []) = fun _ => [] := by
    funext j
    by_cases h : ∃ k, loc k = j
    · obtain ⟨k, rfl⟩ := h
      exact storeMap_at (fun _ => []) k
    · simp [storeMap, h]
  have store_one (k) (xs : List (M.Γ k)) :
      storeMap (update (fun _ => []) k xs) =
        update (fun _ => []) (loc k) (xs.map (sym k)) := by
    rw [storeMap_update, store_nil]
  refine ⟨fun l => stmt (M.m l), cfg, fun P hp _ _ h => sim_step P hp h, ?_, ?_⟩
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (init_stk M xs)).trans (store_one _ _)
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (halt_stk M xs)).trans (store_one _ _)

private theorem growth (M : FinTM2) : ∃ C : ℕ, ∀ {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {n : ℕ},
    (fun o : Option M.Cfg => o.bind M.step)^[n] (some (initList M xs)) = some (haltList M ys) →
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
      let _ := M.ΛFin
      exact (aux (M.m l) v s k).trans <|
        Nat.add_le_add_left (Finset.le_sup (f := fun l => weight (M.m l)) (Finset.mem_univ l)) _
  have run_bound {c d : M.Cfg} (k : M.K) (n : ℕ)
      (hr : (fun o : Option M.Cfg => o.bind M.step)^[n] (some c) = some d) :
      (d.stk k).length ≤ (c.stk k).length + n * cap := by
    induction n generalizing c with
    | zero => obtain rfl := Option.some.inj hr; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hr
      change (fun o : Option M.Cfg => o.bind M.step)^[n] (M.step c) = some d at hr
      cases e : M.step c with
      | none =>
        rw [e, Function.iterate_fixed (f := fun o : Option M.Cfg => o.bind M.step) rfl] at hr
        contradiction
      | some c' =>
        have h := ih (e ▸ hr)
        have h' := step_bound k e
        rw [Nat.succ_mul]
        omega
  have encoded {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {n : ℕ}
      (hr : (fun o : Option M.Cfg => o.bind M.step)^[n] (some (initList M xs)) =
        some (haltList M ys)) :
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

private theorem serial {α β γ U V W : Type} {ea : α → List U}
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
    by_cases hi : i = N.k₀ <;> by_cases hj : j = N.k₀
    · simp_all [loc]
    · simp_all [loc]
    · simp_all [loc]
    · simp_all [loc]; exact Sum.inr.inj h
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
  let dec : DecidableEq I := inferInstanceAs (DecidableEq (M.K ⊕ N.K))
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
    exact congrArg (fun ys : List (M.Γ M.k₀) =>
      update (fun i : I => ([] : List (A i))) (.inl M.k₀) ys) (List.map_id xs)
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
    refine (congrArg (fun ys : List (M.Γ M.k₁) =>
      update (fun i : I => ([] : List (A i))) z ys) (List.map_id (xs.map b))).trans ?_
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
  · change (fun o : Option P.Cfg => o.bind P.step)^[j + i] (some (initList P src)) = _
    rw [Function.iterate_add_apply]
    exact ((congrArg ((fun o : Option P.Cfg => o.bind P.step)^[j]) h₁).trans h₂).trans
      (congrArg (fun ys : List (P.Γ P.k₁) => some (haltList P ys)) outbits)
  · simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.add_le_add
      (hjL.trans (mono_eval _ (hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hiL) _))))
      hiL

private inductive WrapLabel : Type
  | splitTag
  | splitPayload
  | prepend
  deriving DecidableEq

private instance : Fintype WrapLabel :=
  ⟨{.splitTag, .splitPayload, .prepend}, by intro x; cases x <;> simp⟩

private abbrev optΓ {K : Type} (Γ : K → Type) : Option K → Type
  | none => Bool
  | some k => Γ k

private theorem prodMapRight {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (p.1, f p.2)) := by
  obtain ⟨F⟩ := hf
  let M := F.tm
  let I := Option M.K
  let A : I → Type := optΓ M.Γ
  let Q := WrapLabel ⊕ M.Λ
  let V' := M.σ × Option Bool
  let decI : DecidableEq I := by
    letI := M.kDecidableEq
    exact inferInstanceAs (DecidableEq (Option M.K))
  let storeMap (s : ∀ k, List (M.Γ k)) (bg : List Bool) : ∀ j : I, List (A j)
    | none => bg
    | some k => s k
  have storeMap_update (s : ∀ k, List (M.Γ k)) (bg : List Bool) (k : M.K) (xs : List (M.Γ k)) :
      storeMap (update s k xs) bg = update (storeMap s bg) (some k) xs := by
    funext j
    cases j with
    | none =>
      change bg = update (storeMap s bg) (some k) xs none
      rw [update_of_ne (by simp)]
    | some i =>
      by_cases h : i = k
      · subst h
        change update s i xs i = update (storeMap s bg) (some i) xs (some i)
        rw [update_self, update_self]
      · change update s k xs i = update (storeMap s bg) (some k) xs (some i)
        rw [update_of_ne h, update_of_ne (fun he => h (Option.some.inj he))]
  have storeMap_update_none (s : ∀ k, List (M.Γ k)) (bg bg' : List Bool) :
      update (storeMap s bg) none bg' = storeMap s bg' := by
    funext j
    cases j with
    | none =>
      change update (storeMap s bg) none bg' none = bg'
      rw [update_self]
    | some i =>
      change update (storeMap s bg) none bg' (some i) = s i
      rw [update_of_ne (by simp)]
  have storeMap_update_some_idem (s : ∀ k, List (M.Γ k)) (bg : List Bool) (k : M.K)
      (xs ys : List (M.Γ k)) :
      update (storeMap (update s k xs) bg) (some k) ys = storeMap (update s k ys) bg := by
    rw [storeMap_update, update_idem, ← storeMap_update]
  let lab (q : Option M.Λ) : Option Q := q.elim (some (.inl .prepend)) (fun l => some (.inr l))
  let cfg (bg : List Bool) (c : M.Cfg) : TM2.Cfg A Q V' :=
    ⟨lab c.l, (c.var, none), storeMap c.stk bg⟩
  let stmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt A Q V' :=
    TM2.Stmt.rec (motive := fun _ => TM2.Stmt A Q V')
      (fun k g _ t => .push (some k) (fun v => g v.1) t)
      (fun k g _ t => .peek (some k) (fun v a => (g v.1 a, none)) t)
      (fun k g _ t => .pop (some k) (fun v a => (g v.1 a, none)) t)
      (fun g _ t => .load (fun v => (g v.1, none)) t)
      (fun g _ _ t u => .branch (fun v => g v.1) t u)
      (fun l => .goto (fun v => .inr (l v.1)))
      (.goto (fun _ => .inl .prepend))
  have sim_aux (bg : List Bool) (t : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : ∀ k, List (M.Γ k)) :
      TM2.stepAux (stmt t) (v, none) (storeMap s bg) = cfg bg (TM2.stepAux t v s) := by
    induction t generalizing v s with
    | push k g t ih =>
      simpa only [stmt, TM2.stepAux, storeMap, storeMap_update] using
        ih v (update s k (g v :: s k))
    | peek k g t ih => simp only [stmt, TM2.stepAux, storeMap, ih]
    | pop k g t ih =>
      simpa only [stmt, TM2.stepAux, storeMap, storeMap_update] using
        ih (g v (s k).head?) (update s k (s k).tail)
    | load g t ih => simp only [stmt, TM2.stepAux, ih]
    | branch g t u ht hu => cases h : g v <;> simp [stmt, TM2.stepAux, h, ht, hu]
    | goto g => simp [stmt, TM2.stepAux, cfg, lab]
    | halt => simp [stmt, TM2.stepAux, cfg, lab]
  let progWrap : WrapLabel → TM2.Stmt A Q V'
    | .splitTag =>
      .pop (some M.k₀) (fun v a => (v.1, a.map F.inputAlphabet))
        (.branch (fun v => v.2 == some true)
          (.push none (fun _ => true) (.load (fun _ => (M.initialState, none))
            (.goto (fun _ => .inl .splitPayload))))
          (.push none (fun _ => false) (.load (fun _ => (M.initialState, none))
            (.goto (fun _ => .inr M.main)))))
    | .splitPayload =>
      .pop (some M.k₀) (fun v a => (v.1, a.map F.inputAlphabet))
        (.push none (fun v => v.2.getD false)
          (.load (fun _ => (M.initialState, none)) (.goto (fun _ => .inl .splitTag))))
    | .prepend =>
      .pop none (fun v a => (v.1, a))
        (.branch (fun v => v.2.isSome)
          (.push (some M.k₁) (fun v => F.outputAlphabet.invFun (v.2.getD false))
            (.load (fun _ => (M.initialState, none)) (.goto (fun _ => .inl .prepend))))
          (.load (fun _ => (M.initialState, none)) .halt))
  let prog : Q → TM2.Stmt A Q V' := Sum.elim progWrap (fun l => stmt (M.m l))
  let P : FinTM2 := {
    K := I, kDecidableEq := decI,
    kFin := by letI := M.kFin; exact inferInstanceAs (Fintype (Option M.K))
    k₀ := some M.k₀, k₁ := some M.k₁, Γ := A, Λ := Q, main := .inl .splitTag
    ΛFin := by letI := M.ΛFin; exact inferInstanceAs (Fintype (WrapLabel ⊕ M.Λ))
    σ := V', initialState := (M.initialState, none)
    σFin := @instFintypeProd _ _ M.σFin (inferInstanceAs (Fintype (Option Bool)))
    Γk₀Fin := M.Γk₀Fin, m := prog }
  have sim_M (bg : List Bool) {c d : M.Cfg} (h : M.step c = some d) :
      P.step (cfg bg c) = some (cfg bg d) := by
    rcases c with ⟨l, v, s⟩
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (prog (.inr l)) (v, none) (storeMap s bg)) = _
      exact congrArg some (sim_aux bg (M.m l) v s)
  have run_split (l rest sav : List Bool) :
      (fun o : Option P.Cfg => o.bind P.step)^[2 * l.length + 1]
        (some ⟨some (.inl .splitTag), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₀ ((delimit l ++ rest).map F.inputAlphabet.invFun)) sav⟩) =
        some ⟨some (.inr M.main), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₀ (rest.map F.inputAlphabet.invFun))
            ((delimit l).reverse ++ sav)⟩ := by
    induction l generalizing sav with
    | nil =>
      change some (TM2.stepAux (prog (.inl .splitTag)) (M.initialState, none) _) = _
      have hprog : prog (.inl .splitTag) = progWrap .splitTag := rfl
      rw [hprog]
      simp only [progWrap, TM2.stepAux, delimit, List.singleton_append, List.map_cons,
        storeMap, update_self, List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
        Equiv.apply_symm_apply, List.tail_cons, List.reverse_singleton]
      change (some (⟨some (.inr M.main), (M.initialState, none),
        update (update (storeMap (update (fun _ => []) M.k₀
          (F.inputAlphabet.symm false :: rest.map F.inputAlphabet.symm)) sav)
          (some M.k₀) (rest.map F.inputAlphabet.symm)) none (false :: sav)⟩ : P.Cfg)) = _
      rw [storeMap_update_some_idem, storeMap_update_none]
      rfl
    | cons b t ih =>
      have hstep1 : P.step ⟨some (.inl .splitTag), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₀
            ((true :: b :: (delimit t ++ rest)).map F.inputAlphabet.invFun)) sav⟩ =
          some ⟨some (.inl .splitPayload), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₀
              ((b :: (delimit t ++ rest)).map F.inputAlphabet.invFun)) (true :: sav)⟩ := by
        change some (TM2.stepAux (prog (.inl .splitTag)) (M.initialState, none) _) = _
        have hprog : prog (.inl .splitTag) = progWrap .splitTag := rfl
        rw [hprog]
        simp only [progWrap, TM2.stepAux, List.map_cons, storeMap, update_self, List.head?_cons,
          Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, List.tail_cons]
        change (some (⟨some (.inl .splitPayload), (M.initialState, none),
          update (update (storeMap (update (fun _ => []) M.k₀
            (F.inputAlphabet.symm true :: (b :: (delimit t ++ rest)).map F.inputAlphabet.symm)) sav)
            (some M.k₀) ((b :: (delimit t ++ rest)).map F.inputAlphabet.symm)) none (true :: sav)⟩ : P.Cfg)) = _
        rw [storeMap_update_some_idem, storeMap_update_none]
        rfl
      have hstep2 : P.step ⟨some (.inl .splitPayload), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₀
            ((b :: (delimit t ++ rest)).map F.inputAlphabet.invFun)) (true :: sav)⟩ =
          some ⟨some (.inl .splitTag), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₀
              ((delimit t ++ rest).map F.inputAlphabet.invFun)) (b :: true :: sav)⟩ := by
        change some (TM2.stepAux (prog (.inl .splitPayload)) (M.initialState, none) _) = _
        have hprog : prog (.inl .splitPayload) = progWrap .splitPayload := rfl
        rw [hprog]
        simp only [progWrap, TM2.stepAux, List.map_cons, storeMap, update_self, List.head?_cons,
          Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
          List.tail_cons]
        change (some (⟨some (.inl .splitTag), (M.initialState, none),
          update (update (storeMap (update (fun _ => []) M.k₀
            (F.inputAlphabet.symm b :: (delimit t ++ rest).map F.inputAlphabet.symm)) (true :: sav))
            (some M.k₀) ((delimit t ++ rest).map F.inputAlphabet.symm)) none (b :: true :: sav)⟩ : P.Cfg)) = _
        rw [storeMap_update_some_idem, storeMap_update_none]
        rfl
      have hnum : 2 * (b :: t).length + 1 = (2 * t.length + 1) + 2 := by simp; omega
      rw [hnum, Function.iterate_add_apply]
      have hdel : delimit (b :: t) ++ rest = true :: b :: (delimit t ++ rest) := rfl
      rw [hdel]
      have h2steps : (fun o : Option P.Cfg => o.bind P.step)^[2]
          (some ⟨some (.inl .splitTag), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₀
              ((true :: b :: (delimit t ++ rest)).map F.inputAlphabet.invFun)) sav⟩) =
          some ⟨some (.inl .splitTag), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₀
              ((delimit t ++ rest).map F.inputAlphabet.invFun)) (b :: true :: sav)⟩ := by
        exact Eq.trans (congrArg (fun o => o.bind P.step) hstep1) hstep2
      rw [h2steps]
      have hih := ih (b :: true :: sav)
      have hrev : (delimit (b :: t)).reverse ++ sav = (delimit t).reverse ++ (b :: true :: sav) := by
        simp [delimit, List.reverse_cons]
      rw [hrev]
      exact hih
  have run_prepend (sav dst : List Bool) :
      (fun o : Option P.Cfg => o.bind P.step)^[sav.length + 1]
        (some ⟨some (.inl .prepend), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) sav⟩) =
        some (haltList P ((sav.reverse ++ dst).map F.outputAlphabet.invFun)) := by
    induction sav generalizing dst with
    | nil =>
      change some (TM2.stepAux (prog (.inl .prepend)) (M.initialState, none) _) = _
      have hprog : prog (.inl .prepend) = progWrap .prepend := rfl
      rw [hprog]
      have hstk : storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) [] =
          (haltList P (dst.map F.outputAlphabet.invFun)).stk := by
        rw [halt_stk, storeMap_update]
        have hnil : storeMap (fun _ => []) [] = fun _ => [] := by
          funext j; cases j <;> rfl
        rw [hnil]
      simp only [progWrap, TM2.stepAux, storeMap, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
      change (some (⟨none, (M.initialState, none),
        update (storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) []) none []⟩ : P.Cfg)) = _
      rw [storeMap_update_none]
      exact congrArg some (cfg_ext rfl rfl hstk)
    | cons c s ih =>
      have hstep : P.step ⟨some (.inl .prepend), (M.initialState, none),
          storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) (c :: s)⟩ =
          some ⟨some (.inl .prepend), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₁ ((c :: dst).map F.outputAlphabet.invFun)) s⟩ := by
        change some (TM2.stepAux (prog (.inl .prepend)) (M.initialState, none) _) = _
        have hprog : prog (.inl .prepend) = progWrap .prepend := rfl
        rw [hprog]
        simp only [progWrap, TM2.stepAux, storeMap, List.head?_cons, Option.isSome_some,
          cond_true, Option.getD_some, List.tail_cons, List.map_cons,
          update_of_ne (Option.some_ne_none M.k₁), update_self]
        change (some (⟨some (.inl .prepend), (M.initialState, none),
          update (update (storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun))
            (c :: s)) none s) (some M.k₁)
            (F.outputAlphabet.invFun c :: dst.map F.outputAlphabet.invFun)⟩ : P.Cfg)) = _
        rw [storeMap_update_none, storeMap_update_some_idem]
        rfl
      have hnum : (c :: s).length + 1 = (s.length + 1) + 1 := by simp
      rw [hnum, Function.iterate_add_apply]
      have h1step : (fun o : Option P.Cfg => o.bind P.step)^[1]
          (some ⟨some (.inl .prepend), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) (c :: s)⟩) =
          some ⟨some (.inl .prepend), (M.initialState, none),
            storeMap (update (fun _ => []) M.k₁ ((c :: dst).map F.outputAlphabet.invFun)) s⟩ := hstep
      rw [h1step]
      have hih := ih (c :: dst)
      have hrev : (c :: s).reverse ++ dst = s.reverse ++ (c :: dst) := by
        simp [List.reverse_cons]
      rw [hrev]
      exact hih
  refine ⟨{
    tm := P
    inputAlphabet := F.inputAlphabet
    outputAlphabet := F.outputAlphabet
    time := F.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    outputsFun := ?_ }⟩
  rintro ⟨a, b⟩
  obtain ⟨⟨i, hi⟩, hiL⟩ := F.outputsFun b
  let l := bitEncode a
  let rest := bitEncode b
  let dst := bitEncode (f b)
  let sav := (delimit l).reverse
  have hinit : (initList P ((bitEncode (a, b)).map F.inputAlphabet.invFun) : P.Cfg) =
      ⟨some (.inl .splitTag), (M.initialState, none),
        storeMap (update (fun _ => []) M.k₀ ((delimit l ++ rest).map F.inputAlphabet.invFun)) []⟩ := by
    apply cfg_ext <;> try rfl
    rw [init_stk, storeMap_update]
    have hnil : storeMap (fun _ => []) [] = fun _ => [] := by
      funext j; cases j <;> rfl
    rw [hnil]
    rfl
  have h1 := run_split l rest []
  rw [List.append_nil] at h1
  have h2 := run_map M.step P.step (cfg sav) (fun h => sim_M sav h) i
    (x := initList M (rest.map F.inputAlphabet.invFun))
    (z := haltList M (dst.map F.outputAlphabet.invFun)) hi
  have hcfg_init : (cfg sav (initList M (rest.map F.inputAlphabet.invFun)) : P.Cfg) =
      ⟨some (.inr M.main), (M.initialState, none),
        storeMap (update (fun _ => []) M.k₀ (rest.map F.inputAlphabet.invFun)) sav⟩ := by
    apply cfg_ext <;> try rfl
    exact congrArg (fun s => storeMap s sav) (init_stk M _)
  have hcfg_halt : (cfg sav (haltList M (dst.map F.outputAlphabet.invFun)) : P.Cfg) =
      ⟨some (.inl .prepend), (M.initialState, none),
        storeMap (update (fun _ => []) M.k₁ (dst.map F.outputAlphabet.invFun)) sav⟩ := by
    apply cfg_ext <;> try rfl
    exact congrArg (fun s => storeMap s sav) (halt_stk M _)
  rw [hcfg_init, hcfg_halt] at h2
  have h3 := run_prepend sav dst
  have hrev_sav : sav.reverse ++ dst = bitEncode (a, f b) := by
    simp [sav, l, dst, bitEncode, BitstringEncoding.toEncoding]
  rw [hrev_sav] at h3
  refine ⟨⟨(sav.length + 1) + (i + (2 * l.length + 1)), ?_⟩, ?_⟩
  · change (fun o : Option P.Cfg => o.bind P.step)^[(sav.length + 1) + (i + (2 * l.length + 1))]
      (some (initList P ((bitEncode (a, b)).map F.inputAlphabet.invFun))) =
      some (haltList P ((bitEncode (a, f b)).map F.outputAlphabet.invFun))
    rw [hinit, Function.iterate_add_apply (m := sav.length + 1),
      Function.iterate_add_apply (m := i), h1, h2, h3]
  · have hlen_pair : (bitEncode (a, b)).length = 2 * l.length + 1 + rest.length := by
      change (delimit l ++ rest).length = _
      simp [length_delimit]
    have hsav_len : sav.length = 2 * l.length + 1 := by
      simp [sav, length_delimit]
    have hrest_le : rest.length ≤ (bitEncode (a, b)).length := by omega
    have hi_le : i ≤ F.time.eval (bitEncode (a, b)).length :=
      hiL.trans (mono_eval F.time hrest_le)
    change (sav.length + 1) + (i + (2 * l.length + 1)) ≤
      (F.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval (bitEncode (a, b)).length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R20.H1 := by
  intro π Q hπ hQ
  obtain ⟨F⟩ := prodMapRight (α := List Bool) hπ
  obtain ⟨G⟩ := hQ
  exact serial F G

import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1
-- Credit: @marcusbuffett

/-! Simulation lemmas adapted from the Cohen R1.H2.R1 reduction.
-/
namespace Guard78
open Turing Function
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
      rw [h,Function.iterate_fixed (f := fun o : Option X => o.bind f) rfl] at run
      contradiction
    | some y => rw [step h]; exact ih (h ▸ run)

private lemma init_stk (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = update (fun _ => []) M.k₀ xs := by
  funext k
  by_cases h : k=M.k₀
  · subst k; simp [initList]
  · simp [initList, h]

private lemma halt_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = update (fun _ => []) M.k₁ xs := by
  funext k
  by_cases h : k=M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

private theorem cfg_ext {ι Λ σ : Type} {Γ : ι → Type} {c d : TM2.Cfg Γ Λ σ}
    (h : c.l = d.l) (v : c.var = d.var) (s : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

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
  let storeMap (s : ∀ k,List (M.Γ k)) (j : I) : List (A j) :=
    if h : ∃ k,loc k = j then h.choose_spec ▸ (s h.choose).map (sym h.choose) else []

  have storeMap_at (s : ∀ k,List (M.Γ k)) (k) : storeMap s (loc k) = (s k).map (sym k) := by
    unfold storeMap
    split
    · rename_i h
      have aux (i : M.K) (e : loc i = loc k) : (e ▸ (s i).map (sym i)) = (s k).map (sym k) := by
        obtain rfl := loc.injective e
        rfl
      exact aux h.choose h.choose_spec
    · rename_i h
      exact (h ⟨k,rfl⟩).elim

  have storeMap_update (s : ∀ k,List (M.Γ k)) (k) (xs : List (M.Γ k)) :
      storeMap (update s k xs) = update (storeMap s) (loc k) (xs.map (sym k)) := by
    funext j
    by_cases h : ∃ i,loc i = j
    · obtain ⟨i,rfl⟩ := h
      by_cases hi : i=k
      · subst i; simp [storeMap_at]
      · simp [storeMap_at,update_of_ne hi,update_of_ne (loc.injective.ne hi)]
    · simp [storeMap,h,update_of_ne (show j ≠ loc k from fun e => h ⟨k,e.symm⟩)]

  let lab (q : Option M.Λ) : Option Q := q.elim stop (fun l => some (tag l))

  let cfg (c : M.Cfg) : TM2.Cfg A Q V := ⟨lab c.l,into c.var,storeMap c.stk⟩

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
    have top (k) (s : ∀ j,List (M.Γ j)) :
        ((storeMap s (loc k)).head?).map (sym k).symm = (s k).head? := by
      rw [storeMap_at]
      cases s k <;> simp
    induction t generalizing v s with
    | push k f t ih =>
      simpa only [stmt,TM2.stepAux,retract,storeMap_at,List.map_cons,storeMap_update] using
        ih v (update s k (f v :: s k))
    | peek k f t ih => simp only [stmt,TM2.stepAux,retract,top,ih]
    | pop k f t ih =>
      simp only [stmt,TM2.stepAux,retract,top]
      simpa only [storeMap_at,List.map_tail,storeMap_update] using
        ih (f v (s k).head?) (update s k (s k).tail)
    | load f t ih => simp only [stmt,TM2.stepAux,retract,ih]
    | branch f t u ht hu => cases h : f v <;> simp [stmt,TM2.stepAux,retract,h,ht,hu]
    | goto f => simp [stmt,TM2.stepAux,cfg,lab,retract]
    | halt => cases h : stop <;> simp [stmt,TM2.stepAux,cfg,lab,h]

  have sim_step (P : Q → TM2.Stmt A Q V)
      (hp : ∀ l,P (tag l) = stmt (M.m l)) {c d : M.Cfg} (h : M.step c = some d) :
      TM2.step P (cfg c) = some (cfg d) := by
    rcases c with ⟨l,v,s⟩
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (P (tag l)) (into v) (storeMap s)) = _
      rw [hp,sim_aux]
  have store_nil : storeMap (fun _ => []) = fun _ => [] := by
    funext j
    by_cases h : ∃ k,loc k=j
    · obtain ⟨k,rfl⟩ := h
      exact storeMap_at (fun _ => []) k
    · simp [storeMap,h]

  have store_one (k) (xs : List (M.Γ k)) :
      storeMap (update (fun _ => []) k xs) =
        update (fun _ => []) (loc k) (xs.map (sym k)) := by
    rw [storeMap_update,store_nil]
  refine ⟨fun l => stmt (M.m l),cfg,fun P hp _ _ h => sim_step P hp h,?_,?_⟩
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (init_stk M xs)).trans (store_one _ _)
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (halt_stk M xs)).trans (store_one _ _)

open Computability BitstringEncoding

private def val : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * val l + b.toNat

private lemma value (n : ℕ) : val (encodeNat n) = n := by
  have pos (p : PosNum) : val (encodePosNum p) = (p : ℕ) := by
    induction p <;> simp_all [encodePosNum, val, PosNum.cast_bit0, PosNum.cast_bit1, two_mul]
  have num (p : Num) : val (encodeNum p) = (p : ℕ) := by
    cases p <;> simp [encodeNum, pos, val]
  simpa [encodeNat] using num (n : Num)

private def less (b : Bool) (x y : List Bool) :=
  decide (val x < val y + b.toNat)

private def upd (b a c : Bool) := if a = c then b else c

private lemma nextBit (b a c : Bool) (x y : List Bool) :
    less b (a :: x) (c :: y) = less (upd b a c) x y := by
  cases b <;> cases a <;> cases c <;> simp [less, val, upd] <;> omega

variable (M : FinTM2)
private abbrev I := (Bool × Bool) ⊕ M.K
private abbrev A : I M → Type := Sum.rec (motive := fun _ => Type) (fun _ => Bool) M.Γ
private abbrev Q := Fin 5 ⊕ M.Λ
private abbrev V := Bool × Option Bool × M.σ
private abbrev S := TM2.Stmt (A M) (Q M) (V M)
private abbrev Cfg := TM2.Cfg (A M) (Q M) (V M)
private abbrev input : I M := .inl (false,false)
private abbrev saved : I M := .inl (false,true)
private abbrev tmp : I M := .inl (true,false)
private abbrev lhs : I M := .inl (true,true)
private def st (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) :
    ∀ k, List (A M k)
  | .inl (false,false) => i
  | .inl (false,true) => r
  | .inl (true,false) => t
  | .inl (true,true) => l
  | .inr k => s k
private lemma uinput (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (z : List Bool) :
    update (st M i r t l s) (input M) z = st M z r t l s := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q) <;> simp [input, st, update]
private lemma usaved (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (z : List Bool) :
    update (st M i r t l s) (saved M) z = st M i z t l s := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q) <;> simp [saved, st, update]
private lemma utmp (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (z : List Bool) :
    update (st M i r t l s) (tmp M) z = st M i r z l s := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q) <;> simp [tmp, st, update]
private lemma ulhs (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (z : List Bool) :
    update (st M i r t l s) (lhs M) z = st M i r t z s := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q) <;> simp [lhs, st, update]
private lemma ur (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (k : M.K) (z : List (M.Γ k)) :
    update (st M i r t l s) (.inr k) z = st M i r t l (update s k z) := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q)
  all_goals try rfl
  by_cases h : q = k
  · subst q; simp [st,update]
  · simp [update,h,st]

private abbrev reg (b : Bool) : V M := (b,none,M.initialState)
private abbrev cfg (q : Fin 5) (b : Bool) (i r t l : List Bool)
    (s : ∀ k, List (M.Γ k)) : Cfg M :=
  ⟨some (.inl q),reg M b,st M i r t l s⟩
private def readB (v : V M) (a : Option Bool) : V M := (v.1,a,v.2.2)
private def bit (v : V M) := v.2.1.getD false
private def jump (q : Fin 5) : S M :=
  .load (fun v => reg M v.1) (.goto (fun _ => .inl q))

variable (e : Bool ≃ M.Γ M.k₀) (o : Bool ≃ M.Γ M.k₁)
-- Scan both delimited blocks, reverse the first numeral, compare, then replay or discard.
private def prog (F : M.Λ → S M) : Q M → S M
  | .inr q => F q
  | .inl 0 => .pop (input M) (readB M) <| .push (saved M) (bit M) <|
      .branch (bit M)
        (.pop (input M) (readB M) (.push (saved M) (bit M) (jump M 0)))
        (jump M 1)
  | .inl 1 => .pop (input M) (readB M) <| .push (saved M) (bit M) <|
      .branch (bit M)
        (.pop (input M) (readB M) (.push (saved M) (bit M) (.push (tmp M) (bit M) (jump M 1))))
        (jump M 2)
  | .inl 2 => .pop (tmp M) (readB M) <| .branch (fun v => v.2.1.isSome)
      (.push (lhs M) (bit M) (jump M 2)) (jump M 3)
  | .inl 3 => .pop (input M) (readB M) <| .branch (fun v => v.2.1.isSome)
      (.push (saved M) (bit M) (.pop (lhs M)
        (fun v a => reg M (upd v.1 (a.getD false) (bit M v))) (jump M 3)))
      (.pop (lhs M) (readB M) (.branch (fun v => v.2.1.isSome)
        (.load (fun v => reg M (upd v.1 (bit M v) false)) (jump M 3)) (jump M 4)))
  | .inl _ => .pop (saved M) (readB M) <| .branch (fun v => v.2.1.isSome)
      (.branch Prod.fst (.push (.inr M.k₀) (fun v => e (bit M v)) (jump M 4)) (jump M 4))
      (.branch Prod.fst (.load (fun _ => reg M false) (.goto (fun _ => .inr M.main)))
        (.push (.inr M.k₁) (fun _ => o false) (.load (fun _ => reg M false) .halt)))

variable (F : M.Λ → S M)
private def run (n : ℕ) (a b : Cfg M) : Prop :=
  (fun w : Option (Cfg M) => w.bind (TM2.step (prog M e o F)))^[n] (some a) = some b
private lemma joinRun {n m : ℕ} {a b c : Cfg M}
    (h : run M e o F n a b) (g : run M e o F m b c) : run M e o F (m+n) a c := by
  unfold run at *
  rw [iterate_add_apply,h,g]

private abbrev nilS : ∀ k, List (M.Γ k) := fun _ => []
private lemma geti (i r t l : List Bool) (s : ∀ k, List (M.Γ k))  :
    st M i r t l s (input M) = i := rfl
private lemma getr (i r t l : List Bool) (s : ∀ k, List (M.Γ k))  :
    st M i r t l s (saved M) = r := rfl
private lemma gett (i r t l : List Bool) (s : ∀ k, List (M.Γ k))  :
    st M i r t l s (tmp M) = t := rfl
private lemma getl (i r t l : List Bool) (s : ∀ k, List (M.Γ k))  :
    st M i r t l s (lhs M) = l := rfl
private lemma gets (i r t l : List Bool) (s : ∀ k, List (M.Γ k)) (k : M.K) :
    st M i r t l s (.inr k : I M) = s k := rfl
private lemma scan (x y r : List Bool) :
    run M e o F (x.length+1)
      (cfg M 0 false (delimit x ++ y) r [] [] (nilS M))
      (cfg M 1 false y ((delimit x).reverse ++ r) [] [] (nilS M)) := by
  induction x generalizing r with
  | nil => simp only [run, List.length_nil, Nat.zero_add, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
      bit, geti, getr, uinput, usaved, List.head?_cons, List.tail_cons, Option.getD_some, cond_false,
      delimit, List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil]
  | cons a x ih =>
    simp only [delimit,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    refine joinRun M e o F (n := 1) ?_ (ih (a :: true :: r))
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
        TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, geti, getr, uinput, usaved, List.head?_cons,
        List.tail_cons, Option.getD_some, cond_true]

private lemma collectBits (x y r t : List Bool) :
    run M e o F (x.length+1)
      (cfg M 1 false (delimit x ++ y) r t [] (nilS M))
      (cfg M 2 false y ((delimit x).reverse ++ r) (x.reverse ++ t) [] (nilS M)) := by
  induction x generalizing r t with
  | nil => simp only [run, List.length_nil, Nat.zero_add, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
      bit, geti, getr, gett, uinput, usaved, utmp, List.head?_cons, List.tail_cons, Option.getD_some,
      cond_false, delimit, List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil]
  | cons a x ih =>
    simp only [delimit,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    refine joinRun M e o F (n := 1) ?_ (ih (a :: true :: r) (a :: t))
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
        TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, geti, getr, gett, uinput, usaved, utmp,
        List.head?_cons, List.tail_cons, Option.getD_some, cond_true]

private lemma flipBits (x y r l : List Bool) :
    run M e o F (x.length+1)
      (cfg M 2 false y r x l (nilS M))
      (cfg M 3 false y r [] (x.reverse ++ l) (nilS M)) := by
  induction x generalizing l with
  | nil => simp only [run, List.length_nil, Nat.zero_add, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
      bit, gett, getl, utmp, ulhs, List.head?_nil, List.tail_nil, Option.getD_none, Option.isSome_none,
      cond_false, List.nil_append, List.reverse_nil]
  | cons a x ih =>
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    refine joinRun M e o F (n := 1) ?_ (ih (a :: l))
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
        TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, gett, getl, utmp, ulhs, List.head?_cons,
        List.tail_cons, Option.getD_some, Option.isSome_some, cond_true]

private lemma compareBits (x y r : List Bool) (b : Bool) :
    run M e o F (max x.length y.length + 1)
      (cfg M 3 b y r [] x (nilS M))
      (cfg M 4 (less b x y) [] (y.reverse ++ r) [] [] (nilS M)) := by
  induction x generalizing y r b with
  | nil =>
    induction y generalizing r b with
    | nil => cases b <;> simp [less,val] <;> simp only [run, Function.iterate_succ_apply,
        Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
        bit, geti, getr, getl, uinput, usaved, ulhs, List.head?_nil, List.tail_nil, Option.getD_none,
        Option.isSome_none, cond_false]
    | cons c y ih =>
      have h : less b [] (c::y) = less (upd b false c) [] y := by
        simpa [less,val] using nextBit b false c [] y
      rw [h]
      simp only [List.length_nil,zero_le,Nat.max_eq_right,List.length_cons,List.reverse_cons,
        List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
      refine joinRun M e o F (n := 1) ?_ (ih (c::r) (upd b false c))
      simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
          TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, geti, getr, getl, uinput, usaved, ulhs,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.getD_some,
          Option.getD_none, Option.isSome_some, Option.isSome_none, cond_true, cond_false]
  | cons a x ih =>
    cases y with
    | nil =>
      have h : less b (a::x) [] = less (upd b a false) x [] := by
        simpa [less,val] using nextBit b a false x []
      rw [h]
      have g := ih [] r (upd b a false)
      simp only [List.length_nil,Nat.max_zero,List.length_cons] at g ⊢
      refine joinRun M e o F (n := 1) ?_ g
      simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
          TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, geti, getr, getl, uinput, usaved, ulhs,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.getD_some,
          Option.getD_none, Option.isSome_some, Option.isSome_none, cond_true, cond_false]
    | cons c y =>
      rw [nextBit]
      simp only [List.length_cons,Nat.succ_max_succ,List.reverse_cons,List.append_assoc,
        List.cons_append,List.nil_append]
      refine joinRun M e o F (n := 1) ?_ (ih y (c::r) (upd b a c))
      simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
          TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, geti, getr, getl, uinput, usaved, ulhs,
          List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some, cond_true]

private lemma replay (r : List Bool) (z : List (M.Γ M.k₀)) :
    run M e o F (r.length+1)
      (cfg M 4 true [] r [] [] (update (nilS M) M.k₀ z))
      ⟨some (.inr M.main),reg M false,st M [] [] [] []
        (update (nilS M) M.k₀ (r.reverse.map e ++ z))⟩ := by
  induction r generalizing z with
  | nil => simp only [run, List.length_nil, Nat.zero_add, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
      bit, getr, gets, usaved, ur, List.head?_nil, List.tail_nil, Option.getD_none, Option.isSome_none,
      cond_true, cond_false, List.reverse_nil] <;> rfl
  | cons a r ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    refine joinRun M e o F (n := 1) ?_ (ih (e a :: z))
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
        TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, getr, gets, usaved, ur, List.head?_cons,
        List.tail_cons, Option.getD_some, Option.isSome_some, cond_true] <;> simp

private lemma discard (r : List Bool) :
    run M e o F (r.length+1)
      (cfg M 4 false [] r [] [] (nilS M))
      ⟨none,reg M false,st M [] [] [] [] (update (nilS M) M.k₁ [o false])⟩ := by
  induction r with
  | nil => simp only [run, List.length_nil, Nat.zero_add, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Option.bind_some, cfg, TM2.step, prog, TM2.stepAux, jump, reg, readB,
      bit, getr, gets, usaved, ur, List.head?_nil, List.tail_nil, Option.getD_none, Option.isSome_none,
      cond_false] <;> rfl
  | cons a r ih =>
    refine joinRun M e o F (n := 1) ?_ ih
    simp only [run, Function.iterate_succ_apply, Function.iterate_zero_apply, Option.bind_some, cfg,
        TM2.step, prog, TM2.stepAux, jump, reg, readB, bit, getr, gets, usaved, ur, List.head?_cons,
        List.tail_cons, Option.getD_some, Option.isSome_some, cond_true, cond_false]

private lemma empty : st M [] [] [] [] (nilS M) = fun _ => [] := by
  funext q
  rcases q with (⟨_|_,_|_⟩|q) <;> rfl

private lemma right (k : M.K) (z : List (M.Γ k)) :
    st M [] [] [] [] (update (nilS M) k z) =
    update (fun j => ([] : List (A M j))) (.inr k) z := by
  rw [← ur,empty]

private def word (w x y : List Bool) := delimit w ++ (delimit x ++ y)

private lemma preprocess (w x y : List Bool) :
    ∃ n ≤ 3 * (word w x y).length + 4, run M e o F n
      (cfg M 0 false (word w x y) [] [] [] (nilS M))
      (cfg M 4 (less false x y) [] (word w x y).reverse [] [] (nilS M)) := by
  have a := scan M e o F w (delimit x ++ y) []
  simp only [List.append_nil] at a
  have b := collectBits M e o F x y (delimit w).reverse []
  simp only [List.append_nil] at b
  have c := flipBits M e o F x.reverse y ((delimit x).reverse ++ (delimit w).reverse) []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have d := compareBits M e o F x y ((delimit x).reverse ++ (delimit w).reverse) false
  have h := joinRun M e o F (joinRun M e o F (joinRun M e o F a b) c) d
  unfold word
  rw [List.reverse_append,List.reverse_append,List.append_assoc]
  refine ⟨_,?_,h⟩
  simp only [List.length_append,length_delimit]
  omega

private abbrev machine : FinTM2 where
  K := I M
  kFin := by letI := M.kFin; unfold I; infer_instance
  k₀ := input M
  k₁ := .inr M.k₁
  Γ := A M
  Λ := Q M
  main := .inl 0
  ΛFin := by letI := M.ΛFin; unfold Q; infer_instance
  σ := V M
  initialState := reg M false
  σFin := by letI := M.σFin; unfold V; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog M e o F

private lemma start (w : List Bool) :
    initList (machine M e o F) w = cfg M 0 false w [] [] [] (nilS M) := by
  apply cfg_ext <;> try rfl
  refine (init_stk (machine M e o F) w).trans ?_
  exact (congrArg (fun s : ∀ j, List (A M j) => update s (input M) w)
    (empty M).symm).trans (uinput M [] [] [] [] (nilS M) w)

private lemma finish (z : List (M.Γ M.k₁)) :
    haltList (machine M e o F) z =
      (⟨none,reg M false,update (fun j => ([] : List (A M j))) (.inr M.k₁) z⟩ : Cfg M) := by
  apply cfg_ext <;> try rfl
  exact halt_stk _ _

private theorem guarded (f : List Bool × ℕ × ℕ → Bool)
    (H : TM2ComputableInPolyTime bitEncode bitEncode f) :
    ComplexityTheory.IsPolyTime (fun p : List Bool × ℕ × ℕ =>
      if p.2.1 < p.2.2 then f p else false) := by
  let N := H.tm
  let i : Bool ≃ N.Γ N.k₀ := H.inputAlphabet.symm
  let j : Bool ≃ N.Γ N.k₁ := H.outputAlphabet.symm
  obtain ⟨G,c,sim,first,last⟩ := frame N (I := I N) (A := A N) (Q := Q N) (V := V N)
    ⟨Sum.inr,Sum.inr_injective⟩ (fun _ => Equiv.refl _)
    (fun s => (false,none,s)) (fun v => v.2.2) (fun _ => rfl) Sum.inr none
  let P := machine N i j G
  refine ⟨{ tm := P
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := H.outputAlphabet
            time := H.time + Polynomial.C 4 * Polynomial.X + Polynomial.C 5
            outputsFun := ?_ }⟩
  intro p
  let u := word (bitEncode p.1) (encodeNat p.2.1) (encodeNat p.2.2)
  have hp := preprocess N i j G (bitEncode p.1) (encodeNat p.2.1) (encodeNat p.2.2)
  let n := hp.choose
  have hn := hp.choose_spec.1
  have h := hp.choose_spec.2
  change n ≤ 3 * u.length + 4 at hn
  change run N i j G n (cfg N 0 false u [] [] [] (nilS N))
    (cfg N 4 (less false (encodeNat p.2.1) (encodeNat p.2.2)) [] u.reverse [] [] (nilS N)) at h
  have hl : less false (encodeNat p.2.1) (encodeNat p.2.2) = decide (p.2.1 < p.2.2) := by
    simp [less,value]
  rw [hl] at h
  change TM2OutputsInTime P (u.map id)
    (some [(j (if p.2.1 < p.2.2 then f p else false))])
    ((H.time + Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval u.length)
  rw [List.map_id,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C]
  by_cases ht : p.2.1 < p.2.2
  · rw [if_pos ht]
    rw [decide_eq_true ht] at h
    have a := replay N i j G u.reverse []
    have emp : update (nilS N) N.k₀ [] = nilS N := update_eq_self _ _
    rw [emp,List.reverse_reverse,List.append_nil,List.length_reverse,right] at a
    obtain ⟨⟨k,hk⟩,bound⟩ := H.outputsFun p
    change k ≤ H.time.eval u.length at bound
    have b := run_map N.step P.step c (fun h' => sim (prog N i j G) (fun _ => rfl) h')
      k (x := initList N (u.map i)) (z := haltList N [j (f p)]) hk
    rw [first,last] at b
    simp only [Equiv.refl_apply,List.map_id_fun,List.map_cons,List.map_nil] at b
    have ident : (u.map i).map (Equiv.refl (N.Γ N.k₀)) = u.map i := List.map_id _
    rw [ident] at b
    refine ⟨⟨k + (u.length + 1 + n),?_⟩,by change k + (u.length + 1 + n) ≤ _; omega⟩
    change run N i j G _ (initList P u) (haltList P [j (f p)])
    unfold P
    rw [start,finish]
    exact joinRun N i j G (joinRun N i j G h a) b
  · rw [if_neg ht]
    rw [decide_eq_false ht] at h
    have a := discard N i j G u.reverse
    rw [List.length_reverse,right] at a
    refine ⟨⟨u.length + 1 + n,?_⟩,by change u.length + 1 + n ≤ _; omega⟩
    change run N i j G _ (initList P u) (haltList P [j false])
    unfold P
    rw [start,finish]
    exact joinRun N i j G h a

end Guard78

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1.H1 := by
  rintro f ⟨H⟩
  exact Guard78.guarded f H

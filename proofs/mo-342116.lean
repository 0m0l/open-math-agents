import OMAStatements.S_mo_342116
open OMA.S_mo_342116 Nat.Partrec Nat.Partrec.Code
namespace Blocks
open Primrec
open Classical in
noncomputable def w (k : ℕ) : ℕ :=
  if h : ∃ t, (evaln t (Denumerable.ofNat Code k.unpair.2) 0).isSome = true
  then Nat.find h else 0

abbrev runs (k t : ℕ) := (evaln t (Denumerable.ofNat Code k.unpair.2) 0).isSome = true

lemma mono {k t u : ℕ} (h : runs k t) (l : t ≤ u) : runs k u := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨x, evaln_mono l hx⟩

lemma wz (k : ℕ) : w k ≠ 0 ↔ (eval (Denumerable.ofNat Code k.unpair.2) 0).Dom := by
  have z : ¬runs k 0 := by simp [runs, evaln]
  unfold w
  split
  next h =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h)
    exact iff_of_true (fun e => z (e ▸ (show runs k (Nat.find h) from Nat.find_spec h)))
      (evaln_sound hx).1
  next h =>
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro d
    obtain ⟨t,ht⟩ := evaln_complete.mp (Part.get_mem d)
    exact h ⟨t, Option.isSome_iff_exists.mpr ⟨_,ht⟩⟩

lemma first (k t : ℕ) : (runs k t ∧ ¬runs k t.pred) ↔ t = w k ∧ t ≠ 0 := by
  have z : ¬runs k 0 := by simp [runs, evaln]
  unfold w
  split
  next h =>
    have a : runs k (Nat.find h) := Nat.find_spec h
    constructor
    · rintro ⟨b,c⟩
      have l := Nat.find_min' h b
      have : ¬ Nat.find h ≤ t.pred := fun e => c (mono a e)
      rw [Nat.pred_eq_sub_one] at this
      omega
    · rintro ⟨rfl,b⟩
      exact ⟨a, Nat.find_min h (by rw [Nat.pred_eq_sub_one]; omega)⟩
  next h => simp [show ¬runs k t from fun e => h ⟨t,e⟩]

lemma prRuns : PrimrecRel runs := by
  exact Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp
    ((snd.pair ((Primrec.ofNat Code).comp (snd.comp (unpair.comp fst)))).pair (const 0)))) (const true)

def grp (p : ℕ × ℕ) : ℕ :=
  Nat.pair p.1 (if runs p.1 p.2 ∧ ¬runs p.1 p.2.pred then 0 else p.2)

lemma pg : Primrec grp := by
  exact Primrec₂.natPair.comp fst (Primrec.ite
    ((prRuns.comp fst snd).and (prRuns.comp fst (pred.comp snd)).not) (const 0) snd)

lemma group_eq (k t : ℕ) : grp (k,t) = Nat.pair k (if t = w k then 0 else t) := by
  simp only [grp, first]
  split_ifs <;> simp_all

lemma same (k t j u : ℕ) (h : grp (k,t) = grp (j,u)) :
    k = j ∧ (t = u ∨ t = 0 ∧ u = w k ∨ t = w k ∧ u = 0) := by
  rw [group_eq, group_eq, Nat.pair_eq_pair] at h
  obtain ⟨rfl,h⟩ := h
  split_ifs at h <;> grind

def key (p : ℕ × ℕ) := 2 * grp p + if p.2 = 0 then 0 else 1

lemma kinj : Function.Injective key := by
  rintro ⟨k,t⟩ ⟨j,u⟩ h
  simp only [key] at h
  obtain ⟨rfl,a⟩ := same k t j u (by split_ifs at h <;> omega)
  simp only [Prod.mk.injEq]
  split_ifs at h <;> grind

noncomputable def rank : (ℕ × ℕ) ≃ ℕ :=
  let e := Equiv.ofInjective key kinj
  letI : Infinite (Set.range key) := Infinite.of_injective e e.injective
  e.trans (Nat.Subtype.orderIsoOfNat (Set.range key)).symm.toEquiv

lemma rank_lt (p q : ℕ × ℕ) : rank p < rank q ↔ key p < key q := by
  unfold rank
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl

noncomputable def flipAt (b : ℕ → Prop) (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact (p.1, if b p.1.unpair.1 then Equiv.swap 0 (w p.1) p.2 else p.2)

lemma inv (b : ℕ → Prop) : Function.Involutive (flipAt b) := by
  rintro ⟨k,t⟩
  simp only [flipAt]
  split <;> simp_all

lemma gf (b : ℕ → Prop) (p : ℕ × ℕ) : grp (flipAt b p) = grp p := by
  rcases p with ⟨k,t⟩
  simp only [flipAt, group_eq, Equiv.swap_apply_def]
  split_ifs <;> grind

noncomputable def copy (b : ℕ → Prop) : ℕ ≃ ℕ :=
  (Equiv.mk Nat.unpair (Function.uncurry Nat.pair) Nat.pair_unpair
    (by rintro ⟨k,t⟩; exact Nat.unpair_pair k t)).trans
      ((Equiv.mk (flipAt b) (flipAt b) (inv b) (inv b)).trans rank)

lemma cmp (b : ℕ → Prop) (p q : ℕ × ℕ) :
    rank (flipAt b p) < rank (flipAt b q) ↔
    grp p < grp q ∨ grp p = grp q ∧
      (b p.1.unpair.1 ∧ p.2 ≠ 0 ∧ q.2 = 0 ∨ ¬b p.1.unpair.1 ∧ p.2 = 0 ∧ q.2 ≠ 0) := by
  rw [rank_lt, key, key, gf, gf]
  by_cases e : grp p = grp q
  · rw [e, lt_self_iff_false, false_or, and_iff_right rfl, Nat.add_lt_add_iff_left]
    rcases p with ⟨k,t⟩
    rcases q with ⟨j,u⟩
    obtain ⟨rfl,a⟩ := same k t j u e
    rcases a with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
    all_goals
      simp only [flipAt]
      by_cases h : b k.unpair.1 <;> simp [h]
      split_ifs <;> simp_all
  · split_ifs <;> omega

lemma presents {b : ℕ → Prop} (hb : PrimrecPred b) : PresentsOrder (copy b) := by
  have x := unpair.comp (fst (α := ℕ) (β := ℕ))
  have y := unpair.comp (snd (α := ℕ) (β := ℕ))
  have a := hb.comp (fst.comp (unpair.comp (fst.comp x)))
  have l := Primrec.eq.comp (snd.comp x) (const 0)
  have r := Primrec.eq.comp (snd.comp y) (const 0)
  exact ((nat_lt.comp (pg.comp x) (pg.comp y)).or
    ((Primrec.eq.comp (pg.comp x) (pg.comp y)).and
      ((a.and (l.not.and r)).or (a.not.and (l.and r.not))))).computablePred.of_eq
        fun z => (cmp b z.1.unpair z.2.unpair).symm

def addr (i n : ℕ) := Nat.pair (Nat.pair i n) 0

def inc (i x : ℕ) :=
  if x = addr i x.unpair.1.unpair.2 then addr i (x.unpair.1.unpair.2 + 1) else x

lemma pinc (i : ℕ) : Primrec (inc i) := by
  have a : Primrec (addr i) :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp (const i) Primrec.id) (const 0)
  have f := snd.comp (unpair.comp (fst.comp unpair))
  exact Primrec.ite (Primrec.eq.comp Primrec.id (a.comp f)) (a.comp (succ.comp f)) Primrec.id

noncomputable def pt (i : ℕ) (v : Prop) (n : ℕ) :=
  copy (fun _ => v) (addr i n)

lemma at_addr (b : ℕ → Prop) (i n : ℕ) :
    copy b (addr i n) = pt i (b i) n := by
  change rank (flipAt b (addr i n).unpair) =
    rank (flipAt (fun _ => b i) (addr i n).unpair)
  simp only [addr, Nat.unpair_pair, flipAt]
  split_ifs <;> simp_all

noncomputable def step (i : ℕ) (v : Prop) (x : ℕ) :=
  copy (fun _ => v) (inc i ((copy (fun _ => v)).symm x))

def rel (i : ℕ) (v : Prop) (x : Fin 2 → ℕ) := step i v (x 0) = x 1

lemma step_pt (i : ℕ) (v : Prop) (n : ℕ) :
    step i v (pt i v n) = pt i v (n+1) := by
  simp [step, pt, inc, addr]

lemma transport (b : ℕ → Prop) (i x : ℕ) :
    step i (b i) (copy b x) = copy b (inc i x) := by
  by_cases h : ∃ n, x = addr i n
  · obtain ⟨n,rfl⟩ := h
    rw [at_addr, step_pt, show inc i (addr i n) = addr i (n+1) by simp [inc, addr], at_addr]
  push Not at h
  rw [inc, if_neg (h _)]
  unfold step
  let e := copy (fun _ => b i)
  have a : ∀ n, e.symm (copy b x) ≠ addr i n := by
    intro n hn
    have z := congrArg e hn
    rw [Equiv.apply_symm_apply] at z
    exact h n ((copy b).injective (z.trans (at_addr b i n).symm))
  rw [inc, if_neg (a _), Equiv.apply_symm_apply]

lemma good (b : ℕ → Prop) (i : ℕ) : PresentsRelation (copy b) (rel i (b i)) := by
  have ev (j : Fin 2) : Primrec (fun x : Fin 2 → ℕ => x j) :=
    fin_app.comp Primrec.id (const j)
  apply (Primrec.eq.comp ((pinc i).comp (ev 0)) (ev 1)).computablePred.of_eq
  intro x
  simp [rel, transport]

lemma graph (f : ℕ → ℕ) (h : ComputablePred (fun z : ℕ × ℕ => f z.1 = z.2)) :
    Computable f := by
  have hc : Computable₂ (fun x y => decide (f x = y)) := h.decide.to₂
  apply (Partrec.rfind hc.partrec₂).of_eq
  intro n
  apply Part.eq_some_iff.mpr
  rw [Nat.mem_rfind]
  constructor
  · simp
  · intro m hm
    simp [hm.ne']

lemma seqcomp (e : ℕ ≃ ℕ) (i : ℕ) (v : Prop) (h : PresentsRelation e (rel i v)) :
    Computable (fun n => e.symm (pt i v n)) := by
  let f := fun x => e.symm (step i v (e x))
  have pf : Computable f := by
    apply graph
    let tup : ℕ × ℕ → Fin 2 → ℕ := fun z j => if j = 0 then z.1 else z.2
    have ht : Primrec tup := by
      apply fin_curry.mpr
      exact Primrec.ite (Primrec.eq.comp snd (const 0)) (fst.comp fst) (snd.comp fst)
    obtain ⟨g,hg,eq⟩ := ComputablePred.computable_iff.mp h
    apply (ComputablePred.computable_iff.mpr ⟨_,hg.comp ht.to_comp,rfl⟩).of_eq
    intro z
    rw [← show rel i v (e ∘ tup z) = (g (tup z) = true) from congrFun eq _]
    simp [rel, tup, f, Equiv.symm_apply_eq]
  have pc : Computable₂ (fun (_ : ℕ) (z : ℕ × ℕ) => f z.2) :=
    (pf.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const (e.symm (pt i v 0))) pc).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (Nat.rec _ _ n) = _
    simp only [id_eq] at ih
    rw [ih]
    simp [f, step_pt]

lemma incompatible (e : ℕ ≃ ℕ) (i : ℕ)
    (a : PresentsRelation e (rel i False)) (b : PresentsRelation e (rel i True)) : False := by
  apply ComputablePred.halting_problem 0
  have x := (seqcomp e i False a).comp (Primrec.encode (α := Code)).to_comp
  have y := (seqcomp e i True b).comp (Primrec.encode (α := Code)).to_comp
  apply (ComputablePred.not (Computable.computablePred
    ((Primrec.eq.decide.comp Primrec.fst Primrec.snd).to_comp.comp (x.pair y)))).of_eq
  intro c
  have z := wz (Nat.pair i (Encodable.encode c))
  simp only [Nat.unpair_pair, Denumerable.ofNat_encode] at z
  rw [← z]
  simp only [Equiv.apply_eq_iff_eq]
  change rank (flipAt (fun _ => False) (addr i (Encodable.encode c)).unpair) ≠
    rank (flipAt (fun _ => True) (addr i (Encodable.encode c)).unpair) ↔ _
  simp [flipAt, addr, ne_comm]

lemma rigid (e f : ℕ ≃ ℕ) (h : ∀ x y, e x < e y ↔ f x < f y) : e = f := by
  have l : StrictMono (fun x => f (e.symm x)) := by
    intro x y xy
    exact (h _ _).mp (by simpa)
  have r : StrictMono (fun x => e (f.symm x)) := by
    intro x y xy
    exact (h _ _).mpr (by simpa)
  ext x
  exact le_antisymm (by simpa using l.le_apply (x := e x))
    (by simpa using r.le_apply (x := f x))

abbrev Copies := {e : ℕ ≃ ℕ // PresentsOrder e}

lemma few : Countable Copies := by
  have h (e : Copies) : ∃ f : ℕ → ℕ, Computable f ∧
      ∀ x y, e.val x < e.val y ↔ f (Nat.pair x y) = Encodable.encode true := by
    obtain ⟨g,hg,h⟩ := ComputablePred.computable_iff.mp e.property
    refine ⟨_, Computable.encode.comp (hg.comp unpair.to_comp), ?_⟩
    intro x y
    simpa only [Nat.unpair_pair, Encodable.encode_injective.eq_iff] using (iff_of_eq (congrFun h (x,y)))
  choose f hf he using h
  let F : Copies → {f : ℕ → ℕ // Computable f} := fun e => ⟨f e,hf e⟩
  apply Function.Injective.countable (f := F)
  intro e d eq
  have z : f e = f d := congrArg Subtype.val eq
  apply Subtype.ext
  exact rigid _ _ fun x y => by rw [he, he, z]

lemma truncate (b : ℕ → Prop) (n : ℕ) : PrimrecPred (fun i => i < n ∧ b i) := by
  induction n with
  | zero => exact (nat_lt.comp Primrec.id (const 0)).of_eq fun i => by simp
  | succ n ih =>
    by_cases h : b n
    · apply (ih.or (Primrec.eq.comp Primrec.id (const n))).of_eq
      intro i
      grind
    · apply ih.of_eq
      intro i
      grind

end Blocks

open Blocks in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342116.main) := by
  intro H
  letI := few
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat Copies
  let b := fun i => ∃ d : Copies, code d = i ∧ PresentsRelation d.val (rel i False)
  have finite : ∀ n : ℕ, ∃ e : ℕ ≃ ℕ, PresentsOrder e ∧
      ∀ i < n, PresentsRelation e (rel i (b i)) := by
    intro n
    refine ⟨_, presents (Blocks.truncate b n), ?_⟩
    intro i hi
    simpa only [and_iff_right hi] using good (fun j => j < n ∧ b j) i
  obtain ⟨e,he,hr⟩ := (H (fun _ => 2) (fun i => rel i (b i))).mp finite
  let d : Copies := ⟨e,he⟩
  let i := code d
  have a := hr i
  by_cases h : b i
  · rw [eq_true h] at a
    obtain ⟨u,hu,hf⟩ := h
    have eq : u = d := inj hu
    subst u
    exact incompatible e i hf a
  · rw [eq_false h] at a
    exact h ⟨d,rfl,a⟩

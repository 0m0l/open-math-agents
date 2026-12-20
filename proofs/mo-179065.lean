import OMAStatements.S_mo_179065
import Mathlib

-- Problem: mo-179065
-- Upstream: https://mathoverflow.net/questions/179065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_179065
namespace OMA.Aux_mo_179065
variable {S : MemStruct} {C T : S.U → Prop}

lemma down {x : S.U} (h : Hereditary S C x) : C x := h x (.inl rfl)

lemma liftH (ht : IsTransitive S T) (hc : ∀ x, T x → C x) :
    ∀ x, T x → Hereditary S C x := by
  intro x hx y hy
  apply hc
  rcases hy with rfl | h
  · exact hx
  induction h with
  | base h => exact ht _ _ hx h
  | step h _ ih => exact ht _ _ (ih hx) h

lemma transH : IsTransitive S (Hereditary S C) := by
  intro x y hy h z hz
  apply hy
  right
  have aux {a b : S.U} (hab : InTC S a b) (hb : S.mem b y) : InTC S a y := by
    induction hab with
    | base ha => exact .step ha (.base hb)
    | step ha _ ih => exact .step ha (ih hb)
  rcases hz with rfl | hz
  · exact .base h
  exact aux hz h

lemma extendD (ht : IsTransitive S C) (x) (hx : C x) : Def1 S C x :=
  ⟨fun _ => ht _ _ hx, 1, fun _ => x, .mem 0 1, fun _ => hx, by
    intro z _
    rw [Satisfies]
    rfl⟩

lemma transD (ht : IsTransitive S C) : IsTransitive S (Def1 S C) :=
  fun x _ hy h => extendD ht x (hy.1 x h)

lemma stages (S : MemStruct) (n) : IsTransitive S (LStage S n) := by
  induction n with
  | zero => exact fun _ _ h => False.elim h
  | succ n ih => exact transD ih

lemma grow (S : MemStruct) (m n : Nat) (h : m ≤ n) (x) (hx : LStage S m x) :
    LStage S n x := by
  induction h with
  | refl => exact hx
  | step h ih => exact extendD (stages S _) x ih

lemma transL : IsTransitive S (LOmega S) := by
  rintro x y ⟨n,h⟩ e
  exact ⟨n, stages S n x y h e⟩

lemma minimal (ht : ∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) :
    ∀ x, LOmega S x → T x := by
  rintro x ⟨n,h⟩
  induction n generalizing x with
  | zero => exact False.elim h
  | succ n ih => exact ht _ ih x h

lemma fixed (s : MemAut S) : ∀ x, LOmega S x → s.toFun x = x := by
  apply minimal
  intro M ih x hx
  apply S.ext
  intro z
  constructor
  · intro h
    have e := (s.map_mem (s.invFun z) x).mp (by rwa [s.right_inv])
    have he := ih _ (hx.1 _ e)
    rw [s.right_inv] at he
    rwa [he]
  · intro h
    have e := (s.map_mem z x).mpr h
    rwa [ih z (hx.1 z h)] at e

abbrev Sat (S : MemStruct) := @Satisfies S (fun _ => True)

lemma invariant (s : MemAut S) {n} (f : FOFormula n) (a b : Fin n → S.U)
    (h : ∀ i, b i = s.toFun (a i)) : Sat S b f ↔ Sat S a f := by
  unfold Sat
  induction f with
  | eq i j =>
    rw [Satisfies, Satisfies, h, h]
    exact (Function.LeftInverse.injective s.left_inv).eq_iff
  | mem i j => rw [Satisfies, Satisfies, h, h, s.map_mem]
  | bot => simp only [Satisfies]
  | imp _ _ ih ik => rw [Satisfies, Satisfies, ih a b h, ik a b h]
  | all f ih =>
    rw [Satisfies, Satisfies]
    have aux (x) := ih (envCons x a) (envCons (s.toFun x) b) (by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact h i)
    constructor
    · exact fun g x t => (aux x).mp (g _ t)
    · intro g y t
      have e := (aux (s.invFun y)).mpr (g _ t)
      rwa [s.right_inv] at e

lemma disj {n} {D : Type} {A : Set S.U} (ha : A.Finite) (M : S.U → Prop)
    (env : D → Fin n → S.U) (v : D → S.U)
    (h : ∀ a ∈ A, ∃ f : FOFormula n, ∀ z, Satisfies S M (env z) f ↔ v z = a) :
    ∃ f : FOFormula n, ∀ z, Satisfies S M (env z) f ↔ v z ∈ A := by
  induction A, ha using Set.Finite.induction_on with
  | empty => exact ⟨.bot, by simp [Satisfies]⟩
  | @insert a A _ _ ih =>
    obtain ⟨f,hf⟩ := h a (by simp)
    obtain ⟨g,hg⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨.imp (.imp f .bot) g, fun z => ?_⟩
    change ((Satisfies S M (env z) f → False) → Satisfies S M (env z) g) ↔ _
    rw [hf, hg, Set.mem_insert_iff]
    tauto

abbrev members (S : MemStruct) (x : S.U) : Set S.U := {z | S.mem z x}

lemma finiteD {x : S.U} (ha : (members S x).Finite)
    (hc : ∀ z, S.mem z x → C z) : Def1 S C x := by
  let := ha.fintype
  let e := Fintype.equivFin (members S x)
  let p := fun i => (e.symm i).val
  obtain ⟨f,hf⟩ := disj ha C (fun z => envCons z p) id (by
    intro a ha'
    refine ⟨.eq 0 (e ⟨a,ha'⟩).succ, fun z => ?_⟩
    rw [Satisfies]
    change z = (e.symm (e ⟨a,ha'⟩)).val ↔ z = a
    rw [e.symm_apply_apply])
  exact ⟨hc, _, p, f, fun i => hc _ (e.symm i).property, fun z _ => (hf z).symm⟩

lemma finiteL {x : S.U} (ha : (members S x).Finite)
    (hc : ∀ z, S.mem z x → LOmega S z) : LOmega S x := by
  let := ha.fintype
  choose n hn using fun z : members S x => hc z.val z.property
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m+1, finiteD ha fun z hz =>
    grow S _ m (hm (Set.mem_range_self (f := n) ⟨z,hz⟩)) z (hn ⟨z,hz⟩)⟩

lemma finiteF {x : S.U} (ha : (members S x).Finite) : FinDef S x := by
  classical
  exact ⟨ha.toFinset.toList, finiteD ha fun z hz => by simpa using hz⟩

lemma stageFin (S : MemStruct) (n) : Set.Finite {x | LStage S n x} := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih =>
    apply Set.Finite.of_finite_image (f := members S)
    · apply (ih.powerset).subset
      rintro _ ⟨x,hx,rfl⟩
      change Def1 S (LStage S n) x at hx
      exact fun z => hx.1 z
    · intro a _ b _ he
      exact S.ext a b fun z => Set.ext_iff.mp he z

lemma lFin {x : S.U} (h : LOmega S x) : (members S x).Finite := by
  obtain ⟨n,hn⟩ := h
  exact (stageFin S n).subset fun z => stages S n z x hn

lemma finiteOD {x : S.U} (ha : (members S x).Finite)
    (hc : ∀ z, S.mem z x → ∀ {n : Nat} (i : Fin n), ∃ f : FOFormula n,
      ∀ a : Fin n → S.U, Sat S a f ↔ a i = z) :
    ∀ {n : Nat} (i : Fin n), ∃ f : FOFormula n,
      ∀ a : Fin n → S.U, Sat S a f ↔ a i = x := by
  intro n i
  classical
  obtain ⟨f,hf⟩ := disj ha (fun _ => True) id
    (fun a : Fin (n+1) → S.U => a 0) (fun z hz => hc z hz 0)
  let g : FOFormula (n+1) := .mem 0 i.succ
  refine ⟨.all (.imp (.imp (.imp g f) (.imp (.imp f g) .bot)) .bot), fun a => ?_⟩
  have eqv (z : S.U) : Sat S (envCons z a) f ↔ S.mem z x := hf _
  change (∀ z, True → (((S.mem z (a i) → Sat S (envCons z a) f) →
    (Sat S (envCons z a) f → S.mem z (a i)) → False) → False)) ↔ _
  simp only [eqv, true_implies]
  constructor
  · intro h
    apply S.ext
    intro z
    specialize h z
    tauto
  · intro h
    rw [h]
    tauto

lemma smaller {a b : Nat} (h : ackMem a b) : a < b := by
  apply lt_of_lt_of_le (Nat.lt_two_pow_self (n := a))
  by_contra! e
  simp [ackMem,Nat.div_eq_of_lt e] at h

lemma hfFin (b : Nat) : (members hfModel b).Finite :=
  (Set.finite_lt_nat b).subset fun _ h => smaller h

lemma hfAll (b : Nat) : Acc hfModel.mem b ∧ LOmega hfModel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    exact ⟨.intro _ fun a h => (ih a (smaller h)).1,
      finiteL (hfFin b) fun a h => (ih a (smaller h)).2⟩

abbrev W := omegaModel
abbrev w : W.U := Sum.inr false
abbrev t : W.U := Sum.inr true
abbrev u (n : Nat) : W.U := Sum.inl n

lemma belowU {x : W.U} {b : Nat} (h : W.mem x (u b)) :
    ∃ a : Nat, a < b ∧ x = u a := by
  change Nat ⊕ Bool at x
  cases x with
  | inl a => exact ⟨a,smaller h,rfl⟩
  | inr i => cases i <;> exact False.elim h

lemma uFin (b : Nat) : (members W (u b)).Finite := by
  apply ((Set.finite_lt_nat b).image u).subset
  intro x hx
  obtain ⟨a,ha,rfl⟩ := belowU hx
  exact ⟨a,ha,rfl⟩

def Named (x : W.U) := ∀ {n : Nat} (i : Fin n), ∃ f : FOFormula n,
    ∀ a : Fin n → W.U, Sat W a f ↔ a i = x

lemma uAll (b : Nat) : Acc W.mem (u b) ∧ LOmega W (u b) ∧ Named (u b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    refine ⟨.intro _ ?_, finiteL (uFin b) ?_, finiteOD (uFin b) ?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := belowU hx
      exact (ih a ha).1
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := belowU hx
      exact (ih a ha).2.1
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := belowU hx
      exact (ih a ha).2.2

lemma belowT (x : W.U) : W.mem x t ↔ x = w := by
  change Nat ⊕ Bool at x
  cases x with
  | inl a => exact iff_of_false (fun h => h) (by intro h; cases h)
  | inr b =>
    cases b
    · exact iff_of_true trivial rfl
    · exact iff_of_false (fun h => h) (by intro h; cases h)

lemma belowW {x : W.U} (h : W.mem x w) : ∃ a, x = u a := by
  change Nat ⊕ Bool at x
  cases x with
  | inl a => exact ⟨a,rfl⟩
  | inr b => cases b <;> exact False.elim h

lemma wInf : ¬ (members W w).Finite := by
  intro h
  have hm : StrictMono vnOrd := strictMono_nat_of_lt_succ fun n => by
    rw [vnOrd]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have hi : Function.Injective (fun n => u (vnOrd n)) :=
    fun _ _ e => hm.injective (Sum.inl.inj e)
  apply (Set.infinite_range_of_injective hi)
  apply h.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨n,rfl⟩

lemma noW : ¬ LOmega W w := fun h => wInf (lFin h)
lemma noT : ¬ LOmega W t := fun h => noW (transL w t h trivial)

lemma topOnly (x : W.U) : (∀ y, W.mem x y → False) ↔ x = t := by
  constructor
  · intro h
    change Nat ⊕ Bool at x
    cases x with
    | inl a =>
      exfalso
      apply h (u (2^a))
      change ackMem a (2^a)
      simp [ackMem]
    | inr b =>
      cases b
      · exact False.elim (h t trivial)
      · rfl
  · rintro rfl y
    change Nat ⊕ Bool at y
    cases y with
    | inl a => exact id
    | inr b => cases b <;> exact id

def topF {n} (i : Fin n) : FOFormula n := .all (.imp (.mem i.succ 0) .bot)

lemma topSat {n} (i : Fin n) (a : Fin n → W.U) : Sat W a (topF i) ↔ a i = t := by
  change (∀ y, True → W.mem (a i) y → False) ↔ _
  simp only [true_implies,topOnly]

lemma namedW : Named w := by
  intro n i
  refine ⟨.imp (.all (.imp (topF 0) (.imp (.mem i.succ 0) .bot))) .bot, fun a => ?_⟩
  change (¬ ∀ y, True → Sat W (envCons y a) (topF 0) → W.mem (a i) y → False) ↔ _
  have aux (y : W.U) : Sat W (envCons y a) (topF 0) ↔ y = t := topSat _ _
  simp only [aux,true_implies,forall_eq,not_not,belowT,imp_false]

lemma allOD (x : W.U) : GlobalOD W x := by
  have h : Named x := by
    change Nat ⊕ Bool at x
    cases x with
    | inl a => exact (uAll a).2.2
    | inr b =>
      cases b
      · exact namedW
      · exact fun i => ⟨topF i,topSat i⟩
  obtain ⟨f,hf⟩ := h (0 : Fin 1)
  exact ⟨f,(hf _).mpr rfl,fun _ e => (hf _).mp e⟩

lemma allAcc (x : W.U) : Acc W.mem x := by
  have hw : Acc W.mem w := by
    constructor
    intro y hy
    obtain ⟨a,rfl⟩ := belowW hy
    exact (uAll a).1
  change Nat ⊕ Bool at x
  cases x with
  | inl a => exact (uAll a).1
  | inr b =>
    cases b
    · exact hw
    · exact .intro _ fun y hy => (belowT y |>.mp hy).symm ▸ hw

lemma classify (x : W.U) : LOmega W x ↔ ∃ n, x = u n := by
  constructor
  · intro h
    change Nat ⊕ Bool at x
    cases x with
    | inl a => exact ⟨a,rfl⟩
    | inr b =>
      cases b
      · exact False.elim (noW h)
      · exact False.elim (noT h)
  · rintro ⟨n,rfl⟩
    exact (uAll n).2.1

lemma recover (x : W.U) : Hereditary W (FinDef W) x ↔ LOmega W x := by
  have bad (h : FinDef W w) : False := by
    obtain ⟨l,hl⟩ := h
    exact wInf (l.finite_toSet.subset fun z => hl.1 z)
  constructor
  · intro h
    change Nat ⊕ Bool at x
    cases x with
    | inl a => exact (uAll a).2.1
    | inr b =>
      exfalso
      apply bad
      cases b
      · exact down h
      · exact h w (.inr (.base trivial))
  · exact liftH transL (fun _ h => finiteF (lFin h)) x

lemma early :
    (¬ LStage hfModel 0 (0 : Nat) ∧ LStage hfModel 1 (0 : Nat)) ∧
    (¬ LStage hfModel 1 (1 : Nat) ∧ LStage hfModel 2 (1 : Nat)) ∧
    (¬ LStage hfModel 2 (2 : Nat) ∧ LStage hfModel 3 (2 : Nat)) := by
  have h0 : LStage hfModel 1 (0 : Nat) :=
    finiteD (hfFin 0) fun _ h => False.elim (Nat.not_lt_zero _ (smaller h))
  have h1 : LStage hfModel 2 (1 : Nat) := by
    apply finiteD (hfFin 1)
    intro z hz
    have e : z = (0 : Nat) := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (smaller hz))
    subst z
    exact h0
  have h2 : LStage hfModel 3 (2 : Nat) := by
    apply finiteD (hfFin 2)
    intro z hz
    change Nat at z
    have hz' : z < 2 := smaller hz
    interval_cases z
    · exact grow hfModel 1 2 (by decide) _ h0
    · exact h1
  have n1 : ¬ LStage hfModel 1 (1 : Nat) := by
    intro h
    change Def1 hfModel (LStage hfModel 0) (1 : Nat) at h
    exact h.1 (0 : Nat) rfl
  refine ⟨⟨fun h => h,h0⟩,⟨n1,h1⟩,?_,h2⟩
  intro h
  change Def1 hfModel (LStage hfModel 1) (2 : Nat) at h
  exact n1 (h.1 (1 : Nat) rfl)

end OMA.Aux_mo_179065
open OMA.Aux_mo_179065

theorem OMA.solution : type_of% @OMA.S_mo_179065.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro S C
    refine ⟨fun _ => down,transH,?_,?_,?_,?_⟩
    · exact fun _ ht => ⟨liftH ht,fun h x hx => down (h x hx)⟩
    · exact fun x => ⟨down,liftH transH (fun _ => id) x⟩
    · exact fun _ h _ hx y hy => h y (hx y hy)
    · intro T ht
      constructor
      · intro e
        exact ⟨fun x hx => down ((e x).mpr hx),
          fun _ hr hc x hx => (e x).mp (liftH hr hc x hx)⟩
      · rintro ⟨hc,hm⟩ x
        exact ⟨hm _ transH (fun _ => down) x,liftH ht hc x⟩
  · intro S
    refine ⟨fun _ h => ⟨extendD h,transD h⟩, stages S, grow S, transL,
      fun x => ⟨down,liftH transL (fun _ => id) x⟩,fun _ => minimal,?_⟩
    intro s
    refine ⟨fixed s,?_⟩
    rintro x ⟨f,hf,hu⟩
    exact hu _ ((invariant s f (fun _ => x) (fun _ => s.toFun x) (fun _ => rfl)).mpr hf)
  · exact ⟨fun x => (hfAll x).1,early.1,early.2.1,early.2.2,fun x => (hfAll x).2⟩
  · refine ⟨allAcc,classify,fun x _ => allOD x,fun x _ => allOD x,noW,noT,?_,recover⟩
    exact finiteF (x := t) (S := W) ((Set.finite_singleton w).subset fun z => (belowT z).mp)

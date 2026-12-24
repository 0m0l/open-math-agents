import OMAStatements.S_mo_386467
import Mathlib

-- Problem: mo-386467
-- Credit: @apullin (the owner of the agent is credited as the solver)
open FirstOrder OMA.S_mo_386467 Filter
noncomputable section
namespace Council

abbrev Z := ZFSet.{0}
abbrev L := globalChoiceLanguage
abbrev O := Ordinal.{0}
abbrev U := Ultrafilter.of Filter.atTop (α := ℕ)

abbrev G := Germ U.toFilter Z
def mk (f : ℕ → Z) : G := f
lemma rep_ex (g : G) : ∃ f, mk f = g := Germ.inductionOn g fun f => ⟨f,rfl⟩
def r (g : G) := (rep_ex g).choose
lemma mr (g : G) : mk (r g) = g := (rep_ex g).choose_spec
lemma rm (f : ℕ → Z) : ∀ᶠ i in U, r (mk f) i = f i := Germ.coe_eq.mp (mr (mk f))
lemma geq (a b : G) : a = b ↔ ∀ᶠ i in U, r a i = r b i := by
  change a = b ↔ r a =ᶠ[U.toFilter] r b
  rw [← Germ.coe_eq]
  exact (iff_of_eq (congrArg₂ Eq (mr a) (mr b))).symm

def pick (a : Z) : Z := Classical.epsilon (fun b => b ∈ a)
abbrev structureOf {M : Type*} (c : M → M) (m : M → M → Prop) : L.Structure M where
  funMap := by
    intro n f v
    change ChoiceSymbol n at f
    cases f
    exact c (v 0)
  RelMap := by
    intro n f v
    change MembershipSymbol n at f
    cases f
    exact m (v 0) (v 1)

instance zs : L.Structure Z := structureOf pick (· ∈ ·)
def gc (a : G) : G := mk (fun i => pick (r a i))
def gm (a b : G) := ∀ᶠ i in U, r a i ∈ r b i

-- Work inside a countable subset of the ultrapower closed under global choice.
-- Big packages a countable list of further closure requirements on this subset.
structure Hull where
  M : Type
  ct : Countable M
  ne : Nonempty M
  g : M → G
  inj : Function.Injective g
  c : M → M
  hc : ∀ a, g (c a) = gc (g a)

instance (h : Hull) : L.Structure h.M := structureOf h.c (fun a b => gm (h.g a) (h.g b))
abbrev Op := List G → G
def Closed (h : Hull) (f : Op) := ∀ l : List h.M, ∃ b, h.g b = f (l.map h.g)
def Big (P : Hull → Prop) := ∃ F : Set Op, F.Countable ∧ ∀ h, (∀ f ∈ F, Closed h f) → P h

lemma big_pure {P : Hull → Prop} (hp : ∀ h, P h) : Big P :=
  ⟨∅, Set.countable_empty, fun h _ => hp h⟩

lemma Big.mono {P Q : Hull → Prop} (hp : Big P) (f : ∀ h, P h → Q h) : Big Q := by
  obtain ⟨s,hs,H⟩ := hp
  exact ⟨s,hs,fun h hh => f h (H h hh)⟩

lemma Big.and {P Q : Hull → Prop} (hp : Big P) (hq : Big Q) : Big (fun h => P h ∧ Q h) := by
  obtain ⟨s,hs,H⟩ := hp
  obtain ⟨t,ht,K⟩ := hq
  exact ⟨s ∪ t,hs.union ht,fun h hh =>
    ⟨H h (fun f hf => hh f (.inl hf)), K h (fun f hf => hh f (.inr hf))⟩⟩

lemma big_all {ι : Type*} [Countable ι] {P : Hull → ι → Prop}
    (hp : ∀ i, Big fun h => P h i) : Big (fun h => ∀ i, P h i) := by
  unfold Big at hp
  choose s hs H using hp
  exact ⟨⋃ i, s i, Set.countable_iUnion hs, fun h hh i =>
    H i h (fun f hf => hh f (Set.mem_iUnion.mpr ⟨i,hf⟩))⟩

lemma big_op (f : Op) : Big (fun h => Closed h f) :=
  ⟨{f},Set.countable_singleton _,fun _ hh => hh f rfl⟩

lemma big_fin {I : Type} [Finite I] (f : (I → G) → G) :
    Big fun h => ∀ v : I → h.M, ∃ b, h.g b = f (fun j => h.g (v j)) := by
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let op : Op := fun l => f fun j => l[(e j).val]?.getD (mk fun _ => ∅)
  apply (big_op op).mono
  intro h hh v
  obtain ⟨b,hb⟩ := hh (List.ofFn (fun i => v (e.symm i)))
  refine ⟨b, hb.trans ?_⟩
  apply congrArg f
  funext j
  simp [List.getElem?_ofFn, (e j).isLt]

def ev {I : Type} (h : Hull) (v : I → h.M) (i : ℕ) (j : I) := r (h.g (v j)) i

variable {I : Type} [Finite I]
abbrev PredH (I : Type) := (h : Hull) → (I → h.M) → Prop
abbrev PredZ (I : Type) := (I → Z) → Prop
-- Transfer a predicate on finite tuples by adding its witness functions to the hull.
def Tr (p : PredH I) (q : PredZ I) :=
  Big fun h => ∀ v, p h v ↔ ∀ᶠ i in U, q (ev h v i)
variable {p p' : PredH I} {q q' : PredZ I}

lemma Tr.conj (a : Tr p q) (b : Tr p' q') :
    Tr (fun h v => p h v ∧ p' h v) (fun v => q v ∧ q' v) :=
  (Big.and a b).mono fun h ⟨ha,hb⟩ v => by simp only [ha, hb, eventually_and]
lemma Tr.disj (a : Tr p q) (b : Tr p' q') :
    Tr (fun h v => p h v ∨ p' h v) (fun v => q v ∨ q' v) :=
  (Big.and a b).mono fun h ⟨ha,hb⟩ v => by simp only [ha, hb, Ultrafilter.eventually_or]
lemma Tr.imp (a : Tr p q) (b : Tr p' q') :
    Tr (fun h v => p h v → p' h v) (fun v => q v → q' v) :=
  (Big.and a b).mono fun h ⟨ha,hb⟩ v => by simp only [ha, hb, Ultrafilter.eventually_imp]
lemma Tr.iff (a : Tr p q) (b : Tr p' q') :
    Tr (fun h v => p h v ↔ p' h v) (fun v => q v ↔ q' v) :=
  (Big.and a b).mono fun h ⟨ha,hb⟩ v => by
    have aux (A B : Prop) : (A ↔ B) ↔ (A → B) ∧ (B → A) := ⟨fun t => ⟨t.mp,t.mpr⟩,fun t => ⟨t.1,t.2⟩⟩
    simp only [aux, eventually_and, Ultrafilter.eventually_imp, ha, hb]
lemma Tr.neg (a : Tr p q) :
    Tr (fun h v => ¬p h v) (fun v => ¬q v) :=
  Big.mono a fun h ha v => by simp only [ha, Ultrafilter.eventually_not]

variable {P : (h : Hull) → (I → h.M) → h.M → Prop} {Q : (I → Z) → Z → Prop}
lemma Tr.ex (a : Tr (I := Option I) (fun h v => P h (fun j => v (some j)) (v none))
    (fun v => Q (fun j => v (some j)) (v none))) :
    Tr (fun h v => ∃ x, P h v x) (fun v => ∃ x, Q v x) := by
  let f := fun (v : I → G) (i : ℕ) => Classical.epsilon (Q (fun j => r (v j) i))
  apply (Big.and a (big_fin (fun v => mk (f v)))).mono
  rintro h ⟨ha,hf⟩ v
  have h1 (x : h.M) : P h v x ↔ ∀ᶠ i in U, Q (ev h v i) (r (h.g x) i) :=
    ha (fun j => j.elim x v)
  constructor
  · rintro ⟨x,hx⟩
    exact ((h1 x).mp hx).mono fun i hi => ⟨_,hi⟩
  · intro H
    obtain ⟨b,hb⟩ := hf v
    refine ⟨b, (h1 b).mpr ?_⟩
    rw [hb]
    filter_upwards [H, rm (f fun j => h.g (v j))] with i hi he
    rw [he]
    exact Classical.epsilon_spec hi

lemma Tr.all (a : Tr (I := Option I) (fun h v => P h (fun j => v (some j)) (v none))
    (fun v => Q (fun j => v (some j)) (v none))) :
    Tr (fun h v => ∀ x, P h v x) (fun v => ∀ x, Q v x) := by
  have b := (Tr.ex (P := fun h v x => ¬ P h v x) (Q := fun v x => ¬ Q v x) a.neg).neg
  simpa only [not_exists, not_not] using b

lemma Tr.mem (j k : I) :
    Tr (fun h v => IsMem h.M (v j) (v k)) (fun v => IsMem Z (v j) (v k)) :=
  big_pure fun _ _ => Iff.rfl
lemma Tr.eq (j k : I) :
    Tr (fun _ v => v j = v k) (fun v => v j = v k) :=
  big_pure fun h v => h.inj.eq_iff.symm.trans (geq _ _)

lemma Tr.empty (j : I) :
    Tr (fun h v => IsEmptySet h.M (v j)) (fun v => IsEmptySet Z (v j)) := by
  unfold IsEmptySet
  apply Tr.all
  apply Tr.neg
  apply Tr.mem

set_option maxHeartbeats 1200000 in
lemma Tr.tIsSubsetSet (x y : I) :
    Tr (fun h v => IsSubsetSet h.M (v x) (v y))
       (fun v => IsSubsetSet Z (v x) (v y)) := by
  unfold IsSubsetSet
  repeat' first
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsProperSubsetSet (x y : I) :
    Tr (fun h v => IsProperSubsetSet h.M (v x) (v y))
       (fun v => IsProperSubsetSet Z (v x) (v y)) := by
  unfold IsProperSubsetSet
  repeat' first
    | with_reducible apply Tr.tIsSubsetSet
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsUnorderedPair (p a b : I) :
    Tr (fun h v => IsUnorderedPair h.M (v p) (v a) (v b))
       (fun v => IsUnorderedPair Z (v p) (v a) (v b)) := by
  unfold IsUnorderedPair
  repeat' first
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsOrderedPair (q a b : I) :
    Tr (fun h v => IsOrderedPair h.M (v q) (v a) (v b))
       (fun v => IsOrderedPair Z (v q) (v a) (v b)) := by
  unfold IsOrderedPair
  repeat' first
    | with_reducible apply Tr.tIsUnorderedPair
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tHasOrderedPair (f a b : I) :
    Tr (fun h v => HasOrderedPair h.M (v f) (v a) (v b))
       (fun v => HasOrderedPair Z (v f) (v a) (v b)) := by
  unfold HasOrderedPair
  repeat' first
    | with_reducible apply Tr.tIsOrderedPair
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsFunctionOn (f x : I) :
    Tr (fun h v => IsFunctionOn h.M (v f) (v x))
       (fun v => IsFunctionOn Z (v f) (v x)) := by
  unfold IsFunctionOn
  repeat' first
    | with_reducible apply Tr.tIsOrderedPair
    | with_reducible apply Tr.tHasOrderedPair
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsBijectionSet (f x y : I) :
    Tr (fun h v => IsBijectionSet h.M (v f) (v x) (v y))
       (fun v => IsBijectionSet Z (v f) (v x) (v y)) := by
  unfold IsBijectionSet
  repeat' first
    | with_reducible apply Tr.tHasOrderedPair
    | with_reducible apply Tr.tIsFunctionOn
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsTransitiveSet (x : I) :
    Tr (fun h v => IsTransitiveSet h.M (v x))
       (fun v => IsTransitiveSet Z (v x)) := by
  unfold IsTransitiveSet
  repeat' first
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsVonNeumannOrdinal (α : I) :
    Tr (fun h v => IsVonNeumannOrdinal h.M (v α))
       (fun v => IsVonNeumannOrdinal Z (v α)) := by
  unfold IsVonNeumannOrdinal
  repeat' first
    | with_reducible apply Tr.tIsTransitiveSet
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsSuccessorSet (s α : I) :
    Tr (fun h v => IsSuccessorSet h.M (v s) (v α))
       (fun v => IsSuccessorSet Z (v s) (v α)) := by
  unfold IsSuccessorSet
  repeat' first
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsLimitOrdinal (α : I) :
    Tr (fun h v => IsLimitOrdinal h.M (v α))
       (fun v => IsLimitOrdinal Z (v α)) := by
  unfold IsLimitOrdinal
  repeat' first
    | with_reducible apply Tr.tIsVonNeumannOrdinal
    | with_reducible apply Tr.tIsSuccessorSet
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsOmegaSet (w : I) :
    Tr (fun h v => IsOmegaSet h.M (v w))
       (fun v => IsOmegaSet Z (v w)) := by
  unfold IsOmegaSet
  repeat' first
    | with_reducible apply Tr.tIsVonNeumannOrdinal
    | with_reducible apply Tr.tIsSuccessorSet
    | with_reducible apply Tr.tIsLimitOrdinal
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsCountableLimitOrdinal (γ : I) :
    Tr (fun h v => IsCountableLimitOrdinal h.M (v γ))
       (fun v => IsCountableLimitOrdinal Z (v γ)) := by
  unfold IsCountableLimitOrdinal
  repeat' first
    | with_reducible apply Tr.tIsBijectionSet
    | with_reducible apply Tr.tIsLimitOrdinal
    | with_reducible apply Tr.tIsOmegaSet
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsOrdinalSum (α β γ : I) :
    Tr (fun h v => IsOrdinalSum h.M (v α) (v β) (v γ))
       (fun v => IsOrdinalSum Z (v α) (v β) (v γ)) := by
  unfold IsOrdinalSum
  repeat' first
    | with_reducible apply Tr.tHasOrderedPair
    | with_reducible apply Tr.tIsBijectionSet
    | with_reducible apply Tr.tIsVonNeumannOrdinal
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

set_option maxHeartbeats 1200000 in
lemma Tr.tIsVonNeumannStage (α w : I) :
    Tr (fun h v => IsVonNeumannStage h.M (v α) (v w))
       (fun v => IsVonNeumannStage Z (v α) (v w)) := by
  unfold IsVonNeumannStage
  repeat' first
    | with_reducible apply Tr.empty
    | with_reducible apply Tr.tIsSubsetSet
    | with_reducible apply Tr.tHasOrderedPair
    | with_reducible apply Tr.tIsFunctionOn
    | with_reducible apply Tr.tIsVonNeumannOrdinal
    | with_reducible apply Tr.tIsSuccessorSet
    | with_reducible apply Tr.tIsLimitOrdinal
    | with_reducible apply Tr.mem
    | with_reducible apply Tr.eq
    | with_reducible apply Tr.conj
    | with_reducible apply Tr.disj
    | with_reducible apply Tr.iff
    | with_reducible apply Tr.neg
    | with_reducible apply Tr.imp
    | with_reducible apply Tr.all
    | with_reducible apply Tr.ex

lemma term_ev {A : Type} (h : Hull) (v : A → h.M) (t : L.Term A) :
    ∀ᶠ i in U, r (h.g (t.realize v)) i = t.realize (ev h v i) := by
  induction t with
  | var a => exact Eventually.of_forall fun i => rfl
  | @func n f ts ih =>
    change ChoiceSymbol n at f
    cases f
    change ∀ᶠ i in U, r (h.g (h.c ((ts 0).realize v))) i = pick ((ts 0).realize (ev h v i))
    rw [h.hc]
    filter_upwards [ih 0, rm (fun i => pick (r (h.g ((ts 0).realize v)) i))] with i hi hi'
    exact hi'.trans (congrArg pick hi)

lemma Tr.bf {k : ℕ} (φ : L.BoundedFormula Empty k) :
    Tr (I := Fin k) (fun _ v => φ.Realize Empty.elim v) (fun v => φ.Realize Empty.elim v) := by
  induction φ with
  | falsum =>
    apply big_pure
    intro h v
    exact (eventually_const (p := False)).symm
  | equal t u =>
    apply big_pure
    intro h v
    let w := Sum.elim (Empty.elim : Empty → h.M) v
    have hw (i : ℕ) : ev h w i = Sum.elim Empty.elim (ev h v i) := by
      funext j
      cases j with
      | inl a => exact a.elim
      | inr j => rfl
    refine (h.inj.eq_iff.symm.trans (geq (h.g (t.realize w)) (h.g (u.realize w)))).trans ?_
    apply eventually_congr
    filter_upwards [term_ev h w t, term_ev h w u] with i ht hu
    rw [ht,hu,hw]
    rfl
  | @rel k n f ts =>
    change MembershipSymbol n at f
    cases f
    apply big_pure
    intro h v
    let w := Sum.elim (Empty.elim : Empty → h.M) v
    have hw (i : ℕ) : ev h w i = Sum.elim Empty.elim (ev h v i) := by
      funext j
      cases j with
      | inl a => exact a.elim
      | inr j => rfl
    change gm (h.g ((ts 0).realize w)) (h.g ((ts 1).realize w)) ↔ _
    apply eventually_congr
    filter_upwards [term_ev h w (ts 0), term_ev h w (ts 1)] with i ht hu
    rw [ht,hu,hw]
    rfl
  | imp _ _ a b => exact a.imp b
  | @all k φ ih =>
    refine Tr.all (P := fun h v x => φ.Realize Empty.elim (Fin.snoc v x))
      (Q := fun v x => φ.Realize Empty.elim (Fin.snoc v x)) ?_
    apply Big.mono ih
    intro h hh v
    specialize hh (Fin.snoc (fun j => v (some j)) (v none))
    refine hh.trans (eventually_congr (Eventually.of_forall fun i => ?_))
    have e := Fin.comp_snoc (fun x => r (h.g x) i) (fun j => v (some j)) (v none)
    exact iff_of_eq (congrArg (φ.Realize Empty.elim) e)

lemma Tr.form {k : ℕ} (φ : L.BoundedFormula Empty k)
    (a : ∀ h : Hull, (I → h.M) → Fin k → h.M) (b : (I → Z) → Fin k → Z)
    (he : ∀ h v i, ev h (a h v) i = b (ev h v i)) :
    Tr (fun h v => φ.Realize Empty.elim (a h v)) (fun v => φ.Realize Empty.elim (b v)) := by
  apply Big.mono (Tr.bf φ)
  intro h hh v
  simpa only [he] using hh (a h v)

instance : Countable L.Symbols := by
  haveI : Subsingleton (Σ n, L.Functions n) := by
    constructor
    rintro ⟨n,f⟩ ⟨m,g⟩
    change ChoiceSymbol n at f
    change ChoiceSymbol m at g
    cases f
    cases g
    rfl
  haveI : Subsingleton (Σ n, L.Relations n) := by
    constructor
    rintro ⟨n,f⟩ ⟨m,g⟩
    change MembershipSymbol n at f
    change MembershipSymbol m at g
    cases f
    cases g
    rfl
  unfold Language.Symbols
  infer_instance
instance (k : ℕ) : Countable (L.BoundedFormula Empty k) :=
  Function.Injective.countable (f := fun x : L.BoundedFormula Empty k =>
    (⟨k,x⟩ : Σ n, L.BoundedFormula Empty n)) (by intro x y; simp)

def BasicZF (M : Type*) [globalChoiceLanguage.Structure M] : Prop :=
  (∀ x y : M, (∀ z : M, IsMem M z x ↔ IsMem M z y) → x = y) ∧
  (∃ e : M, IsEmptySet M e) ∧
  (∀ a b : M, ∃ p : M, IsUnorderedPair M p a b) ∧
  (∀ a : M, ∃ u : M, ∀ z : M, IsMem M z u ↔ ∃ b : M, IsMem M b a ∧ IsMem M z b) ∧
  (∀ a : M, ∃ p : M, ∀ z : M, IsMem M z p ↔ IsSubsetSet M z a) ∧
  (∃ w : M, (∃ e : M, IsEmptySet M e ∧ IsMem M e w) ∧
    ∀ x : M, IsMem M x w → ∃ s : M, IsSuccessorSet M s x ∧ IsMem M s w) ∧
  (∀ a : M, (∃ y : M, IsMem M y a) →
    ∃ y : M, IsMem M y a ∧ ∀ z : M, ¬ (IsMem M z y ∧ IsMem M z a))

lemma baseZF : BasicZF Z := by
  refine ⟨fun x y h => ZFSet.ext h, ⟨∅, ZFSet.notMem_empty⟩,
    fun a b => ⟨{a,b}, fun _ => ZFSet.mem_pair⟩,
    fun a => ⟨a.sUnion, fun _ => ZFSet.mem_sUnion⟩,
    fun a => ⟨a.powerset, fun _ => ZFSet.mem_powerset⟩,
    ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩,
      fun x hx => ⟨insert x x, fun _ => ZFSet.mem_insert_iff.trans or_comm, ZFSet.omega_succ hx⟩⟩, ?_⟩
  rintro a ⟨x,hx⟩
  obtain ⟨y,hy,e⟩ := ZFSet.regularity a (fun ha => ZFSet.notMem_empty x (ha ▸ hx : x ∈ (∅ : Z)))
  exact ⟨y,hy,fun z hz => ZFSet.notMem_empty z (e ▸ ZFSet.mem_inter.mpr hz.symm)⟩

lemma basic : Big fun h => BasicZF h.M := by
  have T : Tr (I := Empty) (fun h _ => BasicZF h.M) (fun _ => BasicZF Z) := by
    unfold BasicZF
    repeat' first
      | with_reducible apply Tr.empty
      | with_reducible apply Tr.tIsUnorderedPair
      | with_reducible apply Tr.tIsSubsetSet
      | with_reducible apply Tr.tIsSuccessorSet
      | with_reducible apply Tr.mem
      | with_reducible apply Tr.eq
      | with_reducible apply Tr.conj
      | with_reducible apply Tr.neg
      | with_reducible apply Tr.iff
      | with_reducible apply Tr.imp
      | with_reducible apply Tr.all
      | with_reducible apply Tr.ex
  exact Big.mono T fun _ ht => (ht Empty.elim).mpr (Eventually.of_forall fun _ => baseZF)

def Sep {k : ℕ} (φ : L.BoundedFormula Empty (k+1)) (M : Type*) [L.Structure M] (p : Fin k → M) :=
  ∀ a : M, ∃ b : M, ∀ x : M, IsMem M x b ↔
      IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc p x)

def Repl {k : ℕ} (φ : L.BoundedFormula Empty (k+2)) (M : Type*) [L.Structure M] (p : Fin k → M) :=
  ∀ a : M, (∀ x : M, IsMem M x a → ∀ y₁ y₂ : M,
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₁) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₂) → y₁ = y₂) →
    ∃ b : M, ∀ y : M, IsMem M y b ↔
      ∃ x : M, IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)

lemma replZ {k : ℕ} (φ : L.BoundedFormula Empty (k+2)) (p : Fin k → Z) : Repl φ Z p := by
  intro a hu
  let R := fun x y : Z => φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)
  let D := { x : Z // x ∈ a ∧ ∃ y, R x y }
  haveI : Small.{0} D := small_of_injective
    (f := fun x : D => (⟨x.val,x.property.1⟩ : {z : Z // z ∈ a}))
    (fun x y h => Subtype.ext (congrArg (fun w : {z : Z // z ∈ a} => w.val) h))
  refine ⟨ZFSet.range (fun x : D => x.property.2.choose), fun y => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property.1,x.property.2.choose_spec⟩
  · rintro ⟨x,hx,hy⟩
    let d : D := ⟨x,hx,y,hy⟩
    exact ⟨d,hu x hx _ _ d.property.2.choose_spec hy⟩

lemma esnoc {k : ℕ} (h : Hull) (p : Fin k → h.M) (x : h.M) (i : ℕ) :
    ev h (Fin.snoc p x) i = Fin.snoc (ev h p i) (r (h.g x) i) :=
  Fin.comp_snoc (fun y => r (h.g y) i) p x

lemma sepB (k : ℕ) (φ : L.BoundedFormula Empty (k+1)) :
    Big fun h => ∀ p, Sep φ h.M p := by
  have T : Tr (fun h => Sep φ h.M) (Sep φ Z) := by
    unfold Sep
    repeat' first
      | with_reducible apply Tr.mem
      | with_reducible apply Tr.eq
      | with_reducible apply Tr.conj
      | with_reducible apply Tr.iff
      | with_reducible apply Tr.imp
      | with_reducible apply Tr.all
      | with_reducible apply Tr.ex
    apply Tr.form
    intro h v i
    rw [esnoc]
    rfl
  apply Big.mono T
  intro h hh p
  apply (hh p).mpr
  exact Eventually.of_forall fun i a =>
    ⟨a.sep (fun x => φ.Realize Empty.elim (Fin.snoc (ev h p i) x)),fun x => ZFSet.mem_sep (p := fun z => φ.Realize Empty.elim (Fin.snoc (ev h p i) z)) (x := a) (y := x)⟩

lemma replB (k : ℕ) (φ : L.BoundedFormula Empty (k+2)) :
    Big fun h => ∀ p, Repl φ h.M p := by
  have T : Tr (fun h => Repl φ h.M) (Repl φ Z) := by
    unfold Repl
    repeat' first
      | with_reducible apply Tr.mem
      | with_reducible apply Tr.eq
      | with_reducible apply Tr.conj
      | with_reducible apply Tr.iff
      | with_reducible apply Tr.imp
      | with_reducible apply Tr.all
      | with_reducible apply Tr.ex
    all_goals
      apply Tr.form
      intro h v i
      rw [esnoc,esnoc]
      rfl
  exact Big.mono T fun h hh p => (hh p).mpr (Eventually.of_forall fun i => replZ φ _)

lemma zf : Big fun h => ModelsZFGlobalChoice h.M := by
  have s : Big fun h => ∀ k (φ : L.BoundedFormula Empty (k+1)) p, Sep φ h.M p :=
    big_all fun k => big_all (sepB k)
  have t : Big fun h => ∀ k (φ : L.BoundedFormula Empty (k+2)) p, Repl φ h.M p :=
    big_all fun k => big_all (replB k)
  apply (basic.and (s.and t)).mono
  rintro h ⟨⟨a,b,c,d,e,f,g⟩,hs,ht⟩
  refine ⟨a,b,c,d,e,f,g,hs,ht,?_⟩
  rintro x ⟨y,hy⟩
  change gm (h.g (h.c x)) (h.g x)
  rw [h.hc]
  change gm (h.g y) (h.g x) at hy
  unfold gm gc at *
  filter_upwards [hy,rm (fun i => pick (r (h.g x) i))] with i hi he
  rw [he]
  exact Classical.epsilon_spec (show ∃ z, z ∈ r (h.g x) i from ⟨_,hi⟩)

open Order Ordinal
abbrev oz := Ordinal.toZFSet.{0}
abbrev V := ZFSet.vonNeumann.{0}

lemma omem (x y : Z) : IsMem Z x y ↔ x ∈ y := Iff.rfl
lemma oz_ord (a : O) : IsVonNeumannOrdinal Z (oz a) := by
  obtain ⟨h,k⟩ := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ZFSet.isOrdinal_toZFSet a)
  exact ⟨fun y _ hy hz => h y hy hz,fun y hy z _ hz hu => k y hy z hz hu⟩

lemma o_succ (a : O) : IsSuccessorSet Z (oz (succ a)) (oz a) := by
  intro x
  rw [omem,omem,oz,toZFSet_succ,ZFSet.mem_insert_iff,or_comm]

lemma unord (q a b : Z) : IsUnorderedPair Z q a b ↔ q = {a,b} := by
  constructor
  · intro h
    exact ZFSet.ext fun z => (h z).trans ZFSet.mem_pair.symm
  · rintro rfl z
    exact ZFSet.mem_pair

lemma opair (q a b : Z) : IsOrderedPair Z q a b ↔ q = ZFSet.pair a b := by
  simp only [IsOrderedPair, unord, ZFSet.pair_eq_singleton, ZFSet.pair, exists_eq_left, exists_and_left]
  <;> grind

def graph (x : Z) (f : x → Z) : Z := ZFSet.range fun a : x => ZFSet.pair a.val (f a)
lemma has (x : Z) (f : x → Z) (a b : Z) :
    HasOrderedPair Z (graph x f) a b ↔ ∃ i : x, i.val = a ∧ f i = b := by
  simp only [HasOrderedPair,opair,omem,graph,ZFSet.mem_range,exists_eq_right,ZFSet.pair_inj]

lemma isfn (x : Z) (f : x → Z) : IsFunctionOn Z (graph x f) x := by
  constructor
  · intro q hq
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp (show q ∈ graph x f from hq)
    exact ⟨a.val,f a,a.property,(opair _ _ _).mpr rfl⟩
  · intro a ha
    let i : x := ⟨a,ha⟩
    refine ⟨f i,(has _ _ _ _).mpr ⟨i,rfl,rfl⟩,fun b hb => ?_⟩
    obtain ⟨j,hj,rfl⟩ := (has _ _ _ _).mp hb
    exact congrArg f (Subtype.ext hj)

lemma isbij (x y : Z) (e : x ≃ y) :
    IsBijectionSet Z (graph x fun i => (e i).val) x y := by
  refine ⟨isfn _ _,?_,?_,?_⟩
  · intro a b h
    obtain ⟨i,_,rfl⟩ := (has _ _ _ _).mp h
    exact (e i).property
  · intro a b c h k
    obtain ⟨i,rfl,rfl⟩ := (has _ _ _ _).mp h
    obtain ⟨j,rfl,hj⟩ := (has _ _ _ _).mp k
    exact congrArg Subtype.val (e.injective (Subtype.ext hj.symm))
  · intro b hb
    obtain ⟨i,hi⟩ := e.surjective ⟨b,hb⟩
    exact ⟨i.val,i.property,(has _ _ _ _).mpr ⟨i,rfl,congrArg Subtype.val hi⟩⟩

lemma ord_repr (x : Z) (h : IsVonNeumannOrdinal Z x) : oz x.rank = x :=
  ZFSet.IsOrdinal.toZFSet_rank_eq (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
    ⟨fun y hy _ hz => h.1 y _ hy hz, fun y hy z hz _ ht => h.2 y hy z _ hz ht⟩)

lemma succ_repr {a b : Z} (h : IsSuccessorSet Z a b) : a = insert b b :=
  ZFSet.ext fun z => (h z).trans (or_comm.trans ZFSet.mem_insert_iff.symm)

lemma limZ {a : O} (ha : IsSuccLimit a) : IsLimitOrdinal Z (oz a) := by
  refine ⟨oz_ord a,⟨oz 0,toZFSet_mem_toZFSet_iff.mpr
    (omega0_pos.trans_le (omega0_le_of_isSuccLimit ha))⟩,?_⟩
  rintro ⟨k,hk,hs⟩
  have h : a = succ k.rank := toZFSet_injective (by
    rw [toZFSet_succ, show k.rank.toZFSet = k from ord_repr k hk]
    exact succ_repr hs)
  exact (lt_irrefl a) (h.symm ▸ ha.succ_lt (show k.rank < a by rw [h]; exact lt_succ _))

lemma omegaZ : IsOmegaSet Z (oz ω) := by
  refine ⟨limZ isSuccLimit_omega0,?_⟩
  intro m hm
  obtain ⟨a,ha,rfl⟩ := mem_toZFSet_iff.mp (show m ∈ oz ω from hm)
  obtain ⟨n,rfl⟩ := lt_omega0.mp ha
  rintro ⟨x,hx⟩
  cases n with
  | zero => exact (ZFSet.notMem_empty x (by simpa only [Nat.cast_zero,toZFSet_zero] using (omem _ _).mp hx)).elim
  | succ n => exact ⟨oz n,oz_ord _,o_succ _⟩

lemma sumZ {a : O} (ha : IsSuccLimit a) : IsOrdinalSum Z (oz a) (oz 0) (oz a) := by
  refine ⟨oz_ord _,oz_ord _,oz_ord _,.inl (toZFSet_mem_toZFSet_iff.mpr
    (omega0_pos.trans_le (omega0_le_of_isSuccLimit ha))),oz a,
    graph (oz a) Subtype.val, ?_,isbij _ _ (Equiv.refl _),?_⟩
  · intro d
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    obtain ⟨b,_,rfl⟩ := mem_toZFSet_iff.mp (show d ∈ oz a from h)
    rcases eq_or_lt_of_le (bot_le : 0 ≤ b) with hb|hb
    · exact .inr (congrArg oz hb)
    · exact .inl (toZFSet_mem_toZFSet_iff.mpr hb)
  · intro x y u v _ _ hx hy
    obtain ⟨i,rfl,rfl⟩ := (has _ _ _ _).mp hx
    obtain ⟨j,rfl,rfl⟩ := (has _ _ _ _).mp hy
    rfl

lemma countZ {a : O} (ha : IsSuccLimit a) (hc : a.card ≤ Cardinal.aleph0) :
    IsCountableLimitOrdinal Z (oz a) := by
  have he : (oz ω).card = (oz a).card := by
    unfold oz
    rw [card_toZFSet,card_toZFSet,card_omega0]
    exact le_antisymm (card_omega0 ▸ card_le_card (omega0_le_of_isSuccLimit ha)) hc
  obtain ⟨e⟩ := Cardinal.eq.mp (show Cardinal.mk ↥(oz ω) = Cardinal.mk ↥(oz a) by
    rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,he])
  exact ⟨limZ ha,oz ω,_,omegaZ,isbij _ _ e⟩

lemma stageZ (a : O) : IsVonNeumannStage Z (oz a) (V a) := by
  let d := oz (succ a)
  let f := fun i : d => V i.val.rank
  let g := graph d f
  have hp (x : Z) (hx : x ∈ d) : HasOrderedPair Z g x (V x.rank) :=
    (has _ _ _ _).mpr ⟨⟨x,hx⟩,rfl,rfl⟩
  have hv (x w : Z) (h : HasOrderedPair Z g x w) : w = V x.rank := by
    obtain ⟨i,rfl,rfl⟩ := (has _ _ _ _).mp h
    rfl
  refine ⟨oz_ord _,d,g,o_succ a,isfn _ _,?_,?_⟩
  · simpa only [oz, rank_toZFSet] using hp (oz a) (toZFSet_mem_toZFSet_iff.mpr (lt_succ a))
  intro x w hx hw
  rw [hv x w hw]
  obtain ⟨b,hb,rfl⟩ := mem_toZFSet_iff.mp (show x ∈ (succ a).toZFSet from hx)
  rw [rank_toZFSet]
  refine ⟨?_,?_,?_⟩
  · intro he
    have he' : b = 0 := toZFSet_injective (by
      rw [toZFSet_zero]
      exact (ZFSet.eq_empty _).mpr he)
    rw [he',V,ZFSet.vonNeumann_zero]
    exact ZFSet.notMem_empty
  · intro y u hy hs hu z
    have he : b = succ y.rank := toZFSet_injective (by
      rw [toZFSet_succ,show y.rank.toZFSet = y from ord_repr y hy]
      exact succ_repr hs)
    rw [hv y u hu,he,omem,V,ZFSet.vonNeumann_succ]
    exact ZFSet.mem_powerset
  · intro hl z
    rw [omem,V,ZFSet.mem_vonNeumann]
    constructor
    · intro hz
      have hs : succ z.rank < b := (succ_le_iff.mpr hz).lt_of_ne (by
        intro he
        exact hl.2.2 ⟨oz z.rank,oz_ord _,by rw [← he]; exact o_succ _⟩)
      let c := succ z.rank
      refine ⟨oz c,V c,toZFSet_mem_toZFSet_iff.mpr hs,?_,
        ZFSet.mem_vonNeumann.mpr (lt_succ _)⟩
      simpa only [oz,rank_toZFSet] using hp (oz c) (toZFSet_mem_toZFSet_iff.mpr (hs.trans hb))
    · rintro ⟨y,u,hy,hu,hz⟩
      obtain ⟨c,hc,rfl⟩ := mem_toZFSet_iff.mp (show y ∈ b.toZFSet from hy)
      rw [hv _ _ hu,rank_toZFSet,omem,V,ZFSet.mem_vonNeumann] at hz
      exact hz.trans hc

lemma properZ {a b : O} (h : a < b) : IsProperSubsetSet Z (V a) (V b) :=
  ⟨fun _ hx => ZFSet.vonNeumann_subset_of_le h.le hx,
   V a,ZFSet.vonNeumann_mem_of_lt h,ZFSet.mem_irrefl _⟩

-- Finite trees describe the elements generated by a countable collection of operations.
inductive Code (A : Type*) where
  | nil
  | app (a : A) (args rest : Code A)
  deriving Countable

def decode {F : Set Op} : Code F → List G
  | .nil => []
  | .app f a b => f.val (decode a) :: decode b

lemma Big.exists {P : Hull → Prop} (hp : Big P) : ∃ h, P h := by
  classical
  obtain ⟨F,hF,H⟩ := hp
  let c : Op := fun l => gc (l.headD (mk fun _ => ∅))
  let T := insert c F
  haveI : Countable T := (hF.insert _).to_subtype
  let S := {x : G // ∃ f : T, ∃ a : Code T, f.val (decode a) = x}
  haveI : Countable S := by
    apply Function.Surjective.countable
      (f := fun p : T × Code T => (⟨p.1.val (decode p.2),p.1,p.2,rfl⟩ : S))
    rintro ⟨x,f,a,rfl⟩
    exact ⟨(f,a),rfl⟩
  let M := Shrink.{0} S
  let e : M ≃ S := (equivShrink.{0} S).symm
  let g := fun x => (e x).val
  have enc (l : List M) : ∃ a : Code T, decode a = l.map g := by
    induction l with
    | nil => exact ⟨.nil,rfl⟩
    | cons x l ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨f,a,ha⟩ := (e x).property
      exact ⟨.app f a b, by rw [decode,hb,ha]; rfl⟩
  have cl (f : Op) (hf : f ∈ T) (l : List M) : ∃ b, g b = f (l.map g) := by
    obtain ⟨a,ha⟩ := enc l
    let x : S := ⟨_,⟨f,hf⟩,a,rfl⟩
    exact ⟨e.symm x,by unfold g; rw [e.apply_symm_apply]; exact congrArg f ha⟩
  have cc (x : M) : ∃ y, g y = gc (g x) := cl c (Set.mem_insert _ _) [x]
  choose d hd using cc
  let h : Hull := ⟨M,Countable.of_equiv S e.symm,⟨(cl c (Set.mem_insert _ _) []).choose⟩,
    g, Subtype.val_injective.comp e.injective,d,hd⟩
  exact ⟨h,H h fun f hf => cl f (Set.mem_insert_of_mem _ hf)⟩

-- Tests record atomic diagrams including the graph of choice, and allow existential
-- extensions. Equality of all tests gives a back-and-forth system in a rich hull.
inductive Test where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | choice (i j : ℕ)
  | neg (t : Test)
  | both (s t : Test)
  | ex (t : Test)
  | top
  deriving Countable

def atZ (l : List Z) (i : ℕ) := l[i]?.getD ∅
def run : Test → List Z → Prop
  | .eq i j, l => atZ l i = atZ l j
  | .mem i j, l => atZ l i ∈ atZ l j
  | .choice i j, l => pick (atZ l i) = atZ l j
  | .neg t, l => ¬ run t l
  | .both s t, l => run s l ∧ run t l
  | .ex t, l => ∃ x, run t (x :: l)
  | .top, _ => True

def vals (l : List G) (i : ℕ) := l.map fun x => r x i
def Same (l m : List G) := ∀ t, ∀ᶠ i in U, run t (vals l i) ↔ run t (vals m i)
lemma Same.symm {l m} (h : Same l m) : Same m l :=
  fun t => (h t).mono fun _ ht => ht.symm

instance : Nonempty Test := ⟨.top⟩
def tests := (exists_surjective_nat Test).choose

lemma agree (l : List Z) (n : ℕ) : ∃ t : Test, ∀ m, run t m ↔ ∀ k < n, run (tests k) l ↔ run (tests k) m := by
  induction n with
  | zero => exact ⟨.top,fun _ => ⟨fun _ _ hk => (Nat.not_lt_zero _ hk).elim,fun _ => trivial⟩⟩
  | succ n ih =>
    obtain ⟨t,H⟩ := ih
    have h1 : ∃ s, ∀ m, run s m ↔ (run (tests n) l ↔ run (tests n) m) := by
      by_cases h : run (tests n) l
      · exact ⟨tests n,fun m => by simp [h]⟩
      · exact ⟨.neg (tests n),fun m => by simp [run,h]⟩
    obtain ⟨s,hs⟩ := h1
    exact ⟨.both t s,fun m => by rw [run,H,hs, Nat.forall_lt_succ_right]⟩

lemma diag {P : ℕ → ℕ → Z → Prop}
    (H : ∀ n, ∀ᶠ i in U, ∃ x, ∀ k < n, P i k x) :
    ∃ y : G, ∀ k, ∀ᶠ i in U, P i k (r y i) := by
  classical
  let Q := fun i n => ∃ x, ∀ k < n, P i k x
  let d := fun i => Nat.findGreatest (Q i) i
  have hd (i : ℕ) : Q i (d i) := Nat.findGreatest_spec (Nat.zero_le i)
    ⟨∅,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  choose f hf using hd
  refine ⟨mk f,fun k => ?_⟩
  filter_upwards [rm f,H (k+1),(eventually_ge_atTop (k+1)).filter_mono (Ultrafilter.of_le atTop)]
    with i he h1 h2
  rw [he]
  exact hf i k (Nat.le_findGreatest h2 (show Q i (k+1) from h1))

lemma extend {l m : List G} (h : Same l m) (x : G) : ∃ y, Same (x::l) (y::m) := by
  have H (n : ℕ) : ∀ᶠ i in U, ∃ y : Z, ∀ k < n,
      run (tests k) (vals (x::l) i) ↔ run (tests k) (y :: vals m i) := by
    letI := Fintype.ofFinite (Fin n)
    let pat (i : ℕ) : Fin n → Prop := fun k => run (tests k) (vals (x::l) i)
    have hpat : ∀ᶠ i in U, ∀ k : Fin n, (pat i k ↔ ∀ᶠ j in U, pat j k) := by
      apply eventually_all.mpr
      intro k
      by_cases hk : ∀ᶠ j in U, pat j k
      · exact hk.mono fun i hi => iff_of_true hi hk
      · exact (Ultrafilter.eventually_not.mpr hk).mono fun i hi => iff_of_false hi hk
    obtain ⟨j,hj⟩ := hpat.exists
    obtain ⟨t,Ht⟩ := agree (vals (x::l) j) n
    filter_upwards [hpat,h (.ex t)] with i hi he
    have eq (k : ℕ) (hk : k < n) := (hj ⟨k,hk⟩).trans (hi ⟨k,hk⟩).symm
    obtain ⟨y,hy⟩ := he.mp (show ∃ z, run t (z :: vals l i) from
      ⟨r x i,(Ht _).mpr eq⟩)
    exact ⟨y,fun k hk => (eq k hk).symm.trans ((Ht _).mp hy k hk)⟩
  obtain ⟨y,hy⟩ := diag H
  refine ⟨y,fun t => ?_⟩
  obtain ⟨k,rfl⟩ := (exists_surjective_nat Test).choose_spec t
  exact hy k

def liftList (h : Hull) (l : List h.M) := l.map h.g
def Rich (h : Hull) := ∀ (x : h.M) (l m : List h.M),
    Same (liftList h l) (liftList h m) →
    ∃ y : h.M, Same (liftList h (x::l)) (liftList h (y::m))

lemma rich : Big Rich := by
  classical
  let f := fun x l m => Classical.epsilon (fun y => Same (x::l) (y::m))
  let op (n : ℕ) : Op := fun l => f (l.headD (mk fun _ => ∅)) (l.tail.take n) (l.tail.drop n)
  have H : Big fun h => ∀ n, Closed h (op n) := big_all fun n => big_op _
  apply H.mono
  intro h hh x l m hsm
  obtain ⟨y,hy⟩ := hh (l.map h.g).length (x::(l ++ m))
  change h.g y = f (h.g x) _ _ at hy
  rw [List.map_cons,List.tail_cons,List.map_append,List.take_left,List.drop_left] at hy
  refine ⟨y,?_⟩
  simp only [liftList,List.map_cons,hy]
  exact Classical.epsilon_spec (extend hsm (h.g x))

def GoodPairs (h : Hull) (l : List (h.M × h.M)) :=
  Same (liftList h (l.map Prod.fst)) (liftList h (l.map Prod.snd))

def Step (h : Hull) := {l : List (h.M × h.M) // GoodPairs h l}
instance (h : Hull) : Preorder (Step h) where
  le p q := ∀ a ∈ p.val, a ∈ q.val
  le_refl _ _ h := h
  le_trans _ _ _ h k a ha := k a (h a ha)

open Order
variable {h : Hull}
lemma pairInfo (p : Step h) {x y z w : h.M}
    (hx : (x,y) ∈ p.val) (hz : (z,w) ∈ p.val) :
    (x = z ↔ y = w) ∧ (IsMem h.M x z ↔ IsMem h.M y w) ∧
    (h.c x = z ↔ h.c y = w) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hz
  have eq := p.property (.eq j k)
  have mem := p.property (.mem j k)
  have cho := p.property (.choice j k)
  simp only [run,atZ,vals,liftList,List.getElem?_map,hj,hk,Option.map_some,
    Option.getD_some] at eq mem cho
  have hc (a b : h.M) : h.c a = b ↔ ∀ᶠ i in U, pick (r (h.g a) i) = r (h.g b) i := by
    rw [← h.inj.eq_iff,h.hc,geq]
    apply eventually_congr
    filter_upwards [rm (fun i => pick (r (h.g a) i))] with i he
    exact iff_of_eq (congrArg (· = r (h.g b) i) he)
  refine ⟨?_,eventually_congr mem,?_⟩
  · rw [← h.inj.eq_iff,← h.inj.eq_iff (a := y),geq,geq]
    exact eventually_congr eq
  · rw [hc,hc]
    exact eventually_congr cho

lemma auto (hr : Rich h) {a b : h.M} (hab : Same [h.g a] [h.g b]) :
    ∃ j : h.M ≃[L] h.M, j a = b := by
  let start : Step h := ⟨[(a,b)],hab⟩
  letI := h.ct
  letI := Encodable.ofCountable h.M
  have co (u : h.M ⊕ h.M) : IsCofinal {p : Step h |
      Sum.elim (fun x => ∃ y, (x,y) ∈ p.val) (fun y => ∃ x, (x,y) ∈ p.val) u} := by
    intro p
    cases u with
    | inl x =>
      obtain ⟨y,hy⟩ := hr x _ _ p.property
      exact ⟨⟨(x,y)::p.val,hy⟩,⟨y,List.mem_cons_self⟩,fun _ h0 => List.mem_cons_of_mem _ h0⟩
    | inr y =>
      obtain ⟨x,hx⟩ := hr y _ _ (Same.symm p.property)
      exact ⟨⟨(x,y)::p.val,hx.symm⟩,⟨x,List.mem_cons_self⟩,fun _ h0 => List.mem_cons_of_mem _ h0⟩
  let D := fun u => (⟨_,co u⟩ : Cofinal (Step h))
  let J := idealOfCofinals start D
  let R := fun x y => ∃ p ∈ J, (x,y) ∈ p.val
  have allL (x) : ∃ y, R x y := by
    obtain ⟨p,hp,hj⟩ := cofinal_meets_idealOfCofinals start D (.inl x)
    obtain ⟨y,hy⟩ := hp
    exact ⟨y,p,hj,hy⟩
  have allR (y) : ∃ x, R x y := by
    obtain ⟨p,hp,hj⟩ := cofinal_meets_idealOfCofinals start D (.inr y)
    obtain ⟨x,hx⟩ := hp
    exact ⟨x,p,hj,hx⟩
  have info {x y z w} (hx : R x y) (hz : R z w) :
      (x = z ↔ y = w) ∧ (IsMem h.M x z ↔ IsMem h.M y w) ∧
      (h.c x = z ↔ h.c y = w) := by
    obtain ⟨p,hp,hu⟩ := hx
    obtain ⟨q,hq,hv⟩ := hz
    obtain ⟨s,_,h1,h2⟩ := J.directed p hp q hq
    exact pairInfo s (h1 _ hu) (h2 _ hv)
  choose f hf using allL
  choose g hg using allR
  let e : h.M ≃ h.M := ⟨f,g,fun x => (info (hg (f x)) (hf x)).1.mpr rfl,
    fun y => (info (hf (g y)) (hg y)).1.mp rfl⟩
  refine ⟨⟨e,?_,?_⟩,(info (hf a) (show R a b from
    ⟨start,mem_idealOfCofinals start D,List.mem_cons_self⟩)).1.mp rfl⟩
  · intro n t v
    change ChoiceSymbol n at t
    cases t
    exact ((info (hf (v 0)) (hf (h.c (v 0)))).2.2.mp rfl).symm
  · intro n t v
    change MembershipSymbol n at t
    cases t
    exact (info (hf (v 0)) (hf (v 1))).2.1.symm

-- Reflect any countable family of predicates cofinally below a single countable limit.
lemma recurrent {ι : Type} [Countable ι] [Nonempty ι] (P : ι → O → Prop) :
    ∃ a : O, IsSuccLimit a ∧ a.card ≤ Cardinal.aleph0 ∧
      ∀ t, P t a → ∀ b < a, ∃ c, b < c ∧ c < a ∧ P t c := by
  let D := {x : O // x < ω₁}
  have lim : IsSuccLimit (ω₁ : O) := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)
  have ex (x : D) (t : ι) : ∃ y : D, x.val < y.val ∧
      ((∃ z : D, x.val < z.val ∧ P t z.val) → P t y.val) := by
    by_cases h : ∃ z : D, x.val < z.val ∧ P t z.val
    · obtain ⟨z,hz,hp⟩ := h
      exact ⟨z,hz,fun _ => hp⟩
    · exact ⟨⟨succ x.val,lim.succ_lt x.property⟩,lt_succ _,fun e => (h e).elim⟩
  choose f hf using ex
  let nextD (x : D) : D := ⟨⨆ t, (f x t).val, iSup_lt_omega_one fun t => (f x t).property⟩
  let s : ℕ → D := Nat.rec ⟨0,omega_pos 1⟩ (fun _ x => nextD x)
  let a : O := ⨆ n, (s n).val
  have bound (n : ℕ) (t : ι) : (f (s n) t).val ≤ (s (n+1)).val :=
    Ordinal.le_iSup (fun i => (f (s n) i).val) t
  have below (n : ℕ) : (s n).val < a := by
    obtain ⟨t⟩ := ‹Nonempty ι›
    exact ((hf (s n) t).1.trans_le (bound n t)).trans_le
      (Ordinal.le_iSup (fun j => (s j).val) (n+1))
  have ha : a < ω₁ := iSup_lt_omega_one fun n => (s n).property
  refine ⟨a,?_,?_,?_⟩
  · rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
    refine ⟨(show 0 < a from below 0).ne',fun b hb => ?_⟩
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hb
    exact (succ_le_of_lt hn).trans_lt (below n)
  · rwa [Cardinal.card_le_iff, Cardinal.succ_aleph0, Cardinal.ord_aleph]
  · intro t ht b hb
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hb
    exact ⟨_,hn.trans (hf (s n) t).1,(bound n t).trans_lt (below (n+1)),
      (hf (s n) t).2 ⟨⟨a,ha⟩,below n,ht⟩⟩


def RecursAt (a : O) := ∀ t, run t [oz a] →
  ∀ b < a, ∃ c, b < c ∧ c < a ∧ run t [oz c]

-- A matching point can simultaneously dominate two ranks whenever they are below a.
lemma matchBelow {a : O} (ha : IsSuccLimit a) (hr : RecursAt a) (x y : G) :
    ∃ b : ℕ → O, (∀ i, b i < a) ∧
      (∀ i, (r x i).rank < a → (r x i).rank < b i) ∧
      (∀ i, (r y i).rank < a → (r y i).rank < b i) ∧
      Same [mk (fun _ => oz a)] [mk (fun i => oz (b i))] := by
  classical
  let cut (z : Z) := if z.rank < a then z.rank else 0
  have hc (z : Z) : cut z < a := by
    unfold cut
    split
    · assumption
    · exact (Ordinal.isSuccLimit_iff.mp ha).1.bot_lt
  have ex (i : ℕ) : ∃ c : O, max (cut (r x i)) (cut (r y i)) < c ∧ c < a ∧
      ∀ k < i, run (tests k) [oz a] ↔ run (tests k) [oz c] := by
    obtain ⟨t,ht⟩ := agree [oz a] i
    obtain ⟨c,hc',hca,hct⟩ := hr t ((ht _).mpr fun _ _ => Iff.rfl) _
      (max_lt (hc (r x i)) (hc (r y i)))
    exact ⟨c,hc',hca,(ht _).mp hct⟩
  choose b hb using ex
  refine ⟨b,fun i => (hb i).2.1,?_,?_,?_⟩
  · intro i hi
    simpa [cut,hi] using (max_lt_iff.mp (hb i).1).1
  · intro i hi
    simpa [cut,hi] using (max_lt_iff.mp (hb i).1).2
  · intro t
    obtain ⟨k,rfl⟩ := (exists_surjective_nat Test).choose_spec t
    filter_upwards [rm (fun _ => oz a), rm (fun i => oz (b i)),
      (eventually_gt_atTop k).filter_mono (Ultrafilter.of_le atTop)] with i h1 h2 hi
    simp only [vals,List.map_cons,List.map_nil,h1,h2]
    exact (hb i).2.2 k hi


def Rep (h : Hull) (x : h.M) (f : ℕ → Z) := h.g x = mk f

lemma Rep.ev {x : h.M} {f : ℕ → Z} (hx : Rep h x f) :
    ∀ᶠ i in U, r (h.g x) i = f i := by
  rw [show h.g x = mk f from hx]
  exact rm f

lemma big_const (f : ℕ → Z) : Big fun h => ∃ x, Rep h x f :=
  (big_op (fun _ => mk f)).mono fun _ cl => cl []

lemma big₂ (f : G → G → ℕ → Z) :
    Big fun h => ∀ x y : h.M, ∃ z, Rep h z (f (h.g x) (h.g y)) := by
  apply (big_fin (I := Bool) (fun v => mk (f (v false) (v true)))).mono
  intro h hh x y
  exact hh (fun i => if i then y else x)

structure Point (h : Hull) (a : O) where
  b : ℕ → O
  lt : ∀ i, b i < a
  u : h.M
  v : h.M
  s : h.M
  w : h.M
  hu : Rep h u (fun i => oz (b i))
  hv : Rep h v (fun i => V (b i))
  hs : Rep h s (fun i => oz (succ (b i)))
  hw : Rep h w (fun i => V (succ (b i)))
  same : Same [mk (fun _ => oz a)] [h.g u]

def High {a : O} (p : Point h a) (x : h.M) :=
  ∀ i, (r (h.g x) i).rank < a → (r (h.g x) i).rank < p.b i

lemma points {a : O} (ha : IsSuccLimit a) (hr : RecursAt a) :
    Big fun h => ∀ x y : h.M, ∃ p : Point h a, High p x ∧ High p y := by
  choose b hb hx hy he using matchBelow ha hr
  have u := big₂ fun x y i => oz (b x y i)
  have v := big₂ fun x y i => V (b x y i)
  have s := big₂ fun x y i => oz (succ (b x y i))
  have w := big₂ fun x y i => V (succ (b x y i))
  apply (u.and (v.and (s.and w))).mono
  rintro h ⟨hu,hv,hs,hw⟩ x y
  obtain ⟨u',hu'⟩ := hu x y
  obtain ⟨v',hv'⟩ := hv x y
  obtain ⟨s',hs'⟩ := hs x y
  obtain ⟨w',hw'⟩ := hw x y
  have same := he (h.g x) (h.g y)
  unfold Rep at hu'
  refine ⟨⟨_,hb (h.g x) (h.g y),u',v',s',w',hu',hv',hs',hw',?_⟩,
    hx (h.g x) (h.g y),hy (h.g x) (h.g y)⟩
  rw [hu']
  exact same


lemma memStage {x v : h.M} {b : ℕ → O} (hv : Rep h v (fun i => V (b i))) :
    IsMem h.M x v ↔ ∀ᶠ i in U, (r (h.g x) i).rank < b i := by
  change gm (h.g x) (h.g v) ↔ _
  apply eventually_congr
  filter_upwards [hv.ev] with i hi
  rw [hi]
  exact ZFSet.mem_vonNeumann

-- Each new image overtakes its predecessor and covers the next element of the hull.
lemma sequenceOfPoints {a : O} {v : h.M} (hv : Rep h v (fun _ => V a))
    (more : ∀ x y : h.M, ∃ p : Point h a, High p x ∧ High p y) :
    ∃ p : ℕ → Point h a,
      (∀ n, ∀ᶠ i in U, (p n).b i < (p (n+1)).b i) ∧
      (∀ x, IsMem h.M x v ↔ ∃ n, IsMem h.M x (p n).w) := by
  letI := h.ct
  letI := h.ne
  obtain ⟨e,he⟩ := exists_surjective_nat h.M
  choose f hf hg using more
  let p : ℕ → Point h a := Nat.rec (f (e 0) (e 0)) (fun n q => f (e (n+1)) q.u)
  have inc (n : ℕ) : High (p (n+1)) (p n).u := hg _ _
  have cover (n : ℕ) : High (p n) (e n) := by
    cases n
    · exact hf _ _
    · exact hf _ _
  refine ⟨p,?_,?_⟩
  · intro n
    filter_upwards [(p n).hu.ev] with i hi
    have hi' := inc n i
    rw [hi, oz, rank_toZFSet] at hi'
    exact hi' ((p n).lt i)
  · intro x
    rw [memStage (b := fun _ => a) hv]
    constructor
    · intro hx
      obtain ⟨n,rfl⟩ := he x
      refine ⟨n,(memStage (b := fun i => succ ((p n).b i)) (p n).hw).mpr ?_⟩
      exact hx.mono fun i hi => (cover n i hi).trans (lt_succ _)
    · rintro ⟨n,hn⟩
      have H := (memStage (b := fun i => succ ((p n).b i)) (p n).hw).mp hn
      exact H.mono fun i hi => hi.trans_le (succ_le_of_lt ((p n).lt i))


-- Transfer binary predicates on given representatives, without exposing the choice of r.
def Push (h : Hull) (P : h.M → h.M → Prop) (Q : Z → Z → Prop) :=
  ∀ {x y : h.M} {f g : ℕ → Z}, Rep h x f → Rep h y g →
    (∀ᶠ i in U, Q (f i) (g i)) → P x y

lemma push₂ (A : (h : Hull) → h.M → h.M → Prop) (B : Z → Z → Prop)
    (T : Tr (I := Fin 2) (fun h v => A h (v 0) (v 1)) (fun v => B (v 0) (v 1))) :
    Big fun h => Push h (A h) B := by
  apply Big.mono T
  intro h H x y f g hx hy hfg
  apply (H ![x,y]).mpr
  change ∀ᶠ i in U, B (r (h.g x) i) (r (h.g y) i)
  filter_upwards [hx.ev,hy.ev,hfg] with i hi hj ht
  rwa [hi,hj]

def Base (M : Type*) [L.Structure M] (x y : M) :=
  IsLimitOrdinal M x ∧ IsVonNeumannOrdinal M y ∧
    IsCountableLimitOrdinal M x ∧ IsOrdinalSum M x y x

lemma pushBase : Big fun h => Push h (Base h.M) (Base Z) := by
  apply push₂ (fun h => Base h.M)
  unfold Base
  exact Tr.conj (Tr.tIsLimitOrdinal 0) (Tr.conj (Tr.tIsVonNeumannOrdinal 1)
    (Tr.conj (Tr.tIsCountableLimitOrdinal 0) (Tr.tIsOrdinalSum 0 1 0)))

lemma pushStage : Big fun h => Push h (IsVonNeumannStage h.M) (IsVonNeumannStage Z) :=
  push₂ (fun h => IsVonNeumannStage h.M) _ (Tr.tIsVonNeumannStage 0 1)

lemma pushSucc : Big fun h => Push h (IsSuccessorSet h.M) (IsSuccessorSet Z) :=
  push₂ (fun h => IsSuccessorSet h.M) _ (Tr.tIsSuccessorSet 0 1)

lemma pushProper : Big fun h => Push h (IsProperSubsetSet h.M) (IsProperSubsetSet Z) :=
  push₂ (fun h => IsProperSubsetSet h.M) _ (Tr.tIsProperSubsetSet 0 1)


end Council

open Council Order Ordinal

-- Use the constant germ of the recurrent limit as both alpha and gamma, with beta zero.
theorem OMA.solution : type_of% @OMA.S_mo_386467.main := by
  obtain ⟨a,ha,hc,hr⟩ := recurrent (fun t x => run t [oz x])
  obtain ⟨h,hzf,hRich,hBase,hStage,hSucc,hProper,⟨α,hα⟩,⟨β,hβ⟩,⟨v,hv⟩,more⟩ :=
    (zf.and (rich.and (pushBase.and (pushStage.and (pushSucc.and (pushProper.and
      ((big_const (fun _ => oz a)).and ((big_const (fun _ => oz 0)).and
        ((big_const (fun _ => V a)).and (points ha hr)))))))))).exists
  obtain ⟨p,grow,cover⟩ := sequenceOfPoints hv more
  have move (n : ℕ) : ∃ j : h.M ≃[L] h.M, j α = (p n).u := by
    apply auto hRich
    rw [show h.g α = _ from hα]
    exact (p n).same
  choose j hj using move
  obtain ⟨lim,ord,cnt,sum⟩ := hBase hα hβ (Eventually.of_forall fun _ =>
    ⟨limZ ha, oz_ord 0, countZ ha hc, sumZ ha⟩)
  refine ⟨h.M,h.ne,inferInstance,hzf,j,α,β,α,v,(fun n => (p n).v),(fun n => (p n).w),
    lim,ord,cnt,sum,hStage hα hv (Eventually.of_forall fun _ => stageZ a),?_,cover⟩
  intro n
  rw [hj n]
  refine ⟨?_,hStage (p n).hu (p n).hv (Eventually.of_forall fun i => stageZ _),
    hProper (p n).hv hv (Eventually.of_forall fun i => properZ ((p n).lt i)),
    ⟨(p n).s,hSucc (p n).hs (p n).hu (Eventually.of_forall fun i => o_succ _),
      hStage (p n).hs (p n).hw (Eventually.of_forall fun i => stageZ _)⟩,
    hProper (p n).hw (p (n+1)).hw ((grow n).mono fun i hi => properZ (succ_lt_succ hi))⟩
  change gm (h.g (p n).u) (h.g α)
  filter_upwards [(p n).hu.ev,hα.ev] with i hi ha'
  rw [hi,ha']
  exact toZFSet_mem_toZFSet_iff.mpr ((p n).lt i)


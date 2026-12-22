import OMAStatements.S_mo_466770
import Mathlib

-- Problem: mo-466770
-- Upstream: https://mathoverflow.net/questions/466770
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_466770
namespace OMA.Aux_mo_466770
variable {X : Type} {B : BoolAlgSet X}

lemma cut (hc : IsCompactAlg B) {D : X → Prop} (hd : B.mem D)
    {F : (X → Prop) → Prop} (hf : ∀ A, F A → B.mem A)
    (bad : ¬ ∃ x, D x ∧ ∀ A, F A → A x) :
    ∃ l : List (X → Prop), (∀ A ∈ l, F A) ∧
      ∀ x, D x → ¬ ∀ A ∈ l, A x := by
  by_contra! h
  apply bad
  obtain ⟨x,hx⟩ := hc (fun A => A = D ∨ F A)
    (by rintro A (rfl|ha) <;> [exact hd; exact hf A ha]) (by
      classical
      intro l hl
      obtain ⟨x,dx,hx⟩ := h (l.filter (fun A => decide (F A)))
        (by simp)
      refine ⟨x, fun A ha => ?_⟩
      rcases hl A ha with rfl|fa
      · exact dx
      · exact hx A (by simp [ha,fa]))
  exact ⟨x,hx D (.inl rfl), fun A ha => hx A (.inr ha)⟩

lemma meet (l : List (X → Prop)) (hl : ∀ A ∈ l, B.mem A) :
    B.mem (fun x => ∀ A ∈ l, A x) := by
  induction l with
  | nil => simpa using B.mem_compl _ B.mem_false
  | cons a l ih =>
    simpa using B.mem_inter _ _ (hl a (by simp)) (ih (fun A ha => hl A (by simp [ha])))

lemma maximal (hc : IsCompactAlg B) (hs : SeparatesPoints B) : IsMaximalCompact B := by
  refine ⟨hc, ?_⟩
  rintro C ⟨leB,D,hd,hn⟩ cc
  let F := fun A : X → Prop => B.mem A ∧ ∀ y, D y → A y
  have cover : ∀ x, (∀ A, F A → A x) → D x := by
    intro x hx
    by_contra nx
    obtain ⟨l,hl,no⟩ := cut cc hd (F := fun A => B.mem A ∧ A x)
      (fun A ha => leB A ha.1) (by
        rintro ⟨y,dy,hy⟩
        have eq := hs x y (fun A ha => ⟨fun ax => hy A ⟨ha,ax⟩, fun ay => by
          by_contra ax
          exact hy _ ⟨B.mem_compl _ ha,ax⟩ ay⟩)
        exact nx (eq.symm ▸ dy))
    exact hx _ ⟨B.mem_compl _ (meet l (fun A ha => (hl A ha).1)),no⟩
      (fun A ha => (hl A ha).2)
  obtain ⟨l,hl,no⟩ := cut cc (C.mem_compl _ hd) (F := F)
    (fun A ha => leB A ha.1) (by rintro ⟨x,nx,hx⟩; exact nx (cover x hx))
  have eq : D = fun x => ∀ A ∈ l, A x := by
    funext x
    exact propext ⟨fun dx A ha => (hl A ha).2 x dx, fun hx => by
      by_contra nx
      exact no x nx hx⟩
  apply hn
  rw [eq]
  exact meet l (fun A ha => (hl A ha).1)

lemma extend (hc : IsCompactAlg B) (hs : ¬ SeparatesPoints B) :
    ∃ C, AlgLt B C ∧ IsCompactAlg C := by
  classical
  unfold SeparatesPoints at hs
  push Not at hs
  obtain ⟨x,y,same,ne⟩ := hs
  let r := fun z : X => if z = x then y else z
  let C : BoolAlgSet X :=
    { mem := fun A => B.mem (fun z => A (r z))
      mem_false := B.mem_false
      mem_compl := fun _ h => B.mem_compl _ h
      mem_inter := fun _ _ h k => B.mem_inter _ _ h k }
  refine ⟨C, ⟨?_,fun z => x = z,?_,fun h => ne ((same _ h).mp rfl)⟩,?_⟩
  · intro A ha
    change B.mem (fun z => A (r z))
    convert ha using 1
    funext z
    by_cases hz : z = x
    · subst z
      simp [r, same A ha]
    · simp [r,hz]
  · change B.mem (fun z => x = r z)
    convert B.mem_false using 1
    funext z
    by_cases h : z = x
    · simp [r,h,ne]
    · simp [r,h,Ne.symm h]
  intro F hf fip
  by_cases all : ∀ A, F A → A x
  · exact ⟨x,all⟩
  push Not at all
  obtain ⟨D,fd,nd⟩ := all
  let G := fun P : X → Prop => ∃ A, F A ∧ P = fun z => A (r z)
  obtain ⟨z,hz⟩ := hc G (by rintro _ ⟨A,fa,rfl⟩; exact hf A fa) (by
    intro l hl
    have lift : ∃ t : List (X → Prop), (∀ A ∈ t, F A) ∧
        ∀ z, (∀ A ∈ t, A (r z)) → ∀ P ∈ l, P z := by
      induction l with
      | nil => exact ⟨[],by simp⟩
      | cons p l ih =>
        obtain ⟨a,fa,rfl⟩ := hl p (by simp)
        obtain ⟨t,ht,kt⟩ := ih (fun P hp => hl P (by simp [hp]))
        refine ⟨a::t, by rw [List.forall_mem_cons]; exact ⟨fa,ht⟩, ?_⟩
        simp only [List.forall_mem_cons]
        exact fun z h => ⟨h.1,kt z h.2⟩
    obtain ⟨t,ht,kt⟩ := lift
    obtain ⟨w,hw⟩ := fip (D::t) (by rw [List.forall_mem_cons]; exact ⟨fd,ht⟩)
    have nw : w ≠ x := fun e => nd (e ▸ hw D (by simp))
    exact ⟨w,kt w (fun A ha => by simpa [r,nw] using hw A (by simp [ha]))⟩)
  exact ⟨r z,fun A fa => hz _ ⟨A,fa,rfl⟩⟩

lemma indexed {S : Type} (no : ¬ ∃ f : X → S → Prop, IsInj f)
    (hi : IsIndexedBy B S) (hc : IsCompactAlg B) : ∃ C, AlgLt B C ∧ IsCompactAlg C := by
  apply extend hc
  intro hs
  obtain ⟨sat,h⟩ := hi
  apply no
  refine ⟨fun x s => sat s x,fun x y e => hs x y ?_⟩
  intro A ha
  obtain ⟨s,rfl⟩ := h A ha
  exact Iff.of_eq (congrFun e s)

lemma upward (L : RegularLogic) (hc : IsCompactLogic L) (τ : RegVocab)
    (φ : L.Sent τ) (M : RegStruct τ) (i : Nat → M.Carrier)
    (hm : L.Sat M φ) (hi : IsInj i) (α : Type) :
    ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g := by
  classical
  let σ : RegVocab := ⟨τ.Rel,τ.arity,τ.Const ⊕ α⟩
  let e : VocabEmb τ σ :=
    ⟨id,fun _ _ h => h,fun _ => rfl,Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  let d := fun a b : α => L.neg (L.eqConst (τ := σ) (.inr a) (.inr b))
  let T := fun p : L.Sent σ => p = L.rename e φ ∨ ∃ a b, a ≠ b ∧ p = d a b
  let E := fun f : α → M.Carrier =>
    (⟨M.Carrier,M.nonempty,M.relInterp,Sum.elim M.constInterp f⟩ : RegStruct σ)
  obtain ⟨N,hn⟩ := hc σ T (by
    intro l hl
    have support : ∃ s : Finset α, ∀ f : α → M.Carrier,
        Set.InjOn f (↑s) → ∀ p ∈ l, L.Sat (E f) p := by
      induction l with
      | nil => exact ⟨∅,by simp⟩
      | cons p l ih =>
        obtain ⟨s,hs⟩ := ih (fun q hq => hl q (by simp [hq]))
        rcases hl p (by simp) with rfl|⟨a,b,ne,rfl⟩
        · refine ⟨s,fun f hf => ?_⟩
          rw [List.forall_mem_cons]
          exact ⟨(L.reduct_sat e (E f) φ).mpr hm,hs f hf⟩
        · refine ⟨insert a (insert b s),fun f hf => ?_⟩
          rw [List.forall_mem_cons]
          refine ⟨?_,hs f (hf.mono (by intro x hx; simp at hx ⊢; tauto))⟩
          apply (L.sat_neg _ _).mpr
          intro h
          exact ne (hf (by simp) (by simp) ((L.sat_eqConst _ _ _).mp h))
    obtain ⟨s,hs⟩ := support
    let j := Fintype.equivFin ↥s
    let f := fun a : α => if ha : a ∈ s then i (j ⟨a,ha⟩).val else i 0
    refine ⟨E f,hs f ?_⟩
    intro a ha b hb h
    change a ∈ s at ha
    change b ∈ s at hb
    simp only [f,dif_pos ha,dif_pos hb] at h
    exact congrArg Subtype.val (j.injective (Fin.ext (hi _ _ h))))
  refine ⟨reductStruct e N,fun a => N.constInterp (.inr a),
    (L.reduct_sat e N φ).mp (hn _ (.inl rfl)),?_⟩
  intro a b h
  by_contra ne
  exact (L.sat_neg _ _).mp (hn (d a b) (.inr ⟨a,b,ne,rfl⟩))
    ((L.sat_eqConst _ _ _).mpr h)

lemma finiteTest {F : (X → Prop) → Prop} (l : List X)
    (test : ∀ t : List (X → Prop), (∀ A ∈ t, F A) → ∃ x ∈ l, ∀ A ∈ t, A x) :
    ∃ x, ∀ A, F A → A x := by
  induction l with
  | nil => simpa using test [] (by simp)
  | cons x l ih =>
    by_cases h : ∀ A, F A → A x
    · exact ⟨x,h⟩
    push Not at h
    obtain ⟨D,fd,nd⟩ := h
    apply ih
    intro t ht
    obtain ⟨y,hy,ky⟩ := test (D::t) (by rw [List.forall_mem_cons]; exact ⟨fd,ht⟩)
    rw [List.forall_mem_cons] at ky
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (nd ky.1).elim
    · exact ⟨y,hy,ky.2⟩

def point : BoolAlgSet (Option Nat) where
  mem A := ∃ n : Nat, ∀ k ≥ n, A (some k) ↔ A none
  mem_false := ⟨0,fun _ _ => Iff.rfl⟩
  mem_compl := by
    rintro A ⟨n,h⟩
    exact ⟨n,fun k hk => not_congr (h k hk)⟩
  mem_inter := by
    rintro A D ⟨n,h⟩ ⟨m,g⟩
    exact ⟨max n m,fun k hk => and_congr (h k (le_of_max_le_left hk))
      (g k (le_of_max_le_right hk))⟩

lemma pointEq (A : Option Nat → Prop) : point.mem A ↔ onePointMem A := by
  constructor
  · rintro ⟨n,h⟩
    by_cases ha : A none
    · exact .inr ⟨ha,n,fun k hk => lt_of_not_ge (fun e => hk ((h k e).mpr ha))⟩
    · exact .inl ⟨ha,n,fun k hk => lt_of_not_ge (fun e => ha ((h k e).mp hk))⟩
  · rintro (⟨ha,n,h⟩|⟨ha,n,h⟩)
    · exact ⟨n,fun k hk => ⟨fun a => (not_lt_of_ge hk (h k a)).elim,fun a => (ha a).elim⟩⟩
    · exact ⟨n,fun k hk => ⟨fun _ => ha,fun _ => by
        by_contra a
        exact not_lt_of_ge hk (h k a)⟩⟩

lemma pointMax : IsMaximalCompact point := by
  apply maximal
  · intro F hf fip
    by_cases h : ∀ A, F A → A none
    · exact ⟨none,h⟩
    push Not at h
    obtain ⟨D,fd,nd⟩ := h
    obtain ⟨n,hn⟩ := hf D fd
    apply finiteTest ((List.range n).map some)
    intro t ht
    obtain ⟨x,hx⟩ := fip (D::t) (by rw [List.forall_mem_cons]; exact ⟨fd,ht⟩)
    rw [List.forall_mem_cons] at hx
    cases x with
    | none => exact (nd hx.1).elim
    | some k =>
      have lt : k < n := lt_of_not_ge (fun e => nd ((hn k e).mp hx.1))
      exact ⟨some k,List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩,hx.2⟩
  · intro x y h
    have single (n : Nat) : point.mem (fun z => z = some n) := by
      refine ⟨n+1,fun k hk => ?_⟩
      simp [show k ≠ n by omega]
    cases x with
    | some n => exact ((h _ (single n)).mp rfl).symm
    | none =>
      cases y with
      | none => rfl
      | some n => exact (h _ (single n)).mpr rfl

def stage (n : Nat) : BoolAlgSet Nat where
  mem A := ∀ k ≥ n, A k ↔ A n
  mem_false := fun _ _ => Iff.rfl
  mem_compl := fun _ h k hk => not_congr (h k hk)
  mem_inter := fun _ _ h g k hk => and_congr (h k hk) (g k hk)

lemma monoStage {n m : Nat} (h : n ≤ m) : AlgLe (stage n) (stage m) :=
  fun _ ha k hk => (ha k (h.trans hk)).trans (ha m h).symm

def total : BoolAlgSet Nat where
  mem A := ∃ n, (stage n).mem A
  mem_false := ⟨0,(stage 0).mem_false⟩
  mem_compl := by
    rintro A ⟨n,h⟩
    exact ⟨n,(stage n).mem_compl A h⟩
  mem_inter := by
    rintro A D ⟨n,h⟩ ⟨m,g⟩
    exact ⟨max n m,(stage _).mem_inter A D (monoStage (le_max_left n m) A h)
      (monoStage (le_max_right n m) D g)⟩

lemma stages (n : Nat) : IsCompactAlg (stage n) ∧ AlgLt (stage n) (stage (n+1)) := by
  refine ⟨?_,monoStage (Nat.le_succ n),fun k => n < k,?_,?_⟩
  · intro F hf fip
    apply finiteTest (List.range (n+1))
    intro t ht
    obtain ⟨x,hx⟩ := fip t ht
    by_cases h : n ≤ x
    · exact ⟨n,List.mem_range.mpr (by omega),fun A ha => (hf A (ht A ha) x h).mp (hx A ha)⟩
    · exact ⟨x,List.mem_range.mpr (by omega),hx⟩
  · intro k hk
    omega
  · intro h
    exact Nat.lt_irrefl n ((h (n+1) (by omega)).mp (by omega))

lemma failure : ¬ IsCompactAlg total := by
  intro hc
  let F := fun A : Nat → Prop => ∃ n, A = fun k => n ≤ k
  obtain ⟨x,hx⟩ := hc F (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,fun _ hk => iff_of_true hk le_rfl⟩) (by
      intro t ht
      suffices ∃ n, ∀ k ≥ n, ∀ A ∈ t, A k by
        obtain ⟨n,h⟩ := this
        exact ⟨n,h n le_rfl⟩
      induction t with
      | nil => exact ⟨0,by simp⟩
      | cons a t ih =>
        obtain ⟨m,rfl⟩ := ht a (by simp)
        obtain ⟨n,h⟩ := ih (fun A ha => ht A (by simp [ha]))
        refine ⟨max m n,fun k hk => ?_⟩
        rw [List.forall_mem_cons]
        exact ⟨le_of_max_le_left hk,h k (le_of_max_le_right hk)⟩)
  exact Nat.not_succ_le_self x (hx _ ⟨x+1,rfl⟩)

end OMA.Aux_mo_466770

open OMA.Aux_mo_466770

theorem OMA.solution : type_of% @OMA.S_mo_466770.main := by
  refine ⟨?_,?_,?_,⟨point,pointEq,pointMax⟩,stage,total,stages,fun _ => Iff.rfl,failure⟩
  · intro X B
    refine ⟨⟨fun h => ⟨h.1,?_⟩,fun h => maximal h.1 h.2⟩,extend⟩
    by_contra hs
    obtain ⟨C,lt,hc⟩ := extend h.1 hs
    exact h.2 C lt hc
  · intro S
    refine ⟨fun _ _ => indexed,?_⟩
    intro B hi hc hm
    obtain ⟨C,lt,cc⟩ := indexed (by
      rintro ⟨f,h⟩
      exact Function.cantor_injective f (fun {x y} => h x y)) hi hc
    exact hm.2 C lt cc
  · rintro L hc τ φ ⟨M,i,hm,hi⟩
    have up := upward L hc τ φ M i hm hi
    refine ⟨up,?_⟩
    rintro ⟨α,bound⟩
    obtain ⟨N,g,hn,hg⟩ := up (α → Prop)
    obtain ⟨f,hf⟩ := bound N hn
    exact Function.cantor_injective (fun a => f (g a)) (fun {_ _} h => hg _ _ (hf _ _ h))

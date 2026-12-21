import OMAStatements.S_mo_254043
import Mathlib

-- Problem: mo-254043
-- Upstream: https://mathoverflow.net/questions/254043
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_254043
namespace OMA.Aux_mo_254043

instance groupOf (G : AbGroup) : AddCommGroup G.Carrier where
  add := G.add
  neg := G.neg
  zero := G.zero
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm a _).trans (G.zero_add a)
  neg_add_cancel a := (G.add_comm _ a).trans (G.add_neg a)
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)

variable {G : AbGroup}

def sub (H : OMA.S_mo_254043.Subgroup G) : AddSubgroup G.Carrier where
  carrier := {x | H.mem x}
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  neg_mem' := H.neg_mem

lemma qe {T : Type} (v : T → G.Carrier) (H : OMA.S_mo_254043.Subgroup G) (x y : T) :
    Quot.mk (fun a b => H.mem (G.add (v a) (G.neg (v b)))) x = Quot.mk _ y ↔
      v x - v y ∈ sub H := by
  let s : Setoid T := {
    r := fun a b => v a - v b ∈ sub H
    iseqv := {
      refl := fun a => by simp
      symm := fun {a b} h => by simpa using (sub H).neg_mem h
      trans := fun {a b c} h k => by simpa using (sub H).add_mem h k } }
  exact ⟨fun h => Quotient.exact (s := s) (a := x) (b := y) h, fun h => Quot.sound h⟩

variable {S : AdelicSystem} {D E : OMA.S_mo_254043.Subgroup S.A}

lemma dq (D E : OMA.S_mo_254043.Subgroup S.A) (x y : {z // E.mem z}) :
    (Quot.mk _ x : DivQuot S D E) = Quot.mk _ y ↔ x.val - y.val ∈ sub D :=
  qe Subtype.val D x y

lemma hq (D : OMA.S_mo_254043.Subgroup S.A) (x y : S.A.Carrier) :
    (Quot.mk _ x : H1 S D) = Quot.mk _ y ↔ x - y ∈ sub (sumSubgroup S.K D) :=
  qe id _ x y

lemma hz (D : OMA.S_mo_254043.Subgroup S.A) (x : S.A.Carrier) :
    (Quot.mk _ x : H1 S D) = Quot.mk _ S.A.zero ↔
      ∃ a b, S.K.mem a ∧ D.mem b ∧ x = a + b := by
  rw [hq]
  change x - 0 ∈ sub (sumSubgroup S.K D) ↔ _
  rw [sub_zero]
  rfl

lemma first (i : ∀ x, D.mem x → E.mem x) (x : H0 S E) :
    mapH0ToQuot D E x = Quot.mk _ ⟨S.A.zero, E.zero_mem⟩ ↔
      ∃ y : H0 S D, mapH0 i y = x := by
  unfold mapH0ToQuot
  rw [dq]
  change x.val - 0 ∈ sub D ↔ _
  rw [sub_zero]
  constructor
  · exact fun h => ⟨⟨_, x.property.1, h⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property.2

lemma second (i : ∀ x, D.mem x → E.mem x) (q : DivQuot S D E) :
    connectingMap D E q = Quot.mk _ S.A.zero ↔
      ∃ x : H0 S E, mapH0ToQuot D E x = q := by
  constructor
  · induction q using Quot.ind with
    | _ x =>
      intro h
      obtain ⟨a,b,ha,hb,e⟩ := (hz D x.val).mp h
      have ha' : a ∈ sub E := by
        have h' := (sub E).sub_mem x.property (i b hb)
        rwa [e, add_sub_cancel_right] at h'
      refine ⟨⟨a, ha, ha'⟩, (dq D E _ x).mpr ?_⟩
      change a - x.val ∈ sub D
      rw [e, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact D.neg_mem hb
  · rintro ⟨x, rfl⟩
    exact (hz D x.val).mpr ⟨_, 0, x.property.1, D.zero_mem, (add_zero _).symm⟩

lemma third (i : ∀ x, D.mem x → E.mem x) (c : H1 S D) :
    mapH1 i c = Quot.mk _ S.A.zero ↔
      ∃ q : DivQuot S D E, connectingMap D E q = c := by
  constructor
  · induction c using Quot.ind with
    | _ x =>
      intro h
      obtain ⟨a,b,ha,hb,e⟩ := (hz E x).mp h
      refine ⟨Quot.mk _ ⟨b,hb⟩, (hq D b x).mpr ?_⟩
      rw [e, add_comm a b, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact ⟨-a, 0, S.K.neg_mem ha, D.zero_mem, (add_zero _).symm⟩
  · rintro ⟨q, rfl⟩
    induction q using Quot.ind with
    | _ x => exact (hz E x.val).mpr ⟨0, _, S.K.zero_mem, x.property, (zero_add _).symm⟩

lemma onto (i : ∀ x, D.mem x → E.mem x) :
    Function.Surjective (mapH1 (S := S) i) := by
  intro c
  induction c using Quot.ind with
  | _ x => exact ⟨Quot.mk _ x, rfl⟩

lemma count {T X Y : Type} [AddCommGroup T] (p : T → X) (hp : Function.Surjective p)
    (f : X → Y) (z : Y) (hz0 : f (p 0) = z)
    (a : ∀ x y t, p (x + t) = p (y + t) ↔ p x = p y)
    (b : ∀ x y t, f (p (x + t)) = f (p (y + t)) ↔ f (p x) = f (p y)) :
    Nat.card X = Nat.card (Set.range f) * Nat.card {x // f x = z} := by
  choose r hr using hp
  have rep : ∀ y : Set.range f, ∃ t, f (p t) = y.val := by
    rintro ⟨_, x, rfl⟩
    exact ⟨r x, by rw [hr]⟩
  choose s hs using rep
  let g : Set.range f × {x // f x = z} → X := fun w => p (r w.2.val + s w.1)
  have hg (w : Set.range f × {x // f x = z}) : f (g w) = w.1.val := by
    have h := (b (r w.2.val) 0 (s w.1)).mpr (by rw [hr, hz0, w.2.property])
    rw [zero_add, hs] at h
    exact h
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ h
      have e : u = v := Subtype.ext ((hg _).symm.trans ((congrArg f h).trans (hg _)))
      subst v
      have k := (a (r x.val) (r y.val) (s u)).mp h
      rw [hr, hr] at k
      exact Prod.ext rfl (Subtype.ext k)
    · intro x
      let u : Set.range f := ⟨f x, x, rfl⟩
      let t := r x - s u
      have ht : t + s u = r x := sub_add_cancel _ _
      have h : f (p t) = z := by
        rw [← hz0, ← b t 0 (s u), ht, zero_add, hr, hs]
      refine ⟨(u, ⟨p t, h⟩), ?_⟩
      change p (r (p t) + s u) = x
      rw [(a _ _ (s u)).mpr (hr (p t)), ht, hr]
  exact (Nat.card_congr (Equiv.ofBijective g bij)).symm.trans (Nat.card_prod _ _)

lemma fiber {X Y Z : Type} (f : X → Y) (z : Y) (g : Z → X)
    (e : ∀ x, f x = z ↔ ∃ w, g w = x) :
    Nat.card {x // f x = z} = Nat.card (Set.range g) :=
  Nat.card_congr (Equiv.subtypeEquivRight e)

lemma cardOf {X : Type} {n : Nat} (h : HasCard X n) : Nat.card X = n := by
  obtain ⟨f,g,a,b⟩ := h
  exact (Nat.card_congr (show X ≃ Fin n from ⟨f,g,a,b⟩)).trans (Nat.card_fin n)

lemma inj (i : ∀ x, D.mem x → E.mem x) :
    Function.Injective (mapH0 (S := S) i) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : H0 S E => z.val) h)

lemma law (i : ∀ x, D.mem x → E.mem x) :
    Nat.card (H0 S E) * Nat.card (H1 S D) =
      Nat.card (H0 S D) * Nat.card (DivQuot S D E) * Nat.card (H1 S E) := by
  let U := sub S.K ⊓ sub E
  let p : U → H0 S E := fun x => ⟨x.val,x.property⟩
  have c₀ := count p (fun x => ⟨⟨x.val,x.property⟩, rfl⟩)
    (mapH0ToQuot D E) (Quot.mk _ ⟨S.A.zero,E.zero_mem⟩) rfl
    (by
      intro x y t
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact add_left_inj t.val)
    (by
      intro x y t
      unfold mapH0ToQuot
      rw [dq, dq]
      change (x.val + t.val) - (y.val + t.val) ∈ sub D ↔ x.val - y.val ∈ sub D
      rw [add_sub_add_right_eq_sub])
  rw [fiber _ _ _ (first i), ← Nat.card_congr (Equiv.ofInjective _ (inj i))] at c₀
  let q : sub E → DivQuot S D E := fun x => Quot.mk _ x
  have c₁ := count q (by
      intro w
      induction w using Quot.ind with
      | _ x => exact ⟨x,rfl⟩)
    (connectingMap D E) (Quot.mk _ S.A.zero) rfl
    (by
      intro x y t
      refine (dq D E (x + t) (y + t)).trans (Iff.trans ?_ (dq D E x y).symm)
      change (x.val + t.val) - (y.val + t.val) ∈ sub D ↔ x.val - y.val ∈ sub D
      rw [add_sub_add_right_eq_sub])
    (by
      intro x y t
      change (Quot.mk _ (x.val + t.val) : H1 S D) = Quot.mk _ (y.val + t.val) ↔
        (Quot.mk _ x.val : H1 S D) = Quot.mk _ y.val
      rw [hq, hq, add_sub_add_right_eq_sub])
  rw [fiber _ _ _ (second i)] at c₁
  have c₂ := count (fun x : S.A.Carrier => (Quot.mk _ x : H1 S D))
    (by
      intro w
      induction w using Quot.ind with
      | _ x => exact ⟨x,rfl⟩)
    (mapH1 i) (Quot.mk _ S.A.zero) rfl
    (by intro x y t; rw [hq, hq, add_sub_add_right_eq_sub])
    (by
      intro x y t
      change (Quot.mk _ (x + t) : H1 S E) = Quot.mk _ (y + t) ↔
        (Quot.mk _ x : H1 S E) = Quot.mk _ y
      rw [hq, hq, add_sub_add_right_eq_sub])
  rw [fiber _ _ _ (third i), Set.range_eq_univ.mpr (onto i), Nat.card_univ] at c₂
  rw [c₀, c₁, c₂]
  ring

def two : AbGroup where
  Carrier := Fin 2
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel

def small : AdelicSystem where
  A := two
  K := {
    mem := fun x => x = two.zero
    zero_mem := rfl
    add_mem := by rintro _ _ rfl rfl; exact two.zero_add _
    neg_mem := by rintro _ rfl; exact neg_zero (G := Fin 2) }

def large : OMA.S_mo_254043.Subgroup small.A where
  mem := fun _ => True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  neg_mem := fun _ => trivial

lemma smallCard : HasCard (H1 small small.K) 2 := by
  let f : small.A.Carrier → H1 small small.K := fun x => Quot.mk _ x
  have h : Function.Bijective f := by
    constructor
    · intro x y e
      apply sub_eq_zero.mp
      obtain ⟨a,b,ha,hb,eq⟩ := (hq small.K x y).mp e
      change a = small.A.zero at ha
      change b = small.A.zero at hb
      exact eq.trans (by rw [ha,hb,small.A.zero_add]; rfl)
    · intro w
      induction w using Quot.ind with
      | _ x => exact ⟨x,rfl⟩
  let e := Equiv.ofBijective f h
  exact ⟨e.symm, e, e.apply_symm_apply, e.symm_apply_apply⟩

lemma largeCard : HasCard (H1 small large) 1 := by
  refine ⟨fun _ => 0, fun _ => Quot.mk _ small.A.zero, ?_, fun _ => Subsingleton.elim _ _⟩
  intro w
  induction w using Quot.ind with
  | _ x => exact ((hz large x).mpr ⟨_,x,small.K.zero_mem,trivial,(small.A.zero_add x).symm⟩).symm

end OMA.Aux_mo_254043

open OMA.Aux_mo_254043

theorem OMA.solution : type_of% @OMA.S_mo_254043.main := by
  refine ⟨?_, ?_, small, small.K, large, fun _ _ => trivial, smallCard, largeCard⟩
  · intro S D E i
    exact ⟨fun _ _ h => inj i h, first i, second i, third i, onto i⟩
  · intro S D E i a b c d e ha hb hc hd he
    rw [← cardOf ha, ← cardOf hb, ← cardOf hc, ← cardOf hd, ← cardOf he]
    exact law i

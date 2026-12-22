import OMAStatements.S_mo_476353
import Mathlib

-- Problem: mo-476353
-- Upstream: https://mathoverflow.net/questions/476353
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476353
open OMA.S_mo_476353

variable {T : TopSpace} {D : DeRhamComplex T} {N : T.X → Prop} {k : Nat}

lemma nearZero (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    VanishesNearNbhd T D N k (D.zero k) :=
  ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero _ _⟩

lemma nearAdd {a b : D.Form k} (ha : VanishesNearNbhd T D N k a)
    (hb : VanishesNearNbhd T D N k b) : VanishesNearNbhd T D N k (D.add k a b) := by
  obtain ⟨U, ⟨hu, nu⟩, au⟩ := ha
  obtain ⟨V, ⟨hv, nv⟩, bv⟩ := hb
  exact ⟨fun x => U x ∧ V x, ⟨T.isOpen_inter U V hu hv, fun x h => ⟨nu x h, nv x h⟩⟩,
    D.vanishes_add _ _ _ _ (D.vanishes_mono _ _ U _ (fun _ h => h.1) au)
      (D.vanishes_mono _ _ V _ (fun _ h => h.2) bv)⟩

lemma nearNeg {a : D.Form k} (ha : VanishesNearNbhd T D N k a) :
    VanishesNearNbhd T D N k (D.neg k a) := by
  obtain ⟨U, h, v⟩ := ha
  exact ⟨U, h, D.vanishes_neg _ _ _ v⟩

lemma nearD {a : D.Form k} (ha : VanishesNearNbhd T D N k a) :
    VanishesNearNbhd T D N (k+1) (D.d k a) := by
  obtain ⟨U, h, v⟩ := ha
  exact ⟨U, h, D.vanishes_d _ _ _ h.1 v⟩

lemma cancel (a b : D.Form k) : D.add k (D.add k a (D.neg k b)) b = a := by
  rw [D.add_assoc, D.add_comm k (D.neg k b), D.add_neg_cancel, D.add_comm, D.zero_add]

def nearClass (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    GermForm T D N k → Prop :=
  Quot.lift (VanishesNearNbhd T D N k) (by
    intro a b h
    unfold GermRel at h
    apply propext
    constructor
    · intro ha
      have v := nearAdd (nearNeg h) ha
      generalize he : D.add k a (D.neg k b) = c at v
      have e : D.add k c b = a := he ▸ cancel a b
      rw [← e, ← D.add_assoc, D.add_comm k (D.neg k c), D.add_neg_cancel, D.zero_add] at v
      exact v
    · intro hb
      exact (cancel a b) ▸ nearAdd h hb)

def germDiff (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    GermForm T D N k → GermForm T D N (k+1) :=
  Quot.lift (fun a => Quot.mk (GermRel T D N (k+1)) (D.d k a)) (by
    intro a b h
    apply Quot.sound
    unfold GermRel at *
    have v := nearD h
    rw [D.d_add, D.d_neg] at v
    exact v)

def space : TopSpace where
  X := Bool
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial

def forms : DeRhamComplex space where
  Form := fun _ => Bool → ℤ
  zero := fun _ => 0
  add := fun _ a b => a + b
  neg := fun _ a => -a
  add_assoc := fun _ => add_assoc
  add_comm := fun _ => add_comm
  zero_add := fun _ => zero_add
  add_neg_cancel := fun _ => add_neg_cancel
  d := fun _ _ => 0
  d_add := by intros; simp
  d_neg := by intros; simp
  d_comp := by intros; rfl
  VanishesOn := fun _ a U => ∀ x, U x → a x = 0
  vanishes_zero := by intros; rfl
  vanishes_add := by
    intro _ a b U ha hb x hx
    change a x + b x = 0
    rw [ha x hx, hb x hx, zero_add]
  vanishes_neg := by
    intro _ a U ha x hx
    change -a x = 0
    rw [ha x hx, neg_zero]
  vanishes_mono := fun _ _ _ _ h ha x hx => ha x (h x hx)
  vanishes_d := by intros; rfl

end OMA.Aux_mo_476353

open OMA.S_mo_476353 OMA.Aux_mo_476353 in
theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  constructor
  · intro T D N k
    refine ⟨nearZero D N k, fun _ _ => nearAdd, fun _ => nearNeg, fun _ => nearD,
      ⟨fun m x => ⟨D.d m x.val, nearD x.property⟩, fun _ _ => rfl,
        fun m x => D.d_comp m x.val⟩, ?_, germDiff D N, fun _ _ => rfl, ?_⟩
    · refine ⟨fun _ _ h => Subtype.ext h, ?_, ?_⟩
      · intro c
        exact Quot.inductionOn c (fun b => ⟨b, rfl⟩)
      · intro b
        constructor
        · intro h
          have v := congrArg (nearClass D N k) h
          exact ⟨⟨b, Eq.mpr v (nearZero D N k)⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact Quot.sound (nearAdd x.property (nearNeg (nearZero D N k)))
    · intro m z
      refine Quot.inductionOn z (fun a => ?_)
      exact congrArg (Quot.mk (GermRel T D N (m+2))) (D.d_comp m a)
  · let N : space.X → Prop := fun x => x = false
    refine ⟨space, forms, N, ⟨⟨fun x : Bool => if x then (1 : ℤ) else 0,
      ⟨N, ⟨trivial, fun _ h => h⟩, ?_⟩⟩, ?_⟩, ⟨fun _ => (1 : ℤ), ?_⟩⟩
    · intro x hx
      change x = false at hx
      subst x
      rfl
    · intro h
      have e : (1 : ℤ) = 0 := congrFun h true
      exact one_ne_zero e
    · rintro ⟨U, h, v⟩
      exact one_ne_zero (show (1 : ℤ) = 0 from v false (h.2 false rfl))

import OMAStatements.S_mo_389213
import Mathlib

-- Problem: mo-389213
-- Upstream: https://mathoverflow.net/questions/389213
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_389213
open OMA.S_mo_389213

theorem add_neg_self (G : AbGrp) (x : G.car) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem sub_add (G : AbGrp) (x y : G.car) : G.add (G.add x (G.neg y)) y = x := by
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

theorem eq_of_sub (G : AbGrp) (x y : G.car) (h : G.add x (G.neg y) = G.zero) : x = y := by
  rw [← sub_add G x y, h, G.zero_add]

theorem hom_sub {G H : AbGrp} (f : AbHom G H) (x y : G.car) (h : f.fn x = f.fn y) :
    f.fn (G.add x (G.neg y)) = H.zero := by
  rw [f.map_add, h, ← f.map_add, add_neg_self, f.map_zero]

def zAb : AbGrp where
  car := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := fun x y z => Int.add_assoc x y z
  zero_add := fun x => Int.zero_add x
  add_zero := fun x => Int.add_zero x
  add_comm := fun x y => Int.add_comm x y
  add_left_neg := fun x => Int.add_left_neg x

def uAb : AbGrp where
  car := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

def uz : AbHom uAb zAb where
  fn := fun _ => (0 : Int)
  map_zero := rfl
  map_add := fun _ _ => rfl

def uu : AbHom uAb uAb where
  fn := fun _ => ()
  map_zero := rfl
  map_add := fun _ _ => rfl

def zz : AbHom zAb zAb where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

def wL : FiniteBirationalLES where
  HXq := uAb
  HYq := uAb
  HQq := zAb
  HXq1 := zAb
  fPull := uu
  alpha := uz
  delta := zz
  exact_Y_comp := fun _ => rfl
  exact_Y_ker := fun _ _ => ⟨(), rfl⟩
  exact_Q_comp := fun _ => rfl
  exact_Q_ker := fun _ h => ⟨(), Eq.symm h⟩

def wM : ConductorMV where
  HXq := uAb
  HYq := zAb
  HZq := uAb
  HEq := zAb
  fPull := uz
  iPull := uu
  jPull := zz
  gPull := uz
  sq_comm := fun _ => rfl
  exact_YZ := fun _ _ h => ⟨(), Eq.symm h, rfl⟩

end OMA.Aux_mo_389213

open OMA.S_mo_389213 OMA.Aux_mo_389213 in
theorem OMA.solution : type_of% @OMA.S_mo_389213.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro L
    have hwd : ∀ y1 y2 : L.HYq.car, CokerRel L.fPull y1 y2 →
        (⟨L.alpha.fn y1, L.exact_Q_comp y1⟩ : KerSub L.delta) = ⟨L.alpha.fn y2, L.exact_Q_comp y2⟩ := by
      rintro y1 y2 ⟨x, hx⟩
      apply Subtype.ext
      show L.alpha.fn y1 = L.alpha.fn y2
      have : y1 = L.HYq.add (L.fPull.fn x) y2 := by
        rw [hx]; exact (sub_add L.HYq y1 y2).symm
      rw [this, L.alpha.map_add, L.exact_Y_comp, L.HQq.zero_add]
    refine ⟨Quot.lift (fun y => (⟨L.alpha.fn y, L.exact_Q_comp y⟩ : KerSub L.delta)) hwd,
      fun y => rfl, ?_, ?_⟩
    · intro c1 c2
      induction c1 using Quot.ind with | _ y1 => ?_
      induction c2 using Quot.ind with | _ y2 => ?_
      intro h
      have h' : L.alpha.fn y1 = L.alpha.fn y2 := congrArg Subtype.val h
      apply Quot.sound
      exact L.exact_Y_ker _ (hom_sub L.alpha y1 y2 h')
    · rintro ⟨q, hq⟩
      obtain ⟨y, hy⟩ := L.exact_Q_ker q hq
      exact ⟨Quot.mk _ y, Subtype.ext hy⟩
  · intro L
    constructor
    · intro hs q1 q2 h
      apply eq_of_sub
      obtain ⟨y, hy⟩ := L.exact_Q_ker _ (hom_sub L.delta q1 q2 h)
      obtain ⟨x, rfl⟩ := hs y
      rw [← hy, L.exact_Y_comp]
    · intro hi y
      apply L.exact_Y_ker
      apply hi
      rw [L.exact_Q_comp, L.delta.map_zero]
  · intro L hs y
    exact L.exact_Y_ker y (hs _)
  · intro M
    constructor
    · intro hs y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨M.iPull.fn x, M.sq_comm x⟩
    · intro h y
      obtain ⟨z, hz⟩ := h y
      obtain ⟨x, hx, _⟩ := M.exact_YZ y z hz
      exact ⟨x, hx⟩
  · intro M hg y
    obtain ⟨z, hz⟩ := hg (M.jPull.fn y)
    obtain ⟨x, hx, _⟩ := M.exact_YZ y z hz.symm
    exact ⟨x, hx⟩
  · refine ⟨wL, ?_, fun y => ⟨(), rfl⟩⟩
    intro h
    have : (1 : Int) = 0 := h (1 : Int)
    omega
  · refine ⟨wM, ?_⟩
    intro h
    obtain ⟨x, hx⟩ := h (1 : Int)
    have : (0 : Int) = 1 := hx
    omega

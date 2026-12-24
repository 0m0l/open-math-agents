import OMAStatements.S_mo_422304
import Mathlib

-- Problem: mo-422304
-- Upstream: https://mathoverflow.net/questions/422304
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_422304

namespace OMA.Aux_mo_422304

lemma cancel (A : AbGroup) (x y : A.carrier) :
    A.add (A.add x y) (A.neg y) = x := by
  rw [A.add_assoc, A.add_comm y, A.neg_add_cancel, A.add_zero]

lemma shift (A : AbGroup) (x y z : A.carrier) :
    A.add (A.add x y) z = A.add y (A.add x z) := by
  rw [A.add_comm x y, A.add_assoc]

def d (x : Bool × Bool) : Int := if x = (false, false) then 1 else 0

def c4 : Cocycle1 augLatticeV4 where
  toFun g := ⟨fun x => 2 * d (v4Grp.mul g x) - 2 * d x, by
    rcases g with ⟨a,b⟩
    cases a <;> cases b <;> rfl⟩
  cocycle_law g h := by
    apply Subtype.ext
    funext x
    change 2 * d (v4Grp.mul (v4Grp.mul g h) x) - 2 * d x =
      (2 * d (v4Grp.mul g x) - 2 * d x) +
      (2 * d (v4Grp.mul h (v4Grp.mul g x)) - 2 * d (v4Grp.mul g x))
    have comm : v4Grp.mul g h = v4Grp.mul h g := by
      rcases g with ⟨a,b⟩
      rcases h with ⟨u,v⟩
      cases a <;> cases b <;> cases u <;> cases v <;> rfl
    erw [comm, v4Grp.mul_assoc]
    omega

lemma global : ¬ IsCoboundary1 augLatticeV4 c4 := by
  rintro ⟨⟨f,hf⟩, h⟩
  unfold v4Sum at hf
  have eq (g : Bool × Bool) := congrArg
    (fun m : {f : Bool × Bool → Int // v4Sum f = 0} => m.val (false,false)) (h g)
  have a : -2 = f (true,false) + -f (false,false) := eq (true,false)
  have b : -2 = f (false,true) + -f (false,false) := eq (false,true)
  have c : -2 = f (true,true) + -f (false,false) := eq (true,true)
  omega

lemma cyclic : IsLocallyTrivialOnCyclic c4 := by
  intro s
  refine ⟨⟨fun x => d x - d (v4Grp.mul s x), ?_⟩, ?_⟩
  · rcases s with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  · intro g hg
    apply Subtype.ext
    funext x
    change 2 * d (v4Grp.mul g x) - 2 * d x =
      (d (v4Grp.mul g x) - d (v4Grp.mul s (v4Grp.mul g x))) +
      -(d x - d (v4Grp.mul s x))
    rcases hg with rfl | rfl
    · erw [v4Grp.one_mul]
      omega
    · erw [← v4Grp.mul_assoc, show v4Grp.mul g g = v4Grp.one from
        v4Grp.mul_inv_cancel g, v4Grp.one_mul]
      omega

end OMA.Aux_mo_422304

open OMA.Aux_mo_422304

theorem OMA.solution : type_of% @OMA.S_mo_422304.main := by
  refine ⟨?_, ?_, ?_, c4, global, cyclic⟩
  · intro G e M _ he ha ht c
    have hz : c.toFun G.one = M.A.zero := by
      have h := c.cocycle_law G.one G.one
      rw [G.one_mul, ha] at h
      exact (cancel M.A _ _).symm.trans (by rw [← h, M.A.add_comm, M.A.neg_add_cancel])
    refine ⟨M.A.zero, fun g => ?_⟩
    rw [ha, M.A.add_comm, M.A.neg_add_cancel]
    apply ht
    have pow (n : Nat) : c.toFun (grpPow G g n) = abNsmul M.A n (c.toFun g) := by
      induction n with
      | zero => exact hz
      | succ n ih => rw [grpPow, c.cocycle_law, ha, ih, abNsmul]
    rw [← pow, he, hz]
  · intro H G i M ht c
    let F (g x : G.carrier) := (c.toFun g).val x
    have law (g h : G.carrier) :
        F (G.mul g h) G.one = M.A.add (F g G.one) (F h g) := by
      unfold F
      rw [c.cocycle_law]
      exact congrArg (fun x => M.A.add ((c.toFun g).val G.one) ((c.toFun h).val x))
        (G.one_mul g)
    have equiv (h : H.carrier) (x : G.carrier) :
        F x (i.toFun h) = M.act h (F x G.one) := by
      exact (congrArg (F x) (G.mul_one (i.toFun h)).symm).trans
        ((c.toFun x).property h G.one)
    let b : Cocycle1 M :=
      { toFun := fun h => F (i.toFun h) G.one
        cocycle_law := fun h k => by rw [i.map_mul, law, equiv] }
    obtain ⟨m,hm⟩ := ht b
    refine ⟨⟨fun x => M.A.add (F x G.one) m, ?_⟩, ?_⟩
    · intro h x
      change M.A.add (F (G.mul (i.toFun h) x) G.one) m =
        M.act h (M.A.add (F x G.one) m)
      have hh : F (i.toFun h) G.one = _ := hm h
      rw [law, equiv, hh, shift, M.A.add_assoc, M.A.neg_add_cancel,
        M.A.add_zero, M.act_add, M.A.add_comm]
    · intro g
      apply Subtype.ext
      funext x
      change F g x = M.A.add (M.A.add (F (G.mul x g) G.one) m)
        (M.A.neg (M.A.add (F x G.one) m))
      rw [law, shift M.A (F x G.one) (F g x) m, cancel]
  · intro G M N hm hn c
    obtain ⟨x,hx⟩ := hm ⟨fun g => (c.toFun g).1,
      fun g h => congrArg Prod.fst (c.cocycle_law g h)⟩
    obtain ⟨y,hy⟩ := hn ⟨fun g => (c.toFun g).2,
      fun g h => congrArg Prod.snd (c.cocycle_law g h)⟩
    exact ⟨(x,y), fun g => Prod.ext (hx g) (hy g)⟩

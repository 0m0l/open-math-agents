import OMAStatements.S_mo_196016
import Mathlib

-- Problem: mo-196016
-- Upstream: https://mathoverflow.net/questions/196016
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_196016 in
theorem OMA.solution : type_of% @OMA.S_mo_196016.main := by
  have vz : ∀ {V : Type} (D : F2VecData V) (x : V), x = D.add x x → x = D.zero := by
    intro V D x h
    rw [D.add_self] at h
    exact h
  have vaddz : ∀ {V : Type} (D : F2VecData V) (x : V), D.add x D.zero = x := by
    intro V D x
    rw [D.add_comm]
    exact D.zero_add x
  have actz : ∀ {A M : Type} (alg : DGAlgF2 A) (mod : LeftDGModF2 alg M) (a : A),
      mod.act a mod.zero = mod.zero := by
    intro A M alg mod a
    apply vz mod.toF2VecData
    rw [← mod.act_add_right, mod.zero_add]
  have zact : ∀ {A M : Type} (alg : DGAlgF2 A) (mod : LeftDGModF2 alg M) (m : M),
      mod.act alg.zero m = mod.zero := by
    intro A M alg mod m
    apply vz mod.toF2VecData
    rw [← mod.act_add_left, alg.zero_add]
  have cupzl : ∀ {A : Type} (H : HomotopyGAlgF2 A) (b : A), H.cup1 H.zero b = H.zero := by
    intro A H b
    apply vz H.toF2VecData
    rw [← H.cup1_add_left, H.zero_add]
  have cupzr : ∀ {A : Type} (H : HomotopyGAlgF2 A) (a : A), H.cup1 a H.zero = H.zero := by
    intro A H a
    apply vz H.toF2VecData
    rw [← H.cup1_add_right, H.zero_add]
  have dcup : ∀ {A : Type} (H : HomotopyGAlgF2 A) (a b : A), H.d a = H.zero → H.d b = H.zero →
      H.d (H.cup1 a b) = H.add (H.mul a b) (H.mul b a) := by
    intro A H a b ha hb
    have h := H.cup1_comm_htpy a b
    rw [ha, hb, cupzl H b, cupzr H a, H.zero_add, vaddz] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M H mod
    refine ⟨fun m => mod.act_one m, ?_⟩
    intro m a b
    show mod.add (mod.dM (mod.act (H.cup1 a b) m)) (mod.add (mod.act (H.cup1 a b) (mod.dM m))
      (mod.add (mod.act (H.cup1 (H.d a) b) m) (mod.act (H.cup1 a (H.d b)) m))) =
      mod.add (mod.act (H.mul a b) m) (mod.act b (mod.act a m))
    rw [mod.dM_act, mod.add_assoc, ← mod.add_assoc (mod.act (H.cup1 a b) (mod.dM m))
      (mod.act (H.cup1 a b) (mod.dM m)), mod.add_self, mod.zero_add, ← mod.act_mul b a m,
      ← mod.act_add_left (H.mul a b) (H.mul b a) m, ← H.cup1_comm_htpy a b,
      mod.act_add_left, mod.act_add_left]
  · intro A M H mod
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      exact Exists.intro (H.cup1 a b) (dcup H a b ha hb).symm
    · intro m a b hm ha hb
      refine Exists.intro (mod.act (H.cup1 a b) m) ?_
      show mod.add (mod.act b (mod.act a m)) (mod.act (H.mul a b) m) =
        mod.dM (mod.act (H.cup1 a b) m)
      rw [mod.dM_act, hm, actz, vaddz, dcup H a b ha hb, mod.act_add_left, ← mod.act_mul b a m]
      exact mod.add_comm _ _
    · intro m₁ m₂ a₁ a₂ hm ha h1 h2
      obtain ⟨z, hz⟩ := h1
      obtain ⟨w, hw⟩ := h2
      refine Exists.intro (mod.add (mod.act w m₁) (mod.act a₂ z)) ?_
      show mod.add (mod.act a₁ m₁) (mod.act a₂ m₂) =
        mod.dM (mod.add (mod.act w m₁) (mod.act a₂ z))
      rw [mod.dM_add, mod.dM_act, mod.dM_act, hm, ha, actz, zact, ← hz, ← hw, vaddz,
        mod.zero_add, mod.act_add_left, mod.act_add_right, mod.add_assoc,
        ← mod.add_assoc (mod.act a₂ m₁) (mod.act a₂ m₁), mod.add_self, mod.zero_add]
  · intro A M H mod
    refine ⟨?_, ?_⟩
    · intro m a b c
      show mod.act (H.cup1 (H.mul a b) c) m =
        mod.add (mod.act a (mod.act (H.cup1 b c) m)) (mod.act (H.cup1 a c) (mod.act b m))
      rw [H.hirsch, mod.act_add_left, mod.act_mul, mod.act_mul]
    · intro m a c hm ha hc
      refine Exists.intro (mod.act (H.cup1 c a) m) ?_
      show mod.add (mod.act c (mod.act a m)) (mod.act a (mod.act c m)) =
        mod.dM (mod.act (H.cup1 c a) m)
      rw [mod.dM_act, hm, actz, vaddz, dcup H c a hc ha, mod.act_add_left, mod.act_mul,
        mod.act_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd (congrArg Vec5.z h) (by decide)
    · intro h
      exact absurd (congrArg Vec5.z h) (by decide)
    · rfl
    · exact Exists.intro witnessW rfl

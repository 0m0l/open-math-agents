import OMAStatements.S_mo_323862
import Mathlib

-- Problem: mo-323862
-- Upstream: https://mathoverflow.net/questions/323862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_323862

namespace OMA.Aux_mo_323862

lemma fiber {K M Q : Type} (S : ConnectedEtaleSES K M Q) (x y : M)
    (h : S.proj.toFun x = S.proj.toFun y) :
    ∃ k, S.GM.add (S.incl.toFun k) x = y := by
  obtain ⟨k, hk⟩ := S.exact_at_M (S.GM.add (S.GM.neg x) y) (by
    rw [S.proj.map_add, ← h, ← S.proj.map_add, S.GM.add_left_neg, S.proj.map_zero])
  exact ⟨k, by rw [hk, S.GM.add_assoc, S.GM.add_comm y, ← S.GM.add_assoc,
    S.GM.add_left_neg, S.GM.zero_add]⟩

lemma one {q : ℤ} (hq : 1 < q) : ¬ IntDiv q 1 := by
  intro h
  exact (not_le.mpr hq) (Int.le_of_dvd (by decide : (0 : ℤ) < 1) h)

lemma diff {q a b c : ℤ} (ha : IntDiv q a) (hb : IntDiv q b) :
    IntDiv q ((c + a) - (c + b)) := by
  rw [add_sub_add_left_eq_sub]
  exact dvd_sub (show q ∣ a from ha) hb

end OMA.Aux_mo_323862

open OMA.Aux_mo_323862

theorem OMA.solution : type_of% @OMA.S_mo_323862.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K M Q L N R D
    have liftBack (k : L) (m : M) (hm : D.fTot.toFun m = D.ses₂.incl.toFun k)
        (hp : D.ses₁.proj.toFun m = D.ses₁.GQ.zero) :
        ∃ a, D.fConn.toFun a = k := by
      obtain ⟨a, rfl⟩ := D.ses₁.exact_at_M m hp
      exact ⟨a, D.ses₂.incl_inj _ _ ((D.comm_left a).symm.trans hm)⟩
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      apply D.ses₁.incl_inj
      apply D.fTot_inj
      rw [D.comm_left, D.comm_left, h]
    · intro hs
      have liftPair (m : M) (n : N)
          (h : D.fEt.toFun (D.ses₁.proj.toFun m) = D.ses₂.proj.toFun n) :
          ∃ x, D.fTot.toFun x = n ∧ D.ses₁.proj.toFun x = D.ses₁.proj.toFun m := by
        obtain ⟨k, hk⟩ := fiber D.ses₂ _ _ ((D.comm_right m).trans h)
        obtain ⟨a, rfl⟩ := hs k
        refine ⟨D.ses₁.GM.add (D.ses₁.incl.toFun a) m, ?_, ?_⟩
        · rw [D.fTot.map_add, D.comm_left, hk]
        · rw [D.ses₁.proj.map_add, D.ses₁.proj_incl, D.ses₁.GQ.zero_add]
      constructor
      · intro q r h
        obtain ⟨m, rfl⟩ := D.ses₁.proj_surj q
        obtain ⟨n, rfl⟩ := D.ses₁.proj_surj r
        obtain ⟨x, hx, hp⟩ := liftPair m _ (h.trans (D.comm_right n).symm)
        rw [D.fTot_inj _ _ hx] at hp
        exact hp.symm
      · rintro n ⟨q, h⟩
        obtain ⟨m, rfl⟩ := D.ses₁.proj_surj q
        obtain ⟨x, hx, _⟩ := liftPair m n h
        exact ⟨x, hx⟩
    · rintro ⟨hi, hs⟩ k
      obtain ⟨m, hm⟩ := hs (D.ses₂.incl.toFun k)
        ⟨_, D.fEt.map_zero.trans (D.ses₂.proj_incl k).symm⟩
      apply liftBack k m hm
      apply hi
      rw [← D.comm_right, hm, D.ses₂.proj_incl, D.fEt.map_zero]
    · intro hQ hR
      constructor
      · intro hs n
        obtain ⟨k, rfl⟩ := D.ses₂.exact_at_M n (hR _)
        obtain ⟨a, rfl⟩ := hs k
        exact ⟨_, D.comm_left a⟩
      · intro hs k
        obtain ⟨m, hm⟩ := hs (D.ses₂.incl.toFun k)
        exact liftBack k m hm (hQ _)
  · intro q hq
    have z : IntDiv q 0 := ⟨0, by simp⟩
    have inc : ∀ v, cmL1Split q v → cmL2Split q v :=
      fun v h => ⟨0, v, h, by simp⟩
    have eqv : ∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2) := by
      rintro ⟨a,b⟩
      constructor
      · rintro ⟨c, w, ⟨ha,hb⟩, e⟩
        rw [e]
        exact diff ha hb
      · intro h
        exact ⟨b, (a-b,0), ⟨h,z⟩, by simp⟩
    refine ⟨inc, eqv, ?_, ?_, fun _ _ h => h.2, fun _ h => h.2, z, fun h => one hq h.1⟩
    · intro a
      exact ⟨fun h => ⟨by simpa using (eqv _).mp h, z⟩, inc _⟩
    · intro b
      exact ⟨b, (eqv _).mpr (by simpa using z)⟩
  · intro g q hg hq
    have z : IntDiv q 0 := ⟨0, by simp⟩
    have inc : ∀ v, cmL1Dim g q v → cmL2Dim g q v :=
      fun v h => ⟨0, v, h, fun _ => (zero_add _).symm, fun _ => (zero_add _).symm⟩
    refine ⟨inc, ⟨?_, fun h => one hq (h.1 ⟨0,hg⟩)⟩, ?_⟩
    · exact ⟨1, (fun _ => 0, fun _ => 0), ⟨fun _ => z, fun _ => z⟩,
        fun _ => by simp [diagOnes], fun _ => by simp [diagOnes]⟩
    · intro u
      refine ⟨?_, inc _⟩
      rintro ⟨c, w, ⟨ha,hb⟩, hu, hv⟩
      refine ⟨fun i => ?_, fun _ => z⟩
      have h := diff (c := c) (ha i) (hb i)
      rw [← hu i, ← hv i] at h
      simpa using h

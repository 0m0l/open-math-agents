import OMAStatements.S_mo_271688
import Mathlib

open OMA.S_mo_271688 in
theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta H1 H2 H3
  obtain ⟨m, A, hm⟩ := H1 (block 2 1 2) 2 1 2 (by norm_num) (by norm_num) (fun _ _ => rfl)
    l3Embed l3Retract
    (by intro u v; simp only [l3Embed, addL, addU, U3Vec.mk.injEq]; grind)
    (by intro u v; rfl)
    (by intro u; rfl)
    (by intro u v; simp only [u3Lattice, l3Embed, block]; ring)
  obtain ⟨C1, hC1, hT1⟩ := H2 m A _ hm polV1 (by simp [block, polV1]) (by simp [block, polV1])
    (by
      intro e _ h
      simp only [block, polV1] at h
      omega)
  obtain ⟨C2, hC2, hT2⟩ := H2 m A _ hm polV2 (by simp [block, polV1, polV2])
    (by simp [block, polV2])
    (by
      intro e h0 h1
      simp only [block, polV2] at h0 h1
      have a0 := congrArg (Int.cast : ℤ → ZMod 3) h0
      have a1 := congrArg (Int.cast : ℤ → ZMod 3) h1
      push_cast at a0 a1
      revert a0 a1
      generalize (e.x : ZMod 3) = p
      generalize (e.y : ZMod 3) = q
      generalize (e.z : ZMod 3) = s
      revert p q s
      decide)
  refine ⟨C1, C2, ?_, by rw [hC1, hC2], by rw [hC1, hC2]⟩
  intro hCC
  subst hCC
  obtain ⟨g, hg⟩ := H3 m A _ hm C1 polV1 polV2 hT1 hT2
  have key := g.map_pair polV1 (g.invFun ⟨1, 1, 0⟩)
  rw [g.right_inv, hg] at key
  simp only [block, polV1, polV2] at key
  omega

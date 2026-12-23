import OMAStatements.S_mo_298846
import Mathlib

-- Problem: mo-298846
-- Upstream: https://mathoverflow.net/questions/298846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_298846

theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D z w hz
    constructor
    · unfold inCongruenceKernel snakeMap
      rw [D.comm, D.pCover_right_inv, hz]
    · unfold snakeMap
      rw [D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D z
    constructor
    · intro h
      exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx, rfl⟩
      unfold snakeMap
      rw [D.pCover_left_inv, hx]
  · intro D surj
    constructor
    · intro csp z hz
      refine ⟨D.pCoverInv.toFun z, csp _ ?_, D.pCover_right_inv z⟩
      unfold inCongruenceKernel
      rw [D.comm, D.pCover_right_inv, hz]
    · intro h g hg
      obtain ⟨x, rfl⟩ := surj g
      unfold inCongruenceKernel at hg
      rw [D.comm] at hg
      obtain ⟨y, hy, he⟩ := h _ hg
      have eq := congrArg D.pCoverInv.toFun he
      rw [D.pCover_left_inv, D.pCover_left_inv] at eq
      exact eq ▸ hy
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro x h
    have h0 := congrArg (fun p : Fin n × Fin n => p.1.val) h
    have h1 := congrArg (fun p : Fin n × Fin n => p.2.val) h
    change x.val = 0 at h0
    change x.val = 1 at h1
    omega

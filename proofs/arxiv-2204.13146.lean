import OMAStatements.S_arxiv_2204_13146
import Mathlib

-- ID: arxiv-2204.13146
-- UTC: 2026-12-22T20:59:29Z
-- Source: 91159d85d318a3078fbf23c1d492fdbf59af8eaa
-- Upstream: f804929496465b243fd3878e1f7a1c78f2319050
-- Model: unknown

open OMA.S_arxiv_2204_13146

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13146.main := by
  intro V _ _ _ N₁ N₂ h _ _
  have comm (x : V) : N₂ (N₁ x) = N₁ (N₂ x) :=
    DFunLike.congr_fun h.eq.symm x
  constructor
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change N₂ (N₁ x) - N₁ (N₂ x) = 0
    exact sub_eq_zero.mpr (comm x)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    refine ⟨(N₁.rangeRestrict x, 0), ?_⟩
    apply Subtype.ext
    change N₂ (N₁ x) - N₁ 0 = y.val
    rw [map_zero, sub_zero, comm]
    exact hx

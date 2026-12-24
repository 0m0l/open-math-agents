import OMAStatements.S_arxiv_2303_15045
import Mathlib

open OMA.S_arxiv_2303_15045

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hsub ha hn hc he
  apply Set.Subset.antisymm hsub
  intro φ h
  clear h
  induction φ with
  | atom a => exact ha a
  | neg φ ih => exact hn φ ih
  | conj φ ψ ihφ ihψ => exact hc φ ihφ ψ ihψ
  | ex m φ ih => exact he m φ ih

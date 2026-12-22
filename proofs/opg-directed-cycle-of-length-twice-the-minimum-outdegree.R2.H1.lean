import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
import Mathlib.Data.Fin.Tuple.Embedding

/-! Extend a path using an out-neighbor outside its previously visited vertices. -/

open Finset
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

private theorem path_of_min_outdegree {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (loopless : ∀ v, ¬ G.Adj v v) (m : ℕ)
    (degree : ∀ v, m ≤ outdegree G v) : HasDirectedPathOfLength G m := by
  classical
  induction m with
  | zero =>
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨fun _ => v, ?_, fun i => Fin.elim0 i⟩
    intro i j _
    exact Fin.ext (by omega)
  | succ m ih =>
    obtain ⟨p, hp, edges⟩ := ih (fun v => (Nat.le_succ m).trans (degree v))
    let endpoint := p (Fin.last m)
    let used := (univ : Finset (Fin m)).image fun i => p i.castSucc
    have usedCard : used.card = m := by
      change ((univ : Finset (Fin m)).image (fun i => p i.castSucc)).card = m
      have inj : Function.Injective (fun i : Fin m => p i.castSucc) :=
        hp.comp (Fin.castSucc_injective m)
      rw [card_image_of_injective _ inj]
      simp
    let outgoing := univ.filter fun v => G.Adj endpoint v
    have more : used.card < outgoing.card := by
      rw [usedCard]
      exact degree endpoint
    obtain ⟨w, hw, hwFresh⟩ := exists_mem_notMem_of_card_lt_card more
    have adj : G.Adj endpoint w := (mem_filter.mp hw).2
    have fresh : ∀ i, p i ≠ w := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro h
        change endpoint = w at h
        exact loopless endpoint (by simpa only [← h] using adj)
      · intro h
        exact hwFresh (mem_image.mpr ⟨j, mem_univ _, h⟩)
    let extended : Fin (m + 2) → V := Fin.snoc p w
    refine ⟨extended, Fin.snoc_injective_of_injective hp (fun ⟨i, h⟩ => fresh i h), ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change G.Adj (extended (Fin.last m).castSucc) (extended (Fin.last (m + 1)))
      simpa only [extended, Fin.snoc_castSucc, Fin.snoc_last] using adj
    · change G.Adj (extended j.castSucc.castSucc) (extended j.succ.castSucc)
      simpa only [extended, Fin.snoc_castSucc] using edges j

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H1 := by
  intro V _ _ G _ k oriented _ degree
  exact path_of_min_outdegree G (fun v h => oriented v v h h) (2 * k) degree

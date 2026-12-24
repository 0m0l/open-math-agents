import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-
A spanning rectangular grid, with both sides of length at least two, gives a
Hamiltonian path. Traverse successive rows in alternating directions so the
last column of each row is the first column of the next. Extra edges of the
ambient graph are allowed. The remaining even- and odd-order cases assume
there is no such grid.

For the prescribed-endpoint results in rectangular grids, see Itai,
Papadimitriou and Szwarcfiter, "Hamilton Paths in Grid Graphs",
SIAM J. Comput. 11(4), 676–686 (1982), https://doi.org/10.1137/0211056.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

private theorem grid_has_hamiltonian_path {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) (e : Fin r × Fin c ≃ V)
    (horizontal : ∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
      G.Adj (e (i, j)) (e (i, j')))
    (vertical : ∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
      G.Adj (e (i, j)) (e (i', j))) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let col (i : Fin r) (j : Fin c) : Fin c := if i.val % 2 = 0 then j else j.rev
  have hcol (i : Fin r) (j : Fin c) : col i (col i j) = j := by
    by_cases h : i.val % 2 = 0 <;> simp [col, h, Fin.rev_rev]
  let row (i : Fin r) : List V := List.ofFn (fun j => e (i, col i j))
  let rows : List (List V) := List.ofFn row
  let vertices := rows.flatten
  have hlast : c - 1 < c := by omega
  have hfirst : 0 < c := by omega
  let first : Fin c := ⟨0, hfirst⟩
  let last : Fin c := ⟨c - 1, hlast⟩
  have revFirst : first.rev = last := by
    apply Fin.ext
    simp only [Fin.val_rev, first, last] <;> omega
  have revLast : last.rev = first := by
    rw [← revFirst, Fin.rev_rev]
  have rowHead (i : Fin r) : (row i).head? = some (e (i, col i first)) := by
    simp only [List.head?_eq_getElem?, row, List.getElem?_ofFn, dif_pos hfirst, first]
  have rowLast (i : Fin r) : (row i).getLast? = some (e (i, col i last)) := by
    simp only [List.getLast?_eq_getElem?, row, List.length_ofFn,
      List.getElem?_ofFn, dif_pos hlast, last]
  have rowChain (i : Fin r) : (row i).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hnext : k + 1 < c := by simpa only [row, List.length_ofFn] using hk
    let j : Fin c := ⟨k, by omega⟩
    let j' : Fin c := ⟨k + 1, hnext⟩
    simp only [row, List.getElem_ofFn]
    change G.Adj (e (i, col i j)) (e (i, col i j'))
    by_cases h : i.val % 2 = 0
    · simpa only [col, if_pos h] using horizontal i j j' rfl
    · have hstep : j'.rev.val + 1 = j.rev.val := by
        simp only [Fin.val_rev, j, j']
        omega
      simpa only [col, if_neg h] using (horizontal i j'.rev j.rev hstep).symm
  have noEmpty : [] ∉ rows := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have hlen := congrArg List.length hi
    simp only [row, List.length_ofFn, List.length_nil] at hlen
    omega
  have chain : vertices.IsChain G.Adj := by
    apply (List.isChain_flatten noEmpty).mpr
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact rowChain i
    · rw [List.isChain_iff_getElem]
      intro k hk
      have hnext : k + 1 < r := by simpa only [rows, List.length_ofFn] using hk
      let i : Fin r := ⟨k, by omega⟩
      let i' : Fin r := ⟨k + 1, hnext⟩
      simp only [rows, List.getElem_ofFn]
      change ∀ x ∈ (row i).getLast?, ∀ y ∈ (row i').head?, G.Adj x y
      intro x hx y hy
      rw [rowLast, Option.mem_some_iff] at hx
      rw [rowHead, Option.mem_some_iff] at hy
      have hturn : col i last = col i' first := by
        change (if k % 2 = 0 then last else last.rev) =
          (if (k + 1) % 2 = 0 then first else first.rev)
        by_cases h : k % 2 = 0
        · have h' : (k + 1) % 2 ≠ 0 := by omega
          rw [if_pos h, if_neg h', revFirst]
        · have h' : (k + 1) % 2 = 0 := by omega
          rw [if_neg h, if_pos h', revLast]
      rw [← hx, ← hy, hturn]
      exact vertical i i' (col i' first) rfl
  have nodup : vertices.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      change (List.ofFn (fun j => e (i, col i j))).Pairwise (· ≠ ·)
      apply List.pairwise_ofFn.mpr
      intro j j' hlt heq
      have h := congrArg Prod.snd (e.injective heq)
      exact (ne_of_lt hlt) (by simpa only [hcol] using congrArg (col i) h)
    · change (List.ofFn row).Pairwise List.Disjoint
      apply List.pairwise_ofFn.mpr
      intro i i' hlt
      apply List.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx
      obtain ⟨j', hj'⟩ := List.mem_ofFn.mp hx'
      exact (ne_of_lt hlt) (congrArg Prod.fst (e.injective (hj.trans hj'.symm)))
  have covers (v : V) : v ∈ vertices := by
    obtain ⟨⟨i, j⟩, hij⟩ := e.surjective v
    apply List.mem_flatten.mpr
    refine ⟨row i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨col i j, ?_⟩⟩
    simpa only [hcol] using hij
  have hne : vertices ≠ [] := by
    intro he
    have h := covers (e (⟨0, by omega⟩, first))
    rw [he] at h
    simpa using h
  let p := SimpleGraph.Walk.ofSupport vertices hne chain
  have hs : p.support = vertices := SimpleGraph.Walk.support_ofSupport hne chain
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rwa [hs])
  refine ⟨_, _, p, hp.isHamiltonian_of_mem ?_⟩
  intro v
  rw [hs]
  exact covers v

/-- Even order and no spanning rectangular grid. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G → Even (Fintype.card V) →
    (¬ ∃ (r c : ℕ) (e : Fin r × Fin c ≃ V), 2 ≤ r ∧ 2 ≤ c ∧
      (∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
        G.Adj (e (i, j)) (e (i, j'))) ∧
      (∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
        G.Adj (e (i, j)) (e (i', j)))) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Odd order and no spanning rectangular grid. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G → ¬ Even (Fintype.card V) →
    (¬ ∃ (r c : ℕ) (e : Fin r × Fin c ≃ V), 2 ≤ r ∧ 2 ≤ c ∧
      (∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
        G.Adj (e (i, j)) (e (i, j'))) ∧
      (∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
        G.Adj (e (i, j)) (e (i', j)))) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 →
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  classical
  intro hEven hOdd V _ _ G hsize hcomp hconn htrans
  by_cases hg : ∃ (r c : ℕ) (e : Fin r × Fin c ≃ V), 2 ≤ r ∧ 2 ≤ c ∧
      (∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
        G.Adj (e (i, j)) (e (i, j'))) ∧
      (∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
        G.Adj (e (i, j)) (e (i', j)))
  · obtain ⟨r, c, e, hr, hc, hh, hv⟩ := hg
    exact grid_has_hamiltonian_path G hr hc e hh hv
  · by_cases hp : Even (Fintype.card V)
    · exact hEven V G hsize hcomp hconn htrans hp hg
    · exact hOdd V G hsize hcomp hconn htrans hp hg

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3

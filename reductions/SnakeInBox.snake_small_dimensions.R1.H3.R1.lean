-- Credit: Patric R. J. Östergård and Ville H. Pettersson, ‘Exhaustive Search for Snake-in-the-Box Codes,’ Graphs and Combinatorics 31 (2015), DOI 10.1007/s00373-014-1423-3.
-- This file is only a reduction.
-- Credit: @MBimrose
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import Mathlib

-- Builds on reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.lean (lefttosolve main): the face-projection and
-- path-splitting lemmas OneAxis.split_at / omitted / takePath are ported there and re-derived here one dimension up.

/-!
# A face decomposition for induced paths in the eight-cube

Reduction of the step `SnakeInBox.snake_small_dimensions.R1.H3` (`LongestSnakeInTheBox 8 <= 98`),
modelled on the merged seven-dimensional step reduction `R_SnakeInBox_snake_small_dimensions_R1_H2_R1`.

A coordinate crossed exactly once by an induced path of the eight-cube reveals two
induced paths in the seven-cube that start together and otherwise have disjoint
vertices; a coordinate not crossed at all keeps the whole path inside a single
seven-dimensional face. The remaining case, in which every axis is crossed at
least twice, is separated from the sharp combined length bound for the two arms.

Neither sub-statement is proved here: only the geometric split.
-/

namespace SnakeInBoxH3Split

open SimpleGraph Finset SnakeInBox symmDiff

private theorem cube_adj {d : ℕ} (x y : Finset (Fin d)) :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private theorem projected_distance {d : ℕ} (axis : Fin (d+1)) (x y : Finset (Fin (d+1))) :
    (x ∆ y).card = ((univ.filter fun j => axis.succAbove j ∈ x) ∆ (univ.filter fun j => axis.succAbove j ∈ y)).card +
      (if decide (axis ∈ x) = decide (axis ∈ y) then 0 else 1) := by
  let emb : Fin d ↪ Fin (d+1) := ⟨axis.succAbove,Fin.succAbove_right_injective⟩
  have eqn : ((univ.filter fun j => axis.succAbove j ∈ x) ∆ (univ.filter fun j => axis.succAbove j ∈ y)).map emb = (x ∆ y).erase axis := by
    ext i
    by_cases e : i = axis
    · subst i
      simp [Finset.mem_map,emb,Fin.succAbove_ne]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
      change emb j ∈ _ ↔ _
      rw [Finset.mem_map']
      simp [Finset.mem_symmDiff,Fin.succAbove_ne]
  have cards := congrArg Finset.card eqn
  rw [card_map] at cards
  by_cases h : decide (axis ∈ x) = decide (axis ∈ y)
  · have miss : axis ∉ x ∆ y := by
      simp only [mem_symmDiff]
      simp only [decide_eq_decide] at h
      tauto
    rw [erase_eq_of_notMem miss] at cards
    simpa [h] using cards.symm
  · have hit : axis ∈ x ∆ y := by
      simp only [mem_symmDiff]
      simp only [decide_eq_decide] at h
      tauto
    rw [if_neg h,cards,card_erase_add_one hit]

private theorem same_face {d : ℕ} {axis : Fin (d+1)} {x y : Finset (Fin (d+1))}
    (same : decide (axis ∈ x) = decide (axis ∈ y)) :
    ((Hypercube (d+1)).Adj x y ↔ (Hypercube d).Adj ((univ.filter fun j => axis.succAbove j ∈ x)) ((univ.filter fun j => axis.succAbove j ∈ y))) ∧
    (x = y ↔ (univ.filter fun j => axis.succAbove j ∈ x) = (univ.filter fun j => axis.succAbove j ∈ y)) := by
  have h := projected_distance axis x y
  simp only [if_pos same,Nat.add_zero] at h
  refine ⟨by simp only [cube_adj,h], ⟨fun e => by cases e; rfl,fun e => ?_⟩⟩
  simpa [e] using h

private theorem opposite {d : ℕ} {axis : Fin (d+1)} {x y : Finset (Fin (d+1))}
    (diff : decide (axis ∈ x) ≠ decide (axis ∈ y)) :
    (Hypercube (d+1)).Adj x y ↔ (univ.filter fun j => axis.succAbove j ∈ x) = (univ.filter fun j => axis.succAbove j ∈ y) := by
  rw [cube_adj,projected_distance,if_neg diff]
  simp

private theorem trace_of_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : (∀ i ≤ p.length, ∀ j ≤ p.length, p.getVert i = p.getVert j → i = j) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, G.Adj (p.getVert i) (p.getVert j) ↔ i+1=j ∨ j+1=i) := by
  have inj (i : ℕ) (hi : i ≤ p.length) (j : ℕ) (hj : j ≤ p.length) (eqn : p.getVert i=p.getVert j) :
      i=j := hp.getVert_injOn hi hj eqn
  refine ⟨inj,?_⟩
  intro i hI j hJ
  constructor
  · intro edge
    have r := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
      (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) edge
    obtain ⟨k,eqn,bound⟩ := p.toSubgraph_adj_iff.mp r
    rcases Sym2.eq_iff.mp eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by have := inj k (by omega) i hI h₁; have := inj (k+1) (by omega) j hJ h₂; omega)
    · exact .inr (by have := inj k (by omega) j hJ h₁; have := inj (k+1) (by omega) i hI h₂; omega)
  · rintro (rfl|rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- Realize a sequence with prescribed consecutive adjacencies. -/
private theorem realize_walk {V : Type*} {G : SimpleGraph V} (n : ℕ) (v : ℕ → V)
    (steps : ∀ i < n, G.Adj (v i) (v (i+1))) :
    ∃ p : G.Walk (v 0) (v n), p.length = n ∧ ∀ i ≤ n, p.getVert i = v i := by
  induction n generalizing v with
  | zero => exact ⟨.nil,rfl,by intro i hi; simp_all⟩
  | succ n ih =>
    obtain ⟨p,len,verts⟩ := ih (fun i => v (i+1)) (fun i hi => steps (i+1) (by omega))
    refine ⟨.cons (steps 0 (by omega)) p,by simp [len],?_⟩
    rintro (_|i) hi
    · rfl
    · exact verts i (by omega)

private theorem realize_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {v : ℕ → V}
    (t : (∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) ∧
      (∀ i ≤ n, ∀ j ≤ n, G.Adj (v i) (v j) ↔ i+1=j ∨ j+1=i)) : ∃ p : G.Walk (v 0) (v n), p.IsPath ∧ p.toSubgraph.IsInduced ∧
      p.length = n ∧ ∀ x ∈ p.support, ∃ i ≤ n, v i = x := by
  obtain ⟨p,len,verts⟩ := realize_walk n v (fun i hi => (t.2 i (by omega) (i+1) (by omega)).mpr (.inl rfl))
  have cover (x : V) (mem : x ∈ p.support) : ∃ i ≤ n, v i = x := by
    obtain ⟨i,e,bound⟩ := Walk.mem_support_iff_exists_getVert.mp mem
    rw [len] at bound
    exact ⟨i,bound,(verts i bound).symm.trans e⟩
  refine ⟨p,(Walk.IsPath.getVert_injOn_iff p).mp ?_,?_,len,cover⟩
  · intro i hi j hj eqn
    change i ≤ p.length at hi
    change j ≤ p.length at hj
    rw [len] at hi hj
    exact t.1 i hi j hj (by simpa only [verts i hi,verts j hj] using eqn)
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := cover x (p.mem_verts_toSubgraph.mp hx)
    obtain ⟨j,hj,rfl⟩ := cover y (p.mem_verts_toSubgraph.mp hy)
    rcases (t.2 i hi j hj).mp edge with rfl|rfl
    · simpa only [verts i hi,verts (i+1) hj] using p.toSubgraph_adj_getVert (show i < p.length by omega)
    · simpa only [verts j hj,verts (j+1) hi] using (p.toSubgraph_adj_getVert (show j < p.length by omega)).symm


private theorem copy_induced {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (left : a=c) (right : b=d) (h : p.toSubgraph.IsInduced) :
    (p.copy left right).toSubgraph.IsInduced := by
  subst c d
  exact h

/-- Reverse the prefix and project both faces onto the other d coordinates. -/
theorem split_at {d : ℕ} {a b : Finset (Fin (d+1))} (p : (Hypercube (d+1)).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (axis : Fin (d+1)) (k : ℕ) (once : k < p.length ∧ ∀ j < p.length,
      (decide (axis ∈ p.getVert j) ≠ decide (axis ∈ p.getVert (j+1))) ↔ j = k) :
    (∃ s a b : Finset (Fin d), ∃ leftWalk : (Hypercube d).Walk s a, ∃ rightWalk : (Hypercube d).Walk s b,
      leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧ rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
      leftWalk.length = k ∧ rightWalk.length = p.length-(k+1) ∧ ∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s) := by
  obtain ⟨hk,changes⟩ := once
  let side (i : ℕ) := decide (axis ∈ p.getVert i)
  let L (i : ℕ) := (univ.filter fun j => axis.succAbove j ∈ p.getVert (k-i))
  let R (j : ℕ) := (univ.filter fun i => axis.succAbove i ∈ p.getVert (k+1+j))
  have flip : side k ≠ side (k+1) := (changes k hk).mpr rfl
  have step (i : ℕ) (h : i < p.length) (ne : i ≠ k) : side i = side (i+1) := by
    by_contra diff
    exact ne ((changes i h).mp diff)
  have left0 (i : ℕ) (bound : i ≤ k) : side i = side 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i (by omega) (by omega)).symm.trans (ih (by omega))
  have left (i : ℕ) : side (k-i) = side k := (left0 _ (by omega)).trans (left0 k (by omega)).symm
  have right (j : ℕ) (bound : j ≤ p.length-(k+1)) : side (k+1+j) = side (k+1) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step (k+1+j) (by omega) (by omega)).symm.trans (ih (by omega))
  have t := trace_of_path p hp hi
  have tl : (∀ i ≤ k, ∀ j ≤ k, L i = L j → i = j) ∧
      (∀ i ≤ k, ∀ j ≤ k, (Hypercube d).Adj (L i) (L j) ↔ i+1=j ∨ j+1=i) := by
    constructor
    · intro i bi j bj e
      have h := (same_face ((left i).trans (left j).symm)).2.mpr e
      have := t.1 (k-i) (by omega) (k-j) (by omega) h
      omega
    · intro i bi j bj
      dsimp only [L]
      rw [← (same_face ((left i).trans (left j).symm)).1,t.2 _ (by omega) _ (by omega)]
      omega
  have tr : (∀ i ≤ (p.length-(k+1)), ∀ j ≤ (p.length-(k+1)), R i = R j → i = j) ∧
      (∀ i ≤ (p.length-(k+1)), ∀ j ≤ (p.length-(k+1)), (Hypercube d).Adj (R i) (R j) ↔ i+1=j ∨ j+1=i) := by
    constructor
    · intro i bi j bj e
      have h := (same_face ((right i bi).trans (right j bj).symm)).2.mpr e
      have := t.1 (k+1+i) (by omega) (k+1+j) (by omega) h
      omega
    · intro i bi j bj
      dsimp only [R]
      rw [← (same_face ((right i bi).trans (right j bj).symm)).1,t.2 _ (by omega) _ (by omega)]
      omega
  have start : L 0 = R 0 := (opposite flip).mp (p.adj_getVert_succ hk)
  obtain ⟨l,lh,li,lenL,coverL⟩ := realize_trace tl
  obtain ⟨r,rh,ri,lenR,coverR⟩ := realize_trace tr
  refine ⟨L 0,L k,R (p.length-(k+1)),l,r.copy start.symm rfl,
    lh,li,by simpa using rh,copy_induced r _ _ ri,lenL,by simpa using lenR,?_⟩
  intro x xl xr
  obtain ⟨i,bi,ei⟩ := coverL x xl
  obtain ⟨j,bj,ej⟩ := coverR x (by simpa using xr)
  have diff : side (k-i) ≠ side (k+1+j) := by rw [left,right j bj]; exact flip
  have edge := (opposite diff).mpr (ei.trans ej.symm)
  have near := (t.2 (k-i) (by omega) (k+1+j) (by omega)).mp edge
  have zero : i = 0 := by omega
  exact ei.symm.trans (congrArg L zero)


/-- Shorten both ends of a long argument by taking its initial segment. -/
theorem takePath {d : ℕ} {a b : Finset (Fin d)} (p : (Hypercube d).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (n : ℕ) (hn : n ≤ p.length) :
    ∃ q : (Hypercube d).Walk a (p.getVert n), q.IsPath ∧ q.toSubgraph.IsInduced ∧
      q.length = n ∧ ∀ x ∈ q.support, x ∈ p.support := by
  have t := trace_of_path p hp hi
  have short : (∀ i ≤ n, ∀ j ≤ n, p.getVert i = p.getVert j → i = j) ∧
      (∀ i ≤ n, ∀ j ≤ n, (Hypercube d).Adj (p.getVert i) (p.getVert j) ↔ i+1=j ∨ j+1=i) :=
    ⟨fun i hi j hj => t.1 i (hi.trans hn) j (hj.trans hn),
     fun i hi j hj => t.2 i (hi.trans hn) j (hj.trans hn)⟩
  obtain ⟨q,hq,qi,len,cover⟩ := realize_trace short
  have start : p.getVert 0 = a := p.getVert_zero
  refine ⟨q.copy start rfl,by simpa using hq,copy_induced q _ _ qi,by simpa using len,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := cover x (by simpa using hx)
  exact p.getVert_mem_support j

/-- An omitted coordinate projects the whole path into one d-dimensional face. -/
theorem omitted {d : ℕ} {a b : Finset (Fin (d+1))} (p : (Hypercube (d+1)).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (axis : Fin (d+1))
    (h : ¬ ∃ j, (j < p.length ∧ decide (axis ∈ p.getVert j) ≠ decide (axis ∈ p.getVert (j+1)))) : (∃ s a b : Finset (Fin d), ∃ leftWalk : (Hypercube d).Walk s a, ∃ rightWalk : (Hypercube d).Walk s b,
      leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧ rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
      leftWalk.length = p.length ∧ rightWalk.length = 0 ∧ ∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s) := by
  let v (i : ℕ) := (univ.filter fun j => axis.succAbove j ∈ p.getVert i)
  have same (i : ℕ) (bound : i ≤ p.length) :
      decide (axis ∈ p.getVert i) = decide (axis ∈ p.getVert 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have step : decide (axis ∈ p.getVert i) = decide (axis ∈ p.getVert (i+1)) :=
        by_contra (fun ne => h ⟨i,by omega,ne⟩)
      exact step.symm.trans (ih (by omega))
  have t := trace_of_path p hp hi
  have tt : (∀ i ≤ p.length, ∀ j ≤ p.length, v i = v j → i = j) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, (Hypercube d).Adj (v i) (v j) ↔ i+1=j ∨ j+1=i) := by
    constructor
    · intro i hi j hj eqn
      exact t.1 i hi j hj ((same_face ((same i hi).trans (same j hj).symm)).2.mpr eqn)
    · intro i hi j hj
      exact (same_face ((same i hi).trans (same j hj).symm)).1.symm.trans (t.2 i hi j hj)
  obtain ⟨q,hq,qi,len,_⟩ := realize_trace tt
  refine ⟨v 0,v p.length,v 0,q,.nil,hq,qi,by simp,?_,len,rfl,?_⟩
  · intro u hu w hw hadj
    have eu : u = v 0 := by
      have := ((Walk.nil : (Hypercube d).Walk (v 0) (v 0)).mem_verts_toSubgraph).mp hu
      simpa using this
    have ew : w = v 0 := by
      have := ((Walk.nil : (Hypercube d).Walk (v 0) (v 0)).mem_verts_toSubgraph).mp hw
      simpa using this
    exact False.elim (hadj.ne (eu.trans ew.symm))
  · intro x _ hx
    simpa using hx


end SnakeInBoxH3Split

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1
open SnakeInBoxH3Split SimpleGraph SnakeInBox

/-- The maximum combined length of two induced seven-cube paths starting together
and otherwise disjoint is at most 97. This is one below the sum of the two arms that a
single crossing of one axis produces out of an induced path of length 99 in the
eight-cube, so it excludes exactly that case. -/
def H1 : Prop := ∀ u v : ℕ, (∃ s a b : Finset (Fin 7), ∃ leftWalk : (Hypercube 7).Walk s a, ∃ rightWalk : (Hypercube 7).Walk s b,
      leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧ rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
      leftWalk.length = u ∧ rightWalk.length = v ∧ ∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s) → u+v ≤ 97

/-- The remaining eight-dimensional case uses every axis at least twice. -/
def H2 : Prop :=
  ∀ {a b : Finset (Fin 8)} (p : (Hypercube 8).Walk a b), p.IsPath → p.toSubgraph.IsInduced →
    p.length = 99 → (∀ i : Fin 8, ∃ j k, j ≠ k ∧ (j < p.length ∧ decide (i ∈ p.getVert j) ≠ decide (i ∈ p.getVert (j+1))) ∧ (k < p.length ∧ decide (i ∈ p.getVert k) ≠ decide (i ∈ p.getVert (k+1)))) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1.H3 := by
  intro pairing core
  apply csSup_le'
  rintro n ⟨_,hi,a,b,p,hp,rfl,rfl⟩
  by_contra! tooLong
  obtain ⟨q,hq,qi,len,_⟩ := SnakeInBoxH3Split.takePath p hp hi 99 (by omega)
  apply core q hq qi len
  intro axis
  by_contra noTwo
  by_cases has : ∃ j, (j < q.length ∧ decide (axis ∈ q.getVert j) ≠ decide (axis ∈ q.getVert (j+1)))
  · obtain ⟨k,hk⟩ := has
    have once : k < q.length ∧ ∀ j < q.length,
      (decide (axis ∈ q.getVert j) ≠ decide (axis ∈ q.getVert (j+1))) ↔ j = k := by
      refine ⟨hk.1,?_⟩
      intro j hj
      constructor
      · intro diff
        by_contra ne
        exact noTwo ⟨j,k,ne,⟨hj,diff⟩,hk⟩
      · rintro rfl
        exact hk.2
    have small := pairing _ _ (SnakeInBoxH3Split.split_at q hq qi axis k once)
    have := hk.1
    omega
  · have small := pairing _ _ (SnakeInBoxH3Split.omitted q hq qi axis has)
    omega

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1


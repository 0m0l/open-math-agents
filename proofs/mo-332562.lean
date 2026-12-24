import OMAStatements.S_mo_332562
import Mathlib

-- Problem: mo-332562
-- Upstream: https://mathoverflow.net/questions/332562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_332562
open OMA.S_mo_332562 TileColor Finset

lemma boolSum {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by simp

lemma total {V : Type} [Fintype V] (c : V → TileColor) :
    redCount c + nonRedCount c = Fintype.card V := by
  simpa [redCount,nonRedCount] using (card_filter_add_card_filter_not (s := univ) (fun x => c x = red))

lemma triangle {V : Type} {a : V → V → Prop} {c : V → TileColor}
    (h : IsProper3Coloring a c) (x y z : V) (t : IsTriangle a x y z) :
    indRed c x + indRed c y + indRed c z = 1 := by
  have p := h _ _ t.1
  have q := h _ _ t.2.1
  have r := h _ _ t.2.2
  unfold indRed
  generalize c x = X, c y = Y, c z = Z at *
  cases X <;> cases Y <;> cases Z <;> simp_all

lemma five {V : Type} {a : V → V → Prop} {c : V → TileColor}
    (h : IsProper3Coloring a c) (x y z w v : V) (t : IsFiveCycle a x y z w v) :
    1 ≤ indRed c x + indRed c y + indRed c z + indRed c w + indRed c v ∧
    indRed c x + indRed c y + indRed c z + indRed c w + indRed c v ≤ 2 := by
  have p := h _ _ t.1
  have q := h _ _ t.2.1
  have r := h _ _ t.2.2.1
  have s := h _ _ t.2.2.2.1
  have u := h _ _ t.2.2.2.2
  unfold indRed
  generalize c x = X, c y = Y, c z = Z, c w = W, c v = U at *
  cases X <;> cases Y <;> try contradiction
  all_goals cases Z <;> try contradiction
  all_goals cases W <;> try contradiction
  all_goals cases U <;> first | contradiction | decide

section
variable {V : Type} [Fintype V] [DecidableEq V] {a : V → V → Prop} [DecidableRel a]
  {c : V → TileColor}

def gap (a : V → V → Prop) [DecidableRel a] (c : V → TileColor) :=
  (univ : Finset (V × V)).filter fun e => a e.1 e.2 ∧ c e.1 ≠ red ∧ c e.2 ≠ red

lemma countEdges (g : Is4Regular a) (h : IsProper3Coloring a c) :
    8 * redCount c + (gap a c).card = 4 * Fintype.card V := by
  let E := (univ : Finset (V × V)).filter fun e => a e.1 e.2
  let R := E.filter fun e => c e.1 = red
  let S := E.filter fun e => c e.2 = red
  have deg (U : Finset V) :
      ((U ×ˢ (univ : Finset V)).filter fun e => a e.1 e.2).card = U.card * 4 := by
    rw [← boolSum, sum_product]
    simp [sum_boole, g.2.2]
  have e : E.card = Fintype.card V * 4 := by simpa [E] using deg univ
  have r : R.card = redCount c * 4 := by
    rw [redCount, ← deg]
    congr 1
    ext
    simp [R,E,and_comm]
  have s : S.card = R.card := by
    apply card_bij' (fun x _ => x.swap) (fun x _ => x.swap)
    · simp
    · simp
    · simp [R,S,E]
      exact fun x y h₁ h₂ => ⟨g.2.1 _ _ h₁,h₂⟩
    · simp [R,S,E]
      exact fun x y h₁ h₂ => ⟨g.2.1 _ _ h₁,h₂⟩
  have d : Disjoint R S := by
    simp only [disjoint_left, R,S,E,mem_filter,mem_univ,true_and]
    exact fun x hx hy => h _ _ hx.1 (hx.2.trans hy.2.symm)
  have f : E = R ∪ S ∪ gap a c := by
    ext
    simp [R,S,E,gap]
    tauto
  have j : Disjoint (R ∪ S) (gap a c) := by
    simp [disjoint_left,R,S,E,gap]
    grind
  rw [f,card_union_of_disjoint j,card_union_of_disjoint d] at e
  omega

lemma incidences (g : Is4Regular a) (h : IsProper3Coloring a c)
    (L : List (V × V × V)) (t : ∀ x ∈ L, IsTriangle a x.1 x.2.1 x.2.2) :
    2 * L.length ≤ ∑ e ∈ gap a c, (L.filter fun x => triHasEdge x e.1 e.2).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨i,j,k⟩ := x
    have H : IsTriangle a i j k := t (i,j,k) (by simp)
    have A := triangle h i j k H
    have pair (u v : V) (b : a u v) (p : c u ≠ red) (q : c v ≠ red)
        (m : triHasEdge (i,j,k) u v) (n : triHasEdge (i,j,k) v u) :
        2 ≤ ((gap a c).filter fun e => triHasEdge (i,j,k) e.1 e.2).card := by
      have ne : u ≠ v := by rintro rfl; exact g.1 _ b
      have sub : ({(u,v),(v,u)} : Finset (V × V)) ⊆
          (gap a c).filter fun e => triHasEdge (i,j,k) e.1 e.2 := by
        intro e he
        simp only [mem_insert,mem_singleton] at he
        rcases he with rfl | rfl <;> simp [gap,b,p,q,m,n,g.2.1 _ _ b]
      simpa [ne] using card_le_card sub
    have two : 2 ≤ ((gap a c).filter fun e => triHasEdge (i,j,k) e.1 e.2).card := by
      unfold indRed at A
      by_cases p : c i = red
      · apply pair j k H.2.1 <;> (simp [triHasEdge] <;> grind)
      by_cases q : c j = red
      · apply pair k i H.2.2 _ p <;> (simp [triHasEdge] <;> grind)
      apply pair i j H.1 p q <;> simp [triHasEdge]
    specialize ih fun y hy => t y (by simp [hy])
    rw [← boolSum] at two
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    refine (Nat.add_le_add ih two).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    simp only [List.filter_cons]
    split <;> simp

end

section
variable {k : ℕ} {a : (Fin 5 × Fin k) → (Fin 5 × Fin k) → Prop}
  {c : Fin 5 × Fin k → TileColor}

def col (c : Fin 5 × Fin k → TileColor) (i : Fin k) :=
  ∑ s : Fin 5, indRed c (s,i)

lemma columns : redCount c = ∑ i, col c i := by
  unfold redCount col indRed
  rw [← boolSum, Fintype.sum_prod_type, sum_comm]

lemma shift (i : Fin k) : ∑ s : Fin 5, indRed c (s+1,i) = col c i :=
  Fintype.sum_equiv (Equiv.addRight 1) _ (fun s => indRed c (s,i)) (by simp)

lemma edgeBound (h : IsProper3Coloring a c) (i j : Fin k) (d : Fin 5)
    (e : ∀ s, a (s,i) (s+d,j)) : col c i + col c j ≤ 5 := by
  have eq : ∑ s : Fin 5, indRed c (s+d,j) = col c j :=
    Fintype.sum_equiv (Equiv.addRight d) _ (fun s => indRed c (s,j)) (by simp)
  rw [← eq, col, ← sum_add_distrib]
  calc
    _ ≤ ∑ _s : Fin 5, 1 := by
      apply sum_le_sum
      intro s _
      have p := h _ _ (e s)
      unfold indRed
      split_ifs <;> grind
    _ = _ := by simp

lemma triBound (h : IsProper3Coloring a c) (i j l : Fin k) (d : Fin 5)
    (e : ∀ s, IsTriangle a (s,i) (s,j) (s+d,l)) :
    col c i + col c j + col c l = 5 := by
  have eq : ∑ s : Fin 5, indRed c (s+d,l) = col c l :=
    Fintype.sum_equiv (Equiv.addRight d) _ (fun s => indRed c (s,l)) (by simp)
  have f := sum_congr (s₁ := univ) rfl (fun s _ => triangle h _ _ _ (e s))
  simp only [sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at f
  exact f

lemma center [NeZero k] (h : IsProper3Coloring a c)
    (e : ∀ s : Fin 5, a (s,0) (s+1,0)) : 1 ≤ col c 0 ∧ col c 0 ≤ 2 := by
  have p := five h (0,0) (1,0) (2,0) (3,0) (4,0) ⟨e 0,e 1,e 2,e 3,e 4⟩
  simpa [col,Fin.sum_univ_succ,add_assoc] using p

lemma odd [NeZero k] (e : ∀ s : Fin 5, a (s,0) (s+1,0)) :
    ¬ ∃ b, IsProper2Coloring a b := by
  rintro ⟨b,h⟩
  have f (i : Fin 5) : b (i,0) ≠ b (i+1,0) := h _ _ (e i)
  have p : b (0,0) ≠ b (1,0) := f 0
  have q : b (1,0) ≠ b (2,0) := f 1
  have r : b (2,0) ≠ b (3,0) := f 2
  have t : b (3,0) ≠ b (4,0) := f 3
  have u : b (4,0) ≠ b (0,0) := f 4
  generalize b (0,0) = A, b (1,0) = B, b (2,0) = C, b (3,0) = D, b (4,0) = E at *
  cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> contradiction

lemma witness (E : List (Fin 5 × Fin k × Fin k))
    (p : ∀ e ∈ E, ∀ s : Fin 5, c (s,e.2.1) ≠ c (s+e.1,e.2.2)) :
    IsProper3Coloring (rotAdj E) c := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  simp [rotAdj] at h
  obtain ⟨d,x,y,m,h⟩ := h
  rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩
  · exact p _ m _
  · exact (p _ m _).symm

end

def paint4 (v : Fin 5 × Fin 4) : TileColor :=
  ![![blue, green, red, blue], ![green, red, blue, red], ![red, green, blue, red], ![blue, green, red, green], ![green, red, blue, red]] v.1 v.2

lemma good4 : IsProper3Coloring p3Level2Adj paint4 := by
  unfold p3Level2Adj
  apply witness
  decide

lemma size4 : redCount paint4 = 8 := by
  rw [columns]
  decide

lemma ring4 (s : Fin 5) : p3Level2Adj (s,0) (s+1,0) := by
  unfold p3Level2Adj rotAdj
  simp

lemma bound4 (c : Fin 5 × Fin 4 → TileColor) (h : IsProper3Coloring p3Level2Adj c) :
    redCount c ≤ 8 := by
  have hc := center h ring4
  have tri0 := triBound h 0 1 2 0 (by intro s; simp [IsTriangle,p3Level2Adj,rotAdj])
  have edge0 := edgeBound h 2 3 0 (by intro s; simp [p3Level2Adj,rotAdj])
  have edge1 := edgeBound h 3 1 1 (by intro s; simp [p3Level2Adj,rotAdj])
  rw [columns]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change col c 0 + (col c 1 + (col c 2 + (col c 3))) ≤ 8
  omega

def paint12 (v : Fin 5 × Fin 12) : TileColor :=
  ![![blue, green, blue, red, blue, green, green, blue, blue, red, red, blue], ![red, blue, red, green, red, blue, blue, red, red, blue, green, red], ![green, blue, green, red, blue, green, red, green, blue, red, red, blue], ![red, blue, green, red, blue, green, green, green, blue, red, red, blue], ![green, red, red, blue, red, green, green, red, red, blue, blue, red]] v.1 v.2

lemma good12 : IsProper3Coloring p3Level3Adj paint12 := by
  unfold p3Level3Adj
  apply witness
  decide +kernel

lemma size12 : redCount paint12 = 23 := by
  rw [columns]
  decide

lemma ring12 (s : Fin 5) : p3Level3Adj (s,0) (s+1,0) := by
  unfold p3Level3Adj rotAdj
  simp

lemma bound12 (c : Fin 5 × Fin 12 → TileColor) (h : IsProper3Coloring p3Level3Adj c) :
    redCount c ≤ 23 := by
  have hc := center h ring12
  have tri0 := triBound h 0 1 0 1 (by intro s; simp [IsTriangle,p3Level3Adj,rotAdj])
  have tri1 := triBound h 3 4 5 0 (by intro s; simp [IsTriangle,p3Level3Adj,rotAdj])
  have tri2 := triBound h 5 8 10 0 (by intro s; simp [IsTriangle,p3Level3Adj,rotAdj])
  have tri3 := triBound h 4 6 2 1 (by intro s; simp [IsTriangle,p3Level3Adj,rotAdj])
  have tri4 := triBound h 6 11 7 1 (by intro s; simp [IsTriangle,p3Level3Adj,rotAdj])
  have edge0 := edgeBound h 1 3 0 (by intro s; simp [p3Level3Adj,rotAdj])
  have edge1 := edgeBound h 1 2 1 (by intro s; simp [p3Level3Adj,rotAdj])
  have edge2 := edgeBound h 2 3 0 (by intro s; simp [p3Level3Adj,rotAdj])
  have edge3 := edgeBound h 7 9 0 (by intro s; simp [p3Level3Adj,rotAdj])
  have edge4 := edgeBound h 8 9 0 (by intro s; simp [p3Level3Adj,rotAdj])
  have edge5 := edgeBound h 10 11 0 (by intro s; simp [p3Level3Adj,rotAdj])
  rw [columns]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change col c 0 + (col c 1 + (col c 2 + (col c 3 + (col c 4 + (col c 5 + (col c 6 + (col c 7 + (col c 8 + (col c 9 + (col c 10 + (col c 11))))))))))) ≤ 23
  omega

def paint2 (v : Fin 5 × Fin 2) : TileColor :=
  ![![blue, green], ![red, blue], ![green, red], ![blue, red], ![green, red]] v.1 v.2

lemma good2 : IsProper3Coloring p2SunAceAdj paint2 := by
  unfold p2SunAceAdj
  apply witness
  decide

lemma size2 : redCount paint2 = 4 := by
  rw [columns]
  decide

lemma ring2 (s : Fin 5) : p2SunAceAdj (s,0) (s+1,0) := by
  unfold p2SunAceAdj rotAdj
  simp

lemma bound2 (c : Fin 5 × Fin 2 → TileColor) (h : IsProper3Coloring p2SunAceAdj c) :
    redCount c ≤ 4 := by
  have hc := center h ring2
  have tri0 := triBound h 0 1 0 1 (by intro s; simp [IsTriangle,p2SunAceAdj,rotAdj])
  rw [columns]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change col c 0 + (col c 1) ≤ 4
  omega

end OMA.Aux_mo_332562

open OMA.Aux_mo_332562 OMA.S_mo_332562 TileColor Finset

theorem OMA.solution : type_of% @OMA.S_mo_332562.main := by
  refine ⟨⟨?_,?_,?_⟩,?_,⟨odd ring4,?_,?_⟩,⟨odd ring12,?_,?_⟩,⟨odd ring2,?_,?_,?_⟩⟩
  · intro V _ _ a _ g c h
    have e := countEdges g h
    have t := total c
    refine ⟨by omega,?_,?_⟩
    · intro eq
      have z : gap a c = ∅ := card_eq_zero.mp (by omega)
      refine ⟨fun v => decide (c v = red),?_,by simp⟩
      intro u v b
      have m : (u,v) ∉ gap a c := by simp [z]
      simp [gap,b] at m
      have n := h _ _ b
      simp
      grind
    · rintro ⟨d,p,q⟩
      have z : gap a c = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨u,v⟩ m
        simp [gap] at m
        have x := mt (q u).mp m.2.1
        have y := mt (q v).mp m.2.2
        exact p _ _ m.1 ((Bool.eq_false_iff.mpr x).trans (Bool.eq_false_iff.mpr y).symm)
      rw [z,card_empty] at e
      omega
  · intro V a c h
    exact ⟨triangle h,five h⟩
  · intro V _ _ a _ g L t m c h
    have e := countEdges g h
    have b := incidences g h L t
    have f : (∑ x ∈ gap a c, (L.filter fun y => triHasEdge y x.1 x.2).length) ≤
        ∑ _x ∈ gap a c, 2 := by
      apply sum_le_sum
      intro x hx
      exact m _ _ (mem_filter.mp hx).2.1
    simp only [sum_const,smul_eq_mul] at f
    omega
  · intro n
    induction n with
    | zero => norm_num [penroseCounts]
    | succ n ih =>
      simp only [penroseCounts] at *
      refine ⟨?_,by omega,by omega⟩
      push_cast
      linear_combination ih.1
  · refine ⟨paint4,good4,size4,?_⟩
    have e := total paint4
    rw [size4] at e
    simp at e
    omega
  · intro c h
    have e := total c
    simp at e
    have b := bound4 c h
    omega
  · refine ⟨paint12,good12,size12,?_⟩
    have e := total paint12
    rw [size12] at e
    simp at e
    omega
  · intro c h
    have e := total c
    simp at e
    have b := bound12 c h
    omega
  · refine ⟨univ ×ˢ ({1} : Finset (Fin 2)),?_,by simp⟩
    simp [IsIndependentSet,p2SunAceAdj,rotAdj]
  · refine ⟨paint2,good2,size2,?_⟩
    have e := total paint2
    rw [size2] at e
    simp at e
    omega
  · intro c h
    have e := total c
    simp at e
    have b := bound2 c h
    omega

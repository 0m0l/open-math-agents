import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3
-- Credit: @pankajarm
/-!
# Six arc-disjoint cycles in a loopless 3-diregular digraph

The degree-three proof uses two earlier upstream arguments. The Hall
matching, splitting and lifting lemmas come from @Deldor14's reduction R3
(e742db728a7ad129ecb7782b533dff06b9d1313a). The degree-two case is
@zxcipo753's argument from PR 284661, reproduced here because its lemmas
are private. The original formalization is by @LAPRAI.

Split off a vertex unless Hall fails everywhere. Three distinct digons
missing the same vertex leave a balanced graph of degree three there.
If every vertex lies on exactly one digon, use the degree-two result on
the remainder. Otherwise choose a vertex on no digon. Its Hall obstruction
forces a complete 2-by-2 block whose four endpoints all lie on digons.
Two digons cannot cover this block and a second one without forcing more.
-/

namespace PackThree
open Finset Function OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical

-- Splitting machinery from @Deldor14, R3.
section
variable {V : Type} [Fintype V] {G : Digraph V}

-- A lifted cycle can revisit the split vertex. Extract a simple cycle
-- inside its own support, so distinct supports stay disjoint.
private theorem extractCycle (loop : ∀ x, ¬ G.Adj x x) (R : V → V → Prop)
    (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have next : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y,h⟩ := x.property
    exact ⟨⟨y,step _ _ h⟩,h⟩
  choose f hf using next
  obtain ⟨x,hx⟩ := start
  let a : S := ⟨x,hx⟩
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases h.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,l,e⟩ := rep
  let b := f^[i] a
  have per : IsPeriodicPt f (j-i) b := by
    change f^[j-i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply, Nat.sub_add_cancel l.le,e]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra h
    have fix : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have z := hf b
    rw [fix] at z
    exact loop _ (sub _ _ z)
  let c : Fin m → V := fun t => (f^[t.val] b).val
  have edges : ∀ t, R (c t) (c (finRotate m t)) := by
    intro t
    have : NeZero m := ⟨by omega⟩
    have rot : (finRotate m t).val = (t.val+1)%m := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one']
      exact (Nat.add_mod_mod _ _ _)
    change R (f^[t.val] b).val (f^[(finRotate m t).val] b).val
    rw [rot, show f^[(t.val+1)%m] b = f^[t.val+1] b from iterate_mod_minimalPeriod_eq,
      iterate_succ_apply']
    exact hf _
  refine ⟨m,c,⟨two,?_,fun t => sub _ _ (edges t)⟩,?_⟩
  · intro s t eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp (Subtype.ext eq))
  · rintro p ⟨t,rfl⟩
    exact edges t

private theorem liftPacking (v : V) (M : V → V → Prop)
    (loop : ∀ x, ¬ G.Adj x x)
    (legs : ∀ x y, M x y → G.Adj x v ∧ G.Adj v y)
    (row : ∀ x y z, M x y → M x z → y = z)
    (col : ∀ x y z, M x z → M y z → x = y)
    (D : Digraph {x : V // x ≠ v})
    (expand : ∀ a b, D.Adj a b → G.Adj a.val b.val ∨ M a.val b.val)
    {t : ℕ} (len : Fin t → ℕ) (cyc : ∀ j, Fin (len j) → {x : V // x ≠ v})
    (ok : ∀ j, IsDirectedCycle D (cyc j))
    (dis : ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))) :
    ∃ (l : Fin t → ℕ) (c : ∀ j, Fin (l j) → V),
      (∀ j, IsDirectedCycle G (c j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j)) := by
  let W := {x : V // x ≠ v}
  let E := fun (a b : W) (x y : V) =>
    (x = a.val ∧ y = b.val ∧ G.Adj x y) ∨
    (M a.val b.val ∧ ((x = a.val ∧ y = v) ∨ (x = v ∧ y = b.val)))
  have unique : ∀ (a b c d : W) x y, E a b x y → E c d x y → a = c ∧ b = d := by
    intro a b c d x y h g
    by_cases xv : x = v
    · subst x
      simp only [E, Ne.symm a.property, Ne.symm c.property, false_and,
        false_or, true_and] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : b = d := Subtype.ext eq
      subst d
      exact ⟨Subtype.ext (col _ _ _ ma mc),rfl⟩
    by_cases yv : y = v
    · subst y
      simp only [E, Ne.symm b.property, Ne.symm d.property, false_and, and_false,
        false_or, and_true, xv, or_false] at h g
      obtain ⟨ma,rfl⟩ := h
      obtain ⟨mc,eq⟩ := g
      have e : a = c := Subtype.ext eq
      subst c
      exact ⟨rfl,Subtype.ext (row _ _ _ ma mc)⟩
    simp only [E,xv,yv,false_and,and_false,or_false] at h g
    exact ⟨Subtype.ext (h.1.symm.trans g.1),Subtype.ext (h.2.1.symm.trans g.2.1)⟩
  let R := fun (j : Fin t) (x y : V) =>
    ∃ a b : W, (a,b) ∈ arcSet (cyc j) ∧ E a b x y
  have one : ∀ j, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R j p.1 p.2 := by
    intro j
    have beginAt : ∀ i : Fin (len j), ∃ z, R j (cyc j i).val z := by
      intro i
      let k := finRotate (len j) i
      rcases expand _ _ ((ok j).2.2 i) with e|e
      · exact ⟨_,_,_,⟨i,rfl⟩,Or.inl ⟨rfl,rfl,e⟩⟩
      · exact ⟨v,cyc j i,cyc j k,⟨i,rfl⟩,Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
    apply extractCycle loop (R j)
    · rintro x y ⟨a,b,_,h⟩
      rcases h with h | ⟨m,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact h.2.2
      · exact (legs _ _ m).1
      · exact (legs _ _ m).2
    · have h := (ok j).1
      exact ⟨_,beginAt ⟨0,by omega⟩⟩
    · rintro x y ⟨a,b,ab,h⟩
      have endAt : ∃ z, R j b.val z := by
        obtain ⟨i,hi⟩ := ab
        have eq : cyc j (finRotate (len j) i) = b := congrArg Prod.snd hi
        rw [← eq]
        exact beginAt _
      rcases h with h | ⟨m,l|l⟩
      · exact h.2.1.symm ▸ endAt
      · rw [l.2]
        exact ⟨b.val,a,b,ab,Or.inr ⟨m,Or.inr ⟨rfl,rfl⟩⟩⟩
      · exact l.2.symm ▸ endAt
  choose l c hc using one
  refine ⟨l,c,fun j => (hc j).1,?_⟩
  intro i j ij
  apply Set.disjoint_left.mpr
  intro p pi pj
  obtain ⟨a,b,ab,h⟩ := (hc i).2 p pi
  obtain ⟨d,e,de,g⟩ := (hc j).2 p pj
  obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ _ h g
  exact Set.disjoint_left.mp (dis i j ij) ab de

-- Map the new neighbor back to v and keep every old neighbor fixed.
private theorem replaceDegree [DecidableEq V] (v : V) (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] (legal : ∀ y, Q y → y ≠ v ∧ ¬ P y)
    (existsQ : P v ↔ ∃ y, Q y) (uniq : ∀ y z, Q y → Q z → y = z) :
    (univ.filter fun y : {x : V // x ≠ v} => P y.val ∨ Q y.val).card =
      (univ.filter P).card := by
  refine card_bij (fun y _ => if Q y.val then v else y.val) ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    split
    · exact existsQ.mpr ⟨_,by assumption⟩
    · exact ((mem_filter.mp hy).2).resolve_right (by assumption)
  · intro y _ z _ eq
    apply Subtype.ext
    split at eq <;> split at eq
    · exact uniq _ _ (by assumption) (by assumption)
    · exact (z.property eq.symm).elim
    · exact (y.property eq).elim
    · exact eq
  · intro y hy
    have py := (mem_filter.mp hy).2
    by_cases h : y = v
    · subst y
      obtain ⟨z,hz⟩ := existsQ.mp py
      exact ⟨⟨z,(legal _ hz).1⟩,mem_filter.mpr ⟨mem_univ _,Or.inr hz⟩,if_pos hz⟩
    · have hq : ¬ Q y := fun q => (legal y q).2 py
      exact ⟨⟨y,h⟩,mem_filter.mpr ⟨mem_univ _,Or.inl py⟩,if_neg hq⟩

-- A failed matching gives a rectangle in the adjacency matrix with
-- more than k rows and columns in total, allowing diagonal entries.
private theorem pairing [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (k : ℕ)
    (ho : (univ.filter fun w => G.Adj v w).card = k)
    (hi : (univ.filter fun w => G.Adj w v).card = k)
    (noRect : ¬ ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) :
    ∃ M : V → V → Prop,
      (∀ a b, M a b → G.Adj a v ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b) ∧
      (∀ a, G.Adj a v → ∃ b, M a b) ∧ (∀ b, G.Adj v b → ∃ a, M a b) ∧
      (∀ x y z, M x y → M x z → y = z) ∧ (∀ x y z, M x z → M y z → x = y) := by
  let I := univ.filter fun w => G.Adj w v
  let O := univ.filter fun w => G.Adj v w
  let T := fun a : I => O.filter fun b => a.val ≠ b ∧ ¬ G.Adj a.val b
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion T).card := by
    intro S
    by_contra bad
    have sub : S.biUnion T ⊆ O := by
      intro b hb
      obtain ⟨a,_,t⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp t).1
    apply noRect
    refine ⟨S.image Subtype.val,O \ S.biUnion T,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp x.property).2
    · intro b hb
      exact (mem_filter.mp (mem_sdiff.mp hb).1).2
    · rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub]
      have h : O.card = k := ho
      omega
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨ob,nb⟩ := mem_sdiff.mp hb
      by_contra! h
      exact nb (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ob,h⟩⟩)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have onto : univ.image f = O := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp (hf x)).1
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      exact le_of_eq (ho.trans hi.symm)
  refine ⟨fun a b => ∃ x : I, x.val = a ∧ f x = b,?_,?_,?_,?_,?_⟩
  · rintro a b ⟨x,rfl,rfl⟩
    obtain ⟨o,other⟩ := mem_filter.mp (hf x)
    exact ⟨(mem_filter.mp x.property).2,(mem_filter.mp o).2,other⟩
  · intro a ha
    let x : I := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨f x,x,rfl,rfl⟩
  · intro b hb
    have mem : b ∈ O := mem_filter.mpr ⟨mem_univ _,hb⟩
    rw [← onto] at mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    exact ⟨a.val,a,rfl,rfl⟩
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
    exact congrArg f (Subtype.ext e.symm)
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,rfl,e⟩
    exact congrArg Subtype.val (inj e.symm)

end

-- The degree-two result from @zxcipo753, PR 284661.
section Basic

private theorem rot_val (m : ℕ) (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  rcases m with _ | n
  · exact i.elim0
  · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Following arcs of a relation `R` inside a loopless digraph closes up into a directed cycle
all of whose arcs satisfy `R`. -/
private theorem extract {V : Type} [Fintype V] (G : Digraph V) (loop : ∀ x, ¬ G.Adj x x)
    (R : V → V → Prop) (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have nx : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y, h⟩ := x.property
    exact ⟨⟨y, step _ _ h⟩, h⟩
  choose f hf using nx
  obtain ⟨x0, hx0⟩ := start
  let v0 : S := ⟨x0, hx0⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Function.periodicPts f := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] v0)
    have key : ∀ a b : ℕ, a < b → f^[a] v0 = f^[b] v0 → ∃ x, x ∈ Function.periodicPts f := by
      intro a b c h
      refine ⟨f^[a] v0, b - a, by omega, ?_⟩
      show f^[b - a] (f^[a] v0) = f^[a] v0
      rw [← Function.iterate_add_apply, show b - a + a = b by omega, ← h]
    rcases lt_or_gt_of_ne hab with c | c
    · exact key a b c h
    · exact key b a c h.symm
  have pos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have two : 2 ≤ Function.minimalPeriod f x := by
    by_contra c
    have h1 : Function.minimalPeriod f x = 1 := by omega
    have h2 : f x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1
    have h3 := hf x
    rw [h2] at h3
    exact loop _ (sub _ _ h3)
  have arc : ∀ i : Fin (Function.minimalPeriod f x),
      (f^[(finRotate (Function.minimalPeriod f x) i).val] x) = f (f^[i.val] x) := by
    intro i
    rw [← Function.iterate_succ_apply' f, rot_val, Function.iterate_mod_minimalPeriod_eq]
  refine ⟨Function.minimalPeriod f x, fun i => (f^[i.val] x).val, ⟨two, ?_, ?_⟩, ?_⟩
  · intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (Subtype.ext h))
  · intro i
    show G.Adj (f^[i.val] x).val (f^[(finRotate _ i).val] x).val
    rw [arc]
    exact sub _ _ (hf _)
  · rintro p ⟨i, rfl⟩
    show R (f^[i.val] x).val (f^[(finRotate _ i).val] x).val
    rw [arc]
    exact hf _

/-- A directed cycle leaves each vertex along at most one arc. -/
private theorem out_unique {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w w' : V} (h : (x, w) ∈ arcSet c) (h' : (x, w') ∈ arcSet c) :
    w = w' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  simp only [Prod.mk.injEq] at hi hj
  have : i = j := hc.2.1 (hi.1.trans hj.1.symm)
  subst this
  exact hi.2.symm.trans hj.2

/-- A directed cycle enters each vertex along at most one arc. -/
private theorem in_unique {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w w' : V} (h : (w, x) ∈ arcSet c) (h' : (w', x) ∈ arcSet c) :
    w = w' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  simp only [Prod.mk.injEq] at hi hj
  have : i = j := (finRotate m).injective (hc.2.1 (hi.2.trans hj.2.symm))
  subst this
  exact hi.1.symm.trans hj.1

/-- A vertex with an out-arc on a cycle lies on it, and then also has an in-arc on it. -/
private theorem in_of_out {V : Type} {m : ℕ} {c : Fin m → V} {x w : V}
    (h : (x, w) ∈ arcSet c) : ∃ u, (u, x) ∈ arcSet c := by
  obtain ⟨i, hi⟩ := h
  simp only [Prod.mk.injEq] at hi
  refine ⟨c ((finRotate m).symm i), (finRotate m).symm i, ?_⟩
  show (c _, c (finRotate m ((finRotate m).symm i))) = _
  rw [Equiv.apply_symm_apply, hi.1]

/-- An out-neighbourhood of size two minus at most one blocked arc is nonempty. -/
private theorem free_of_two {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (y : V) (hy : (Finset.univ.filter (fun w => G.Adj y w)).card = 2)
    (B : V → Prop) (hB : ∀ w w', B w → B w' → w = w') : ∃ z, G.Adj y z ∧ ¬ B z := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hy
  have ha : G.Adj y a := (Finset.mem_filter.1 (by rw [he]; simp)).2
  have hb : G.Adj y b := (Finset.mem_filter.1 (by rw [he]; simp)).2
  by_cases h : B a
  · exact ⟨b, hb, fun h' => hab (hB _ _ h h')⟩
  · exact ⟨a, ha, h⟩

/-- A cycle of length `m` in `V` has `m ≤ |V|`. -/
private theorem len_le {V : Type} [Fintype V] {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : m ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective c hc.2.1

/-- In a loopless digraph with all outdegrees `2`, some directed cycle misses a vertex. -/
private theorem short_cycle {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (loop : ∀ v, ¬ G.Adj v v)
    (out : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 2) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧ ∃ x, x ∉ Set.range c := by
  obtain ⟨m, c, hc, -⟩ := extract G loop G.Adj (fun _ _ h => h)
    (by
      obtain ⟨v⟩ := (inferInstance : Nonempty V)
      obtain ⟨z, hz, -⟩ := free_of_two G v (out v) (fun _ => False) (fun _ _ h => h.elim)
      exact ⟨v, z, hz⟩)
    (fun _ y _ => by
      obtain ⟨z, hz, -⟩ := free_of_two G y (out y) (fun _ => False) (fun _ _ h => h.elim)
      exact ⟨z, hz⟩)
  by_cases hs : ∃ x, x ∉ Set.range c
  · exact ⟨m, c, hc, hs⟩
  push Not at hs
  have hm2 : 2 ≤ m := hc.1
  let i0 : Fin m := ⟨0, by omega⟩
  -- the second out-neighbour of `c 0`
  obtain ⟨b, hb, hb1⟩ := free_of_two G (c i0) (out (c i0)) (fun z => z = c (finRotate m i0))
    (fun _ _ h h' => h.trans h'.symm)
  obtain ⟨j, rfl⟩ := hs b
  have hj0 : j.val ≠ 0 := by
    intro h
    have : j = i0 := Fin.ext h
    subst this
    exact loop _ hb
  have hj1 : j.val ≠ 1 := by
    intro h
    apply hb1
    congr 1
    apply Fin.ext
    rw [rot_val]
    simp [i0, h, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hjm := j.isLt
  -- the shortcut cycle `c 0 → c j → c (j+1) → ⋯ → c (m-1) → c 0`
  let d : Fin (m - j.val + 1) → V := fun t => c ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨m - j.val + 1, d, ⟨by omega, ?_, ?_⟩, c ⟨1, by omega⟩, ?_⟩
  · intro s t h
    have := hc.2.1 h
    simp only [Fin.mk.injEq] at this
    have hs := s.isLt
    have ht := t.isLt
    apply Fin.ext
    by_cases hs' : j.val + s.val < m <;> by_cases ht' : j.val + t.val < m
    · rw [Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt ht'] at this
      omega
    · have e : j.val + t.val = m := by omega
      rw [Nat.mod_eq_of_lt hs', e, Nat.mod_self] at this
      omega
    · have e : j.val + s.val = m := by omega
      rw [Nat.mod_eq_of_lt ht', e, Nat.mod_self] at this
      omega
    · omega
  · intro t
    have ht := t.isLt
    by_cases hlt : t.val + 1 < m - j.val + 1
    · have q1 : d (finRotate (m - j.val + 1) t)
          = c (finRotate m ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩) := by
        show c _ = c _
        congr 1
        apply Fin.ext
        show (j.val + (finRotate _ t).val) % m = _
        rw [rot_val, rot_val, Nat.mod_eq_of_lt hlt]
        show (j.val + (t.val + 1)) % m = ((j.val + t.val) % m + 1) % m
        rw [Nat.mod_eq_of_lt (show j.val + t.val < m by omega), Nat.add_assoc]
      rw [q1]
      exact hc.2.2 _
    · have q1 : d (finRotate (m - j.val + 1) t) = c j := by
        show c _ = c j
        congr 1
        apply Fin.ext
        show (j.val + (finRotate _ t).val) % m = j.val
        rw [rot_val, show t.val + 1 = m - j.val + 1 by omega, Nat.mod_self, Nat.add_zero,
          Nat.mod_eq_of_lt hjm]
      have q2 : d t = c i0 := by
        show c _ = c i0
        congr 1
        apply Fin.ext
        show (j.val + t.val) % m = 0
        rw [show j.val + t.val = m by omega, Nat.mod_self]
      rw [q1, q2]
      exact hb
  · rintro ⟨t, ht⟩
    have ht' := t.isLt
    have := hc.2.1 ht
    simp only [Fin.ext_iff] at this
    by_cases hlt : j.val + t.val < m
    · rw [Nat.mod_eq_of_lt hlt] at this
      omega
    · rw [show j.val + t.val = m by omega, Nat.mod_self] at this
      omega

/-- An arc of a directed cycle starts at a vertex of the cycle. -/
private theorem mem_range_of_arc {V : Type} {m : ℕ} {c : Fin m → V} {x w : V}
    (h : (x, w) ∈ arcSet c) : x ∈ Set.range c := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (Prod.mk.injEq _ _ _ _ ▸ hi).1⟩

/-- The arcs of a directed cycle of `G` are arcs of `G`. -/
private theorem adj_of_arc {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) {x w : V} (h : (x, w) ∈ arcSet c) : G.Adj x w := by
  obtain ⟨i, hi⟩ := h
  simp only [Prod.mk.injEq] at hi
  rw [← hi.1, ← hi.2]
  exact hc.2.2 i

/-- **The case `k = 2`**: three arc-disjoint directed cycles. -/
private theorem two_case (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (loop : ∀ v, ¬ G.Adj v v)
    (out : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 2)
    (inn : ∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = 2) :
    ∃ (len : Fin ((2 + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  obtain ⟨m1, c1, hc1, x, hx⟩ := short_cycle G loop out
  -- second cycle: avoid the arcs of `c1`
  obtain ⟨m2, c2, hc2, h2⟩ := extract G loop (fun a b => G.Adj a b ∧ (a, b) ∉ arcSet c1)
    (fun _ _ h => h.1)
    (by
      obtain ⟨z, hz, hz'⟩ := free_of_two G x (out x) (fun z => (x, z) ∈ arcSet c1)
        (fun _ _ h h' => out_unique hc1 h h')
      exact ⟨x, z, hz, hz'⟩)
    (fun _ y _ => by
      obtain ⟨z, hz, hz'⟩ := free_of_two G y (out y) (fun z => (y, z) ∈ arcSet c1)
        (fun _ _ h h' => out_unique hc1 h h')
      exact ⟨z, hz, hz'⟩)
  -- third cycle: avoid the arcs of `c1` and `c2`
  obtain ⟨m3, c3, hc3, h3⟩ := extract G loop
    (fun a b => G.Adj a b ∧ (a, b) ∉ arcSet c1 ∧ (a, b) ∉ arcSet c2) (fun _ _ h => h.1)
    (by
      obtain ⟨z, hz, hz'⟩ := free_of_two G x (out x) (fun z => (x, z) ∈ arcSet c2)
        (fun _ _ h h' => out_unique hc2 h h')
      exact ⟨x, z, hz, fun h => hx (mem_range_of_arc h), hz'⟩)
    (by
      rintro x' y ⟨hxy, hxy1, hxy2⟩
      by_contra hno
      push Not at hno
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (out y)
      have ha : G.Adj y a := (Finset.mem_filter.1 (by rw [he]; simp)).2
      have hb : G.Adj y b := (Finset.mem_filter.1 (by rw [he]; simp)).2
      -- `y` leaves along an arc of `c1` and along an arc of `c2`
      obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ :
          (∃ w, (y, w) ∈ arcSet c1) ∧ (∃ w, (y, w) ∈ arcSet c2) := by
        by_cases ha1 : (y, a) ∈ arcSet c1
        · exact ⟨⟨a, ha1⟩, b, hno b hb (fun hb1 => hab (out_unique hc1 ha1 hb1))⟩
        · have ha2 := hno a ha ha1
          refine ⟨⟨b, ?_⟩, a, ha2⟩
          by_contra hb1
          exact hab (out_unique hc2 ha2 (hno b hb hb1))
      obtain ⟨u1, hu1⟩ := in_of_out hw1
      obtain ⟨u2, hu2⟩ := in_of_out hw2
      have hu12 : u1 ≠ u2 := by
        rintro rfl
        exact (h2 _ hu2).2 hu1
      have hxu1 : x' ≠ u1 := by
        rintro rfl
        exact hxy1 hu1
      have hxu2 : x' ≠ u2 := by
        rintro rfl
        exact hxy2 hu2
      obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 (inn y)
      have mem : ∀ u, G.Adj u y → u = p ∨ u = q := by
        intro u hu
        have : u ∈ Finset.univ.filter (fun w => G.Adj w y) := by simp [hu]
        rw [hpq] at this
        simpa using this
      rcases mem x' hxy with rfl | rfl <;>
        rcases mem u1 (adj_of_arc hc1 hu1) with rfl | rfl <;>
        rcases mem u2 (adj_of_arc hc2 hu2) with rfl | rfl <;>
        simp_all)
  have d12 : Disjoint (arcSet c1) (arcSet c2) :=
    Set.disjoint_left.mpr fun p hp hp' => (h2 p hp').2 hp
  have d13 : Disjoint (arcSet c1) (arcSet c3) :=
    Set.disjoint_left.mpr fun p hp hp' => (h3 p hp').2.1 hp
  have d23 : Disjoint (arcSet c2) (arcSet c3) :=
    Set.disjoint_left.mpr fun p hp hp' => (h3 p hp').2.2 hp
  let cs : Fin 3 → Σ m : ℕ, (Fin m → V) := ![⟨m1, c1⟩, ⟨m2, c2⟩, ⟨m3, c3⟩]
  refine ⟨fun j => (cs j).1, fun j => (cs j).2, ?_, ?_⟩
  · show ∀ j : Fin 3, IsDirectedCycle G (cs j).2
    intro j
    fin_cases j
    exacts [hc1, hc2, hc3]
  · show ∀ i j : Fin 3, i ≠ j → Disjoint (arcSet (cs i).2) (arcSet (cs j).2)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact d12 | exact d12.symm | exact d13 | exact d13.symm | exact d23 | exact d23.symm

end Basic

variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def Pack (t : ℕ) : Prop :=
  ∃ (len : Fin t → ℕ) (cyc : ∀ j, Fin (len j) → V),
    (∀ j, IsDirectedCycle G (cyc j)) ∧ ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def Two (x y : V) : Prop := G.Adj x y ∧ G.Adj y x

def Bare (x : V) : Prop := ∀ y, ¬ Two G x y

def Apart {W : Type} (x y a b : W) : Prop := ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)

def Good : Prop :=
  ∃ z a b c d e f : V, Two G a b ∧ Two G c d ∧ Two G e f ∧
    Apart a b c d ∧ Apart a b e f ∧ Apart c d e f ∧
    z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e ∧ z ≠ f

def Stuck : Prop :=
  ∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      3 < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b

def Regular : Prop :=
  (∀ v, ¬ G.Adj v v) ∧
  (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = 3) ∧
  (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = 3)

def Matched : Prop := ∀ v, ∃! w, Two G v w

theorem block (reg : Regular G) (st : Stuck G) (z : V) (hz : Bare G z) :
    ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ G.Adj a z ∧ G.Adj b z ∧ G.Adj z c ∧ G.Adj z d ∧
      G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d := by
  obtain ⟨A, B, hA, hB, hsize, hcross⟩ := st z
  have ia : A ⊆ Finset.univ.filter (fun w => G.Adj w z) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA a ha⟩
  have ib : B ⊆ Finset.univ.filter (fun w => G.Adj z w) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB b hb⟩
  have ca := Finset.card_le_card ia
  have cb := Finset.card_le_card ib
  rw [reg.2.2 z] at ca
  rw [reg.2.1 z] at cb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have cross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    rcases hcross a ha b hb with he | hab
    · subst b
      exact (hz a ⟨hB a hb, hA a ha⟩).elim
    · exact hab
  have za : z ∉ A := fun h => reg.1 z (hA z h)
  have zb : z ∉ B := fun h => reg.1 z (hB z h)
  have inq : insert z A ⊆ Finset.univ.filter (fun w => G.Adj w q) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hB _ hq
    · exact cross a h q hq
  have outp : insert z B ⊆ Finset.univ.filter (fun w => G.Adj p w) := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact hA _ hp
    · exact cross p hp b h
  have ua := Finset.card_le_card inq
  have ub := Finset.card_le_card outp
  rw [Finset.card_insert_of_notMem za, reg.2.2 q] at ua
  rw [Finset.card_insert_of_notMem zb, reg.2.1 p] at ub
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  exact ⟨a,b,c,d,hab,hcd,hA a ha,hA b hb,hB c hc,hB d hd,
    cross a ha c hc,cross a ha d hd,cross b hb c hc,cross b hb d hd⟩

private lemma three_full (P : V → Prop) [DecidablePred P]
    (count : (Finset.univ.filter P).card = 3) {z a b : V}
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b)
    (hz : P z) (ha : P a) (hb : P b) (v : V) (hv : P v) :
    v = z ∨ v = a ∨ v = b := by
  have sub : ({z,a,b} : Finset V) ⊆ Finset.univ.filter P := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hz
    · exact ha
    · exact hb
  have sz : ({z,a,b} : Finset V).card = 3 := by
    have n1 : z ∉ ({a,b} : Finset V) := by simp [hza, hzb]
    have n2 : a ∉ ({b} : Finset V) := by simp [hab]
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_singleton]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [count, sz])
  have mem : v ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  rw [← eq] at mem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using mem

/-- The two blocks cannot coexist. Apply in either orientation of the graph. -/
private lemma incompatible_blocks (R : V → V → Prop) [DecidableRel R]
    (irr : ∀ v, ¬ R v v)
    (outs : ∀ v, (Finset.univ.filter (fun w => R v w)).card = 3)
    (ins : ∀ v, (Finset.univ.filter (fun w => R w v)).card = 3)
    {z a b c d p q x y : V}
    (hab : a ≠ b) (hcd : c ≠ d) (haz : R a z) (hbz : R b z) (hza : ¬ R z a)
    (hzc : R z c) (hzd : R z d) (hac : R a c) (had : R a d) (hbc : R b c) (hbd : R b d)
    (hpq : p ≠ q) (hxy : x ≠ y) (hpa : R p a) (hqa : R q a) (hax : R a x) (hay : R a y)
    (hpx : R p x) (hpy : R p y) (hqx : R q x) (hqy : R q y) : False := by
  have za : z ≠ a := by intro h; subst a; exact irr z haz
  have zb : z ≠ b := by intro h; subst b; exact irr z hbz
  have zc : z ≠ c := by intro h; subst c; exact irr z hzc
  have zd : z ≠ d := by intro h; subst d; exact irr z hzd
  have outa := three_full (fun v => R a v) (outs a) zc zd hcd haz hac had
  have inc := three_full (fun v => R v c) (ins c) za zb hab hzc hac hbc
  have ind := three_full (fun v => R v d) (ins d) za zb hab hzd had hbd
  have onlyB : ∀ w, R a w → w ≠ z → ∀ u, R u a → R u w → u = b := by
    intro w hw hwz u hua huw
    have hu : u = z ∨ u = a ∨ u = b := by
      rcases outa w hw with he | rfl | rfl
      · exact (hwz he).elim
      · exact inc u huw
      · exact ind u huw
    rcases hu with rfl | rfl | h
    · exact (hza hua).elim
    · exact (irr _ hua).elim
    · exact h
  by_cases hx : x = z
  · have hy : y ≠ z := fun h => hxy (hx.trans h.symm)
    exact hpq ((onlyB y hay hy p hpa hpy).trans (onlyB y hay hy q hqa hqy).symm)
  · exact hpq ((onlyB x hax hx p hpa hpx).trans (onlyB x hax hx q hqa hqx).symm)

theorem covered_block (reg : Regular G) (st : Stuck G) (z a b c d : V) (hz : Bare G z)
    (h : a ≠ b ∧ c ≠ d ∧ G.Adj a z ∧ G.Adj b z ∧ G.Adj z c ∧ G.Adj z d ∧
      G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d) :
    ¬ Bare G a ∧ ¬ Bare G b ∧ ¬ Bare G c ∧ ¬ Bare G d := by
  obtain ⟨hab,hcd,haz,hbz,hzc,hzd,hac,had,hbc,hbd⟩ := h
  let : DecidableRel (fun v w => G.Adj w v) := fun v w => inferInstanceAs (Decidable (G.Adj w v))
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    obtain ⟨p,q,x,y,hpq,hxy,hpa,hqa,hax,hay,hpx,hpy,hqx,hqy⟩ := block G reg st a ha
    exact incompatible_blocks G.Adj reg.1 reg.2.1 reg.2.2 hab hcd haz hbz
      (fun hza => hz a ⟨hza,haz⟩) hzc hzd hac had hbc hbd
      hpq hxy hpa hqa hax hay hpx hpy hqx hqy
  · intro hb
    obtain ⟨p,q,x,y,hpq,hxy,hpb,hqb,hbx,hby,hpx,hpy,hqx,hqy⟩ := block G reg st b hb
    exact incompatible_blocks G.Adj reg.1 reg.2.1 reg.2.2 hab.symm hcd hbz haz
      (fun hzb => hz b ⟨hzb,hbz⟩) hzc hzd hbc hbd hac had
      hpq hxy hpb hqb hbx hby hpx hpy hqx hqy
  · intro hc
    obtain ⟨x,y,p,q,hxy,hpq,hxc,hyc,hcp,hcq,hxp,hxq,hyp,hyq⟩ := block G reg st c hc
    exact incompatible_blocks (fun v w => G.Adj w v) reg.1 reg.2.2 reg.2.1 hcd hab hzc hzd
      (fun hcz => hz c ⟨hzc,hcz⟩) haz hbz hac hbc had hbd
      hpq hxy hcp hcq hxc hyc hxp hyp hxq hyq
  · intro hd
    obtain ⟨x,y,p,q,hxy,hpq,hxd,hyd,hdp,hdq,hxp,hxq,hyp,hyq⟩ := block G reg st d hd
    exact incompatible_blocks (fun v w => G.Adj w v) reg.1 reg.2.2 reg.2.1 hcd.symm hab hzd hzc
      (fun hdz => hz d ⟨hzd,hdz⟩) haz hbz had hbd hac hbc
      hpq hxy hdp hdq hxd hyd hxp hyp hxq hyq

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A vertex with no reverse arc avoids any three distinct digons. -/
private theorem good_from_bare {z a b c d e f : V} (hz : Bare G z)
    (h₁ : Two G a b) (h₂ : Two G c d) (h₃ : Two G e f)
    (h₁₂ : Apart a b c d) (h₁₃ : Apart a b e f) (h₂₃ : Apart c d e f) :
    Good G := by
  have avoid : ∀ {x y : V}, Two G x y → z ≠ x ∧ z ≠ y := by
    intro x y h
    constructor
    · rintro rfl
      exact hz y h
    · rintro rfl
      exact hz x ⟨h.2, h.1⟩
  exact ⟨z, a, b, c, d, e, f, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃,
    (avoid h₁).1, (avoid h₁).2, (avoid h₂).1, (avoid h₂).2, avoid h₃⟩

private theorem bare_row (reg : Regular G) {z c d u : V}
    (hz : Bare G z) (hcd : c ≠ d) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (huz : G.Adj u z) (huc : G.Adj u c) (hud : G.Adj u d) :
    (∀ x, G.Adj u x → x = z ∨ x = c ∨ x = d) ∧
    (¬ Bare G u → ∃ x, Two G u x ∧ (x = c ∨ x = d)) := by
  have h₁ : z ≠ c := by rintro rfl; exact reg.1 _ hzc
  have h₂ : z ≠ d := by rintro rfl; exact reg.1 _ hzd
  have heq : ({z, c, d} : Finset V) = univ.filter (fun w => G.Adj u w) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact huz
      · exact huc
      · exact hud
    · rw [reg.2.1 u]
      simp [h₁, h₂, hcd]
  have row : ∀ x, G.Adj u x → x = z ∨ x = c ∨ x = d := by
    intro x hx
    have hmem : x ∈ ({z, c, d} : Finset V) := heq.symm ▸
      (show x ∈ univ.filter (fun w => G.Adj u w) from mem_filter.mpr ⟨mem_univ _, hx⟩)
    simpa only [mem_insert, mem_singleton] using hmem
  refine ⟨row, ?_⟩
  intro hn
  obtain ⟨x, hx⟩ := not_forall.mp hn
  have ht := Classical.byContradiction hx
  refine ⟨x, ht, ?_⟩
  rcases row x ht.1 with rfl | h
  · exact (hz u ⟨ht.2, ht.1⟩).elim
  · exact h

private theorem bare_swap {W : Type} {u v c d : W} (hne : u ≠ v)
    (hu : u = c ∨ u = d) (hv : v = c ∨ v = d) :
    (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩
  · exact (hne (hu.trans hv.symm)).elim

/-- If no vertex can be split and a bare vertex exists, two blocks
would give all four reverse arcs unless we already have three digons. -/
theorem bare_case (reg : Regular G) (st : Stuck G) (z : V) (hz : Bare G z) : Good G := by
  obtain ⟨a, b, c, d, h⟩ := block G reg st z hz
  obtain ⟨ha, hb, _, _⟩ := covered_block G reg st z a b c d hz h
  obtain ⟨hab, hcd, haz, hbz, hzc, hzd, hac, had, hbc, hbd⟩ := h
  have ac : a ≠ c := by rintro rfl; exact reg.1 _ hac
  have ad : a ≠ d := by rintro rfl; exact reg.1 _ had
  have bc : b ≠ c := by rintro rfl; exact reg.1 _ hbc
  have bd : b ≠ d := by rintro rfl; exact reg.1 _ hbd
  obtain ⟨rowa, exa⟩ := bare_row G reg hz hcd hzc hzd haz hac had
  obtain ⟨rowb, exb⟩ := bare_row G reg hz hcd hzc hzd hbz hbc hbd
  obtain ⟨r, har, hr⟩ := exa ha
  obtain ⟨s, hbs, hs⟩ := exb hb
  have h₁₂ : Apart a r b s := by
    have has : a ≠ s := by rcases hs with rfl | rfl; exact ac; exact ad
    exact ⟨fun h => hab h.1, fun h => has h.1⟩
  by_contra hbad
  have coveredOnly : ∀ x, ¬ Bare G x → x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx
    by_contra hout
    push Not at hout
    obtain ⟨y, hy⟩ := not_forall.mp hx
    have hxy : Two G x y := Classical.byContradiction hy
    have hxr : x ≠ r := by rcases hr with rfl | rfl; exact hout.2.2.1; exact hout.2.2.2
    have hxs : x ≠ s := by rcases hs with rfl | rfl; exact hout.2.2.1; exact hout.2.2.2
    exact hbad (good_from_bare G hz har hbs hxy h₁₂
      ⟨fun h => hout.1 h.1.symm, fun h => hxr h.2.symm⟩
      ⟨fun h => hout.2.1 h.1.symm, fun h => hxs h.2.symm⟩)
  have hlt : ({a, b} : Finset V).card < (univ.filter (fun w => G.Adj w z)).card := by
    rw [reg.2.2 z]
    simp [hab]
  obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwz := (mem_filter.mp hw).2
  have wz : w ≠ z := by rintro rfl; exact reg.1 _ hwz
  have wc : w ≠ c := fun h => hz w ⟨h.symm ▸ hzc, hwz⟩
  have wd : w ≠ d := fun h => hz w ⟨h.symm ▸ hzd, hwz⟩
  have hwbare : Bare G w := by
    by_contra hn
    rcases coveredOnly w hn with e | e | e | e
    · exact hnot (by simp [e])
    · exact hnot (by simp [e])
    · exact wc e
    · exact wd e
  obtain ⟨u, v, i, j, ht⟩ := block G reg st w hwbare
  obtain ⟨hu, hv, hi, hj⟩ := covered_block G reg st w u v i j hwbare ht
  obtain ⟨huv, hij, huw, hvw, _, _, hui, huj, hvi, hvj⟩ := ht
  have noOut : ¬ (w = z ∨ w = c ∨ w = d) :=
    fun h => h.elim wz (fun h' => h'.elim wc wd)
  have pred : ∀ x, ¬ Bare G x → G.Adj x w → x = c ∨ x = d := by
    intro x hx hxw
    rcases coveredOnly x hx with rfl | rfl | h'
    · exact (noOut (rowa w hxw)).elim
    · exact (noOut (rowb w hxw)).elim
    · exact h'
  have flip := bare_swap huv (pred u hu huw) (pred v hv hvw)
  have backward : ∀ x, G.Adj u x → G.Adj v x → G.Adj c x ∧ G.Adj d x := by
    intro x hux hvx
    rcases flip with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hux, hvx⟩
    · exact ⟨hvx, hux⟩
  have succs : ∀ x, ¬ Bare G x → G.Adj u x → G.Adj v x → x = a ∨ x = b := by
    intro x hx hux hvx
    obtain ⟨hcx, hdx⟩ := backward x hux hvx
    rcases coveredOnly x hx with h' | h' | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (reg.1 _ hcx).elim
    · exact (reg.1 _ hdx).elim
  have rev : (G.Adj c a ∧ G.Adj d a) ∧ (G.Adj c b ∧ G.Adj d b) := by
    rcases bare_swap hij (succs i hi hui hvi) (succs j hj huj hvj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨backward _ hui hvi, backward _ huj hvj⟩
    · exact ⟨backward _ huj hvj, backward _ hui hvi⟩
  exact hbad (good_from_bare G hz (a := a) (b := c) (c := a) (d := d) (e := b) (f := c)
    ⟨hac, rev.1.1⟩ ⟨had, rev.1.2⟩ ⟨hbc, rev.2.1⟩
    ⟨fun h => hcd h.2, fun h => ad h.1⟩
    ⟨fun h => hab h.1, fun h => ac h.1⟩
    ⟨fun h => hab h.1, fun h => ac h.1⟩)

theorem all_case [Nonempty V] (reg : Regular G) (covered : ∀ v, ¬ Bare G v) :
    Good G ∨ Matched G := by
  have partner (u : V) : ∃ w, Two G u w := by
    by_contra hn
    exact covered u (fun w huw => hn ⟨w,huw⟩)
  by_cases unique : ∀ (v a b : V), Two G v a → Two G v b → a = b
  · right
    intro v
    obtain ⟨w,hw⟩ := partner v
    exact ⟨w,hw,fun u hu => unique v u w hu hw⟩
  left
  push Not at unique
  obtain ⟨v,a,b,hva,hvb,ab⟩ := unique
  have ne {u w : V} (t : Two G u w) : u ≠ w := by
    rintro rfl
    exact reg.1 _ t.1
  have va := ne hva
  have vb := ne hvb
  have first : Apart v a v b := ⟨fun e => ab e.2, fun e => vb e.1⟩
  -- At most |V| - 1 vertices occur among the six incoming/outgoing neighbours.
  have lower (u : V) : 7 ≤ Fintype.card V + (univ.filter (Two G u)).card := by
    let A := univ.filter (fun w => G.Adj u w)
    let B := univ.filter (fun w => G.Adj w u)
    have inter : A ∩ B = univ.filter (Two G u) := by
      ext w
      simp [A,B,Two]
    have missing : u ∉ A ∪ B := by simp [A,B,reg.1 u]
    have bound := Finset.card_le_univ (insert u (A ∪ B))
    rw [card_insert_of_notMem missing] at bound
    have count := card_union_add_card_inter A B
    have ca : A.card = 3 := reg.2.1 u
    have cb : B.card = 3 := reg.2.2 u
    rw [inter,ca,cb] at count
    omega
  by_cases small : Fintype.card V ≤ 4
  · -- Choose z among v's mutual neighbours, then a third digon a--d.
    have many (u : V) (s : Finset V) (hs : s.card ≤ 2) :
        ∃ w, Two G u w ∧ w ∉ s := by
      have cnt := lower u
      obtain ⟨w,hw,hsw⟩ := exists_mem_notMem_of_card_lt_card
        (show s.card < (univ.filter (Two G u)).card by omega)
      exact ⟨w,(mem_filter.mp hw).2,hsw⟩
    obtain ⟨z,hz,nz⟩ := many v {a,b} card_le_two
    obtain ⟨d,had,nd⟩ := many a {v,z} card_le_two
    simp only [mem_insert,mem_singleton,not_or] at nz nd
    have sep (w : V) : Apart v w a d :=
      ⟨fun e => va e.1, fun e => nd.1 e.1.symm⟩
    exact ⟨z,v,a,v,b,a,d,hva,hvb,had,first,sep a,sep b,
      (ne hz).symm,nz.1,(ne hz).symm,nz.2,nz.1,Ne.symm nd.2⟩
  have outside (s : Finset V) (hs : s.card < Fintype.card V) : ∃ w, w ∉ s := by
    obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
      (show s.card < (univ : Finset V).card by simpa using hs)
    exact ⟨w,hw⟩
  obtain ⟨c,nc⟩ := outside {v,a,b} (lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_insert,mem_singleton,not_or] at nc
  have third : ∃ z d, Two G c d ∧ z ∉ ({v,a,b,c,d} : Finset V) := by
    by_cases large : 6 ≤ Fintype.card V
    · obtain ⟨d,hcd⟩ := partner c
      obtain ⟨z,hz⟩ := outside {v,a,b,c,d} (lt_of_le_of_lt card_le_five (by omega))
      exact ⟨z,d,hcd,hz⟩
    · -- With five vertices c has two mutual neighbours, so can avoid z.
      obtain ⟨z,hz⟩ := outside {v,a,b,c} (lt_of_le_of_lt card_le_four (by omega))
      have cnt := lower c
      obtain ⟨d,hd,nd⟩ := exists_mem_notMem_of_card_lt_card
        (show ({z} : Finset V).card < (univ.filter (Two G c)).card by
          rw [card_singleton]
          omega)
      have zd : z ≠ d := (show d ≠ z by simpa using nd).symm
      refine ⟨z,d,(mem_filter.mp hd).2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at hz ⊢
      exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,zd⟩
  obtain ⟨z,d,hcd,hz⟩ := third
  simp only [mem_insert,mem_singleton,not_or] at hz
  exact ⟨z,v,a,v,b,c,d,hva,hvb,hcd,first,
    ⟨fun e => nc.1 e.1.symm, fun e => nc.2.1 e.2.symm⟩,
    ⟨fun e => nc.1 e.1.symm, fun e => nc.2.2 e.2.symm⟩,
    hz.1,hz.2.1,hz.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2⟩

-- The dependent pair encoding follows the two_case construction in the
-- upstream R2.H2.R3 reduction. Here the family may have arbitrary length.
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem prepend_cycle {m t : ℕ} {c : Fin m → V} (hc : IsDirectedCycle G c)
    (D : Digraph V) (sub : ∀ x y, D.Adj x y → G.Adj x y ∧ (x,y) ∉ arcSet c)
    (h : Pack D t) : Pack G (t+1) := by
  obtain ⟨len, cyc, hd, sep⟩ := h
  have old : ∀ i, IsDirectedCycle G (cyc i) := fun i =>
    ⟨(hd i).1, (hd i).2.1, fun j => (sub _ _ ((hd i).2.2 j)).1⟩
  have fresh : ∀ i, Disjoint (arcSet c) (arcSet (cyc i)) := by
    intro i
    apply Set.disjoint_left.mpr
    rintro p hp ⟨j, rfl⟩
    exact (sub _ _ ((hd i).2.2 j)).2 hp
  let cs : Fin (t+1) → Σ k : ℕ, Fin k → V := Fin.cases
    (motive := fun _ => Σ k : ℕ, Fin k → V) ⟨m,c⟩ (fun i => ⟨len i,cyc i⟩)
  refine ⟨fun j => (cs j).1, fun j => (cs j).2, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact hc
    | succ i => exact old i
  · intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun h => (h rfl).elim
      | succ j => exact fun _ => fresh j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun _ => (fresh i).symm
      | succ j => exact fun h => sep i j (fun e => h (congrArg Fin.succ e))

private theorem degree_drop (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (q : Prop) [Decidable q] (inside : q → ∃ a, P a ∧ ∀ w, Q w ↔ w = a)
    (outside : ∀ w, Q w → q) :
    (univ.filter (fun w => P w ∧ ¬ Q w)).card =
      (univ.filter P).card - (if q then 1 else 0) := by
  by_cases h : q
  · obtain ⟨a,ha,he⟩ := inside h
    have eq : univ.filter (fun w => P w ∧ ¬ Q w) = (univ.filter P).erase a := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_erase, he w, ne_eq, and_comm]
    rw [eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,ha⟩), if_pos h]
  · have eq : univ.filter (fun w => P w ∧ ¬ Q w) = univ.filter P := by
      ext w
      have hn : ¬ Q w := fun hw => h (outside w hw)
      simp [hn]
    rw [eq, if_neg h, Nat.sub_zero]

-- A simple directed cycle uses exactly one incoming and outgoing arc
-- at each vertex of its range. Deletion preserves the degree equality.
theorem balanced_pack (loop : ∀ v, ¬ G.Adj v v)
    (bal : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card =
      (Finset.univ.filter (fun w => G.Adj w v)).card)
    (z : V) (t : ℕ) (ht : t ≤ (Finset.univ.filter (fun w => G.Adj z w)).card) :
    Pack G t := by
  induction t generalizing G with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    have start : ∃ x y, G.Adj x y := by
      obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos t) ht)
      exact ⟨z,y,(mem_filter.mp hy).2⟩
    have step : ∀ x y, G.Adj x y → ∃ u, G.Adj y u := by
      intro x y h
      have pos : 0 < (univ.filter (fun w => G.Adj y w)).card := by
        rw [bal y]
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      obtain ⟨u,hu⟩ := card_pos.mp pos
      exact ⟨u, (mem_filter.mp hu).2⟩
    obtain ⟨m,c,hc,-⟩ := extractCycle loop G.Adj (fun _ _ h => h) start step
    let D : Digraph V := ⟨fun x y => G.Adj x y ∧ (x,y) ∉ arcSet c⟩
    let : DecidableRel D.Adj := fun x y =>
      inferInstanceAs (Decidable (G.Adj x y ∧ (x,y) ∉ arcSet c))
    have out : ∀ v, (univ.filter (fun w => D.Adj v w)).card =
        (univ.filter (fun w => G.Adj v w)).card - (if v ∈ Set.range c then 1 else 0) := by
      intro v
      refine degree_drop (fun w => G.Adj v w) (fun w => (v,w) ∈ arcSet c)
        (v ∈ Set.range c) ?_ ?_
      · rintro ⟨i,rfl⟩
        refine ⟨c (finRotate m i), hc.2.2 i, ?_⟩
        intro w
        constructor
        · rintro ⟨j,hj⟩
          have hji : j = i := hc.2.1 (congrArg Prod.fst hj)
          subst j
          exact (congrArg Prod.snd hj).symm
        · rintro rfl
          exact ⟨i,rfl⟩
      · rintro w ⟨i,hi⟩
        exact ⟨i, congrArg Prod.fst hi⟩
    have inn : ∀ v, (univ.filter (fun w => D.Adj w v)).card =
        (univ.filter (fun w => G.Adj w v)).card - (if v ∈ Set.range c then 1 else 0) := by
      intro v
      refine degree_drop (fun w => G.Adj w v) (fun w => (w,v) ∈ arcSet c)
        (v ∈ Set.range c) ?_ ?_
      · rintro ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := (finRotate m).surjective i
        refine ⟨c j, hc.2.2 j, ?_⟩
        intro w
        constructor
        · rintro ⟨k,hk⟩
          have hkj : k = j := (finRotate m).injective (hc.2.1 (congrArg Prod.snd hk))
          subst k
          exact (congrArg Prod.fst hk).symm
        · rintro rfl
          exact ⟨j,rfl⟩
      · rintro w ⟨i,hi⟩
        exact ⟨finRotate m i, congrArg Prod.snd hi⟩
    refine prepend_cycle G hc D (fun _ _ h => h) (ih D (fun v h => loop v h.1) ?_ ?_)
    · intro v
      rw [out v, inn v, bal v]
    · rw [out z]
      split <;> omega

def eraseTwo (a b : V) : Digraph V := ⟨fun x y => G.Adj x y ∧ Apart x y a b⟩

private theorem apart_count (a b v : V) (hn : a ≠ b)
    (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (ha : v = a → P b) (hb : v = b → P a)
    (hiff : ∀ w, Q w ↔ P w ∧ Apart v w a b) :
    (univ.filter Q).card + (if v = a ∨ v = b then 1 else 0) = (univ.filter P).card := by
  by_cases h₁ : v = a
  · have he : univ.filter Q = (univ.filter P).erase b := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_erase, hiff, Apart, h₁]
      simp [hn, and_comm]
    rw [he, if_pos (Or.inl h₁)]
    exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _, ha h₁⟩)
  by_cases h₂ : v = b
  · have he : univ.filter Q = (univ.filter P).erase a := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_erase, hiff, Apart, h₂]
      simp [hn.symm, and_comm]
    rw [he, if_pos (Or.inr h₂)]
    exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _, hb h₂⟩)
  have he : univ.filter Q = univ.filter P := by
    ext w
    simp [hiff, Apart, h₁, h₂]
  simp [he, h₁, h₂]

theorem eraseTwo_out {a b : V} (h : Two G a b) (hn : a ≠ b) (v : V) :
    (univ.filter (fun w => (eraseTwo G a b).Adj v w)).card +
      (if v = a ∨ v = b then 1 else 0) = (univ.filter (fun w => G.Adj v w)).card := by
  refine apart_count a b v hn (fun w => G.Adj v w) (fun w => (eraseTwo G a b).Adj v w)
    ?_ ?_ (fun _ => Iff.rfl)
  · rintro rfl
    exact h.1
  · rintro rfl
    exact h.2

theorem eraseTwo_in {a b : V} (h : Two G a b) (hn : a ≠ b) (v : V) :
    (univ.filter (fun w => (eraseTwo G a b).Adj w v)).card +
      (if v = a ∨ v = b then 1 else 0) = (univ.filter (fun w => G.Adj w v)).card := by
  refine apart_count a b v hn (fun w => G.Adj w v) (fun w => (eraseTwo G a b).Adj w v)
    ?_ ?_ ?_
  · rintro rfl
    exact h.2
  · rintro rfl
    exact h.1
  · intro w
    change G.Adj w v ∧ Apart w v a b ↔ G.Adj w v ∧ Apart v w a b
    simp only [Apart]
    tauto

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem prepend_two {a b : V} (h : Two G a b) (hn : a ≠ b) {t : ℕ}
    (p : Pack (eraseTwo G a b) t) : Pack G (t+1) := by
  let c : Fin 2 → V := fun i => if i = 0 then a else b
  have hc : IsDirectedCycle G c := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [c, hn, hn.symm]
    · intro i
      fin_cases i
      · exact h.1
      · exact h.2
  refine prepend_cycle G hc (eraseTwo G a b) ?_ p
  intro x y hxy
  refine ⟨hxy.1, ?_⟩
  rintro ⟨i, hi⟩
  have hx : c i = x := congrArg Prod.fst hi
  have hy : c (finRotate 2 i) = y := congrArg Prod.snd hi
  fin_cases i
  · exact hxy.2.1 ⟨hx.symm, hy.symm⟩
  · exact hxy.2.2 ⟨hx.symm, hy.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem two_remains {a b c d : V} (h : Two G c d) (hp : Apart a b c d) :
    Two (eraseTwo G a b) c d := by
  refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
  · exact ⟨fun e => hp.1 ⟨e.1.symm, e.2.symm⟩, fun e => hp.2 ⟨e.2.symm, e.1.symm⟩⟩
  · exact ⟨fun e => hp.2 ⟨e.1.symm, e.2.symm⟩, fun e => hp.1 ⟨e.2.symm, e.1.symm⟩⟩

private def AtThree (z : V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧
  (∀ v, (univ.filter (fun w => G.Adj v w)).card = (univ.filter (fun w => G.Adj w v)).card) ∧
  (univ.filter (fun w => G.Adj z w)).card = 3

private theorem erase_keep {z a b : V} (hz : AtThree G z) (h : Two G a b) (hn : a ≠ b)
    (ha : z ≠ a) (hb : z ≠ b) : AtThree (eraseTwo G a b) z := by
  refine ⟨fun v e => hz.1 v e.1, ?_, ?_⟩
  · intro v
    exact Nat.add_right_cancel ((eraseTwo_out G h hn v).trans
      ((hz.2.1 v).trans (eraseTwo_in G h hn v).symm))
  · simpa [ha, hb] using (eraseTwo_out G h hn z).trans hz.2.2

theorem good_case (reg : Regular G) (good : Good G) : Pack G 6 := by
  obtain ⟨z, a, b, c, d, e, f, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, ha, hb, hc, hd, he, hf⟩ := good
  have nab : a ≠ b := by rintro rfl; exact reg.1 _ h₁.1
  have ncd : c ≠ d := by rintro rfl; exact reg.1 _ h₂.1
  have nef : e ≠ f := by rintro rfl; exact reg.1 _ h₃.1
  have init : AtThree G z :=
    ⟨reg.1, fun v => (reg.2.1 v).trans (reg.2.2 v).symm, reg.2.1 z⟩
  have h₂' := two_remains G h₂ h₁₂
  have h₃' := two_remains (eraseTwo G a b) (two_remains G h₃ h₁₃) h₂₃
  have hA := erase_keep G init h₁ nab ha hb
  have hB := erase_keep _ hA h₂' ncd hc hd
  have hC := erase_keep _ hB h₃' nef he hf
  refine prepend_two G h₁ nab (t := 5) ?_
  refine prepend_two _ h₂' ncd (t := 4) ?_
  refine prepend_two _ h₃' nef (t := 3) ?_
  exact balanced_pack _ hC.1 hC.2.1 z 3 (le_of_eq hC.2.2.symm)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem pack_sub {D : Digraph V} {t : ℕ}
    (sub : ∀ x y, D.Adj x y → G.Adj x y) (hp : Pack D t) : Pack G t := by
  obtain ⟨len,cyc,ok,dis⟩ := hp
  exact ⟨len,cyc,fun j => ⟨(ok j).1,(ok j).2.1,fun i => sub _ _ ((ok j).2.2 i)⟩,dis⟩

theorem matched_case [Nonempty V] (reg : Regular G) (mat : Matched G) : Pack G 6 := by
  let D : Digraph V := ⟨fun x y => G.Adj x y ∧ ¬ G.Adj y x⟩
  have count (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
      (h : (univ.filter P).card = 3) (uniq : ∃! w, P w ∧ Q w) :
      (univ.filter (fun w => P w ∧ ¬ Q w)).card = 2 := by
    obtain ⟨b,hb,hu⟩ := uniq
    have he : univ.filter (fun w => P w ∧ ¬ Q w) = (univ.filter P).erase b := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_erase]
      exact ⟨fun hw => ⟨fun e => hw.2 (e.symm ▸ hb.2),hw.1⟩,
        fun hw => ⟨hw.2,fun hq => hw.1 (hu w ⟨hw.2,hq⟩)⟩⟩
    rw [he,card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,hb.1⟩),h]
  have outD (v : V) : (univ.filter (fun w => D.Adj v w)).card = 2 := by
    exact count (G.Adj v) (fun w => G.Adj w v) (reg.2.1 v) (mat v)
  have inD (v : V) : (univ.filter (fun w => D.Adj w v)).card = 2 := by
    apply count (fun w => G.Adj w v) (G.Adj v) (reg.2.2 v)
    obtain ⟨b,hb,hu⟩ := mat v
    exact ⟨b,⟨hb.2,hb.1⟩,fun w hw => hu w ⟨hw.2,hw.1⟩⟩
  have hp : Pack D 3 := two_case V D (fun v h => reg.1 v h.1) outD inD
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b,h₁,_⟩ := mat a
  have lower : 5 ≤ Fintype.card V := by
    let A := univ.filter (fun w => G.Adj a w)
    let B := univ.filter (fun w => D.Adj w a)
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_filter.mp hb).2.2 (mem_filter.mp ha).2
    have h := card_le_univ (A ∪ B)
    have ha : A.card = 3 := reg.2.1 a
    have hb : B.card = 2 := inD a
    rwa [card_union_of_disjoint hd,ha,hb] at h
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (univ : Finset V).card by
      rw [card_univ]
      have := card_insert_le a ({b} : Finset V)
      rw [card_singleton] at this
      omega)
  obtain ⟨d,h₂,_⟩ := mat c
  obtain ⟨e,_,he⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c,d} : Finset V).card < (univ : Finset V).card by
      rw [card_univ]
      have ha := card_insert_le a ({b,c,d} : Finset V)
      have hb := card_insert_le b ({c,d} : Finset V)
      have hc' := card_insert_le c ({d} : Finset V)
      rw [card_singleton] at hc'
      omega)
  obtain ⟨f,h₃,_⟩ := mat e
  simp only [mem_insert,mem_singleton,not_or] at hc he
  have p₁ : Apart a b c d := ⟨fun h => hc.1 h.1.symm,fun h => hc.2 h.2.symm⟩
  have p₂ : Apart a b e f := ⟨fun h => he.1 h.1.symm,fun h => he.2.1 h.2.symm⟩
  have p₃ : Apart c d e f := ⟨fun h => he.2.2.1 h.1.symm,fun h => he.2.2.2 h.2.symm⟩
  have ne {x y : V} (h : Two G x y) : x ≠ y := by rintro rfl; exact reg.1 _ h.1
  have safe {x y u v : V} (h : D.Adj x y) (ht : Two G u v) : Apart x y u v := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact h.2 ht.2
    · rintro ⟨rfl,rfl⟩
      exact h.2 ht.1
  refine prepend_two G h₁ (ne h₁) (t := 5) ?_
  refine prepend_two _ (two_remains G h₂ p₁) (ne h₂) (t := 4) ?_
  refine prepend_two _ (two_remains _ (two_remains G h₃ p₂) p₃) (ne h₃) (t := 3) ?_
  exact pack_sub _ (D := D) (fun _ _ h => ⟨⟨⟨h.1,safe h h₁⟩,safe h h₂⟩,safe h h₃⟩) hp

open scoped Classical

end PackThree

open PackThree Finset Function
open scoped Classical
theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R3.H1 := by
  intro V _ _ _ G _ loop ho hi
  suffices all : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
      [DecidableRel G.Adj], Fintype.card V ≤ n → Regular G → Pack G 6 by
    exact all (Fintype.card V) V G le_rfl ⟨loop,ho,hi⟩
  intro n
  induction n with
  | zero =>
    intro V _ _ _ G _ size
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ _ _ G _ size reg
    by_cases stuck : Stuck G
    · by_cases bare : ∃ z, Bare G z
      · obtain ⟨z,hz⟩ := bare
        exact good_case G reg (bare_case G reg stuck z hz)
      · rcases all_case G reg (not_exists.mp bare) with good | mat
        · exact good_case G reg good
        · exact matched_case G reg mat
    obtain ⟨loop,ho,hi⟩ := reg
    have pos : 0 < (3 : ℕ) := by decide
    unfold Stuck at stuck
    obtain ⟨v,fail⟩ := not_forall.mp stuck
    obtain ⟨M,legal,fromIn,toOut,row,col⟩ := pairing v 3 (ho v) (hi v) fail
    let W := {x : V // x ≠ v}
    have ne : Nonempty W := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun w => G.Adj v w).card by
        rw [ho]; exact pos)
      exact ⟨⟨b,fun e => loop v (e ▸ (mem_filter.mp hb).2)⟩⟩
    have smaller : Fintype.card W ≤ n := by
      have h : Fintype.card W < Fintype.card V :=
        Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (by simp)
      omega
    let D : Digraph W := ⟨fun a b => G.Adj a.val b.val ∨ M a.val b.val⟩
    have dl : ∀ a, ¬ D.Adj a a := by
      intro a h
      exact Or.elim h (loop _) (fun m => (legal _ _ m).2.2.1 rfl)
    have outD : ∀ a, (univ.filter fun b => D.Adj a b).card = 3 := by
      intro a
      have h := replaceDegree v (G.Adj a.val) (M a.val)
        (fun y m => ⟨fun e => loop v (e ▸ (legal _ _ m).2.1), (legal _ _ m).2.2.2⟩)
        ⟨fromIn _,fun ⟨_,m⟩ => (legal _ _ m).1⟩ (row _)
      exact h.trans (ho a.val)
    have inD : ∀ b, (univ.filter fun a => D.Adj a b).card = 3 := by
      intro b
      have h := replaceDegree v (fun a => G.Adj a b.val) (fun a => M a b.val)
        (fun x m => ⟨fun e => loop v (e ▸ (legal _ _ m).1), (legal _ _ m).2.2.2⟩)
        ⟨toOut _,fun ⟨_,m⟩ => (legal _ _ m).2.1⟩ (fun x y => col x y b.val)
      exact h.trans (hi b.val)
    obtain ⟨len,cyc,ok,dis⟩ := ih W D smaller ⟨dl,outD,inD⟩
    exact liftPacking v M loop
      (fun x y m => ⟨(legal x y m).1,(legal x y m).2.1⟩)
      row col D (fun _ _ h => h) len cyc ok dis

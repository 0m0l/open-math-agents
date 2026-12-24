import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1

/-
Dense neighborhood case of the reduction by @1-13rm0d.

We seek two disjoint adjacent pairs which, together with the remaining
three singletons, form a K₅ minor in the neighborhood. Adding the center
then gives a K₆ minor. The two finite lemmas below are sufficient, so no
classification of the possible seven-vertex graphs is needed.

If there is a four-clique, the first lemma applies. Otherwise, a component
off the closed neighborhood has nonadjacent contacts there: a clique of
contacts would separate it from the center. Absorb the component into one
contact. Both contacts now miss at most one neighbor each, and are joined,
so the second lemma applies to the enlarged branch sets.
-/

open OMA.S_opg_forcing_a_k_6_minor
open SimpleGraph
open scoped Classical

namespace DenseSeven

private def Layout (R : Fin 7 → Fin 7 → Prop) (a b c d x y z : Fin 7) : Prop :=
  R a b ∧ R c d ∧ R x y ∧ R x z ∧ R y z ∧
  (R a x ∨ R b x) ∧ (R a y ∨ R b y) ∧ (R a z ∨ R b z) ∧
  (R c x ∨ R d x) ∧ (R c y ∨ R d y) ∧ (R c z ∨ R d z) ∧
  (R a c ∨ R a d ∨ R b c ∨ R b d)

private def Fits (R : Fin 7 → Fin 7 → Prop) : Prop :=
  ∃ a b c d x y z : Fin 7, [a,b,c,d,x,y,z].Nodup ∧ Layout R a b c d x y z

private def Dense (R : Fin 7 → Fin 7 → Prop) : Prop :=
  ∀ i x y z : Fin 7, [i,x,y,z].Nodup → R i x ∨ R i y ∨ R i z

private def High (R : Fin 7 → Fin 7 → Prop) (a : Fin 7) : Prop :=
  ∀ x y : Fin 7, [a,x,y].Nodup → R a x ∨ R a y

/- A short list of layouts suffices in each case. Each f-clause expresses
that one edge in the indicated triple is present (or pair at a high vertex).
Each n-clause denies one of the fifteen layouts for this case. The final
propositional contradiction uses only these clauses and symmetry. -/
set_option maxHeartbeats 3500000 in
private theorem getC4 (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (hc : R 0 1 ∧ R 0 2 ∧ R 0 3 ∧ R 1 2 ∧ R 1 3 ∧ R 2 3) : Fits R := by
  by_contra hn
  have fail (a b c d x y z : Fin 7) (h : [a,b,c,d,x,y,z].Nodup) : ¬Layout R a b c d x y z :=
    fun l => hn ⟨a,b,c,d,x,y,z,h,l⟩
  have s01 := sy 0 1
  have s02 := sy 0 2
  have s03 := sy 0 3
  have s04 := sy 0 4
  have s05 := sy 0 5
  have s06 := sy 0 6
  have s12 := sy 1 2
  have s13 := sy 1 3
  have s14 := sy 1 4
  have s15 := sy 1 5
  have s16 := sy 1 6
  have s23 := sy 2 3
  have s24 := sy 2 4
  have s25 := sy 2 5
  have s26 := sy 2 6
  have s34 := sy 3 4
  have s35 := sy 3 5
  have s36 := sy 3 6
  have s45 := sy 4 5
  have s46 := sy 4 6
  have s56 := sy 5 6
  have f0456 := lo 0 4 5 6 (by decide)
  have f1456 := lo 1 4 5 6 (by decide)
  have f2456 := lo 2 4 5 6 (by decide)
  have f3456 := lo 3 4 5 6 (by decide)
  have f4012 := lo 4 0 1 2 (by decide)
  have f4013 := lo 4 0 1 3 (by decide)
  have f4015 := lo 4 0 1 5 (by decide)
  have f4016 := lo 4 0 1 6 (by decide)
  have f4023 := lo 4 0 2 3 (by decide)
  have f4025 := lo 4 0 2 5 (by decide)
  have f4026 := lo 4 0 2 6 (by decide)
  have f4035 := lo 4 0 3 5 (by decide)
  have f4036 := lo 4 0 3 6 (by decide)
  have f4056 := lo 4 0 5 6 (by decide)
  have f4123 := lo 4 1 2 3 (by decide)
  have f4125 := lo 4 1 2 5 (by decide)
  have f4126 := lo 4 1 2 6 (by decide)
  have f4135 := lo 4 1 3 5 (by decide)
  have f4136 := lo 4 1 3 6 (by decide)
  have f4156 := lo 4 1 5 6 (by decide)
  have f4235 := lo 4 2 3 5 (by decide)
  have f4236 := lo 4 2 3 6 (by decide)
  have f4256 := lo 4 2 5 6 (by decide)
  have f4356 := lo 4 3 5 6 (by decide)
  have f5012 := lo 5 0 1 2 (by decide)
  have f5013 := lo 5 0 1 3 (by decide)
  have f5014 := lo 5 0 1 4 (by decide)
  have f5016 := lo 5 0 1 6 (by decide)
  have f5023 := lo 5 0 2 3 (by decide)
  have f5024 := lo 5 0 2 4 (by decide)
  have f5026 := lo 5 0 2 6 (by decide)
  have f5034 := lo 5 0 3 4 (by decide)
  have f5036 := lo 5 0 3 6 (by decide)
  have f5046 := lo 5 0 4 6 (by decide)
  have f5123 := lo 5 1 2 3 (by decide)
  have f5124 := lo 5 1 2 4 (by decide)
  have f5126 := lo 5 1 2 6 (by decide)
  have f5134 := lo 5 1 3 4 (by decide)
  have f5136 := lo 5 1 3 6 (by decide)
  have f5146 := lo 5 1 4 6 (by decide)
  have f5234 := lo 5 2 3 4 (by decide)
  have f5236 := lo 5 2 3 6 (by decide)
  have f5246 := lo 5 2 4 6 (by decide)
  have f5346 := lo 5 3 4 6 (by decide)
  have f6012 := lo 6 0 1 2 (by decide)
  have f6013 := lo 6 0 1 3 (by decide)
  have f6014 := lo 6 0 1 4 (by decide)
  have f6015 := lo 6 0 1 5 (by decide)
  have f6023 := lo 6 0 2 3 (by decide)
  have f6024 := lo 6 0 2 4 (by decide)
  have f6025 := lo 6 0 2 5 (by decide)
  have f6034 := lo 6 0 3 4 (by decide)
  have f6035 := lo 6 0 3 5 (by decide)
  have f6045 := lo 6 0 4 5 (by decide)
  have f6123 := lo 6 1 2 3 (by decide)
  have f6124 := lo 6 1 2 4 (by decide)
  have f6125 := lo 6 1 2 5 (by decide)
  have f6134 := lo 6 1 3 4 (by decide)
  have f6135 := lo 6 1 3 5 (by decide)
  have f6145 := lo 6 1 4 5 (by decide)
  have f6234 := lo 6 2 3 4 (by decide)
  have f6235 := lo 6 2 3 5 (by decide)
  have f6245 := lo 6 2 4 5 (by decide)
  have f6345 := lo 6 3 4 5 (by decide)
  have n0 := fail 2 4 5 6 0 1 3 (by decide)
  have n1 := fail 2 5 4 6 0 1 3 (by decide)
  have n2 := fail 2 6 4 5 0 1 3 (by decide)
  have n3 := fail 0 6 4 5 1 2 3 (by decide)
  have n4 := fail 0 5 4 6 1 2 3 (by decide)
  have n5 := fail 1 5 4 6 0 2 3 (by decide)
  have n6 := fail 1 4 3 6 0 2 5 (by decide)
  have n7 := fail 0 4 3 5 1 2 6 (by decide)
  have n8 := fail 1 6 4 5 0 2 3 (by decide)
  have n9 := fail 0 3 1 6 2 4 5 (by decide)
  have n10 := fail 0 4 3 6 1 2 5 (by decide)
  have n11 := fail 0 1 2 4 3 5 6 (by decide)
  have n12 := fail 0 4 2 3 1 5 6 (by decide)
  have n13 := fail 1 3 4 6 0 2 5 (by decide)
  have n14 := fail 0 3 1 5 2 4 6 (by decide)
  unfold Layout at n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  clear hn fail sy lo
  grind (splits := 50) only

set_option maxHeartbeats 3500000 in
private theorem getC2 (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (h0 : High R 0) (h1 : High R 1) (he : R 0 1) : Fits R := by
  by_contra hn
  have fail (a b c d x y z : Fin 7) (h : [a,b,c,d,x,y,z].Nodup) : ¬Layout R a b c d x y z :=
    fun l => hn ⟨a,b,c,d,x,y,z,h,l⟩
  have s01 := sy 0 1
  have s02 := sy 0 2
  have s03 := sy 0 3
  have s04 := sy 0 4
  have s05 := sy 0 5
  have s06 := sy 0 6
  have s12 := sy 1 2
  have s13 := sy 1 3
  have s14 := sy 1 4
  have s15 := sy 1 5
  have s16 := sy 1 6
  have s23 := sy 2 3
  have s24 := sy 2 4
  have s25 := sy 2 5
  have s26 := sy 2 6
  have s34 := sy 3 4
  have s35 := sy 3 5
  have s36 := sy 3 6
  have s45 := sy 4 5
  have s46 := sy 4 6
  have s56 := sy 5 6
  have f023 := h0 2 3 (by decide)
  have f024 := h0 2 4 (by decide)
  have f025 := h0 2 5 (by decide)
  have f026 := h0 2 6 (by decide)
  have f034 := h0 3 4 (by decide)
  have f035 := h0 3 5 (by decide)
  have f036 := h0 3 6 (by decide)
  have f045 := h0 4 5 (by decide)
  have f046 := h0 4 6 (by decide)
  have f056 := h0 5 6 (by decide)
  have f123 := h1 2 3 (by decide)
  have f124 := h1 2 4 (by decide)
  have f125 := h1 2 5 (by decide)
  have f126 := h1 2 6 (by decide)
  have f134 := h1 3 4 (by decide)
  have f135 := h1 3 5 (by decide)
  have f136 := h1 3 6 (by decide)
  have f145 := h1 4 5 (by decide)
  have f146 := h1 4 6 (by decide)
  have f156 := h1 5 6 (by decide)
  have f2013 := lo 2 0 1 3 (by decide)
  have f2014 := lo 2 0 1 4 (by decide)
  have f2015 := lo 2 0 1 5 (by decide)
  have f2016 := lo 2 0 1 6 (by decide)
  have f2034 := lo 2 0 3 4 (by decide)
  have f2035 := lo 2 0 3 5 (by decide)
  have f2036 := lo 2 0 3 6 (by decide)
  have f2045 := lo 2 0 4 5 (by decide)
  have f2046 := lo 2 0 4 6 (by decide)
  have f2056 := lo 2 0 5 6 (by decide)
  have f2134 := lo 2 1 3 4 (by decide)
  have f2135 := lo 2 1 3 5 (by decide)
  have f2136 := lo 2 1 3 6 (by decide)
  have f2145 := lo 2 1 4 5 (by decide)
  have f2146 := lo 2 1 4 6 (by decide)
  have f2156 := lo 2 1 5 6 (by decide)
  have f2345 := lo 2 3 4 5 (by decide)
  have f2346 := lo 2 3 4 6 (by decide)
  have f2356 := lo 2 3 5 6 (by decide)
  have f2456 := lo 2 4 5 6 (by decide)
  have f3012 := lo 3 0 1 2 (by decide)
  have f3014 := lo 3 0 1 4 (by decide)
  have f3015 := lo 3 0 1 5 (by decide)
  have f3016 := lo 3 0 1 6 (by decide)
  have f3024 := lo 3 0 2 4 (by decide)
  have f3025 := lo 3 0 2 5 (by decide)
  have f3026 := lo 3 0 2 6 (by decide)
  have f3045 := lo 3 0 4 5 (by decide)
  have f3046 := lo 3 0 4 6 (by decide)
  have f3056 := lo 3 0 5 6 (by decide)
  have f3124 := lo 3 1 2 4 (by decide)
  have f3125 := lo 3 1 2 5 (by decide)
  have f3126 := lo 3 1 2 6 (by decide)
  have f3145 := lo 3 1 4 5 (by decide)
  have f3146 := lo 3 1 4 6 (by decide)
  have f3156 := lo 3 1 5 6 (by decide)
  have f3245 := lo 3 2 4 5 (by decide)
  have f3246 := lo 3 2 4 6 (by decide)
  have f3256 := lo 3 2 5 6 (by decide)
  have f3456 := lo 3 4 5 6 (by decide)
  have f4012 := lo 4 0 1 2 (by decide)
  have f4013 := lo 4 0 1 3 (by decide)
  have f4015 := lo 4 0 1 5 (by decide)
  have f4016 := lo 4 0 1 6 (by decide)
  have f4023 := lo 4 0 2 3 (by decide)
  have f4025 := lo 4 0 2 5 (by decide)
  have f4026 := lo 4 0 2 6 (by decide)
  have f4035 := lo 4 0 3 5 (by decide)
  have f4036 := lo 4 0 3 6 (by decide)
  have f4056 := lo 4 0 5 6 (by decide)
  have f4123 := lo 4 1 2 3 (by decide)
  have f4125 := lo 4 1 2 5 (by decide)
  have f4126 := lo 4 1 2 6 (by decide)
  have f4135 := lo 4 1 3 5 (by decide)
  have f4136 := lo 4 1 3 6 (by decide)
  have f4156 := lo 4 1 5 6 (by decide)
  have f4235 := lo 4 2 3 5 (by decide)
  have f4236 := lo 4 2 3 6 (by decide)
  have f4256 := lo 4 2 5 6 (by decide)
  have f4356 := lo 4 3 5 6 (by decide)
  have f5012 := lo 5 0 1 2 (by decide)
  have f5013 := lo 5 0 1 3 (by decide)
  have f5014 := lo 5 0 1 4 (by decide)
  have f5016 := lo 5 0 1 6 (by decide)
  have f5023 := lo 5 0 2 3 (by decide)
  have f5024 := lo 5 0 2 4 (by decide)
  have f5026 := lo 5 0 2 6 (by decide)
  have f5034 := lo 5 0 3 4 (by decide)
  have f5036 := lo 5 0 3 6 (by decide)
  have f5046 := lo 5 0 4 6 (by decide)
  have f5123 := lo 5 1 2 3 (by decide)
  have f5124 := lo 5 1 2 4 (by decide)
  have f5126 := lo 5 1 2 6 (by decide)
  have f5134 := lo 5 1 3 4 (by decide)
  have f5136 := lo 5 1 3 6 (by decide)
  have f5146 := lo 5 1 4 6 (by decide)
  have f5234 := lo 5 2 3 4 (by decide)
  have f5236 := lo 5 2 3 6 (by decide)
  have f5246 := lo 5 2 4 6 (by decide)
  have f5346 := lo 5 3 4 6 (by decide)
  have f6012 := lo 6 0 1 2 (by decide)
  have f6013 := lo 6 0 1 3 (by decide)
  have f6014 := lo 6 0 1 4 (by decide)
  have f6015 := lo 6 0 1 5 (by decide)
  have f6023 := lo 6 0 2 3 (by decide)
  have f6024 := lo 6 0 2 4 (by decide)
  have f6025 := lo 6 0 2 5 (by decide)
  have f6034 := lo 6 0 3 4 (by decide)
  have f6035 := lo 6 0 3 5 (by decide)
  have f6045 := lo 6 0 4 5 (by decide)
  have f6123 := lo 6 1 2 3 (by decide)
  have f6124 := lo 6 1 2 4 (by decide)
  have f6125 := lo 6 1 2 5 (by decide)
  have f6134 := lo 6 1 3 4 (by decide)
  have f6135 := lo 6 1 3 5 (by decide)
  have f6145 := lo 6 1 4 5 (by decide)
  have f6234 := lo 6 2 3 4 (by decide)
  have f6235 := lo 6 2 3 5 (by decide)
  have f6245 := lo 6 2 4 5 (by decide)
  have f6345 := lo 6 3 4 5 (by decide)
  have n0 := fail 2 3 4 6 0 1 5 (by decide)
  have n1 := fail 2 4 3 6 0 1 5 (by decide)
  have n2 := fail 2 6 3 4 0 1 5 (by decide)
  have n3 := fail 2 3 4 5 0 1 6 (by decide)
  have n4 := fail 2 4 3 5 0 1 6 (by decide)
  have n5 := fail 2 5 3 4 0 1 6 (by decide)
  have n6 := fail 2 5 3 6 0 1 4 (by decide)
  have n7 := fail 0 4 5 6 1 2 3 (by decide)
  have n8 := fail 0 2 5 6 1 3 4 (by decide)
  have n9 := fail 0 6 2 3 1 4 5 (by decide)
  have n10 := fail 0 5 2 3 1 4 6 (by decide)
  have n11 := fail 0 2 1 4 3 5 6 (by decide)
  have n12 := fail 0 3 2 4 1 5 6 (by decide)
  have n13 := fail 1 3 4 5 0 2 6 (by decide)
  have n14 := fail 0 2 1 5 3 4 6 (by decide)
  unfold Layout at n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  clear hn fail sy lo h0 h1
  grind (splits := 50) only

private theorem pull {R : Fin 7 → Fin 7 → Prop} (h : Dense R) (s : Equiv.Perm (Fin 7)) :
    Dense (fun i j => R (s i) (s j)) := by
  intro i x y z hd
  exact h _ _ _ _ (hd.map s.injective)

private theorem push {R : Fin 7 → Fin 7 → Prop} (s : Equiv.Perm (Fin 7))
    (h : Fits (fun i j => R (s i) (s j))) : Fits R := by
  obtain ⟨a,b,c,d,x,y,z,hd,hl⟩ := h
  exact ⟨s a,s b,s c,s d,s x,s y,s z,hd.map s.injective,hl⟩

private theorem withClique (R : Fin 7 → Fin 7 → Prop) (sy : ∀ i j, R i j ↔ R j i)
    (lo : Dense R) (f : Fin 4 → Fin 7) (hf : Function.Injective f)
    (hc : Pairwise fun i j => R (f i) (f j)) : Fits R := by
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 4 ≤ 7)) f (Fin.castLE_injective _) hf
  refine push s (getC4 _ (fun i j => sy _ _) (pull lo s) ?_)
  have h (i j : Fin 4) (hij : i ≠ j) : R (s (Fin.castLE (by decide : 4 ≤ 7) i))
      (s (Fin.castLE (by decide : 4 ≤ 7) j)) := by rw [hs, hs]; exact hc hij
  exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)⟩

private theorem improved {R S : Fin 7 → Fin 7 → Prop} (lo : Dense R)
    (inc : ∀ i j, R i j → S i j) {a b : Fin 7} (ne : a ≠ b) (hn : ¬R a b)
    (ha : S a b) : High S a := by
  intro x y hd
  by_cases hx : b = x
  · exact Or.inl (hx ▸ ha)
  by_cases hy : b = y
  · exact Or.inr (hy ▸ ha)
  have hs := lo a b x y (by simp at hd ⊢; grind)
  exact hs.resolve_left hn |>.imp (inc a x) (inc a y)

private theorem withEdge {R S : Fin 7 → Fin 7 → Prop}
    (sy : ∀ i j, R i j ↔ R j i) (sy' : ∀ i j, S i j ↔ S j i)
    (lo : Dense R) (inc : ∀ i j, R i j → S i j)
    {a b : Fin 7} (ne : a ≠ b) (hn : ¬R a b) (ha : S a b) : Fits S := by
  have hx := improved lo inc ne hn ha
  have hy := improved lo inc ne.symm (mt (sy _ _).mpr hn) ((sy' _ _).mp ha)
  have ls : Dense S := fun i x y z h =>
    (lo i x y z h).imp (inc i x) (Or.imp (inc i y) (inc i z))
  have inj : Function.Injective (![a,b] : Fin 2 → Fin 7) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE (by decide : 2 ≤ 7)) _ (Fin.castLE_injective _) inj
  have hs0 : s 0 = a := hs 0
  have hs1 : s 1 = b := hs 1
  refine push s (getC2 _ (fun i j => sy' _ _) (pull ls s) ?_ ?_ ?_)
  · intro x y h
    have h' : [s 0,s x,s y].Nodup := h.map s.injective
    change S (s 0) (s x) ∨ S (s 0) (s y)
    rw [hs0] at h' ⊢
    exact hx _ _ h'
  · intro x y h
    have h' : [s 1,s x,s y].Nodup := h.map s.injective
    change S (s 1) (s x) ∨ S (s 1) (s y)
    rw [hs1] at h' ⊢
    exact hy _ _ h'
  · rwa [hs0,hs1]

private theorem six {α : Type} (P : α → α → Prop) (sym : ∀ x y, P x y → P y x)
    (a b c x y z : α)
    (h : (P a b ∧ P a c ∧ P a x ∧ P a y ∧ P a z) ∧
      (P b c ∧ P b x ∧ P b y ∧ P b z) ∧ (P c x ∧ P c y ∧ P c z) ∧ P x y ∧ P x z ∧ P y z) :
    Pairwise fun i j => P (![a,b,c,x,y,z] i) (![a,b,c,x,y,z] j) := by
  simp only [pairwise_fin_succ_iff, Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero]
  simp [Pairwise] at *
  grind

variable {V : Type} {G : SimpleGraph V}

private def Touch (G : SimpleGraph V) (s t : Set V) : Prop :=
  ∃ u ∈ s, ∃ w ∈ t, G.Adj u w

private theorem swapTouch {s t : Set V} (h : Touch G s t) : Touch G t s := by
  obtain ⟨u,hu,w,hw,huw⟩ := h
  exact ⟨w,hw,u,hu,huw.symm⟩

private theorem touchLeft (s t u : Set V) :
    Touch G (s ∪ t) u ↔ Touch G s u ∨ Touch G t u := by
  simp only [Touch, Set.mem_union]
  grind

private theorem touchRight (s t u : Set V) :
    Touch G s (t ∪ u) ↔ Touch G s t ∨ Touch G s u := by
  simp only [Touch, Set.mem_union]
  grind

private theorem joint {s t : Set V} (hs : (G.induce s).Connected)
    (ht : (G.induce t).Connected) (h : Touch G s t) : (G.induce (s ∪ t)).Connected := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact connected_induce_union hs.preconnected ht.preconnected hx hy hxy

private theorem assemble (G : SimpleGraph V) (v : V) (B : Fin 7 → Set V)
    (conn : ∀ i, (G.induce (B i)).Connected) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (miss : ∀ i, v ∉ B i) (all : ∀ i, Touch G {v} (B i))
    (h : Fits (fun i j => Touch G (B i) (B j))) : HasCompleteMinor G 6 := by
  obtain ⟨a,b,c,d,x,y,z,hd,hl⟩ := h
  refine ⟨![{v}, B a ∪ B b, B c ∪ B d, B x, B y, B z], ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero]
    exact ⟨Connected.of_subsingleton,joint (conn a) (conn b) hl.1,
      joint (conn c) (conn d) hl.2.1,conn x,conn y,conn z,fun i => Fin.elim0 i⟩
  · refine six Disjoint (fun _ _ h => h.symm) _ _ _ _ _ _ ?_
    simp only [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_singleton_left, miss]
    simp at hd
    unfold Pairwise at dis
    grind
  · refine six (Touch G) (fun _ _ => swapTouch) _ _ _ _ _ _ ?_
    simp only [touchLeft, touchRight]
    unfold Layout at hl
    grind

-- A walk in a graph cannot leave a set which is closed under adjacency.
private theorem closedUnder {x y : V} (h : G.Reachable x y) (P : V → Prop)
    (step : ∀ u w, G.Adj u w → P u → P w) : P x → P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (step _ _ h hu)

private theorem exterior [Fintype V] [DecidableRel G.Adj] (reg : ∀ w, G.degree w = 7)
    {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) (hn : ¬G.Adj x y) :
    ∃ z, z ≠ v ∧ ¬G.Adj v z := by
  by_contra! h
  let W := insert v (G.neighborFinset v)
  have hw : W.card = 8 := by
    have hv : v ∉ G.neighborFinset v := by simp
    unfold W
    rw [Finset.card_insert_of_notMem hv, G.card_neighborFinset_eq_degree, reg]
  have he : G.neighborFinset x = W.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      refine Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm, ?_⟩
      by_cases e : y = v
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr (h y e)))
    · rw [Finset.card_erase_of_mem (show x ∈ W from
        Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr hx))), hw,
        G.card_neighborFinset_eq_degree, reg]
  apply hn
  rw [← G.mem_neighborFinset, he]
  exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr hy))⟩

-- Each component outside the closed neighborhood must see a nonedge in the
-- neighborhood, unless its contacts contain a clique on at least four vertices.
private theorem bridge [Fintype V] (G : SimpleGraph V) (v z : V) (hz : z ≠ v) (hnz : ¬G.Adj v z)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (small : ∀ S : Finset V, (∀ x ∈ S, G.Adj v x) → G.IsClique (S : Set V) → S.card < 4) :
    ∃ C : Set V, (G.induce C).Connected ∧ (∀ u ∈ C, u ≠ v ∧ ¬G.Adj v u) ∧
      ∃ x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬G.Adj x y ∧ Touch G {x} C ∧ Touch G {y} C := by
  let W : Set V := {u | u ≠ v ∧ ¬G.Adj v u}
  let D := (G.induce W).connectedComponentMk ⟨z,hz,hnz⟩
  let C : Set V := Subtype.val '' D.supp
  have hc : (G.induce C).Connected := by
    let m : D.toSimpleGraph →g G.induce C :=
      ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩, fun h => h⟩
    apply D.connected_toSimpleGraph.map m
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩,rfl⟩
  have hw (x) (hx : x ∈ C) : x ≠ v ∧ ¬G.Adj v x := by
    obtain ⟨y,_,rfl⟩ := hx
    exact y.2
  refine ⟨C, hc, hw, ?_⟩
  let S := Finset.univ.filter fun x => G.Adj v x ∧ Touch G {x} C
  have mem (x) : x ∈ S ↔ G.Adj v x ∧ Touch G {x} C := by simp [S]
  have hs : ¬G.IsClique (S : Set V) := by
    intro hcl
    have hlen := small S (fun x hx => ((mem x).mp hx).1) hcl
    have hd := cut S hlen hcl
    have hzs : z ∉ S := fun h => hnz ((mem z).mp h).1
    have hvs : v ∉ S := fun h => ((mem v).mp h).1.ne rfl
    have p := hd.preconnected ⟨z,hzs⟩ ⟨v,hvs⟩
    have hzc : z ∈ C := ⟨⟨z,hz,hnz⟩, (D.mem_supp_iff _).mpr rfl, rfl⟩
    have hvc : v ∈ C := by
      refine closedUnder p (fun u => u.val ∈ C) ?_ hzc
      intro x y hxy hx
      have hy : y.val ∈ W := by
        have h : G.Adj x.val y.val := hxy
        constructor
        · intro he
          exact (hw _ hx).2 (he ▸ h.symm)
        · intro hvy
          exact y.2 ((mem _).mpr ⟨hvy,y.val,rfl,x.val,hx,h.symm⟩)
      obtain ⟨x',hx',ex⟩ := hx
      have h : (G.induce W).Adj x' ⟨y.val, hy⟩ := by
        change G.Adj x'.val y.val
        rw [ex]; exact hxy
      exact ⟨⟨y.val,hy⟩,(D.mem_supp_congr_adj h).mp hx',rfl⟩
    exact (hw v hvc).1 rfl
  by_contra h
  apply hs
  intro x hx y hy hxy
  obtain ⟨hvx,htx⟩ := (mem _).mp hx
  obtain ⟨hvy,hty⟩ := (mem _).mp hy
  by_contra hn
  exact h ⟨x,y,hvx,hvy,hxy,hn,htx,hty⟩

private theorem labelDense (G : SimpleGraph V) (v : V) (e : Fin 7 ≃ G.neighborSet v)
    (lo : ∀ i, (((G.comap (fun j => (e j).val))ᶜ).neighborSet i).ncard ≤ 2) :
    Dense (fun i j => G.Adj (e i).val (e j).val) := by
  intro i x y z hd
  by_contra! h
  let N := ((G.comap (fun j => (e j).val))ᶜ).neighborSet i
  simp at hd
  have sub : ({x,y,z} : Set (Fin 7)) ⊆ N := by
    have m (j) : j ∈ N ↔ i ≠ j ∧ ¬G.Adj (e i).val (e j).val := by
      simp only [N, mem_neighborSet, compl_adj, comap_adj]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, m]
    grind
  have le := (Set.ncard_le_ncard sub).trans (lo i)
  rw [Set.ncard_insert_of_notMem (by simp; grind), Set.ncard_pair (by grind)] at le
  omega

private theorem finish [Fintype V] [DecidableRel G.Adj] (v : V) (reg : ∀ w, G.degree w = 7)
    (cut : ∀ S : Finset V, S.card < 4 → G.IsClique (S : Set V) →
      (G.induce ((S : Set V)ᶜ)).Connected)
    (e : Fin 7 ≃ G.neighborSet v)
    (lo : Dense (fun i j => G.Adj (e i).val (e j).val)) : HasCompleteMinor G 6 := by
  let u (i : Fin 7) := (e i).val
  let R := fun i j => G.Adj (u i) (u j)
  have sy : ∀ i j, R i j ↔ R j i := fun _ _ => G.adj_comm _ _
  have nei (i) : G.Adj v (u i) := (e i).2
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  by_cases immediate : Fits R
  · refine assemble G v (fun i => {u i}) (fun i => Connected.of_subsingleton) ?_ ?_ ?_ ?_
    · intro i j h
      exact Set.disjoint_singleton_left.mpr (inj.ne h)
    · exact fun i => (nei i).ne
    · exact fun i => ⟨v,rfl,_,rfl,nei i⟩
    · obtain ⟨a,b,c,d,x,y,z,h,l⟩ := immediate
      refine ⟨a,b,c,d,x,y,z,h,?_⟩
      simpa [Layout, R, Touch] using l
  have small (S : Finset V) (h : ∀ x ∈ S, G.Adj v x) (hc : G.IsClique (S : Set V)) :
      S.card < 4 := by
    by_contra! le
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 4) ≤ Fintype.card (↥S) by simpa using le)
    let g (i : Fin 4) := e.symm ⟨(f i).val, h _ (f i).2⟩
    have hw (i) : u (g i) = (f i).val := by simp [g,u]
    have injf : Function.Injective g := by
      intro i j hij
      apply f.injective
      apply Subtype.ext
      rw [← hw, ← hw, hij]
    apply immediate
    refine withClique R sy lo g injf ?_
    intro i j hij
    unfold R
    rw [hw, hw]
    exact hc (f i).2 (f j).2 (fun h => hij (f.injective (Subtype.ext h)))
  obtain ⟨i,j,ne,hn⟩ : ∃ i j, i ≠ j ∧ ¬R i j := by
    by_contra! h
    exact immediate (withClique R sy lo (Fin.castLE (by decide : 4 ≤ 7))
      (Fin.castLE_injective _) (fun i j hij => h _ _ ((Fin.castLE_injective _).ne hij)))
  obtain ⟨z,hz,hnz⟩ := exterior reg (nei i) (nei j) (inj.ne ne) hn
  obtain ⟨C,hc,off,x,y,hvx,hvy,hxy,hnxy,tx,ty⟩ := bridge G v z hz hnz cut small
  obtain ⟨a,ha⟩ : ∃ a, u a = x := ⟨e.symm ⟨x,hvx⟩, by simp [u]⟩
  obtain ⟨b,hb⟩ : ∃ b, u b = y := ⟨e.symm ⟨y,hvy⟩, by simp [u]⟩
  subst x y
  have hab : a ≠ b := fun h => hxy (congrArg u h)
  let B (i) : Set V := if i = a then {u i} ∪ C else {u i}
  have here (i) : u i ∈ B i := by simp [B]; split <;> simp
  have outside (i) : u i ∉ C := fun h => (off _ h).2 (nei i)
  refine assemble G v B ?_ ?_ ?_ (fun i => ⟨v,rfl,u i,here i,nei i⟩) ?_
  · intro i
    by_cases hi : i = a
    · subst i
      rw [show B a = {u a} ∪ C by simp [B]]
      exact joint Connected.of_subsingleton hc tx
    · rw [show B i = {u i} by simp [B,hi]]
      exact Connected.of_subsingleton
  · intro i j hij
    have h : u i ≠ u j := inj.ne hij
    by_cases hi : i = a <;> by_cases hj : j = a
    · exact (hij (hi.trans hj.symm)).elim
    · rw [show B i = {u i} ∪ C by simp [B,hi],show B j = {u j} by simp [B,hj]]
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_singleton_left.mpr h, Set.disjoint_singleton_right.mpr (outside j)⟩
    · rw [show B i = {u i} by simp [B,hi],show B j = {u j} ∪ C by simp [B,hj]]
      exact Set.disjoint_union_right.mpr
        ⟨Set.disjoint_singleton_left.mpr h,Set.disjoint_singleton_left.mpr (outside i)⟩
    · rw [show B i = {u i} by simp [B,hi],show B j = {u j} by simp [B,hj]]
      exact Set.disjoint_singleton_left.mpr h
  · intro i
    have hv : v ∉ C := fun h => (off _ h).1 rfl
    unfold B
    split <;> simp [hv,(nei i).ne]
  · refine withEdge sy (fun i j => ⟨swapTouch,swapTouch⟩) lo
      (fun i j h => ⟨u i,here i,u j,here j,h⟩) hab hnxy ?_
    obtain ⟨w,hw,t,ht,h⟩ := swapTouch ty
    exact ⟨w,by simp [B,hw],t,by rwa [show B b = {u b} by simp [B,hab.symm]],h⟩


end DenseSeven

open DenseSeven

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1.H2 := by
  intro V _ G _ reg cut v hd
  obtain ⟨e,h⟩ := hd
  exact finish v reg cut e (labelDense G v e h)

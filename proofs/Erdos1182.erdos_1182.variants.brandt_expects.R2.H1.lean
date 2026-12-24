import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R2

/-
# Sparse triangle-free host

We prove a stronger version of R2.H1, allowing 50 times the maximum degree
to be at most n. The proof works for every positive n.

Contract an edge at a vertex of minimum degree d if there is room to put
the vertex back. In the remaining case control both the excess of degrees
over d and the number of positions required outside a maximum independent
set I. In a triangle-free host the vertices with just one neighbour in I
have distinct neighbours there.

Choose a common bijection onto I by a two-stage counting argument. This
gives a lower bound on the sum of the sizes of the lists of allowed moves.
Extend a set of movable vertices, allowing every possible way of filling
the holes left in I. The degree budget ensures that we can always extend
until there are enough holes. Then pick the filling and perform the moves.
-/

open Finset SimpleGraph
open scoped Classical

namespace BrandtSparse

/- The three contraction and extension lemmas below are from the Apache-2.0
reduction by @qtyan0721 (AI-assisted with OpenAI Codex), lines 450–586.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R3.lean
See also https://github.com/lefttosolve2/open-math-agents/pull/324634
They are included here since the H1 target imports R2 only. -/
/-- Contract one edge. The cost in edges is at least one and the cost
in vertices is exactly one, even in the presence of common neighbours.
The output is a placement with exactly the specified collision. -/
lemma fold_edge {W V : Type} [Fintype W] (J : SimpleGraph W) (B : SimpleGraph V)
    (conn : J.Connected) {x y : W} (e : J.Adj x y)
    (ih : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U + 1 = Fintype.card W → K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard →
      K.IsContained B) :
    ∃ f : W → V, f x = f y ∧
      (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
      (∀ a b, J.Adj a b → f a ≠ f b → B.Adj (f a) (f b)) := by
  classical
  let U := {w : W // w ≠ x}
  let p (a : W) : U := if h : a ≠ x then ⟨a,h⟩ else ⟨y,e.ne.symm⟩
  have px : p x = p y := by simp [p, e.ne.symm]
  have back (w : U) : p w.val = w := by simp [p,w.property]
  let S := J.edgeSet \ {s(x,y)}
  let K := fromEdgeSet (Sym2.map p '' S)
  have step (a b : W) (ab : J.Adj a b) (ne : p a ≠ p b) : K.Adj (p a) (p b) := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨s(a,b), ⟨ab, ?_⟩, rfl⟩, ne⟩
    intro bad
    have eq := congrArg (Sym2.map p) (show s(a,b) = s(x,y) from bad)
    rw [Sym2.map_mk, Sym2.map_mk, px, Sym2.eq_iff] at eq
    rcases eq with h | h <;> exact ne (h.1.trans h.2.symm)
  have lift {a b : W} (q : J.Walk a b) : K.Reachable (p a) (p b) := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c ab _ rest =>
      by_cases h : p a = p b
      · rw [h]; exact rest
      exact (step a b ab h).reachable.trans rest
  have kc : K.Connected := by
    refine (connected_iff K).mpr ⟨?_, ⟨p y⟩⟩
    intro a b
    obtain ⟨q⟩ := conn a.val b.val
    simpa only [back] using lift q
  have edge : K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard := by
    have hl : K.edgeSet ⊆ Sym2.map p '' S := by
      unfold K
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have bound : K.edgeSet.ncard ≤ S.ncard := (Set.ncard_le_ncard hl).trans
      (Set.ncard_image_le (f := Sym2.map p) (s := S))
    exact (Nat.add_le_add_right bound 1).trans_eq
      (Set.ncard_sdiff_singleton_add_one (show s(x,y) ∈ J.edgeSet from e))
  have size : Fintype.card U + 1 = Fintype.card W := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    change Fintype.card {a // ¬ a = x} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp (ih U K kc size edge)
  refine ⟨fun a => f (p a), congrArg f px, ?_, ?_⟩
  · intro a b ha hb h
    have t := congrArg Subtype.val (f.injective h)
    simpa only [p, dif_pos ha, dif_pos hb] using t
  · intro a b h ne
    exact hf (step a b h (fun eq => ne (congrArg f eq)))

/-- Choose a fresh position for one end, optionally avoiding a position
already chosen for the other end. Only external neighbours matter. -/
lemma fresh {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) (f : W → V) {x y : W}
    (e : J.Adj x y) (same : f x = f y) (T : Finset V) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (room : Fintype.card W + ((J.neighborSet x).ncard - 1) * D + T.card ≤ Fintype.card V) :
    ∃ p, p ∉ T ∧ (∀ w, p ≠ f w) ∧
      ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w) := by
  classical
  let A := (Finset.univ.erase x).image f
  let L := (J.neighborFinset x).erase y
  let B := L.biUnion (fun w => C.neighborFinset (f w))
  have la : A.card ≤ Fintype.card W - 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have ll : L.card = (J.neighborSet x).ncard - 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset J x y).mpr e)]
    simp [← Set.ncard_coe_finset]
  have lb : B.card ≤ L.card * D := by
    apply Finset.card_biUnion_le_card_mul
    intro w _
    simpa [← Set.ncard_coe_finset] using deg (f w)
  have total : (A ∪ B ∪ T).card < (Finset.univ : Finset V).card := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    have := Finset.card_union_le A B
    have := Finset.card_union_le (A ∪ B) T
    rw [ll] at lb
    rw [Finset.card_univ]
    omega
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  simp only [Finset.mem_union, not_or] at hp
  have free (w : W) : p ≠ f w := by
    intro h
    apply hp.1.1
    by_cases hw : w = x
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨e.ne.symm,Finset.mem_univ _⟩,
        by rw [← same, ← hw, ← h]⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩, h.symm⟩
  refine ⟨p,hp.2,free,fun w ne adj => (compl_adj C _ _).mpr ⟨free w, fun red => ?_⟩⟩
  exact hp.1.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr
    ⟨ne,(mem_neighborFinset J _ _).mpr adj⟩,(mem_neighborFinset C _ _).mpr red.symm⟩)

/-- One endpoint alone can be moved if its entire neighbourhood
does not have enough red capacity. -/
lemma single {W V : Type} [Fintype W] [Fintype V] (J : SimpleGraph W)
    (C : SimpleGraph V) {x y : W} (e : J.Adj x y) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (room : Fintype.card W + (J.neighborSet x).ncard * D ≤ Fintype.card V) :
    J.IsContained Cᶜ := by
  classical
  have cap : (C.neighborFinset (f y)).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg (f y)
  have pos := Set.ncard_sdiff_singleton_add_one (show y ∈ J.neighborSet x from e)
  rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ J.neighborSet x from e)] at pos
  have m := congrArg (fun i => i * D) pos
  simp only [Nat.add_mul, one_mul] at m
  obtain ⟨p,hp,fp,lp⟩ := fresh J C f e same (C.neighborFinset (f y)) D deg (by omega)
  have ok (w : W) (hw : J.Adj x w) : Cᶜ.Adj p (f w) := by
    by_cases h : w = y
    · subst w
      exact (compl_adj C _ _).mpr ⟨fp _,fun r => hp ((mem_neighborFinset C _ _).mpr r.symm)⟩
    exact lp w h hw
  let g (a : W) := if a = x then p else f a
  have one : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a = x
  · subst a; simpa [g,ab.ne.symm] using ok _ ab
  by_cases bx : b = x
  · subst b; simpa [g,ab.ne] using (ok _ ab.symm).symm
  simpa only [g,if_neg ax,if_neg bx] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

/-- E counts the total excess above minimum degree d. The first estimate
links that excess to the number s-D of extra guest vertices. -/
theorem scale {n s a m d q D E : ℕ}
    (hd : 0 < D) (big : 50*D ≤ n) (hs : s ≤ n) (ha : D ≤ a) (hsa : a < s)
    (low : 2*n ≤ s + d*D) (upper : s*d+E ≤ 2*n+2*s+2)
    (lt : d < s) (hsize : m+a = 2*n-1) (hpriv : 2*(m+a) ≤ a*D+3*a)
    (hq : q = (d+1)/2) :
    3*q ≤ a ∧ 80*D + 8*q*D ≤ 5*m ∧
    (s-a)*(m+a) + (2*(s-a)*d + E)*D + E*D < a*(10*D) := by
  have d50 : 50 ≤ d :=
    Nat.le_of_mul_le_mul_right (show 50*D ≤ d*D by omega) hd
  have sd : (s-D)*d + E ≤ 3*s + 2 := by
    have le := Nat.mul_le_mul_right d (show D ≤ s by omega)
    rw [mul_comm D] at le
    rw [Nat.sub_mul, mul_comm D d]
    omega
  have slim := Nat.mul_le_mul_left (s-D) d50
  have slim' : 50*(s-D) ≤ 3*s+2 := by rw [mul_comm]; omega
  have ek : (s-a)*d + E ≤ 3*s + 2 := by
    have := Nat.mul_le_mul_right d (show s-a ≤ s-D by omega)
    omega
  have bd : d*D ≤ 2*n+2*D := by
    have sub : (s-D)*d + D*d = s*d := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    rw [mul_comm D] at sub
    omega
  have bq : 2*q*D ≤ 2*n+3*D := by
    have := Nat.mul_le_mul_right D (show 2*q ≤ d+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have comp : 3*q ≤ a :=
    Nat.le_of_mul_le_mul_right (show 3*q*D ≤ a*D by
      have heq : 2*(3*q*D) = 3*(2*q*D) := by ring
      omega) hd
  refine ⟨comp, ?_, ?_⟩
  · have : 8*q*D = 4*(2*q*D) := by ring
    omega
  · have km := Nat.mul_le_mul_left (s-a) (show m+a ≤ (d+2)*D by
      rw [add_mul]; omega)
    have kl : 3*((s-a)*d)+2*(s-a)+2*E < 10*a := by omega
    have kn := Nat.mul_lt_mul_of_pos_right kl hd
    calc
      _ ≤ (s-a)*((d+2)*D) + (2*(s-a)*d + E)*D + E*D := by omega
      _ = (3*((s-a)*d)+2*(s-a)+2*E)*D := by ring
      _ < 10*a*D := kn
      _ = _ := by ring

/-- An independence bound from the edges crossing a maximum independent set.
In a triangle-free graph, two outside vertices with the same unique neighbor
in the set could replace that neighbor and enlarge the set. -/
theorem indep_bound {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (I : Finset V) (D : ℕ)
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hm : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card ≤ I.card)
    (hd : ∀ x, C.degree x ≤ D) :
    2 * Fintype.card V ≤ I.card * D + 3 * I.card := by
  let J := Iᶜ
  let N := fun x => I.filter (C.Adj x)
  let S := J.filter fun x => (N x).card = 1
  have extend {A : Finset V} {v : V} (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y)
      (hv : ∀ y ∈ A, ¬ C.Adj v y) :
      ∀ x ∈ insert v A, ∀ y ∈ insert v A, ¬ C.Adj x y := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact C.irrefl hxy
    · exact hv y hy' hxy
    · exact hv x hx' hxy.symm
    · exact hA x hx' y hy' hxy
  have pos : ∀ x ∈ J, 0 < (N x).card := by
    intro x hx
    by_contra hz
    have hn : ∀ i ∈ I, ¬ C.Adj x i := by
      intro i hi' hxi
      exact hz (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi', hxi⟩⟩)
    have h := hm _ (extend hi hn)
    rw [card_insert_of_notMem (mem_compl.mp hx)] at h
    omega
  -- The unique neighbor map on S is injective.
  have single : S.card ≤ I.card := by
    let f := fun x => if h : (N x).card = 1 then
      Classical.choose (card_eq_one.mp h) else x
    have eq : ∀ x ∈ S, N x = {f x} := by
      intro x hx
      have h : (N x).card = 1 := (mem_filter.mp hx).2
      unfold f
      rw [dif_pos h]
      exact Classical.choose_spec (card_eq_one.mp h)
    have mem : ∀ x ∈ S, f x ∈ I ∧ C.Adj x (f x) := by
      intro x hx
      have h : f x ∈ N x := by rw [eq x hx]; exact mem_singleton_self _
      exact mem_filter.mp h
    refine card_le_card_of_injOn f (fun x hx => (mem x hx).1) ?_
    intro x hx y hy he
    by_contra hne
    have hx' : x ∉ I := mem_compl.mp (mem_filter.mp hx).1
    have hy' : y ∉ I := mem_compl.mp (mem_filter.mp hy).1
    have hxy : ¬ C.Adj x y := by
      have hfy := (mem y hy).2
      rw [← he] at hfy
      exact hc (f x) x y (mem x hx).2.symm hfy.symm
    have erase : ∀ z ∈ S, f z = f x → ∀ i ∈ I.erase (f x), ¬ C.Adj z i := by
      intro z hz hf i hix hzi
      obtain ⟨hne', hI⟩ := mem_erase.mp hix
      have h : i ∈ N z := mem_filter.mpr ⟨hI, hzi⟩
      rw [eq z hz, hf] at h
      exact hne' (mem_singleton.mp h)
    have hA := extend (A := I.erase (f x))
      (fun u hu v hv => hi u (mem_erase.mp hu).2 v (mem_erase.mp hv).2)
      (erase y hy he.symm)
    have hB := hm _ (extend (v := x) hA (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact erase x hx rfl z hz))
    have hnx : x ∉ insert y (I.erase (f x)) := by simp [hne, hx']
    have hny : y ∉ I.erase (f x) := by simp [hy']
    rw [card_insert_of_notMem hnx, card_insert_of_notMem hny,
      card_erase_of_mem (mem x hx).1] at hB
    omega
  -- Count the edges between I and J from both ends.
  have upper : (∑ x ∈ J, (N x).card) ≤ I.card * D := by
    calc
      _ = ∑ i ∈ I, (J.filter fun x => C.Adj x i).card := by
        simp only [N, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ I, D := by
        refine sum_le_sum ?_
        intro i _
        apply le_trans _ (hd i)
        rw [← C.card_neighborFinset_eq_degree i]
        exact card_le_card fun x hx => (C.mem_neighborFinset i x).mpr (mem_filter.mp hx).2.symm
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have lower : J.card * 2 ≤ (∑ x ∈ J, (N x).card) + S.card := by
    calc
      _ = ∑ _x ∈ J, 2 := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ J, ((N x).card + if (N x).card = 1 then 1 else 0) := by
        refine sum_le_sum ?_
        intro x hx
        have hp := pos x hx
        split <;> omega
      _ = _ := by rw [sum_add_distrib]; unfold S; rw [card_filter]
  have partition : I.card + J.card = Fintype.card V := card_add_card_compl I
  omega

private def clearMaps {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : Finset A) (Z : Finset B) : Finset (A ≃ B) :=
  univ.filter fun f => ∀ x ∈ T, f x ∉ Z

/-- An equivalence avoiding Z on T that fails on P has a witness in P.
Swap that witness with any point outside T and record its old image.
The record recovers the swapped point, hence also the original equivalence. -/
private theorem avoid_step {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T P : Finset A) (Z : Finset B) (hd : Disjoint T P) :
    (Fintype.card A - T.card) * ((clearMaps T Z).card - (clearMaps (T ∪ P) Z).card) ≤
      P.card * Z.card * (clearMaps T Z).card := by
  let F := clearMaps T Z \ clearMaps (T ∪ P) Z
  have bad (f : A ≃ B) (hf : f ∈ F) : ∃ w ∈ P, f w ∈ Z := by
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hf
    by_contra fail
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp ht).2 x hx
    · exact fun hz => fail ⟨x, hx, hz⟩
  let pick (p : A × (A ≃ B)) : A :=
    if h : p.2 ∈ F then Classical.choose (bad p.2 h) else p.1
  let moved (p : A × (A ≃ B)) := (Equiv.swap p.1 (pick p)).trans p.2
  let record (p : A × (A ≃ B)) := ((pick p, p.2 (pick p)), moved p)
  have recovery (p : A × (A ≃ B)) : moved p p.1 = p.2 (pick p) := by
    simp only [moved, Equiv.trans_apply, Equiv.swap_apply_left]
  have hinj : Function.Injective record := by
    intro p s h
    have hw : pick p = pick s := congrArg (fun r => r.1.1) h
    have hz : p.2 (pick p) = s.2 (pick s) := congrArg (fun r => r.1.2) h
    have hg : moved p = moved s := congrArg Prod.snd h
    have hx : p.1 = s.1 := by
      apply (moved p).injective
      rw [recovery, hz, hg, recovery]
    refine Prod.ext hx ?_
    unfold moved at hg
    rw [hx, hw] at hg
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (Equiv.swap s.1 (pick s)).surjective y
    exact congrArg (fun g : A ≃ B => g x) hg
  have hcount : (Tᶜ ×ˢ F).card ≤ ((P ×ˢ Z) ×ˢ clearMaps T Z).card := by
    refine card_le_card_of_injOn record ?_ hinj.injOn
    intro p hp
    obtain ⟨hx, hf⟩ := mem_product.mp hp
    have hw : pick p ∈ P ∧ p.2 (pick p) ∈ Z := by
      unfold pick
      rw [dif_pos hf]
      exact Classical.choose_spec (bad p.2 hf)
    refine mem_product.mpr ⟨mem_product.mpr hw, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro y hy
    have hyx : y ≠ p.1 := fun he => mem_compl.mp hx (he ▸ hy)
    have hyw : y ≠ pick p := fun he => disjoint_left.mp hd hy (he.symm ▸ hw.1)
    change p.2 (Equiv.swap p.1 (pick p) y) ∉ Z
    rw [Equiv.swap_apply_of_ne_of_ne hyx hyw]
    exact (mem_filter.mp (mem_sdiff.mp hf).1).2 y hy
  have hsub : clearMaps (T ∪ P) Z ⊆ clearMaps T Z := by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, fun x hx =>
      (mem_filter.mp hf).2 x (mem_union.mpr (.inl hx))⟩
  unfold F at hcount
  rw [card_product, card_product, card_product, card_compl, card_sdiff_of_subset hsub] at hcount
  exact hcount

private theorem avoid_arithmetic (a q z M m r : ℕ)
    (ha : 0 < a) (hc : 3*q ≤ a)
    (h₁ : a * (M-m) ≤ z*M) (h₂ : (a-q) * (m-r) ≤ z*m) :
    5*a*M ≤ 8*a*r + 8*z*M := by
  by_cases h : 5*a ≤ 8*z
  · exact (Nat.mul_le_mul_right M h).trans (Nat.le_add_left _ _)
  have h₃ : 2*a * (m-r) ≤ 3*z*m := by
    calc
      _ ≤ 3*(a-q) * (m-r) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_assoc 3 z]; exact Nat.mul_le_mul_left 3 h₂
  rw [Nat.mul_sub] at h₁ h₃
  have t₁ : a*M ≤ a*m + z*M := by omega
  have t₂ : 2*a*m ≤ 2*a*r + 3*z*m := by omega
  have sq : 4*a*z ≤ a*a + 4*z*z := by
    rcases le_total a (2*z) with h' | h'
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h'
      nlinarith only [congrArg (fun x => x*x) hu, Nat.mul_le_mul_left a hu.le,
        Nat.mul_le_mul_left a hu.ge, Nat.zero_le (u*u)]
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h'
      rw [hu]
      nlinarith
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 3*z ≤ 2*a by omega)
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [Nat.mul_le_mul_left u t₁, Nat.mul_le_mul_left a t₂,
    congrArg (fun b => b*(a*M)) hu, congrArg (fun b => b*(a*m)) hu,
    congrArg (fun b => b*(z*M)) hu, Nat.mul_le_mul_right M sq]

/-- Count bijections avoiding a forbidden rectangle by splitting its inputs
into two groups of size at most q. -/
theorem avoid {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (R : Finset A) (Z : Finset B) (q : ℕ)
    (hr : R.card ≤ 2*q) (hc : 3*q ≤ Fintype.card A) :
    5 * Fintype.card A * Fintype.card (A ≃ B) ≤
      8 * Fintype.card A * (Finset.univ.filter (fun f : A ≃ B => ∀ x ∈ R, f x ∉ Z)).card +
      8 * q * Z.card * Fintype.card (A ≃ B) := by
  by_cases hb : Fintype.card B = 0
  · rw [Fintype.card_congr e, hb]
    simp
  have ha : 0 < Fintype.card A := by rw [Fintype.card_congr e]; omega
  obtain ⟨T, ht, hsize⟩ := exists_subset_card_eq (min_le_right q R.card)
  let P := R \ T
  have htq : T.card ≤ q := by omega
  have hpq : P.card ≤ q := by
    unfold P
    rw [card_sdiff_of_subset ht]
    omega
  have hempty : clearMaps (∅ : Finset A) Z = univ := by simp [clearMaps]
  have hdis : Disjoint T P := disjoint_left.mpr fun _ hx hp => (mem_sdiff.mp hp).2 hx
  have hu : T ∪ P = R := union_sdiff_of_subset ht
  rw [Nat.mul_assoc 8 q Z.card]
  apply avoid_arithmetic _ q _ _ (clearMaps T Z).card _ ha hc
  · have first := avoid_step (∅ : Finset A) T Z (by simp)
    rw [empty_union, hempty, card_univ, card_empty, Nat.sub_zero] at first
    exact first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htq))
  · have next := avoid_step T P Z hdis
    rw [hu] at next
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left htq _)).trans
      (next.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq)))

private theorem row_arithmetic (a s D q M z r : ℕ) (ha : 0 < a)
    (hb : 80*D + 8*q*D ≤ 5*s) (hz : z ≤ a*D)
    (h : s * (5*a*M) ≤ 8*a*r + 8*q*z*M) :
    10*D*M ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*a by omega)
  linarith only [h, Nat.mul_le_mul_right (a*M) hb,
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left (8*q) hz)]

/-- Sum the avoidance estimate over the available target vertices.
This gives the desired average size of a single truncated list. -/
private theorem row_count {A B Y : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (R : Finset A) (S : Finset Y) (Z : Y → Finset B)
    (D q : ℕ) (ha : 0 < Fintype.card A) (hr : R.card ≤ 2*q)
    (qa : 3*q ≤ Fintype.card A) (hb : 80*D + 8*q*D ≤ 5*S.card)
    (hz : ∑ y ∈ S, (Z y).card ≤ Fintype.card A * D) :
    10*D * Fintype.card (A ≃ B) ≤
      ∑ f : A ≃ B, (S.filter fun y => ∀ x ∈ R, f x ∉ Z y).card := by
  let count (y : Y) := (univ.filter fun f : A ≃ B => ∀ x ∈ R, f x ∉ Z y).card
  have hcount : ∑ y ∈ S, count y =
      ∑ f : A ≃ B, (S.filter fun y => ∀ x ∈ R, f x ∉ Z y).card := by
    unfold count
    simp only [Finset.card_filter]
    exact sum_comm
  rw [← hcount]
  apply row_arithmetic _ _ _ _ _ _ _ ha hb hz
  have h := sum_le_sum (s := S) (fun y _ => avoid e R (Z y) q hr qa)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum,
    ← sum_mul, ← mul_sum] at h
  exact h

/-- Choose a single equivalence attaining at least the average of the
total list size. The restrictions may differ from row to row. -/
private theorem simultaneous_lists {A B X Y : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (T : Finset X) (R : X → Finset A)
    (S : Finset Y) (Z : Y → Finset B) (D q : ℕ) (ha : 0 < Fintype.card A)
    (hr : ∀ x, (R x).card ≤ 2*q) (qa : 3*q ≤ Fintype.card A)
    (hb : 80*D + 8*q*D ≤ 5*S.card) (hz : ∑ y ∈ S, (Z y).card ≤ Fintype.card A * D) :
    ∃ f : A ≃ B, T.card * (10*D) ≤
      ∑ x ∈ T, (S.filter fun y => ∀ z ∈ R x, f z ∉ Z y).card := by
  let total (f : A ≃ B) := ∑ x ∈ T, (S.filter fun y => ∀ z ∈ R x, f z ∉ Z y).card
  obtain ⟨f, _, hf⟩ := exists_max_image univ total ⟨e, mem_univ _⟩
  have hm : 0 < Fintype.card (A ≃ B) := Fintype.card_pos_iff.mpr ⟨e⟩
  refine ⟨f, Nat.le_of_mul_le_mul_right ?_ hm⟩
  calc
    T.card * (10*D) * Fintype.card (A ≃ B) =
        ∑ _x ∈ T, 10*D * Fintype.card (A ≃ B) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]
    _ ≤ ∑ x ∈ T, ∑ g : A ≃ B, (S.filter fun y => ∀ z ∈ R x, g z ∉ Z y).card :=
      sum_le_sum fun x _ => row_count e (R x) S Z D q ha (hr x) qa hb hz
    _ = ∑ g, total g := sum_comm
    _ ≤ ∑ _g : A ≃ B, total f := sum_le_sum hf
    _ = total f * Fintype.card (A ≃ B) := by
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- Each element of I rules out at most D vertices outside I. -/
private theorem forbidden_sum {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (I : Finset V)
    (D : ℕ) (hd : ∀ y, C.degree y ≤ D) :
    ∑ y ∈ Iᶜ, ((univ : Finset I).filter fun i => C.Adj y i.val).card ≤ I.card * D := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, D := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_boole, Nat.cast_id]
      apply le_trans _ (hd i)
      rw [← C.card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (C.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.symm
    _ = I.card * D := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]

/-- Reinstating one omitted neighbor deletes at most D list entries. -/
private theorem restore_bound {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
    (C : SimpleGraph V) [DecidableRel C.Adj] (D : ℕ) (hd : ∀ y, C.degree y ≤ D)
    (N R : Finset A) (f : A → V) (L : Finset V) (k d : ℕ)
    (hr : R ⊆ N) (hc : R.card = min d N.card) (hk : N.card ≤ k) :
    L.card ≤ (L \ (N \ R).biUnion (fun z => C.neighborFinset (f z))).card + (k-d)*D := by
  have hsize : (N \ R).card ≤ k-d := by
    rw [card_sdiff_of_subset hr, hc]
    omega
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _)
    ((card_biUnion_le_card_mul _ _ D (fun z _ => hd (f z))).trans
      (Nat.mul_le_mul_right _ hsize)))

/-- Assign U to I and give each vertex a list of possible images outside I,
respecting every adjacency constraint to the assigned vertices. -/
theorem lists {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (C : SimpleGraph V) [DecidableRel C.Adj]
    (U : Finset W) (I : Finset V) (D d q E : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (he : (∑ x, (G.degree x - d)) = E)
    (hu : U.card = I.card) (ha : 0 < I.card) (hq : d ≤ 2*q) (qa : 3*q ≤ I.card)
    (hb : 80*D + 8*q*D ≤ 5*Iᶜ.card) :
    ∃ (f : W → V) (L : W → Finset V), Set.InjOn f ↑U ∧ (∀ x ∈ U, f x ∈ I) ∧
      (∀ x ∈ U, ∀ y ∈ L x, y ∉ I ∧ ∀ z ∈ U, G.Adj x z → ¬ C.Adj y (f z)) ∧
      U.card * (10*D) ≤ (∑ x ∈ U, (L x).card) + E*D := by
  let N (x : W) := (univ : Finset U).filter fun z => G.Adj x z.val
  let Z (y : V) := (univ : Finset I).filter fun i => C.Adj y i.val
  let e : ↥U ≃ ↥I := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hu)
  have hn (x : W) : (N x).card ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn Subtype.val
      (fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2) Subtype.val_injective.injOn
  choose R hsub hsize using (fun x : W => exists_subset_card_eq (min_le_right d (N x).card))
  have hr (x : W) : (R x).card ≤ 2*q := by rw [hsize]; exact (min_le_left _ _).trans hq
  have hcard : Fintype.card U = I.card := (Fintype.card_coe U).trans hu
  obtain ⟨p, hp⟩ := simultaneous_lists e U R Iᶜ Z D q (by rw [hcard]; exact ha)
    hr (by rw [hcard]; exact qa) hb (by rw [hcard]; exact forbidden_sum C I D hd)
  let f : W → V := Function.extend (fun u : U => u.val) (fun u => (p u).val)
    (fun _ => Classical.arbitrary V)
  have hf (u : U) : f u = (p u).val := Subtype.val_injective.extend_apply _ _ u
  let start (x : W) := Iᶜ.filter fun y => ∀ z ∈ R x, p z ∉ Z y
  let omitted (x : W) := (N x \ R x).biUnion fun z => C.neighborFinset (p z).val
  let L (x : W) := start x \ omitted x
  refine ⟨f, L, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz heq
    rw [hf ⟨x, hx⟩, hf ⟨z, hz⟩] at heq
    exact congrArg Subtype.val (p.injective (Subtype.ext heq))
  · intro x hx
    rw [hf ⟨x, hx⟩]
    exact (p ⟨x, hx⟩).property
  · intro x _ y hy
    obtain ⟨hstart, hmiss⟩ := mem_sdiff.mp hy
    obtain ⟨hout, hgood⟩ := mem_filter.mp hstart
    refine ⟨mem_compl.mp hout, ?_⟩
    intro z hz hxz hbad
    let u : U := ⟨z, hz⟩
    rw [hf u] at hbad
    by_cases h : u ∈ R x
    · exact hgood u h (mem_filter.mpr ⟨mem_univ _, hbad⟩)
    · exact hmiss (mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxz⟩, h⟩,
        (C.mem_neighborFinset _ _).mpr hbad.symm⟩)
  · have hrestore (x : W) : (start x).card ≤ (L x).card + (G.degree x - d)*D :=
      restore_bound C D hd (N x) (R x) (fun z => (p z).val) (start x)
        (G.degree x) d (hsub x) (hsize x) (hn x)
    have hsum := sum_le_sum (s := U) (fun x _ => hrestore x)
    rw [sum_add_distrib, ← sum_mul] at hsum
    have hE : ∑ x ∈ U, (G.degree x - d) ≤ E := by
      rw [← he]
      exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hp.trans (hsum.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ hE)))

/-- If the total list size exceeds the cost of all current constraints,
some vertex outside the current set still has room in its list. -/
theorem growth {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) (I : Finset V)
    (D d E : ℕ) (L : W → Finset V)
    (hl : ∀ x ∈ U, ∀ y ∈ L x, y ∉ I)
    (he : (∑ x, (G.degree x - d)) = E) (hu : U.card = I.card)
    (hbig : U.card * (10*D) ≤ (∑ x ∈ U, (L x).card) + E*D)
    (hsmall : (Uᶜ).card*((Iᶜ).card+I.card) + (2*(Uᶜ).card*d + E)*D + E*D <
      I.card*(10*D)) :
    ∀ X : Finset W, X ⊆ U → X.card < (Uᶜ).card →
      ∃ x ∈ U, x ∉ X ∧ X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card := by
  intro X hX hx
  let H := X ∪ Uᶜ
  let k := (Uᶜ).card
  let m := (Iᶜ).card
  have hxk : X.card ≤ k := hx.le
  have hsize : H.card ≤ 2*k := by
    have h : H.card ≤ X.card + k := card_union_le X Uᶜ
    omega
  -- Count incidences into H by their endpoints in H.
  have hcross : (∑ x ∈ U, (G.neighborFinset x ∩ H).card) ≤ ∑ v ∈ H, G.degree v := by
    calc
      _ = ∑ x ∈ U, ∑ v ∈ H, if G.Adj x v then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_filter]
        congr 1
        ext v
        simp [and_comm]
      _ = ∑ v ∈ H, ∑ x ∈ U, if G.Adj x v then 1 else (0 : ℕ) := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun v _ => ?_
        rw [← card_filter, ← G.card_neighborFinset_eq_degree]
        exact card_le_card fun x hx' => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx').2.symm
  have hdegree : (∑ v ∈ H, G.degree v) ≤ 2*k*d + E := by
    calc
      _ ≤ ∑ v ∈ H, (d + (G.degree v - d)) :=
        sum_le_sum fun v _ => by omega
      _ = H.card*d + ∑ v ∈ H, (G.degree v - d) := by
        rw [sum_add_distrib]
        congr 1
        exact sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := by
        rw [← he]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hsize)
          (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  by_contra hnone
  -- For x in X use only the list cap. For each remaining x use failure to grow.
  have hlocal (x : W) (hU : x ∈ U) :
      (L x).card ≤ ((if x ∈ X then 1 else 0)*m + k) +
        (G.neighborFinset x ∩ H).card * D := by
    by_cases h : x ∈ X
    · have cap : (L x).card ≤ m :=
        card_le_card (show L x ⊆ Iᶜ from fun y hy => mem_compl.mpr (hl x hU y hy))
      rw [if_pos h, Nat.one_mul]
      omega
    · have fail : (L x).card ≤ X.card + (G.neighborFinset x ∩ H).card * D :=
        le_of_not_gt fun hlt => hnone ⟨x, hU, h, hlt⟩
      rw [if_neg h, Nat.zero_mul, Nat.zero_add]
      exact fail.trans (Nat.add_le_add_right hxk _)
  have hcount : (∑ x ∈ U, if x ∈ X then 1 else (0 : ℕ)) = X.card := by
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hX h, h⟩⟩
  have hsum : (∑ x ∈ U, (L x).card) ≤ k*(m+I.card) + (2*k*d + E)*D := by
    calc
      _ ≤ _ := sum_le_sum hlocal
      _ = (X.card*m + U.card*k) + (∑ x ∈ U, (G.neighborFinset x ∩ H).card)*D := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hcount]
        have hc : (∑ _x ∈ U, k) = U.card*k := sum_const_nat (fun _ _ => rfl)
        rw [hc]
      _ ≤ _ := by
        rw [hu, Nat.mul_comm I.card k, Nat.mul_add]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right m hxk) _)
          (Nat.mul_le_mul_right D (hcross.trans hdegree))
  rw [hu] at hbig
  exact (Nat.not_lt_of_ge (hbig.trans (Nat.add_le_add_right hsum _))) hsmall

/-- Choose the moving set before fixing the images of the other vertices. -/
private theorem move_set {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (G : SimpleGraph W) [DecidableRel G.Adj]
    (C : SimpleGraph V) [DecidableRel C.Adj] (U : Finset W)
    (D : ℕ) (hd : ∀ y, C.degree y ≤ D) (L : W → Finset V)
    (grow : ∀ X : Finset W, X ⊆ U → X.card < Uᶜ.card → ∃ x ∈ U, x ∉ X ∧
      X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card)
    (n : ℕ) (hn : n ≤ Uᶜ.card) :
    ∃ X : Finset W, X ⊆ U ∧ X.card = n ∧
      ∀ h : W → V, ∃ g : W → V, (∀ z, z ∉ X → g z = h z) ∧
        Set.InjOn g ↑X ∧ (∀ x ∈ X, g x ∈ L x) ∧
        ∀ x ∈ X, ∀ z ∈ X ∪ Uᶜ, G.Adj x z → ¬ C.Adj (g x) (g z) := by
  induction n with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, fun h => ⟨h, ?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨X, sub, size, ext⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨x, hxU, hx, hL⟩ := grow X sub (by omega)
    refine ⟨insert x X, insert_subset hxU sub, by rw [card_insert_of_notMem hx, size], ?_⟩
    intro h
    obtain ⟨g, outside, ginj, good, safe⟩ := ext h
    let N := G.neighborFinset x ∩ (X ∪ Uᶜ)
    let bad := N.biUnion fun z => C.neighborFinset (g z)
    have bound : bad.card ≤ N.card * D := by
      apply card_biUnion_le_card_mul
      intro z _
      rw [card_neighborFinset_eq_degree]
      exact hd _
    have hlt : (X.image g ∪ bad).card < (L x).card :=
      lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound)) hL
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card hlt
    let g' (z : W) := if z = x then y else g z
    have atx : g' x = y := if_pos rfl
    have old (z : W) (hz : z ≠ x) : g' z = g z := if_neg hz
    have diff (z : W) (hz : z ∈ X) : z ≠ x := fun he => hx (he ▸ hz)
    have prior (z : W) (hz : z ∈ insert x X ∪ Uᶜ) (hne : z ≠ x) :
        z ∈ X ∪ Uᶜ := by simpa only [mem_union, mem_insert, hne, false_or] using hz
    have next_safe (z : W) (hz : z ∈ insert x X ∪ Uᶜ) (e : G.Adj x z) :
        ¬ C.Adj (g' x) (g' z) := by
      rw [atx, old z e.ne.symm]
      intro clash
      have hzN : z ∈ N :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr e, prior z hz e.ne.symm⟩
      exact fresh (mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨z, hzN, (C.mem_neighborFinset (g z) y).mpr clash.symm⟩)))
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hne : z ≠ x := fun e => hz (e.symm ▸ mem_insert_self x X)
      exact (old z hne).trans (outside z (fun mem => hz (mem_insert_of_mem mem)))
    · rw [coe_insert]
      apply (Set.injOn_insert (show x ∉ (X : Set W) from hx)).mpr
      constructor
      · intro a ha b hb he
        rw [old a (diff a ha), old b (diff b hb)] at he
        exact ginj ha hb he
      · rintro ⟨z, hz, he⟩
        rw [old z (diff z hz), atx] at he
        exact fresh (mem_union.mpr (.inl (mem_image.mpr ⟨z, hz, he⟩)))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hp
      · rwa [atx]
      · rw [old z (diff z hp)]
        exact good z hp
    · intro a ha z hz e
      by_cases ax : a = x
      · subst a
        exact next_safe z hz e
      by_cases zx : z = x
      · subst z
        exact fun clash => next_safe a (mem_union.mpr (.inl ha)) e.symm clash.symm
      rw [old a ax, old z zx]
      exact safe a ((mem_insert.mp ha).resolve_left ax) z (prior z hz zx) e

/-- Move the selected vertices to their lists and reuse their former images. -/
theorem move {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph W) [DecidableRel G.Adj]
    (C : SimpleGraph V) [DecidableRel C.Adj] (U : Finset W) (I : Finset V) (D : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (f : W → V) (fi : Set.InjOn f ↑U) (fm : ∀ x ∈ U, f x ∈ I)
    (L : W → Finset V) (hl : ∀ x ∈ U, ∀ y ∈ L x,
      y ∉ I ∧ ∀ z ∈ U, G.Adj x z → ¬ C.Adj y (f z))
    (grow : ∀ X : Finset W, X ⊆ U → X.card < Uᶜ.card → ∃ x ∈ U, x ∉ X ∧
      X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card) :
    G.IsContained Cᶜ := by
  obtain ⟨X, sub, size, ext⟩ := move_set G C U D hd L grow Uᶜ.card le_rfl
  let e : ↥(Uᶜ) ≃ ↥X := Finset.equivOfCardEq size.symm
  let r (z : W) : W := if hz : z ∈ U then z else e ⟨z, mem_compl.mpr hz⟩
  have inside (z : W) (hz : z ∈ U) : r z = z := dif_pos hz
  have outside (z : W) (hz : z ∉ U) : r z = (e ⟨z, mem_compl.mpr hz⟩).val :=
    dif_neg hz
  have moved (z : W) (hz : z ∉ U) : r z ∈ X := by
    rw [outside z hz]
    exact (e _).property
  have lands (z : W) : r z ∈ U := by
    by_cases hz : z ∈ U
    · rwa [inside z hz]
    · exact sub (moved z hz)
  have inj (a b : W) (ha : a ∉ X) (hb : b ∉ X) (he : r a = r b) : a = b := by
    by_cases h₁ : a ∈ U
    · rw [inside a h₁] at he
      by_cases h₂ : b ∈ U
      · exact he.trans (inside b h₂)
      · exact False.elim (ha (he.symm ▸ moved b h₂))
    · by_cases h₂ : b ∈ U
      · rw [inside b h₂] at he
        exact False.elim (hb (he ▸ moved a h₁))
      · rw [outside a h₁, outside b h₂] at he
        exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨g, rest, pinj, gl, safe⟩ := ext (fun z => f (r z))
  have gi (z : W) (hz : z ∉ X) : g z ∈ I := by
    rw [rest z hz]
    exact fm _ (lands z)
  have go (z : W) (hz : z ∈ X) : g z ∉ I := (hl z (sub hz) _ (gl z hz)).1
  have ginj : Function.Injective g := by
    intro a b he
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · exact pinj ha hb he
    · exact False.elim (go a ha (he.symm ▸ gi b hb))
    · exact False.elim (go b hb (he ▸ gi a ha))
    · rw [rest a ha, rest b hb] at he
      exact inj a b ha hb (fi (lands a) (lands b) he)
  have cross (a z : W) (ha : a ∈ X) (haz : G.Adj a z) : ¬ C.Adj (g a) (g z) := by
    by_cases hz : z ∈ X ∪ Uᶜ
    · exact safe a ha z hz haz
    have hzX : z ∉ X := fun h => hz (mem_union.mpr (.inl h))
    have hzU : z ∈ U := by
      by_contra h
      exact hz (mem_union.mpr (.inr (mem_compl.mpr h)))
    rw [rest z hzX, inside z hzU]
    exact (hl a (sub ha) _ (gl a ha)).2 z hzU haz
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g, ginj⟩, ?_⟩
  intro a b hab
  change Cᶜ.Adj (g a) (g b)
  refine (C.compl_adj _ _).mpr ⟨fun h => hab.ne (ginj h), ?_⟩
  by_cases ha : a ∈ X
  · exact cross a b ha hab
  by_cases hb : b ∈ X
  · exact fun clash => cross b a hb hab.symm clash.symm
  exact hi _ (gi a ha) _ (gi b hb)

/-- The tight case of the induction. A common bijection gives sufficiently
long lists that we can always move another vertex until the required number
of positions in the independent set has been freed. -/
theorem tight {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph W) [DecidableRel G.Adj] (C : SimpleGraph V)
    [DecidableRel C.Adj] (I : Finset V) (n D d : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hpriv : 2 * Fintype.card V ≤ I.card * D + 3 * I.card)
    (hsize : Fintype.card V = 2*n-1) (_hn : 0 < n) (big : 50*D ≤ n)
    (hD : D ≤ I.card) (ha : I.card < Fintype.card W) (hs : Fintype.card W ≤ n)
    (low : 2*n ≤ Fintype.card W + d*D)
    (high : G.edgeSet.ncard ≤ n + Fintype.card W + 1)
    (hmin : ∀ x, d ≤ G.degree x) (hlt : d < Fintype.card W) :
    G.IsContained Cᶜ := by
  let E := ∑ x, (G.degree x - d)
  have hE : Fintype.card W * d + E ≤ 2*n + 2*Fintype.card W + 2 := by
    have sum : (∑ x, G.degree x) = E + Fintype.card W * d := by
      calc
        _ = ∑ x, (G.degree x - d + d) := sum_congr rfl fun x _ => (Nat.sub_add_cancel (hmin x)).symm
        _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    rw [sum_degrees_eq_twice_card_edges] at sum
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at high
    omega
  let q := (d+1)/2
  have pos : 0 < D := by
    by_contra! nh
    have : D = 0 := by omega
    rw [this, mul_zero] at low
    omega
  have ic := card_compl_add_card I
  obtain ⟨hdq,hb,small⟩ := scale pos big hs hD ha low hE hlt (ic.trans hsize)
    (by rw [ic]; exact hpriv) (show q = (d+1)/2 from rfl)
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (show I.card ≤ (univ : Finset W).card by
    rw [card_univ]; omega)
  obtain ⟨f,L,fi,fm,hl,hlong⟩ := lists G C U I D d q E hd rfl hu (by omega)
    (by unfold q; omega) hdq hb
  have cu : Uᶜ.card = Fintype.card W - I.card := by rw [card_compl,hu]
  apply move G C U I D hd hi f fi fm L hl
  exact growth G U I D d E L (fun x hx y hy => (hl x hx y hy).1) rfl hu hlong (by
    rw [cu]; exact small)

/-- Induct on the order of the connected graph. Contracting a single
edge preserves the budget e ≤ n + s + 1 for order s. -/
theorem embed {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (ge : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph (Fin (2*n-1)))
    (hc : C.CliqueFree 3) (big : 50*C.maxDegree ≤ n) : G.IsContained Cᶜ := by
  let V := Fin (2*n-1)
  let _ : Nonempty V := ⟨⟨0,by omega⟩⟩
  let D := C.maxDegree
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := C)
  have hi (x) (hx : x ∈ I) (y) (hy : y ∈ I) : ¬ C.Adj x y :=
    fun e => hI.isIndepSet hx hy e.ne e
  have hm (A : Finset V) (h : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) : A.card ≤ I.card := by
    have independent : C.IsIndepSet ↑A := fun {_} hx {_} hy _ => h _ hx _ hy
    rw [hI.card_eq]
    exact independent.card_le_indepNum
  have tri (x y z) (e : C.Adj x y) (f : C.Adj x z) : ¬ C.Adj y z :=
    fun g => hc _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)
  have bound : D ≤ I.card := by
    apply C.maxDegree_le_of_forall_degree_le
    intro x
    rw [← C.card_neighborFinset_eq_degree]
    exact hm _ (fun y hy z hz => tri x y z ((C.mem_neighborFinset x y).mp hy)
      ((C.mem_neighborFinset x z).mp hz))
  have hp := indep_bound C I D tri hi hm C.degree_le_maxDegree
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ I.card
      · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
          (show Fintype.card X ≤ Fintype.card ↥I by simpa using sm)
        let z : X ↪ V := ⟨fun x => (i x).val,fun _ _ e => i.injective (Subtype.ext e)⟩
        refine isContained_iff_exists_le_comap.mpr ⟨z,?_⟩
        intro x y e
        exact (compl_adj C (z x) (z y)).mpr ⟨z.injective.ne e.ne,hi _ (i x).property _ (i y).property⟩
      have sz : 0 < I.card := by
        by_contra! h
        rw [show I.card = 0 by omega, zero_mul, Fintype.card_fin] at hp
        omega
      have _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x,_,hx⟩ := (univ : Finset X).exists_min_image (fun x => J.degree x) univ_nonempty
      by_cases room : Fintype.card X + J.degree x * D ≤ 2*n-1
      · obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e (by
          intro Y _ K kc s' b'
          exact ih (Fintype.card Y) (by omega) Y K rfl (by omega) kc (by omega))
        refine single J C e D ?_ f eq inj blue ?_
        · intro v
          simpa [← Set.ncard_coe_finset, ← C.card_neighborFinset_eq_degree] using
            (show C.degree v ≤ D from C.degree_le_maxDegree v)
        · have eqd : (J.neighborSet x).ncard = J.degree x := by
            rw [← card_neighborFinset_eq_degree]
            simp [← Set.ncard_coe_finset]
          rw [eqd,Fintype.card_fin]
          exact room
      exact tight J C I n D (J.degree x) C.degree_le_maxDegree hi hp (Fintype.card_fin _)
        hn big bound (by omega) (by omega) (by omega) (by omega) (fun y => hx y (mem_univ _))
        (degree_lt_card_verts x)
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

end BrandtSparse

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2.H1 := by
  intro n hn G gc ge C hc bound
  exact BrandtSparse.embed hn G gc ge C hc (by omega)

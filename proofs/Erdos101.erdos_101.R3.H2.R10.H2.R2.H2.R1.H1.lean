import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

-- Credit: @zy32tang
/- On each four-point line label the three points outside W in a fixed
   order. An extra triangle with first coordinate x determines a unique
   opposite line, and this line recovers its other two coordinates.
   Thus one large fiber gives the family of lines required here.

   The tripartite argument uses my PRs #282330 and #283984. See also
   accidental_triangles in reductions/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.lean. -/
open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace SecantTriangles
private theorem extra_triangles {α : Type} [Fintype α] [DecidableEq α]
    (T : Finset (α × α × α)) [ExplicitDisjoint T] (ε : ℝ) (hε : 0 < ε)
    (dense : ε * (Fintype.card α : ℝ)^2 ≤ T.card)
    (large : 1 ≤ triangleRemovalBound (ε/9) * (Fintype.card α : ℝ)) :
    ∃ A : Finset (α × α × α), triangleRemovalBound (ε/9) * (Fintype.card α : ℝ)^3 ≤ A.card ∧
      ∀ a b c, (a,b,c) ∈ A → (a,b,c) ∉ T ∧ (∃ z, (a,b,z) ∈ T) ∧
        (∃ y, (a,y,c) ∈ T) ∧ (∃ x, (x,b,c) ∈ T) := by
  let A := Finset.univ.filter (fun p : α × α × α => p ∉ T ∧
    (∃ z, (p.1,p.2.1,z) ∈ T) ∧ (∃ y, (p.1,y,p.2.2) ∈ T) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ T))
  refine ⟨A, ?_, fun _ _ _ h => (Finset.mem_filter.mp h).2⟩
  have cover : (graph T).cliqueFinset 3 ⊆ (A ∪ T).map toTriangle := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,eq,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    refine Finset.mem_map.mpr ⟨(a,b,c), Finset.mem_union.mpr ?_, eq⟩
    refine or_iff_not_imp_right.mpr fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩
    exact ⟨Graph.in₀₁_iff.mp hab, Graph.in₀₂_iff.mp hac, Graph.in₁₂_iff.mp hbc⟩
  have small : T.card ≤ Fintype.card α ^ 2 := by
    have inj : Set.InjOn Prod.snd (↑T : Set (α × α × α)) := by
      rintro ⟨a,b,c⟩ h ⟨a',b',c'⟩ h' (e : (b,c) = (b',c'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [ExplicitDisjoint.inj₀ h h']
    rw [← Finset.card_image_of_injOn inj, pow_two, ← Fintype.card_prod]
    exact Finset.card_le_univ _
  have far : (graph T).FarFromTriangleFree (ε / 9) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    refine le_trans (le_of_eq ?_) dense
    push_cast
    ring
  have count : ((graph T).cliqueFinset 3).card ≤ A.card + Fintype.card α ^ 2 := by
    have h := Finset.card_le_card cover
    rw [Finset.card_map] at h
    exact h.trans ((Finset.card_union_le A T).trans (Nat.add_le_add_left small _))
  have lower := far.le_card_cliqueFinset.trans (Nat.cast_le.mpr count)
  simp only [Fintype.card_sum, Nat.cast_add, Nat.cast_pow] at lower
  have pos : 0 ≤ triangleRemovalBound (ε / 9) * (Fintype.card α : ℝ) ^ 3 :=
    mul_nonneg (triangleRemovalBound_pos (by positivity)).le (by positivity)
  linarith only [lower, pos, mul_le_mul_of_nonneg_right large (sq_nonneg (Fintype.card α : ℝ))]

private abbrev PlaneLine := AffineSubspace ℝ ℝ²

private noncomputable def joinLine {S : Finset ℝ²} (x y : S) : PlaneLine := line[ℝ, x.val, y.val]

private lemma projections {S : Finset ℝ²} (L : Finset PlaneLine)
    (label : L → S × S × S)
    (sides : ∀ l : L, joinLine (label l).1 (label l).2.1 = l.val ∧
      joinLine (label l).1 (label l).2.2 = l.val ∧ joinLine (label l).2.1 (label l).2.2 = l.val) :
    ExplicitDisjoint (Finset.univ.image label) := by
  have recover (π : S × S × S → PlaneLine) (h : ∀ l, π (label l) = l.val) :
      Set.InjOn π (↑(Finset.univ.image label) : Set (S × S × S)) := by
    intro v hv w hw eq
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
    rw [h, h] at eq
    exact congrArg label (Subtype.ext eq)
  constructor
  · intro a b c a' u v
    exact congrArg Prod.fst (recover (fun q => joinLine q.2.1 q.2.2)
      (fun l => (sides l).2.2) u v rfl)
  · intro a b c b' u v
    exact congrArg (fun q : S × S × S => q.2.1) (recover (fun q => joinLine q.1 q.2.2)
      (fun l => (sides l).2.1) u v rfl)
  · intro a b c c' u v
    exact congrArg (fun q : S × S × S => q.2.2) (recover (fun q => joinLine q.1 q.2.1)
      (fun l => (sides l).1) u v rfl)

end SecantTriangles

open SecantTriangles


open Finset

private theorem triple_away {T W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (sub : W ⊆ T) (rich : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (one : (W.filter (fun p => p ∈ L)).card = 1) :
    ∃ x y z : T, x.val ∉ W ∧ y.val ∉ W ∧ z.val ∉ W ∧
      x.val ≠ y.val ∧ x.val ≠ z.val ∧ y.val ≠ z.val ∧
      line[ℝ,x.val,y.val] = L ∧ line[ℝ,x.val,z.val] = L ∧ line[ℝ,y.val,z.val] = L := by
  let A := T.filter (fun p => p ∈ L)
  let B := W.filter (fun p => p ∈ L)
  have four : A.card = 4 := by
    have eq : (A : Set ℝ²) = (L : Set ℝ²) ∩ T := by
      ext p
      simp [A, and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact rich.2
  have sub' : B ⊆ A := filter_subset_filter _ sub
  have three : 2 < (A \ B).card := by
    rw [card_sdiff_of_subset sub', four, show B.card = 1 from one]
    decide
  have prop {p : ℝ²} (hp : p ∈ A \ B) : p ∈ T ∧ p ∈ L ∧ p ∉ W := by
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hp
    obtain ⟨ht, hl⟩ := mem_filter.mp ha
    exact ⟨ht, hl, fun hw => hb (mem_filter.mpr ⟨hw, hl⟩)⟩
  have spans {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ,p,q] = L := by
    obtain ⟨a, _, b, _, _, rfl⟩ := rich.1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp three
  obtain ⟨xt, xl, xw⟩ := prop hx
  obtain ⟨yt, yl, yw⟩ := prop hy
  obtain ⟨zt, zl, zw⟩ := prop hz
  exact ⟨⟨x, xt⟩, ⟨y, yt⟩, ⟨z, zt⟩, xw, yw, zw, hxy, hxz, hyz,
    spans xl yl hxy, spans xl zl hxz, spans yl zl hyz⟩

private theorem triple_fiber {α : Type} [Fintype α] [DecidableEq α] (A : Finset (α × α × α)) (d : ℕ)
    (pos : 0 < Fintype.card α) (big : Fintype.card α ^ 3 ≤ d * A.card) :
    ∃ x : α, (A.filter fun t => t.1 = x).Nonempty ∧
      Fintype.card α ^ 2 ≤ d * (A.filter fun t => t.1 = x).card := by
  have ne : (univ : Finset α).Nonempty := card_pos.mp (by simpa using pos)
  have split : A.card = ∑ x : α, (A.filter fun t => t.1 = x).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _
  have totals : (∑ _ : α, Fintype.card α ^ 2) ≤
      ∑ x : α, d * (A.filter fun t => t.1 = x).card := by
    rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, ← split, ← pow_succ']
    exact big
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le ne totals
  refine ⟨x, card_pos.mp ?_, hx⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at hx
  exact (pow_pos pos 2).not_ge hx

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2_H2_R1.H1 := by
  intro k
  let ε : ℝ := 1 / ((k:ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  let δ := triangleRemovalBound (ε / 9)
  have pos : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N,N,?_⟩
  intro S W sub big L rich dense
  choose a b c properties using fun l : L =>
    triple_away sub (rich l l.property).1 (rich l l.property).2
  let label (l : L) := (a l, b l, c l)
  let T := Finset.univ.image label
  have sides (l : L) : joinLine (label l).1 (label l).2.1 = l.val ∧
      joinLine (label l).1 (label l).2.2 = l.val ∧ joinLine (label l).2.1 (label l).2.2 = l.val :=
    (properties l).2.2.2.2.2.2
  have info (l : L) : (label l).1.val ∉ W ∧ (label l).2.1.val ∉ W ∧
      (label l).2.2.val ∉ W ∧ (label l).1.val ≠ (label l).2.1.val ∧
      (label l).2.1.val ≠ (label l).2.2.val := by
    obtain ⟨u,v,w,uv,_,vw,_⟩ := properties l
    exact ⟨u,v,w,uv,vw⟩
  have hinj : Function.Injective label := by
    intro l m e
    apply Subtype.ext
    rw [← (sides l).1, e, (sides m).1]
  have size : T.card = L.card := by
    unfold T
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let _ : ExplicitDisjoint T := projections L label sides
  have enough : 1 ≤ δ * (Fintype.card S : ℝ) := by
    rw [Fintype.card_coe, mul_comm]
    exact (div_le_iff₀ pos).mp (hN.le.trans (Nat.cast_le.mpr big))
  have mass : ε * (Fintype.card S : ℝ)^2 ≤ T.card := by
    unfold ε
    rw [one_div,inv_mul_le_iff₀ (by positivity), size, Fintype.card_coe]
    exact_mod_cast dense.trans (Nat.mul_le_mul_right L.card (Nat.le_succ k))
  obtain ⟨A,hA,extra⟩ := extra_triangles T ε hε mass enough
  have lower : Fintype.card S ^ 3 ≤ N * A.card := by
    have one : 1 ≤ (N:ℝ) * δ := (div_le_iff₀ pos).mp hN.le
    have z : (Fintype.card S:ℝ)^3 ≤ (N:ℝ)*A.card := by
      calc
        _ ≤ (N:ℝ) * δ * (Fintype.card S:ℝ)^3 :=
          le_mul_of_one_le_left (by positivity) one
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)
    exact_mod_cast z
  have sn : 0 < Fintype.card S := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at enough
    norm_num at enough
  obtain ⟨x,ne,count⟩ := triple_fiber A N sn lower
  let B := A.filter fun t => t.1 = x
  let key (t : S × S × S) := joinLine t.2.1 t.2.2
  have opposite (y z : S) (h : (x,y,z) ∈ A) : ∃ l : L,
      label l = ((label l).1,y,z) ∧ joinLine y z = l.val := by
    obtain ⟨u,hu⟩ := (extra x y z h).2.2.2
    obtain ⟨l,_,e⟩ := Finset.mem_image.mp hu
    have m := (sides l).2.2
    rw [e] at m
    exact ⟨l, by rw [e],m⟩
  have inj : Set.InjOn key (↑B : Set (S × S × S)) := by
    rintro ⟨a₁,y,z⟩ h ⟨a₂,y',z'⟩ h' eq
    obtain ⟨m,r⟩ := Finset.mem_filter.mp h
    obtain ⟨m',r'⟩ := Finset.mem_filter.mp h'
    change a₁ = x at r
    change a₂ = x at r'
    subst a₁ a₂
    obtain ⟨i,hi,ei⟩ := opposite y z m
    obtain ⟨j,hj,ej⟩ := opposite y' z' m'
    have same : i = j := Subtype.ext (ei.symm.trans (eq.trans ej))
    subst j
    exact congrArg (fun t : S × S × S => (x,t.2)) (hi.symm.trans hj)
  have out : x.val ∉ W := by
    obtain ⟨⟨a₁,y,z⟩,h⟩ := ne
    obtain ⟨m,r⟩ := Finset.mem_filter.mp h
    change a₁ = x at r
    subst a₁
    obtain ⟨w,hw⟩ := (extra x y z m).2.1
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
    have h1 := (info i).1
    rw [hi] at h1
    exact h1
  have witness (M) (h : M ∈ B.image key) :
      M ∈ L ∧ x.val ∉ M ∧ ∃ y ∈ S \ W, ∃ z ∈ S \ W,
        y ≠ z ∧ y ∈ M ∧ z ∈ M ∧
        line[ℝ,x.val,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,x.val,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∃ p ∈ W, p ∈ line[ℝ,x.val,y]) ∧ (∃ q ∈ W, q ∈ line[ℝ,x.val,z]) := by
    obtain ⟨⟨a₁,y,z⟩,hB,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hB
    change a₁ = x at r
    subst a₁
    obtain ⟨old,⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩ := extra x y z m
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hu
    have xy := (sides i).1
    have xz := (sides j).2.1
    have yz := (sides l).2.2
    have ex := (info i).2.2.2.1
    have aux := info l
    rw [hi] at xy ex
    rw [hj] at xz
    rw [hl] at yz aux
    change line[ℝ,x.val,y.val] = i.val at xy
    change line[ℝ,x.val,z.val] = j.val at xz
    change line[ℝ,y.val,z.val] = l.val at yz
    have off : x.val ∉ line[ℝ,y.val,z.val] := by
      intro on
      have e : line[ℝ,x.val,y.val] = line[ℝ,y.val,z.val] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne on (left_mem_affineSpan_pair ..) ex
      have same : i = l := Subtype.ext (xy.symm.trans (e.trans yz))
      subst l
      have ew : w = z := congrArg (fun t : S × S × S => t.2.2) (hi.symm.trans hl)
      subst w
      exact old hw
    have has (D : L) : ∃ p ∈ W, p ∈ D.val := by
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (W.filter fun z => z ∈ D.val).card by
        rw [(rich D D.property).2]; decide)
      exact ⟨p,Finset.mem_filter.mp hp⟩
    refine ⟨?_,off,y.val,Finset.mem_sdiff.mpr ⟨y.property,aux.2.1⟩,z.val,
      Finset.mem_sdiff.mpr ⟨z.property,aux.2.2.1⟩,aux.2.2.2.2,
      left_mem_affineSpan_pair ..,right_mem_affineSpan_pair ..,?_,?_,?_,?_⟩
    · change line[ℝ,y.val,z.val] ∈ L
      rw [yz]; exact l.property
    · rw [xy]; exact (rich _ i.property).1
    · rw [xz]; exact (rich _ j.property).1
    · rw [xy]; exact has i
    · rw [xz]; exact has j
  refine ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property,out⟩, B.image key,
    fun M h => (witness M h).1, ?_, fun M h => (witness M h).2⟩
  rw [Finset.card_image_of_injOn inj]
  rw [Fintype.card_coe] at count
  exact count

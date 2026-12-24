import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

-- Credit: @zy32tang
/- Count incidences at the active points to get a quadratic lower bound on
   the family of lines. Label each line by three distinct points and apply
   the tripartite triangle removal bound. Any extra triangle uses three
   distinct labels, hence three different supporting lines.

   The tripartite counting lemma and projection argument are adapted from
   my PR #282330. See also accidental_triangles in
   reductions/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.lean. -/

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

private theorem pencil_density (k : ℕ) (T : Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (ne : F.Nonempty)
    (dense : ∀ p ∈ T, 0 < (F.filter (fun L => p ∈ L)).card →
      T.card ≤ k * (F.filter (fun L => p ∈ L)).card) :
    T.card ^ 2 ≤ 4 * k ^ 2 * F.card := by
  let deg (p : ℝ²) := (F.filter (fun L => p ∈ L)).card
  let U := T.filter (fun p => 0 < deg p)
  obtain ⟨L, hL⟩ := ne
  obtain ⟨p, hp, q, _, _, eq⟩ := (rich L hL).1
  have hpL : p ∈ L := eq ▸ left_mem_affineSpan_pair ℝ p q
  have pos : 0 < deg p := card_pos.mpr ⟨L, mem_filter.mpr ⟨hL, hpL⟩⟩
  -- Each line through p is determined by p and another active point.
  have cover : F.filter (fun M => p ∈ M) ⊆ U.image (fun z => line[ℝ,p,z]) := by
    intro M hM
    obtain ⟨hm, pm⟩ := mem_filter.mp hM
    obtain ⟨a, ha, b, hb, ab, e⟩ := (rich M hm).1
    have am : a ∈ M := e ▸ left_mem_affineSpan_pair ℝ a b
    have bm : b ∈ M := e ▸ right_mem_affineSpan_pair ℝ a b
    obtain ⟨z, hz, zm, pz⟩ : ∃ z ∈ T, z ∈ M ∧ p ≠ z := by
      by_cases h : p = a
      · exact ⟨b, hb, bm, h.trans_ne ab⟩
      · exact ⟨a, ha, am, h⟩
    have active : 0 < deg z := card_pos.mpr ⟨M, mem_filter.mpr ⟨hm, zm⟩⟩
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, active⟩, ?_⟩
    rw [← e] at pm zm ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pm zm pz
  have many : T.card ≤ k * U.card :=
    (dense p hp pos).trans (Nat.mul_le_mul_left k ((card_le_card cover).trans card_image_le))
  have incidences : (∑ z ∈ T, deg z) = F.card * 4 := by
    simp only [deg, Finset.card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ F, (4 : ℕ) := by
        refine sum_congr rfl fun M hm => ?_
        have tr : (↑(T.filter (fun z => z ∈ M)) : Set ℝ²) = (M : Set ℝ²) ∩ ↑T := by
          ext z
          simp [and_comm]
        rw [← Finset.card_filter, ← Set.ncard_coe_finset, tr]
        exact (rich M hm).2
      _ = _ := by simp
  have total : U.card * T.card ≤ k * (F.card * 4) := by
    calc
      _ = ∑ _ ∈ U, T.card := by simp
      _ ≤ ∑ z ∈ U, k * deg z := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨ht, hd⟩ := mem_filter.mp hz
        exact dense z ht hd
      _ = k * ∑ z ∈ U, deg z := (Finset.mul_sum ..).symm
      _ ≤ k * ∑ z ∈ T, deg z := Nat.mul_le_mul_left k
        (sum_le_sum_of_subset (filter_subset _ _))
      _ = _ := by rw [incidences]
  calc
    _ ≤ (k * U.card) * T.card := by rw [sq]; exact Nat.mul_le_mul_right _ many
    _ = k * (U.card * T.card) := mul_assoc _ _ _
    _ ≤ k * (k * (F.card * 4)) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

private theorem three_points {S : Finset ℝ²} {L : PlaneLine}
    (rich : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ a b c : S, a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val ∧
      joinLine a b = L ∧ joinLine a c = L ∧ joinLine b c = L := by
  obtain ⟨⟨x,hx,y,hy,ne,eq⟩,num⟩ := rich
  subst L
  let H := S.filter fun z => z ∈ line[ℝ,x,y]
  have count : H.card = 4 := by
    have e : (H : Set ℝ²) = (line[ℝ,x,y] : Set ℝ²) ∩ S := by
      ext z
      simp [H,and_comm]
    rw [← Set.ncard_coe_finset,e,num]
  have more : ∃ z ∈ H, z ∉ ({x,y} : Finset ℝ²) := by
    by_contra! h
    have c := Finset.card_le_card (show H ⊆ ({x,y} : Finset ℝ²) from fun z hz => h z hz)
    simp [ne,count] at c
  obtain ⟨z,hz,diff⟩ := more
  obtain ⟨zs,zl⟩ := Finset.mem_filter.mp hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at diff
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,zs⟩,ne,(Ne.symm diff.1),(Ne.symm diff.2),rfl,
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) zl (Ne.symm diff.1),
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) zl (Ne.symm diff.2)⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1.H1 := by
  intro k hk
  let ε := 1 / (4 * (k:ℝ)^2)
  have hε : 0 < ε := by unfold ε; positivity
  let δ := triangleRemovalBound (ε / 9)
  have pos : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N,N,?_⟩
  intro S L big _ rich nonempty pencil
  have bound := pencil_density k S L rich nonempty pencil
  have dense : ε * (S.card:ℝ)^2 ≤ L.card := by
    unfold ε
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast bound
  choose a b c properties using fun l : L => three_points (rich l l.property)
  let label (l : L) := (a l, b l, c l)
  let T := Finset.univ.image label
  have sides (l : L) : joinLine (label l).1 (label l).2.1 = l.val ∧
      joinLine (label l).1 (label l).2.2 = l.val ∧ joinLine (label l).2.1 (label l).2.2 = l.val :=
    (properties l).2.2.2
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
  obtain ⟨A,hA,extra⟩ := extra_triangles T ε hε
    (by rw [size, Fintype.card_coe]; exact dense) enough
  rw [Fintype.card_coe] at hA
  have lower : S.card ^ 3 ≤ N * A.card := by
    have one : 1 ≤ (N:ℝ) * δ := (div_le_iff₀ pos).mp hN.le
    have z : (S.card:ℝ)^3 ≤ (N:ℝ)*A.card := by
      calc
        _ ≤ (N:ℝ) * δ * S.card^3 := le_mul_of_one_le_left (by positivity) one
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)
    exact_mod_cast z
  apply lower.trans
  apply Nat.mul_le_mul_left
  let forget (q : S × S × S) := (q.1.val, q.2.1.val, q.2.2.val)
  apply Finset.card_le_card_of_injOn forget
  · rintro ⟨x,y,z⟩ h
    obtain ⟨notOld,⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩ := extra x y z h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hu
    have diff (l : L) :
        (label l).1.val ≠ (label l).2.1.val ∧ (label l).1.val ≠ (label l).2.2.val ∧
        (label l).2.1.val ≠ (label l).2.2.val :=
      ⟨(properties l).1,(properties l).2.1,(properties l).2.2.1⟩
    have ei := (diff i).1
    have ej := (diff j).2.1
    have ek := (diff k).2.2
    rw [hi] at ei
    rw [hj] at ej
    rw [hk] at ek
    have ik : i.val ≠ k.val := by
      intro e
      have h := Subtype.ext e
      subst k
      have ew : w = z := congrArg (fun q : S × S × S => q.2.2) (hi.symm.trans hk)
      subst w
      exact notOld hw
    have kj : k.val ≠ j.val := by
      intro e
      have h := Subtype.ext e
      subst k
      have ev : v = y := congrArg (fun q : S × S × S => q.2.1) (hj.symm.trans hk)
      subst v
      exact notOld hv
    have ji : j.val ≠ i.val := by
      intro e
      have h := Subtype.ext e
      subst j
      have ew : w = z := congrArg (fun q : S × S × S => q.2.2) (hi.symm.trans hj)
      subst w
      exact notOld hw
    have xy := (sides i).1
    have xz := (sides j).2.1
    have yz := (sides k).2.2
    rw [hi] at xy
    rw [hj] at xz
    rw [hk] at yz
    change line[ℝ,x.val,y.val] = i.val at xy
    change line[ℝ,x.val,z.val] = j.val at xz
    change line[ℝ,y.val,z.val] = k.val at yz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨x.property, Finset.mem_product.mpr ⟨y.property, z.property⟩⟩,
      ei,ek,Ne.symm ej,i.val,i.property,k.val,k.property,j.val,j.property,ik,kj,ji,
      xy ▸ left_mem_affineSpan_pair ..,xy ▸ right_mem_affineSpan_pair ..,
      yz ▸ left_mem_affineSpan_pair ..,yz ▸ right_mem_affineSpan_pair ..,
      xz ▸ right_mem_affineSpan_pair ..,xz ▸ left_mem_affineSpan_pair ..⟩
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ e
    simp only [forget, Prod.mk.injEq, Subtype.val_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

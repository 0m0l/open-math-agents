import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

-- Credit: @zy32tang
/-
Choose one ordered left-left-right triple on each common secant.
Each pair determines its line, so these triangles are edge-disjoint in
the tripartite graph. Every additional triangle supplied by removal
is noncollinear: otherwise its first two sides give the same label.
In particular, no bound on the number of sample points per line is needed.

Related triangle-removal argument: accidental_triangles in
reductions/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.lean.
The signed-area criterion also appears in the parent proof of the R19
chart construction by @b-ionut-r (PR #78247).
-/

open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace SecantTriangles

private noncomputable def area (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma line_test {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ area a b x = 0 := by
  have coord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold area
  constructor
  · rintro ⟨t, rfl⟩
    rw [coord, coord]
    ring
  intro h
  by_cases first : b 0 = a 0
  · have nz : b 1 - a 1 ≠ 0 := by
      intro e
      apply hab
      ext i
      fin_cases i
      · exact first.symm
      · exact (sub_eq_zero.mp e).symm
    have eq : x 0 = a 0 := by
      rw [first, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left nz)
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    rw [coord]
    fin_cases i <;> simp [first, eq, div_mul_cancel₀ _ nz]
  · have nz := sub_ne_zero.mpr first
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    rw [coord]
    fin_cases i
    · simpa using congrArg (fun r => r + a 0) (div_mul_cancel₀ (x 0 - a 0) nz)
    · change (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = x 1
      field_simp
      linear_combination -h

/-- In three copies of the same vertex set, the removal bound counts all triangles.
The original edge-disjoint labels account for at most one triangle per pair. -/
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

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1.H1 := by
  intro ε hε
  let δ := triangleRemovalBound (ε / 9)
  have pos : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨δ, pos, N, ?_⟩
  intro S f t big sec χ L triangles _ dense
  have pick (l : L) : ∃ a b c : S,
      f a.val < t ∧ f b.val < t ∧ t < f c.val ∧ a.val ≠ b.val ∧
      joinLine a b = l.val ∧ joinLine a c = l.val ∧ joinLine b c = l.val := by
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp l.property
    obtain ⟨⟨x, y⟩, hxy, ex⟩ := Finset.mem_image.mp hl
    obtain ⟨⟨z, w⟩, hzw, ez⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨hz, _, _⟩ := Finset.mem_offDiag.mp hzw
    obtain ⟨xs, xl⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys, yl⟩ := Finset.mem_filter.mp hy
    obtain ⟨zs, zr⟩ := Finset.mem_filter.mp hz
    change line[ℝ,x,y] = l.val at ex
    change line[ℝ,z,w] = l.val at ez
    have h : z ∈ line[ℝ,x,y] := by rw [ex, ← ez]; exact left_mem_affineSpan_pair ..
    exact ⟨⟨x, xs⟩, ⟨y, ys⟩, ⟨z, zs⟩, xl, yl, zr, ne, ex,
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) h
        (ne_of_apply_ne f (xl.trans zr).ne)).trans ex,
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) h
        (ne_of_apply_ne f (yl.trans zr).ne)).trans ex⟩
  choose a b c properties using pick
  let label (l : L) := (a l, b l, c l)
  let T := Finset.univ.image label
  have sides (l : L) : joinLine (label l).1 (label l).2.1 = l.val ∧
      joinLine (label l).1 (label l).2.2 = l.val ∧ joinLine (label l).2.1 (label l).2.2 = l.val :=
    (properties l).2.2.2.2
  have hinj : Function.Injective label := by
    intro l m e
    apply Subtype.ext
    rw [← (sides l).1, e, (sides m).1]
  have size : T.card = L.card := by
    unfold T
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_coe]
  let _ : ExplicitDisjoint T := projections L label sides
  have enough : 1 ≤ δ * (Fintype.card S : ℝ) := by
    rw [Fintype.card_coe, mul_comm]
    exact (div_le_iff₀ pos).mp (hN.le.trans (Nat.cast_le.mpr big))
  obtain ⟨A, hA, extra⟩ := extra_triangles T ε hε
    (by rw [size, Fintype.card_coe]; exact dense) enough
  rw [Fintype.card_coe] at hA
  let forget (q : S × S × S) := (q.1.val, q.2.1.val, q.2.2.val)
  refine hA.trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn forget ?_ ?_))
  · rintro ⟨x, y, z⟩ h
    obtain ⟨notOld, ⟨w, hw⟩, ⟨v, hv⟩, ⟨u, hu⟩⟩ := extra x y z h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hu
    have info (l : L) : f (label l).1.val < t ∧ f (label l).2.1.val < t ∧
        t < f (label l).2.2.val ∧ (label l).1.val ≠ (label l).2.1.val :=
      ⟨(properties l).1, (properties l).2.1, (properties l).2.2.1, (properties l).2.2.2.1⟩
    have left := info i
    have right := info j
    rw [hi] at left
    rw [hj] at right
    have xy := (sides i).1
    have xz := (sides j).2.1
    have yz := (sides k).2.2
    rw [hi] at xy
    rw [hj] at xz
    rw [hk] at yz
    change joinLine x y = i.val at xy
    change joinLine x z = j.val at xz
    change joinLine y z = k.val at yz
    have mem {l : L} {M : PlaneLine} (e : M = l.val) : M ∈ L := by rw [e]; exact l.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨x.property, Finset.mem_product.mpr ⟨y.property, z.property⟩⟩,
      left.1, left.2.1, right.2.2.1, ?_, mem xy, mem xz, mem yz⟩
    intro col
    have hz : z.val ∈ line[ℝ,x.val,y.val] := (line_test left.2.2.2).mpr col
    have diff : x.val ≠ z.val := ne_of_apply_ne f (left.1.trans right.2.2.1).ne
    have eq : joinLine x z = joinLine x y :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hz diff
    have same : j = i := Subtype.ext (xz.symm.trans (eq.trans xy))
    subst j
    have ew : w = z := congrArg (fun q : S × S × S => q.2.2) (hi.symm.trans hj)
    subst w
    exact notOld hw
  · rintro ⟨x, y, z⟩ _ ⟨u, v, w⟩ _ e
    simp only [forget, Prod.mk.injEq, Subtype.val_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

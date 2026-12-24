import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

-- Reduction wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2.H2.R1 of step wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2.H2
-- Credit: @connoranderson

/-! # Variational criteria for periodic billiards in obtuse triangles

Fix one cyclic sequence of sides. The perimeter is evaluated on their full supporting lines.
For each of the two endpoints at each bounce, independently, ask for near-optimal grid polygons
in the closed sides that stay a fixed positive distance in side parameter from that endpoint.
For each accuracy n, both the witness and its comparison grid are finite once m is chosen.
The grid expands to cover the lines. Compactness gives a global minimizer for each endpoint.
Repeated midpoints combine them, even if some minimizers touch corners. Moving just one bounce
on its line and reflecting one segment then makes the triangle inequality an equality.

The split at squared cosine 1/8 keeps the first case within the moderate angle range.
Both grid existence statements remain to be proved.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
open Finset Filter
open scoped Topology Classical RealInnerProductSpace

lemma mirror_length {u : Plane} (hu : u ≠ 0) (w : Plane) :
    ‖reflectDir u w‖ = ‖w‖ := by
  have h : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  have sq : ‖reflectDir u w‖ ^ 2 = ‖w‖ ^ 2 := by
    unfold reflectDir
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm u w,
      ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  nlinarith [norm_nonneg (reflectDir u w), norm_nonneg w]

lemma mirror_slide {u : Plane} (hu : u ≠ 0) (w : Plane) (t : ℝ) :
    ‖reflectDir u w + t • u‖ = ‖w + t • u‖ := by
  have h : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  rw [← mirror_length hu (w + t • u)]
  unfold reflectDir
  rw [inner_add_left, real_inner_smul_left, show
    2 * (⟪w,u⟫ + t * ⟪u,u⟫) / ⟪u,u⟫ = 2 * ⟪w,u⟫ / ⟪u,u⟫ + 2*t by
      field_simp]
  congr 1
  module

lemma same_ray_from_slide (X Y u w : Plane) (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hx : X = a • w + b • u) (hy : Y = c • w + d • u)
    (h : ∀ t : ℝ, ‖X‖ + ‖Y‖ ≤ ‖X + t • u‖ + ‖Y - t • u‖) :
    SameRay ℝ X Y := by
  let t := (a*d-c*b)/(a+c)
  have hp : 0 < a+c := by positivity
  have h₁ : X + t • u = (a/(a+c)) • (X+Y) := by
    rw [hx, hy]
    unfold t
    simp only [smul_add, smul_smul]
    rw [add_assoc (a • w), ← add_smul, add_add_add_comm]
    rw [← add_smul, ← add_smul]
    congr 2 <;> field_simp
    ring
  have h₂ : Y - t • u = (c/(a+c)) • (X+Y) := by
    rw [hx, hy]
    unfold t
    simp only [smul_add, smul_smul]
    rw [add_sub_assoc, ← sub_smul, add_add_add_comm]
    rw [← add_smul, ← add_smul]
    congr 2 <;> field_simp
    ring
  have h₃ := h t
  rw [h₁, h₂, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity),
    ← add_mul, ← add_div, div_self hp.ne', one_mul] at h₃
  exact sameRay_iff_norm_add.mpr (le_antisymm (norm_add_le _ _) h₃)

lemma off_line {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v) (j : Fin 3) (c : ℝ) :
    v j ≠ v (j+1) + c • (v (j+2) - v (j+1)) := by
  intro h
  apply hv.notMem_affineSpan_sdiff j Set.univ
  let S := affineSpan ℝ (v '' (Set.univ \ {j}))
  have h₁ : v (j+1) ∈ S := subset_affineSpan ℝ _ ⟨_, ⟨Set.mem_univ _, show j+1 ≠ j by
    exact (by decide : ∀ i : Fin 3, i+1 ≠ i) j⟩, rfl⟩
  have h₂ : v (j+2) ∈ S := subset_affineSpan ℝ _ ⟨_, ⟨Set.mem_univ _, show j+2 ≠ j by
    exact (by decide : ∀ i : Fin 3, i+2 ≠ i) j⟩, rfl⟩
  rw [h, add_comm]
  exact S.smul_vsub_vadd_mem c h₂ h₁ h₁

lemma other_side {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v) {j l : Fin 3}
    (hne : l ≠ j) {p : Plane} (hp : p ∈ openSegment ℝ (v (l+1)) (v (l+2)))
    (s : ℝ) (x : Plane) (hx : x = v (j+1) + s • (v (j+2) - v (j+1))) :
    p ≠ x ∧ ∃ a b : ℝ, 0 < a ∧
      p - x = a • (v j - x) + b • (v (j+2) - v (j+1)) := by
  have h : ∃ a b : ℝ, 0 < a ∧
      p - x = a • (v j - x) + b • (v (j+2) - v (j+1)) := by
    obtain ⟨c,d,hc,hd,hcd,hp⟩ := hp
    rw [← hp, hx]
    rcases show (l+1 = j ∧ l+2 = j+1) ∨ (l+1 = j+2 ∧ l+2 = j) by
      exact (by decide : ∀ l j : Fin 3, l ≠ j →
        (l+1 = j ∧ l+2 = j+1) ∨ (l+1 = j+2 ∧ l+2 = j)) l j hne with h|h
    · rw [h.1, h.2, show d = 1-c by linarith]
      refine ⟨c, -(1-c)*s, hc, ?_⟩
      module
    · rw [h.1, h.2, show c = 1-d by linarith]
      refine ⟨d, (1-d)*(1-s), hd, ?_⟩
      module
  refine ⟨?_, h⟩
  obtain ⟨a,b,ha,h⟩ := h
  intro he
  rw [he, sub_self] at h
  apply off_line hv j (s - a⁻¹*b)
  have eq : v j - x = a⁻¹ • (-b • (v (j+2) - v (j+1))) := by
    rw [neg_smul, ← eq_neg_of_add_eq_zero_left h.symm, inv_smul_smul₀ ha.ne']
  rw [sub_eq_iff_eq_add.mp eq, hx]
  module

lemma reflection_at_min {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    {i j l : Fin 3} (hi : i ≠ j) (hl : l ≠ j) {p x r : Plane}
    (hp : p ∈ openSegment ℝ (v (i+1)) (v (i+2)))
    (hr : r ∈ openSegment ℝ (v (l+1)) (v (l+2)))
    (s : ℝ) (hx : x = v (j+1) + s • (v (j+2) - v (j+1)))
    (h : ∀ t : ℝ, ‖x-p‖ + ‖r-x‖ ≤
      ‖x-p + t • (v (j+2) - v (j+1))‖ + ‖r-x - t • (v (j+2) - v (j+1))‖) :
    ∃ t : ℝ, 0 < t ∧ r-x = t • reflectDir (v (j+2) - v (j+1)) (x-p) := by
  let u := v (j+2) - v (j+1)
  have hu : u ≠ 0 := sub_ne_zero.mpr <| hv.injective.ne
    ((by decide : ∀ j : Fin 3, j+2 ≠ j+1) j)
  obtain ⟨hpx, a,b,ha,he⟩ := other_side hv hi hp s x hx
  obtain ⟨hrx, c,d,hc,hf⟩ := other_side hv hl hr s x hx
  have hn : reflectDir u (x-p) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mirror_length hu]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpx.symm))
  have hxy : SameRay ℝ (reflectDir u (x-p)) (r-x) := by
    refine same_ray_from_slide _ _ u (v j - x) a
      (2 * ⟪x-p,u⟫ / ⟪u,u⟫ + b) c d ha hc ?_ hf ?_
    · unfold reflectDir
      rw [sub_eq_add_neg, neg_sub, he]
      unfold u
      module
    · intro t
      rw [mirror_slide hu, mirror_length hu]
      exact h t
  obtain ⟨t,ht,ht'⟩ := hxy.exists_pos_left hn (sub_ne_zero.mpr hrx)
  exact ⟨t,ht,ht'.symm⟩

lemma improve_two {k : ℕ} [NeZero k] (q q' : Fin k → Plane) (i : Fin k)
    (hi : i ≠ i+1) (h : ∀ j, j ≠ i+1 → q' j = q j)
    (hp : ∑ j, ‖q (j+1) - q j‖ ≤ ∑ j, ‖q' (j+1) - q' j‖) :
    ‖q (i+1) - q i‖ + ‖q (i+1+1) - q (i+1)‖ ≤
      ‖q' (i+1) - q i‖ + ‖q (i+1+1) - q' (i+1)‖ := by
  let cost := fun (p : Fin k → Plane) j => ‖p (j+1) - p j‖
  let S := (univ.erase i).erase (i+1)
  have split (p : Fin k → Plane) : ∑ j, cost p j =
      (∑ j ∈ S, cost p j) + cost p (i+1) + cost p i := by
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hi.symm, mem_univ (i+1)⟩)]
  have eq : ∑ j ∈ S, cost q' j = ∑ j ∈ S, cost q j := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_erase.mp hj
    have hji := (mem_erase.mp hj₂).1
    unfold cost
    rw [h j hj₁, h (j+1) (fun he => hji (add_right_cancel he))]
  change ∑ j, cost q j ≤ ∑ j, cost q' j at hp
  rw [split q, split q', eq] at hp
  have hi' : i+1+1 ≠ i+1 := fun he => hi (add_right_cancel he).symm
  have ht : cost q (i+1) + cost q i ≤ cost q' (i+1) + cost q' i := by linarith
  unfold cost at ht
  rw [h _ hi, h _ hi'] at ht
  linarith

open scoped Fin.NatCast in
lemma min_path {k : ℕ} [NeZero k] {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    (s : Fin k → Fin 3) (hs : ∀ i, s (i+1) ≠ s i)
    (A U : Fin k → Plane) (hA : ∀ i, A i = v (s i + 1))
    (hU : ∀ i, U i = v (s i + 2) - v (s i + 1))
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (hm : ∀ y : Fin k → ℝ,
      (∑ i, ‖(A (i+1) + x (i+1) • U (i+1)) - (A i + x i • U i)‖) ≤
      ∑ i, ‖(A (i+1) + y (i+1) • U (i+1)) - (A i + y i • U i)‖) :
    HasPeriodicBilliardPath v := by
  let q := fun i => A i + x i • U i
  have side (i) : q i ∈ openSegment ℝ (v (s i + 1)) (v (s i + 2)) := by
    refine ⟨1 - x i, x i, sub_pos.mpr (hx i).2, (hx i).1, by ring, ?_⟩
    unfold q
    rw [hA, hU]
    module
  refine ⟨k, fun n => q (Nat.cast n), fun n => s (Nat.cast n), NeZero.pos k, ?_, fun i => side (Nat.cast i), ?_, ?_⟩
  · intro i
    simp only [Nat.cast_add, Fin.natCast_self, add_zero, and_self, eq_self]
  · intro i
    simpa only [Nat.cast_add, Nat.cast_one] using hs (Nat.cast i)
  intro n
  rw [show n + 2 = n+1+1 by rfl]
  simp only [Nat.cast_add, Nat.cast_one]
  let i := (Nat.cast n : Fin k)
  refine reflection_at_min hv (hs i).symm (hs (i+1)) (side i) (side (i+1+1))
    (x (i+1)) ?_ ?_
  · unfold q
    rw [hA, hU]
  intro t
  let y := Function.update x (i+1) (x (i+1) + t)
  let q' := fun j => A j + y j • U j
  have hi : i ≠ i+1 := fun he => hs i (congrArg s he.symm)
  have hg : ∀ j, j ≠ i+1 → q' j = q j := by
    intro j hj
    simp only [q', q, y, Function.update_of_ne hj]
  have ht := improve_two q q' i hi hg (hm y)
  have he : q' (i+1) = q (i+1) + t • U (i+1) := by
    simp only [q', q, y, Function.update_self, add_smul, add_assoc]
  rw [he, add_sub_right_comm (q (i+1)) (t • U (i+1)) (q i),
    ← sub_sub (q (i+1+1)) (q (i+1)) (t • U (i+1)), hU (i+1)] at ht
  exact ht

lemma mesh_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (x : ℝ) :
    Tendsto (fun n => (⌊x * (m n : ℝ)⌋ : ℝ) / (m n : ℝ)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hb : Tendsto (fun n => x - (m n : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_inv_atTop_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change (0 : ℝ) < m n at hn
    rw [le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
    linarith [Int.lt_floor_add_one (x * (m n : ℝ))]
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

lemma grid_attains {k : ℕ} {P : (Fin k → ℝ) → ℝ} (hP : Continuous P)
    (L R : Fin k → ℝ)
    (h : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ a : Fin k → ℤ,
      let x := fun i => (a i : ℝ) / m
      x ∈ Set.Icc L R ∧ ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ) / m| ≤ m) →
        P x ≤ P (fun i => (z i : ℝ) / m) + 1 / ((n : ℝ) + 1)) :
    ∃ x ∈ Set.Icc L R, ∀ y, P x ≤ P y := by
  choose m hmn a ha using h
  let X : ℕ → Fin k → ℝ := fun n i => (a n i : ℝ) / m n
  obtain ⟨x,hx,φ,hφ,hlim⟩ := (isCompact_Icc (a := L) (b := R)).tendsto_subseq
    (x := X) (fun n => (ha n).1)
  refine ⟨x,hx,fun y => ?_⟩
  have hm : Tendsto (m ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f := id) (fun n => (hmn n).le) tendsto_id).comp hφ.tendsto_atTop
  let z := fun (n : ℕ) (i : Fin k) => ⌊y i * (m (φ n) : ℝ)⌋
  let Y := fun n i => (z n i : ℝ) / m (φ n)
  have hy : Tendsto Y atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i => mesh_limit hm (y i)
  have he : ∀ᶠ n in atTop, ∀ i, |Y n i| ≤ (m (φ n) : ℝ) := by
    refine eventually_all.mpr fun i => ?_
    have hu : Tendsto (fun n => (m (φ n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm
    filter_upwards [((tendsto_pi_nhds.mp hy i).abs.eventually
      (gt_mem_nhds (show |y i| < |y i| + 1 by linarith))),
      hu.eventually (eventually_ge_atTop (|y i| + 1))] with n hn hn'
    exact le_trans (le_of_lt hn) hn'
  have herr : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hs := ((hP.tendsto y).comp hy).add herr
  rw [add_zero] at hs
  apply le_of_tendsto_of_tendsto ((hP.tendsto x).comp hlim) hs
  filter_upwards [he] with n hn
  exact (ha (φ n)).2 (z n) hn

lemma join_faces {k : ℕ} [NeZero k] {P : (Fin k → ℝ) → ℝ}
    (hmid : ∀ x y, P (fun i => (x i + y i) / 2) ≤ (P x + P y) / 2)
    (h : ∀ (j : Fin k) (b : Bool), ∃ x : Fin k → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (if b then 0 < x j else x j < 1) ∧ ∀ z, P x ≤ P z) :
    ∃ x : Fin k → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ z, P x ≤ P z := by
  have combine (s : Finset (Fin k × Bool)) : ∃ x : Fin k → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ r ∈ s, if r.2 then 0 < x r.1 else x r.1 < 1) ∧ ∀ z, P x ≤ P z := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx, -, hm⟩ := h 0 true
      exact ⟨x,hx,by simp,hm⟩
    | @insert r s _ ih =>
      obtain ⟨x,hx,hs,hxm⟩ := ih
      obtain ⟨y,hy,hr,hym⟩ := h r.1 r.2
      refine ⟨fun i => (x i + y i) / 2, ?_, ?_, fun z => (hmid x y).trans ?_⟩
      · intro i
        constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
      · intro t ht
        rcases mem_insert.mp ht with ht|ht
        · subst t
          split_ifs at hr ⊢ <;>
            linarith [(hx r.1).1, (hx r.1).2]
        · have ht' := hs t ht
          split_ifs at ht' ⊢ <;>
            linarith [(hy t.1).1, (hy t.1).2]
      · linarith [hxm z, hym z]
  obtain ⟨x,-,hs,hm⟩ := combine univ
  exact ⟨x,fun i => ⟨hs (i,true) (mem_univ _),hs (i,false) (mem_univ _)⟩,hm⟩

lemma cost_mid {k : ℕ} [NeZero k] (A U : Fin k → Plane) (x y : Fin k → ℝ) :
    let q := fun (a : Fin k → ℝ) i => A i + a i • U i
    let P := fun a => ∑ i, ‖q a (i+1) - q a i‖
    P (fun i => (x i + y i) / 2) ≤ (P x + P y) / 2 := by
  intro q P
  unfold P
  rw [← sum_add_distrib, Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have eq : q (fun j => (x j + y j)/2) (i+1) - q (fun j => (x j + y j)/2) i =
      (1/2 : ℝ) • ((q x (i+1) - q x i) + (q y (i+1) - q y i)) := by
    unfold q
    module
  rw [eq, norm_smul_of_nonneg (by norm_num)]
  linarith [norm_add_le (q x (i+1) - q x i) (q y (i+1) - q y i)]

lemma from_grid {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    (h : ∃ k : ℕ, ∃ _hk : NeZero k, ∃ s : Fin k → Fin 3, (∀ i, s (i+1) ≠ s i) ∧
      let A := fun i => v (s i + 1)
      let U := fun i => v (s i + 2) - A i
      let q := fun (x : Fin k → ℝ) i => A i + x i • U i
      let P := fun x => ∑ i, ‖q x (i+1) - q x i‖
      ∀ (j : Fin k) (b : Bool), ∃ r : ℕ, ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ a : Fin k → ℤ,
        let δ := 1 / ((r : ℝ) + 1)
        let L := fun i => if i = j ∧ b = true then δ else (0 : ℝ)
        let R := fun i => if i = j ∧ b = false then 1 - δ else (1 : ℝ)
        let x := fun i => (a i : ℝ) / m
        x ∈ Set.Icc L R ∧ ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ) / m| ≤ m) →
          P x ≤ P (fun i => (z i : ℝ) / m) + 1 / ((n : ℝ) + 1)) :
    HasPeriodicBilliardPath v := by
  obtain ⟨k,hk,s,hs,h⟩ := h
  let A := fun i => v (s i + 1)
  let U := fun i => v (s i + 2) - A i
  let q := fun (x : Fin k → ℝ) i => A i + x i • U i
  let P := fun x => ∑ i, ‖q x (i+1) - q x i‖
  have hP : Continuous P := by
    unfold P q
    fun_prop
  refine Exists.elim (join_faces (P := P) (cost_mid A U) ?_)
    (fun x h => min_path hv s hs A U (fun _ => rfl) (fun _ => rfl) x h.1 h.2)
  intro j b
  obtain ⟨r,hr⟩ := h j b
  let δ := 1 / ((r : ℝ) + 1)
  let L := fun i => if i = j ∧ b = true then δ else (0 : ℝ)
  let R := fun i => if i = j ∧ b = false then 1 - δ else (1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := grid_attains hP L R hr
  refine ⟨x,?_,?_,hm⟩
  · intro i
    have lo : L i ≤ x i := hx i
    have hi : x i ≤ R i := hx' i
    unfold L at lo
    unfold R at hi
    constructor
    · split at lo <;> linarith
    · split at hi <;> linarith
  · have lo : L j ≤ x j := hx j
    have hi : x j ≤ R j := hx' j
    cases b <;> simp [L, R] at lo hi ⊢ <;> linarith

def H1 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → inner ℝ (v 1) (v 2) < 0 →
    8 * (inner ℝ (v 1) (v 2))^2 ≤ ‖v 2‖^2 →
    ∃ k : ℕ, ∃ _hk : NeZero k, ∃ s : Fin k → Fin 3, (∀ i, s (i+1) ≠ s i) ∧
      let A := fun i => v (s i + 1)
      let U := fun i => v (s i + 2) - A i
      let q := fun (x : Fin k → ℝ) i => A i + x i • U i
      let P := fun x => ∑ i, ‖q x (i+1) - q x i‖
      ∀ (j : Fin k) (b : Bool), ∃ r : ℕ, ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ a : Fin k → ℤ,
        let δ := 1 / ((r : ℝ) + 1)
        let L := fun i => if i = j ∧ b = true then δ else (0 : ℝ)
        let R := fun i => if i = j ∧ b = false then 1 - δ else (1 : ℝ)
        let x := fun i => (a i : ℝ) / m
        x ∈ Set.Icc L R ∧ ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ) / m| ≤ m) →
          P x ≤ P (fun i => (z i : ℝ) / m) + 1 / ((n : ℝ) + 1)

def H2 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → inner ℝ (v 1) (v 2) < 0 →
    ‖v 2‖^2 < 8 * (inner ℝ (v 1) (v 2))^2 →
    ∃ k : ℕ, ∃ _hk : NeZero k, ∃ s : Fin k → Fin 3, (∀ i, s (i+1) ≠ s i) ∧
      let A := fun i => v (s i + 1)
      let U := fun i => v (s i + 2) - A i
      let q := fun (x : Fin k → ℝ) i => A i + x i • U i
      let P := fun x => ∑ i, ‖q x (i+1) - q x i‖
      ∀ (j : Fin k) (b : Bool), ∃ r : ℕ, ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ a : Fin k → ℤ,
        let δ := 1 / ((r : ℝ) + 1)
        let L := fun i => if i = j ∧ b = true then δ else (0 : ℝ)
        let R := fun i => if i = j ∧ b = false then 1 - δ else (1 : ℝ)
        let x := fun i => (a i : ℝ) / m
        x ∈ Set.Icc L R ∧ ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ) / m| ≤ m) →
          P x ≤ P (fun i => (z i : ℝ) / m) + 1 / ((n : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.H2 := by
  intro small large v hv h₀ h₁ ho
  apply from_grid hv
  rcases le_or_gt (8 * (inner ℝ (v 1) (v 2))^2) (‖v 2‖^2) with h|h
  · exact small v hv h₀ h₁ ho h
  · exact large v hv h₀ h₁ ho h

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R1

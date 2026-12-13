import OMAStatements.S_mo_382533

open OMA.S_mo_382533

namespace Cylinder382533

abbrev coord (v : Space) (i : Fin 3) : ℝ := v.ofLp i

def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

def axial (i : Fin 3) : Space := WithLp.toLp 2 (fun j => if j = i then 1 else 0)

theorem axial_eq_single (i : Fin 3) : axial i = EuclideanSpace.single i 1 := by
  ext j
  exact (PiLp.single_apply 2 ℝ i 1 j).symm

@[simp] theorem vec_fst (x y z : ℝ) : coord (vec x y z) 0 = x := rfl
@[simp] theorem vec_snd (x y z : ℝ) : coord (vec x y z) 1 = y := rfl
@[simp] theorem vec_thd (x y z : ℝ) : coord (vec x y z) 2 = z := rfl

theorem norm_sq (v : Space) : ‖v‖ ^ 2 = coord v 0 ^ 2 + coord v 1 ^ 2 + coord v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

@[simp] theorem norm_axial (i : Fin 3) : ‖axial i‖ = 1 := by
  simp [axial_eq_single]

@[simp] theorem inner_axial (v : Space) (i : Fin 3) : inner ℝ v (axial i) = coord v i := by
  simp [axial_eq_single, EuclideanSpace.inner_single_right]

def tx (i : Fin 3) : Fin 3 := ![1, 0, 0] i
def ty (i : Fin 3) : Fin 3 := ![2, 2, 1] i

def radialSq (v c : Space) (i : Fin 3) : ℝ :=
  (coord v (tx i) - coord c (tx i)) ^ 2 + (coord v (ty i) - coord c (ty i)) ^ 2

theorem radial_norm_sq (v c : Space) (i : Fin 3) :
    ‖(v - c) - (coord v i - coord c i) • axial i‖ ^ 2 = radialSq v c i := by
  rw [norm_sq]
  have hc (j : Fin 3) :
      coord ((v-c) - (coord v i - coord c i) • axial i) j =
        coord v j - coord c j - (coord v i - coord c i) * (if j = i then 1 else 0) := by
    change coord v j - coord c j - (coord v i - coord c i) * coord (axial i) j = _
    rfl
  rw [hc, hc, hc]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;>
    norm_num [radialSq, tx, ty, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.ext_iff]

theorem mem_tube {h r : ℝ} (hr : 0 ≤ r) (v c : Space) (i : Fin 3) :
    v ∈ cylinder (2*h) r c (axial i) ↔
      |coord v i - coord c i| ≤ h ∧ radialSq v c i ≤ r^2 := by
  have hh : 2*h/2 = h := by ring
  change (|inner ℝ (v-c) (axial i)| ≤ 2*h/2 ∧
    ‖(v-c) - inner ℝ (v-c) (axial i) • axial i‖ ≤ r) ↔ _
  rw [inner_axial, hh]
  change (|coord v i - coord c i| ≤ h ∧ ‖(v-c) - (coord v i - coord c i) • axial i‖ ≤ r) ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) hr, radial_norm_sq]

theorem strict_mem {h r : ℝ} (hr : 0 ≤ r) (v c : Space) (i : Fin 3)
    (ha : |coord v i - coord c i| < h) (hd : radialSq v c i < r^2) :
    v ∈ interior (cylinder (2*h) r c (axial i)) := by
  have cont (j : Fin 3) : Continuous (fun w : Space => coord w j - coord c j) :=
    (PiLp.continuous_apply 2 _ j).sub continuous_const
  have co : IsOpen ({w | |coord w i - coord c i| < h} ∩
      {w | radialSq w c i < r^2} : Set Space) :=
    (isOpen_lt (cont i).abs continuous_const).inter
      (isOpen_lt (((cont (tx i)).pow 2).add ((cont (ty i)).pow 2)) continuous_const)
  apply interior_maximal _ co (show v ∈ _ from ⟨ha, hd⟩)
  intro w hw
  exact (mem_tube hr w c i).2 ⟨le_of_lt hw.1, le_of_lt hw.2⟩

theorem strict_radial {h r : ℝ} (hr : 0 < r) (v c : Space) (i : Fin 3)
    (hv : v ∈ interior (cylinder (2*h) r c (axial i))) :
    radialSq v c i < r^2 := by
  have hv' := (mem_tube hr.le v c i).1 (interior_subset hv)
  by_contra! hbad
  have he : radialSq v c i = r^2 := le_antisymm hv'.2 hbad
  let w := (v-c) - (coord v i - coord c i) • axial i
  have hw (j : Fin 3) (hj : j ≠ i) : coord w j = coord v j - coord c j := by
    change coord v j - coord c j - (coord v i - coord c i) * coord (axial i) j = _
    simp [coord, axial, hj]
  have hx : tx i ≠ i := by fin_cases i <;> decide
  have hy : ty i ≠ i := by fin_cases i <;> decide
  have hc : Continuous (fun t : ℝ => v + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : ∀ᶠ t : ℝ in nhds 0, v + t • w ∈ cylinder (2*h) r c (axial i) := by
    have hh : Filter.Tendsto (fun t : ℝ => v + t • w) (nhds 0) (nhds v) := by
      have ht := hc.continuousAt (x := (0 : ℝ))
      change Filter.Tendsto (fun t : ℝ => v + t • w) (nhds 0) (nhds (v + (0 : ℝ) • w)) at ht
      simpa using ht
    exact hh (mem_interior_iff_mem_nhds.mp hv)
  have hcl : (0 : ℝ) ∈ closure (Set.Ioi 0) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  obtain ⟨t, ht, htp⟩ := mem_closure_iff_nhds.mp hcl _ hn
  have htpos : 0 < t := htp
  have hle := ((mem_tube hr.le _ _ _).1 ht).2
  have hm : radialSq (v + t • w) c i = (1+t)^2 * radialSq v c i := by
    unfold radialSq
    change (coord v (tx i) + t * coord w (tx i) - coord c (tx i)) ^ 2 +
      (coord v (ty i) + t * coord w (ty i) - coord c (ty i)) ^ 2 = _
    rw [hw _ hx, hw _ hy]
    ring
  rw [hm, he] at hle
  have hh : 1 < (1+t)^2 := by nlinarith
  exact (not_lt_of_ge hle) (by nlinarith only [mul_lt_mul_of_pos_right hh (sq_pos_of_pos hr)])

theorem ball_iff (v : Space) :
    v ∈ Metric.closedBall 0 1 ↔ coord v 0 ^ 2 + coord v 1 ^ 2 + coord v 2 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg v) zero_le_one, norm_sq]
  norm_num

theorem axis_frame (u : Space) (hu : ‖u‖ = 1) :
    ∃ f : Space ≃ₗᵢ[ℝ] Space, f u = axial 2 := by
  classical
  have ho : Orthonormal ℝ (Subtype.val : (↑({u} : Set Space)) → Space) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val = u := a.property
    have hb : b.val = u := b.property
    have he : a = b := Subtype.ext (ha.trans hb.symm)
    simp [he, hb, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨s, b, hs, hb⟩ := ho.exists_orthonormalBasis_extension
  let j : s := ⟨u, hs (Set.mem_singleton u)⟩
  have hbj : b j = u := congrFun hb j
  have hc : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_euclideanSpace, Fintype.card_fin]
  let e : s ≃ Fin 3 := Fintype.equivOfCardEq (by simpa using hc)
  let e' := e.trans (Equiv.swap (e j) 2)
  have hej : e' j = 2 := by simp [e']
  let b' := b.reindex e'
  have hb' : b' 2 = u := by
    have h : e'.symm 2 = j := e'.symm_apply_eq.mpr hej.symm
    simpa [b', h] using hbj
  refine ⟨b'.repr, ?_⟩
  have hh := b'.repr_symm_single 2
  rw [hb'] at hh
  exact (b'.repr.symm_apply_eq.mp hh).symm.trans (axial_eq_single 2).symm

theorem map_tube (f : Space ≃ₗᵢ[ℝ] Space) (l r : ℝ) (c u v : Space) :
    f v ∈ cylinder l r (f c) (f u) ↔ v ∈ cylinder l r c u := by
  unfold cylinder
  simp only [Set.mem_ofPred_eq, ← f.map_sub, f.inner_map_map, ← f.map_smul, f.norm_map]

theorem map_packing {l r : ℝ} {n : ℕ} (f : Space ≃ₗᵢ[ℝ] Space)
    (c a : Fin n → Space) (hp : IsPacking l r c a) :
    IsPacking l r (f ∘ c) (f ∘ a) := by
  have him (i : Fin n) : f '' cylinder l r (c i) (a i) = cylinder l r (f (c i)) (f (a i)) := by
    ext x
    obtain ⟨v, rfl⟩ := f.surjective x
    rw [f.injective.mem_set_image, map_tube]
  refine ⟨fun i => (f.norm_map _).trans (hp.1 i), ?_, ?_⟩
  · intro i x hx
    obtain ⟨v, rfl⟩ := f.surjective x
    have hv := hp.2.1 i ((map_tube f l r (c i) (a i) v).1 hx)
    simpa only [mem_closedBall_zero_iff, f.norm_map] using hv
  · intro i j hij
    change Disjoint (interior (cylinder l r (f (c i)) (f (a i))))
      (interior (cylinder l r (f (c j)) (f (a j))))
    rw [← him i, ← him j]
    change Disjoint (interior (f.toHomeomorph '' _)) (interior (f.toHomeomorph '' _))
    rw [← f.toHomeomorph.image_interior, ← f.toHomeomorph.image_interior]
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    have he' : w = v := f.injective he
    exact Set.disjoint_left.mp (hp.2.2 i j hij) hv (he' ▸ hw)


@[simp] theorem radial_x (v c : Space) :
    radialSq v c 0 = (coord v 1 - coord c 1)^2 + (coord v 2 - coord c 2)^2 := rfl

@[simp] theorem radial_y (v c : Space) :
    radialSq v c 1 = (coord v 0 - coord c 0)^2 + (coord v 2 - coord c 2)^2 := rfl

@[simp] theorem radial_z (v c : Space) :
    radialSq v c 2 = (coord v 0 - coord c 0)^2 + (coord v 1 - coord c 1)^2 := rfl

structure DiskPacking {ι : Type} (r : ℝ) (a b : ι → ℝ) : Prop where
  inside : ∀ i x y, (x - a i)^2 + (y - b i)^2 ≤ r^2 → x^2 + y^2 ≤ 1/2
  apart : ∀ i j, i ≠ j → (2*r)^2 ≤ (a i - a j)^2 + (b i - b j)^2

theorem extract_disks {n : ℕ} {h r : ℝ} (hh : 0 < h) (hh2 : h^2 = 1/2) (hr : 0 < r)
    (u : Space) (c : Fin n → Space) (hu : ‖u‖ = 1) (hz : ∀ i, inner ℝ (c i) u = 0)
    (hp : IsPacking (2*h) r c (fun _ => u)) :
    ∃ a b : Fin n → ℝ, DiskPacking r a b := by
  obtain ⟨f, hf⟩ := axis_frame u hu
  let d := f ∘ c
  have hd : IsPacking (2*h) r d (fun _ => axial 2) := by
    simpa [d, Function.comp_def, hf] using map_packing f c (fun _ => u) hp
  have hd0 (i : Fin n) : coord (d i) 2 = 0 := by
    rw [← inner_axial, ← hf]
    exact (f.inner_map_map _ _).trans (hz i)
  refine ⟨fun i => coord (d i) 0, fun i => coord (d i) 1, ⟨?_, ?_⟩⟩
  · intro i x y hxy
    have hm : vec x y h ∈ cylinder (2*h) r (d i) (axial 2) := by
      apply (mem_tube hr.le _ _ _).2
      simpa [hd0 i, abs_of_pos hh] using hxy
    have hb := (ball_iff _).1 (hd.2.1 i hm)
    simp only [vec_fst, vec_snd, vec_thd, hh2] at hb
    linarith
  · intro i j hij
    by_contra! hab
    let x := (coord (d i) 0 + coord (d j) 0) / 2
    let y := (coord (d i) 1 + coord (d j) 1) / 2
    let w := vec x y 0
    have ha (k : Fin n) : |coord w 2 - coord (d k) 2| < h := by simpa [w, hd0] using hh
    have hi : radialSq w (d i) 2 < r^2 := by
      simp only [w, radial_z, vec_fst, vec_snd, x, y]
      nlinarith only [hab]
    have hj : radialSq w (d j) 2 < r^2 := by
      simp only [w, radial_z, vec_fst, vec_snd, x, y]
      nlinarith only [hab]
    exact Set.disjoint_left.mp (hd.2.2 i j hij)
      (strict_mem hr.le _ _ _ (ha i) hi) (strict_mem hr.le _ _ _ (ha j) hj)

theorem sq_bound {a b : ℝ} (hb : 0 ≤ b) (ha : |a| ≤ b) : a^2 ≤ b^2 :=
  sq_le_sq.mpr (by rwa [abs_of_nonneg hb])

theorem abs_diff_left {x y r : ℝ} (hr : 0 ≤ r) (h : x^2 + y^2 ≤ r^2) : |x| ≤ r :=
  abs_le_of_sq_le_sq (by nlinarith only [h, sq_nonneg y]) hr

theorem abs_diff_right {x y r : ℝ} (hr : 0 ≤ r) (h : x^2 + y^2 ≤ r^2) : |y| ≤ r :=
  abs_le_of_sq_le_sq (by nlinarith only [h, sq_nonneg x]) hr

theorem abs_near {x a r : ℝ} (h : |x-a| ≤ r) : |x| ≤ |a| + r := by
  calc
    |x| = |(x-a)+a| := by rw [sub_add_cancel]
    _ ≤ |x-a| + |a| := abs_add_le _ _
    _ ≤ |a| + r := by linarith

theorem abs_near' {x a r : ℝ} (h : |x-a| ≤ r) : |a| ≤ |x| + r :=
  abs_near (by rwa [abs_sub_comm])

theorem same_axis {h r : ℝ} (hr : 0 < r) (i : Fin 3) (c d : Space)
    (hd : (2*r)^2 ≤ radialSq c d i) :
    Disjoint (interior (cylinder (2*h) r c (axial i)))
      (interior (cylinder (2*h) r d (axial i))) := by
  rw [Set.disjoint_left]
  intro v hv hw
  have hvc := strict_radial hr v c i hv
  have hvd := strict_radial hr v d i hw
  unfold radialSq at hvc hvd hd
  nlinarith only [hvc, hvd, hd,
    sq_nonneg (2*coord v (tx i) - coord c (tx i) - coord d (tx i)),
    sq_nonneg (2*coord v (ty i) - coord c (ty i) - coord d (ty i))]

-- Turn the two outer strips from the z direction into the y direction.
def centerY (a b : ℝ) : Space := vec a 0 b

def centerX (y z : ℝ) : Space := vec 0 y z

-- Lower the cylinders near y = 0 in the middle strip.
theorem z_tube {h r a b s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1000)
    (hh : 0 ≤ h) (hh' : h ≤ 71/100) (hh2 : h^2 = 1/2) (ha : |a| ≤ 1/2)
    (hs : s = 0 ∨ (s = -(1/10) ∧ |b| ≤ 1/10))
    (hd : ∀ x y, (x-a)^2 + (y-b)^2 ≤ r^2 → x^2+y^2 ≤ 1/2) :
    cylinder (2*h) r (vec a b s) (axial 2) ⊆ Metric.closedBall 0 1 := by
  intro v hv
  have ht := (mem_tube hr _ _ _).1 hv
  simp only [radial_z, vec_fst, vec_snd, vec_thd] at ht
  apply (ball_iff v).2
  rcases hs with rfl | ⟨rfl, hb⟩
  · have zz : coord v 2 ^ 2 ≤ h^2 := sq_bound hh (by simpa using ht.1)
    have hxy := hd _ _ ht.2
    linarith
  · have hax := abs_near (abs_diff_left hr ht.2)
    have hay := abs_near (abs_diff_right hr ht.2)
    have haz := abs_near ht.1
    have hx : |coord v 0| ≤ 501/1000 := by linarith
    have hy : |coord v 1| ≤ 101/1000 := by linarith
    have hz : |coord v 2| ≤ 81/100 := by
      norm_num at haz
      linarith
    nlinarith only [sq_bound (by norm_num) hx, sq_bound (by norm_num) hy,
      sq_bound (by norm_num) hz]

theorem y_tube {h r a b : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (hh2 : h^2 = 1/2)
    (hd : ∀ x y, (x-a)^2 + (y-b)^2 ≤ r^2 → x^2+y^2 ≤ 1/2) :
    cylinder (2*h) r (centerY a b) (axial 1) ⊆ Metric.closedBall 0 1 := by
  intro v hv
  have ht := (mem_tube hr _ _ _).1 hv
  simp only [centerY, radial_y, vec_fst, vec_snd, vec_thd, sub_zero] at ht
  have hxy := hd _ _ ht.2
  have hy := sq_bound hh ht.1
  apply (ball_iff v).2
  linarith

theorem x_tube {h r y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1000)
    (hh : 0 ≤ h) (hh2 : h^2 = 1/2) (hy : 0 ≤ y ∧ y ≤ 3/1000)
    (hz : 2/3 ≤ z ∧ z ≤ 2/3 + 3/1000) :
    cylinder (2*h) r (centerX y z) (axial 0) ⊆ Metric.closedBall 0 1 := by
  intro v hv
  have ht := (mem_tube hr _ _ _).1 hv
  simp only [centerX, radial_x, vec_fst, vec_snd, vec_thd, sub_zero] at ht
  have hxx := sq_bound hh ht.1
  have hy' := abs_near (abs_diff_left hr ht.2)
  have hz' := abs_near (abs_diff_right hr ht.2)
  rw [abs_of_nonneg hy.1] at hy'
  rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z)] at hz'
  have hyy : |coord v 1| ≤ 1/100 := by linarith [hy.2]
  have hzz : |coord v 2| ≤ 68/100 := by linarith [hz.2]
  apply (ball_iff v).2
  nlinarith only [hxx, hh2, sq_bound (by norm_num) hyy, sq_bound (by norm_num) hzz]

theorem tubes_zy {h r a b s a' b' : ℝ} (hr : 0 < r)
    (ha : |a| ≤ 1/2) (ha' : 1/2 + 3*r ≤ |a'|) :
    Disjoint (interior (cylinder (2*h) r (vec a b s) (axial 2)))
      (interior (cylinder (2*h) r (centerY a' b') (axial 1))) := by
  rw [Set.disjoint_left]
  intro v hv hw
  have h1 := ((mem_tube hr.le _ _ _).1 (interior_subset hv)).2
  have h2 := ((mem_tube hr.le _ _ _).1 (interior_subset hw)).2
  simp only [radial_z, vec_fst, vec_snd] at h1
  simp only [centerY, radial_y, vec_fst, vec_thd] at h2
  have hx := abs_near (abs_diff_left hr.le h1)
  have hx' := abs_near' (abs_diff_left hr.le h2)
  linarith

theorem tubes_zx {h r a b s y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1000) (hh : h ≤ 71/100)
    (hs : (s = 0 ∧ 1/10 < |b|) ∨ s = -(1/10))
    (hy : 0 ≤ y ∧ y ≤ 3/1000) (hz : 2/3 ≤ z) :
    Disjoint (interior (cylinder (2*h) r (vec a b s) (axial 2)))
      (interior (cylinder (2*h) r (centerX y z) (axial 0))) := by
  rw [Set.disjoint_left]
  intro v hv hw
  have h1 := (mem_tube hr _ _ _).1 (interior_subset hv)
  have h2 := ((mem_tube hr _ _ _).1 (interior_subset hw)).2
  simp only [radial_z, vec_fst, vec_snd, vec_thd] at h1
  simp only [centerX, radial_x, vec_snd, vec_thd] at h2
  rcases hs with ⟨_, hb⟩ | he
  · have hby := abs_near' (abs_diff_right hr h1.2)
    have hxy := abs_near (abs_diff_left hr h2)
    rw [abs_of_nonneg hy.1] at hxy
    linarith [hy.2]
  · have h1z := (abs_le.mp h1.1).2
    have h2z := (abs_le.mp (abs_diff_right hr h2)).1
    linarith

theorem tubes_yx {h r a b y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1000)
    (ha : 1/2 + 3*r ≤ |a|) (hz : 2/3 ≤ z)
    (hd : ∀ x y, (x-a)^2 + (y-b)^2 ≤ r^2 → x^2+y^2 ≤ 1/2) :
    Disjoint (interior (cylinder (2*h) r (centerY a b) (axial 1)))
      (interior (cylinder (2*h) r (centerX y z) (axial 0))) := by
  rw [Set.disjoint_left]
  intro v hv hw
  have h1 := ((mem_tube hr _ _ _).1 (interior_subset hv)).2
  have h2 := ((mem_tube hr _ _ _).1 (interior_subset hw)).2
  simp only [centerY, radial_y, vec_fst, vec_thd] at h1
  simp only [centerX, radial_x, vec_snd, vec_thd] at h2
  have hax := abs_near' (abs_diff_left hr h1)
  have hx : (1/2 : ℝ) ≤ |coord v 0| := by linarith
  have hxs : (1/2 : ℝ)^2 ≤ coord v 0 ^ 2 := by
    have h := sq_le_sq.mpr (by simpa using hx : |(1/2 : ℝ)| ≤ |coord v 0|)
    exact h
  have hxy := hd _ _ h1
  have hzs : coord v 2 ^ 2 ≤ (1/2 : ℝ)^2 := by linarith
  have h1z := (abs_le.mp (abs_le_of_sq_le_sq hzs (by norm_num))).2
  have h2z := (abs_le.mp (abs_diff_right hr h2)).1
  linarith


theorem cells {ι : Type} {r base : ℝ} (hr : 0 < r) (p : ℕ) (f : ι → ℝ)
    (hf : ∀ i, base ≤ f i ∧ f i < base + (p : ℝ)*r) :
    ∃ c : ι → Fin p, ∀ i j, c i = c j → |f i - f j| < r := by
  let t (i : ι) := (f i - base) / r
  have ht0 (i : ι) : 0 ≤ t i := div_nonneg (sub_nonneg.mpr (hf i).1) hr.le
  have htp (i : ι) : t i < (p : ℝ) := (div_lt_iff₀ hr).2 (by linarith [(hf i).2])
  let c (i : ι) : Fin p := ⟨⌊t i⌋₊, (Nat.floor_lt (ht0 i)).2 (htp i)⟩
  refine ⟨c, ?_⟩
  intro i j hc
  have he : ⌊t i⌋₊ = ⌊t j⌋₊ := congrArg Fin.val hc
  have hli := Nat.floor_le (ht0 i)
  have hlj := Nat.floor_le (ht0 j)
  have hui := Nat.lt_floor_add_one (t i)
  have huj := Nat.lt_floor_add_one (t j)
  rw [he] at hli hui
  have h1 : t i < t j + 1 := by linarith only [hui, hlj]
  have h2 : t j < t i + 1 := by linarith only [huj, hli]
  have hi : t i * r = f i - base := div_mul_cancel₀ _ hr.ne'
  have hj : t j * r = f j - base := div_mul_cancel₀ _ hr.ne'
  apply abs_lt.mpr
  constructor
  · have h := mul_lt_mul_of_pos_right h2 hr
    linarith only [h, hi, hj]
  · have h := mul_lt_mul_of_pos_right h1 hr
    linarith only [h, hi, hj]

theorem rectangle_count {ι : Type} [Fintype ι] {r x y : ℝ} (hr : 0 < r)
    {p q : ℕ} (a b : ι → ℝ)
    (ha : ∀ i, x ≤ a i ∧ a i < x + (p : ℝ)*r)
    (hb : ∀ i, y ≤ b i ∧ b i < y + (q : ℝ)*r)
    (hs : ∀ i j, i ≠ j → (2*r)^2 ≤ (a i-a j)^2 + (b i-b j)^2) :
    Fintype.card ι ≤ p*q := by
  obtain ⟨c, hc⟩ := cells hr p a ha
  obtain ⟨d, hd⟩ := cells hr q b hb
  let f (i : ι) := (c i, d i)
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    have h1 := hc i j (congrArg Prod.fst he)
    have h2 := hd i j (congrArg Prod.snd he)
    have hh1 := sq_lt_sq.mpr (by rwa [abs_of_pos hr] : |a i-a j| < |r|)
    have hh2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr] : |b i-b j| < |r|)
    nlinarith only [hh1, hh2, hs i j hij, sq_nonneg r]
  simpa using Fintype.card_le_of_injective f hf

theorem centers_bounded {ι : Type} {r : ℝ} {a b : ι → ℝ} (hp : DiskPacking r a b) (i : ι) :
    |a i| < 1 ∧ |b i| < 1 := by
  have h := hp.inside i (a i) (b i) (by simpa using sq_nonneg r)
  have ha : (a i)^2 < (1 : ℝ)^2 := by nlinarith only [h, sq_nonneg (b i)]
  have hb : (b i)^2 < (1 : ℝ)^2 := by nlinarith only [h, sq_nonneg (a i)]
  exact ⟨abs_lt_of_sq_lt_sq ha zero_le_one, abs_lt_of_sq_lt_sq hb zero_le_one⟩

theorem count_all {n M : ℕ} {r : ℝ} (hr : 0 < r) (hM : (M : ℝ)*r = 1)
    {a b : Fin n → ℝ} (hp : DiskPacking r a b) :
    n ≤ (2*M)*(2*M) := by
  have htop : (-1 : ℝ) + ((2*M : ℕ) : ℝ)*r = 1 := by push_cast; linarith
  have ha (i : Fin n) : (-1 : ℝ) ≤ a i ∧ a i < -1 + ((2*M : ℕ) : ℝ)*r := by
    rw [htop]
    exact ⟨(abs_lt.mp (centers_bounded hp i).1).1.le, (abs_lt.mp (centers_bounded hp i).1).2⟩
  have hb (i : Fin n) : (-1 : ℝ) ≤ b i ∧ b i < -1 + ((2*M : ℕ) : ℝ)*r := by
    rw [htop]
    exact ⟨(abs_lt.mp (centers_bounded hp i).2).1.le, (abs_lt.mp (centers_bounded hp i).2).2⟩
  simpa using rectangle_count hr a b ha hb hp.apart

theorem grid_spacing {N : ℕ} {r : ℝ} (hr : 0 < r) (i j : Fin N) (hne : i ≠ j) :
    (2*r)^2 ≤ (3*(i.val : ℝ)*r - 3*(j.val : ℝ)*r)^2 := by
  have haux (k l : Fin N) (hlt : k.val < l.val) :
      2*r ≤ 3*(l.val : ℝ)*r - 3*(k.val : ℝ)*r := by
    have hle : k.val + 1 ≤ l.val := hlt
    have hle' : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hle' hr.le
    linarith only [hmul, hr]
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hab : |2*r| = 2*r := abs_of_nonneg (by positivity)
  apply sq_le_sq.mpr
  rw [hab]
  rcases lt_or_gt_of_ne hv with h | h
  · linarith only [haux i j h, neg_le_abs (3*(i.val : ℝ)*r - 3*(j.val : ℝ)*r)]
  · exact (haux j i h).trans (le_abs_self _)

-- Each of the two discarded strips has width 3r.
theorem count_discarded {n M : ℕ} {r : ℝ} (hr : 0 < r) (hM : (M : ℝ)*r = 1)
    {a b : Fin n → ℝ} (hp : DiskPacking r a b) :
    let p : Fin n → Prop := fun i => 1/2 < |a i| ∧ |a i| < 1/2+3*r
    Fintype.card {i // p i} ≤ 12*M := by
  classical
  intro p
  let Lost := {i : Fin n // p i}
  let Pos := {i : Lost // 0 ≤ a i.val}
  let Neg := {i : Lost // ¬ 0 ≤ a i.val}
  have htop : (-1 : ℝ) + ((2*M : ℕ) : ℝ)*r = 1 := by push_cast; linarith
  have hb (i : Fin n) : (-1 : ℝ) ≤ b i ∧ b i < -1 + ((2*M : ℕ) : ℝ)*r := by
    rw [htop]
    exact ⟨(abs_lt.mp (centers_bounded hp i).2).1.le, (abs_lt.mp (centers_bounded hp i).2).2⟩
  have haPos (i : Pos) :
      (1/2 : ℝ) ≤ a i.val.val ∧ a i.val.val < 1/2 + ((3 : ℕ) : ℝ)*r := by
    have hi := i.val.property
    change 1/2 < |a i.val.val| ∧ |a i.val.val| < 1/2+3*r at hi
    rw [abs_of_nonneg i.property] at hi
    simpa using And.intro hi.1.le hi.2
  have haNeg (i : Neg) :
      (-1/2-3*r : ℝ) ≤ a i.val.val ∧ a i.val.val < (-1/2-3*r) + ((3 : ℕ) : ℝ)*r := by
    have hi := i.val.property
    change 1/2 < |a i.val.val| ∧ |a i.val.val| < 1/2+3*r at hi
    rw [abs_of_neg (lt_of_not_ge i.property)] at hi
    push_cast
    constructor <;> linarith [hi.1, hi.2]
  have hPos := rectangle_count hr (fun i : Pos => a i.val.val) (fun i : Pos => b i.val.val)
    haPos (fun i => hb i.val.val)
    (fun i j hij => hp.apart _ _ (fun h => hij (Subtype.ext (Subtype.ext h))))
  have hNeg := rectangle_count hr (fun i : Neg => a i.val.val) (fun i : Neg => b i.val.val)
    haNeg (fun i => hb i.val.val)
    (fun i j hij => hp.apart _ _ (fun h => hij (Subtype.ext (Subtype.ext h))))
  have hpc : Fintype.card Pos ≤ Fintype.card Lost :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hnc : Fintype.card Neg = Fintype.card Lost - Fintype.card Pos :=
    Fintype.card_subtype_compl (fun i : Lost => 0 ≤ a i.val)
  change Fintype.card Lost ≤ _
  omega


theorem add_cylinders {n N M : ℕ} {h r : ℝ} (hh : 0 < h) (hh' : h ≤ 71/100)
    (hh2 : h^2 = 1/2) (hr : 0 < r) (hr' : r ≤ 1/1000)
    (hM : (M : ℝ)*r = 1) (hNr : (N : ℝ)*r = 1/1000) (hN : 12*M < N*N)
    {a b : Fin n → ℝ} (hp : DiskPacking r a b) :
    ∃ c u : Fin (n+1) → Space, IsPacking (2*h) r c u := by
  classical
  let Low := {i : Fin n // |a i| ≤ 1/2}
  let High := {i : Fin n // 1/2+3*r ≤ |a i|}
  let Lost := {i : Fin n // 1/2 < |a i| ∧ |a i| < 1/2+3*r}
  let Grid := Fin N × Fin N
  let I := (Low ⊕ High) ⊕ Grid
  let s (i : Fin n) : ℝ := if |b i| ≤ 1/10 then -(1/10) else 0
  let step (i : Fin N) : ℝ := 3*(i.val : ℝ)*r
  let gridY (i : Grid) : ℝ := step i.1
  let gridZ (i : Grid) : ℝ := 2/3 + step i.2
  have step_bounds (i : Fin N) : 0 ≤ step i ∧ step i ≤ 3/1000 := by
    have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
    have hmul := mul_le_mul_of_nonneg_right hi hr.le
    dsimp [step]
    exact ⟨by positivity, by linarith only [hmul, hNr]⟩
  have gridY_bounds (i : Grid) : 0 ≤ gridY i ∧ gridY i ≤ 3/1000 := step_bounds i.1
  have gridZ_bounds (i : Grid) : 2/3 ≤ gridZ i ∧ gridZ i ≤ 2/3 + 3/1000 := by
    dsimp [gridZ]
    exact ⟨by linarith [(step_bounds i.2).1], by linarith [(step_bounds i.2).2]⟩
  have hs_ball (i : Fin n) : s i = 0 ∨ (s i = -(1/10) ∧ |b i| ≤ 1/10) := by
    by_cases hi : |b i| ≤ 1/10
    · exact Or.inr ⟨if_pos hi, hi⟩
    · exact Or.inl (if_neg hi)
  have hs_disj (i : Fin n) : (s i = 0 ∧ 1/10 < |b i|) ∨ s i = -(1/10) := by
    by_cases hi : |b i| ≤ 1/10
    · exact Or.inr (if_pos hi)
    · exact Or.inl ⟨if_neg hi, lt_of_not_ge hi⟩
  let cLow (i : Low) := vec (a i.val) (b i.val) (s i.val)
  let cHigh (i : High) := centerY (a i.val) (b i.val)
  let cGrid (i : Grid) := centerX (gridY i) (gridZ i)
  let c : I → Space := Sum.elim (Sum.elim cLow cHigh) cGrid
  let k : I → Fin 3 := Sum.elim (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 0)
  have hc : ∀ i, cylinder (2*h) r (c i) (axial (k i)) ⊆ Metric.closedBall 0 1 := by
    rintro ((i | i) | i)
    · exact z_tube hr.le hr' hh.le hh' hh2 i.property (hs_ball i.val) (hp.inside i.val)
    · exact y_tube hr.le hh.le hh2 (hp.inside i.val)
    · exact x_tube hr.le hr' hh.le hh2 (gridY_bounds i) (gridZ_bounds i)
  have hgg (i j : Grid) (hij : i ≠ j) : (2*r)^2 ≤ radialSq (cGrid i) (cGrid j) 0 := by
    simp only [cGrid, centerX, radial_x, vec_snd, vec_thd]
    by_cases hfst : i.1 = j.1
    · have hsnd : i.2 ≠ j.2 := fun hsnd => hij (Prod.ext hfst hsnd)
      have hd : gridZ i - gridZ j = step i.2 - step j.2 := by dsimp [gridZ]; ring
      rw [hd]
      have h := grid_spacing hr i.2 j.2 hsnd
      exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
    · have h := grid_spacing hr i.1 j.1 hfst
      exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hd : ∀ i j : I, i ≠ j →
      Disjoint (interior (cylinder (2*h) r (c i) (axial (k i))))
        (interior (cylinder (2*h) r (c j) (axial (k j)))) := by
    rintro ((i | i) | i) ((j | j) | j) hij
    · have hne : i.val ≠ j.val := fun he =>
        hij (congrArg (fun x : Low => (Sum.inl (Sum.inl x) : I)) (Subtype.ext he))
      apply same_axis hr 2 (cLow i) (cLow j)
      simpa [cLow] using hp.apart i.val j.val hne
    · exact tubes_zy hr i.property j.property
    · exact tubes_zx hr.le hr' hh' (hs_disj i.val) (gridY_bounds j) (gridZ_bounds j).1
    · exact (tubes_zy hr j.property i.property).symm
    · have hne : i.val ≠ j.val := fun he =>
        hij (congrArg (fun x : High => (Sum.inl (Sum.inr x) : I)) (Subtype.ext he))
      apply same_axis hr 1 (cHigh i) (cHigh j)
      simpa [cHigh, centerY] using hp.apart i.val j.val hne
    · exact tubes_yx hr.le hr' i.property (gridZ_bounds j).1 (hp.inside i.val)
    · exact (tubes_zx hr.le hr' hh' (hs_disj j.val) (gridY_bounds i) (gridZ_bounds i).1).symm
    · exact (tubes_yx hr.le hr' j.property (gridZ_bounds i).1 (hp.inside j.val)).symm
    · exact same_axis hr 0 (cGrid i) (cGrid j) (hgg i j (fun he => hij (congrArg (fun x : Grid => (Sum.inr x : I)) he)))
  let place (i : Fin n) : (Low ⊕ High) ⊕ Lost :=
    if hl : |a i| ≤ 1/2 then Sum.inl (Sum.inl ⟨i, hl⟩)
    else if hh : 1/2+3*r ≤ |a i| then Sum.inl (Sum.inr ⟨i, hh⟩)
    else Sum.inr ⟨i, lt_of_not_ge hl, lt_of_not_ge hh⟩
  let index : (Low ⊕ High) ⊕ Lost → Fin n :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hleft : Function.LeftInverse index place := by
    intro i
    dsimp [place]
    split_ifs <;> rfl
  have hpartition := Fintype.card_le_of_injective place hleft.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hpartition
  have hlost : Fintype.card Lost ≤ 12*M := count_discarded hr hM hp
  have hcard : n+1 ≤ Fintype.card I := by
    change n+1 ≤ Fintype.card ((Low ⊕ High) ⊕ (Fin N × Fin N))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let f : Fin (n+1) → I := fun i => (Fintype.equivFin I).symm (Fin.castLE hcard i)
  have hf : Function.Injective f :=
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective hcard)
  exact ⟨fun i => c (f i), fun i => axial (k (f i)), fun i => norm_axial _,
    fun i => hc _, fun i j hij => hd _ _ (fun he => hij (hf he))⟩

end Cylinder382533

open Cylinder382533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382533.main) := by
  intro conjecture
  let h := Real.sqrt 2 / 2
  have hroot : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hh2 : h^2 = 1/2 := by dsimp [h]; nlinarith only [hroot]
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : h ≤ 71/100 := by
    by_contra! hn
    have he := sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 71/100) hh.le |>.2 hn
    norm_num [hh2] at he
  have hlength : 2*h = Real.sqrt 2 := by dsimp [h]; ring
  have hlen2 : Real.sqrt 2 ≤ 2 := by linarith only [hh', hlength]
  obtain ⟨ε, hε, hb⟩ := conjecture (Real.sqrt 2) le_rfl hlen2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (12000 : ℝ) (1/ε))
  have hN0 : (12000 : ℕ) < N := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left (12000 : ℝ) (1/ε)) hN)
  let M := 1000*N
  have hMN : (M : ℝ) = 1000*(N : ℝ) := by simp [M]
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMp : 0 < (M : ℝ) := by rw [hMN]; positivity
  let r := 1/(M : ℝ)
  have hr : 0 < r := one_div_pos.mpr hMp
  have hM : (M : ℝ)*r = 1 := by dsimp [r]; field_simp
  have hNr : (N : ℝ)*r = 1/1000 := by rw [hMN] at hM; linarith only [hM]
  have hr' : r ≤ 1/1000 := by
    have hNN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hmul := mul_le_mul_of_nonneg_right hNN hr.le
    linarith only [hNr, hmul]
  have hrε : r < ε := by
    have hNε : 1/ε < (N : ℝ) := lt_of_le_of_lt (le_max_right (12000 : ℝ) (1/ε)) hN
    have hlt : 1/ε < (M : ℝ) := by rw [hMN]; linarith only [hNε, hNp]
    have hm := (div_lt_iff₀ hε).1 hlt
    exact (div_lt_iff₀ hMp).2 (by linarith only [hm])
  have hg : 12*M < N*N := by
    have hm := Nat.mul_lt_mul_of_pos_right hN0 (by omega : 0 < N)
    simpa [M, ← Nat.mul_assoc] using hm
  have all : ∀ n : ℕ, ∃ a b : Fin n → ℝ, DiskPacking r a b := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    | succ n ih =>
      obtain ⟨a, b, hd⟩ := ih
      obtain ⟨c, u, hp⟩ := add_cylinders hh hh' hh2 hr hr' hM hNr hg hd
      rw [hlength] at hp
      obtain ⟨v, d, hv, hzero, hdpack⟩ := hb r hr (by linarith only [hr']) hrε _ c u hp
      rw [← hlength] at hdpack
      exact extract_disks hh hh2 hr v d hv hzero hdpack
  obtain ⟨a, b, hp⟩ := all ((2*M)*(2*M)+1)
  have hn := count_all hr hM hp
  omega

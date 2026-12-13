import OMAStatements.S_mo_81109

open scoped BigOperators
open OMA.S_mo_81109

namespace OMA.P_mo_81109

private theorem ray_mem_cone {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ S) : ray (A i) ∈ cone A S := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hni
    exact absurd hi hni

private theorem convex_cone {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) :
    Convex ℝ (cone A S) := by
  rintro u ⟨cu, hcu, rfl⟩ v ⟨cv, hcv, rfl⟩ a b ha hb _
  refine ⟨fun i => a * cu i + b * cv i, fun i => add_nonneg (mul_nonneg ha (hcu i))
    (mul_nonneg hb (hcv i)), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, smul_smul, smul_smul]

private theorem coherent_iff_hasConvexSupport (n : ℕ) (A : Fin n → Point)
    (T : Finset (Finset (Fin n))) (htri : Triangulates A T) :
    Coherent A T ↔ HasConvexSupport A T := by
  constructor
  · rintro ⟨h, hcoh⟩
    by_cases hT : T.Nonempty
    · choose l hl_eq hl_lt using fun S : T => hcoh S.1 S.2
      let lfun : Finset (Fin n) → HomogeneousPoint →ₗ[ℝ] ℝ := fun S =>
        if hS : S ∈ T then l ⟨S, hS⟩ else 0
      have hlfun_eq : ∀ S ∈ T, ∀ i ∈ S, lfun S (ray (A i)) = h i := fun S hS i hi => by
        simp only [lfun, dif_pos hS]
        exact hl_eq ⟨S, hS⟩ i hi
      have hlfun_lt : ∀ S ∈ T, ∀ i ∉ S, lfun S (ray (A i)) < h i := fun S hS i hi => by
        simp only [lfun, dif_pos hS]
        exact hl_lt ⟨S, hS⟩ i hi
      have hlfun_le : ∀ S ∈ T, ∀ i : Fin n, lfun S (ray (A i)) ≤ h i := fun S hS i => by
        by_cases hi : i ∈ S
        · exact (hlfun_eq S hS i hi).le
        · exact (hlfun_lt S hS i hi).le
      let H : HomogeneousPoint → ℝ := fun v => T.sup' hT (fun S => lfun S v)
      have hHconv : ConvexOn ℝ (cone A Finset.univ) H := by
        refine ⟨convex_cone A Finset.univ, ?_⟩
        intro u _ v _ a b ha hb _
        change T.sup' hT (fun S => lfun S (a • u + b • v)) ≤
          a * T.sup' hT (fun S => lfun S u) + b * T.sup' hT (fun S => lfun S v)
        rw [Finset.sup'_le_iff]
        intro S hS
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun U => lfun U u) hS) ha)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun U => lfun U v) hS) hb)
      refine ⟨H, hHconv, fun S hS => ⟨lfun S, ?_, ?_⟩⟩
      · rintro v ⟨c, hc, rfl⟩
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro U hU
          rw [map_sum, map_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            ((hlfun_le U hU i).trans_eq (hlfun_eq S hS i hi).symm) (hc i)
        · exact Finset.le_sup' (fun U => lfun U _) hS
      · intro i hi
        obtain ⟨U, hU, hiU⟩ := htri.2.1 i
        have hlt : lfun S (ray (A i)) < lfun U (ray (A i)) := by
          rw [hlfun_eq U hU i hiU]
          exact hlfun_lt S hS i hi
        exact lt_of_lt_of_le hlt (Finset.le_sup' (fun W => lfun W (ray (A i))) hU)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨fun _ => 0, ⟨convex_cone A Finset.univ, fun _ _ _ _ _ _ _ _ _ => by simp⟩,
        fun S hS => absurd hS (Finset.notMem_empty S)⟩
  · rintro ⟨H, _, hsup⟩
    refine ⟨fun i => H (ray (A i)), fun S hS => ?_⟩
    obtain ⟨l, hleq, hllt⟩ := hsup S hS
    exact ⟨l, fun i hi => (hleq _ (ray_mem_cone A S hi)).symm, hllt⟩

private theorem not_coherent_example : ¬ Coherent points triangles := by
  rintro ⟨h, hcoh⟩
  have hmem1 : ({0, 1, 4} : Finset (Fin 6)) ∈ triangles := by decide
  have hmem2 : ({1, 2, 5} : Finset (Fin 6)) ∈ triangles := by decide
  have hmem3 : ({0, 2, 3} : Finset (Fin 6)) ∈ triangles := by decide
  obtain ⟨l1, hl1_eq, hl1_lt⟩ := hcoh {0, 1, 4} hmem1
  obtain ⟨l2, hl2_eq, hl2_lt⟩ := hcoh {1, 2, 5} hmem2
  obtain ⟨l3, hl3_eq, hl3_lt⟩ := hcoh {0, 2, 3} hmem3
  have hrel1 : (4 : ℝ) • ray (points 3) + ray (points 1) =
      ray (points 0) + (4 : ℝ) • ray (points 4) := by
    ext k; fin_cases k <;> simp [ray, points] <;> norm_num
  have hrel2 : (4 : ℝ) • ray (points 4) + ray (points 2) =
      ray (points 1) + (4 : ℝ) • ray (points 5) := by
    ext k; fin_cases k <;> simp [ray, points] <;> norm_num
  have hrel3 : (4 : ℝ) • ray (points 5) + ray (points 0) =
      ray (points 2) + (4 : ℝ) • ray (points 3) := by
    ext k; fin_cases k <;> simp [ray, points] <;> norm_num
  have heq1 := congrArg l1 hrel1
  simp only [map_add, map_smul, smul_eq_mul,
    hl1_eq 0 (by decide), hl1_eq 1 (by decide), hl1_eq 4 (by decide)] at heq1
  have hlt1 : l1 (ray (points 3)) < h 3 := hl1_lt 3 (by decide)
  have heq2 := congrArg l2 hrel2
  simp only [map_add, map_smul, smul_eq_mul,
    hl2_eq 1 (by decide), hl2_eq 2 (by decide), hl2_eq 5 (by decide)] at heq2
  have hlt2 : l2 (ray (points 4)) < h 4 := hl2_lt 4 (by decide)
  have heq3 := congrArg l3 hrel3
  simp only [map_add, map_smul, smul_eq_mul,
    hl3_eq 0 (by decide), hl3_eq 2 (by decide), hl3_eq 3 (by decide)] at heq3
  have hlt3 : l3 (ray (points 5)) < h 5 := hl3_lt 5 (by decide)
  linarith

private theorem affineIndep_three {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdet : ((points j).1 - (points i).1) * ((points k).2 - (points i).2) -
      ((points k).1 - (points i).1) * ((points j).2 - (points i).2) ≠ 0) :
    AffineIndependent ℝ (fun v : ({i, j, k} : Finset (Fin 6)) => points v.1) := by
  rw [affineIndependent_iff]
  intro s w hw_sum hw_comb x hx
  have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
  let f : ({i, j, k} : Finset (Fin 6)) → ℝ := fun v => if v ∈ s then w v else 0
  let vi : ({i, j, k} : Finset (Fin 6)) := ⟨i, by simp⟩
  let vj : ({i, j, k} : Finset (Fin 6)) := ⟨j, by simp⟩
  let vk : ({i, j, k} : Finset (Fin 6)) := ⟨k, by simp⟩
  have huniv : (Finset.univ : Finset ({i, j, k} : Finset (Fin 6))) = {vi, vj, vk} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, vi, vj, vk]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have hne1 : vi ≠ vj := fun h => hij (congrArg Subtype.val h)
  have hne2 : vi ≠ vk := fun h => hik (congrArg Subtype.val h)
  have hne3 : vj ≠ vk := fun h => hjk (congrArg Subtype.val h)
  have hfilt : (Finset.univ : Finset ({i, j, k} : Finset (Fin 6))).filter (· ∈ s) = s := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_f : f vi + f vj + f vk = 0 := by
    have h1 : ∑ v : ({i, j, k} : Finset (Fin 6)), f v = ∑ v ∈ s, w v := by
      dsimp only [f]
      rw [← Finset.sum_filter, hfilt]
    rw [huniv, Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton] at h1
    linarith
  have hcomb_f : f vi • points i + f vj • points j + f vk • points k = 0 := by
    have h1 : ∑ v : ({i, j, k} : Finset (Fin 6)), f v • points v.1 =
        ∑ v ∈ s, w v • points v.1 := by
      have hsub : ∀ v : ({i, j, k} : Finset (Fin 6)),
          f v • points v.1 = if v ∈ s then w v • points v.1 else 0 := fun v => by
        dsimp only [f]; split_ifs <;> simp
      simp_rw [hsub]
      rw [← Finset.sum_filter, hfilt]
    have hw0 : ∑ v ∈ s, w v • points v.1 = 0 := hw_comb
    rw [huniv, Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton] at h1
    have h2 : f vi • points i + (f vj • points j + f vk • points k) = 0 := h1.trans hw0
    simpa [add_assoc] using h2
  have hfst : f vi * (points i).1 + f vj * (points j).1 + f vk * (points k).1 = 0 := by
    have := congrArg Prod.fst hcomb_f
    simpa using this
  have hsnd : f vi * (points i).2 + f vj * (points j).2 + f vk * (points k).2 = 0 := by
    have := congrArg Prod.snd hcomb_f
    simpa using this
  have h1 : f vj * ((points j).1 - (points i).1) + f vk * ((points k).1 - (points i).1) = 0 := by
    linear_combination hfst - (points i).1 * hsum_f
  have h2 : f vj * ((points j).2 - (points i).2) + f vk * ((points k).2 - (points i).2) = 0 := by
    linear_combination hsnd - (points i).2 * hsum_f
  have hfvj : f vj = 0 := by
    have hmul : f vj * (((points j).1 - (points i).1) * ((points k).2 - (points i).2) -
        ((points k).1 - (points i).1) * ((points j).2 - (points i).2)) = 0 := by
      linear_combination ((points k).2 - (points i).2) * h1 - ((points k).1 - (points i).1) * h2
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hfvk : f vk = 0 := by
    have hmul : f vk * (((points j).1 - (points i).1) * ((points k).2 - (points i).2) -
        ((points k).1 - (points i).1) * ((points j).2 - (points i).2)) = 0 := by
      linear_combination ((points j).1 - (points i).1) * h2 - ((points j).2 - (points i).2) * h1
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hfvi : f vi = 0 := by linarith
  have hx_mem : x ∈ ({vi, vj, vk} : Finset ({i, j, k} : Finset (Fin 6))) := by
    rw [← huniv]; exact Finset.mem_univ x
  have hfx : f x = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl <;> assumption
  simpa [f, hx] using hfx

private theorem mem_face_three {i j k : Fin 6} {p : Point} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hx : a * (points i).1 + b * (points j).1 + c * (points k).1 = p.1)
    (hy : a * (points i).2 + b * (points j).2 + c * (points k).2 = p.2) :
    p ∈ face points {i, j, k} := by
  have hi : points i ∈ points '' (({i, j, k} : Finset (Fin 6)) : Set (Fin 6)) :=
    ⟨i, by simp, rfl⟩
  have hj : points j ∈ points '' (({i, j, k} : Finset (Fin 6)) : Set (Fin 6)) :=
    ⟨j, by simp, rfl⟩
  have hk : points k ∈ points '' (({i, j, k} : Finset (Fin 6)) : Set (Fin 6)) :=
    ⟨k, by simp, rfl⟩
  have hconv : Convex ℝ (face points {i, j, k}) := convex_convexHull ℝ _
  have h1 : points i ∈ face points {i, j, k} := subset_convexHull ℝ _ hi
  have h2 : points j ∈ face points {i, j, k} := subset_convexHull ℝ _ hj
  have h3 : points k ∈ face points {i, j, k} := subset_convexHull ℝ _ hk
  have hp : p = a • points i + b • points j + c • points k := by
    apply Prod.ext <;> simp [hx, hy]
  rw [hp]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simp [ha0, hb0, hc1, h3]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hq : (a / (a + b)) • points i + (b / (a + b)) • points j ∈ face points {i, j, k} :=
      hconv h1 h2 (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by field_simp)
    have hcomb := hconv hq h3 hab_pos.le hc (by linarith)
    have heq : (a + b) • ((a / (a + b)) • points i + (b / (a + b)) • points j) + c • points k =
        a • points i + b • points j + c • points k := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
        mul_div_cancel₀ _ hab_pos.ne']
    rwa [heq] at hcomb

private theorem face_eq_combos (S : Finset (Fin 6)) (p : Point) :
    p ∈ face points S ↔ ∃ c : Fin 6 → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ (∑ i ∈ S, c i = 1) ∧
      (∑ i ∈ S, c i • points i = p) := by
  constructor
  · intro hp
    rw [face, convexHull_eq] at hp
    rcases hp with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    choose g hgS hgz using fun x : t => hz x.1 x.2
    classical
    let c : Fin 6 → ℝ := fun i => ∑ x ∈ t.attach, if g x = i then w x.1 else 0
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i _
      exact Finset.sum_nonneg fun x _ => by split_ifs; exact hw x.1 x.2; exact le_rfl
    · calc ∑ i ∈ S, c i = ∑ x ∈ t.attach, ∑ i ∈ S, (if g x = i then w x.1 else 0) :=
            Finset.sum_comm
        _ = ∑ x ∈ t.attach, w x.1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.mem_coe.mp (hgS x)]
        _ = ∑ x ∈ t, w x := Finset.sum_attach t w
        _ = 1 := hwsum
    · calc ∑ i ∈ S, c i • points i
          = ∑ i ∈ S, ∑ x ∈ t.attach, (if g x = i then w x.1 else 0) • points i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_smul]
        _ = ∑ x ∈ t.attach, ∑ i ∈ S, (if g x = i then w x.1 else 0) • points i :=
              Finset.sum_comm
        _ = ∑ x ∈ t.attach, w x.1 • z x.1 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single (g x)]
              · simp [hgz x]
              · intro i _ hi
                simp [Ne.symm hi]
              · intro hng
                exact absurd (hgS x) hng
        _ = ∑ x ∈ t, w x • z x := Finset.sum_attach t (fun x => w x • z x)
        _ = t.centerMass w z := by rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
  · rintro ⟨c, hc, hsum, rfl⟩
    have hcm : S.centerMass c points = ∑ i ∈ S, c i • points i :=
      Finset.centerMass_eq_of_sum_1 _ _ hsum
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull S hc (by linarith) fun i hi => ⟨i, hi, rfl⟩

private theorem face_inter_of_sep (S U : Finset (Fin 6)) (a b e : ℝ)
    (hS : ∀ i ∈ S, if i ∈ U then a * (points i).1 + b * (points i).2 - e = 0
      else 0 < a * (points i).1 + b * (points i).2 - e)
    (hU : ∀ j ∈ U, if j ∈ S then a * (points j).1 + b * (points j).2 - e = 0
      else a * (points j).1 + b * (points j).2 - e < 0) :
    face points S ∩ face points U = face points (S ∩ U) := by
  apply Set.Subset.antisymm
  · rintro p ⟨hpS, hpU⟩
    rw [face_eq_combos] at hpS hpU ⊢
    rcases hpS with ⟨c, hc, hcsum, hcp⟩
    rcases hpU with ⟨d, hd, hdsum, hdp⟩
    let L : Point → ℝ := fun q => a * q.1 + b * q.2 - e
    have hLpS : L p = ∑ i ∈ S, c i * L (points i) := by
      have hp1 : p.1 = ∑ i ∈ S, c i * (points i).1 := by
        rw [← hcp, Prod.fst_sum]; rfl
      have hp2 : p.2 = ∑ i ∈ S, c i * (points i).2 := by
        rw [← hcp, Prod.snd_sum]; rfl
      have h2 : e = ∑ i ∈ S, c i * e := by rw [← Finset.sum_mul, hcsum, one_mul]
      calc a * p.1 + b * p.2 - e
          = a * (∑ i ∈ S, c i * (points i).1) + b * (∑ i ∈ S, c i * (points i).2) -
              ∑ i ∈ S, c i * e := by rw [hp1, hp2]; conv_lhs => rw [h2]
        _ = ∑ i ∈ S, c i * (a * (points i).1 + b * (points i).2 - e) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
    have hLpU : L p = ∑ j ∈ U, d j * L (points j) := by
      have hp1 : p.1 = ∑ j ∈ U, d j * (points j).1 := by
        rw [← hdp, Prod.fst_sum]; rfl
      have hp2 : p.2 = ∑ j ∈ U, d j * (points j).2 := by
        rw [← hdp, Prod.snd_sum]; rfl
      have h2 : e = ∑ j ∈ U, d j * e := by rw [← Finset.sum_mul, hdsum, one_mul]
      calc a * p.1 + b * p.2 - e
          = a * (∑ j ∈ U, d j * (points j).1) + b * (∑ j ∈ U, d j * (points j).2) -
              ∑ j ∈ U, d j * e := by rw [hp1, hp2]; conv_lhs => rw [h2]
        _ = ∑ j ∈ U, d j * (a * (points j).1 + b * (points j).2 - e) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hge : 0 ≤ L p := by
      rw [hLpS]
      refine Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) ?_
      have h := hS i hi
      split_ifs at h <;> linarith
    have hle : L p ≤ 0 := by
      rw [hLpU]
      refine Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hd j hj) ?_
      have h := hU j hj
      split_ifs at h <;> linarith
    have hLp0 : ∑ i ∈ S, c i * L (points i) = 0 := by linarith
    have hc_zero : ∀ i ∈ S, i ∉ U → c i = 0 := by
      intro i hiS hiU
      have hterm0 : c i * L (points i) = 0 := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => by
          refine mul_nonneg (hc k hk) ?_
          have h := hS k hk
          split_ifs at h <;> linarith).mp hLp0
        exact hall i hiS
      have hLpos : 0 < L (points i) := by
        have h := hS i hiS
        rwa [if_neg hiU] at h
      exact (mul_eq_zero.mp hterm0).resolve_right hLpos.ne'
    refine ⟨c, fun i hi => hc i (Finset.mem_inter.mp hi).1, ?_, ?_⟩
    · rw [← hcsum]
      refine Finset.sum_subset Finset.inter_subset_left fun i hiS hni => ?_
      exact hc_zero i hiS (fun hiU => hni (Finset.mem_inter.mpr ⟨hiS, hiU⟩))
    · rw [← hcp]
      refine Finset.sum_subset Finset.inter_subset_left fun i hiS hni => ?_
      rw [hc_zero i hiS (fun hiU => hni (Finset.mem_inter.mpr ⟨hiS, hiU⟩)), zero_smul]
  · intro p hp
    exact ⟨convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hp,
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)) hp⟩

private theorem sep_check {S U : Finset (Fin 6)} (a b e : ℝ)
    (hS : ∀ i ∈ S, if i ∈ U then a * (points i).1 + b * (points i).2 - e = 0
      else 0 < a * (points i).1 + b * (points i).2 - e)
    (hU : ∀ j ∈ U, if j ∈ S then a * (points j).1 + b * (points j).2 - e = 0
      else a * (points j).1 + b * (points j).2 - e < 0) :
    face points S ∩ face points U = face points (S ∩ U) ∧
    face points U ∩ face points S = face points (U ∩ S) := by
  have h1 := face_inter_of_sep S U a b e hS hU
  refine ⟨h1, ?_⟩
  rw [Set.inter_comm, Finset.inter_comm]
  exact h1

private theorem triangulates_example : Triangulates points triangles := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [points] at hij ⊢
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{3, 4, 5}, by decide, by decide⟩
  · intro S hS
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
    · exact ⟨by decide, affineIndep_three (by decide) (by decide) (by decide) (by simp [points]; try norm_num)⟩
  · apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun S _ => convexHull_mono ?_
      rintro _ ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · intro p hp
      let Big : Set Point := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 4}
      have hBig_conv : Convex ℝ Big := by
        rintro u ⟨hu1, hu2, hu3⟩ v ⟨hv1, hv2, hv3⟩ a b ha hb hab
        simp only [Big, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hrange : Set.range points ⊆ Big := by
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [Big, points] <;> norm_num
      have hpBig : p ∈ Big := convexHull_min hrange hBig_conv hp
      rcases hpBig with ⟨hx, hy, hxy⟩
      obtain ⟨x, y⟩ := p
      dsimp only at hx hy hxy
      by_cases h1 : 2 * x + 3 * y ≥ 8 ∧ 2 * x + y ≥ 4
      · refine Set.mem_biUnion (by decide : ({0, 1, 4} : Finset (Fin 6)) ∈ triangles) ?_
        exact mem_face_three (a := (2 * x + y - 4) / 4) (b := (2 * x + 3 * y - 8) / 4)
          (c := (-4 * x - 4 * y + 16) / 4) (by linarith) (by linarith) (by linarith) (by ring)
          (by simp [points]; ring) (by simp [points]; ring)
      · by_cases h2 : x ≥ 2 * y ∧ x + 2 * y ≤ 4
        · refine Set.mem_biUnion (by decide : ({0, 2, 3} : Finset (Fin 6)) ∈ triangles) ?_
          exact mem_face_three (a := (x - 2 * y) / 4) (b := (-x - 2 * y + 4) / 4)
            (c := y) (by linarith) (by linarith) (by linarith) (by ring)
            (by simp [points]; ring) (by simp [points])
        · by_cases h3 : x + y ≥ 3 ∧ 2 * x + 3 * y ≤ 8 ∧ x + 2 * y ≥ 4
          · refine Set.mem_biUnion (by decide : ({0, 3, 4} : Finset (Fin 6)) ∈ triangles) ?_
            exact mem_face_three (a := x + y - 3) (b := -2 * x - 3 * y + 8)
              (c := x + 2 * y - 4) (by linarith) (by linarith) (by linarith) (by ring)
              (by simp [points]; ring) (by simp [points]; ring)
          · by_cases h4 : y ≥ x ∧ 3 * x + y ≤ 4
            · refine Set.mem_biUnion (by decide : ({1, 2, 5} : Finset (Fin 6)) ∈ triangles) ?_
              exact mem_face_three (a := (-x + y) / 4) (b := (-3 * x - y + 4) / 4)
                (c := x) (by linarith) (by linarith) (by linarith) (by ring)
                (by simp [points]; try ring) (by simp [points]; try ring)
            · by_cases h5 : x ≤ 1 ∧ 3 * x + y ≥ 4 ∧ 2 * x + y ≤ 4
              · refine Set.mem_biUnion (by decide : ({1, 4, 5} : Finset (Fin 6)) ∈ triangles) ?_
                exact mem_face_three (a := -x + 1) (b := 3 * x + y - 4)
                  (c := -2 * x - y + 4) (by linarith) (by linarith) (by linarith) (by ring)
                  (by simp [points]; ring) (by simp [points]; ring)
              · by_cases h6 : y ≤ 1 ∧ x ≥ y ∧ 2 * y ≥ x
                · refine Set.mem_biUnion (by decide : ({2, 3, 5} : Finset (Fin 6)) ∈ triangles) ?_
                  exact mem_face_three (a := -y + 1) (b := x - y)
                    (c := -x + 2 * y) (by linarith) (by linarith) (by linarith) (by ring)
                    (by simp [points]; ring) (by simp [points]; ring)
                · refine Set.mem_biUnion (by decide : ({3, 4, 5} : Finset (Fin 6)) ∈ triangles) ?_
                  have hx1 : 1 ≤ x := by
                    by_contra hc; push Not at hc
                    by_cases hyx : y < x
                    · have h2y : x > 2 * y := by
                        by_contra hle; exact h6 ⟨by linarith, by linarith, by linarith⟩
                      exact h2 ⟨by linarith, by linarith⟩
                    · have h3xy : 3 * x + y > 4 := by
                        by_contra hle; exact h4 ⟨by linarith, by linarith⟩
                      have h2xy : 2 * x + y > 4 := by
                        by_contra hle; exact h5 ⟨by linarith, by linarith, by linarith⟩
                      exact h1 ⟨by linarith, by linarith⟩
                  have hy1 : 1 ≤ y := by
                    by_contra hc; push Not at hc
                    have h2y : x > 2 * y := by
                      by_contra hle; exact h6 ⟨by linarith, by linarith, by linarith⟩
                    have hx2y : x + 2 * y > 4 := by
                      by_contra hle; exact h2 ⟨by linarith, by linarith⟩
                    by_cases h23 : 2 * x + 3 * y ≤ 8
                    · exact h3 ⟨by linarith, h23, by linarith⟩
                    · exact h1 ⟨by linarith, by linarith⟩
                  have hxy3 : x + y ≤ 3 := by
                    by_contra hc; push Not at hc
                    by_cases h23 : 2 * x + 3 * y ≤ 8
                    · exact h3 ⟨by linarith, h23, by linarith⟩
                    · exact h1 ⟨by linarith, by linarith⟩
                  exact mem_face_three (a := x - 1) (b := y - 1) (c := -x - y + 3)
                    (by linarith) (by linarith) (by linarith) (by ring)
                    (by simp [points]; ring) (by simp [points]; ring)
  · intro S hS U hU
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS hU
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (sep_check 3 5 12 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 3 8 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 5 2 8 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 1 4 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 4 6 15 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 3 4 11 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 3 5 12 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp
    · exact (sep_check (-3) (-6) (-12) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 (-3) 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 (-6) (-3) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 1 (-2) 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 1 (-6) (-4) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 3 8 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-3) (-6) (-12) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp
    · exact (sep_check 6 2 9 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 3 1 5 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 3 7 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 1 1 3 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 5 2 8 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 2 (-3) 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 6 2 9 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp
    · exact (sep_check (-6) (-2) (-8) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check (-6) 6 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check (-6) (-1) (-7) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 2 1 4 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 2 (-6) (-3) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 3 1 5 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-6) (-2) (-8) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp
    · exact (sep_check (-5) 6 1 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check (-6) 0 (-6) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 4 6 15 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 1 (-2) 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 2 3 7 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-6) 6 0 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-5) 6 1 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp
    · exact (sep_check 0 (-6) (-6) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).1
    · exact (sep_check 3 4 11 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 1 (-6) (-4) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 1 1 3 (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-6) (-1) (-7) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check (-6) 0 (-6) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · exact (sep_check 0 (-6) (-6) (by intro i hi; fin_cases i <;> simp [points] at hi ⊢ <;> norm_num)
        (by intro j hj; fin_cases j <;> simp [points] at hj ⊢ <;> norm_num)).2
    · simp

end OMA.P_mo_81109

theorem OMA.solution : type_of% @OMA.S_mo_81109.main :=
  ⟨OMA.P_mo_81109.coherent_iff_hasConvexSupport,
   OMA.P_mo_81109.triangulates_example,
   OMA.P_mo_81109.not_coherent_example⟩

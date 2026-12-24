import OMAReductions.R_opg_cube_simplex_conjecture_R1

-- Reduction opg-cube-simplex-conjecture.R1.H2.R2 of step opg-cube-simplex-conjecture.R1.H2
-- Credit: @treybeathard-jpg

/-!
# Local spanning sets, vertex growth and extraction of simple faces

The unconditional part rotates a supporting hyperplane around its current
maximizers and a forbidden vertex set E. At maximality the two sets together
affinely span the face. Without a k-simplex, deleting any independent B
therefore leaves a set which spans after restoring at most k points from B.
Taking B to be a basis also recovers the classical linear bound (Werner and
Wotzlaw, Lemma 3.2, https://arxiv.org/abs/0710.3726).

H1 is a geometric descent statement. The proof of power_bound turns it into
a whole family of vertex bounds, of arbitrarily high polynomial degree.
H2 asks for the simple case. H3 asks for a large simple face in the remaining
class. All three hypotheses are left open in this file.
-/

namespace OMA.R_opg_cube_simplex_conjecture_R1_H2_R2

open OMA.S_opg_cube_simplex_conjecture

-- The basic hull, extreme point and exposed simplex lemmas are from
-- @zxcipo753 via LTS Wiki, lines 28–166 and 458–585.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b5ae07eb5bb66a4419638b003257ef087f237a6/reductions/opg-cube-simplex-conjecture.R1.H2.R1.lean#L28-L166
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b5ae07eb5bb66a4419638b003257ef087f237a6/reductions/opg-cube-simplex-conjecture.R1.H2.R1.lean#L458-L585

private lemma vectorSpan_convexHull_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    vectorSpan ℝ (convexHull ℝ A) = vectorSpan ℝ A := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

private lemma dim_convexHull_eq {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dim (convexHull ℝ A) = dim A := by
  unfold dim
  rw [vectorSpan_convexHull_eq]

private lemma card_ge_dim_add_one {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hpos : 1 ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) + 1 ≤ S.card := by
  classical
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty,
      dim, vectorSpan_empty, finrank_bot] at hpos
    omega
  obtain ⟨x₀, hx₀⟩ := hSne
  let D : Finset (EuclideanSpace ℝ (Fin n)) := (S.erase x₀).image (· -ᵥ x₀)
  have hdim_eq :
      dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
        Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) := by
    unfold dim
    rw [vectorSpan_convexHull_eq, vectorSpan_eq_span_vsub_finset_right_ne ℝ hx₀]
  have hle1 : Module.finrank ℝ (Submodule.span ℝ (D : Set (EuclideanSpace ℝ (Fin n)))) ≤ D.card :=
    finrank_span_finset_le_card (R := ℝ) D
  have hle2 : D.card ≤ (S.erase x₀).card := Finset.card_image_le
  have hcard_ins : (insert x₀ (S.erase x₀)).card = S.card :=
    congrArg Finset.card (Finset.insert_erase hx₀)
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase x₀ S)] at hcard_ins
  omega

private lemma extremePoints_convexHull_eq_of_irr {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =
      (S : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Set.Subset.antisymm (extremePoints_convexHull_subset) ?_
  intro x hxS
  have hxP : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) :=
    subset_convexHull ℝ _ hxS
  refine ⟨hxP, fun y hy z hz hopen => ?_⟩
  by_contra hxy_ne
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  have hmem_sdiff : ∀ u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))),
      u ≠ x → ∃ (t : ℝ) (w : EuclideanSpace ℝ (Fin n)),
        0 ≤ t ∧ t < 1 ∧ w ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) ∧
        u = t • x + (1 - t) • w := by
    intro u hu hux
    rw [Finset.convexHull_eq] at hu
    obtain ⟨f, hf_nonneg, hf_sum, rfl⟩ := hu
    have hfx_lt : f x < 1 := by
      by_contra hge
      push Not at hge
      have hfx_le : f x ≤ 1 := by
        rw [← hf_sum]
        exact Finset.single_le_sum (fun v hv => hf_nonneg v hv) (Finset.mem_coe.mp hxS)
      have hfx_eq : f x = 1 := le_antisymm hfx_le hge
      have hrest_zero : ∀ v ∈ S.erase x, f v = 0 := by
        have hsum_erase : ∑ v ∈ S.erase x, f v = 0 := by
          have hsplit := Finset.add_sum_erase S f (Finset.mem_coe.mp hxS)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
          hf_nonneg v (Finset.mem_of_mem_erase hv))).mp hsum_erase
      have hval : S.centerMass f id = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hf_sum]
        simp only [id_eq]
        rw [← Finset.add_sum_erase S (fun v => f v • v) (Finset.mem_coe.mp hxS)]
        have hz_sum : ∑ v ∈ S.erase x, f v • v = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hrest_zero v hv, zero_smul]
        rw [hz_sum, add_zero, hfx_eq, one_smul]
      exact hux hval
    have h1m_pos : 0 < 1 - f x := sub_pos.mpr hfx_lt
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => f v / (1 - f x)
    have hg_nonneg : ∀ v ∈ S.erase x, 0 ≤ g v := fun v hv =>
      div_nonneg (hf_nonneg v (Finset.mem_of_mem_erase hv)) (le_of_lt h1m_pos)
    have hg_sum : ∑ v ∈ S.erase x, g v = 1 := by
      have hsplit := Finset.add_sum_erase S f (Finset.mem_coe.mp hxS)
      have hnum : ∑ v ∈ S.erase x, f v = 1 - f x := by linarith
      rw [← Finset.sum_div, hnum, div_self (ne_of_gt h1m_pos)]
    let w : EuclideanSpace ℝ (Fin n) := (S.erase x).centerMass g id
    have hw_mem : w ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
      rw [← Finset.coe_erase, Finset.convexHull_eq]
      exact ⟨g, hg_nonneg, hg_sum, rfl⟩
    refine ⟨f x, w, hf_nonneg x (Finset.mem_coe.mp hxS), hfx_lt, hw_mem, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hf_sum]
    change ∑ v ∈ S, f v • v = f x • x + (1 - f x) • (S.erase x).centerMass g id
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum]
    simp only [id_eq]
    rw [← Finset.add_sum_erase S (fun v => f v • v) (Finset.mem_coe.mp hxS)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g, smul_smul]
    congr 1
    field_simp [ne_of_gt h1m_pos]
  have hyx : y ≠ x := hxy_ne
  have hzx : z ≠ x := by
    intro hzx
    rw [hzx] at hcomb
    have h1 : a • y = a • x := by
      have hsub : x = (a + b) • x := by rw [hab, one_smul]
      rw [add_smul] at hsub
      exact add_right_cancel (hcomb.trans hsub)
    exact hyx (smul_right_injective _ (ne_of_gt ha) h1)
  obtain ⟨ty, wy, hty0, hty1, hwy, rfl⟩ := hmem_sdiff y hy hyx
  obtain ⟨tz, wz, htz0, htz1, hwz, rfl⟩ := hmem_sdiff z hz hzx
  have h1m_pos : 0 < a * (1 - ty) + b * (1 - tz) := by nlinarith
  have hsum_coeff : a * ty + b * tz + (a * (1 - ty) + b * (1 - tz)) = 1 := by linarith
  have hcomb2 : (a * (1 - ty) + b * (1 - tz)) • x =
      (a * (1 - ty)) • wy + (b * (1 - tz)) • wz := by
    have h1 : (a * ty + b * tz) • x + ((a * (1 - ty)) • wy + (b * (1 - tz)) • wz) = x := by
      calc (a * ty + b * tz) • x + ((a * (1 - ty)) • wy + (b * (1 - tz)) • wz)
          = a • (ty • x + (1 - ty) • wy) + b • (tz • x + (1 - tz) • wz) := by
            simp only [smul_add, smul_smul, add_smul]
            abel
        _ = x := hcomb
    have h2 : (a * ty + b * tz) • x + (a * (1 - ty) + b * (1 - tz)) • x = x := by
      rw [← add_smul, hsum_coeff, one_smul]
    exact add_left_cancel (h2.trans h1.symm)
  have hx_in : x ∈ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
    let D := a * (1 - ty) + b * (1 - tz)
    have hD : 0 < D := h1m_pos
    have hconv := convex_convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})
    have hcy : 0 ≤ a * (1 - ty) / D := div_nonneg (by nlinarith) (le_of_lt hD)
    have hcz : 0 ≤ b * (1 - tz) / D := div_nonneg (by nlinarith) (le_of_lt hD)
    have hcsum : a * (1 - ty) / D + b * (1 - tz) / D = 1 := by
      rw [← add_div]
      exact div_self (ne_of_gt hD)
    have hmem := hconv hwy hwz hcy hcz hcsum
    have hxeq : (a * (1 - ty) / D) • wy + (b * (1 - tz) / D) • wz = x := by
      apply smul_right_injective (EuclideanSpace ℝ (Fin n)) (ne_of_gt hD)
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hD),
        mul_div_cancel₀ _ (ne_of_gt hD)]
      exact hcomb2.symm
    rwa [hxeq] at hmem
  exact hirr x (Finset.mem_coe.mp hxS) hx_in
private lemma exposed_simplex_face_of_affInd_and_sep {m k : ℕ}
    (S A : Finset (EuclideanSpace ℝ (Fin m)))
    (hAS : A ⊆ S) (hAcard : A.card = k + 1)
    (hAffInd : AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin m))))
    (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (c : ℝ)
    (hA_eq : ∀ v ∈ A, l v = c)
    (hS_lt : ∀ v ∈ S \ A, l v < c) :
    ∃ F : Set (EuclideanSpace ℝ (Fin m)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k + 1 := by
  classical
  let F : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m)))
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hAne
  have hFne : F.Nonempty := ⟨a₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr ha₀)⟩
  have hl_le : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m))), l x ≤ c := by
    intro x hx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    calc ∑ v ∈ S, l (w v • v)
        = ∑ v ∈ S, w v * l v := Finset.sum_congr rfl fun v _ => by simp
      _ ≤ ∑ v ∈ S, w v * c := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlv : l v ≤ c := by
            by_cases hvA : v ∈ A
            · exact le_of_eq (hA_eq v hvA)
            · exact le_of_lt (hS_lt v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩))
          exact mul_le_mul_of_nonneg_left hlv (hw0 v hv)
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hl_on_F : ∀ x ∈ F, l x = c := by
    intro x hx
    change x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m))) at hx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, _, hw1, rfl⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    calc ∑ v ∈ A, l (w v • v)
        = ∑ v ∈ A, w v * c := Finset.sum_congr rfl fun v hv => by simp [hA_eq v hv]
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hF_exp : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F := by
    intro _
    refine ⟨l, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxF
      refine ⟨convexHull_mono (Finset.coe_subset.mpr hAS) hxF, fun y hy => ?_⟩
      rw [hl_on_F x hxF]
      exact hl_le y hy
    · rintro ⟨hxP, hmax⟩
      have hlx_eq : l x = c := by
        have hge := hmax a₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hAS ha₀)))
        rw [hA_eq a₀ ha₀] at hge
        exact le_antisymm (hl_le x hxP) hge
      rw [Finset.convexHull_eq] at hxP
      obtain ⟨w, hw0, hw1, rfl⟩ := hxP
      have hzero_sdiff : ∀ v ∈ S \ A, w v = 0 := by
        intro v hv
        by_contra hne
        have hwv_pos : 0 < w v := lt_of_le_of_ne (hw0 v (Finset.mem_sdiff.mp hv).1) (Ne.symm hne)
        have hlt : ∑ u ∈ S, w u * l u < ∑ u ∈ S, w u * c := by
          refine Finset.sum_lt_sum ?_ ⟨v, (Finset.mem_sdiff.mp hv).1, ?_⟩
          · intro u hu
            have hlu : l u ≤ c := by
              by_cases huA : u ∈ A
              · exact le_of_eq (hA_eq u huA)
              · exact le_of_lt (hS_lt u (Finset.mem_sdiff.mpr ⟨hu, huA⟩))
            exact mul_le_mul_of_nonneg_left hlu (hw0 u hu)
          · exact mul_lt_mul_of_pos_left (hS_lt v hv) hwv_pos
        have hsum_eq : ∑ u ∈ S, w u * l u = c := by
          rw [← hlx_eq, Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
          exact Finset.sum_congr rfl fun u _ => by simp
        have hsum_c : ∑ u ∈ S, w u * c = c := by rw [← Finset.sum_mul, hw1, one_mul]
        linarith
      have hsumA : ∑ v ∈ A, w v = 1 := by
        rw [← hw1, ← Finset.sum_sdiff hAS]
        have h0 : ∑ v ∈ S \ A, w v = 0 := Finset.sum_eq_zero hzero_sdiff
        linarith
      change S.centerMass w id ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin m)))
      rw [Finset.convexHull_eq]
      refine ⟨w, fun v hv => hw0 v (hAS hv), hsumA, ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsumA, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [id_eq]
      rw [← Finset.sum_sdiff hAS]
      have h0 : ∑ v ∈ S \ A, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hzero_sdiff v hv, zero_smul]
      simp [h0]
  have hF_dim : dim F = k := by
    rw [dim_convexHull_eq]
    unfold dim
    have hrange : Set.range (fun v : A => (v : EuclideanSpace ℝ (Fin m))) =
        (A : Set (EuclideanSpace ℝ (Fin m))) := Subtype.range_coe
    rw [← hrange]
    exact AffineIndependent.finrank_vectorSpan hAffInd (by rw [Fintype.card_coe, hAcard])
  have hAirr : ∀ v ∈ A, v ∉ convexHull ℝ ((A : Set (EuclideanSpace ℝ (Fin m))) \ {v}) := by
    intro v hvA hv_conv
    rw [← Finset.coe_erase, Finset.convexHull_eq] at hv_conv
    obtain ⟨w, _, hw1, hcm⟩ := hv_conv
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    simp only [id_eq] at hcm
    let g : A → ℝ := fun u => if u.1 = v then -1 else w u.1
    have hg_sum : ∑ u : A, g u = 0 := by
      have h1 : ∑ u : A, g u = ∑ u ∈ A, (if u = v then (-1 : ℝ) else w u) :=
        Finset.sum_coe_sort A (fun u => if u = v then (-1 : ℝ) else w u)
      rw [h1, ← Finset.add_sum_erase A _ hvA]
      simp only [ite_true]
      have h2 : ∑ u ∈ A.erase v, (if u = v then (-1 : ℝ) else w u) = ∑ u ∈ A.erase v, w u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [h2, hw1]
      ring
    have hg_wsum : Finset.univ.weightedVSub (fun u : A => (u : EuclideanSpace ℝ (Fin m))) g = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) (w := g)
        (p := fun u : A => (u : EuclideanSpace ℝ (Fin m))) hg_sum]
      have h1 : ∑ u : A, g u • (u : EuclideanSpace ℝ (Fin m)) =
          ∑ u ∈ A, (if u = v then (-1 : ℝ) else w u) • u :=
        Finset.sum_coe_sort A (fun u => (if u = v then (-1 : ℝ) else w u) • u)
      rw [h1, ← Finset.add_sum_erase A _ hvA]
      simp only [ite_true, neg_smul, one_smul]
      have h2 : ∑ u ∈ A.erase v, (if u = v then (-1 : ℝ) else w u) • u =
          ∑ u ∈ A.erase v, w u • u :=
        Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [h2, hcm, neg_add_cancel]
    have hzero := hAffInd Finset.univ g hg_sum hg_wsum ⟨v, hvA⟩ (Finset.mem_univ _)
    simp [g] at hzero
  have hF_ext : (Set.extremePoints ℝ F).ncard = k + 1 := by
    rw [extremePoints_convexHull_eq_of_irr hAirr, Set.ncard_coe_finset, hAcard]
  exact ⟨F, hFne, hF_exp, hF_dim, hF_ext⟩


private lemma outside {n : ℕ} (E : Finset (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∉ affineSpan ℝ (E : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ),
      (∀ y ∈ E, l y = c) ∧ c < l x := by
  rcases E.eq_empty_or_nonempty with he|⟨z,hz⟩
  · exact ⟨0,-1,by simp [he],by simp⟩
  let S := affineSpan ℝ (E : Set (EuclideanSpace ℝ (Fin n)))
  have hz' : z ∈ S := mem_affineSpan ℝ hz
  have hv : x-z ∉ S.direction :=
    fun h => hx ((AffineSubspace.vsub_right_mem_direction_iff_mem hz' x).mp h)
  obtain ⟨f,hfx,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have flat (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E) : f y = f z := by
    rw [← sub_eq_zero, ← map_sub, ← Submodule.mem_bot ℝ, ← hf]
    exact ⟨y-z, AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) hz', rfl⟩
  let l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := f.toContinuousLinearMap
  rw [map_sub, sub_ne_zero] at hfx
  rcases lt_or_gt_of_ne hfx with h|h
  · exact ⟨-l,-f z,fun y hy => congrArg Neg.neg (flat y hy), neg_lt_neg h⟩
  · exact ⟨l,f z,flat,h⟩

private lemma basis_subset {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (hY : Y.Nonempty) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin n)), B ⊆ Y ∧
      AffineIndependent ℝ (fun v : B => (v : EuclideanSpace ℝ (Fin n))) ∧
      affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin n))) =
        affineSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin n))) ∧
      B.card = dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1 := by
  obtain ⟨T,hT,hspan,hi⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin n))
    (Y : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨B,rfl⟩ := (Y.finite_toSet.subset hT).exists_finset_coe
  refine ⟨B,hT,hi,hspan,?_⟩
  have hn : (B : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan, affineSpan_nonempty]
    exact hY
  let _ : Nonempty B := hn.to_subtype
  have hi' : AffineIndependent ℝ (fun v : B => (v : EuclideanSpace ℝ (Fin n))) := hi
  have hdim := hi'.finrank_vectorSpan_add_one
  have hf : Set.range (fun v : B => (v : EuclideanSpace ℝ (Fin n))) =
      (B : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp
  rw [hf, ← direction_affineSpan, hspan, direction_affineSpan] at hdim
  simpa only [dim, Fintype.card_coe] using hdim.symm


private lemma pivot {n : ℕ} (Y E Z : Finset (EuclideanSpace ℝ (Fin n)))
    (l w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c b : ℝ)
    (hZ : Z ⊆ Y) (hd : Disjoint Z E) (h0 : ∀ v ∈ Z, l v = c)
    (hneg : ∀ v ∈ Y \ Z, l v < c) (hz : ∀ v ∈ E ∪ Z, w v = b)
    (hp : ∃ v ∈ Y, b < w v) :
    ∃ (Z' : Finset (EuclideanSpace ℝ (Fin n)))
      (l' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c' : ℝ),
      Z ⊂ Z' ∧ Z' ⊆ Y ∧ Disjoint Z' E ∧ (∀ v ∈ Z', l' v = c') ∧
      ∀ v ∈ Y \ Z', l' v < c' := by
  classical
  let T := Y.filter fun v => b < w v
  have hT : T.Nonempty := by
    obtain ⟨x, hx, hxw⟩ := hp
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxw⟩⟩
  let q := fun v : EuclideanSpace ℝ (Fin n) => (c - l v) / (w v - b)
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T q hT
  obtain ⟨huY, huW⟩ := Finset.mem_filter.mp hu
  have hux : u ∉ Z := fun h => huW.ne' (hz u (Finset.mem_union_right _ h))
  have hul := hneg u (Finset.mem_sdiff.mpr ⟨huY, hux⟩)
  let t := q u
  have ht : 0 < t := div_pos (sub_pos.mpr hul) (sub_pos.mpr huW)
  let l' := l + t • w
  let c' := c + t * b
  have eval (v : EuclideanSpace ℝ (Fin n)) : l' v = l v + t * w v := by
    simp [l', smul_eq_mul]
  have zero (v) (hv : v ∈ Z) : l' v = c' := by
    rw [eval, h0 v hv, hz v (Finset.mem_union_right _ hv)]
  have hit : l' u = c' := by
    rw [eval]
    change l u + t * w u = c + t * b
    have e : t * (w u - b) = c - l u := div_mul_cancel₀ _ (sub_pos.mpr huW).ne'
    linarith
  have le (v) (hy : v ∈ Y) : l' v ≤ c' := by
    by_cases h : v ∈ Z
    · exact (zero v h).le
    have hv := hneg v (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    rw [eval]
    change l v + t * w v ≤ c + t * b
    rcases lt_or_ge b (w v) with hw | hw
    · have ee : t * (w v - b) ≤ c - l v :=
        (le_div_iff₀ (sub_pos.mpr hw)).mp (hmin v (Finset.mem_filter.mpr ⟨hy, hw⟩))
      linarith
    · exact add_le_add hv.le (mul_le_mul_of_nonneg_left hw ht.le)
  let Z' := Y.filter fun x => l' x = c'
  refine ⟨Z', l', c', ⟨?_, ?_⟩, Finset.filter_subset _ _, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨hZ hx, zero x hx⟩
  · intro h
    exact hux (h (Finset.mem_filter.mpr ⟨huY, hit⟩))
  · intro x hx he
    obtain ⟨hy, hh⟩ := Finset.mem_filter.mp hx
    have hnx : x ∉ Z := fun h => Finset.disjoint_left.mp hd h he
    have hlt := hneg x (Finset.mem_sdiff.mpr ⟨hy, hnx⟩)
    have ww := hz x (Finset.mem_union_left _ he)
    rw [eval, ww] at hh
    unfold c' at hh
    linarith
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨hy, hnot⟩ := Finset.mem_sdiff.mp hx
    exact lt_of_le_of_ne (le x hy) (fun heq => hnot (Finset.mem_filter.mpr ⟨hy, heq⟩))


/-- Maximize among exposed vertex sets avoiding E. A missing affine direction
allows a rotation which enlarges the maximizing set and keeps E strictly below it. -/
private lemma grow {n : ℕ} (Y E : Finset (EuclideanSpace ℝ (Fin n))) (he : E ⊆ Y) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (c : ℝ), Z ⊆ Y ∧ Disjoint Z E ∧ (∀ v ∈ Z, l v = c) ∧
        (∀ v ∈ Y \ Z, l v < c) ∧
        affineSpan ℝ ((E ∪ Z : Finset _) : Set (EuclideanSpace ℝ (Fin n))) =
          affineSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let T := Y.powerset.filter fun Z => Disjoint Z E ∧
    ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ),
      (∀ v ∈ Z, l v = c) ∧ ∀ v ∈ Y \ Z, l v < c
  have hT : T.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp, 0, 1, by simp, by simp⟩⟩
  obtain ⟨Z,hZ,hmax⟩ := Finset.exists_max_image T Finset.card hT
  obtain ⟨hsub,hd,l,c,h0,hlt⟩ := Finset.mem_filter.mp hZ
  have hs := Finset.mem_powerset.mp hsub
  refine ⟨Z,l,c,hs,hd,h0,hlt,le_antisymm ?_ ?_⟩
  · exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.union_subset he hs))
  apply affineSpan_le.mpr
  intro x hx
  by_contra hn
  obtain ⟨w,b,hb,hxw⟩ := outside (E ∪ Z) x hn
  obtain ⟨Z',l',c',hproper,hs',hd',h0',hlt'⟩ :=
    pivot Y E Z l w c b hs hd h0 hlt hb ⟨x,hx,hxw⟩
  have hz' : Z' ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hs',hd',l',c',h0',hlt'⟩
  exact (not_lt_of_ge (hmax _ hz')) (Finset.card_lt_card hproper)

/-- A vertex count for an arbitrary generating set, in the intrinsic dimension. -/
private lemma span_size {n : ℕ} (Y C : Finset (EuclideanSpace ℝ (Fin n)))
    (hpos : 1 ≤ dim (Y : Set (EuclideanSpace ℝ (Fin n))))
    (heq : affineSpan ℝ (C : Set (EuclideanSpace ℝ (Fin n))) =
      affineSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin n)))) :
    dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1 ≤ C.card := by
  have he : dim (convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin n)))) =
      dim (Y : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [dim_convexHull_eq, dim, ← direction_affineSpan, heq, direction_affineSpan]
    rfl
  rw [← he] at hpos ⊢
  exact card_ge_dim_add_one hpos

private lemma combine {n : ℕ} (S Y Z : Finset (EuclideanSpace ℝ (Fin n)))
    (l w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c b : ℝ)
    (hY : Y ⊆ S) (hZ : Z ⊆ Y) (h0 : ∀ v ∈ Y, l v = c)
    (hneg : ∀ v ∈ S \ Y, l v < c) (hz : ∀ v ∈ Z, w v = b)
    (hp : ∀ v ∈ Y \ Z, w v < b) :
    ∃ (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (a : ℝ),
      (∀ v ∈ Z, f v = a) ∧ ∀ v ∈ S \ Z, f v < a := by
  classical
  let slope (v : EuclideanSpace ℝ (Fin n)) := (w v - b) / (c - l v)
  obtain ⟨C,hC⟩ := ((S \ Y).finite_toSet.image slope).bddAbove
  refine ⟨(C+1) • l + w, (C+1)*c + b, ?_, ?_⟩
  · intro v hv
    change (C+1)*l v + w v = _
    rw [h0 v (hZ hv), hz v hv]
  · intro v hv
    change (C+1)*l v + w v < _
    rw [← Finset.sdiff_union_sdiff_cancel hY hZ, Finset.mem_union] at hv
    rcases hv with h | h
    · have hsl : slope v ≤ C := hC (Set.mem_image_of_mem slope h)
      have hlt : (w v - b) / (c - l v) < C+1 := lt_of_le_of_lt hsl (by linarith)
      have hx := (div_lt_iff₀ (sub_pos.mpr (hneg v h))).mp hlt
      linarith only [hx]
    · rw [h0 v (Finset.mem_sdiff.mp h).1]
      exact add_lt_add_right (hp v h) _

private lemma trim {n k : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (hY : AffineIndependent ℝ (fun v : Y => (v : EuclideanSpace ℝ (Fin n))))
    (hc : k+1 ≤ Y.card) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), Z ⊆ Y ∧ Z.card = k+1 ∧ (∀ v ∈ Z, w v = b) ∧ ∀ v ∈ Y \ Z, w v < b := by
  classical
  obtain ⟨Z,hZ,hcZ⟩ := Finset.exists_subset_card_eq hc
  have ex : ∀ x : Y, ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ),
      (∀ y ∈ Y.erase x.val, l y = c) ∧ c < l x.val := by
    intro x
    apply outside
    intro hx
    let I : Set Y := {v | v.val ≠ x.val}
    have hsub : (↑(Y.erase x.val) : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (fun v : Y => v.val) '' I := by
      intro y hy
      obtain ⟨hneq,hyY⟩ := Finset.mem_erase.mp hy
      exact ⟨⟨y,hyY⟩,hneq,rfl⟩
    exact ((hY.mem_affineSpan_iff x I).mp (affineSpan_mono ℝ hsub hx)) rfl
  choose l c hl using ex
  let I := Finset.univ.filter (fun x : Y => x.val ∉ Z)
  refine ⟨Z, -(∑ x ∈ I, l x), -(∑ x ∈ I, c x), hZ, hcZ, ?_, ?_⟩
  · intro v hv
    rw [_root_.neg_apply, _root_.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hne : v ≠ x.val := fun eq => (Finset.mem_filter.mp hx).2 (eq ▸ hv)
    exact (hl x).1 v (Finset.mem_erase.mpr ⟨hne,hZ hv⟩)
  · intro v hv
    obtain ⟨hvY,hvZ⟩ := Finset.mem_sdiff.mp hv
    rw [_root_.neg_apply, _root_.sum_apply, neg_lt_neg_iff]
    refine Finset.sum_lt_sum ?_ ⟨⟨v,hvY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvZ⟩,
      (hl ⟨v,hvY⟩).2⟩
    intro x _
    by_cases hne : v = x.val
    · rw [hne]
      exact (hl x).2.le
    · exact ((hl x).1 v (Finset.mem_erase.mpr ⟨hne,hvY⟩)).symm.le


-- The equality-vertex argument follows the criterion of @zxcipo753, via LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b5ae07eb5bb66a4419638b003257ef087f237a6/reductions/opg-cube-simplex-conjecture.R1.H2.R1.lean#L469-L544
private lemma hull_exposed_vertices {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F) :
    F = convexHull ℝ (F ∩ (S : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hc := hf.convex (convex_convexHull ℝ _)
  have hcompact := hf.isCompact (S.finite_toSet.isCompact_convexHull ℝ)
  have he : F.extremePoints ℝ ⊆ F ∩ (S : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.subset_inter extremePoints_subset
      (hf.isExtreme.extremePoints_subset_extremePoints.trans extremePoints_convexHull_subset)
  have hfin : (F ∩ (S : Set (EuclideanSpace ℝ (Fin n)))).Finite :=
    S.finite_toSet.subset Set.inter_subset_right
  have hsub := closure_minimal (convexHull_mono he) (hfin.isCompact_convexHull ℝ).isClosed
  rw [closure_convexHull_extremePoints hcompact hc] at hsub
  exact Set.Subset.antisymm hsub (convexHull_min Set.inter_subset_left hc)

private lemma lift_exposed {n : ℕ} (S Y : Finset (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ) (hY : Y ⊆ S)
    (h0 : ∀ v ∈ Y, l v = c) (hneg : ∀ v ∈ S \ Y, l v < c)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : F.Nonempty)
    (hf : IsExposed ℝ (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin n)))) F) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F := by
  classical
  let Z := Y.filter fun v => v ∈ F
  have hZ : Z ⊆ Y := Finset.filter_subset _ _
  have hzset : (Z : Set (EuclideanSpace ℝ (Fin n))) = F ∩ (Y : Set (EuclideanSpace ℝ (Fin n))) := by
    ext v
    simp [Z, and_comm]
  have heq : F = convexHull ℝ (Z : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hzset]
    exact hull_exposed_vertices Y hf
  obtain ⟨x,hx⟩ : (Z : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    convexHull_nonempty_iff.mp (heq ▸ hF)
  obtain ⟨w,hw⟩ := hf hF
  have imax (v) (hv : v ∈ Z) :
      v ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ y ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin n))), w y ≤ w v := by
    have h : v ∈ F := (Finset.mem_filter.mp hv).2
    rw [hw] at h
    exact h
  have hz : ∀ v ∈ Z, w v = w x := by
    intro v hv
    exact le_antisymm ((imax x hx).2 v (imax v hv).1) ((imax v hv).2 x (imax x hx).1)
  have hp : ∀ v ∈ Y \ Z, w v < w x := by
    intro v hv
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hv
    by_contra! hle
    refine hn (Finset.mem_filter.mpr ⟨hy, ?_⟩)
    rw [hw]
    exact ⟨subset_convexHull ℝ _ hy, fun y h => ((imax x hx).2 y h).trans hle⟩
  obtain ⟨f,a,hfa,hlt⟩ := combine S Y Z l w c (w x) hY hZ h0 hneg hz hp
  have upper : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {v | f v ≤ a} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear a)
    intro v hv
    by_cases hzv : v ∈ Z
    · exact (hfa v hzv).le
    · exact (hlt v (Finset.mem_sdiff.mpr ⟨hv,hzv⟩)).le
  let G := {v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) |
    ∀ y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))), f y ≤ f v}
  have hg : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G :=
    fun _ => ⟨f,rfl⟩
  have hgZ : G ∩ (S : Set (EuclideanSpace ℝ (Fin n))) = Z := by
    ext v
    constructor
    · rintro ⟨hv,hvS⟩
      by_contra hn
      have hle := hv.2 x (subset_convexHull ℝ _ (hY (hZ hx)))
      rw [hfa x hx] at hle
      exact (hlt v (Finset.mem_sdiff.mpr ⟨hvS,hn⟩)).not_ge hle
    · intro hv
      have hs := hY (hZ hv)
      refine ⟨⟨subset_convexHull ℝ _ hs, fun y hy => ?_⟩,hs⟩
      rw [hfa v hv]
      exact upper hy
  rw [heq, ← hgZ, ← hull_exposed_vertices S hg]
  exact hg



/-- A large affinely independent exposed vertex set can be cut down to
exactly k+1 vertices without losing exposure in the original hull. -/
private lemma forbidden {n k : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hf : ¬ ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k+1)
    (Y : Finset (EuclideanSpace ℝ (Fin n))) (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (c : ℝ) (hY : Y ⊆ S) (he : ∀ v ∈ Y, l v = c) (hlt : ∀ v ∈ S \ Y, l v < c)
    (hi : AffineIndependent ℝ (fun v : Y => (v : EuclideanSpace ℝ (Fin n)))) :
    Y.card ≤ k := by
  by_contra! h
  obtain ⟨Z,w,b,hz,hc,h0,hneg⟩ := trim (k := k) Y hi h
  obtain ⟨g,a,hg,ha⟩ := combine S Y Z l w c b hY hz he hlt h0 hneg
  exact hf (exposed_simplex_face_of_affInd_and_sep S Z (hz.trans hY) hc
    (AffineIndependent.mono hi (Finset.coe_subset.mpr hz)) g a hg ha)

private lemma irr_sub {n : ℕ} (S Y : Finset (EuclideanSpace ℝ (Fin n))) (hs : Y ⊆ S)
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) :
    ∀ x ∈ Y, x ∉ convexHull ℝ ((Y : Set (EuclideanSpace ℝ (Fin n))) \ {x}) := by
  intro x hx hc
  exact hirr x (hs hx) (convexHull_mono (Set.sdiff_subset_sdiff_left
    (Finset.coe_subset.mpr hs)) hc)

/-- A hereditary certificate of survival of rank after independent deletions.
For each independent B, only k of its points are needed to complete its
complement to a spanning set. The chosen points themselves form a maximizing set. -/
private lemma deletion {n k : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (hsmall : ∀ (Z : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), Z ⊆ Y → (∀ v ∈ Z, w v = b) → (∀ v ∈ Y \ Z, w v < b) →
      AffineIndependent ℝ (fun v : Z => (v : EuclideanSpace ℝ (Fin n))) → Z.card ≤ k)
    (B : Finset (EuclideanSpace ℝ (Fin n))) (_hB : B ⊆ Y)
    (hi : AffineIndependent ℝ (fun v : B => (v : EuclideanSpace ℝ (Fin n)))) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), Z ⊆ B ∧ Z.card ≤ k ∧ (∀ v ∈ Z, w v = b) ∧ (∀ v ∈ Y \ Z, w v < b) ∧
      affineSpan ℝ ((Y \ B ∪ Z : Finset _) : Set (EuclideanSpace ℝ (Fin n))) =
        affineSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨Z,w,b,hz,hd,h0,hlt,heq⟩ := grow Y (Y \ B) Finset.sdiff_subset
  have hs : Z ⊆ B := by
    intro v hv
    by_contra h
    exact Finset.disjoint_left.mp hd hv (Finset.mem_sdiff.mpr ⟨hz hv,h⟩)
  exact ⟨Z,w,b,hs,hsmall Z w b hz h0 hlt (AffineIndependent.mono hi
    (Finset.coe_subset.mpr hs)),h0,hlt,heq⟩

private lemma small_step (k p r N : ℕ) (hk : 3 ≤ k) (hp : 1 ≤ p)
    (hn : 1 ≤ N) (hr : r ≤ 16*k*p^2) :
    r^p ≤ (16*k*p)^(p*(p+3)/2) * N := by
  have hb : 1 ≤ 16*k := by omega
  have hq : 16*k ≤ (16*k)^2 := by
    simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 2)
  have he : 2*p ≤ p*(p+3)/2 := by
    have : 4*p ≤ p*(p+3) := by nlinarith
    omega
  calc
    r^p ≤ ((16*k*p)^2)^p := by
      apply Nat.pow_le_pow_left
      rw [mul_pow]
      exact hr.trans (Nat.mul_le_mul_right _ hq)
    _ = (16*k*p)^(2*p) := (pow_mul _ _ _).symm
    _ ≤ (16*k*p)^(p*(p+3)/2) := Nat.pow_le_pow_right (by positivity) he
    _ ≤ (16*k*p)^(p*(p+3)/2) * N := Nat.le_mul_of_pos_right _ hn

private lemma jump_step (k p r t N M : ℕ) (hk : 3 ≤ k)
    (ht : r ≤ 8*k*(p+1)*t) (hm : r*M ≤ 2*(p+1)^2*N)
    (ih : t^p ≤ (16*k*p)^(p*(p+3)/2)*M) :
    r^(p+1) ≤ (16*k*(p+1))^((p+1)*(p+1+3)/2)*N := by
  let B := 16*k*(p+1)
  let e := p*(p+3)/2
  have ha : r ≤ B*t :=
    ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 8*k ≤ 16*k)))
  have hi : t^p ≤ B^e*M :=
    ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left (16*k) (Nat.le_succ p)) _))
  have hq : 2*(p+1)^2 ≤ B^2 := by
    unfold B
    rw [mul_pow]
    apply Nat.mul_le_mul_right
    have h : 2 ≤ 16*k := by omega
    exact h.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 16*k) (by decide : 1 ≤ 2))
  have he : (p+1)*(p+1+3)/2 = p+e+2 := by
    have : (p+1)*(p+1+3) = p*(p+3)+2*p+4 := by ring
    rw [this]
    unfold e
    omega
  calc
    r^(p+1) = r^p*r := pow_succ _ _
    _ ≤ (B*t)^p*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    _ = B^p*t^p*r := by rw [mul_pow]
    _ ≤ B^p*(B^e*M)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
    _ = (B^p*B^e)*(r*M) := by ring
    _ ≤ (B^p*B^e)*(B^2*N) := Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_right _ hq))
    _ = B^((p+1)*(p+1+3)/2)*N := by rw [he, pow_add, pow_add, mul_assoc (B^p*B^e)]

private lemma facet_step (p r N M A : ℕ) (hp : 1 ≤ p) (hr : p < r)
    (hm : r*M + p*N ≤ r*N) (ih : (r-1)^p ≤ A*M) : r^p ≤ A*N := by
  have bern (q : ℕ) (hq : q ≤ p) : (r-q)*r^q ≤ r*(r-1)^q := by
    induction q with
    | zero => simp
    | succ q hyp =>
      have hstep : (r-(q+1))*r ≤ (r-q)*(r-1) := by
        have he : r - q = r - (q+1) + 1 := by omega
        rw [he]
        have hh : r = (r - 1) + 1 := (Nat.sub_add_cancel (hp.trans hr.le)).symm
        calc
          _ = (r-(q+1))*((r-1)+1) := congrArg ((r-(q+1))*·) hh
          _ ≤ _ := by nlinarith [show r-(q+1) ≤ r-1 by omega]
      calc
        (r-q.succ)*r^q.succ = (r-(q+1))*r*r^q := by rw [pow_succ]; ring
        _ ≤ (r-q)*(r-1)*r^q := Nat.mul_le_mul_right _ hstep
        _ = (r-q)*r^q*(r-1) := by ring
        _ ≤ r*(r-1)^q*(r-1) := Nat.mul_le_mul_right _ (hyp (by omega))
        _ = r*(r-1)^q.succ := by rw [pow_succ, mul_assoc]
  have hm' : r*M ≤ (r-p)*N := by
    rw [Nat.sub_mul]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r-p by omega)
  calc
    (r-p)*r^p ≤ r*(r-1)^p := bern p le_rfl
    _ ≤ r*(A*M) := Nat.mul_le_mul_left _ ih
    _ = A*(r*M) := by ring
    _ ≤ A*((r-p)*N) := Nat.mul_le_mul_left _ hm'
    _ = (r-p)*(A*N) := by ring


private lemma inherit_small {n k : ℕ} (Y Z : Finset (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (hsmall : ∀ (A : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), A ⊆ Y → (∀ v ∈ A, w v = b) → (∀ v ∈ Y \ A, w v < b) →
      AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin n))) → A.card ≤ k)
    (hz : Z ⊆ Y) (he : ∀ v ∈ Z, l v = c) (hlt : ∀ v ∈ Y \ Z, l v < c) :
    ∀ (A : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), A ⊆ Z → (∀ v ∈ A, w v = b) → (∀ v ∈ Z \ A, w v < b) →
      AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin n))) → A.card ≤ k := by
  intro A w b ha he' hlt' hi
  obtain ⟨f,a,hf,ha'⟩ := combine Y Z A l w c b hz ha he hlt he' hlt'
  exact hsmall A f a (ha.trans hz) hf ha' hi

private lemma power_bound (hd :
    ∀ (k p n : ℕ), 3 ≤ k → 1 ≤ p →
    ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), Y.Nonempty →
      (∀ x ∈ Y, x ∉ convexHull ℝ ((Y : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
      (∀ (A : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (b : ℝ), A ⊆ Y → (∀ v ∈ A, w v = b) → (∀ v ∈ Y \ A, w v < b) →
        AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin n))) → A.card ≤ k) →
      let r := dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1
      16*k*p^2 < r →
      ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (c : ℝ), Z.Nonempty ∧ Z ⊆ Y ∧ (∀ v ∈ Z, l v = c) ∧ (∀ v ∈ Y \ Z, l v < c) ∧
        let t := dim (Z : Set (EuclideanSpace ℝ (Fin n))) + 1
        (t = r-1 ∧ r*Z.card + p*Y.card ≤ r*Y.card) ∨
        (r ≤ 8*k*p*t ∧ r*Z.card ≤ 2*p^2*Y.card)) {k n : ℕ} (hk : 3 ≤ k) (p r : ℕ)
    (Y : Finset (EuclideanSpace ℝ (Fin n))) (hy : Y.Nonempty)
    (hirr : ∀ x ∈ Y, x ∉ convexHull ℝ ((Y : Set (EuclideanSpace ℝ (Fin n))) \ {x}))
    (hsmall : ∀ (A : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), A ⊆ Y → (∀ v ∈ A, w v = b) → (∀ v ∈ Y \ A, w v < b) →
      AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin n))) → A.card ≤ k)
    (hr : dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1 = r) :
    r^p ≤ (16*k*p)^(p*(p+3)/2) * Y.card := by
  induction p generalizing r Y with
  | zero => simpa using Finset.card_pos.mpr hy
  | succ p ih =>
    induction r using Nat.strong_induction_on generalizing Y with
    | h r inner =>
      by_cases h : r ≤ 16*k*(p+1)^2
      · exact small_step k (p+1) r _ hk (by omega) (Finset.card_pos.mpr hy) h
      have hpr : p+1 < r := lt_of_le_of_lt (by
        have hsq : p+1 ≤ (p+1)^2 := by nlinarith
        exact hsq.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*k))) (lt_of_not_ge h)
      have hdesc := hd k (p+1) n hk (by omega) Y hy hirr hsmall
      dsimp only at hdesc
      rw [hr] at hdesc
      obtain ⟨Z,l,c,hz,hsub,he,hlt,hcases⟩ := hdesc (lt_of_not_ge h)
      have iz := irr_sub Y Z hsub hirr
      have sz := inherit_small Y Z l c hsmall hsub he hlt
      rcases hcases with ⟨ht,hm⟩|⟨ht,hm⟩
      · exact facet_step _ r _ _ _ (by omega) hpr hm (inner (r-1) (by omega) Z hz iz sz ht)
      · exact jump_step k p r _ _ _ hk ht hm (ih _ Z hz iz sz rfl)


/- Informal argument for H1, included to make the outstanding formalization reproducible.

Write N for the number of vertices. Let s be the maximum number of vertices
omitted by a facet. If r*s ≥ p*N, that facet suffices. Otherwise select r
linearly independent affine facet slacks in the affine hull. They span since
a common homogeneous kernel vector would give a line in the polytope or a
point on all facets, contradicting boundedness in positive dimension.
Their evaluation columns x_v are nonnegative, an invertible change of
homogeneous coordinates. Some linear form equals one on all columns.

The supports B_v have total size ≤ r*s < p*N, so more than N/2 supports have
size ≤ 2p. For each such v choose a linear form q on its block B_v which
vanishes at x_v and is positive on every other column supported in the block.
This is possible by exposing v. Choose generically within that relatively
open set so the only projections with value zero are proportional to x_v.
Extend q to coefficients on the remaining coordinates with all coefficients
there ≥ ε > 0 and all column values nonnegative. A large constant works.
Choose ε small enough that any column with negative block value would
remain negative if all outside coefficients were ε.

Take an extreme feasible extension (minimize the sum of outside coefficients
and take an extreme point of the compact minimizing face). Write D_v for the
outside coordinates strictly above ε. Every negative block projection has
support meeting D_v. The tight columns restricted to D_v span that coordinate
space, since otherwise we could perturb in both directions. Together with
x_v they give a face of rank t_v ≥ 1 + |D_v|. All its vertices touch B_v,
so it has at most 2p*s vertices.

On the small supports draw v → w for distinct vertices whenever B_w meets
B_v or D_v. Any independent set exposes a simplex. Indeed the blocks are
disjoint. Use the respective q on each, with a large positive coefficient
elsewhere. Columns inside this union have nonnegative contributions on each
block, as they miss the corresponding D_v. A zero column value requires
every projection to lie on the corresponding ray. Thus the column is a
nonnegative combination of the selected ones, hence a convex combination
by the constant-one form. Extremality leaves exactly the selected columns.

Writing t = max t_v, each vertex with its out-neighbors numbers at most
(2p+t-1)*s. Every induced graph has average undirected degree below
2*(2p+t)*s. Greedily deleting a minimum degree vertex and its neighbors
takes at most k steps by the simplex condition. Thus N/2 < 2k*(2p+t)*s.
Using r*s < p*N and r > 16*k*p^2 gives r < 8*k*p*t. The face of rank t
above has at most 2p*s vertices, giving the second alternative.
-/


/-- The geometry still needed for polynomial bounds of arbitrarily high degree.
The first alternative descends one rank. The second can skip ranks at a much
larger saving in vertices. The rank of a nonempty polytope is dimension + 1. -/
def H1 : Prop :=
  ∀ (k p n : ℕ), 3 ≤ k → 1 ≤ p →
  ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), Y.Nonempty →
    (∀ x ∈ Y, x ∉ convexHull ℝ ((Y : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
    (∀ (A : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), A ⊆ Y → (∀ v ∈ A, w v = b) → (∀ v ∈ Y \ A, w v < b) →
      AffineIndependent ℝ (fun v : A => (v : EuclideanSpace ℝ (Fin n))) → A.card ≤ k) →
    let r := dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1
    16*k*p^2 < r →
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (c : ℝ), Z.Nonempty ∧ Z ⊆ Y ∧ (∀ v ∈ Z, l v = c) ∧ (∀ v ∈ Y \ Z, l v < c) ∧
      let t := dim (Z : Set (EuclideanSpace ℝ (Fin n))) + 1
      (t = r-1 ∧ r*Z.card + p*Y.card ≤ r*Y.card) ∨
      (r ≤ 8*k*p*t ∧ r*Z.card ≤ 2*p^2*Y.card)



/-- The simple-polytope case of De Loera, Fang, Guo, Lu and Zheng.
The neighbors of x are the vertices y for which {x,y} is exposed.
Source: https://arxiv.org/abs/2609.00397 -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ t : ℕ, ∀ (n : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin n))),
    Y.Nonempty →
    (∀ x ∈ Y, x ∉ convexHull ℝ ((Y : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
    t ≤ dim (Y : Set (EuclideanSpace ℝ (Fin n))) →
    (∀ x ∈ Y, {y | y ∈ Y ∧ x ≠ y ∧
      ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), l y = l x ∧
        ∀ z ∈ Y, z ≠ x → z ≠ y → l z < l x}.ncard =
      dim (Y : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ F : Set (EuclideanSpace ℝ (Fin n)),
      F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin n)))) F ∧
      dim F = k ∧
      ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

/-- The remaining structural question. Do the local spanning certificates
and vertex lower bounds force a simple face of any prescribed dimension
or larger? This formulation has no reference to the face poset of a cube. -/
def H3 : Prop :=
  ∀ k t : ℕ, 3 ≤ k → ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →
    d ≤ dim (S : Set (EuclideanSpace ℝ (Fin n))) →
    (∀ (Y : Finset (EuclideanSpace ℝ (Fin n))) (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (c : ℝ), Y.Nonempty → Y ⊆ S → (∀ v ∈ Y, l v = c) → (∀ v ∈ S \ Y, l v < c) →
      let r := dim (Y : Set (EuclideanSpace ℝ (Fin n))) + 1
      2*r ≤ Y.card + k ∧
      (∀ p : ℕ, r^p ≤ (16*k*p)^(p*(p+3)/2)*Y.card) ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin n)), B ⊆ Y →
        AffineIndependent ℝ (fun v : B => (v : EuclideanSpace ℝ (Fin n))) →
        ∃ (Z : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (b : ℝ), Z ⊆ B ∧ Z.card ≤ k ∧ (∀ v ∈ Z, w v = b) ∧ (∀ v ∈ Y \ Z, w v < b) ∧
          affineSpan ℝ ((Y \ B ∪ Z : Finset _) : Set (EuclideanSpace ℝ (Fin n))) =
            affineSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ (Y : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), Y.Nonempty ∧ Y ⊆ S ∧ (∀ v ∈ Y, w v = b) ∧ (∀ v ∈ S \ Y, w v < b) ∧
      t ≤ dim (Y : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ x ∈ Y, {y | y ∈ Y ∧ x ≠ y ∧
        ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), l y = l x ∧
          ∀ z ∈ Y, z ≠ x → z ≠ y → l z < l x}.ncard =
        dim (Y : Set (EuclideanSpace ℝ (Fin n)))

theorem main : H1 → H2 → H3 → OMA.R_opg_cube_simplex_conjecture_R1.H2 := by
  intro hd hsimple hextract k hk
  obtain ⟨t,ht⟩ := hsimple k hk
  obtain ⟨d,hdd⟩ := hextract k t hk
  refine ⟨d,?_⟩
  intro n S _ _ _ hirr _ hdim
  rw [dim_convexHull_eq] at hdim
  by_cases hf : ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
      dim F = k ∧ (Set.extremePoints ℝ F).ncard = k+1
  · obtain ⟨F,hn,he,hr,hc⟩ := hf
    exact ⟨F,hn,he,hr,Or.inl hc⟩
  have hs := forbidden S hf
  have ex := hdd n S hirr hdim
  suffices hex : ∃ (Y : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (b : ℝ), Y.Nonempty ∧ Y ⊆ S ∧ (∀ v ∈ Y, w v = b) ∧ (∀ v ∈ S \ Y, w v < b) ∧
      t ≤ dim (Y : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ x ∈ Y, {y | y ∈ Y ∧ x ≠ y ∧
        ∃ (l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), l y = l x ∧
          ∀ z ∈ Y, z ≠ x → z ≠ y → l z < l x}.ncard =
        dim (Y : Set (EuclideanSpace ℝ (Fin n))) by
    obtain ⟨Y,w,b,hne,hY,h0,hlt,hr,hsimpleY⟩ := hex
    obtain ⟨F,hn,hF,hkF,hshape⟩ := ht n Y hne (irr_sub S Y hY hirr) hr hsimpleY
    exact ⟨F,hn,lift_exposed S Y w b hY h0 hlt hn hF,hkF,hshape⟩
  apply ex
  intro Y l c hne hY h0 hlt
  have sm := inherit_small S Y l c hs hY h0 hlt
  have del := deletion Y sm
  refine ⟨?_,fun p => power_bound hd hk p _ Y hne (irr_sub S Y hY hirr) sm rfl,del⟩
  by_cases hpos : 1 ≤ dim (Y : Set (EuclideanSpace ℝ (Fin n)))
  · obtain ⟨B,hB,hi,_,hb⟩ := basis_subset Y hne
    obtain ⟨Z,_,_,_,hz,_,_,heq⟩ := del B hB hi
    have hsize := span_size Y (Y \ B ∪ Z) hpos heq
    have hu := Finset.card_union_le (Y \ B) Z
    have hsd := Finset.card_sdiff_add_card_eq_card hB
    omega
  · omega

end OMA.R_opg_cube_simplex_conjecture_R1_H2_R2


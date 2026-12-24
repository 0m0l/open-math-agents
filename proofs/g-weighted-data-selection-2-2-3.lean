import OMAStatements.S_g_weighted_data_selection_2_2_3

noncomputable section

namespace OMA.S_g_weighted_data_selection_2_2_3

open Finset


/- Elementary planar algebra. -/

def dp (u v : Vec) : ℝ := u.1 * v.1 + u.2 * v.2
def cross (u v : Vec) : ℝ := u.1 * v.2 - u.2 * v.1
def turn (v : Vec) : Vec := (-v.2, v.1)
def mp (U V : Mat) : ℝ := dp U.1 V.1 + dp U.2 V.2
def outer (v x : Vec) : Mat := (x.1 • v, x.2 • v)

@[local simp] lemma vs1 (r : ℝ) (v : Vec) : (r • v).1 = r * v.1 := rfl
@[local simp] lemma vs2 (r : ℝ) (v : Vec) : (r • v).2 = r * v.2 := rfl
@[local simp] lemma ms1 (r : ℝ) (W : Mat) : (r • W).1 = r • W.1 := rfl
@[local simp] lemma ms2 (r : ℝ) (W : Mat) : (r • W).2 = r • W.2 := rfl

lemma vext {u v : Vec} (h : u.1 = v.1) (k : u.2 = v.2) : u = v :=
  Prod.ext h k

lemma mext {U V : Mat} (h : U.1.1 = V.1.1) (k : U.1.2 = V.1.2)
    (l : U.2.1 = V.2.1) (m : U.2.2 = V.2.2) : U = V :=
  Prod.ext (Prod.ext h k) (Prod.ext l m)

lemma nv (v : Vec) : 0 ≤ sqV v := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma nm (W : Mat) : 0 ≤ sqM W := add_nonneg (nv _) (nv _)

@[local simp] lemma nv_zero : sqV 0 = 0 := by simp [sqV]
@[local simp] lemma nm_zero : sqM 0 = 0 := by simp [sqM]

lemma nv_eq {v : Vec} (h : sqV v = 0) : v = 0 := by
  unfold sqV at h
  apply vext
  · change v.1 = 0
    exact sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg v.1, sq_nonneg v.2])
  · change v.2 = 0
    exact sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg v.1, sq_nonneg v.2])

lemma nv_pos {v : Vec} (h : v ≠ 0) : 0 < sqV v :=
  lt_of_le_of_ne (nv v) (fun e => h (nv_eq e.symm))

lemma nv_scale (a : ℝ) (v : Vec) : sqV (a • v) = a ^ 2 * sqV v := by
  simp [sqV] <;> ring

lemma nm_scale (a : ℝ) (W : Mat) : sqM (a • W) = a ^ 2 * sqM W := by
  simp [sqM, nv_scale] <;> ring

lemma nv_sub (u v : Vec) : sqV (u - v) = sqV u + sqV v - 2 * dp u v := by
  simp [dp, sqV] <;> ring

lemma dp_comm (u v : Vec) : dp u v = dp v u := by unfold dp; ring

lemma dp_self (u : Vec) : dp u u = sqV u := by unfold dp sqV; ring

lemma dp_scale (a : ℝ) (u v : Vec) : dp (a • u) v = a * dp u v := by
  simp [dp] <;> ring

lemma dp_scale' (a : ℝ) (u v : Vec) : dp u (a • v) = a * dp u v := by
  simp [dp] <;> ring

lemma dp_sum {ι : Type*} (s : Finset ι) (f : ι → Vec) (v : Vec) :
    dp (∑ i ∈ s, f i) v = ∑ i ∈ s, dp (f i) v := by
  simp only [dp, Prod.fst_sum, Prod.snd_sum, sum_mul, sum_add_distrib]

lemma dp_sum' {ι : Type*} (s : Finset ι) (f : ι → Vec) (v : Vec) :
    dp v (∑ i ∈ s, f i) = ∑ i ∈ s, dp v (f i) := by
  simp only [dp, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_add_distrib]

lemma dp_weight {ι : Type*} (s : Finset ι) (p : ι → ℝ) (v : ι → Vec) (x : Vec) :
    dp (∑ i ∈ s, p i • v i) x = ∑ i ∈ s, p i * dp (v i) x := by
  rw [dp_sum]
  simp only [dp_scale]

lemma nm_outer (v x : Vec) : sqM (outer v x) = sqV v * sqV x := by
  simp [sqM, outer, nv_scale, sqV] <;> ring

lemma turn_sq (v : Vec) : sqV (turn v) = sqV v := by simp [sqV, turn] <;> ring

lemma turn_dp (u v : Vec) : dp (turn u) v = cross u v := by
  simp [turn, dp, cross] <;> ring

lemma cross_swap (u v : Vec) : cross u v = -cross v u := by unfold cross; ring

lemma cross_self (v : Vec) : cross v v = 0 := by unfold cross; ring

lemma cross_dp_sq (u v : Vec) : dp u v ^ 2 + cross u v ^ 2 = sqV u * sqV v := by
  unfold dp cross sqV
  ring

lemma predict_sum (U V : Mat) (x : Vec) :
    predict (U + V) x = predict U x + predict V x := by
  apply vext <;> simp [predict] <;> ring

lemma predict_sub (U V : Mat) (x : Vec) :
    predict (U - V) x = predict U x - predict V x := by
  apply vext <;> simp [predict] <;> ring

lemma predict_scale (a : ℝ) (V : Mat) (x : Vec) :
    predict (a • V) x = a • predict V x := by
  apply vext <;> simp [predict] <;> ring

lemma predict_scale' (a : ℝ) (V : Mat) (x : Vec) :
    predict V (a • x) = a • predict V x := by
  apply vext <;> simp [predict] <;> ring

lemma predict_outer (v u x : Vec) : predict (outer v u) x = dp u x • v := by
  apply vext <;> simp [predict, outer, dp] <;> ring

lemma predict_dp (W : Mat) (x y : Vec) :
    dp y (predict W x) = dp (x.1 • y) W.1 + dp (x.2 • y) W.2 := by
  simp [predict, dp] <;> ring

/- A support reduction preserving two real moments. -/

section Planar

variable {ι : Type*}

set_option maxHeartbeats 800000 in
lemma signed_perturbation (s : Finset ι) (v : ι → Vec) (hc : 3 < s.card) :
    ∃ d : ι → ℝ, (∑ i ∈ s, d i) = 0 ∧ (∑ i ∈ s, d i • v i) = 0 ∧
      0 ≤ (∑ i ∈ s, d i * sqV (v i)) ∧ ∃ i ∈ s, 0 < d i := by
  classical
  have h : ¬LinearIndepOn ℝ (fun i => ((1 : ℝ), v i)) (↑s : Set ι) := by
    intro hi
    have h' : LinearIndependent ℝ (fun i : ↥s => ((1 : ℝ), v i)) := hi
    have hle := h'.fintype_card_le_finrank
    have h3 : s.card ≤ 3 := by
      simpa [Module.finrank_prod, Vec] using hle
    exact (not_le_of_gt hc) h3
  obtain ⟨g, hg, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
  have hs : ∑ i ∈ s, g i = 0 := by
    have e := congrArg Prod.fst hg
    rw [Prod.fst_sum] at e
    change (∑ i ∈ s, g i * 1) = (0 : ℝ) at e
    simpa only [mul_one] using e
  have hv : ∑ i ∈ s, g i • v i = 0 := by
    have e := congrArg Prod.snd hg
    rw [Prod.snd_sum] at e
    exact e
  have pos_of_sum : ∀ d : ι → ℝ, (∑ i ∈ s, d i) = 0 → d j ≠ 0 →
      ∃ i ∈ s, 0 < d i := by
    intro d he hn
    by_contra! hnp
    have hneg : (∑ i ∈ s, d i) < 0 :=
      sum_neg' hnp ⟨j, hj, lt_of_le_of_ne (hnp j hj) hn⟩
    exact (ne_of_lt hneg) he
  by_cases hp : 0 ≤ ∑ i ∈ s, g i * sqV (v i)
  · exact ⟨g, hs, hv, hp, pos_of_sum g hs hne⟩
  · have hns : ∑ i ∈ s, -g i = 0 := by rw [sum_neg_distrib, hs, neg_zero]
    refine ⟨fun i => -g i, hns, ?_, ?_, pos_of_sum _ hns (neg_ne_zero.mpr hne)⟩
    · simp only [neg_smul, sum_neg_distrib, hv, neg_zero]
    · simp only [neg_mul, sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hp)


set_option maxHeartbeats 800000 in
lemma compress (s : Finset ι) (p : ι → ℝ) (v : ι → Vec) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∃ (t : Finset ι) (q : ι → ℝ), t ⊆ s ∧ t.card ≤ 3 ∧
      (∀ i ∈ t, 0 < q i) ∧ (∑ i ∈ t, q i) = ∑ i ∈ s, p i ∧
      (∑ i ∈ t, q i • v i) = ∑ i ∈ s, p i • v i ∧
      (∑ i ∈ t, q i * sqV (v i)) ≤ ∑ i ∈ s, p i * sqV (v i) := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    have drop : ∀ (q : ι → ℝ) (j : ι), j ∈ s → q j = 0 →
        (∀ i ∈ s, 0 ≤ q i) →
        (∑ i ∈ s, q i) = (∑ i ∈ s, p i) →
        (∑ i ∈ s, q i • v i) = (∑ i ∈ s, p i • v i) →
        (∑ i ∈ s, q i * sqV (v i)) ≤ (∑ i ∈ s, p i * sqV (v i)) →
        ∃ (t : Finset ι) (r : ι → ℝ), t ⊆ s ∧ t.card ≤ 3 ∧
          (∀ i ∈ t, 0 < r i) ∧ (∑ i ∈ t, r i) = ∑ i ∈ s, p i ∧
          (∑ i ∈ t, r i • v i) = ∑ i ∈ s, p i • v i ∧
          (∑ i ∈ t, r i * sqV (v i)) ≤ ∑ i ∈ s, p i * sqV (v i) := by
      intro q j hj hj0 hq hmass hmean hcost
      obtain ⟨t, r, ht, hcard, hr, h1, h2, h3⟩ :=
        ih (s.erase j) (erase_ssubset hj) q (fun i hi => hq i (mem_erase.mp hi).2)
      rw [sum_erase s hj0] at h1
      rw [sum_erase s (f := fun i => q i • v i) (by rw [hj0, zero_smul] : q j • v j = 0)] at h2
      rw [sum_erase s (f := fun i => q i * sqV (v i))
        (by rw [hj0, zero_mul] : q j * sqV (v j) = 0)] at h3
      exact ⟨t, r, ht.trans (erase_subset _ _), hcard, hr, h1.trans hmass,
        h2.trans hmean, h3.trans hcost⟩
    by_cases hpos : ∀ i ∈ s, 0 < p i
    · by_cases hc : s.card ≤ 3
      · exact ⟨s, p, Subset.rfl, hc, hpos, rfl, rfl, le_rfl⟩
      obtain ⟨d, hd, hdv, hdm, j, hj, hjp⟩ := signed_perturbation s v (lt_of_not_ge hc)
      let a := s.filter fun i => 0 < d i
      obtain ⟨k, hk, hmin⟩ := a.exists_min_image (fun i => p i / d i)
        ⟨j, mem_filter.mpr ⟨hj, hjp⟩⟩
      obtain ⟨hks, hkd⟩ := mem_filter.mp hk
      let r := p k / d k
      have hr : 0 < r := div_pos (hpos k hks) hkd
      refine drop (fun i => p i - r * d i) k hks ?_ ?_ ?_ ?_ ?_
      · exact sub_eq_zero.mpr (div_mul_cancel₀ (p k) hkd.ne').symm
      · intro i hi
        apply sub_nonneg.mpr
        by_cases hi' : 0 < d i
        · exact (le_div_iff₀ hi').mp (hmin i (mem_filter.mpr ⟨hi, hi'⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hi')).trans (hp i hi)
      · rw [sum_sub_distrib, ← mul_sum, hd, mul_zero, sub_zero]
      · simp only [sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum, hdv, smul_zero,
          sub_zero]
      · simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
        exact sub_le_self _ (mul_nonneg hr.le hdm)
    · push Not at hpos
      obtain ⟨j, hj, h⟩ := hpos
      exact drop p j hj (le_antisymm h (hp j hj)) hp rfl rfl le_rfl

/-- All one- and two-point means have squared norm at least d. -/
def pairFloor (s : Finset ι) (v : ι → Vec) (d : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    d * (a + b) ^ 2 ≤ sqV (a • v i + b • v j)

lemma small_mean (s : Finset ι) (p : ι → ℝ) (v : ι → Vec) (d : ℝ)
    (hc : s.card ≤ 2) (hp : ∀ i ∈ s, 0 ≤ p i) (hf : pairFloor s v d) :
    d * (∑ i ∈ s, p i) ^ 2 ≤ sqV (∑ i ∈ s, p i • v i) := by
  classical
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
  · rw [card_eq_zero.mp h]
    simp
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have hi : i ∈ ({i} : Finset ι) := mem_singleton_self _
    simpa using hf i hi i hi (p i) 0 (hp i hi) le_rfl
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have hi : i ∈ ({i, j} : Finset ι) := by simp
    have hj : j ∈ ({i, j} : Finset ι) := by simp
    simpa [hij] using hf i hi j hj (p i) (p j) (hp i hi) (hp j hj)

/- The unweighted sum in the deletion cross term is controlled by a
weighted Cauchy inequality. The pointwise certificate uses two squares. -/
set_option maxHeartbeats 800000 in
lemma deletion_cs (s : Finset ι) (p : ι → ℝ) (v : ι → Vec)
    (hc : s.card = 3) (hp : ∀ i ∈ s, 0 < p i)
    (a H N : ℝ) (m : Vec) (ha : a = ∑ i ∈ s, p i)
    (hh : H = ∑ i ∈ s, (p i)⁻¹) (hn : N = ∑ i ∈ s, p i * sqV (v i))
    (hm : m = ∑ i ∈ s, p i • v i) :
    0 ≤ (a * H - 9) * a * N + 16 * sqV m +
      8 * (a * (∑ i ∈ s, dp (v i) m) - 3 * sqV m) := by
  have hn0 : 0 ≤ N := by
    rw [hn]
    exact sum_nonneg (fun i hi => mul_nonneg (hp i hi).le (nv _))
  rcases hn0.eq_or_lt with h | h
  · have hsum : (∑ i ∈ s, p i * sqV (v i)) = 0 := hn.symm.trans h.symm
    have hz : ∀ i ∈ s, v i = 0 := by
      intro i hi
      have hi0 := (sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hp j hj).le (nv (v j)))).mp hsum i hi
      exact nv_eq ((mul_eq_zero.mp hi0).resolve_left (hp i hi).ne')
    have hm0 : m = 0 := hm.trans (sum_eq_zero fun i hi => by rw [hz i hi, smul_zero])
    rw [← h, hm0]
    simp [dp]
  have hpoint : ∀ i ∈ s, 0 ≤
      16 * sqV m * (p i * sqV (v i)) +
      8 * N * (a * dp (v i) m - 3 * (p i * dp (v i) m)) +
      N ^ 2 * (a ^ 2 * (p i)⁻¹ - 6 * a + 9 * p i) := by
    intro i hi
    apply le_of_mul_le_mul_left _ (hp i hi)
    have hi' : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i hi).ne'
    have hx := add_nonneg
      (sq_nonneg (4 * p i * dp (v i) m + (a - 3 * p i) * N))
      (sq_nonneg (4 * p i * cross (v i) m))
    linear_combination hx + 16 * (p i) ^ 2 * (cross_dp_sq (v i) m) -
      (N ^ 2 * a ^ 2) * hi'
  have hsum := sum_nonneg hpoint
  have hm' : (∑ i ∈ s, p i * dp (v i) m) = sqV m := by
    rw [← dp_weight, ← hm, dp_self]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc,
    ← hn, ← hh, ← ha, hm'] at hsum
  norm_num at hsum
  apply le_of_mul_le_mul_left _ h
  linear_combination hsum

/- Delete each of three observations once. The unnormalized weight of
deletion i is (a - p i)^2 / p i, where a is the total mass. -/
set_option maxHeartbeats 800000 in
lemma three_deletions (s : Finset ι) (p : ι → ℝ) (v : ι → Vec) (d : ℝ)
    (hc : s.card = 3) (hp : ∀ i ∈ s, 0 < p i) (hf : pairFloor s v d) :
    4 * d * (∑ i ∈ s, p i) ^ 2 ≤
      (∑ i ∈ s, p i) * (∑ i ∈ s, p i * sqV (v i)) +
      7 * sqV (∑ i ∈ s, p i • v i) := by
  classical
  let m := ∑ i ∈ s, p i • v i
  let a := ∑ i ∈ s, p i
  let H := ∑ i ∈ s, (p i)⁻¹
  have ha : 0 < a := sum_pos hp (card_pos.mp (by omega))
  have hH : 9 ≤ a * H := by
    have hnn : 0 ≤ ∑ i ∈ s, (a ^ 2 * (p i)⁻¹ - 6 * a + 9 * p i) := by
      apply sum_nonneg
      intro i hi
      rw [show a ^ 2 * (p i)⁻¹ - 6 * a + 9 * p i =
        (a - 3 * p i) ^ 2 / p i by
          have hn := (hp i hi).ne'
          field_simp
          <;> ring]
      exact div_nonneg (sq_nonneg _) (hp i hi).le
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hc, nsmul_eq_mul,
      ← mul_sum] at hnn
    change 0 ≤ a ^ 2 * H - (↑(3 : ℕ) : ℝ) * (6 * a) + 9 * a at hnn
    norm_num at hnn
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hnn]
  have hdel : ∀ i ∈ s,
      d * (a ^ 2 * (p i)⁻¹ - 2 * a + p i) ≤
      sqV m * (p i)⁻¹ - 2 * dp (v i) m + p i * sqV (v i) := by
    intro i hi
    have he : (s.erase i).card ≤ 2 := by rw [card_erase_of_mem hi, hc] <;> norm_num
    have hh := small_mean (s.erase i) p v d he
      (fun j hj => (hp j (mem_erase.mp hj).2).le)
      (fun j hj k hk => hf j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
    rw [sum_erase_eq_sub hi, sum_erase_eq_sub hi] at hh
    change d * (a - p i) ^ 2 ≤ sqV (m - p i • v i) at hh
    rw [nv_sub, nv_scale, dp_comm, dp_scale] at hh
    apply le_of_mul_le_mul_left _ (hp i hi)
    have hn := (hp i hi).ne'
    have hpi : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ hn
    linear_combination hh + (d * a ^ 2 - sqV m) * hpi
  have hsum := sum_le_sum hdel
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hc, nsmul_eq_mul,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hlow := deletion_cs s p v hc hp a H (∑ i ∈ s, p i * sqV (v i)) m rfl rfl rfl rfl
  have hmore := mul_nonneg (sub_nonneg.mpr hH) (nv m)
  change 4 * d * a ^ 2 ≤ a * (∑ i ∈ s, p i * sqV (v i)) + 7 * sqV m
  apply le_of_mul_le_mul_left _ (show 0 < a * H - 5 by linarith only [hH])
  change d * (a ^ 2 * H - (↑(3 : ℕ) : ℝ) * (2 * a) + a) ≤
    sqV m * H - 2 * (∑ i ∈ s, dp (v i) m) + ∑ i ∈ s, p i * sqV (v i) at hsum
  norm_num at hsum
  linear_combination 4 * a * hsum + hlow + 3 * hmore


lemma planar_bound (s : Finset ι) (p : ι → ℝ) (v : ι → Vec) (d : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : pairFloor s v d) :
    4 * d * (∑ i ∈ s, p i) ^ 2 ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * sqV (v i)) +
      7 * sqV (∑ i ∈ s, p i • v i) := by
  obtain ⟨t, q, ht, hc, hq, h1, h2, h3⟩ := compress s p v hp
  have hf' : pairFloor t v d := fun i hi j hj => hf i (ht hi) j (ht hj)
  rw [← h1, ← h2]
  have htq : ∀ i ∈ t, 0 ≤ q i := fun i hi => (hq i hi).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h3 (sum_nonneg htq)) (le_refl _))
  by_cases h : t.card = 3
  · exact three_deletions t q v d h hq hf'
  · have h' := small_mean t q v d (by omega) htq hf'
    have hnn := mul_nonneg (sum_nonneg htq)
      (sum_nonneg (s := t) (fun i hi => mul_nonneg (htq i hi) (nv (v i))))
    linarith only [h', hnn, nv (∑ i ∈ t, q i • v i)]

end Planar


/- Normalized frames and their two- and three-row minors. -/

section Frames

variable {ι : Type*} [Fintype ι]

def tight (x : ι → Vec) : Prop :=
  ∀ u v : Vec, (∑ i, dp u (x i) * dp v (x i)) = dp u v

def orth (x y : ι → Vec) : Prop :=
  ∀ u : Vec, (∑ i, dp u (x i) • y i) = 0

structure Frame (x y : ι → Vec) : Prop where
  ht : tight x
  ho : orth x y
  he : ∑ i, sqV (y i) = 1
  hz : ∀ i, x i = 0 → y i = 0

def rowA (W : Mat) : Vec := (W.1.1, W.2.1)
def rowB (W : Mat) : Vec := (W.1.2, W.2.2)

lemma tight_total {x : ι → Vec} (ht : tight x) : ∑ i, sqV (x i) = 2 := by
  have h1 := ht (1, 0) (1, 0)
  have h2 := ht (0, 1) (0, 1)
  simp [dp] at h1 h2
  simp only [sqV, pow_two, sum_add_distrib]
  linarith

lemma tight_pred {x : ι → Vec} (ht : tight x) (W : Mat) :
    (∑ i, sqV (predict W (x i))) = sqM W := by
  have e : ∀ u : Vec, sqV (predict W u) =
      dp (rowA W) u * dp (rowA W) u + dp (rowB W) u * dp (rowB W) u := by
    intro u
    simp [sqV, predict, dp, rowA, rowB] <;> ring
  simp only [e, sum_add_distrib, ht (rowA W) (rowA W), ht (rowB W) (rowB W)]
  unfold dp sqM sqV rowA rowB
  ring

lemma orth_pred {x y : ι → Vec} (ho : orth x y) (W : Mat) :
    (∑ i, dp (y i) (predict W (x i))) = 0 := by
  have h1 := ho (1, 0)
  have h2 := ho (0, 1)
  simp [dp] at h1 h2
  simp only [predict_dp, sum_add_distrib, ← dp_sum, h1, h2]
  simp [dp]

lemma tight_loss {x y : ι → Vec} (ht : tight x) (ho : orth x y) (W : Mat) :
    (∑ i, sqV (y i - predict W (x i))) = (∑ i, sqV (y i)) + sqM W := by
  simp only [nv_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    tight_pred ht, orth_pred ho, mul_zero, sub_zero]

def dij (x : ι → Vec) (i j : ι) : ℝ := cross (x i) (x j)
def Dij (x : ι → Vec) (i j : ι) : ℝ := dij x i j ^ 2
def Nij (x y : ι → Vec) (i j : ι) : Mat :=
  outer (y j) (turn (x i)) - outer (y i) (turn (x j))
def Zij (x y : ι → Vec) (i j : ι) : Mat := dij x i j • Nij x y i j
def Uij (x y : ι → Vec) (i j : ι) : ℝ := Dij x i j + sqM (Nij x y i j)
def bij (x y : ι → Vec) (i j : ι) : ℝ := (Uij x y i j)⁻¹
def tij (x y : ι → Vec) (i j : ι) : ℝ := Dij x i j * bij x y i j
def rijl (x y : ι → Vec) (i j l : ι) : Vec :=
  dij x i j • y l + dij x j l • y i + dij x l i • y j
def Rijl (x y : ι → Vec) (i j l : ι) : ℝ := sqV (rijl x y i j l)

def den3 (x : ι → Vec) (i j l : ι) (a b c : ℝ) : ℝ :=
  a * b * Dij x i j + a * c * Dij x i l + b * c * Dij x j l

def num3 (x y : ι → Vec) (i j l : ι) (a b c : ℝ) : Mat :=
  (a * b) • Zij x y i j + (a * c) • Zij x y i l + (b * c) • Zij x y j l

def Bad (x y : ι → Vec) : Prop :=
  ∀ (i j l : ι) (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < den3 x i j l a b c →
    (5 / 8 : ℝ) * den3 x i j l a b c ^ 2 < sqM (num3 x y i j l a b c)

variable (x y : ι → Vec) (i j l : ι)

lemma d_swap : dij x j i = -dij x i j := cross_swap _ _
lemma D_swap : Dij x j i = Dij x i j := by
  unfold Dij
  rw [d_swap x i j, neg_sq]
lemma D_nonneg : 0 ≤ Dij x i j := sq_nonneg _
lemma U_nonneg : 0 ≤ Uij x y i j := add_nonneg (D_nonneg _ _ _) (nm _)
lemma b_nonneg : 0 ≤ bij x y i j := inv_nonneg.mpr (U_nonneg _ _ _ _)
lemma t_nonneg : 0 ≤ tij x y i j := mul_nonneg (D_nonneg _ _ _) (b_nonneg _ _ _ _)
lemma R_nonneg : 0 ≤ Rijl x y i j l := nv _

lemma N_swap : Nij x y j i = -Nij x y i j := by
  unfold Nij
  rw [neg_sub]

lemma Z_swap : Zij x y j i = Zij x y i j := by
  unfold Zij
  rw [d_swap x i j, N_swap x y i j, neg_smul, smul_neg, neg_neg]

lemma U_swap : Uij x y j i = Uij x y i j := by
  unfold Uij
  rw [D_swap x i j, N_swap x y i j]
  simp [sqM, sqV]

lemma b_swap : bij x y j i = bij x y i j := congrArg Inv.inv (U_swap x y i j)

lemma t_swap : tij x y j i = tij x y i j := by
  unfold tij
  rw [D_swap x i j, b_swap x y i j]

lemma R_cycle : Rijl x y j l i = Rijl x y i j l := by
  unfold Rijl rijl
  congr 1
  abel

lemma R_swap : Rijl x y i l j = Rijl x y i j l := by
  have h : rijl x y i l j = -rijl x y i j l := by
    unfold rijl
    rw [d_swap x l i, d_swap x j l, d_swap x i j]
    simp only [neg_smul]
    abel
  unfold Rijl
  rw [h]
  simp [sqV]

lemma r_as_error : rijl x y i j l = dij x i j • y l - predict (Nij x y i j) (x l) := by
  unfold rijl Nij
  rw [predict_sub, predict_outer, predict_outer, turn_dp, turn_dp]
  unfold dij
  rw [cross_swap (x l) (x i), neg_smul]
  abel

lemma D_sum (ht : tight x) : ∑ j, Dij x i j = sqV (x i) := by
  have h := ht (turn (x i)) (turn (x i))
  rw [dp_self, turn_sq] at h
  simpa only [Dij, dij, pow_two, turn_dp] using h

lemma R_sum (hf : Frame x y) : ∑ l, Rijl x y i j l = Uij x y i j := by
  have ho : orth x (fun l => dij x i j • y l) := by
    intro v
    calc
      _ = ∑ l, dij x i j • dp v (x l) • y l := by
        apply sum_congr rfl
        intro l _
        exact smul_comm _ _ _
      _ = 0 := by rw [← Finset.smul_sum, hf.ho v, smul_zero]
  simp only [Rijl, r_as_error]
  rw [tight_loss hf.ht ho, Uij, Dij]
  simp only [nv_scale, ← mul_sum, hf.he, mul_one]

set_option maxHeartbeats 800000 in
lemma N_relation :
    dij x i j • Nij x y i l - dij x i l • Nij x y i j =
      outer (rijl x y i j l) (turn (x i)) := by
  apply mext <;> simp [Nij, outer, rijl, dij, cross, turn] <;> ring

lemma mp_comm (U V : Mat) : mp U V = mp V U := by
  unfold mp
  rw [dp_comm U.1 V.1, dp_comm U.2 V.2]

lemma mp_scale (a b : ℝ) (U V : Mat) :
    mp (a • U) (b • V) = a * b * mp U V := by
  simp [mp, dp_scale, dp_scale'] <;> ring

lemma nm_sub (U V : Mat) :
    sqM (U - V) = sqM U + sqM V - 2 * mp U V := by
  simp [sqM, mp, nv_sub] <;> ring

lemma Z_norm : sqM (Zij x y i j) = Dij x i j * (Uij x y i j - Dij x i j) := by
  rw [Zij, nm_scale, Uij, add_sub_cancel_left, Dij]

lemma Z_cross :
    2 * mp (Zij x y i j) (Zij x y i l) =
      Dij x i j * (Uij x y i l - Dij x i l) + Dij x i l * (Uij x y i j - Dij x i j) -
      sqV (x i) * Rijl x y i j l := by
  have h := congrArg sqM (N_relation x y i j l)
  rw [nm_sub, nm_scale, nm_scale, mp_scale, mp_comm, nm_outer, turn_sq] at h
  unfold Zij Uij Dij Rijl
  rw [mp_scale]
  linear_combination -h


def zbar (x y : ι → Vec) (i j : ι) : Mat := bij x y i j • Zij x y i j

lemma zbar_swap : zbar x y j i = zbar x y i j := by
  unfold zbar
  rw [b_swap x y i j, Z_swap x y i j]

lemma bU (h : 0 < Uij x y i j) : bij x y i j * Uij x y i j = 1 :=
  inv_mul_cancel₀ h.ne'

lemma b_rem (h : 0 < Uij x y i j) :
    bij x y i j * (Uij x y i j - Dij x i j) = 1 - tij x y i j := by
  rw [mul_sub, bU x y i j h, tij, mul_comm (Dij x i j)]

lemma zbar_norm (h : 0 < Uij x y i j) :
    sqM (zbar x y i j) = tij x y i j * (1 - tij x y i j) := by
  rw [zbar, nm_scale, Z_norm, ← b_rem x y i j h, tij]
  ring

lemma zbar_cross (h : 0 < Uij x y i j) (h' : 0 < Uij x y i l) :
    2 * mp (zbar x y i j) (zbar x y i l) =
      tij x y i j * (1 - tij x y i l) + tij x y i l * (1 - tij x y i j) -
        sqV (x i) * Rijl x y i j l * bij x y i j * bij x y i l := by
  rw [zbar, zbar, mp_scale, ← b_rem x y i l h', ← b_rem x y i j h]
  unfold tij
  linear_combination (bij x y i j * bij x y i l) * Z_cross x y i j l

lemma nm_three (U V W : Mat) :
    sqM (U + V + W) = sqM U + sqM V + sqM W +
      2 * mp U V + 2 * mp U W + 2 * mp V W := by
  simp [sqM, sqV, mp, dp] <;> ring

def localTerm (x y : ι → Vec) (i j l : ι) : ℝ :=
  Rijl x y i j l *
    (3 * tij x y i j - (13 / 8) * (tij x y i j ^ 2 + 2 * tij x y i j * tij x y i l)
      - sqV (x i) * Rijl x y i j l * bij x y i j * bij x y i l)

def cycTerm (x y : ι → Vec) (i j l : ι) : ℝ :=
  localTerm x y i j l + localTerm x y j l i + localTerm x y l i j

lemma u_of_r (hf : Frame x y) (hr : 0 < Rijl x y i j l) : 0 < Uij x y i j := by
  rw [← R_sum x y i j hf]
  exact sum_pos' (fun k _ => R_nonneg _ _ _ _ _) ⟨l, mem_univ _, hr⟩

lemma edge_sum_pos (hr : 0 < Rijl x y i j l)
    (hu : 0 < Uij x y i j) (hv : 0 < Uij x y i l) (hw : 0 < Uij x y j l) :
    0 < tij x y i j + tij x y i l + tij x y j l := by
  by_contra! hn
  have h₁ : tij x y i j = 0 := by
    linarith only [hn, t_nonneg x y i j, t_nonneg x y i l, t_nonneg x y j l]
  have h₂ : tij x y i l = 0 := by
    linarith only [hn, t_nonneg x y i j, t_nonneg x y i l, t_nonneg x y j l]
  have h₃ : tij x y j l = 0 := by
    linarith only [hn, t_nonneg x y i j, t_nonneg x y i l, t_nonneg x y j l]
  have aux : ∀ u v : ι, 0 < Uij x y u v → tij x y u v = 0 → dij x u v = 0 := by
    intro u v hp he
    have hd : dij x u v ^ 2 = 0 :=
      (mul_eq_zero.mp he).resolve_right (inv_pos.mpr hp).ne'
    exact sq_eq_zero_iff.mp hd
  have e₁ := aux i j hu h₁
  have e₂ := aux i l hv h₂
  have e₃ := aux j l hw h₃
  simp [Rijl, rijl, e₁, e₂, e₃, d_swap x i l] at hr

/- The cyclic sum counts each mixed inner product once. It is the
excess of the weighted fit multiplied by R and the squared denominator. -/
set_option maxHeartbeats 1000000 in
lemma cycle_formula (hu : 0 < Uij x y i j) (hv : 0 < Uij x y i l)
    (hw : 0 < Uij x y j l) :
    cycTerm x y i j l = Rijl x y i j l *
      (sqM (zbar x y i j + zbar x y i l + zbar x y j l) -
        5 / 8 * (tij x y i j + tij x y i l + tij x y j l) ^ 2) := by
  have hu' : 0 < Uij x y j i := by rw [U_swap x y i j]; exact hu
  have hv' : 0 < Uij x y l i := by rw [U_swap x y i l]; exact hv
  have hw' : 0 < Uij x y l j := by rw [U_swap x y j l]; exact hw
  have c₁ := zbar_cross x y i j l hu hv
  have c₂ := zbar_cross x y j i l hu' hw
  have c₃ := zbar_cross x y l i j hv' hw'
  have r₂ : Rijl x y j i l = Rijl x y i j l := by
    rw [R_swap x y j l i, R_cycle x y i j l]
  have r₃ : Rijl x y l i j = Rijl x y i j l := by
    rw [R_cycle x y j l i, R_cycle x y i j l]
  rw [zbar_swap x y i j, t_swap x y i j, b_swap x y i j, r₂] at c₂
  rw [zbar_swap x y i l, zbar_swap x y j l, t_swap x y i l, t_swap x y j l,
    b_swap x y i l, b_swap x y j l, r₃] at c₃
  rw [nm_three, zbar_norm x y i j hu, zbar_norm x y i l hv, zbar_norm x y j l hw,
    c₁, c₂, c₃]
  unfold cycTerm localTerm
  rw [r₃, R_cycle x y i j l, t_swap x y i j, t_swap x y i l, t_swap x y j l,
    b_swap x y i j, b_swap x y i l, b_swap x y j l]
  ring

/- Choose the mass of a vertex to be U on the opposite edge. The common
factor P in the normal equations is the product of the three U values. -/
set_option maxHeartbeats 800000 in
lemma triple_pos (hf : Frame x y) (hb : Bad x y) (hr : 0 < Rijl x y i j l) :
    0 < cycTerm x y i j l := by
  have hu := u_of_r x y i j l hf hr
  have hv := u_of_r x y i l j hf (by rw [R_swap x y i j l]; exact hr)
  have hw := u_of_r x y j l i hf (by rw [R_cycle x y i j l]; exact hr)
  have hs := edge_sum_pos x y i j l hr hu hv hw
  let P := Uij x y i j * Uij x y i l * Uij x y j l
  have hp : 0 < P := mul_pos (mul_pos hu hv) hw
  have p₁ : Uij x y j l * Uij x y i l = P * bij x y i j := by
    dsimp [P, bij]
    field_simp
    <;> ring
  have p₂ : Uij x y j l * Uij x y i j = P * bij x y i l := by
    dsimp [P, bij]
    field_simp
    <;> ring
  have p₃ : Uij x y i l * Uij x y i j = P * bij x y j l := by
    dsimp [P, bij]
    field_simp
    <;> ring
  have hd : den3 x i j l (Uij x y j l) (Uij x y i l) (Uij x y i j) =
      P * (tij x y i j + tij x y i l + tij x y j l) := by
    rw [den3, p₁, p₂, p₃]
    unfold tij
    ring
  have hn : num3 x y i j l (Uij x y j l) (Uij x y i l) (Uij x y i j) =
      P • (zbar x y i j + zbar x y i l + zbar x y j l) := by
    rw [num3, p₁, p₂, p₃]
    simp only [mul_smul, smul_add, zbar]
  have h := hb i j l _ _ _ hw.le hv.le hu.le (by rw [hd]; exact mul_pos hp hs)
  rw [hn, hd, nm_scale, mul_pow] at h
  rw [cycle_formula x y i j l hu hv hw]
  apply mul_pos hr
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ (sq_nonneg P)
  linear_combination h

lemma triple_nonneg (hf : Frame x y) (hb : Bad x y) : 0 ≤ cycTerm x y i j l := by
  rcases (R_nonneg x y i j l).eq_or_lt with h | h
  · have e₂ := (R_cycle x y i j l).trans h.symm
    have e₃ := (R_cycle x y j l i).trans e₂
    simp [cycTerm, localTerm, e₂, e₃, ← h]
  · exact (triple_pos x y i j l hf hb h).le

lemma cycle_sum (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ l, f j l i) = ∑ i, ∑ j, ∑ l, f i j l := by
  calc
    _ = ∑ j, ∑ i, ∑ l, f j l i := sum_comm
    _ = ∑ j, ∑ l, ∑ i, f j l i := by
      apply sum_congr rfl
      intro j _
      exact sum_comm

lemma exists_pos_minor (hf : Frame x y) : ∃ i j l, 0 < Rijl x y i j l := by
  by_contra! hn
  have hu : ∀ i j, Uij x y i j ≤ 0 := by
    intro i j
    rw [← R_sum x y i j hf]
    exact sum_nonpos fun l _ => hn i j l
  have hd : ∀ i j, Dij x i j ≤ 0 := by
    intro i j
    have h := hu i j
    unfold Uij at h
    linarith only [h, nm (Nij x y i j)]
  have htotal : (∑ i, sqV (x i)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [← D_sum x i hf.ht]
    exact sum_nonpos fun j _ => hd i j
  rw [tight_total hf.ht] at htotal
  norm_num at htotal

lemma local_sum_pos (hf : Frame x y) (hb : Bad x y) :
    0 < ∑ i, ∑ j, ∑ l, localTerm x y i j l := by
  obtain ⟨a, b, c, h⟩ := exists_pos_minor x y hf
  have hnn := fun i j l => triple_nonneg x y i j l hf hb
  have ht : 0 < ∑ i, ∑ j, ∑ l, cycTerm x y i j l := by
    refine sum_pos' (fun i _ => sum_nonneg (fun j _ =>
      sum_nonneg (fun l _ => hnn i j l))) ⟨a, mem_univ _, ?_⟩
    refine sum_pos' (fun j _ => sum_nonneg (fun l _ => hnn a j l)) ⟨b, mem_univ _, ?_⟩
    exact sum_pos' (fun l _ => hnn a b l) ⟨c, mem_univ _, triple_pos x y a b c hf hb h⟩
  have h₂ := cycle_sum (localTerm x y)
  have h₃ := cycle_sum (fun i j l => localTerm x y j l i)
  simp only [cycTerm, sum_add_distrib] at ht
  linarith only [ht, h₂, h₃]

end Frames


/- A limiting two-neighbor selection. The quadratic leading coefficient
gives the weak inequality even when the limiting fit is not attained. -/

lemma leading_nonneg (a b c : ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 < a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra! ha
  let t := 1 + (|b| + |c| + 1) / (-a)
  have hn : 0 < -a := neg_pos.mpr ha
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have he : (-a) * t = -a + (|b| + |c| + 1) := by
    dsimp [t]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne']
  have h₁ : 0 < a * t ^ 2 + b * t + c := h t ht'
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self b) ht'.le
  have h₃ : c ≤ |c| * t :=
    (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg _) ht)
  have h₄ := mul_pos hn ht'
  nlinarith only [h₁, h₂, h₃, h₄, ht', congrArg (fun w : ℝ => w * t) he]

lemma nm_affine (P Q : Mat) (t : ℝ) :
    sqM (t • P + Q) = t ^ 2 * sqM P + 2 * t * mp P Q + sqM Q := by
  simp [sqM, sqV, mp, dp] <;> ring

set_option maxHeartbeats 800000 in
lemma weak_star {ι : Type*} [Fintype ι] {x y : ι → Vec} (hb : Bad x y) (i j l : ι)
    (b c : ℝ) (hb' : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < b * Dij x i j + c * Dij x i l) :
    5 / 8 * (b * Dij x i j + c * Dij x i l) ^ 2 ≤
      sqM (b • Zij x y i j + c • Zij x y i l) := by
  let A := b * Dij x i j + c * Dij x i l
  let B := b * c * Dij x j l
  let P := b • Zij x y i j + c • Zij x y i l
  let Q := (b * c) • Zij x y j l
  change 5 / 8 * A ^ 2 ≤ sqM P
  apply sub_nonneg.mp
  apply leading_nonneg _ (2 * mp P Q - 5 / 4 * A * B) (sqM Q - 5 / 8 * B ^ 2)
  intro t ht
  have hden : den3 x i j l t b c = t * A + B := by unfold den3 A B; ring
  have hnum : num3 x y i j l t b c = t • P + Q := by
    simp only [num3, P, Q, mul_smul, smul_add]
  have hpos : 0 < den3 x i j l t b c := by
    rw [hden]
    exact add_pos_of_pos_of_nonneg (mul_pos ht hd)
      (mul_nonneg (mul_nonneg hb' hc) (D_nonneg x j l))
  have h := hb i j l t b c ht.le hb' hc hpos
  rw [hden, hnum, nm_affine] at h
  linear_combination h

def rotMap (u v w : Vec) : Mat := outer v u + outer w (turn u)

lemma rot_norm (u v w : Vec) : sqM (rotMap u v w) = sqV u * (sqV v + sqV w) := by
  simp [rotMap, sqM, outer, turn, sqV] <;> ring

lemma rot_pred (u v w x : Vec) :
    predict (rotMap u v w) x = dp u x • v + cross u x • w := by
  rw [rotMap, predict_sum, predict_outer, predict_outer, turn_dp]

lemma rot_mix (u v w z : Vec) (p q : ℝ) :
    p • rotMap u v w + q • rotMap u v z =
    rotMap u ((p + q) • v) (p • w + q • z) := by
  apply mext <;> simp [rotMap, outer, turn] <;> ring

section Anchor

variable {ι : Type*} [Fintype ι] (x y : ι → Vec) (i : ι) (r : ℝ) (u v : Vec)

def side (x : ι → Vec) (u : Vec) (j : ι) : ℝ := cross u (x j)

def resid (x y : ι → Vec) (u v : Vec) (j : ι) : Vec := y j - dp u (x j) • v

def leaf (s : ι → ℝ) (z : ι → Vec) (j : ι) : Vec := (s j)⁻¹ • z j

def fee (L s : ℝ) (z : Vec) : ℝ := L * s ^ 2 + sqV z

def wedge (a b : ℝ) (z w : Vec) : ℝ := sqV (a • w - b • z)

lemma side_d (hx : x i = r • u) (j : ι) :
    dij x i j = r * side x u j := by
  simp [dij, hx, cross, side] <;> ring

lemma side_D (hx : x i = r • u) (j : ι) :
    Dij x i j = r ^ 2 * side x u j ^ 2 := by
  rw [Dij, side_d x i r u hx j, mul_pow]

set_option maxHeartbeats 800000 in
lemma side_N (hx : x i = r • u) (hy : y i = r • v) (hu : sqV u = 1) (j : ι) :
    Nij x y i j = r • rotMap u (side x u j • v) (resid x y u v j) := by
  have he : turn (x j) = dp u (x j) • turn u - side x u j • u := by
    have h : sqV u • turn (x j) = dp u (x j) • turn u - side x u j • u := by
      apply vext <;> simp [sqV, turn, dp, side, cross] <;> ring
    simpa only [hu, one_smul] using h
  rw [Nij, hy, hx, he]
  apply mext <;> simp [rotMap, outer, resid, turn] <;> ring

lemma side_U (hx : x i = r • u) (hy : y i = r • v) (hu : sqV u = 1) (j : ι) :
    Uij x y i j = r ^ 2 * fee (1 + sqV v) (side x u j) (resid x y u v j) := by
  rw [Uij, side_D x i r u hx, side_N x y i r u v hx hy hu, nm_scale, rot_norm,
    hu, nv_scale, fee]
  ring

lemma side_R (hx : x i = r • u) (hy : y i = r • v) (hu : sqV u = 1) (j l : ι) :
    Rijl x y i j l = r ^ 2 * wedge (side x u j) (side x u l)
      (resid x y u v j) (resid x y u v l) := by
  have h : rijl x y i j l =
      r • (side x u j • resid x y u v l - side x u l • resid x y u v j) := by
    rw [r_as_error, side_d x i r u hx, side_N x y i r u v hx hy hu, predict_scale, rot_pred]
    apply vext <;> simp [resid, side] <;> ring
  rw [Rijl, h, nv_scale, wedge]

set_option maxHeartbeats 800000 in
lemma side_Z (hx : x i = r • u) (hy : y i = r • v) (hu : sqV u = 1)
    (j : ι) (hj : side x u j ≠ 0) :
    Zij x y i j = Dij x i j • rotMap u v (leaf (side x u) (resid x y u v) j) := by
  have he : resid x y u v j = side x u j • leaf (side x u) (resid x y u v) j := by
    rw [leaf, smul_smul, mul_inv_cancel₀ hj, one_smul]
  rw [Zij, side_d x i r u hx, side_N x y i r u v hx hy hu, side_D x i r u hx, he]
  apply mext <;> simp [rotMap, outer] <;> ring

set_option maxHeartbeats 800000 in
lemma anchor_floor (hb : Bad x y) (hx : x i = r • u) (hy : y i = r • v)
    (hu : sqV u = 1) (hr : 0 < r) (s : Finset ι) (hs : ∀ j ∈ s, side x u j ≠ 0) :
    pairFloor s (leaf (side x u) (resid x y u v)) (5 / 8 - sqV v) := by
  intro j hj l hl a b ha hb'
  have hd : ∀ k ∈ s, 0 < Dij x i k := by
    intro k hk
    rw [side_D x i r u hx]
    exact mul_pos (pow_pos hr 2) (sq_pos_of_ne_zero (hs k hk))
  rcases (add_nonneg ha hb').eq_or_lt with he | he
  · rw [← he, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact nv _
  let A := a / Dij x i j
  let B := b / Dij x i l
  have hA : A * Dij x i j = a := div_mul_cancel₀ _ (hd j hj).ne'
  have hB : B * Dij x i l = b := div_mul_cancel₀ _ (hd l hl).ne'
  have h := weak_star hb i j l A B (div_nonneg ha (hd j hj).le) (div_nonneg hb' (hd l hl).le)
    (by rw [hA, hB]; exact he)
  rw [hA, hB, side_Z x y i r u v hx hy hu j (hs j hj),
    side_Z x y i r u v hx hy hu l (hs l hl), smul_smul, smul_smul, hA, hB,
    rot_mix, rot_norm, hu, nv_scale] at h
  linear_combination h

end Anchor


/- Reweighting a star. All formulas below also hold at s = 0. -/

section StarMoments

variable {ι : Type*} [Fintype ι]

def tau (L a : ℝ) (z : Vec) : ℝ := a ^ 2 * (fee L a z)⁻¹
def mass (L a : ℝ) (z : Vec) : ℝ := a ^ 2 * tau L a z
def momentB (L a : ℝ) (z : Vec) : ℝ := tau L a z * sqV z
def momentC (L a : ℝ) (z : Vec) : ℝ := sqV z ^ 2 * (fee L a z)⁻¹
def vecC (L a : ℝ) (z : Vec) : Vec := (a * tau L a z) • z
def vecE (L a : ℝ) (z : Vec) : Vec := (a * sqV z * (fee L a z)⁻¹) • z
def mDiff (L a : ℝ) (z : Vec) : ℝ := tau L a z * (z.1 ^ 2 - z.2 ^ 2)
def mOff (L a : ℝ) (z : Vec) : ℝ := tau L a z * (2 * z.1 * z.2)

lemma fee_nn {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (z : Vec) : 0 ≤ fee L a z :=
  add_nonneg (mul_nonneg hL (sq_nonneg _)) (nv _)

lemma tau_nn {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (z : Vec) : 0 ≤ tau L a z :=
  mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (fee_nn hL _ _))

lemma fee_zero {L a : ℝ} {z : Vec} (hL : 0 < L) (he : fee L a z = 0) :
    a = 0 ∧ z = 0 := by
  have h1 := mul_nonneg hL.le (sq_nonneg a)
  unfold fee at he
  have h2 := nv z
  have hv : sqV z = 0 := by linarith
  rw [hv, add_zero] at he
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hL.ne'), nv_eq hv⟩

lemma moment_relations {L : ℝ} (hL : 0 < L) (a : ℝ) (z : Vec) :
    L * mass L a z + momentB L a z = a ^ 2 ∧
    L * momentB L a z + momentC L a z = sqV z ∧
    L • vecC L a z + vecE L a z = a • z := by
  by_cases h : fee L a z = 0
  · obtain ⟨rfl, rfl⟩ := fee_zero hL h
    simp [mass, momentB, momentC, vecC, vecE]
  have he : (L * a ^ 2 + sqV z) * (fee L a z)⁻¹ = 1 := mul_inv_cancel₀ h
  refine ⟨?_, ?_, ?_⟩
  · unfold mass momentB tau
    linear_combination a ^ 2 * he
  · unfold momentB momentC tau
    linear_combination sqV z * he
  · unfold vecC vecE tau
    rw [smul_smul, ← add_smul]
    congr 1
    linear_combination a * he

set_option maxHeartbeats 800000 in
lemma planar_reweight (s : ι → ℝ) (z : ι → Vec) (d : ℝ)
    (hf : pairFloor (univ.filter (fun j => s j ≠ 0)) (leaf s z) d)
    (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) :
    4 * d * (∑ j, s j ^ 2 * p j) ^ 2 ≤
      (∑ j, s j ^ 2 * p j) * (∑ j, p j * sqV (z j)) +
        7 * sqV (∑ j, (s j * p j) • z j) := by
  classical
  let T := univ.filter fun j => s j ≠ 0
  have hn : ∀ j ∈ T, s j ≠ 0 := fun j hj => (mem_filter.mp hj).2
  have hout : ∀ j, j ∉ T → s j = 0 := by
    intro j hj
    by_contra h
    exact hj (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h₁ : (∑ j ∈ T, s j ^ 2 * p j) = ∑ j, s j ^ 2 * p j :=
    sum_subset (subset_univ _) (fun j _ hj => by simp [hout j hj])
  have h₂ : (∑ j ∈ T, (s j ^ 2 * p j) • leaf s z j) = ∑ j, (s j * p j) • z j := by
    calc
      _ = ∑ j ∈ T, (s j * p j) • z j := by
        apply sum_congr rfl
        intro j hj
        rw [leaf, smul_smul]
        have h := hn j hj
        congr 1
        field_simp
        <;> ring
      _ = _ := sum_subset (subset_univ _) (fun j _ hj => by simp [hout j hj])
  have h₃ : (∑ j ∈ T, (s j ^ 2 * p j) * sqV (leaf s z j)) ≤ ∑ j, p j * sqV (z j) := by
    calc
      _ = ∑ j ∈ T, p j * sqV (z j) := by
        apply sum_congr rfl
        intro j hj
        rw [leaf, nv_scale]
        have h := hn j hj
        field_simp
        <;> ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (hp j) (nv _))
  have h := planar_bound T (fun j => s j ^ 2 * p j) (leaf s z) d
    (fun j _ => mul_nonneg (sq_nonneg _) (hp j)) hf
  rw [h₁, h₂] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h₃
    (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j))) le_rfl)

lemma moment_sum {L : ℝ} (hL : 0 < L) (s : ι → ℝ) (z : ι → Vec)
    (hs : ∑ j, s j ^ 2 = 1) (hz : ∑ j, sqV (z j) = L) (hv : ∑ j, s j • z j = 0) :
    (∑ j, momentB L (s j) (z j)) = 1 - L * (∑ j, mass L (s j) (z j)) ∧
    (∑ j, momentC L (s j) (z j)) = L ^ 2 * (∑ j, mass L (s j) (z j)) ∧
    (∑ j, vecE L (s j) (z j)) = -(L • (∑ j, vecC L (s j) (z j))) := by
  have h₁ := sum_congr (rfl : (univ : Finset ι) = univ)
    (fun j _ => (moment_relations hL (s j) (z j)).1)
  have h₂ := sum_congr (rfl : (univ : Finset ι) = univ)
    (fun j _ => (moment_relations hL (s j) (z j)).2.1)
  have h₃ := sum_congr (rfl : (univ : Finset ι) = univ)
    (fun j _ => (moment_relations hL (s j) (z j)).2.2)
  rw [sum_add_distrib, ← mul_sum, hs] at h₁
  rw [sum_add_distrib, ← mul_sum, hz] at h₂
  rw [sum_add_distrib, ← Finset.smul_sum, hv] at h₃
  refine ⟨by linarith only [h₁], ?_, ?_⟩
  · linear_combination h₂ - L * h₁
  · exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h₃)

/- First use the original masses s^2. The second choice s^2 * tau
can have nonzero mean, which accounts for the last term in the bound. -/
lemma two_star_bounds (L : ℝ) (hL : 0 < L) (s : ι → ℝ) (z : ι → Vec)
    (hs : ∑ j, s j ^ 2 = 1) (hz : ∑ j, sqV (z j) = L) (hv : ∑ j, s j • z j = 0)
    (hf : pairFloor (univ.filter (fun j => s j ≠ 0)) (leaf s z) (13 / 8 - L)) :
    13 / 10 ≤ L ∧
    (∑ j, mass L (s j) (z j)) * ((13 / 2 - 3 * L) * (∑ j, mass L (s j) (z j)) - 1)
      ≤ 7 * sqV (∑ j, vecC L (s j) (z j)) := by
  have h₁ := planar_reweight s z _ hf (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one, one_mul, hs, hv, hz, nv_zero] at h₁
  have h₂ := planar_reweight s z _ hf (fun j => tau L (s j) (z j))
    (fun j => tau_nn hL.le _ _)
  change 4 * (13 / 8 - L) * (∑ j, mass L (s j) (z j)) ^ 2 ≤
    (∑ j, mass L (s j) (z j)) * (∑ j, momentB L (s j) (z j)) +
      7 * sqV (∑ j, vecC L (s j) (z j)) at h₂
  rw [(moment_sum hL s z hs hz hv).1] at h₂
  exact ⟨by linarith only [h₁], by linear_combination h₂⟩


set_option maxHeartbeats 800000 in
lemma first_wedge (L a b : ℝ) (z w : Vec) :
    wedge a b z w * tau L a z * tau L b w =
    mass L a z * momentB L b w + momentB L a z * mass L b w -
      2 * dp (vecC L a z) (vecC L b w) := by
  simp [wedge, tau, mass, momentB, vecC, dp, sqV] <;> ring

set_option maxHeartbeats 1000000 in
lemma second_wedge (L a b : ℝ) (z w : Vec) :
    wedge a b z w ^ 2 * (fee L a z)⁻¹ * (fee L b w)⁻¹ =
    mass L a z * momentC L b w + momentC L a z * mass L b w +
      4 * momentB L a z * momentB L b w +
      2 * mDiff L a z * mDiff L b w + 2 * mOff L a z * mOff L b w -
      4 * dp (vecC L a z) (vecE L b w) - 4 * dp (vecE L a z) (vecC L b w) := by
  simp [wedge, mass, momentB, momentC, vecC, vecE, mDiff, mOff, tau, dp, sqV] <;> ring

def firstSum (L : ℝ) (s : ι → ℝ) (z : ι → Vec) : ℝ :=
  ∑ j, ∑ l, wedge (s j) (s l) (z j) (z l) * tau L (s j) (z j) * tau L (s l) (z l)

def secondSum (L : ℝ) (s : ι → ℝ) (z : ι → Vec) : ℝ :=
  ∑ j, ∑ l, wedge (s j) (s l) (z j) (z l) ^ 2 *
    (fee L (s j) (z j))⁻¹ * (fee L (s l) (z l))⁻¹

set_option maxHeartbeats 800000 in
lemma firstSum_eq (L : ℝ) (s : ι → ℝ) (z : ι → Vec) :
    firstSum L s z =
    2 * (∑ j, mass L (s j) (z j)) * (∑ j, momentB L (s j) (z j)) -
      2 * sqV (∑ j, vecC L (s j) (z j)) := by
  simp only [firstSum, first_wedge, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    ← dp_sum, ← dp_sum', dp_self]
  ring

set_option maxHeartbeats 800000 in
lemma secondSum_eq (L : ℝ) (s : ι → ℝ) (z : ι → Vec) :
    secondSum L s z =
    2 * (∑ j, mass L (s j) (z j)) * (∑ j, momentC L (s j) (z j)) +
    4 * (∑ j, momentB L (s j) (z j)) ^ 2 +
    2 * (∑ j, mDiff L (s j) (z j)) ^ 2 +
    2 * (∑ j, mOff L (s j) (z j)) ^ 2 -
    8 * dp (∑ j, vecC L (s j) (z j)) (∑ j, vecE L (s j) (z j)) := by
  simp only [secondSum, second_wedge, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul, ← dp_sum, ← dp_sum']
  rw [dp_comm (∑ j, vecE L (s j) (z j)) (∑ j, vecC L (s j) (z j))]
  ring

/- Exact quadratic certificate. -/

def scalarQ (L A : ℝ) : ℝ :=
  2 + (65 / 16 - 4 * L) * A + (3 * L ^ 2 - 13 / 4 * L) * A ^ 2 +
  A * ((13 / 2 - 3 * L) * A - 1) / 16 - 3 / 2 + 39 / 64 * (L - 3 / 2)

set_option maxHeartbeats 800000 in
lemma scalarQ_nonneg (L A : ℝ) (hL : 13 / 10 ≤ L) : 0 ≤ scalarQ L A := by
  let a := 384 * L ^ 2 - 440 * L + 52
  have ha : 0 < a := by
    dsimp [a]
    nlinarith only [hL, sq_nonneg (L - 13 / 10)]
  have h : 4 * a * (128 * scalarQ L A) =
      (2 * a * A + 512 * (1 - L)) ^ 2 + 16 * (2 * L - 3) ^ 2 * (1872 * L - 1897) := by
    unfold scalarQ
    dsimp [a]
    ring
  have hnon : 0 ≤ 4 * a * (128 * scalarQ L A) := by
    rw [h]
    exact add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hL]))
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hnon (by positivity : 0 < 4 * a))
    (by norm_num : (0 : ℝ) < 128)

set_option maxHeartbeats 800000 in
lemma scalar_estimate (L A C D O : ℝ) (hL : 13 / 10 ≤ L) (hC : 0 ≤ C)
    (h : A * ((13 / 2 - 3 * L) * A - 1) ≤ 7 * C) :
    3 - 39 / 32 * (L - 3 / 2) ≤
      13 / 8 * (A + 2 * (2 * A * (1 - L * A) - 2 * C)) +
      (2 * A * (L ^ 2 * A) + 4 * (1 - L * A) ^ 2 + 2 * D ^ 2 + 2 * O ^ 2 -
        8 * (-(L * C))) := by
  have hq := scalarQ_nonneg L A hL
  unfold scalarQ at hq
  have hc := mul_nonneg (show 0 ≤ 8 * L - 59 / 8 by linarith only [hL]) hC
  linear_combination 2 * hq + h / 8 + hc + 2 * sq_nonneg D + 2 * sq_nonneg O

set_option maxHeartbeats 800000 in
lemma moment_lower (L : ℝ) (hL : 0 < L) (s : ι → ℝ) (z : ι → Vec)
    (hs : ∑ j, s j ^ 2 = 1) (hz : ∑ j, sqV (z j) = L) (hv : ∑ j, s j • z j = 0)
    (hf : pairFloor (univ.filter (fun j => s j ≠ 0)) (leaf s z) (13 / 8 - L)) :
    3 - 39 / 32 * (L - 3 / 2) ≤
      13 / 8 * ((∑ j, mass L (s j) (z j)) + 2 * firstSum L s z) + secondSum L s z := by
  obtain ⟨hb, hc, he⟩ := moment_sum hL s z hs hz hv
  obtain ⟨hl, h⟩ := two_star_bounds L hL s z hs hz hv hf
  have hn : ∀ w : Vec, dp w (-(L • w)) = -(L * sqV w) := by
    intro w
    simp [dp, sqV] <;> ring
  rw [firstSum_eq, secondSum_eq, hb, hc, he, hn]
  exact scalar_estimate _ _ _ _ _ hl (nv _) h

end StarMoments


section FrameEstimate

variable {ι : Type*} [Fintype ι] (x y : ι → Vec)

lemma star_stats (hf : Frame x y) (u v : Vec) (hu : sqV u = 1) :
    (∑ j, side x u j ^ 2) = 1 ∧
    (∑ j, sqV (resid x y u v j)) = 1 + sqV v ∧
    (∑ j, side x u j • resid x y u v j) = 0 := by
  have hs := hf.ht (turn u) (turn u)
  rw [dp_self, turn_sq, hu] at hs
  have ha := hf.ht u u
  rw [dp_self, hu] at ha
  have hd := hf.ht (turn u) u
  rw [turn_dp u u, cross_self] at hd
  have ho : ∑ j, dp u (x j) * dp (y j) v = 0 := by
    rw [← dp_weight, hf.ho u]
    simp [dp]
  have hpow : ∑ j, dp u (x j) ^ 2 = 1 := by simpa only [pow_two] using ha
  refine ⟨?_, ?_, ?_⟩
  · simpa only [side, pow_two, turn_dp] using hs
  · simp only [resid, nv_sub, nv_scale, dp_scale', sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ho, hpow, hf.he]
    ring
  · have ht := hf.ho (turn u)
    simp only [turn_dp] at ht hd
    simp only [side, resid, smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, ht, hd,
      zero_smul, sub_zero]

lemma t_marginal (i j : ι) :
    Uij x y i j * tij x y i j = Dij x i j := by
  by_cases he : Uij x y i j = 0
  · rw [he, zero_mul]
    unfold Uij at he
    linarith only [he, D_nonneg x i j, nm (Nij x y i j)]
  · unfold tij bij
    rw [mul_left_comm, mul_inv_cancel₀ he, mul_one]

def termA (x y : ι → Vec) (i : ι) := ∑ j, Dij x i j * tij x y i j
def termB (x y : ι → Vec) (i : ι) :=
  ∑ j, ∑ l, Rijl x y i j l * tij x y i j * tij x y i l
def termC (x y : ι → Vec) (i : ι) :=
  ∑ j, ∑ l, Rijl x y i j l ^ 2 * bij x y i j * bij x y i l

lemma local_row (hf : Frame x y) (i j : ι) :
    (∑ l, localTerm x y i j l) =
    3 * Dij x i j - 13 / 8 * (Dij x i j * tij x y i j +
      2 * ∑ l, Rijl x y i j l * tij x y i j * tij x y i l) -
      sqV (x i) * ∑ l, Rijl x y i j l ^ 2 * bij x y i j * bij x y i l := by
  have ep : ∀ l, localTerm x y i j l =
      3 * (Rijl x y i j l * tij x y i j) -
      13 / 8 * ((Rijl x y i j l * tij x y i j) * tij x y i j +
        2 * (Rijl x y i j l * tij x y i j * tij x y i l)) -
      sqV (x i) * (Rijl x y i j l ^ 2 * bij x y i j * bij x y i l) := by
    intro l
    unfold localTerm
    ring
  simp only [ep, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    R_sum x y i j hf, t_marginal]

lemma local_total (hf : Frame x y) (i : ι) :
    (∑ j, ∑ l, localTerm x y i j l) =
    3 * sqV (x i) - 13 / 8 * (termA x y i + 2 * termB x y i) - sqV (x i) * termC x y i := by
  simp only [local_row x y hf i, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    D_sum x i hf.ht, termA, termB, termC]

set_option maxHeartbeats 1000000 in
lemma local_normalized (hf : Frame x y) (i : ι) (r : ℝ) (u v : Vec)
    (hx : x i = r • u) (hy : y i = r • v) (hu : sqV u = 1) (hr : 0 < r) :
    (∑ j, ∑ l, localTerm x y i j l) =
    r ^ 2 * (3 - (13 / 8 * ((∑ j, mass (1 + sqV v) (side x u j) (resid x y u v j)) +
      2 * firstSum (1 + sqV v) (side x u) (resid x y u v)) +
      secondSum (1 + sqV v) (side x u) (resid x y u v))) := by
  let L := 1 + sqV v
  let s := side x u
  let z := resid x y u v
  have hn : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  have hb : ∀ j, bij x y i j = (r ^ 2)⁻¹ * (fee L (s j) (z j))⁻¹ := by
    intro j
    rw [bij, side_U x y i r u v hx hy hu, mul_inv]
  have ht : ∀ j, tij x y i j = tau L (s j) (z j) := by
    intro j
    rw [tij, side_D x i r u hx, hb]
    change r ^ 2 * s j ^ 2 * ((r ^ 2)⁻¹ * (fee L (s j) (z j))⁻¹) =
      s j ^ 2 * (fee L (s j) (z j))⁻¹
    linear_combination (s j ^ 2 * (fee L (s j) (z j))⁻¹) * mul_inv_cancel₀ hn
  have hw : ∀ j l, Rijl x y i j l = r ^ 2 * wedge (s j) (s l) (z j) (z l) :=
    side_R x y i r u v hx hy hu
  have hA : termA x y i = r ^ 2 * ∑ j, mass L (s j) (z j) := by
    rw [termA, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [side_D x i r u hx, ht, mass, mul_assoc]
  have hB : termB x y i = r ^ 2 * firstSum L s z := by
    unfold termB firstSum
    simp only [hw, ht, mul_sum, mul_assoc]
  have hC : termC x y i = secondSum L s z := by
    unfold termC secondSum
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    rw [hw, hb, hb]
    calc
      _ = (r ^ 2 * (r ^ 2)⁻¹) ^ 2 *
        (wedge (s j) (s l) (z j) (z l) ^ 2 *
          (fee L (s j) (z j))⁻¹ * (fee L (s l) (z l))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, one_pow, one_mul]
  rw [local_total x y hf, hA, hB, hC, hx, nv_scale, hu, mul_one]
  dsimp only [L, s, z]
  ring

lemma unit_direction (w : Vec) (hw : w ≠ 0) :
    ∃ (r : ℝ) (u : Vec), 0 < r ∧ sqV u = 1 ∧ w = r • u := by
  let r := Real.sqrt (sqV w)
  have hr : 0 < r := Real.sqrt_pos.2 (nv_pos hw)
  have he : r ^ 2 = sqV w := Real.sq_sqrt (nv _)
  refine ⟨r, r⁻¹ • w, hr, ?_, ?_⟩
  · rw [nv_scale, inv_pow, ← he, inv_mul_cancel₀ (pow_pos hr 2).ne']
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/- The correction on the right sums to zero by the two normalizations. -/
set_option maxHeartbeats 800000 in
lemma local_bound (hf : Frame x y) (hb : Bad x y) (i : ι) :
    (∑ j, ∑ l, localTerm x y i j l) ≤ 39 / 32 * (sqV (y i) - sqV (x i) / 2) := by
  classical
  by_cases h0 : x i = 0
  · simp [localTerm, tij, Dij, dij, cross, h0, hf.hz i h0]
  obtain ⟨r, u, hr, hu, hx⟩ := unit_direction (x i) h0
  let v := r⁻¹ • y i
  have hy : y i = r • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  obtain ⟨hs, hz, hv⟩ := star_stats x y hf u v hu
  have hfloor := anchor_floor x y i r u v hb hx hy hu hr
    (univ.filter fun j => side x u j ≠ 0) (fun j hj => (mem_filter.mp hj).2)
  rw [show (5 / 8 : ℝ) - sqV v = 13 / 8 - (1 + sqV v) by ring] at hfloor
  have hL : 0 < 1 + sqV v := add_pos_of_pos_of_nonneg zero_lt_one (nv _)
  have h := moment_lower (1 + sqV v) hL _ _ hs hz hv hfloor
  have hsqx : sqV (x i) = r ^ 2 := by rw [hx, nv_scale, hu, mul_one]
  have hsqy : sqV (y i) = r ^ 2 * sqV v := by rw [hy, nv_scale]
  rw [local_normalized x y hf i r u v hx hy hu hr, hsqx, hsqy]
  linear_combination mul_le_mul_of_nonneg_left h (sq_nonneg r)

theorem frame_select (hf : Frame x y) :
    ∃ (i j l : ι) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      0 < den3 x i j l a b c ∧ sqM (num3 x y i j l a b c) ≤
        5 / 8 * den3 x i j l a b c ^ 2 := by
  by_contra! h
  have hb : Bad x y := by
    intro i j l a b c ha hb hc hd
    exact h i j l a b c ha hb hc hd
  have hpos := local_sum_pos x y hf hb
  have hle := sum_le_sum (s := univ) (fun i _ => local_bound x y hf hb i)
  rw [← mul_sum, sum_sub_distrib, ← sum_div, hf.he, tight_total hf.ht] at hle
  linarith only [hpos, hle]

end FrameEstimate


/- Rescaling, including residuals at observations with zero input. -/

section Scaling

variable {ι : Type*} [Fintype ι]

lemma tight_pair {x : ι → Vec} (ht : tight x) : ∃ i j, 0 < Dij x i j := by
  by_contra! h
  have hn : (∑ i, sqV (x i)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [← D_sum x i ht]
    exact sum_nonpos fun j _ => h i j
  rw [tight_total ht] at hn
  norm_num at hn

def activeResidual (x y : ι → Vec) (j : ι) : Vec :=
  if x j = 0 then 0 else y j

lemma rescale_num (x y z : ι → Vec) (t : ℝ)
    (h : ∀ i, x i ≠ 0 → y i = t • z i)
    (i j l : ι) (a b c : ℝ) :
    num3 x y i j l a b c = t • num3 x z i j l a b c := by
  have he : ∀ p q : ι, Zij x y p q = t • Zij x z p q := by
    intro p q
    by_cases hp : x p = 0
    · simp [Zij, dij, cross, hp]
    by_cases hq : x q = 0
    · simp [Zij, dij, cross, hq]
    rw [Zij, Nij, h p hp, h q hq, Zij, Nij]
    apply mext <;> simp [outer] <;> ring
  rw [num3, num3, he, he, he]
  simp only [smul_add, smul_smul, mul_comm t]

set_option maxHeartbeats 800000 in
lemma residual_choice (x y : ι → Vec) (ht : tight x) (ho : orth x y) :
    ∃ (i j l : ι) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      0 < den3 x i j l a b c ∧ sqM (num3 x y i j l a b c) ≤
        den3 x i j l a b c ^ 2 * (5 / 8 * ∑ j, sqV (y j)) := by
  classical
  let f := activeResidual x y
  let E := ∑ j, sqV (f j)
  have he : 0 ≤ E := sum_nonneg fun _ _ => nv _
  have he' : E ≤ ∑ j, sqV (y j) := by
    apply sum_le_sum
    intro j _
    by_cases h : x j = 0
    · simpa [f, activeResidual, h] using nv (y j)
    · simp [f, activeResidual, h]
  rcases he.eq_or_lt with he0 | he0
  · obtain ⟨i, j, hd⟩ := tight_pair ht
    have hf : ∀ k, f k = 0 := by
      intro k
      apply nv_eq
      exact (sum_eq_zero_iff_of_nonneg
        (s := univ) (f := fun j => sqV (f j)) (fun j _ => nv _)).mp he0.symm k (mem_univ _)
    have hz : ∀ k, x k ≠ 0 → y k = (1 : ℝ) • (0 : Vec) := by
      intro k hk
      simpa [f, activeResidual, hk] using hf k
    refine ⟨i, j, i, 1, 1, 0, zero_le_one, zero_le_one, le_rfl, ?_, ?_⟩
    · simpa [den3] using hd
    · rw [rescale_num x y (fun _ => 0) 1 hz]
      have hn : 0 ≤ ∑ j, sqV (y j) := sum_nonneg fun j _ => nv _
      have hnum : num3 x (fun _ => 0) i j i 1 1 0 = 0 := by
        simp [num3, Zij, Nij, outer]
      rw [hnum, smul_zero, nm_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hn)
  · let t := Real.sqrt E
    have ht' : 0 < t := Real.sqrt_pos.2 he0
    have ht2 : t ^ 2 = E := Real.sq_sqrt he
    let z := fun j => t⁻¹ • f j
    have hframe : Frame x z := by
      refine ⟨ht, ?_, ?_, ?_⟩
      · intro u
        calc
          _ = ∑ j, t⁻¹ • dp u (x j) • y j := by
            apply sum_congr rfl
            intro j _
            by_cases hx : x j = 0
            · simp [z, f, activeResidual, hx, dp]
            · simp only [z, f, activeResidual, if_neg hx]
              exact smul_comm _ _ _
          _ = 0 := by rw [← Finset.smul_sum, ho u, smul_zero]
      · simp only [z, nv_scale, ← mul_sum, inv_pow, ht2]
        exact inv_mul_cancel₀ he0.ne'
      · intro j hj
        simp [z, f, activeResidual, hj]
    obtain ⟨i, j, l, a, b, c, ha, hb, hc, hd, hn⟩ := frame_select x z hframe
    have hre : ∀ k, x k ≠ 0 → y k = t • z k := by
      intro k hk
      simp only [z, f, activeResidual, if_neg hk, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
    refine ⟨i, j, l, a, b, c, ha, hb, hc, hd, ?_⟩
    rw [rescale_num x y z t hre, nm_scale, ht2]
    calc
      _ ≤ E * (5 / 8 * den3 x i j l a b c ^ 2) := mul_le_mul_of_nonneg_left hn he
      _ = den3 x i j l a b c ^ 2 * (5 / 8 * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he' (by norm_num)) (sq_nonneg _)

end Scaling


/- Direct verification of the three-observation normal equations.
Indices need not be distinct. -/

def quad (A B C : ℝ) (U V : Vec) (W : Mat) : ℝ :=
  A * sqV W.1 + 2 * B * dp W.1 W.2 + C * sqV W.2 -
    2 * dp U W.1 - 2 * dp V W.2

def adjNum (A B C : ℝ) (U V : Vec) : Mat :=
  (C • U - B • V, A • V - B • U)

set_option maxHeartbeats 800000 in
lemma adj_normal (A B C : ℝ) (U V : Vec) (hd : 0 < A * C - B ^ 2)
    (W : Mat) (hw : W = (A * C - B ^ 2)⁻¹ • adjNum A B C U V) :
    A • W.1 + B • W.2 = U ∧ B • W.1 + C • W.2 = V := by
  subst W
  have hn := hd.ne'
  constructor <;> apply vext <;> simp [adjNum] <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma quad_square (A B C : ℝ) (U V : Vec) (W T : Mat)
    (hu : A • W.1 + B • W.2 = U) (hv : B • W.1 + C • W.2 = V) :
    A * (quad A B C U V T - quad A B C U V W) =
      sqV (A • (T.1 - W.1) + B • (T.2 - W.2)) +
        (A * C - B ^ 2) * sqV (T.2 - W.2) := by
  subst U
  subst V
  simp [quad, sqV, dp] <;> ring

lemma quad_strict (A B C : ℝ) (U V : Vec) (ha : 0 ≤ A) (hd : 0 < A * C - B ^ 2)
    (W : Mat) (hw : W = (A * C - B ^ 2)⁻¹ • adjNum A B C U V) (T : Mat) (hne : T ≠ W) :
    quad A B C U V W < quad A B C U V T := by
  have ha' : 0 < A := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul] at hd
      linarith only [hd, sq_nonneg B]
    · exact h
  obtain ⟨hu, hv⟩ := adj_normal A B C U V hd W hw
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ ha'.le
  rw [quad_square A B C U V W T hu hv]
  by_cases ht : T.2 = W.2
  · have ht' : T.1 ≠ W.1 := fun h => hne (Prod.ext h ht)
    rw [ht, sub_self, smul_zero, add_zero, nv_zero, mul_zero, add_zero, nv_scale]
    exact mul_pos (pow_pos ha' _) (nv_pos (sub_ne_zero.mpr ht'))
  · exact add_pos_of_nonneg_of_pos (nv _) (mul_pos hd (nv_pos (sub_ne_zero.mpr ht)))

section Three

variable {ι : Type*} (x y : ι → Vec) (i j l : ι) (a b c : ℝ)

def loss3 (x y : ι → Vec) (i j l : ι) (a b c : ℝ) (W : Mat) : ℝ :=
  a * sqV (predict W (x i) - y i) + b * sqV (predict W (x j) - y j) +
    c * sqV (predict W (x l) - y l)

def aa3 (x : ι → Vec) (i j l : ι) (a b c : ℝ) : ℝ :=
  a * (x i).1 ^ 2 + b * (x j).1 ^ 2 + c * (x l).1 ^ 2
def ab3 (x : ι → Vec) (i j l : ι) (a b c : ℝ) : ℝ :=
  a * (x i).1 * (x i).2 + b * (x j).1 * (x j).2 + c * (x l).1 * (x l).2
def bb3 (x : ι → Vec) (i j l : ι) (a b c : ℝ) : ℝ :=
  a * (x i).2 ^ 2 + b * (x j).2 ^ 2 + c * (x l).2 ^ 2
def ay3 (x y : ι → Vec) (i j l : ι) (a b c : ℝ) : Vec :=
  (a * (x i).1) • y i + (b * (x j).1) • y j + (c * (x l).1) • y l
def by3 (x y : ι → Vec) (i j l : ι) (a b c : ℝ) : Vec :=
  (a * (x i).2) • y i + (b * (x j).2) • y j + (c * (x l).2) • y l

lemma det_three :
    den3 x i j l a b c = aa3 x i j l a b c * bb3 x i j l a b c -
      ab3 x i j l a b c ^ 2 := by
  unfold den3 aa3 bb3 ab3 Dij dij cross
  ring

set_option maxHeartbeats 1400000 in
lemma numerator_three :
    num3 x y i j l a b c = adjNum (aa3 x i j l a b c) (ab3 x i j l a b c)
      (bb3 x i j l a b c) (ay3 x y i j l a b c) (by3 x y i j l a b c) := by
  apply mext <;>
    simp [num3, Zij, Nij, outer, turn, dij, cross, adjNum, aa3, ab3, bb3, ay3, by3] <;> ring

set_option maxHeartbeats 1000000 in
lemma loss3_quad (W : Mat) :
    loss3 x y i j l a b c W =
      quad (aa3 x i j l a b c) (ab3 x i j l a b c) (bb3 x i j l a b c)
        (ay3 x y i j l a b c) (by3 x y i j l a b c) W +
      (a * sqV (y i) + b * sqV (y j) + c * sqV (y l)) := by
  simp [loss3, quad, aa3, ab3, bb3, ay3, by3, predict, sqV, dp] <;> ring

lemma loss3_strict (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 < den3 x i j l a b c) (W : Mat)
    (hw : W = (den3 x i j l a b c)⁻¹ • num3 x y i j l a b c)
    (T : Mat) (hne : T ≠ W) :
    loss3 x y i j l a b c W < loss3 x y i j l a b c T := by
  have hp : 0 ≤ aa3 x i j l a b c := by unfold aa3; positivity
  rw [det_three] at hd hw
  rw [numerator_three] at hw
  rw [loss3_quad, loss3_quad]
  exact add_lt_add_of_lt_of_le (quad_strict _ _ _ _ _ hp hd W hw T hne) le_rfl

end Three

set_option maxHeartbeats 800000 in
theorem spanning_choice {ι : Type*} [Fintype ι] (x y : ι → Vec)
    (ht : tight x) (ho : orth x y) :
    ∃ (i j l : ι) (a b c : ℝ) (W : Mat), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      0 < a + b + c ∧ (∀ T : Mat, T ≠ W → loss3 x y i j l a b c W < loss3 x y i j l a b c T) ∧
      sqM W ≤ 5 / 8 * ∑ i, sqV (y i) := by
  obtain ⟨i, j, l, a, b, c, ha, hb, hc, hd, hn⟩ := residual_choice x y ht ho
  have hp : 0 < a + b + c := by
    by_contra! h
    have h0 : a = 0 := by linarith
    have h1 : b = 0 := by linarith
    simp [den3, h0, h1] at hd
  let W := (den3 x i j l a b c)⁻¹ • num3 x y i j l a b c
  refine ⟨i, j, l, a, b, c, W, ha, hb, hc, hp,
    loss3_strict x y i j l a b c ha hb hc hd W rfl, ?_⟩
  dsimp only [W]
  rw [nm_scale, inv_pow, inv_mul_le_iff₀ (pow_pos hd 2)]
  exact hn


/- Returning to finite datasets. -/

def attainable {n : ℕ} (D : DataSet n) (W : Mat) : Prop :=
  ∃ (S : Finset (Fin n)) (w : Fin n → ℝ), admissible S w ∧ minNormLS D S w W

def upper {n : ℕ} (D : DataSet n) : Prop :=
  ∃ W : Mat, attainable D W ∧ loss D W ≤ 13 / 8 * lsLoss D

section Training

variable {n : ℕ} (D : DataSet n)

lemma lsLoss_eq (W : Mat) (h : ∀ T, loss D W ≤ loss D T) : lsLoss D = loss D W := by
  have hm : IsLeast (Set.range (loss D)) (loss D W) := by
    refine ⟨⟨W, rfl⟩, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact h T
  exact hm.csInf_eq

lemma exact_upper (W : Mat) (ha : attainable D W) (hl : ∀ T, loss D W ≤ loss D T) :
    upper D := by
  have hp : 0 ≤ loss D W := div_nonneg (sum_nonneg fun i _ => nv _) (Nat.cast_nonneg _)
  exact ⟨W, ha, by rw [lsLoss_eq D W hl]; linarith only [hp]⟩

lemma normalize_training (S : Finset (Fin n)) (w : Fin n → ℝ) (W : Mat)
    (hc : S.card ≤ 3) (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < ∑ i ∈ S, w i)
    (hm : minNormLS D S w W) : attainable D W := by
  let M := ∑ i ∈ S, w i
  let c := fun i => w i / M
  have he : ∀ T, trainLoss D S c T = trainLoss D S w T / M := by
    intro T
    unfold trainLoss
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    simp only [c, div_mul_eq_mul_div]
  have hM : 0 < M := hp
  refine ⟨S, c, ⟨hc, fun i hi => div_nonneg (hw i hi) hp.le, ?_⟩, ?_, ?_⟩
  · dsimp only [c]
    rw [← sum_div]
    exact div_self hM.ne'
  · intro T
    rw [he, he]
    exact div_le_div_of_nonneg_right (hm.1 T) hp.le
  · intro T hT
    apply hm.2 T
    intro V
    have h := hT V
    rw [he, he] at h
    exact (div_le_div_iff_of_pos_right hM).mp h

set_option maxHeartbeats 800000 in
lemma train_three (i j l : Fin n) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 < a + b + c) (W : Mat)
    (hu : ∀ V : Mat, V ≠ W → loss3 D.x D.y i j l a b c W < loss3 D.x D.y i j l a b c V) :
    attainable D W := by
  let S : Finset (Fin n) := {i, j, l}
  let w := fun k => (if k = i then a else 0) + (if k = j then b else 0) +
    (if k = l then c else 0)
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  have hl : l ∈ S := by simp [S]
  have he : ∀ T, trainLoss D S w T = loss3 D.x D.y i j l a b c T := by
    intro T
    simp [trainLoss, loss3, w, add_mul, sum_add_distrib, ite_mul, hi, hj, hl]
  refine normalize_training D S w W card_le_three ?_ ?_ ⟨?_, ?_⟩
  · intro k _
    dsimp [w]
    split_ifs <;> linarith only [ha, hb, hc]
  · simpa [w, sum_add_distrib, hi, hj, hl] using hp
  · intro T
    by_cases h : T = W
    · rw [h]
    · rw [he, he]
      exact (hu T h).le
  · intro T hT
    by_cases h : T = W
    · rw [h]
    · have h' := hT W
      rw [he, he] at h'
      exact False.elim ((not_lt_of_ge h') (hu T h))

end Training

def compM (A B : Mat) : Mat := (predict A B.1, predict A B.2)

lemma comp_pred (A B : Mat) (x : Vec) : predict (compM A B) x = predict A (predict B x) := by
  apply vext <;> simp [compM, predict] <;> ring

lemma pred_ext (A B : Mat) (h : ∀ u, predict A u = predict B u) : A = B := by
  apply Prod.ext
  · simpa [predict] using h (1, 0)
  · simpa [predict] using h (0, 1)

lemma comp_inv (A B : Mat) (h : ∀ u, predict B (predict A u) = u) (W : Mat) :
    compM (compM W B) A = W := by
  apply pred_ext
  intro u
  rw [comp_pred, comp_pred, h]

def corr {ι : Type*} [Fintype ι] (x y : ι → Vec) : Mat :=
  (∑ i, (x i).1 • y i, ∑ i, (x i).2 • y i)

def errors {ι : Type*} (x y : ι → Vec) (B : Mat) (i : ι) : Vec :=
  y i - predict B (x i)

lemma orth_errors {ι : Type*} [Fintype ι] (x y : ι → Vec) (ht : tight x) :
    orth x (errors x y (corr x y)) := by
  intro u
  have h₁ : (∑ i, dp u (x i) • y i) = predict (corr x y) u := by
    unfold dp predict corr
    simp only [add_smul, mul_smul, sum_add_distrib, Finset.smul_sum]
  have h₂ : ∀ W : Mat, (∑ i, dp u (x i) • predict W (x i)) = predict W u := by
    intro W
    have e₁ := ht u (1, 0)
    have e₂ := ht u (0, 1)
    have f₁ : (∑ i, dp u (x i) * (x i).1) = u.1 := by simpa [dp] using e₁
    have f₂ : (∑ i, dp u (x i) * (x i).2) = u.2 := by simpa [dp] using e₂
    simp only [predict, smul_add, smul_smul, sum_add_distrib, ← sum_smul, f₁, f₂]
  simp only [errors, smul_sub, sum_sub_distrib, h₁, h₂, sub_zero, sub_self]

lemma comp_loss {n : ℕ} (D : DataSet n) (A W : Mat) :
    loss D (compM W A) =
    (∑ i, sqV (predict W (predict A (D.x i)) - D.y i)) / (n : ℝ) := by
  simp only [loss, comp_pred]

lemma comp_loss3 {n : ℕ} (D : DataSet n) (A W : Mat) (i j l : Fin n) (a b c : ℝ) :
    loss3 D.x D.y i j l a b c (compM W A) =
    loss3 (fun i => predict A (D.x i)) D.y i j l a b c W := by
  simp only [loss3, comp_pred]

lemma centered_loss3 {ι : Type*} (x y : ι → Vec) (B W : Mat) (i j l : ι) (a b c : ℝ) :
    loss3 x y i j l a b c (B + W) = loss3 x (errors x y B) i j l a b c W := by
  have h : ∀ i, predict (B + W) (x i) - y i = predict W (x i) - errors x y B i := by
    intro k
    rw [predict_sum, errors]
    abel
  simp only [loss3, h]

lemma centered_loss {n : ℕ} (D : DataSet n) (A : Mat) (x : Fin n → Vec)
    (hx : x = fun i => predict A (D.x i)) (ht : tight x)
    (B : Mat) (ho : orth x (errors x D.y B)) (W : Mat) :
    loss D (compM (B + W) A) =
    ((∑ i, sqV (errors x D.y B i)) + sqM W) / (n : ℝ) := by
  rw [comp_loss, ← tight_loss ht ho]
  congr 1
  apply sum_congr rfl
  intro i _
  have h : predict (B + W) (predict A (D.x i)) - D.y i =
      -(errors x D.y B i - predict W (x i)) := by
    rw [hx, errors, predict_sum]
    abel
  rw [h]
  simp [sqV]
  ring


set_option maxHeartbeats 800000 in
lemma full_case {n : ℕ} (D : DataSet n) (A B : Mat)
    (hinv : ∀ u, predict B (predict A u) = u)
    (ht : tight (fun i => predict A (D.x i))) : upper D := by
  let x := fun i => predict A (D.x i)
  let P := corr x D.y
  let y := errors x D.y P
  have ho : orth x y := orth_errors x D.y ht
  have hL : ∀ W, loss D (compM (P + W) A) =
      ((∑ i, sqV (y i)) + sqM W) / (n : ℝ) :=
    centered_loss D A x rfl ht P ho
  have hbase : loss D (compM P A) = (∑ i, sqV (y i)) / (n : ℝ) := by
    simpa only [add_zero, nm_zero] using hL 0
  have hback : ∀ V, compM (P + (compM V B - P)) A = V := by
    intro V
    rw [show P + (compM V B - P) = compM V B by abel, comp_inv A B hinv]
  have hopt : lsLoss D = (∑ i, sqV (y i)) / (n : ℝ) := by
    refine (lsLoss_eq D (compM P A) ?_).trans hbase
    intro V
    have h := hL (compM V B - P)
    rw [hback] at h
    rw [hbase, h]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (nm _)) (Nat.cast_nonneg _)
  obtain ⟨i, j, l, a, b, c, W, ha, hb, hc, hp, hu, hw⟩ := spanning_choice x y ht ho
  refine ⟨compM (P + W) A, train_three D i j l a b c ha hb hc hp _ ?_, ?_⟩
  · intro V hne
    have h₀ : compM V B - P ≠ W := by
      intro he
      exact hne ((hback V).symm.trans (by rw [he]))
    have hT : ∀ T, loss3 D.x D.y i j l a b c (compM (P + T) A) =
        loss3 x y i j l a b c T := by
      intro T
      rw [comp_loss3, centered_loss3]
    have h := hT (compM V B - P)
    rw [hback] at h
    rw [hT, h]
    exact hu _ h₀
  · rw [hL, hopt, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hw]


/- A one-dimensional design. Orthogonal complement predictions are set to
zero by the minimum-norm criterion. -/

lemma column_bound (W : Mat) (u : Vec) (hu : sqV u = 1) :
    sqV (predict W u) ≤ sqM W := by
  have h : sqV (predict W u) + sqV (predict W (turn u)) = sqV u * sqM W := by
    simp [sqV, sqM, predict, turn] <;> ring
  rw [hu, one_mul] at h
  linarith only [h, nv (predict W (turn u))]

set_option maxHeartbeats 800000 in
lemma line_point (u v y : Vec) (hu : sqV u = 1) (a p : ℝ) (T : Mat) :
    p * sqV (predict T (a • u) - y) - p * sqV (predict (outer v u) (a • u) - y) =
      (p * a ^ 2) * sqV (predict T u - v) +
      2 * (p * a ^ 2) * dp v (predict T u - v) -
      2 * dp ((p * a) • y) (predict T u - v) := by
  rw [predict_scale', predict_scale', predict_outer, dp_self, hu, one_smul]
  simp [sqV, dp] <;> ring

set_option maxHeartbeats 800000 in
lemma line_min {n : ℕ} (D : DataSet n) (u v : Vec) (hu : sqV u = 1)
    (a : Fin n → ℝ) (hx : ∀ i, D.x i = a i • u) (S : Finset (Fin n)) (p : Fin n → ℝ)
    (hm : 0 < ∑ i ∈ S, p i * (a i) ^ 2)
    (he : (∑ i ∈ S, p i * (a i) ^ 2) • v = ∑ i ∈ S, (p i * a i) • D.y i) :
    minNormLS D S p (outer v u) := by
  let M := ∑ i ∈ S, p i * (a i) ^ 2
  have hdiff : ∀ T, trainLoss D S p T - trainLoss D S p (outer v u) =
      M * sqV (predict T u - v) := by
    intro T
    have h := sum_congr (rfl : S = S)
      (fun i _ => line_point u v (D.y i) hu (a i) (p i) T)
    unfold trainLoss
    simp only [hx, ← sum_sub_distrib]
    refine h.trans ?_
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [← dp_sum, ← he, dp_scale]
    dsimp only [M]
    ring
  constructor
  · intro T
    apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg hm.le (nv _)
  · intro T hT
    have he' : M * sqV (predict T u - v) ≤ 0 :=
      (hdiff T).symm.trans_le (sub_nonpos.mpr (hT _))
    have hv : predict T u = v := by
      apply sub_eq_zero.mp
      apply nv_eq
      exact le_antisymm (nonpos_of_mul_nonpos_right he' hm) (nv _)
    rw [nm_outer, hu, mul_one, ← hv]
    exact column_bound _ _ hu

lemma zero_case {n : ℕ} (hn : 0 < n) (D : DataSet n) (hz : ∀ i, D.x i = 0) : upper D := by
  let i : Fin n := ⟨0, hn⟩
  refine exact_upper D 0 ⟨{i}, fun _ => 1, ?_, ?_, ?_⟩ ?_
  · norm_num [admissible]
  · intro T
    simp [trainLoss, hz, predict]
  · intro T _
    rw [nm_zero]
    exact nm T
  · intro T
    simp [loss, hz, predict]

set_option maxHeartbeats 800000 in
lemma line_case {n : ℕ} (hn : 0 < n) (D : DataSet n) (u : Vec) (hu : sqV u = 1)
    (a : Fin n → ℝ) (hx : ∀ i, D.x i = a i • u) : upper D := by
  classical
  by_cases hz : ∀ i, a i = 0
  · apply zero_case hn D
    intro i
    rw [hx, hz, zero_smul]
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  let S := univ.filter (fun i => a i ≠ 0)
  let v := fun i => (a i)⁻¹ • D.y i
  let M := ∑ i, a i ^ 2
  let m := ∑ i, a i • D.y i
  let b := M⁻¹ • m
  have hM : 0 < M := sum_pos' (fun i _ => sq_nonneg (a i))
    ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩
  have hbm : M • b = m := by dsimp only [b]; rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  have hS : ∀ i ∈ S, a i ≠ 0 := fun i hi => (mem_filter.mp hi).2
  have hout : ∀ i, i ∉ S → a i = 0 := by
    intro i hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  have he₁ : (∑ i ∈ S, a i ^ 2) = M :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [hout i hi])
  have he₂ : (∑ i ∈ S, a i ^ 2 • v i) = m := by
    calc
      _ = ∑ i ∈ S, a i • D.y i := by
        apply sum_congr rfl
        intro i hi
        dsimp only [v]
        rw [smul_smul, pow_two, mul_assoc, mul_inv_cancel₀ (hS i hi), mul_one]
      _ = _ := sum_subset (subset_univ _) (fun i _ hi => by simp [hout i hi])
  obtain ⟨T, q, ht, hc, hq, h1, h2, _⟩ :=
    compress S (fun i => a i ^ 2) v (fun i _ => sq_nonneg _)
  let p := fun i => q i / a i ^ 2
  have hp : ∀ i ∈ T, 0 < p i :=
    fun i hi => div_pos (hq i hi) (sq_pos_of_ne_zero (hS i (ht hi)))
  have hmass : (∑ i ∈ T, p i * a i ^ 2) = M := by
    refine (sum_congr rfl ?_).trans (h1.trans he₁)
    intro i hi
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (hS i (ht hi)))
  have hmoment : (∑ i ∈ T, (p i * a i) • D.y i) = m := by
    refine (sum_congr rfl ?_).trans (h2.trans he₂)
    intro i hi
    dsimp only [p, v]
    rw [smul_smul]
    congr 1
    have h := hS i (ht hi)
    field_simp
    <;> ring
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hmass
    exact hM.ne hmass
  have hsel := line_min D u b hu a hx T p (by rw [hmass]; exact hM)
    (by rw [hmass, hmoment]; exact hbm)
  have hall := line_min D u b hu a hx univ (fun _ => 1)
    (by simpa only [one_mul] using hM)
    (by simpa only [one_mul] using hbm)
  refine exact_upper D (outer b u)
    (normalize_training D T p _ hc (fun i hi => (hp i hi).le) (sum_pos hp hne) hsel) ?_
  intro W
  unfold loss
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [trainLoss, one_mul] using hall.1 W


/- Explicit triangular whitening avoids a rank assumption in the statement. -/

def whiten (a b c : ℝ) : Mat := ((a⁻¹, -b / c), (0, c⁻¹))
def unwhiten (a b c : ℝ) : Mat := ((a, a * b), (0, c))

lemma whiten_apply (a b c : ℝ) (x : Vec) :
    predict (whiten a b c) x = (x.1 / a, (x.2 - b * x.1) / c) := by
  apply vext <;> simp [whiten, predict, div_eq_mul_inv] <;> ring

lemma whiten_inverse (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (x : Vec) :
    predict (unwhiten a b c) (predict (whiten a b c) x) = x := by
  rw [whiten_apply]
  apply vext <;> simp [unwhiten, predict] <;> field_simp <;> ring

lemma tight_of_sums {ι : Type*} [Fintype ι] (x : ι → Vec)
    (h₁ : ∑ i, (x i).1 ^ 2 = 1) (h₂ : ∑ i, (x i).2 ^ 2 = 1)
    (h₃ : ∑ i, (x i).1 * (x i).2 = 0) : tight x := by
  intro u v
  have e : ∀ i, dp u (x i) * dp v (x i) =
      (u.1 * v.1) * (x i).1 ^ 2 + (u.2 * v.2) * (x i).2 ^ 2 +
      (u.1 * v.2 + u.2 * v.1) * ((x i).1 * (x i).2) := by
    intro i
    unfold dp
    ring
  simp only [e, sum_add_distrib, ← mul_sum, h₁, h₂, h₃]
  unfold dp
  ring

lemma sq_sum_zero {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (h : (∑ i, t i ^ 2) = 0) : ∀ i, t i = 0 := by
  intro i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset ι)) => sq_nonneg (t j))).mp h i (mem_univ _))

lemma normalize_col {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (h : 0 < ∑ i, t i ^ 2) : ∑ i, (t i / Real.sqrt (∑ j, t j ^ 2)) ^ 2 = 1 := by
  simp only [div_pow, Real.sq_sqrt h.le, ← sum_div, div_self h.ne']

set_option maxHeartbeats 800000 in
theorem upper_all {n : ℕ} (hn : 0 < n) (D : DataSet n) : upper D := by
  classical
  let f := fun i => (D.x i).1
  let g := fun i => (D.x i).2
  let P := ∑ i, f i ^ 2
  have hp : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
  rcases hp.eq_or_lt with hp0 | hp0
  · have hz := sq_sum_zero f hp0.symm
    apply line_case hn D (0, 1) (by norm_num [sqV]) g
    intro i
    have hi : (D.x i).1 = 0 := hz i
    apply vext <;> simp [g, hi]
  let b := (∑ i, g i * f i) / P
  let t := fun i => g i - b * f i
  let Q := ∑ i, t i ^ 2
  have hq : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  rcases hq.eq_or_lt with hq0 | hq0
  · have hz := sq_sum_zero t hq0.symm
    have hne : ((1, b) : Vec) ≠ 0 := by
      intro he
      have h := congrArg Prod.fst he
      norm_num at h
    obtain ⟨r, u, _, hu, he⟩ := unit_direction _ hne
    apply line_case hn D u hu (fun i => f i * r)
    intro i
    rw [mul_smul, ← he]
    have hi : (D.x i).2 - b * (D.x i).1 = 0 := hz i
    apply vext
    · simp [f]
    · simp only [vs2]
      exact (sub_eq_zero.mp hi).trans (mul_comm _ _)
  let a := Real.sqrt P
  let c := Real.sqrt Q
  have ha : 0 < a := Real.sqrt_pos.mpr hp0
  have hc : 0 < c := Real.sqrt_pos.mpr hq0
  have hcross : ∑ i, f i * t i = 0 := by
    have he : ∀ i, f i * t i = g i * f i - b * f i ^ 2 := by
      intro i
      dsimp only [t]
      ring
    simp only [he, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp0.ne').symm
  refine full_case D (whiten a b c) (unwhiten a b c) (whiten_inverse a b c ha hc) ?_
  apply tight_of_sums
  · simp only [whiten_apply]
    exact normalize_col f hp0
  · simp only [whiten_apply]
    exact normalize_col t hq0
  · simp only [whiten_apply, div_mul_div_comm, ← sum_div]
    change (∑ i, f i * t i) / (a * c) = 0
    rw [hcross, zero_div]


/- Sharpness. The two axes carry equilateral triangles of radius two.
The common signal is (3,0), so omitting an axis costs nine. -/

def spike : DataSet 6 where
  x := ![(1, 0), (1, 0), (1, 0), (0, 1), (0, 1), (0, 1)]
  y := ![(5, 0), (2, Real.sqrt 3), (2, -Real.sqrt 3),
         (5, 0), (2, Real.sqrt 3), (2, -Real.sqrt 3)]

def deltaV (v : Vec) : ℝ := sqV (v - (3, 0))

def axisLoss (a b c : ℝ) (v : Vec) : ℝ :=
  a * sqV (v - (5, 0)) + b * sqV (v - (2, Real.sqrt 3)) +
    c * sqV (v - (2, -Real.sqrt 3))

def targetV (a b c : ℝ) : Vec :=
  (5 * a + 2 * b + 2 * c, Real.sqrt 3 * (b - c))

def used (a : ℝ) : ℕ := if a = 0 then 0 else 1
def used3 (a b c : ℝ) : ℕ := used a + used b + used c

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

set_option maxHeartbeats 800000 in
lemma spike_loss (W : Mat) :
    loss spike W = 4 + (deltaV W.1 + deltaV W.2) / 2 := by
  norm_num [loss, Fin.sum_univ_succ, spike, predict, sqV, deltaV]
  <;> ring_nf
  <;> norm_num [sqrt3_sq]
  <;> ring

lemma spike_opt : lsLoss spike = 4 := by
  let W : Mat := ((3, 0), (3, 0))
  have he : loss spike W = 4 := by
    rw [spike_loss]
    norm_num [W, deltaV, sqV]
  refine (lsLoss_eq spike W ?_).trans he
  intro T
  rw [he, spike_loss]
  have h₁ : 0 ≤ deltaV T.1 := nv _
  have h₂ : 0 ≤ deltaV T.2 := nv _
  linarith

set_option maxHeartbeats 800000 in
lemma axis_diff (a b c : ℝ) (v w : Vec) :
    (a + b + c) * (axisLoss a b c v - axisLoss a b c w) =
      sqV ((a + b + c) • v - targetV a b c) -
      sqV ((a + b + c) • w - targetV a b c) := by
  simp [axisLoss, targetV, sqV] <;> ring

lemma axis_normal (a b c : ℝ) (v : Vec) (hp : 0 < a + b + c)
    (hm : ∀ w, axisLoss a b c v ≤ axisLoss a b c w) :
    (a + b + c) • v = targetV a b c := by
  let w := (a + b + c)⁻¹ • targetV a b c
  have he : (a + b + c) • w = targetV a b c := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have h := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (hm w))
  rw [axis_diff, he, sub_self, nv_zero, sub_zero] at h
  exact sub_eq_zero.mp (nv_eq (le_antisymm h (nv _)))

lemma axis_identity (a b c : ℝ) (v : Vec)
    (h : (a + b + c) • v = targetV a b c) :
    (a + b + c) ^ 2 * deltaV v =
      (2 * a - b - c) ^ 2 + 3 * (b - c) ^ 2 := by
  rw [deltaV, ← nv_scale, smul_sub, h]
  simp [targetV, sqV, mul_pow, sqrt3_sq] <;> ring

lemma count_empty (a b c : ℝ) (h : used3 a b c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold used3 used at h
  split_ifs at h <;> simp_all

lemma count_single (a b c : ℝ) (h : used3 a b c ≤ 1) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  unfold used3 used at h
  split_ifs at h <;> simp_all

lemma count_edge (a b c : ℝ) (h : used3 a b c ≤ 2) : a = 0 ∨ b = 0 ∨ c = 0 := by
  unfold used3 used at h
  split_ifs at h <;> simp_all

set_option maxHeartbeats 800000 in
lemma axis_bound (a b c : ℝ) (v : Vec) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ w, axisLoss a b c v ≤ axisLoss a b c w)
    (hz : axisLoss a b c 0 ≤ axisLoss a b c v → sqV v ≤ 0) :
    (used3 a b c = 0 → 9 ≤ deltaV v) ∧
    (used3 a b c ≤ 1 → 4 ≤ deltaV v) ∧
    (used3 a b c ≤ 2 → 1 ≤ deltaV v) := by
  have hempty : used3 a b c = 0 → 9 ≤ deltaV v := by
    intro he
    obtain ⟨h1, h2, h3⟩ := count_empty a b c he
    have hv := hz (by simp [axisLoss, h1, h2, h3])
    rw [nv_eq (le_antisymm hv (nv _))]
    norm_num [deltaV, sqV]
  refine ⟨hempty, ?_⟩
  by_cases he : used3 a b c = 0
  · have h := hempty he
    exact ⟨fun _ => by linarith only [h], fun _ => by linarith only [h]⟩
  have hp : 0 < a + b + c := by
    by_contra! h
    have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    have h3 : c = 0 := by linarith
    exact he (by simp [used3, used, h1, h2, h3])
  have hs := axis_identity a b c v (axis_normal a b c v hp hm)
  constructor
  · intro hn
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    rw [hs]
    rcases count_single a b c hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring_nf <;> exact le_rfl
  · intro hn
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    rw [hs]
    rcases count_edge a b c hn with ha0 | hb0 | hc0
    · rw [ha0]
      nlinarith only [sq_nonneg (b - c)]
    · rw [hb0]
      nlinarith only [sq_nonneg (a - c)]
    · rw [hc0]
      nlinarith only [sq_nonneg (a - b)]


def extW (S : Finset (Fin 6)) (w : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i ∈ S then w i else 0

lemma sum_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ i : Fin 6, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

lemma spike_train (S : Finset (Fin 6)) (w : Fin 6 → ℝ) (T : Mat) :
    trainLoss spike S w T =
    axisLoss (extW S w 0) (extW S w 1) (extW S w 2) T.1 +
    axisLoss (extW S w 3) (extW S w 4) (extW S w 5) T.2 := by
  have h : trainLoss spike S w T =
      ∑ i, extW S w i * sqV (predict T (spike.x i) - spike.y i) := by
    simp only [extW, ite_mul, zero_mul, Fintype.sum_ite_mem, trainLoss]
  have h0 : spike.x 0 = (1, 0) ∧ spike.y 0 = (5, 0) := ⟨rfl, rfl⟩
  have h1 : spike.x 1 = (1, 0) ∧ spike.y 1 = (2, Real.sqrt 3) := ⟨rfl, rfl⟩
  have h2 : spike.x 2 = (1, 0) ∧ spike.y 2 = (2, -Real.sqrt 3) := ⟨rfl, rfl⟩
  have h3 : spike.x 3 = (0, 1) ∧ spike.y 3 = (5, 0) := ⟨rfl, rfl⟩
  have h4 : spike.x 4 = (0, 1) ∧ spike.y 4 = (2, Real.sqrt 3) := ⟨rfl, rfl⟩
  have h5 : spike.x 5 = (0, 1) ∧ spike.y 5 = (2, -Real.sqrt 3) := ⟨rfl, rfl⟩
  rw [h, sum_fin6, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  dsimp only [predict, axisLoss]
  simp only [one_smul, zero_smul, add_zero, zero_add]
  ring

lemma spike_count (S : Finset (Fin 6)) (w : Fin 6 → ℝ) (ha : admissible S w) :
    used3 (extW S w 0) (extW S w 1) (extW S w 2) +
    used3 (extW S w 3) (extW S w 4) (extW S w 5) ≤ 3 := by
  have h : (∑ i, used (extW S w i)) ≤ 3 := by
    calc
      _ ≤ ∑ i : Fin 6, if i ∈ S then (1 : ℕ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ S
        · rw [if_pos hi, used]
          split <;> omega
        · simp [extW, hi, used]
      _ = S.card := by rw [Fintype.sum_ite_mem]; simp
      _ ≤ 3 := ha.1
  rw [sum_fin6] at h
  unfold used3
  omega

set_option maxHeartbeats 800000 in
lemma spike_sharp (S : Finset (Fin 6)) (w : Fin 6 → ℝ) (W : Mat)
    (ha : admissible S w) (hm : minNormLS spike S w W) :
    13 / 8 * lsLoss spike ≤ loss spike W := by
  let q := extW S w
  let f := axisLoss (q 0) (q 1) (q 2)
  let g := axisLoss (q 3) (q 4) (q 5)
  have hp : ∀ i, 0 ≤ q i := by
    intro i
    dsimp only [q, extW]
    split
    · exact ha.2.1 i ‹i ∈ S›
    · exact le_rfl
  have hl : ∀ T : Mat, trainLoss spike S w T = f T.1 + g T.2 := spike_train S w
  have hmin : ∀ T : Mat, f W.1 + g W.2 ≤ f T.1 + g T.2 := by
    intro T
    simpa only [hl] using hm.1 T
  have hnorm : ∀ T : Mat, f T.1 + g T.2 ≤ f W.1 + g W.2 →
      sqV W.1 + sqV W.2 ≤ sqV T.1 + sqV T.2 := by
    intro T hT
    apply hm.2 T
    intro V
    rw [hl, hl]
    exact hT.trans (hmin V)
  have h₁ : ∀ z, f W.1 ≤ f z := by
    intro z
    have h : f W.1 + g W.2 ≤ f z + g W.2 := hmin (z, W.2)
    linarith only [h]
  have h₂ : ∀ z, g W.2 ≤ g z := by
    intro z
    have h : f W.1 + g W.2 ≤ f W.1 + g z := hmin (W.1, z)
    linarith only [h]
  have h₃ : f 0 ≤ f W.1 → sqV W.1 ≤ 0 := by
    intro h
    have h' : sqV W.1 + sqV W.2 ≤ sqV 0 + sqV W.2 :=
      hnorm (0, W.2) (add_le_add h le_rfl)
    rw [nv_zero] at h'
    linarith only [h']
  have h₄ : g 0 ≤ g W.2 → sqV W.2 ≤ 0 := by
    intro h
    have h' : sqV W.1 + sqV W.2 ≤ sqV W.1 + sqV 0 :=
      hnorm (W.1, 0) (add_le_add le_rfl h)
    rw [nv_zero] at h'
    linarith only [h']
  let k := used3 (q 0) (q 1) (q 2)
  let l := used3 (q 3) (q 4) (q 5)
  have hc : k + l ≤ 3 := spike_count S w ha
  obtain ⟨h10, h11, h12⟩ := axis_bound (q 0) (q 1) (q 2) W.1 (hp 0) (hp 1) (hp 2) h₁ h₃
  obtain ⟨h20, h21, h22⟩ := axis_bound (q 3) (q 4) (q 5) W.2 (hp 3) (hp 4) (hp 5) h₂ h₄
  have hv₁ : 0 ≤ deltaV W.1 := nv _
  have hv₂ : 0 ≤ deltaV W.2 := nv _
  rw [spike_opt, spike_loss]
  rcases (show k = 0 ∨ l = 0 ∨ (k ≤ 1 ∧ l ≤ 2) ∨ (k ≤ 2 ∧ l ≤ 1) by omega) with
    h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · linarith only [h10 h, hv₂]
  · linarith only [h20 h, hv₁]
  · linarith only [h11 h, h22 h']
  · linarith only [h12 h, h21 h']

end OMA.S_g_weighted_data_selection_2_2_3

/-- The upper bound in the infimum sense, and a sharp dataset. The upper
bound also gives infimum zero when the optimal full loss is zero. -/
theorem OMA.solution : type_of% @OMA.S_g_weighted_data_selection_2_2_3.main := by
  open OMA.S_g_weighted_data_selection_2_2_3 in
  constructor
  · intro n hn D ε hε
    obtain ⟨W, ⟨S, w, ha, hm⟩, h⟩ := upper_all hn D
    exact ⟨S, w, W, ha, hm, h.trans (le_add_of_nonneg_right hε.le)⟩
  · exact ⟨6, by norm_num, spike, by rw [spike_opt]; norm_num, spike_sharp⟩

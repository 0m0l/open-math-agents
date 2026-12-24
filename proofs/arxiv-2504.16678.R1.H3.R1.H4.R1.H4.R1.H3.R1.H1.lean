import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
The top product of balanced masses is the same at a generic point and at its negative.

The top product is constant along a segment that meets the walls one at a time. At a wall, the
sum over the slot that leaves the wall is a determinant applied to the balance relation.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.S_arxiv_2504_16678 Topology Filter

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

noncomputable def topProduct {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i))

/-- The determinant as a linear function of one row. -/
noncomputable def phi {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (i : Fin n) :
    Space n →ₗ[ℝ] ℝ where
  toFun v := ((rows u f).updateRow i v).det
  map_add' v w := Matrix.det_updateRow_add _ i v w
  map_smul' r v := by simpa using Matrix.det_updateRow_smul (rows u f) i r v

/-- One on nonnegative numbers, minus one on negative numbers. -/
noncomputable def sg0 (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

/-- The sign of a coordinate, with a convention on the walls. -/
noncomputable def sg {n : ℕ} {ι : Type} (u : ι → Space n) (x : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  sg0 (phi u f i x) * sg0 (rows u f).det

noncomputable def T {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (w : Fin n → Space n → ℝ)
    (x : Space n) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| * ∏ i : Fin n, w i (sg u x f i • u (f i))

lemma sg0_mul {b d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) : sg0 (b * d) * sg0 d = sg0 b := by
  unfold sg0
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hd with hd | hd
  · have := mul_pos_of_neg_of_neg hb hd
    rw [if_pos this.le, if_neg (not_le.2 hd), if_neg (not_le.2 hb)]; norm_num
  · have := mul_neg_of_neg_of_pos hb hd
    rw [if_neg (not_le.2 this), if_pos hd.le, if_neg (not_le.2 hb)]; norm_num
  · have := mul_neg_of_pos_of_neg hb hd
    rw [if_neg (not_le.2 this), if_neg (not_le.2 hd), if_pos hb.le]; norm_num
  · have := mul_pos hb hd
    rw [if_pos this.le, if_pos hd.le, if_pos hb.le]; norm_num

lemma sign_mul_eq {b d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) : Real.sign (b * d) = sg0 b * sg0 d := by
  unfold sg0
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hd with hd | hd
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hb hd), if_neg (not_le.2 hd),
      if_neg (not_le.2 hb)]; norm_num
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hb hd), if_pos hd.le, if_neg (not_le.2 hb)]
    norm_num
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hb hd), if_neg (not_le.2 hd), if_pos hb.le]
    norm_num
  · rw [Real.sign_of_pos (mul_pos hb hd), if_pos hd.le, if_pos hb.le]; norm_num

lemma topProduct_eq_T {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (hξ : generic u ξ) (l : List (Space n → ℝ)) :
    topProduct u ξ l = T u (fun i => l.getD i.val 0) ξ := by
  unfold topProduct T
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hd : (rows u f).det = 0
  · simp [hd]
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : vsign u ξ f i = sg u ξ f i := sign_mul_eq (hξ f i hd) hd
    rw [h]

lemma phi_update {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (i : Fin n) (c : ι)
    (x : Space n) : phi u (Function.update f i c) i x = phi u f i x := by
  show ((rows u (Function.update f i c)).updateRow i x).det = ((rows u f).updateRow i x).det
  congr 1
  ext a b
  by_cases h : a = i
  · subst h; simp
  · simp [Matrix.updateRow_ne h, rows, Function.update_of_ne h]

lemma det_update {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (i : Fin n) (c : ι) :
    (rows u (Function.update f i c)).det = phi u f i (u c) := by
  show _ = ((rows u f).updateRow i (u c)).det
  congr 1
  ext a b
  by_cases h : a = i
  · subst h; simp [rows]
  · simp [Matrix.updateRow_ne h, rows, Function.update_of_ne h]

lemma sum_fiber {n : ℕ} {ι : Type} [Fintype ι] (i : Fin n) (G : (Fin n → ι) → ℝ)
    (h : ∀ f, ∑ c, G (Function.update f i c) = 0) : ∑ f, G f = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with he | ⟨⟨c0⟩⟩
  · haveI : IsEmpty (Fin n → ι) := ⟨fun f => he.elim (f i)⟩
    simp
  rw [← (Equiv.funSplitAt i ι).symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← h ((Equiv.funSplitAt i ι).symm (c0, r))]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]

/-- On a wall the signs of the other coordinates do not depend on the vector off the wall. -/
lemma sg_indep {n : ℕ} {ι : Type} (u : ι → Space n) (x : Space n) (f : Fin n → ι) (i j : Fin n)
    (c c0 : ι) (h0 : phi u f i x = 0) (hc0 : phi u f i (u c0) ≠ 0) (hc : phi u f i (u c) ≠ 0)
    (hj : phi u (Function.update f i c0) j x ≠ 0) :
    sg u x (Function.update f i c) j = sg u x (Function.update f i c0) j := by
  classical
  set M := rows u (Function.update f i c0) with hM
  have hdet : M.det ≠ 0 := by rw [hM, det_update]; exact hc0
  have hdet' : (rows u (Function.update f i c)).det ≠ 0 := by rw [det_update]; exact hc
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ, x = ∑ k, b k • M k := by
    refine ⟨Matrix.vecMul x M⁻¹, ?_⟩
    rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.vecMul_one]
  have e1 : ∀ m, phi u (Function.update f i c0) m x = b m * M.det := by
    intro m
    show (M.updateRow m x).det = _
    rw [hb, Matrix.det_updateRow_sum, smul_eq_mul]
  have hbi : b i = 0 := by
    have := e1 i
    rw [phi_update, h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hdet
  have hb' : x = ∑ k, b k • (rows u (Function.update f i c)) k := by
    rw [hb]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, hbi, zero_smul, zero_smul]
    · congr 1
      funext a
      simp [hM, rows, Function.update_of_ne hk]
  have e2 : phi u (Function.update f i c) j x = b j * (rows u (Function.update f i c)).det := by
    show ((rows u (Function.update f i c)).updateRow j x).det = _
    conv_lhs => rw [hb']
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hbj : b j ≠ 0 := fun h => hj (by rw [e1, h, zero_mul])
  unfold sg
  rw [e1, e2, sg0_mul hbj hdet', ← hM, sg0_mul hbj hdet]

/-- The jump of one slot at a wall. -/
noncomputable def jump {n : ℕ} {ι : Type} (u : ι → Space n) (w : Fin n → Space n → ℝ)
    (x0 x : Space n) (i : Fin n) (f : Fin n → ι) : ℝ := by
  classical
  exact if (rows u f).det ≠ 0 ∧ phi u f i x0 = 0 then
    |(rows u f).det| * ((w i (sg u x f i • u (f i)) - w i (sg u x0 f i • u (f i))) *
      ∏ j ∈ Finset.univ.erase i, w j (sg u x0 f j • u (f j))) else 0

lemma abs_jump (d s : ℝ) (hs : ¬ 0 ≤ s) {n : ℕ} (w : Space n → ℝ) (v : Space n) :
    |d| * (w ((sg0 s * sg0 d) • v) - w ((sg0 0 * sg0 d) • v)) = -(d * (w v - w (-v))) := by
  have h1 : sg0 s = -1 := if_neg hs
  have h2 : sg0 0 = 1 := if_pos le_rfl
  rw [h1, h2]
  by_cases hd : 0 ≤ d
  · have h3 : sg0 d = 1 := if_pos hd
    rw [h3, abs_of_nonneg hd]
    simp only [mul_one, one_smul, neg_smul]
    ring
  · have h3 : sg0 d = -1 := if_neg hd
    rw [h3, abs_of_neg (not_le.1 hd)]
    simp only [mul_neg, mul_one, neg_neg, one_smul, neg_smul]
    ring

lemma jump_sum {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (w : Fin n → Space n → ℝ)
    (hw : ∀ i, ∑ j, (w i (u j) - w i (-u j)) • u j = 0) (x0 x : Space n)
    (hA : ∀ f, (rows u f).det ≠ 0 → ∀ i j, i ≠ j → phi u f i x0 = 0 → phi u f j x0 ≠ 0)
    (i : Fin n) : ∑ f, jump u w x0 x i f = 0 := by
  classical
  refine sum_fiber i _ fun f => ?_
  by_cases h0 : phi u f i x0 = 0
  swap
  · refine Finset.sum_eq_zero fun c _ => ?_
    unfold jump
    rw [if_neg]
    rw [phi_update]
    exact fun h => h0 h.2
  by_cases hall : ∀ c, phi u f i (u c) = 0
  · refine Finset.sum_eq_zero fun c _ => ?_
    unfold jump
    rw [if_neg]
    rw [det_update]
    exact fun h => h.1 (hall c)
  push Not at hall
  obtain ⟨c0, hc0⟩ := hall
  set K := ∏ j ∈ Finset.univ.erase i, w j (sg u x0 (Function.update f i c0) j • u (f j)) with hK
  have key : ∀ c, jump u w x0 x i (Function.update f i c) =
      if 0 ≤ phi u f i x then 0 else
        -(phi u f i ((w i (u c) - w i (-u c)) • u c)) * K := by
    intro c
    by_cases hc : phi u f i (u c) = 0
    · unfold jump
      rw [if_neg (by rw [det_update]; exact fun h => h.1 hc)]
      simp [hc]
    · have hprod : ∏ j ∈ Finset.univ.erase i,
          w j (sg u x0 (Function.update f i c) j • u (Function.update f i c j)) = K := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hne : phi u (Function.update f i c0) j x0 ≠ 0 :=
          hA _ (by rw [det_update]; exact hc0) i j hji.symm (by rw [phi_update]; exact h0)
        rw [sg_indep u x0 f i j c c0 h0 hc0 hc hne, Function.update_of_ne hji]
      unfold jump
      rw [if_pos ⟨by rw [det_update]; exact hc, by rw [phi_update]; exact h0⟩, hprod]
      unfold sg
      rw [phi_update, phi_update, det_update, h0, Function.update_self]
      by_cases hx : 0 ≤ phi u f i x
      · have h1 : sg0 (phi u f i x) = 1 := if_pos hx
        have h2 : sg0 0 = 1 := if_pos le_rfl
        rw [if_pos hx, h1, h2, sub_self, zero_mul, mul_zero]
      · rw [if_neg hx, ← mul_assoc, abs_jump _ _ hx, map_smul, smul_eq_mul]
        ring
  simp only [key]
  by_cases hx : 0 ≤ phi u f i x
  · simp [hx]
  · simp only [if_neg hx]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← map_sum, hw i, map_zero, neg_zero, zero_mul]

lemma T_wall {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (w : Fin n → Space n → ℝ)
    (hw : ∀ i, ∑ j, (w i (u j) - w i (-u j)) • u j = 0) (x0 x : Space n)
    (hA : ∀ f, (rows u f).det ≠ 0 → ∀ i j, i ≠ j → phi u f i x0 = 0 → phi u f j x0 ≠ 0)
    (hB : ∀ f i, phi u f i x0 ≠ 0 → sg0 (phi u f i x) = sg0 (phi u f i x0)) :
    T u w x = T u w x0 := by
  classical
  rw [← sub_eq_zero]
  unfold T
  rw [← Finset.sum_sub_distrib]
  have h : ∀ f : Fin n → ι, |(rows u f).det| * ∏ i : Fin n, w i (sg u x f i • u (f i)) -
      |(rows u f).det| * ∏ i : Fin n, w i (sg u x0 f i • u (f i)) =
      ∑ i, jump u w x0 x i f := by
    intro f
    by_cases hd : (rows u f).det = 0
    · simp [hd, jump]
    have hs : ∀ j, phi u f j x0 ≠ 0 → sg u x f j = sg u x0 f j := fun j hj => by
      unfold sg; rw [hB f j hj]
    by_cases hex : ∃ i, phi u f i x0 = 0
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → phi u f j x0 ≠ 0 := fun j hji => hA f hd i j hji.symm hi
      rw [Finset.sum_eq_single i (fun j _ hji => by
        unfold jump; rw [if_neg fun h => hj j hji h.2]) (fun h => absurd (Finset.mem_univ i) h)]
      unfold jump
      rw [if_pos ⟨hd, hi⟩, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => w j (sg u x0 f j • u (f j))) (Finset.mem_univ i)]
      have hp : ∏ j ∈ Finset.univ.erase i, w j (sg u x f j • u (f j)) =
          ∏ j ∈ Finset.univ.erase i, w j (sg u x0 f j • u (f j)) :=
        Finset.prod_congr rfl fun j hj' => by rw [hs j (hj j (Finset.ne_of_mem_erase hj'))]
      rw [hp]
      ring
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => by unfold jump; rw [if_neg fun h => hex i h.2]]
      rw [sub_eq_zero]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [hs j (hex j)]
  rw [Finset.sum_congr rfl fun f _ => h f, Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => jump_sum u w hw x0 x hA i

lemma T_segment {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (w : Fin n → Space n → ℝ)
    (hw : ∀ i, ∑ j, (w i (u j) - w i (-u j)) • u j = 0) (ξ ζ : Space n)
    (hξ : ∀ f i, (rows u f).det ≠ 0 → phi u f i ξ ≠ 0)
    (hz : ∀ f, (rows u f).det ≠ 0 → ∀ i j, i ≠ j →
      phi u f i ξ * phi u f j ζ - phi u f j ξ * phi u f i ζ ≠ 0) :
    T u w ξ = T u w ζ := by
  have hphi : ∀ f i (t : ℝ), phi u f i (ξ + t • (ζ - ξ)) =
      phi u f i ξ + t * (phi u f i ζ - phi u f i ξ) := by
    intro f i t
    rw [map_add, map_smul, map_sub, smul_eq_mul]
  have hloc : IsLocallyConstant fun t : ℝ => T u w (ξ + t • (ζ - ξ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t0
    have hev : ∀ᶠ t in 𝓝 t0, ∀ (f : Fin n → ι) (i : Fin n),
        phi u f i (ξ + t0 • (ζ - ξ)) ≠ 0 →
        sg0 (phi u f i (ξ + t • (ζ - ξ))) = sg0 (phi u f i (ξ + t0 • (ζ - ξ))) := by
      rw [eventually_all]
      intro f
      rw [eventually_all]
      intro i
      have hcont : Continuous fun t : ℝ => phi u f i (ξ + t • (ζ - ξ)) := by
        simp only [hphi]
        fun_prop
      by_cases h : phi u f i (ξ + t0 • (ζ - ξ)) = 0
      · exact Eventually.of_forall fun t h' => absurd h h'
      rcases lt_or_gt_of_ne h with h' | h'
      · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h'] with t ht _
        unfold sg0
        rw [if_neg (not_le.2 ht), if_neg (not_le.2 h')]
      · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt h'] with t ht _
        unfold sg0
        rw [if_pos (le_of_lt ht), if_pos (le_of_lt h')]
    filter_upwards [hev] with t ht
    refine T_wall u w hw _ _ (fun f hd i j hij h1 h2 => ?_) ht
    rw [hphi] at h1 h2
    have h3 : t0 * (phi u f i ξ * phi u f j ζ - phi u f j ξ * phi u f i ζ) = 0 := by
      linear_combination phi u f i ξ * h2 - phi u f j ξ * h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4, zero_mul, add_zero] at h1
      exact hξ f i hd h1
    · exact hz f hd i j hij h4
  have h := hloc.apply_eq_of_preconnectedSpace 0 1
  simpa using h

lemma phi_self {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (i : Fin n) :
    phi u f i (u (f i)) = (rows u f).det := by
  rw [← det_update, Function.update_eq_self]

lemma phi_other {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) (i j : Fin n) (h : i ≠ j) :
    phi u f i (u (f j)) = 0 := by
  rw [← det_update]
  refine Matrix.det_zero_of_row_eq h ?_
  funext a
  simp [rows, Function.update_of_ne h.symm]

lemma exists_point {n : ℕ} {ι : Type} [Finite ι] (u : ι → Space n) (ξ : Space n)
    (hξ : ∀ f i, (rows u f).det ≠ 0 → phi u f i ξ ≠ 0) :
    ∃ ζ, ∀ f, (rows u f).det ≠ 0 → ∀ i j, i ≠ j →
      phi u f i ξ * phi u f j ζ - phi u f j ξ * phi u f i ζ ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : (Fin n → ι) × Fin n × Fin n // (rows u p.1).det ≠ 0 ∧ p.2.1 ≠ p.2.2} =>
      (phi u p.1.1 p.1.2.1 ξ • phi u p.1.1 p.1.2.2 - phi u p.1.1 p.1.2.2 ξ • phi u p.1.1 p.1.2.1 :
        Space n →ₗ[ℝ] ℝ))
    (fun p => ⟨u (p.1.1 p.1.2.2), by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [phi_self, phi_other u _ _ _ p.2.2, mul_zero, sub_zero]
      exact mul_ne_zero (hξ _ _ p.2.1) p.2.1⟩)
  exact ⟨ζ, fun f hd i j hij => by simpa using hζ ⟨(f, i, j), hd, hij⟩⟩

theorem result (n : ℕ) (ι : Type) [Fintype ι] (u : ι → Space n) (ξ : Space n) (hξ : generic u ξ)
    (l : List (Space n → ℝ)) (hl : l.length = n)
    (hb : ∀ w ∈ l, ∑ j, (w (u j) - w (-u j)) • u j = 0) :
    topProduct u (-ξ) l = topProduct u ξ l := by
  have hp : ∀ f i, (rows u f).det ≠ 0 → phi u f i ξ ≠ 0 := fun f i h => hξ f i h
  have hn : ∀ f i, (rows u f).det ≠ 0 → phi u f i (-ξ) ≠ 0 := fun f i h => by
    rw [map_neg]; exact neg_ne_zero.2 (hp f i h)
  have hw : ∀ i : Fin n, ∑ j, ((l.getD i.val 0) (u j) - (l.getD i.val 0) (-u j)) • u j = 0 := by
    intro i
    have hi : i.val < l.length := by rw [hl]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact hb _ (List.getElem_mem hi)
  obtain ⟨ζ, hζ⟩ := exists_point u ξ hp
  rw [topProduct_eq_T u ξ hξ l, topProduct_eq_T u (-ξ) (fun f i h => hn f i h) l,
    T_segment u _ hw ξ ζ hp hζ]
  refine T_segment u _ hw (-ξ) ζ hn fun f hd i j hij h => hζ f hd i j hij ?_
  rw [map_neg, map_neg] at h
  linear_combination -h

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro n ι _ u ξ hξ l hl hb
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.result n ι u ξ hξ l hl hb

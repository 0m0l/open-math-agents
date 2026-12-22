import OMAStatements.S_mo_368555

open OMA.S_mo_368555 Finset

namespace OMA.P_mo_368555

def vZ : Fin 9 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![-1, -1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 2, -1]
  | 5 => ![0, 1, 1]
  | 6 => ![-1, 0, 2]
  | 7 => ![0, 1, -1]
  | 8 => ![-1, 0, -1]

def coneIdx : Fin 14 → Fin 3 → Fin 9
  | 0 => ![1, 0, 5]
  | 1 => ![3, 0, 5]
  | 2 => ![0, 2, 3]
  | 3 => ![1, 2, 5]
  | 4 => ![0, 1, 4]
  | 5 => ![7, 0, 8]
  | 6 => ![2, 0, 8]
  | 7 => ![4, 0, 7]
  | 8 => ![7, 1, 8]
  | 9 => ![2, 1, 8]
  | 10 => ![4, 1, 7]
  | 11 => ![3, 2, 6]
  | 12 => ![3, 5, 6]
  | 13 => ![2, 5, 6]

def coneSet (k : Fin 14) : Finset (Fin 9) :=
  {coneIdx k 0, coneIdx k 1, coneIdx k 2}

def C0 : Finset (Finset (Fin 9)) :=
  Finset.univ.image coneSet

def uZ : Fin 14 → Fin 3 → Fin 3 → ℤ
  | 0 => ![![0, 1, -1], ![1, 0, 0], ![0, 0, 1]]
  | 1 => ![![0, -1, 1], ![1, 0, 0], ![0, 1, 0]]
  | 2 => ![![1, -1, 0], ![0, -1, 0], ![0, 0, 1]]
  | 3 => ![![-1, 1, -1], ![-1, 0, 0], ![0, 0, 1]]
  | 4 => ![![1, 0, 1], ![0, 1, 2], ![0, 0, -1]]
  | 5 => ![![0, 1, 0], ![1, -1, -1], ![0, -1, -1]]
  | 6 => ![![0, -1, 0], ![1, -1, -1], ![0, 0, -1]]
  | 7 => ![![0, 1, 1], ![1, -1, -1], ![0, -1, -2]]
  | 8 => ![![1, 0, -1], ![-1, 1, 1], ![-1, 0, 0]]
  | 9 => ![![-1, 0, 1], ![-1, 1, 1], ![0, 0, -1]]
  | 10 => ![![1, 0, 0], ![-1, 1, 1], ![-1, 0, -1]]
  | 11 => ![![2, -2, 1], ![0, -1, 0], ![-1, 1, 0]]
  | 12 => ![![2, -1, 1], ![0, 1, 0], ![-1, 0, 0]]
  | 13 => ![![-2, 1, -1], ![-2, 2, -1], ![1, -1, 1]]

def aZ : Fin 9 → ℤ := ![4, 0, 0, 2, 5, 0, 1, 2, 1]

def mZ : Fin 14 → Fin 3 → ℤ :=
  ![![-4, 0, 0], ![-4, 2, -2], ![-4, 4, -2], ![0, 0, 0], ![-4, 0, 1], ![-4, 3, 5],
    ![-4, 4, 5], ![-4, 1, 3], ![-1, 0, 2], ![0, 0, 1], ![-3, 0, 2], ![-3, 3, -2],
    ![-3, 2, -2], ![-1, 1, -1]]

def nbr : Fin 14 → Fin 3 → Fin 14 :=
  ![![1, 3, 4], ![0, 12, 2], ![11, 1, 6], ![13, 0, 9], ![10, 7, 0], ![6, 8, 7],
    ![5, 9, 2], ![5, 10, 4], ![9, 5, 10], ![8, 6, 3], ![8, 7, 4], ![13, 12, 2],
    ![13, 11, 1], ![12, 11, 3]]

def lam : Fin 14 → Fin 3 → ℤ :=
  ![![2, 4, 1], ![2, 1, 2], ![1, 2, 7], ![1, 4, 1], ![1, 1, 1], ![1, 3, 2],
    ![1, 4, 7], ![2, 1, 1], ![1, 3, 2], ![1, 4, 1], ![2, 1, 1], ![1, 1, 1],
    ![1, 1, 1], ![1, 1, 1]]

def pcSet : Fin 20 → Finset (Fin 9) :=
  ![{0, 6}, {1, 3}, {1, 6}, {2, 4}, {2, 7}, {3, 4}, {3, 7}, {3, 8}, {4, 5}, {4, 6},
    {4, 8}, {5, 7}, {5, 8}, {6, 7}, {6, 8}, {0, 1, 2}, {0, 1, 7}, {0, 1, 8}, {0, 2, 5}, {2, 3, 5}]

def pcCone : Fin 20 → Fin 14 :=
  ![1, 0, 3, 5, 5, 0, 0, 3, 0, 0, 5, 0, 3, 3, 3, 0, 4, 5, 1, 11]

def pcCoeff : Fin 20 → Fin 9 → ℤ :=
  ![![0, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 3, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 2, 0],
    ![0, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 0, 0, 0],
    ![0, 1, 2, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0]]

def pcRel : Fin 20 → Fin 9 → ℤ :=
  ![![1, 0, 0, -2, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 0, -1, 0, 0, 0],
    ![0, 1, -1, 0, 0, -2, 1, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, -1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1, -1],
    ![-1, -2, 0, 1, 1, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 0, 0, 1, 0],
    ![0, -1, -1, 1, 0, 0, 0, 0, 1],
    ![-1, -3, 0, 0, 1, 1, 0, 0, 0],
    ![0, -1, 0, 0, 1, -1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, -2, 1],
    ![0, -2, 0, 0, 0, 1, 0, 1, 0],
    ![0, -2, -1, 0, 0, 1, 0, 0, 1],
    ![0, -1, -1, 0, 0, -1, 1, 1, 0],
    ![0, -1, -2, 0, 0, -1, 1, 0, 1],
    ![1, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, -1, 0, 0, 1, 0],
    ![1, 1, 0, 0, 0, 0, 0, -1, 1],
    ![1, 0, 1, -1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 1, -1, 0, 0]]

def qZ : Fin 9 → ℤ := ![0, -2, -1, -1, 1, 0, 1, -1, 1]

def aR : Fin 9 → ℝ := fun i => (aZ i : ℝ)
def mR (k : Fin 14) : Fin 3 → ℝ := fun j => (mZ k j : ℝ)
def uR (k : Fin 14) (r : Fin 3) : Fin 3 → ℝ := fun j => (uZ k r j : ℝ)
def pcRelR (p : Fin 20) : Fin 9 → ℝ := fun i => (pcRel p i : ℝ)
def qR : Fin 9 → ℝ := fun i => (qZ i : ℝ)

def faceZ (x : Fin 9 → ℤ) : ℤ := x 0 + x 2 + x 3 + x 4 + x 6 + x 7 + x 8
def faceR (x : Fin 9 → ℝ) : ℝ := x 0 + x 2 + x 3 + x 4 + x 6 + x 7 + x 8

lemma vZ_inj : Function.Injective vZ := by decide

lemma coneSet_card : ∀ k : Fin 14, (coneSet k).card = 3 := by decide

lemma coneIdx_inj : ∀ k : Fin 14, Function.Injective (coneIdx k) := by decide

lemma ray_mem_coneSet : ∀ i : Fin 9, ∃ k : Fin 14, i ∈ coneSet k := by decide

lemma dual_ortho :
    ∀ k : Fin 14, ∀ r s : Fin 3,
      (∑ j : Fin 3, uZ k r j * vZ (coneIdx k s) j) = if r = s then 1 else 0 := by
  decide

lemma dual_recon :
    ∀ k : Fin 14, ∀ i j : Fin 3,
      (∑ r : Fin 3, uZ k r i * vZ (coneIdx k r) j) = if i = j then 1 else 0 := by
  decide

lemma nbr_eq :
    ∀ k : Fin 14, ∀ r j : Fin 3, mZ (nbr k r) j - mZ k j = lam k r * uZ k r j := by
  decide

lemma lam_pos : ∀ k : Fin 14, ∀ r : Fin 3, 0 < lam k r := by decide

lemma proj_eq_Z :
    ∀ k : Fin 14, ∀ i : Fin 9, i ∈ coneSet k → (∑ j : Fin 3, mZ k j * vZ i j) = -aZ i := by
  decide

lemma proj_lt_Z :
    ∀ k : Fin 14, ∀ i : Fin 9, i ∉ coneSet k → -aZ i < ∑ j : Fin 3, mZ k j * vZ i j := by
  decide

lemma pcCoeff_nonneg : ∀ p : Fin 20, ∀ j : Fin 9, 0 ≤ pcCoeff p j := by decide

lemma pcCoeff_supp :
    ∀ p : Fin 20, ∀ j : Fin 9, j ∉ coneSet (pcCone p) → pcCoeff p j = 0 := by
  decide

lemma pcCoeff_sum :
    ∀ p : Fin 20, ∀ d : Fin 3,
      (∑ i ∈ pcSet p, vZ i d) = ∑ j : Fin 9, pcCoeff p j * vZ j d := by
  decide

lemma pcRel_eq :
    ∀ p : Fin 20, ∀ i : Fin 9,
      pcRel p i = (if i ∈ pcSet p then 1 else 0) - pcCoeff p i := by
  decide

lemma pcRel_face_nonneg : ∀ p : Fin 20, 0 ≤ faceZ (pcRel p) := by decide

lemma pcRel_face_even : ∀ p : Fin 20, faceZ (pcRel p) = 0 → pcRel p 3 % 2 = 0 := by decide

lemma pc2_classify :
    ∀ a b : Fin 9, a < b →
      (¬ ∃ k : Fin 14, a ∈ coneSet k ∧ b ∈ coneSet k) →
      ∃ p : Fin 20, ({a, b} : Finset (Fin 9)) = pcSet p := by
  decide

lemma pc3_classify :
    ∀ a b c : Fin 9, a < b → b < c →
      (¬ ∃ k : Fin 14, a ∈ coneSet k ∧ b ∈ coneSet k ∧ c ∈ coneSet k) →
      (∃ k : Fin 14, a ∈ coneSet k ∧ b ∈ coneSet k) →
      (∃ k : Fin 14, a ∈ coneSet k ∧ c ∈ coneSet k) →
      (∃ k : Fin 14, b ∈ coneSet k ∧ c ∈ coneSet k) →
      ∃ p : Fin 20, ({a, b, c} : Finset (Fin 9)) = pcSet p := by
  decide

lemma pc4_none :
    ∀ k : Fin 14, ∀ x : Fin 9, x ∉ coneSet k →
      ¬ (∀ y ∈ coneSet k, ∃ k' : Fin 14, (insert x (coneSet k)).erase y ⊆ coneSet k') := by
  decide

lemma pc0_prim : IsPrimitiveCollection C0 (pcSet 0) := by
  constructor
  · intro ⟨σ, hσ, hsub⟩
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    revert k hsub
    decide
  · intro Q hQ
    have hcard : Q.card < 2 := by
      have h1 : (pcSet 0).card = 2 := by decide
      linarith [Finset.card_lt_card hQ]
    interval_cases h : Q.card
    · exact ⟨coneSet 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [Finset.card_eq_zero.mp h]⟩
    · rcases Finset.card_eq_one.mp h with ⟨a, rfl⟩
      rcases ray_mem_coneSet a with ⟨k, hk⟩
      exact ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.singleton_subset_iff.mpr hk⟩

lemma pc8_prim : IsPrimitiveCollection C0 (pcSet 8) := by
  constructor
  · intro ⟨σ, hσ, hsub⟩
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    revert k hsub
    decide
  · intro Q hQ
    have hcard : Q.card < 2 := by
      have h1 : (pcSet 8).card = 2 := by decide
      linarith [Finset.card_lt_card hQ]
    interval_cases h : Q.card
    · exact ⟨coneSet 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [Finset.card_eq_zero.mp h]⟩
    · rcases Finset.card_eq_one.mp h with ⟨a, rfl⟩
      rcases ray_mem_coneSet a with ⟨k, hk⟩
      exact ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.singleton_subset_iff.mpr hk⟩

lemma pc10_prim : IsPrimitiveCollection C0 (pcSet 10) := by
  constructor
  · intro ⟨σ, hσ, hsub⟩
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    revert k hsub
    decide
  · intro Q hQ
    have hcard : Q.card < 2 := by
      have h1 : (pcSet 10).card = 2 := by decide
      linarith [Finset.card_lt_card hQ]
    interval_cases h : Q.card
    · exact ⟨coneSet 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [Finset.card_eq_zero.mp h]⟩
    · rcases Finset.card_eq_one.mp h with ⟨a, rfl⟩
      rcases ray_mem_coneSet a with ⟨k, hk⟩
      exact ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.singleton_subset_iff.mpr hk⟩

lemma pc14_prim : IsPrimitiveCollection C0 (pcSet 14) := by
  constructor
  · intro ⟨σ, hσ, hsub⟩
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    revert k hsub
    decide
  · intro Q hQ
    have hcard : Q.card < 2 := by
      have h1 : (pcSet 14).card = 2 := by decide
      linarith [Finset.card_lt_card hQ]
    interval_cases h : Q.card
    · exact ⟨coneSet 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [Finset.card_eq_zero.mp h]⟩
    · rcases Finset.card_eq_one.mp h with ⟨a, rfl⟩
      rcases ray_mem_coneSet a with ⟨k, hk⟩
      exact ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.singleton_subset_iff.mpr hk⟩

lemma proj_eq_R (k : Fin 14) (i : Fin 9) (hi : i ∈ coneSet k) :
    dot (mR k) (vecR vZ i) = -aR i := by
  unfold dot mR vecR aR
  have h := congr_arg (fun z : ℤ => (z : ℝ)) (proj_eq_Z k i hi)
  simpa using h

lemma proj_lt_R (k : Fin 14) (i : Fin 9) (hi : i ∉ coneSet k) :
    -aR i < dot (mR k) (vecR vZ i) := by
  unfold dot mR vecR aR
  have h : ((-aZ i : ℤ) : ℝ) < ((∑ j : Fin 3, mZ k j * vZ i j : ℤ) : ℝ) :=
    Int.cast_lt.mpr (proj_lt_Z k i hi)
  simpa using h

lemma isProjective_C0 : IsProjective vZ C0 := by
  refine ⟨aR, fun σ hσ => ?_⟩
  rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
  exact ⟨mR k, fun i hi => proj_eq_R k i hi, fun i hi => proj_lt_R k i hi⟩

lemma dot_sum (m : Fin 3 → ℝ) {α : Type} (s : Finset α) (f : α → ℝ) (w : α → Fin 3 → ℝ) :
    dot m (∑ i ∈ s, f i • w i) = ∑ i ∈ s, f i * dot m (w i) := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma meet_C0 : ∀ σ ∈ C0, ∀ τ ∈ C0, coneR vZ σ ∩ coneR vZ τ = coneR vZ (σ ∩ τ) := by
  intro σ hσ τ hτ
  ext x
  constructor
  · rintro ⟨⟨c, hc0, hcsupp, rfl⟩, ⟨d, hd0, hdsupp, hxeq⟩⟩
    rcases Finset.mem_image.mp hσ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hτ with ⟨k₂, _, rfl⟩
    have h1 : dot (mR k₁) (∑ i, c i • vecR vZ i) = ∑ i, c i * (-aR i) := by
      rw [dot_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ coneSet k₁
      · rw [proj_eq_R k₁ i hi]
      · rw [hcsupp i hi]; ring
    have h2 : dot (mR k₂) (∑ i, d i • vecR vZ i) = ∑ i, d i * (-aR i) := by
      rw [dot_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ coneSet k₂
      · rw [proj_eq_R k₂ i hi]
      · rw [hdsupp i hi]; ring
    have hle1 : ∑ i, d i * (-aR i) ≤ ∑ i, c i * (-aR i) := by
      rw [← h1, hxeq, dot_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ coneSet k₁
      · rw [proj_eq_R k₁ i hi]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (proj_lt_R k₁ i hi)) (hd0 i)
    have hle2 : ∑ i, c i * (-aR i) ≤ ∑ i, d i * (-aR i) := by
      rw [← h2, ← hxeq, dot_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ coneSet k₂
      · rw [proj_eq_R k₂ i hi]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (proj_lt_R k₂ i hi)) (hc0 i)
    have heq_sum : ∑ i, c i * (-aR i) = ∑ i, c i * dot (mR k₂) (vecR vZ i) := by
      have : ∑ i, c i * (-aR i) = ∑ i, d i * (-aR i) := le_antisymm hle2 hle1
      rw [this, ← h2, ← hxeq, dot_sum]
    refine ⟨c, hc0, fun i hi => ?_, rfl⟩
    by_cases hi1 : i ∈ coneSet k₁
    · have hi2 : i ∉ coneSet k₂ := fun h2' => hi (Finset.mem_inter.mpr ⟨hi1, h2'⟩)
      by_contra hci
      have hci_pos : 0 < c i := lt_of_le_of_ne (hc0 i) (Ne.symm hci)
      have hlt : ∑ j, c j * (-aR j) < ∑ j, c j * dot (mR k₂) (vecR vZ j) := by
        refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
        · intro j _
          by_cases hj : j ∈ coneSet k₂
          · rw [proj_eq_R k₂ j hj]
          · exact mul_le_mul_of_nonneg_left (le_of_lt (proj_lt_R k₂ j hj)) (hc0 j)
        · exact mul_lt_mul_of_pos_left (proj_lt_R k₂ i hi2) hci_pos
      linarith
    · exact hcsupp i hi1
  · rintro ⟨c, hc0, hcsupp, rfl⟩
    refine ⟨⟨c, hc0, fun i hi => hcsupp i (fun h => hi (Finset.mem_inter.mp h).1), rfl⟩,
            ⟨c, hc0, fun i hi => hcsupp i (fun h => hi (Finset.mem_inter.mp h).2), rfl⟩⟩

lemma smooth_C0 : ∀ σ ∈ C0, Submodule.span ℤ (vZ '' (σ : Set (Fin 9))) = ⊤ := by
  intro σ hσ
  rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
  rw [eq_top_iff]
  intro z _
  have hrecon : z = ∑ r : Fin 3, (∑ i : Fin 3, uZ k r i * z i) • vZ (coneIdx k r) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h0 : ∀ i : Fin 3, ∑ r : Fin 3, uZ k r i * z i * vZ (coneIdx k r) j =
        z i * ∑ r : Fin 3, uZ k r i * vZ (coneIdx k r) j := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h0, dual_recon]
    simp
  rw [hrecon]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨coneIdx k r, ?_, rfl⟩
  fin_cases r <;> simp [coneSet]

lemma recon_R (k : Fin 14) (x : Fin 3 → ℝ) :
    x = ∑ r : Fin 3, dot (uR k r) x • vecR vZ (coneIdx k r) := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, uR, vecR, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h0 : ∀ i : Fin 3, ∑ r : Fin 3, (uZ k r i : ℝ) * x i * (vZ (coneIdx k r) j : ℝ) =
      x i * ((∑ r : Fin 3, uZ k r i * vZ (coneIdx k r) j : ℤ) : ℝ) := by
    intro i
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [h0, dual_recon]
  simp

lemma complete_C0 : ∀ x : Fin 3 → ℝ, ∃ σ ∈ C0, x ∈ coneR vZ σ := by
  intro x
  obtain ⟨k, _, hkmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 14)) (fun k => dot (mR k) x) Finset.univ_nonempty
  refine ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
  let c : Fin 9 → ℝ := fun i =>
    ∑ r : Fin 3, if coneIdx k r = i then dot (uR k r) x else 0
  have hdot_nonneg : ∀ r : Fin 3, 0 ≤ dot (uR k r) x := by
    intro r
    have hmin : dot (mR k) x ≤ dot (mR (nbr k r)) x := hkmin (nbr k r) (Finset.mem_univ _)
    have hdiff : dot (mR (nbr k r)) x - dot (mR k) x = (lam k r : ℝ) * dot (uR k r) x := by
      unfold dot mR uR
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := congr_arg (fun z : ℤ => (z : ℝ)) (nbr_eq k r j)
      push_cast at h
      linarith [show ((mZ (nbr k r) j : ℝ) - (mZ k j : ℝ)) * x j =
          ((lam k r : ℝ) * (uZ k r j : ℝ)) * x j by rw [h]]
    have hlam : (0 : ℝ) < (lam k r : ℝ) := Int.cast_pos.mpr (lam_pos k r)
    nlinarith
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact hdot_nonneg r
    · exact le_refl 0
  · intro i hi
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · exfalso; apply hi; rw [← h]; fin_cases r <;> simp [coneSet]
    · rfl
  · conv_lhs => rw [recon_R k x]
    have hsum : ∑ i : Fin 9, c i • vecR vZ i = ∑ r : Fin 3, dot (uR k r) x • vecR vZ (coneIdx k r) := by
      simp only [c, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    exact hsum.symm

lemma isSmoothCompleteFan_C0 : IsSmoothCompleteFan vZ C0 where
  injective := vZ_inj
  card_eq := fun σ hσ => by
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    exact coneSet_card k
  smooth := smooth_C0
  ray_mem := fun i => by
    rcases ray_mem_coneSet i with ⟨k, hk⟩
    exact ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
  complete := complete_C0
  meet := meet_C0

lemma cone_coeff_unique (k : Fin 14) (c d : Fin 9 → ℝ)
    (hc : ∀ i, i ∉ coneSet k → c i = 0) (hd : ∀ i, i ∉ coneSet k → d i = 0)
    (heq : ∑ i, c i • vecR vZ i = ∑ i, d i • vecR vZ i) : c = d := by
  ext i
  by_cases hi : i ∈ coneSet k
  · have hmem : ∃ r : Fin 3, coneIdx k r = i := by
      simp only [coneSet, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hmem with ⟨s, rfl⟩
    have hdot := congr_arg (dot (uR k s)) heq
    rw [dot_sum, dot_sum] at hdot
    have hcalc : ∀ f : Fin 9 → ℝ, (∀ j, j ∉ coneSet k → f j = 0) →
        ∑ j : Fin 9, f j * dot (uR k s) (vecR vZ j) = f (coneIdx k s) := by
      intro f hf
      have h1 : ∑ j : Fin 9, f j * dot (uR k s) (vecR vZ j) =
          ∑ j ∈ coneSet k, f j * dot (uR k s) (vecR vZ j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        rw [hf j hj, zero_mul]
      rw [h1]
      have h2 : coneSet k = Finset.univ.image (coneIdx k) := by
        ext j
        simp only [coneSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨r, rfl⟩
          fin_cases r <;> simp
      rw [h2, Finset.sum_image (fun a _ b _ hab => coneIdx_inj k hab)]
      have hortho : ∀ r : Fin 3, dot (uR k s) (vecR vZ (coneIdx k r)) = if s = r then 1 else 0 := by
        intro r
        unfold dot uR vecR
        have h := congr_arg (fun z : ℤ => (z : ℝ)) (dual_ortho k s r)
        simpa using h
      simp_rw [hortho]
      simp
    rw [hcalc c hc, hcalc d hd] at hdot
    exact hdot
  · rw [hc i hi, hd i hi]

lemma pcRel_is_primRel (p : Fin 20) : IsPrimitiveRelation vZ C0 (pcSet p) (pcRelR p) := by
  refine ⟨coneSet (pcCone p), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    fun j => (pcCoeff p j : ℝ), ?_, ?_, ?_, ?_⟩
  · intro j; dsimp; exact_mod_cast pcCoeff_nonneg p j
  · intro j hj; exact Int.cast_eq_zero.mpr (pcCoeff_supp p j hj)
  · ext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR]
    have h := congr_arg (fun z : ℤ => (z : ℝ)) (pcCoeff_sum p d)
    simpa using h
  · ext i
    simp only [pcRelR]
    have h := congr_arg (fun z : ℤ => (z : ℝ)) (pcRel_eq p i)
    split_ifs at h ⊢ <;> simpa using h

lemma classify_primColl (P : Finset (Fin 9)) (hP : IsPrimitiveCollection C0 P) :
    ∃ p : Fin 20, P = pcSet p := by
  rcases hP with ⟨hnot, hprop⟩
  have hnot' : ¬ ∃ k : Fin 14, P ⊆ coneSet k := fun ⟨k, hk⟩ =>
    hnot ⟨coneSet k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
  have herase : ∀ x ∈ P, ∃ k : Fin 14, P.erase x ⊆ coneSet k := by
    intro x hx
    rcases hprop (P.erase x) (Finset.erase_ssubset hx) with ⟨σ, hσ, hsub⟩
    rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩
    exact ⟨k, hsub⟩
  have hle4 : P.card ≤ 4 := by
    by_contra hgt
    push_neg at hgt
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    rcases herase x hx with ⟨k, hk⟩
    have hc1 : (P.erase x).card ≤ (coneSet k).card := Finset.card_le_card hk
    have hc2 : (P.erase x).card = P.card - 1 := Finset.card_erase_of_mem hx
    have hc3 : (coneSet k).card = 3 := coneSet_card k
    omega
  interval_cases hcard : P.card
  · exfalso; apply hnot'
    exact ⟨0, by simp [Finset.card_eq_zero.mp hcard]⟩
  · exfalso; apply hnot'
    rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    rcases ray_mem_coneSet a with ⟨k, hk⟩
    exact ⟨k, Finset.singleton_subset_iff.mpr hk⟩
  · rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine pc2_classify a b hlt fun ⟨k, ha, hb⟩ => hnot' ⟨k, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.pair_comm]
      refine pc2_classify b a hgt fun ⟨k, hb, ha⟩ => hnot' ⟨k, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hPeq⟩
    have hsort : ∃ x y z : Fin 9, x < y ∧ y < z ∧ ({a, b, c} : Finset (Fin 9)) = {x, y, z} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, h1, h3, rfl⟩
      · exact ⟨a, c, b, h2, h3, by ext t; simp; tauto⟩
      · omega
      · exact ⟨c, a, b, h2, h1, by ext t; simp; tauto⟩
      · exact ⟨b, a, c, h1, h2, by ext t; simp; tauto⟩
      · omega
      · exact ⟨b, c, a, h3, h2, by ext t; simp; tauto⟩
      · exact ⟨c, b, a, h3, h1, by ext t; simp; tauto⟩
    rcases hsort with ⟨x, y, z, hxy, hyz, hxyz⟩
    rw [hPeq, hxyz] at hnot' herase ⊢
    refine pc3_classify x y z hxy hyz ?_ ?_ ?_ ?_
    · intro ⟨k, hx, hy, hz⟩
      apply hnot'
      refine ⟨k, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · rcases herase z (by simp) with ⟨k, hk⟩
      exact ⟨k, hk (by simp [ne_of_lt (lt_trans hxy hyz)]), hk (by simp [ne_of_lt hyz])⟩
    · rcases herase y (by simp) with ⟨k, hk⟩
      exact ⟨k, hk (by simp [ne_of_lt hxy]), hk (by simp [ne_of_gt hyz])⟩
    · rcases herase x (by simp) with ⟨k, hk⟩
      exact ⟨k, hk (by simp [ne_of_gt hxy]), hk (by simp [ne_of_gt (lt_trans hxy hyz)])⟩
  · exfalso
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    rcases herase x hx with ⟨k, hk⟩
    have heq_ck : P.erase x = coneSet k := by
      refine Finset.eq_of_subset_of_card_le hk ?_
      rw [Finset.card_erase_of_mem hx, hcard, coneSet_card k]
    have hx_not : x ∉ coneSet k := by
      rw [← heq_ck]
      simp
    have hP_eq : P = insert x (coneSet k) := by
      rw [← heq_ck, Finset.insert_erase hx]
    apply pc4_none k x hx_not
    intro y hy
    have hyP : y ∈ P := by rw [hP_eq]; exact Finset.mem_insert_of_mem hy
    rcases herase y hyP with ⟨k', hk'⟩
    rw [hP_eq] at hk'
    exact ⟨k', hk'⟩

lemma primRel_unique (p : Fin 20) (r : Fin 9 → ℝ) (hr : IsPrimitiveRelation vZ C0 (pcSet p) r) :
    r = pcRelR p := by
  rcases hr with ⟨τ, hτ, c, hc0, hcsupp, hsum, rfl⟩
  rcases Finset.mem_image.mp hτ with ⟨k, _, rfl⟩
  let c0 : Fin 9 → ℝ := fun j => (pcCoeff p j : ℝ)
  have hc0_nn : ∀ j, 0 ≤ c0 j := fun j => by dsimp [c0]; exact_mod_cast pcCoeff_nonneg p j
  have hc0_supp : ∀ j, j ∉ coneSet (pcCone p) → c0 j = 0 :=
    fun j hj => Int.cast_eq_zero.mpr (pcCoeff_supp p j hj)
  have hsum0 : ∑ i ∈ pcSet p, vecR vZ i = ∑ j, c0 j • vecR vZ j := by
    ext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR, c0]
    have h := congr_arg (fun z : ℤ => (z : ℝ)) (pcCoeff_sum p d)
    simpa using h
  have hmem_inter : (∑ j, c j • vecR vZ j) ∈ coneR vZ (coneSet k) ∩ coneR vZ (coneSet (pcCone p)) := by
    refine ⟨⟨c, hc0, hcsupp, rfl⟩, ⟨c0, hc0_nn, hc0_supp, hsum.symm.trans hsum0⟩⟩
  rw [meet_C0 (coneSet k) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              (coneSet (pcCone p)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))] at hmem_inter
  rcases hmem_inter with ⟨d, _, hdsupp, hd_eq⟩
  have hc_eq_d : c = d :=
    cone_coeff_unique k c d hcsupp (fun j hj => hdsupp j (fun h => hj (Finset.mem_inter.mp h).1)) hd_eq
  have hd_eq_c0 : d = c0 :=
    cone_coeff_unique (pcCone p) d c0 (fun j hj => hdsupp j (fun h => hj (Finset.mem_inter.mp h).2))
      hc0_supp (hd_eq.symm.trans (hsum.symm.trans hsum0))
  have hc_eq_c0 : c = c0 := hc_eq_d.trans hd_eq_c0
  ext i
  rw [hc_eq_c0]
  simp only [pcRelR, c0]
  have h := congr_arg (fun z : ℤ => (z : ℝ)) (pcRel_eq p i)
  split_ifs at h ⊢ <;> simpa using h.symm

def paritySubmonoid : AddSubmonoid (Fin 9 → ℝ) where
  carrier := {x | 0 ≤ faceR x ∧ (faceR x = 0 → ∃ m : ℤ, x 3 = 2 * (m : ℝ))}
  zero_mem' := by
    refine ⟨by simp [faceR], fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx0, hxe⟩ ⟨hy0, hye⟩
    have hadd : faceR (x + y) = faceR x + faceR y := by
      simp only [faceR, Pi.add_apply]; ring
    refine ⟨by linarith, fun h0 => ?_⟩
    have hx_eq : faceR x = 0 := by linarith
    have hy_eq : faceR y = 0 := by linarith
    rcases hxe hx_eq with ⟨m1, hm1⟩
    rcases hye hy_eq with ⟨m2, hm2⟩
    refine ⟨m1 + m2, ?_⟩
    simp only [Pi.add_apply, hm1, hm2]
    push_cast
    ring

lemma primRel_mem_parity (r : Fin 9 → ℝ) (hr : r ∈ primitiveRelations vZ C0) :
    r ∈ paritySubmonoid := by
  rcases hr with ⟨P, hP, hrel⟩
  rcases classify_primColl P hP with ⟨p, rfl⟩
  rw [primRel_unique p r hrel]
  have hface_cast : faceR (pcRelR p) = (faceZ (pcRel p) : ℝ) := by
    simp only [faceR, faceZ, pcRelR]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [hface_cast]
    exact_mod_cast pcRel_face_nonneg p
  · intro h0
    rw [hface_cast] at h0
    have h0Z : faceZ (pcRel p) = 0 := Int.cast_eq_zero.mp h0
    have heven := pcRel_face_even p h0Z
    refine ⟨pcRel p 3 / 2, ?_⟩
    have hmul : pcRel p 3 = 2 * (pcRel p 3 / 2) := by omega
    simp only [pcRelR]
    have h := congr_arg (fun z : ℤ => (z : ℝ)) hmul
    simpa using h

lemma qR_mem_moriCone : qR ∈ moriCone vZ C0 := by
  have h0 : pcRelR 0 ∈ moriCone vZ C0 :=
    PointedCone.subset_hull ⟨pcSet 0, pc0_prim, pcRel_is_primRel 0⟩
  have h8 : pcRelR 8 ∈ moriCone vZ C0 :=
    PointedCone.subset_hull ⟨pcSet 8, pc8_prim, pcRel_is_primRel 8⟩
  have h10 : pcRelR 10 ∈ moriCone vZ C0 :=
    PointedCone.subset_hull ⟨pcSet 10, pc10_prim, pcRel_is_primRel 10⟩
  have h14 : pcRelR 14 ∈ moriCone vZ C0 :=
    PointedCone.subset_hull ⟨pcSet 14, pc14_prim, pcRel_is_primRel 14⟩
  let half : NNReal := ⟨1 / 2, by norm_num⟩
  have hcomb :
      half • pcRelR 0 + half • pcRelR 8 + half • pcRelR 10 + half • pcRelR 14 ∈ moriCone vZ C0 := by
    unfold moriCone at h0 h8 h10 h14 ⊢
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ half h0) (Submodule.smul_mem _ half h8))
      (Submodule.smul_mem _ half h10)) (Submodule.smul_mem _ half h14)
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  have hq_eq : qR = half • pcRelR 0 + half • pcRelR 8 + half • pcRelR 10 + half • pcRelR 14 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, NNReal.smul_def, smul_eq_mul, hhalf]
    fin_cases i <;>
      simp [qR, qZ, pcRelR, pcRel] <;> norm_num
  rw [hq_eq]
  exact hcomb

lemma qR_not_mem_closure : qR ∉ AddSubmonoid.closure (primitiveRelations vZ C0) := by
  intro hmem
  have hle : AddSubmonoid.closure (primitiveRelations vZ C0) ≤ paritySubmonoid :=
    AddSubmonoid.closure_le.mpr (fun r hr => primRel_mem_parity r hr)
  have hq : qR ∈ paritySubmonoid := hle hmem
  have hface : faceR qR = 0 := by
    simp [faceR, qR, qZ]
  rcases hq.2 hface with ⟨m, hm⟩
  have h3 : qR 3 = (-1 : ℝ) := by simp [qR, qZ]
  rw [h3] at hm
  have hZ : (-1 : ℤ) = 2 * m := by
    have : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; exact hm
    exact Int.cast_inj.mp this
  omega

end OMA.P_mo_368555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368555.main) := by
  intro hmain
  have h := hmain (Fin 9) OMA.P_mo_368555.vZ OMA.P_mo_368555.C0
    OMA.P_mo_368555.isSmoothCompleteFan_C0 OMA.P_mo_368555.isProjective_C0
    OMA.P_mo_368555.qZ OMA.P_mo_368555.qR_mem_moriCone
  exact OMA.P_mo_368555.qR_not_mem_closure h

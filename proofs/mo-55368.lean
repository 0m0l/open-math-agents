import OMAStatements.S_mo_55368
import Mathlib

namespace OMA.Pf_mo_55368

open Finset OMA.S_mo_55368

/-- Sum of the path terms over all words of length `m` starting at `T`. -/
noncomputable def W {n : ℕ} (x : Fin n → ℝ) (S T : Finset (Fin n)) (m : ℕ) : ℝ :=
  ∑ f : Fin m → Fin n, pathTerm x S T (List.ofFn f)

/-- The value of one first step. -/
noncomputable def stepVal {n : ℕ} (F : Finset (Fin n) → ℝ) (i : Fin n) (T : Finset (Fin n)) : ℝ :=
  match lower i T with
  | none => 0
  | some T' => F T'

lemma W_zero {n : ℕ} (x : Fin n → ℝ) (S T : Finset (Fin n)) :
    W x S T 0 = if T = S then 1 else 0 := by
  simp [W, pathTerm]

lemma W_succ {n : ℕ} (x : Fin n → ℝ) (S T : Finset (Fin n)) (m : ℕ) :
    W x S T (m + 1) = (wt x S - wt x T)⁻¹ * ∑ i : Fin n, stepVal (fun T' => W x S T' m) i T := by
  unfold W
  rw [← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [stepVal]
  cases hl : lower i T <;> simp [pathTerm, hl, Finset.mul_sum]

/-- The image of a tuple. -/
def img {n k : ℕ} (t : Fin k → Fin n) : Finset (Fin n) := univ.image t

lemma img_update {n k : ℕ} (t : Fin k → Fin n) (ht : Function.Injective t) (r : Fin k)
    (v : Fin n) : img (Function.update t r v) = insert v ((img t).erase (t r)) := by
  ext a
  simp only [img, mem_image, mem_univ, true_and, mem_insert, mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = r
    · left; simp [hi]
    · right
      rw [Function.update_of_ne hi]
      exact ⟨fun h => hi (ht h), i, rfl⟩
  · rintro (rfl | ⟨hne, i, rfl⟩)
    · exact ⟨r, by simp⟩
    · refine ⟨i, ?_⟩
      have hi : i ≠ r := fun h => hne (by rw [h])
      rw [Function.update_of_ne hi]

lemma sum_lower {n k : ℕ} (t : Fin k → Fin n) (ht : Function.Injective t)
    (F : Finset (Fin n) → ℝ) :
    ∑ i : Fin n, stepVal F i (img t) =
      ∑ r : Fin k, (if h : (t r).val + 1 < n then
        (if (⟨(t r).val + 1, h⟩ : Fin n) ∈ img t then 0
          else F (img (Function.update t r ⟨(t r).val + 1, h⟩))) else 0) := by
  have h1 : ∑ i : Fin n, stepVal F i (img t) = ∑ i ∈ img t, stepVal F i (img t) := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    unfold stepVal lower
    split_ifs <;> simp_all
  rw [h1, img, sum_image (fun a _ b _ h => ht h)]
  refine sum_congr rfl fun r _ => ?_
  have hmem : t r ∈ univ.image t := mem_image_of_mem _ (mem_univ _)
  unfold stepVal lower
  by_cases h : (t r).val + 1 < n
  · rw [dif_pos h, dif_pos h]
    by_cases h2 : (⟨(t r).val + 1, h⟩ : Fin n) ∈ univ.image t
    · rw [if_neg (by simp [h2]), if_pos (by simpa [img] using h2)]
    · rw [if_pos ⟨hmem, h2⟩, if_neg (by simpa [img] using h2)]
      have := img_update t ht r ⟨(t r).val + 1, h⟩
      simp only [img] at this ⊢
      rw [this]
  · rw [dif_neg h, dif_neg h]

/-- One-particle left eigenvector entries. -/
noncomputable def P1 {n : ℕ} (x : Fin n → ℝ) (t s : Fin n) : ℝ :=
  if t ≤ s then ∏ a ∈ Ico t s, (x s - x a)⁻¹ else 0

lemma P1_step {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (t s : Fin n) :
    (x s - x t) * P1 x t s = if h : t.val + 1 < n then P1 x ⟨t.val + 1, h⟩ s else 0 := by
  unfold P1
  rcases lt_trichotomy t s with hts | hts | hts
  · have hv : t.val < s.val := hts
    have h : t.val + 1 < n := by have := s.isLt; omega
    have hle : (⟨t.val + 1, h⟩ : Fin n) ≤ s := by rw [Fin.le_def]; exact hv
    rw [dif_pos h, if_pos hts.le, if_pos hle]
    have hIco : Ico t s = insert t (Ico (⟨t.val + 1, h⟩ : Fin n) s) := by
      ext a
      simp only [mem_Ico, mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hIco, prod_insert (by simp [Fin.le_def])]
    have hne : x s - x t ≠ 0 := sub_ne_zero.mpr (hx hts).ne
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · subst hts
    simp only [le_refl, if_true, Ico_self, prod_empty, sub_self, zero_mul]
    split_ifs with h h2
    · exfalso; rw [Fin.le_def] at h2; simp at h2
    · rfl
    · rfl
  · rw [if_neg (not_le.mpr hts), mul_zero]
    split_ifs with h h2
    · exfalso
      have hv : s.val < t.val := hts
      rw [Fin.le_def] at h2; simp at h2; omega
    · rfl
    · rfl

/-- The determinant candidate for the path sums. -/
noncomputable def Dt {n k : ℕ} (x : Fin n → ℝ) (s t : Fin k → Fin n) : ℝ :=
  (Matrix.of fun i j => P1 x (t i) (s j)).det

lemma det_updateRow_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) (v : Fin k → ℝ) :
    (M.updateRow r v).det = ∑ j, M.adjugate j r * v j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec,
    ← Matrix.adjugate_transpose]
  rfl

lemma Dt_rec {n k : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (s t : Fin k → Fin n) :
    (∑ j, x (s j) - ∑ r, x (t r)) * Dt x s t =
      ∑ r : Fin k, (if h : (t r).val + 1 < n then
        Dt x s (Function.update t r ⟨(t r).val + 1, h⟩) else 0) := by
  set M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => P1 x (t i) (s j) with hM
  have hterm : ∀ r : Fin k, (if h : (t r).val + 1 < n then
        Dt x s (Function.update t r ⟨(t r).val + 1, h⟩) else 0) =
      (M.updateRow r (fun j => (x (s j) - x (t r)) * M r j)).det := by
    intro r
    have hrow : (fun j => (x (s j) - x (t r)) * M r j) =
        fun j => if h : (t r).val + 1 < n then P1 x ⟨(t r).val + 1, h⟩ (s j) else 0 := by
      funext j
      rw [hM, Matrix.of_apply, P1_step x hx]
    rw [hrow]
    by_cases h : (t r).val + 1 < n
    · simp only [dif_pos h]
      unfold Dt
      congr 1
      ext i j
      by_cases hi : i = r
      · subst hi; simp
      · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi, hM]
    · simp only [dif_neg h]
      rw [det_updateRow_eq]
      simp
  rw [sum_congr rfl fun r _ => hterm r]
  simp only [det_updateRow_eq]
  have hcol : ∀ j : Fin k, ∑ r, M.adjugate j r * M r j = M.det := by
    intro j
    have := congrFun (congrFun (Matrix.adjugate_mul M) j) j
    simpa [Matrix.mul_apply] using this
  have hrow : ∀ r : Fin k, ∑ j, M.adjugate j r * M r j = M.det := by
    intro r
    have := congrFun (congrFun (Matrix.mul_adjugate M) r) r
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at this
    rw [← this]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have e1 : ∑ r : Fin k, ∑ j : Fin k, M.adjugate j r * ((x (s j) - x (t r)) * M r j) =
      ∑ j : Fin k, x (s j) * ∑ r : Fin k, M.adjugate j r * M r j -
        ∑ r : Fin k, x (t r) * ∑ j : Fin k, M.adjugate j r * M r j := by
    rw [sum_comm]
    simp only [mul_sum]
    rw [sum_comm (f := fun r j => x (t r) * (M.adjugate j r * M r j)), ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    ring
  rw [e1]
  simp only [hcol, hrow]
  rw [← sum_mul, ← sum_mul, ← sub_mul]
  rfl

lemma Dt_zero_of_gt {n k : ℕ} (x : Fin n → ℝ) (s t : Fin k → Fin n) (ht : StrictMono t)
    (hs : StrictMono s) (i0 : Fin k) (h : s i0 < t i0) : Dt x s t = 0 := by
  unfold Dt
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hex : ∃ j, j ≤ i0 ∧ i0 ≤ σ j := by
    by_contra hcon
    push Not at hcon
    have hsub : (Iic i0).image σ ⊆ Iio i0 := by
      intro a ha
      rcases mem_image.mp ha with ⟨j, hj, rfl⟩
      exact mem_Iio.mpr (hcon j (mem_Iic.mp hj))
    have hc := card_le_card hsub
    rw [card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at hc
    omega
  obtain ⟨j, hj1, hj2⟩ := hex
  have hz : P1 x (t (σ j)) (s j) = 0 := by
    unfold P1
    rw [if_neg]
    rw [not_le]
    calc s j ≤ s i0 := hs.monotone hj1
      _ < t i0 := h
      _ ≤ t (σ j) := ht.monotone hj2
  rw [Finset.prod_eq_zero (mem_univ j) (by simpa using hz), smul_zero]

lemma Dt_self {n k : ℕ} (x : Fin n → ℝ) (s : Fin k → Fin n) (hs : StrictMono s) :
    Dt x s s = 1 := by
  unfold Dt
  rw [Matrix.det_of_isUpperTriangular]
  · refine prod_eq_one fun i _ => ?_
    simp [P1]
  · intro i j hij
    simp only [id] at hij
    simp only [Matrix.of_apply, P1]
    rw [if_neg (not_le.mpr (hs hij))]

lemma Dt_zero_of_eq {n k : ℕ} (x : Fin n → ℝ) (s t : Fin k → Fin n) {i j : Fin k}
    (hij : i ≠ j) (h : t i = t j) : Dt x s t = 0 := by
  unfold Dt
  exact Matrix.det_zero_of_row_eq hij (by ext c; simp [h])

lemma eq_of_img_eq {n k : ℕ} (t s : Fin k → Fin n) (ht : StrictMono t) (hs : StrictMono s)
    (h : img t = img s) : t = s := by
  have hc : (img s).card = k := by simp [img, card_image_of_injective _ hs.injective]
  have e1 := Finset.orderEmbOfFin_unique hc (f := t)
    (fun r => h ▸ mem_image_of_mem _ (mem_univ r)) ht
  have e2 := Finset.orderEmbOfFin_unique hc (f := s)
    (fun r => mem_image_of_mem _ (mem_univ r)) hs
  exact e1.trans e2.symm

lemma sum_img {n k : ℕ} {α : Type} [AddCommMonoid α] (t : Fin k → Fin n)
    (ht : Function.Injective t) (g : Fin n → α) : ∑ j ∈ img t, g j = ∑ r, g (t r) :=
  sum_image (fun _ _ _ _ h => ht h)

lemma eq_of_le_of_sum {n k : ℕ} (t s : Fin k → Fin n) (hle : ∀ i, t i ≤ s i)
    (hsum : ∑ r, (t r).val = ∑ r, (s r).val) : t = s := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hlt : t i < s i := lt_of_le_of_ne (hle i) hi
  have := sum_lt_sum (fun r _ => (Fin.le_def.mp (hle r))) ⟨i, mem_univ _, Fin.lt_def.mp hlt⟩
  omega

lemma wt_lt {n k : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (t s : Fin k → Fin n)
    (hle : ∀ i, t i ≤ s i) (hne : t ≠ s) : ∑ r, x (s r) < ∑ r, x (t r) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hlt : t i < s i := lt_of_le_of_ne (hle i) hi
  exact sum_lt_sum (fun r _ => hx.antitone (hle r)) ⟨i, mem_univ _, hx hlt⟩

lemma Dt_zero_or {n k : ℕ} (x : Fin n → ℝ) (s t : Fin k → Fin n) (ht : StrictMono t)
    (hs : StrictMono s) : (∀ i, t i ≤ s i) ∨ Dt x s t = 0 := by
  by_cases h : ∀ i, t i ≤ s i
  · exact Or.inl h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr (Dt_zero_of_gt x s t ht hs i hi)

lemma strictMono_update {n k : ℕ} (t : Fin k → Fin n) (ht : StrictMono t) (r : Fin k)
    (h : (t r).val + 1 < n) (hnot : (⟨(t r).val + 1, h⟩ : Fin n) ∉ img t) :
    StrictMono (Function.update t r ⟨(t r).val + 1, h⟩) := by
  intro i j hij
  by_cases hi : i = r
  · subst hi
    have hj : j ≠ i := hij.ne'
    rw [Function.update_self, Function.update_of_ne hj]
    have h1 : (t i).val < (t j).val := ht hij
    have h2 : (t j).val ≠ (t i).val + 1 := fun e =>
      hnot (by
        have : t j = ⟨(t i).val + 1, h⟩ := Fin.ext e
        rw [← this]; exact mem_image_of_mem _ (mem_univ j))
    rw [Fin.lt_def]
    simp only
    omega
  · by_cases hj : j = r
    · subst hj
      rw [Function.update_self, Function.update_of_ne hi]
      have h1 : (t i).val < (t j).val := ht hij
      rw [Fin.lt_def]
      simp only
      omega
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]
      exact ht hij

lemma W_eq {n k : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (s : Fin k → Fin n)
    (hs : StrictMono s) : ∀ (m : ℕ) (t : Fin k → Fin n), StrictMono t →
      W x (img s) (img t) m =
        if m + ∑ r, (t r).val = ∑ r, (s r).val then Dt x s t else 0 := by
  intro m
  induction m with
  | zero =>
    intro t ht
    rw [W_zero]
    by_cases hts : t = s
    · subst hts
      simp [Dt_self x t ht]
    · have hne : img t ≠ img s := fun h => hts (eq_of_img_eq t s ht hs h)
      rw [if_neg hne]
      split_ifs with hsum
      · rcases Dt_zero_or x s t ht hs with hle | h0
        · exact absurd (eq_of_le_of_sum t s hle (by simpa using hsum)) hts
        · exact h0.symm
      · rfl
  | succ m ih =>
    intro t ht
    rw [W_succ, sum_lower t ht.injective]
    have hstep : ∀ r : Fin k, (if h : (t r).val + 1 < n then
        (if (⟨(t r).val + 1, h⟩ : Fin n) ∈ img t then 0
          else W x (img s) (img (Function.update t r ⟨(t r).val + 1, h⟩)) m) else 0) =
        if m + 1 + ∑ r, (t r).val = ∑ r, (s r).val then
          (if h : (t r).val + 1 < n then
            Dt x s (Function.update t r ⟨(t r).val + 1, h⟩) else 0) else 0 := by
      intro r
      by_cases h : (t r).val + 1 < n
      · simp only [dif_pos h]
        by_cases hmem : (⟨(t r).val + 1, h⟩ : Fin n) ∈ img t
        · rw [if_pos hmem]
          obtain ⟨r', -, hr'⟩ := mem_image.mp hmem
          have hrr : r' ≠ r := by
            rintro rfl
            have := congrArg Fin.val hr'
            simp at this
          have h0 : Dt x s (Function.update t r ⟨(t r).val + 1, h⟩) = 0 :=
            Dt_zero_of_eq x s _ hrr (by
              rw [Function.update_of_ne hrr, Function.update_self]; exact hr')
          simp [h0]
        · rw [if_neg hmem, ih _ (strictMono_update t ht r h hmem)]
          have hsum : ∑ r', ((Function.update t r ⟨(t r).val + 1, h⟩) r').val =
              ∑ r', (t r').val + 1 := by
            rw [← add_sum_erase univ _ (mem_univ r),
              ← add_sum_erase univ (fun r' => (t r').val) (mem_univ r), Function.update_self]
            have : ∑ r' ∈ univ.erase r, (Function.update t r ⟨(t r).val + 1, h⟩ r').val =
                ∑ r' ∈ univ.erase r, (t r').val :=
              sum_congr rfl fun r' hr' => by rw [Function.update_of_ne (ne_of_mem_erase hr')]
            rw [this]
            simp only
            omega
          rw [hsum]
          refine if_congr ?_ rfl rfl
          omega
      · simp [dif_neg h]
    rw [sum_congr rfl fun r _ => hstep r]
    by_cases hsum : m + 1 + ∑ r, (t r).val = ∑ r, (s r).val
    · simp only [if_pos hsum]
      rw [← Dt_rec x hx s t, wt, wt, sum_img s hs.injective, sum_img t ht.injective]
      by_cases hAB : ∑ r, x (s r) - ∑ r, x (t r) = 0
      · have hts : t ≠ s := by
          rintro rfl
          omega
        have h0 : Dt x s t = 0 := by
          rcases Dt_zero_or x s t ht hs with hle | h0
          · have := wt_lt x hx t s hle hts
            linarith
          · exact h0
        rw [h0]
        simp
      · rw [← mul_assoc, inv_mul_cancel₀ hAB, one_mul]
    · simp [if_neg hsum]

lemma le_strictMono {n k : ℕ} (s : Fin k → Fin n) (hs : StrictMono s) :
    ∀ r : Fin k, r.val ≤ (s r).val := by
  rintro ⟨r, hr⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 : s ⟨r, by omega⟩ < s ⟨r + 1, hr⟩ := hs (by simp [Fin.lt_def])
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

/-- The tuple of the highest weight index set. -/
def t0 {n k : ℕ} (hk : k ≤ n) : Fin k → Fin n := fun r => ⟨r.val, lt_of_lt_of_le r.isLt hk⟩

lemma t0_strictMono {n k : ℕ} (hk : k ≤ n) : StrictMono (t0 hk) := by
  intro i j hij
  exact hij

lemma img_t0 {n k : ℕ} (hk : k ≤ n) : img (t0 hk) = top n k := by
  ext a
  simp only [img, top, t0, mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.isLt
  · intro h
    exact ⟨⟨a.val, h⟩, Fin.ext rfl⟩

lemma coeff_eq {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : StrictAnti x)
    (s : Fin k → Fin n) (hs : StrictMono s) :
    coeff k x (img s) = Dt x s (t0 hk) := by
  have h := W_eq x hx s hs (depth k (img s)) (t0 hk) (t0_strictMono hk)
  rw [img_t0] at h
  have hd : depth k (img s) + ∑ r, ((t0 hk) r).val = ∑ r, (s r).val := by
    unfold depth
    rw [sum_img s hs.injective (fun j => j.val)]
    have h1 : ∑ r : Fin k, ((t0 hk) r).val = ∑ j ∈ range k, j :=
      Fin.sum_univ_eq_sum_range (fun j => j) k
    have h2 : ∑ r : Fin k, ((t0 hk) r).val ≤ ∑ r, (s r).val :=
      sum_le_sum fun r _ => le_strictMono s hs r
    omega
  rw [if_pos hd] at h
  exact h

lemma P1_fact {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (t s : Fin n) :
    P1 x t s = (∏ a ∈ Iio s, (x s - x a)⁻¹) * ∏ a ∈ Iio t, (x s - x a) := by
  unfold P1
  by_cases hts : t ≤ s
  · rw [if_pos hts, ← prod_filter_mul_prod_filter_not (Iio s) (fun a => a < t)]
    have e1 : (Iio s).filter (fun a => a < t) = Iio t := by
      ext a
      simp only [mem_filter, mem_Iio]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hts, h⟩⟩
    have e2 : (Iio s).filter (fun a => ¬ a < t) = Ico t s := by
      ext a
      simp only [mem_filter, mem_Iio, mem_Ico, not_lt]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [e1, e2, prod_inv_distrib, prod_inv_distrib]
    have hP : ∏ a ∈ Iio t, (x s - x a) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro a ha
      exact sub_ne_zero.mpr (hx (lt_of_lt_of_le (mem_Iio.mp ha) hts)).ne
    field_simp
  · rw [if_neg hts]
    have hlt : s < t := not_le.mp hts
    rw [prod_eq_zero (mem_Iio.mpr hlt) (sub_self _), mul_zero]

lemma Dt_top {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : StrictAnti x)
    (s : Fin k → Fin n) (hs : StrictMono s) :
    Dt x s (t0 hk) =
      ∏ j, ∏ a ∈ (Iio (s j)).filter (fun a => a ∉ img s), (x (s j) - x a)⁻¹ := by
  classical
  let f : Fin k → Polynomial ℝ := fun i =>
    ∏ a ∈ Iio (t0 hk i), (Polynomial.X - Polynomial.C (x a))
  have hdeg : ∀ i, (f i).natDegree = i := by
    intro i
    simp only [f]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Fin.card_Iio]
    rfl
  have hmonic : ∀ i, (f i).Monic := fun i =>
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hV := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j => x (s j)) f
    hdeg hmonic
  rw [Matrix.det_vandermonde] at hV
  have hmat : (Matrix.of fun i j => P1 x (t0 hk i) (s j)) =
      Matrix.of fun i j => (∏ a ∈ Iio (s j), (x (s j) - x a)⁻¹) *
        Matrix.transpose (Matrix.of fun i j => (f j).eval (x (s i))) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, f, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact P1_fact x hx _ _
  unfold Dt
  rw [hmat, Matrix.det_mul_row, Matrix.det_transpose, ← hV]
  have hswap : ∏ i : Fin k, ∏ j ∈ Ioi i, (x (s j) - x (s i)) =
      ∏ j : Fin k, ∏ i ∈ Iio j, (x (s j) - x (s i)) :=
    prod_comm' (by intro i j; simp)
  rw [hswap, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_filter_mul_prod_filter_not (Iio (s j)) (fun a => a ∈ img s)]
  have e1 : (Iio (s j)).filter (fun a => a ∈ img s) = (Iio j).image s := by
    ext a
    simp only [mem_filter, mem_Iio, img, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, r, rfl⟩
      exact ⟨r, hs.lt_iff_lt.mp h1, rfl⟩
    · rintro ⟨r, h1, rfl⟩
      exact ⟨hs h1, r, rfl⟩
  rw [e1, prod_image (fun a _ b _ h => hs.injective h), prod_inv_distrib]
  have hP : ∏ i ∈ Iio j, (x (s j) - x (s i)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.mpr (hx (hs (mem_Iio.mp hi))).ne
  field_simp

lemma basis_coeff {n : ℕ} (x : Fin n → ℝ) (R : Finset (Fin n)) (i : Fin n) (hi : i ∈ R) :
    (Lagrange.basis R x i).coeff (#R - 1) = ∏ q ∈ R.erase i, (x i - x q)⁻¹ := by
  unfold Lagrange.basis
  simp only [Lagrange.basisDivisor]
  rw [prod_mul_distrib, ← map_prod, Polynomial.coeff_C_mul]
  have hm : (∏ j ∈ R.erase i, (Polynomial.X - Polynomial.C (x j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hd : (∏ j ∈ R.erase i, (Polynomial.X - Polynomial.C (x j))).natDegree = #R - 1 := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hi]
  rw [← hd, Polynomial.coeff_natDegree, hm.leadingCoeff, mul_one]

lemma dd_zero {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (R : Finset (Fin n))
    (g : Polynomial ℝ) (hg : g.natDegree + 1 < #R) :
    ∑ r ∈ R, g.eval (x r) * ∏ q ∈ R.erase r, (x r - x q)⁻¹ = 0 := by
  have hdeg : g.degree < #R :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : g.natDegree < #R))
  have h := Lagrange.eq_interpolate (s := R) (v := x) hx.injective.injOn hdeg
  have hc : g.coeff (#R - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 := congrArg (fun p => p.coeff (#R - 1)) h
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul] at h2
  rw [hc] at h2
  rw [h2]
  exact sum_congr rfl fun r hr => by rw [basis_coeff x R r hr]

/-- The summand of the final identity after simplification. -/
noncomputable def G {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∏ p ∈ S, ∏ q ∈ Sᶜ, (x p - x q)⁻¹

lemma G_insert {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (S' : Finset (Fin n)) (r : Fin n)
    (hr : r ∉ S') :
    G x (insert r S') = G x S' * (-1) ^ (#S') *
      ((∏ p ∈ S', (Polynomial.X - Polynomial.C (x p))).eval (x r) *
        ∏ q ∈ (S'ᶜ).erase r, (x r - x q)⁻¹) := by
  have hc : (insert r S')ᶜ = (S'ᶜ).erase r := by
    ext a
    simp only [mem_compl, mem_insert, mem_erase]
    tauto
  unfold G
  rw [prod_insert hr, hc]
  have h1 : ∀ p ∈ S', ∏ q ∈ (S'ᶜ).erase r, (x p - x q)⁻¹ =
      (∏ q ∈ S'ᶜ, (x p - x q)⁻¹) * (x p - x r) := by
    intro p hp
    have hpr : x p - x r ≠ 0 :=
      sub_ne_zero.mpr (hx.injective.ne (by rintro rfl; exact hr hp))
    rw [← mul_prod_erase (S'ᶜ) _ (mem_compl.mpr hr)]
    field_simp
  rw [prod_congr rfl h1, prod_mul_distrib]
  have h2 : ∏ p ∈ S', (x p - x r) = (-1) ^ (#S') * ∏ p ∈ S', (x r - x p) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by ring
  rw [h2, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

lemma sum_G_small {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (k : ℕ) (hk : 0 < k)
    (h2 : 2 * k ≤ n) : ∑ S ∈ powersetCard k (univ : Finset (Fin n)), G x S = 0 := by
  have hmark : (k : ℝ) * ∑ S ∈ powersetCard k (univ : Finset (Fin n)), G x S = 0 := by
    have e1 : (k : ℝ) * ∑ S ∈ powersetCard k (univ : Finset (Fin n)), G x S =
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ _r ∈ S, G x S := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [sum_const, (mem_powersetCard.mp hS).2, nsmul_eq_mul]
    rw [e1, sum_comm' (s' := fun r => (powersetCard k univ).filter (fun S => r ∈ S))
      (t' := univ) (by intro S r; simp only [mem_filter, mem_univ, and_true])]
    have e2 : ∀ r : Fin n,
        ∑ S ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S => r ∈ S), G x S =
          ∑ S' ∈ (powersetCard (k - 1) (univ : Finset (Fin n))).filter (fun S' => r ∉ S'),
            G x (insert r S') := by
      intro r
      refine sum_nbij' (fun S => S.erase r) (fun S' => insert r S') ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, mem_powersetCard] at hS ⊢
        refine ⟨⟨subset_univ _, ?_⟩, by simp⟩
        rw [card_erase_of_mem hS.2, hS.1.2]
      · intro S' hS'
        simp only [mem_filter, mem_powersetCard] at hS' ⊢
        refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
        rw [card_insert_of_notMem hS'.2, hS'.1.2]
        omega
      · intro S hS
        simp only [mem_filter] at hS
        exact insert_erase hS.2
      · intro S' hS'
        simp only [mem_filter] at hS'
        exact erase_insert hS'.2
      · intro S hS
        simp only [mem_filter] at hS
        rw [insert_erase hS.2]
    rw [sum_congr rfl fun r _ => e2 r, sum_comm' (s' := fun S' => S'ᶜ)
      (t' := powersetCard (k - 1) univ)
      (by intro r S'; simp only [mem_filter, mem_univ, true_and, mem_compl]; tauto)]
    refine sum_eq_zero fun S' hS' => ?_
    have hc : #S' = k - 1 := (mem_powersetCard.mp hS').2
    rw [sum_congr rfl fun r hr => G_insert x hx S' r (mem_compl.mp hr), ← mul_sum,
      dd_zero x hx, mul_zero]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_compl, Fintype.card_fin, hc]
    omega
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  exact (mul_eq_zero.mp hmark).resolve_left hk0

lemma G_compl {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    G x Sᶜ = ((-1) ^ (#Sᶜ)) ^ (#S) * G x S := by
  unfold G
  rw [compl_compl, prod_comm, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [← neg_sub (x q) (x p), inv_neg]
  ring

lemma sum_G {n : ℕ} (x : Fin n → ℝ) (hx : StrictAnti x) (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin n)), G x S = 0 := by
  by_cases h2 : 2 * k ≤ n
  · exact sum_G_small x hx k hk h2
  · have e : ∑ S ∈ powersetCard k (univ : Finset (Fin n)), G x S =
        ∑ S ∈ powersetCard (n - k) (univ : Finset (Fin n)), G x Sᶜ := by
      refine sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [mem_powersetCard] at hS ⊢
        refine ⟨subset_univ _, ?_⟩
        rw [card_compl, Fintype.card_fin, hS.2]
      · intro S hS
        simp only [mem_powersetCard] at hS ⊢
        refine ⟨subset_univ _, ?_⟩
        rw [card_compl, Fintype.card_fin, hS.2]
        omega
      · intro S _
        exact compl_compl S
      · intro S _
        exact compl_compl S
      · intro S _
        simp only [compl_compl]
    have e3 : ∀ S ∈ powersetCard (n - k) (univ : Finset (Fin n)),
        G x Sᶜ = ((-1) ^ k) ^ (n - k) * G x S := by
      intro S hS
      have hc : #S = n - k := (mem_powersetCard.mp hS).2
      rw [G_compl, card_compl, Fintype.card_fin, hc]
      congr 3
      omega
    rw [e, sum_congr rfl e3, ← mul_sum, sum_G_small x hx (n - k) (by omega) (by omega),
      mul_zero]

lemma exists_tuple {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) :
    ∃ s : Fin k → Fin n, StrictMono s ∧ img s = S :=
  ⟨S.orderEmbOfFin hS, (S.orderEmbOfFin hS).strictMono, Finset.image_orderEmbOfFin_univ S hS⟩

lemma prod_img {n k : ℕ} (t : Fin k → Fin n) (ht : Function.Injective t) (g : Fin n → ℝ) :
    ∏ j ∈ img t, g j = ∏ r, g (t r) :=
  prod_image (fun _ _ _ _ h => ht h)

lemma filter_mem_img {n k : ℕ} (s : Fin k → Fin n) (hs : StrictMono s) (j : Fin k) :
    (Iio (s j)).filter (fun a => a ∈ img s) = (Iio j).image s := by
  ext a
  simp only [mem_filter, mem_Iio, img, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h1, r, rfl⟩
    exact ⟨r, hs.lt_iff_lt.mp h1, rfl⟩
  · rintro ⟨r, h1, rfl⟩
    exact ⟨hs h1, r, rfl⟩

lemma filter_compl_lt {n : ℕ} (S : Finset (Fin n)) (p : Fin n) :
    Sᶜ.filter (fun q => q < p) = (Iio p).filter (fun a => a ∉ S) := by
  ext a
  simp only [mem_filter, mem_compl, mem_Iio]
  tauto

lemma coeff_formula {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : StrictAnti x)
    (s : Fin k → Fin n) (hs : StrictMono s) :
    coeff k x (img s) =
      ∏ p ∈ img s, ∏ q ∈ (img s)ᶜ, (if q < p then (x p - x q)⁻¹ else 1) := by
  rw [coeff_eq hk x hx s hs, Dt_top hk x hx s hs, prod_img s hs.injective]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_filter, filter_compl_lt]

lemma coeff_sq {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : StrictAnti x)
    (s : Fin k → Fin n) (hs : StrictMono s) :
    coeff k x (img s) ^ 2 =
      ∏ q ∈ img s, ∏ p ∈ univ.filter (fun p => p < q ∧ p ∉ img s), ((x p - x q) ^ 2)⁻¹ := by
  rw [coeff_eq hk x hx s hs, Dt_top hk x hx s hs, prod_img s hs.injective, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_pow]
  have e : (Iio (s j)).filter (fun a => a ∉ img s) =
      univ.filter (fun p => p < s j ∧ p ∉ img s) := by
    ext a
    simp only [mem_filter, mem_Iio, mem_univ, true_and]
  rw [e]
  refine prod_congr rfl fun a _ => ?_
  rw [inv_pow]
  congr 1
  ring

lemma card_compl_lt {n k : ℕ} (s : Fin k → Fin n) (hs : StrictMono s) (j : Fin k) :
    #((img s)ᶜ.filter (fun q => q < s j)) = (s j).val - j.val := by
  have h1 := card_filter_add_card_filter_not (s := Iio (s j)) (fun a => a ∈ img s)
  rw [filter_mem_img s hs j, card_image_of_injective _ hs.injective, Fin.card_Iio,
    Fin.card_Iio] at h1
  rw [filter_compl_lt]
  omega

lemma sign_formula {n k : ℕ} (s : Fin k → Fin n) (hs : StrictMono s) :
    (-1 : ℝ) ^ depth k (img s) =
      ∏ p ∈ img s, ∏ q ∈ (img s)ᶜ, (if q < p then (-1 : ℝ) else 1) := by
  rw [prod_img s hs.injective]
  have h1 : ∀ j : Fin k, ∏ q ∈ (img s)ᶜ, (if q < s j then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ ((s j).val - j.val) := by
    intro j
    rw [← prod_filter, prod_const, card_compl_lt s hs j]
  rw [prod_congr rfl fun j _ => h1 j, prod_pow_eq_pow_sum]
  congr 1
  unfold depth
  rw [sum_img s hs.injective (fun j => j.val), ← Fin.sum_univ_eq_sum_range (fun j => j) k]
  have h2 : ∑ r : Fin k, ((s r).val - r.val) + ∑ r : Fin k, r.val = ∑ r : Fin k, (s r).val := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => Nat.sub_add_cancel (le_strictMono s hs r)
  omega

lemma root_formula {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    ∏ p, ∏ q, (if p < q then
        (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
        else 1) =
      ∏ p ∈ S, ∏ q ∈ Sᶜ, (if p < q then (x p - x q)⁻¹ else (x q - x p)) := by
  rw [← prod_mul_prod_compl S]
  have hA : ∀ p ∈ S, ∏ q, (if p < q then
        (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
        else 1) = ∏ q ∈ Sᶜ, (if p < q then (x p - x q)⁻¹ else 1) := by
    intro p hp
    rw [← prod_mul_prod_compl S]
    have h1 : ∏ q ∈ S, (if p < q then
        (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
        else 1) = 1 :=
      prod_eq_one fun q hq => by simp [hp, hq]
    rw [h1, one_mul]
    refine prod_congr rfl fun q hq => ?_
    have hq' : q ∉ S := mem_compl.mp hq
    simp [hp, hq']
  have hB : ∀ p ∈ Sᶜ, ∏ q, (if p < q then
        (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
        else 1) = ∏ q ∈ S, (if p < q then (x p - x q) else 1) := by
    intro p hp
    have hp' : p ∉ S := mem_compl.mp hp
    rw [← prod_mul_prod_compl S]
    have h1 : ∏ q ∈ Sᶜ, (if p < q then
        (x p - x q) ^ (-(((if p ∈ S then 1 else 0) : ℤ) - (if q ∈ S then 1 else 0)))
        else 1) = 1 :=
      prod_eq_one fun q hq => by
        have hq' : q ∉ S := mem_compl.mp hq
        simp [hp', hq']
    rw [h1, mul_one]
    refine prod_congr rfl fun q hq => ?_
    simp [hp', hq]
  rw [prod_congr rfl hA, prod_congr rfl hB, prod_comm (s := Sᶜ) (t := S), ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  have hq' : q ∉ S := mem_compl.mp hq
  have hne : p ≠ q := by rintro rfl; exact hq' hp
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (lt_asymm h), mul_one, if_pos h]
  · rw [if_neg (lt_asymm h), if_pos h, one_mul, if_neg (lt_asymm h)]

lemma term_eq {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (hx : StrictAnti x)
    (s : Fin k → Fin n) (hs : StrictMono s) :
    (-1 : ℝ) ^ depth k (img s) * coeff k x (img s) ^ 2 *
        ∏ p, ∏ q, (if p < q then
          (x p - x q) ^ (-(((if p ∈ img s then 1 else 0) : ℤ) - (if q ∈ img s then 1 else 0)))
          else 1) = G x (img s) := by
  rw [sign_formula s hs, coeff_formula hk x hx s hs, root_formula, ← prod_pow,
    ← prod_mul_distrib, ← prod_mul_distrib]
  unfold G
  refine prod_congr rfl fun p hp => ?_
  rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  have hq' : q ∉ img s := mem_compl.mp hq
  have hne : p ≠ q := by rintro rfl; exact hq' hp
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (lt_asymm h), if_neg (lt_asymm h), if_pos h]
    ring
  · have hx' : x p - x q ≠ 0 := sub_ne_zero.mpr (hx.injective.ne hne)
    rw [if_pos h, if_pos h, if_neg (lt_asymm h)]
    field_simp
    ring

end OMA.Pf_mo_55368

theorem OMA.solution : type_of% @OMA.S_mo_55368.main := by
  intro n k x hk hkn hx
  refine ⟨?_, ?_⟩
  · intro S hS
    obtain ⟨s, hs, rfl⟩ :=
      OMA.Pf_mo_55368.exists_tuple S (Finset.mem_powersetCard.mp hS).2
    exact OMA.Pf_mo_55368.coeff_sq hkn.le x hx s hs
  · rw [← OMA.Pf_mo_55368.sum_G x hx k hk hkn]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨s, hs, rfl⟩ :=
      OMA.Pf_mo_55368.exists_tuple S (Finset.mem_powersetCard.mp hS).2
    exact OMA.Pf_mo_55368.term_eq hkn.le x hx s hs

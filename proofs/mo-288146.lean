import OMAStatements.S_mo_288146
import Mathlib.Tactic

open OMA.S_mo_288146

lemma W28b_1a {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj) (h : SatisfiesSupport C M) :
    ∀ i : Int, 0 < i → C.suppDim M i = none := by
  intro i hi
  have h1 := h i
  cases hM : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [hM] at h1
    simp only [suppDimLe] at h1
    omega

lemma W28b_ind {d : Nat} (C : ConstructibleVerdierCtx d) : ∀ n : ℕ, ∀ (K : C.Obj) (a : Int),
    SatisfiesSupport C K → (∀ j : Int, j < a → C.suppDim K j = none) →
    (∀ j : Int, a + (n : Int) ≤ j → C.suppDim K j = none) →
    ∀ i : Int, i < -(d : Int) → C.suppDim (C.dual K) i = none := by
  intro n
  induction n with
  | zero =>
    intro K a _ hlow hup i _
    apply C.dual_zero_sheaf K
    intro j
    rcases lt_or_ge j a with h | h
    · exact hlow j h
    · exact hup j (by simpa using h)
  | succ n ih =>
    intro K a hK hlow hup i hi
    apply C.trunc_dual_exact_mid K a i hlow
    · apply ih (C.truncGt K a) (a + 1)
      · intro j
        rw [C.suppDim_truncGt]
        split_ifs
        · exact hK j
        · simp [suppDimLe]
      · intro j hj
        rw [C.suppDim_truncGt]
        split_ifs with h
        · omega
        · rfl
      · intro j hj
        rw [C.suppDim_truncGt]
        split_ifs
        · exact hup j (by push_cast at hj ⊢; omega)
        · rfl
      · exact hi
    · rw [C.suppDim_dual_shift]
      cases hKa : C.suppDim K a with
      | none =>
        apply C.dual_zero_sheaf
        intro j
        rw [C.suppDim_cohAt]
        split_ifs
        · exact hKa
        · rfl
      | some s =>
        have hconc : ∀ j : Int, j ≠ 0 → C.suppDim (C.cohAt K a) j = none := by
          intro j hj
          rw [C.suppDim_cohAt, if_neg hj]
        have h0 : C.suppDim (C.cohAt K a) 0 = some s := by
          rw [C.suppDim_cohAt, if_pos rfl, hKa]
        apply C.dual_sheaf_vanish_low (C.cohAt K a) s hconc h0
        have hs1 : (s : Int) ≤ -a := by
          have := hK a
          rw [hKa] at this
          simpa [suppDimLe] using this
        have hs2 : s ≤ d := C.suppDim_le_dim K a s hKa
        omega

lemma W28b_1b {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C (C.dual M)) :
    ∀ i : Int, i < -(d : Int) → C.suppDim M i = none := by
  intro i hi
  obtain ⟨a, b, hab⟩ := C.bounded (C.dual M)
  have := W28b_ind C (b - a + 1).toNat (C.dual M) a h
    (fun j hj => hab j (Or.inl hj)) (fun j hj => hab j (Or.inr (by omega))) i hi
  rwa [C.suppDim_dual_dual] at this

lemma W28b_2 (C : ConstructibleVerdierCtx 1) (M : C.Obj) (hM : IsPerverse C M) :
      (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none) ∧
      suppDimLe (C.suppDim M 0) 0 ∧
      C.suppDim (C.dual (C.cohAt M (-1))) 0 = none ∧
      ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1)) := by
  have hpos := W28b_1a C M hM.1
  have hneg := W28b_1b C M hM.2
  have hlow : ∀ j : Int, j < -1 → C.suppDim M j = none := fun j hj => hneg j (by simpa using hj)
  have hF0 : C.suppDim (C.dual (C.cohAt M (-1))) 0 = none := by
    have hT : ∀ i : Int, i ≠ 0 → C.suppDim (C.truncGt M (-1)) i = none := by
      intro i hi
      rw [C.suppDim_truncGt]
      split_ifs with h
      · exact hpos i (by omega)
      · rfl
    have := C.trunc_dual_exact_right M (-1) 1 hlow (W28b_1a C (C.dual M) hM.2 1 one_pos)
      (C.dual_sheaf_vanish_pos _ hT (1 + 1) (by norm_num))
    rw [C.suppDim_dual_shift] at this
    simpa using this
  refine ⟨?_, ?_, hF0, ?_⟩
  · intro i h1 h2
    rcases lt_or_gt_of_ne h2 with h | h
    · exact hlow i (by omega)
    · exact hpos i h
  · simpa using hM.1 0
  · rintro ⟨S, Q, hses, hS0⟩
    obtain ⟨hSc, -, hQc⟩ := C.ses_concentrated S _ Q hses
    have := C.ses_dual_exact S _ Q hses hF0 (C.dual_sheaf_vanish_pos Q hQc 1 one_pos)
    exact C.dual_point_sheaf_nonzero S hSc hS0 this

def W28b_sd (M : Finset ℤ × Finset ℤ) (i : ℤ) : Option ℕ :=
  if i ∈ M.1 then some 1 else if i ∈ M.2 then some 0 else none

def W28b_du (M : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  (M.1.image (fun j => -2 - j), M.2.image (fun j => -j))

def W28b_sh (M : Finset ℤ × Finset ℤ) (m : ℤ) : Finset ℤ × Finset ℤ :=
  (M.1.image (fun j => j - m), M.2.image (fun j => j - m))

def W28b_ca (M : Finset ℤ × Finset ℤ) (a : ℤ) : Finset ℤ × Finset ℤ :=
  (if a ∈ M.1 then {0} else ∅, if a ∈ M.2 then {0} else ∅)

def W28b_tg (M : Finset ℤ × Finset ℤ) (a : ℤ) : Finset ℤ × Finset ℤ :=
  (M.1.filter (fun j => a < j), M.2.filter (fun j => a < j))

def W28b_ses (S F Q : Finset ℤ × Finset ℤ) : Prop :=
  (∀ i : Int, i ≠ 0 → W28b_sd S i = none) ∧
  (∀ i : Int, i ≠ 0 → W28b_sd F i = none) ∧
  (∀ i : Int, i ≠ 0 → W28b_sd Q i = none) ∧
  (W28b_sd (W28b_du F) 0 = none → W28b_sd (W28b_du Q) 1 = none → W28b_sd (W28b_du S) 0 = none)

lemma W28b_mem_du1 (M : Finset ℤ × Finset ℤ) (i : ℤ) : i ∈ (W28b_du M).1 ↔ -2 - i ∈ M.1 := by
  simp only [W28b_du, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨-2 - i, h, by ring⟩

lemma W28b_mem_du2 (M : Finset ℤ × Finset ℤ) (i : ℤ) : i ∈ (W28b_du M).2 ↔ -i ∈ M.2 := by
  simp only [W28b_du, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨-i, h, by ring⟩

lemma W28b_mem_sh1 (M : Finset ℤ × Finset ℤ) (m i : ℤ) : i ∈ (W28b_sh M m).1 ↔ i + m ∈ M.1 := by
  simp only [W28b_sh, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨i + m, h, by ring⟩

lemma W28b_mem_sh2 (M : Finset ℤ × Finset ℤ) (m i : ℤ) : i ∈ (W28b_sh M m).2 ↔ i + m ∈ M.2 := by
  simp only [W28b_sh, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨i + m, h, by ring⟩

lemma W28b_mem_ca1 (M : Finset ℤ × Finset ℤ) (a k : ℤ) : k ∈ (W28b_ca M a).1 ↔ a ∈ M.1 ∧ k = 0 := by
  unfold W28b_ca
  by_cases h : a ∈ M.1 <;> simp [h]

lemma W28b_mem_ca2 (M : Finset ℤ × Finset ℤ) (a k : ℤ) : k ∈ (W28b_ca M a).2 ↔ a ∈ M.2 ∧ k = 0 := by
  unfold W28b_ca
  by_cases h : a ∈ M.2 <;> simp [h]

lemma W28b_mem_tg1 (M : Finset ℤ × Finset ℤ) (a k : ℤ) : k ∈ (W28b_tg M a).1 ↔ k ∈ M.1 ∧ a < k := by
  simp [W28b_tg]

lemma W28b_mem_tg2 (M : Finset ℤ × Finset ℤ) (a k : ℤ) : k ∈ (W28b_tg M a).2 ↔ k ∈ M.2 ∧ a < k := by
  simp [W28b_tg]

lemma W28b_none_iff (M : Finset ℤ × Finset ℤ) (i : ℤ) : W28b_sd M i = none ↔ i ∉ M.1 ∧ i ∉ M.2 := by
  unfold W28b_sd
  by_cases h1 : i ∈ M.1 <;> by_cases h2 : i ∈ M.2 <;> simp [h1, h2]

lemma W28b_sd_ext (M N : Finset ℤ × Finset ℤ) (i j : ℤ) (h1 : i ∈ M.1 ↔ j ∈ N.1)
    (h2 : i ∈ M.2 ↔ j ∈ N.2) : W28b_sd M i = W28b_sd N j := by
  unfold W28b_sd
  simp only [h1, h2]

lemma W28b_le_dim (M : Finset ℤ × Finset ℤ) (i : ℤ) (s : ℕ) (h : W28b_sd M i = some s) : s ≤ 1 := by
  unfold W28b_sd at h
  split_ifs at h <;> simp at h <;> omega

lemma W28b_bounded (M : Finset ℤ × Finset ℤ) :
    ∃ a b : Int, ∀ i : Int, (i < a ∨ b < i) → W28b_sd M i = none := by
  obtain ⟨b, hb⟩ := (M.1 ∪ M.2).bddAbove
  obtain ⟨a, ha⟩ := (M.1 ∪ M.2).bddBelow
  refine ⟨a, b, fun i hi => ?_⟩
  rw [W28b_none_iff]
  constructor
  · intro h
    have h1 := ha (Finset.mem_coe.2 (Finset.mem_union_left _ h))
    have h2 := hb (Finset.mem_coe.2 (Finset.mem_union_left _ h))
    omega
  · intro h
    have h1 := ha (Finset.mem_coe.2 (Finset.mem_union_right _ h))
    have h2 := hb (Finset.mem_coe.2 (Finset.mem_union_right _ h))
    omega

lemma W28b_shift (M : Finset ℤ × Finset ℤ) (m i : ℤ) :
    W28b_sd (W28b_sh M m) i = W28b_sd M (i + m) :=
  W28b_sd_ext _ _ _ _ (W28b_mem_sh1 M m i) (W28b_mem_sh2 M m i)

lemma W28b_dd (M : Finset ℤ × Finset ℤ) (i : ℤ) :
    W28b_sd (W28b_du (W28b_du M)) i = W28b_sd M i := by
  apply W28b_sd_ext
  · rw [W28b_mem_du1, W28b_mem_du1]
    simp
  · rw [W28b_mem_du2, W28b_mem_du2]
    simp

lemma W28b_dsh (M : Finset ℤ × Finset ℤ) (m i : ℤ) :
    W28b_sd (W28b_du (W28b_sh M m)) i = W28b_sd (W28b_du M) (i - m) := by
  apply W28b_sd_ext
  · rw [W28b_mem_du1, W28b_mem_du1, W28b_mem_sh1]
    have : -2 - i + m = -2 - (i - m) := by ring
    rw [this]
  · rw [W28b_mem_du2, W28b_mem_du2, W28b_mem_sh2]
    have : -i + m = -(i - m) := by ring
    rw [this]

lemma W28b_coh (M : Finset ℤ × Finset ℤ) (a i : ℤ) :
    W28b_sd (W28b_ca M a) i = if i = 0 then W28b_sd M a else none := by
  split_ifs with h
  · apply W28b_sd_ext
    · rw [W28b_mem_ca1]; simp [h]
    · rw [W28b_mem_ca2]; simp [h]
  · rw [W28b_none_iff, W28b_mem_ca1, W28b_mem_ca2]
    simp [h]

lemma W28b_trunc (M : Finset ℤ × Finset ℤ) (a i : ℤ) :
    W28b_sd (W28b_tg M a) i = if a < i then W28b_sd M i else none := by
  split_ifs with h
  · apply W28b_sd_ext
    · rw [W28b_mem_tg1]; simp [h]
    · rw [W28b_mem_tg2]; simp [h]
  · rw [W28b_none_iff, W28b_mem_tg1, W28b_mem_tg2]
    simp [h]

lemma W28b_conc_mem (F : Finset ℤ × Finset ℤ) (hF : ∀ i : Int, i ≠ 0 → W28b_sd F i = none)
    (j : ℤ) (hj : j ≠ 0) : j ∉ F.1 ∧ j ∉ F.2 :=
  (W28b_none_iff F j).1 (hF j hj)

lemma W28b_vpos (F : Finset ℤ × Finset ℤ) (hF : ∀ i : Int, i ≠ 0 → W28b_sd F i = none) :
    ∀ p : Int, 0 < p → W28b_sd (W28b_du F) p = none := by
  intro p hp
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2]
  exact ⟨(W28b_conc_mem F hF _ (by omega)).1, (W28b_conc_mem F hF _ (by omega)).2⟩

lemma W28b_vlow (F : Finset ℤ × Finset ℤ) (s : Nat)
    (hF : ∀ i : Int, i ≠ 0 → W28b_sd F i = none) (h0 : W28b_sd F 0 = some s) :
    ∀ p : Int, p < -2 * (s : Int) → W28b_sd (W28b_du F) p = none := by
  intro p hp
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2]
  refine ⟨?_, (W28b_conc_mem F hF _ (by omega)).2⟩
  by_cases hp2 : p = -2
  · subst hp2
    have hs : s = 0 := by omega
    subst hs
    intro hm
    simp only [W28b_sd] at h0
    norm_num at hm
    simp [hm] at h0
  · exact (W28b_conc_mem F hF _ (by omega)).1

lemma W28b_vzero (F : Finset ℤ × Finset ℤ) (hF : ∀ i : Int, W28b_sd F i = none) :
    ∀ p : Int, W28b_sd (W28b_du F) p = none := by
  intro p
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2]
  exact ⟨((W28b_none_iff F _).1 (hF _)).1, ((W28b_none_iff F _).1 (hF _)).2⟩

lemma W28b_pt (S : Finset ℤ × Finset ℤ) (_hS : ∀ i : Int, i ≠ 0 → W28b_sd S i = none)
    (h0 : W28b_sd S 0 = some 0) : W28b_sd (W28b_du S) 0 ≠ none := by
  rw [Ne, W28b_none_iff, W28b_mem_du1, W28b_mem_du2]
  have h2 : (0 : ℤ) ∈ S.2 := by
    unfold W28b_sd at h0
    split_ifs at h0 with ha hb <;> simp_all
  intro h
  exact h.2 (by simpa using h2)

lemma W28b_mid (M : Finset ℤ × Finset ℤ) (a i : Int)
    (hlow : ∀ j : Int, j < a → W28b_sd M j = none)
    (h2 : W28b_sd (W28b_du (W28b_tg M a)) i = none)
    (h3 : W28b_sd (W28b_du (W28b_sh (W28b_ca M a) (-a))) i = none) :
    W28b_sd (W28b_du M) i = none := by
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2, W28b_mem_tg1, W28b_mem_tg2] at h2
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2, W28b_mem_sh1, W28b_mem_sh2, W28b_mem_ca1,
    W28b_mem_ca2] at h3
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2]
  constructor
  · intro hm
    rcases lt_trichotomy (-2 - i) a with h | h | h
    · exact ((W28b_none_iff M _).1 (hlow _ h)).1 hm
    · exact h3.1 ⟨h ▸ hm, by omega⟩
    · exact h2.1 ⟨hm, h⟩
  · intro hm
    rcases lt_trichotomy (-i) a with h | h | h
    · exact ((W28b_none_iff M _).1 (hlow _ h)).2 hm
    · exact h3.2 ⟨h ▸ hm, by omega⟩
    · exact h2.2 ⟨hm, h⟩

lemma W28b_right (M : Finset ℤ × Finset ℤ) (a i : Int)
    (_hlow : ∀ j : Int, j < a → W28b_sd M j = none)
    (h2 : W28b_sd (W28b_du M) i = none)
    (_h3 : W28b_sd (W28b_du (W28b_tg M a)) (i + 1) = none) :
    W28b_sd (W28b_du (W28b_sh (W28b_ca M a) (-a))) i = none := by
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2] at h2
  rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2, W28b_mem_sh1, W28b_mem_sh2, W28b_mem_ca1,
    W28b_mem_ca2]
  constructor
  · rintro ⟨hm, he⟩
    have : a = -2 - i := by omega
    exact h2.1 (this ▸ hm)
  · rintro ⟨hm, he⟩
    have : a = -i := by omega
    exact h2.2 (this ▸ hm)

def W28b_C : ConstructibleVerdierCtx 1 where
  Obj := Finset ℤ × Finset ℤ
  suppDim := W28b_sd
  suppDim_le_dim := W28b_le_dim
  bounded := W28b_bounded
  dual := W28b_du
  shift := W28b_sh
  suppDim_shift := W28b_shift
  suppDim_dual_dual := W28b_dd
  suppDim_dual_shift := W28b_dsh
  cohAt := W28b_ca
  suppDim_cohAt := W28b_coh
  truncGt := W28b_tg
  suppDim_truncGt := W28b_trunc
  dual_sheaf_vanish_pos := W28b_vpos
  dual_sheaf_vanish_low := W28b_vlow
  dual_zero_sheaf := W28b_vzero
  dual_point_sheaf_nonzero := W28b_pt
  trunc_dual_exact_mid := W28b_mid
  trunc_dual_exact_right := W28b_right
  IsShortExactSheaf := W28b_ses
  ses_concentrated := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  ses_dual_exact := fun _ _ _ h => h.2.2.2

lemma W28b_C_sd : W28b_C.suppDim = W28b_sd := rfl
lemma W28b_C_du : W28b_C.dual = W28b_du := rfl
lemma W28b_C_ca : W28b_C.cohAt = W28b_ca := rfl
lemma W28b_C_ses : W28b_C.IsShortExactSheaf = W28b_ses := rfl

lemma W28b_sle (M : Finset ℤ × Finset ℤ) (i k : ℤ) :
    suppDimLe (W28b_sd M i) k ↔ (i ∈ M.1 → 1 ≤ k) ∧ (i ∉ M.1 → i ∈ M.2 → 0 ≤ k) := by
  unfold W28b_sd
  by_cases h1 : i ∈ M.1 <;> by_cases h2 : i ∈ M.2 <;> simp [h1, h2, suppDimLe]

theorem OMA.solution : type_of% @OMA.S_mo_288146.main := by
  refine ⟨fun d C M h => W28b_1a C M h, fun d C M h => W28b_1b C M h, fun C M h => W28b_2 C M h, ?_⟩
  refine ⟨W28b_C, (({-1} : Finset ℤ), (∅ : Finset ℤ)), ((∅ : Finset ℤ), ({0} : Finset ℤ)),
    ((∅ : Finset ℤ), ({-1} : Finset ℤ)), ?_⟩
  unfold IsPerverse SatisfiesSupport HasPointSupportedSubsheaf
  simp only [W28b_C_sd, W28b_C_du, W28b_C_ca, W28b_C_ses]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [W28b_sle]
    simp
    omega
  · intro i
    rw [W28b_sle, W28b_mem_du1, W28b_mem_du2]
    simp
    omega
  · show W28b_sd _ (-1) = some 1
    simp [W28b_sd]
  · show W28b_sd _ 0 = none
    simp [W28b_sd]
  · intro i
    rw [W28b_sle]
    simp
    omega
  · intro i
    rw [W28b_sle, W28b_mem_du1, W28b_mem_du2]
    simp
    omega
  · show W28b_sd _ 0 = some 0
    simp [W28b_sd]
  · show W28b_sd _ (-1) = none
    simp [W28b_sd]
  · intro i
    rw [W28b_sle]
    simp
    omega
  · intro i h1 h2
    simp [W28b_sd, h1]
  · refine ⟨((∅ : Finset ℤ), ({0} : Finset ℤ)), ((∅ : Finset ℤ), (∅ : Finset ℤ)), ?_, ?_⟩
    · show W28b_ses _ (W28b_ca _ (-1)) _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [W28b_sd, hi]
      · intro i hi
        rw [W28b_coh, if_neg hi]
      · intro i _
        simp [W28b_sd]
      · intro h
        exfalso
        rw [W28b_none_iff, W28b_mem_du1, W28b_mem_du2, W28b_mem_ca1, W28b_mem_ca2] at h
        simp at h
    · show W28b_sd _ 0 = some 0
      simp [W28b_sd]
  · intro h
    have h2 := h.2 1
    rw [W28b_sle, W28b_mem_du1, W28b_mem_du2] at h2
    simp at h2

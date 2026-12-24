import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The gap lemmas are from proofs/Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- The separation condition in an arbitrary metric space. -/
def Sep {E : Type*} [MetricSpace E] (A : Finset E) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1

lemma abs_mul_nn (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : |x| * s = |x * s| := by
  rw [abs_mul, abs_of_nonneg hs]

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

lemma gap_le_of_mem {S : Finset ℝ} (hne : S.Nonempty) {c lo hi : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) :
    ((S.card : ℝ) - 1) * c ≤ hi - lo := by
  have h := gap_le hne hsep
  linarith [hlo _ (Finset.min'_mem S hne), hhi _ (Finset.max'_mem S hne)]

/-- Elements followed by a gap of length at least two are few. -/
lemma two_step {S T : Finset ℝ} {D : ℝ} (hne : S.Nonempty) (hTS : T ⊆ S)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|)
    (hD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D)
    (hT : ∀ t ∈ T, ∀ s ∈ S, t < s → t + 2 ≤ s) :
    (S.card : ℝ) + T.card ≤ D + 2 := by
  classical
  have hord : ∀ s ∈ S, ∀ t ∈ S, s < t → s + 1 ≤ t := by
    intro s hs t ht hst
    have h := hsep t ht s hs hst.ne'
    rw [abs_of_pos (by linarith)] at h
    linarith
  have hdisj : Disjoint S (T.image (fun t => t + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    linarith [hT t ht _ hx (by linarith)]
  have hcard : (S ∪ T.image (fun t => t + 1)).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective (1 : ℝ))]
  have hcross : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - (t + 1)| := by
    intro s hs t ht
    rcases lt_or_ge t s with h | h
    · have := hT t ht s hs h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have hU : ∀ s ∈ S ∪ T.image (fun t => t + 1), ∀ t ∈ S ∪ T.image (fun t => t + 1),
      s ≠ t → (1 : ℝ) ≤ |s - t| := by
    intro s hs t ht hst
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hsep s hs t ht hst
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      exact hcross s hs t' ht'
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      rw [abs_sub_comm]
      exact hcross t ht s' hs'
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      have := hsep s' (hTS hs') t' (hTS ht') (fun h => hst (by rw [h]))
      rwa [add_sub_add_right_eq_sub]
  have h := gap_le_of_mem (lo := S.min' hne) (hi := S.max' hne + 1)
    (hne.mono Finset.subset_union_left) hU
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · exact Finset.min'_le S s hs
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.min'_le S s' (hTS hs')])
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · linarith [Finset.le_max' S s hs]
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.le_max' S s' (hTS hs')])
  rw [hcard] at h
  push_cast at h
  linarith [le_trans (le_abs_self _) (hD _ (Finset.max'_mem S hne) _ (Finset.min'_mem S hne))]

/-- A set `S` on a line, with separated differences and with few missing slots, has every multiple
of its smallest spacing `e`, up to almost `S.card`, as a difference. -/
lemma multiples {S : Finset ℝ} {n M : ℕ} {D e : ℝ} (hne : S.Nonempty)
    (hmin : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → e ≤ |s - t|)
    (hSS : ∀ s ∈ S, ∀ t ∈ S, ∀ s' ∈ S, ∀ t' ∈ S, |s' - t'| ≠ |s - t| →
      1 ≤ |(|s' - t'|) - (|s - t|)|)
    (hD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D) (hDn : D < (n : ℝ) - 1)
    (he1 : 1 ≤ e) (he2 : e < 2) (he : ∃ a ∈ S, a + e ∈ S)
    (hbad : (S.filter (fun t => t + e ∉ S)).card ≤ M)
    (hSn : (n : ℝ) ≤ S.card + M) (hM : 100 * (M : ℝ) ≤ 24 * n) (hn : (10000 : ℝ) ≤ n) :
    ∀ t : ℕ, (t : ℝ) * e ≤ S.card - n / 100 - 4 → ∃ x ∈ S, x + t * e ∈ S := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · interval_cases t
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simpa using hx⟩
    · simpa using he
  by_contra hno
  push Not at hno
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast h2
  have hmul : ∀ i : ℕ, 1 ≤ i → i < t → ∀ x ∈ S, ∀ y ∈ S, |y - x - i * e| < 1 → y - x = i * e := by
    intro i hi1 hi x hx y hy hxy
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hie : 1 ≤ (i : ℝ) * e := by nlinarith
    have hit : (i : ℝ) * e ≤ t * e :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by linarith)
    obtain ⟨s, hs, hs'⟩ := ih i hi (le_trans hit ht)
    by_contra hcon
    have hpos : 0 < y - x := by linarith [(abs_lt.mp hxy).1]
    have h := hSS _ hs' s hs y hy x hx
    rw [add_sub_cancel_left, abs_of_pos hpos, abs_of_pos (show 0 < (i : ℝ) * e by linarith)] at h
    linarith [h hcon]
  have hord : ∀ x ∈ S, ∀ y ∈ S, x < y → x + e ≤ y := by
    intro x hx y hy hxy
    have h := hmin y hy x hx hxy.ne'
    rw [abs_of_pos (by linarith)] at h
    linarith
  set C := S.filter (fun x => ∃ y ∈ S, |y - x - t * e| < 1) with hC
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hCmul : ∀ x ∈ C, ∀ i : ℕ, 1 ≤ i → i ≤ t → x + i * e ∉ S := by
    intro x hx i hi1 hit hmem
    obtain ⟨hxS, y, hy, hxy⟩ := Finset.mem_filter.mp hx
    rcases Nat.eq_or_lt_of_le hit with rfl | hlt
    · exact hno x hxS hmem
    · have hcast : ((t - i : ℕ) : ℝ) = t - i := by push_cast [hit]; ring
      have h := hmul (t - i) (by omega) (by omega) _ hmem y hy (by
        rw [hcast, show y - (x + i * e) - (t - i) * e = y - x - t * e by ring]; exact hxy)
      rw [hcast] at h
      exact hno x hxS (by rw [show x + t * e = y by linarith]; exact hy)
  have hCsep : ∀ x ∈ C, ∀ s ∈ S, x < s → x + ((t - 1) * e + 1) ≤ s := by
    intro x hx s hs hxs
    by_contra hcon
    push Not at hcon
    have hxS := hCS hx
    have hde := hord x hxS s hs hxs
    have he0 : 0 < e := by linarith
    obtain ⟨i, hi⟩ : ∃ i, i = ⌊(s - x) / e⌋₊ := ⟨_, rfl⟩
    have hf1 : (i : ℝ) * e ≤ s - x := by
      rw [← le_div_iff₀ he0, hi]
      exact Nat.floor_le (div_nonneg (by linarith) he0.le)
    have hf2 : s - x < (i + 1) * e := by
      rw [← div_lt_iff₀ he0, hi]
      exact Nat.lt_floor_add_one _
    have hi1 : 1 ≤ i := by
      by_contra h
      have h0 : i = 0 := by omega
      rw [h0] at hf2
      simp only [Nat.cast_zero, zero_add, one_mul] at hf2
      linarith
    have hit : i < t := by
      by_contra h
      have h' : (t : ℝ) ≤ i := by exact_mod_cast not_lt.mp h
      nlinarith
    by_cases hc : s - x - i * e < 1
    · have h := hmul i hi1 hit x hxS s hs (by rw [abs_of_nonneg (by linarith)]; exact hc)
      exact hCmul x hx i hi1 hit.le (by rw [show x + i * e = s by linarith]; exact hs)
    · push Not at hc
      rcases Nat.lt_or_ge (i + 1) t with h1 | h1
      · have h := hmul (i + 1) (by omega) h1 x hxS s hs (by
          push_cast
          rw [abs_lt]
          constructor <;> linarith)
        push_cast at h
        linarith
      · have h' : (t : ℝ) = i + 1 := by
          have : t = i + 1 := by omega
          rw [this]; push_cast; ring
        rw [h'] at hcon
        linarith
  have hc1 : (C.card : ℝ) ≤ M := by
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) hbad)
    intro x hx
    refine Finset.mem_filter.mpr ⟨hCS hx, ?_⟩
    simpa using hCmul x hx 1 le_rfl (by omega)
  have hD0 : 0 ≤ D := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (abs_nonneg _) (hD x hx x hx)
  have hte0 : 0 ≤ (t : ℝ) * e := by positivity
  -- the union of a part of `S` and a shifted part of `S`
  have hU : ∀ Q ⊆ S, ∀ P ⊆ S, Disjoint P C → ∀ lo hi : ℝ, lo ≤ hi →
      (∀ y ∈ Q, lo ≤ y ∧ y ≤ hi) → (∀ x ∈ P, lo ≤ x + t * e ∧ x + t * e ≤ hi) →
      (Q.card : ℝ) + P.card - 1 ≤ hi - lo := by
    intro Q hQ P hP hPC lo hi hlh hQb hPb
    have hdisj : Disjoint Q (P.image (fun x => x + t * e)) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
      exact hno x (hP hx) (hQ hy)
    have hcard : (Q ∪ P.image (fun x => x + t * e)).card = Q.card + P.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (add_left_injective _)]
    have hcross : ∀ y ∈ Q, ∀ x ∈ P, 1 ≤ |y - (x + t * e)| := by
      intro y hy x hx
      by_contra h
      refine Finset.disjoint_left.mp hPC hx (Finset.mem_filter.mpr ⟨hP hx, y, hQ hy, ?_⟩)
      rw [show y - x - t * e = y - (x + t * e) by ring]
      exact not_le.mp h
    rcases (Q ∪ P.image (fun x => x + t * e)).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty] at hcard
      have : (Q.card : ℝ) + P.card = 0 := by exact_mod_cast hcard.symm
      linarith
    · have h := gap_le_of_mem (c := 1) (lo := lo) (hi := hi) h0 (by
          intro u hu v hv huv
          rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
          · exact le_trans he1 (hmin u (hQ hu) v (hQ hv) huv)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            exact hcross u hu x hx
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            rw [abs_sub_comm]
            exact hcross v hv x hx
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
            have h1 := hmin x (hP hx) z (hP hz) (fun h => huv (by rw [h]))
            simp only [add_sub_add_right_eq_sub]
            linarith)
        (by
          intro u hu
          rcases Finset.mem_union.mp hu with hu | hu
          · exact (hQb u hu).1
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact (hPb x hx).1)
        (by
          intro u hu
          rcases Finset.mem_union.mp hu with hu | hu
          · exact (hQb u hu).2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact (hPb x hx).2)
      rw [hcard] at h
      push_cast at h
      linarith
  obtain ⟨m, hm⟩ : ∃ m, m = S.min' hne := ⟨_, rfl⟩
  have hmS : m ∈ S := hm ▸ Finset.min'_mem S hne
  have hmle : ∀ s ∈ S, m ≤ s := fun s hs => hm ▸ Finset.min'_le S s hs
  have hleD : ∀ s ∈ S, s ≤ m + D := fun s hs => by
    linarith [le_trans (le_abs_self _) (hD s hs m hmS)]
  -- short shifts
  have hphase1 : (n : ℝ) + t * e ≤ 2 * S.card - C.card → False := by
    intro h
    have h1 := hU S (Finset.Subset.refl S) (S \ C) Finset.sdiff_subset Finset.sdiff_disjoint
      m (m + D + t * e) (by linarith)
      (fun y hy => ⟨hmle y hy, by linarith [hleD y hy]⟩)
      (fun x hx => by
        have hx' := (Finset.mem_sdiff.mp hx).1
        exact ⟨by linarith [hmle x hx'], by linarith [hleD x hx']⟩)
    have h2 : ((S \ C).card : ℝ) + C.card = S.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hCS
    linarith
  rcases Nat.lt_or_ge t 101 with ht1 | ht1
  · have ht1' : (t : ℝ) ≤ 100 := by exact_mod_cast (show t ≤ 100 by omega)
    exact hphase1 (by nlinarith)
  have ht1' : (101 : ℝ) ≤ t := by exact_mod_cast ht1
  have hc2 : (C.card : ℝ) ≤ n / 100 + 1 := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero]; linarith
    · have h := gap_le_of_mem (c := (t - 1) * e + 1) (lo := m) (hi := m + D) h0 (by
          intro u hu v hv huv
          rcases lt_or_gt_of_ne huv with h | h
          · have := hCsep u hu v (hCS hv) h
            rw [abs_sub_comm]
            exact le_trans (by linarith) (le_abs_self _)
          · have := hCsep v hv u (hCS hu) h
            exact le_trans (by linarith) (le_abs_self _))
        (fun s hs => hmle s (hCS hs)) (fun s hs => hleD s (hCS hs))
      have h1 : (1 : ℝ) ≤ C.card := by exact_mod_cast Finset.card_pos.mpr h0
      have h3 : (100 : ℝ) ≤ (t - 1) * e + 1 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ C.card - 1 by linarith)
      linarith
  rcases le_total (2 * ((t : ℝ) * e)) D with hhalf | hhalf
  · exact hphase1 (by linarith)
  -- long shifts
  have hteD : (t : ℝ) * e ≤ D := by
    have h := gap_le_of_mem (c := 1) hne (fun s hs u hu h => le_trans he1 (hmin s hs u hu h))
      hmle hleD
    linarith
  set Q := S.filter (fun y => m + t * e ≤ y) with hQdef
  set P := S.filter (fun x => x ≤ m + D - t * e) with hPdef
  set K := S.filter (fun x => m + D - t * e < x ∧ x < m + t * e) with hKdef
  have hcover : S ⊆ Q ∪ P ∪ K := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : m + t * e ≤ x
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hx, h1⟩))
    · by_cases h2 : x ≤ m + D - t * e
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx, h2⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, not_le.mp h2, not_le.mp h1⟩)
  have hcov : (S.card : ℝ) ≤ Q.card + P.card + K.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Q ∪ P) K
    have h3 := Finset.card_union_le Q P
    exact_mod_cast (show S.card ≤ Q.card + P.card + K.card by omega)
  have hPC : (P.card : ℝ) ≤ (P \ C).card + C.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have hQP := hU Q (Finset.filter_subset _ _) (P \ C)
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) Finset.sdiff_disjoint
    (m + t * e) (m + D) (by linarith)
    (fun y hy => ⟨(Finset.mem_filter.mp hy).2, hleD y (Finset.mem_filter.mp hy).1⟩)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
      exact ⟨by linarith [hmle x h1], by linarith⟩)
  have hKc : (K.card : ℝ) * e ≤ 2 * (t * e) - D + e := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
    · have h := gap_le_of_mem (c := e) (lo := m + D - t * e) (hi := m + t * e) h0
        (fun u hu v hv huv => hmin u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
        (fun s hs => (Finset.mem_filter.mp hs).2.1.le) (fun s hs => (Finset.mem_filter.mp hs).2.2.le)
      linarith
  obtain ⟨r, hr⟩ : ∃ r, r = (t : ℝ) * e := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (S.card : ℝ) - C.card - 2 := ⟨_, rfl⟩
  rw [← hr] at hKc hQP ht hhalf
  have hK1 : k + 1 + r - D ≤ K.card := by linarith
  have hK2 : (k + r - D) * e ≤ 2 * r - D := by
    have := mul_le_mul_of_nonneg_right hK1 (show 0 ≤ e by linarith)
    linarith
  have hkr : r + 1 ≤ k := by linarith
  have hkD : D ≤ 2 * k := by linarith
  have i1 := mul_nonneg (show 0 ≤ k - r - 1 by linarith) (show 0 ≤ 2 - e by linarith)
  have i2 := mul_nonneg (show 0 ≤ 2 * k - D by linarith) (show 0 ≤ e - 1 by linarith)
  linarith

section Plane

variable {E : Type*} [MetricSpace E] {A : Finset E} {X Y : E → ℝ}

lemma one_le_dist (hsep : Sep A) {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    1 ≤ dist p q := by
  have h := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

lemma abs_X_le (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2) (p q : E) :
    |X p - X q| ≤ dist p q :=
  abs_le_of_sq_le_sq (by rw [hXY]; nlinarith [sq_nonneg (Y p - Y q)]) dist_nonneg

lemma dist_on_line (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {p q : E} (h : Y p = Y q) : dist p q = |X p - X q| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [sq_abs, hXY, h]; ring)

/-- If all but `M` points lie on a line and the diameter is less than `n - 1`, then every
point lies on that line. -/
lemma line_rich (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : 100 * M ≤ 24 * n) (hn0 : 10000 ≤ n)
    {p : E} (hp : p ∈ A) : Y p = c := by
  classical
  by_contra hpc
  have hdB : ∀ a ∈ B, ∀ b ∈ B, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hBc a ha, hBc b hb])
  have hinj : Set.InjOn X (B : Set E) := by
    intro a ha b hb hab
    have h := hdB a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  set S := B.image X with hSdef
  have hScard : S.card = B.card := Finset.card_image_of_injOn hinj
  have hS1 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact one_le_dist hsep (hBA ha) (hBA hb) (fun h => hst (by rw [h]))
  have hSD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D := by
    intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact hD a (hBA ha) b (hBA hb)
  have hSA : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ A, ∀ b ∈ A, dist a b ≠ |s - t| →
      1 ≤ |dist a b - (|s - t|)| := by
    intro s hs t ht a ha b hb h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hsep a b a' b' ha hb (hBA ha') (hBA hb') h
  have hSS : ∀ s ∈ S, ∀ t ∈ S, ∀ s' ∈ S, ∀ t' ∈ S, |s' - t'| ≠ |s - t| →
      1 ≤ |(|s' - t'|) - (|s - t|)| := by
    intro s hs t ht s' hs' t' ht' h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht'
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hSA s hs t ht a' (hBA ha') b' (hBA hb') h
  have hSn : n ≤ S.card + M := by rw [hScard]; exact hBcard
  have hSn' : (n : ℝ) ≤ S.card + M := by exact_mod_cast hSn
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- the smallest spacing
  obtain ⟨⟨a₀, b₀⟩, hab₀, hmin⟩ := Finset.exists_min_image S.offDiag (fun x => |x.1 - x.2|)
    (by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩)
  obtain ⟨ha₀, hb₀, hne₀⟩ := Finset.mem_offDiag.mp hab₀
  simp only at ha₀ hb₀ hne₀ hmin
  obtain ⟨e, he⟩ : ∃ e, e = |a₀ - b₀| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := he ▸ hS1 a₀ ha₀ b₀ hb₀ hne₀
  have hmin' : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → e ≤ |s - t| := fun s hs t ht hst =>
    he ▸ hmin (s, t) (Finset.mem_offDiag.mpr ⟨hs, ht, hst⟩)
  have hMn : (M : ℝ) + M + 10 ≤ n := by exact_mod_cast (show M + M + 10 ≤ n by omega)
  have he2 : e < 2 := by
    by_contra hcon
    push Not at hcon
    have h := two_step hSne (Finset.Subset.refl S) hS1 hSD (by
      intro t ht s hs hts
      have := hmin' s hs t ht hts.ne'
      rw [abs_of_pos (by linarith)] at this
      linarith)
    linarith
  set bad := S.filter (fun t => t + e ∉ S) with hbad
  have hbadcard : bad.card ≤ M := by
    have h := two_step hSne (Finset.filter_subset (fun t => t + e ∉ S) S) hS1 hSD (by
      intro t ht s hs hts
      obtain ⟨htS, hte⟩ := Finset.mem_filter.mp ht
      have h1 := hmin' s hs t htS hts.ne'
      have h2 : |s - t| ≠ |a₀ - b₀| := by
        rw [← he, abs_of_pos (by linarith)]
        intro h
        exact hte (by rw [← h]; simpa using hs)
      have h3 := hSS a₀ ha₀ b₀ hb₀ s hs t htS h2
      rw [← he, abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h3
      linarith)
    have h' : (bad.card : ℝ) < M + 1 := by linarith
    have : bad.card < M + 1 := by exact_mod_cast h'
    omega
  -- the set of all distances is separated, so it has fewer than n elements
  set Δ := (A ×ˢ A).image (fun x => dist x.1 x.2) with hΔdef
  have hΔmem : ∀ a ∈ A, ∀ b ∈ A, dist a b ∈ Δ := fun a ha b hb =>
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hΔsep : ∀ s ∈ Δ, ∀ t ∈ Δ, s ≠ t → 1 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp ht
    exact hsep a b a' b' (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2
      (Finset.mem_product.mp hab').1 (Finset.mem_product.mp hab').2 hst
  have hΔcard : Δ.card < n := by
    have h := gap_le_of_mem (c := 1) (lo := 0) (hi := D) ⟨_, hΔmem p hp p hp⟩ hΔsep
      (by
        intro s hs
        obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hs
        exact dist_nonneg)
      (by
        intro s hs
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
        exact hD a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2)
    have : (Δ.card : ℝ) < n := by linarith
    exact_mod_cast this
  have hSM : (n : ℝ) ≤ S.card + M := hSn'
  have hMR : 100 * (M : ℝ) ≤ 24 * n := by exact_mod_cast hn
  have hnR : (10000 : ℝ) ≤ n := by exact_mod_cast hn0
  have hex : ∃ a ∈ S, a + e ∈ S := by
    rcases le_total a₀ b₀ with h | h
    · refine ⟨a₀, ha₀, ?_⟩
      rw [he, abs_of_nonpos (by linarith)]
      simpa using hb₀
    · refine ⟨b₀, hb₀, ?_⟩
      rw [he, abs_of_nonneg (by linarith)]
      simpa using ha₀
  have hmult := multiples hSne hmin' hSS hSD hDn he1 he2 hex hbadcard hSM hMR hnR
  have he0 : 0 < e := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (S.card : ℝ) - n / 100 - 6 := ⟨_, rfl⟩
  -- every distance up to `R` is a multiple of `e`
  have hsmall : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ R → ∃ i : ℕ, dist a b = i * e := by
    intro a ha b hb hab
    obtain ⟨i, hi⟩ : ∃ i, i = ⌊dist a b / e⌋₊ := ⟨_, rfl⟩
    have hf1 : (i : ℝ) * e ≤ dist a b := by
      rw [← le_div_iff₀ he0, hi]
      exact Nat.floor_le (div_nonneg dist_nonneg he0.le)
    have hf2 : dist a b < (i + 1) * e := by
      rw [← div_lt_iff₀ he0, hi]
      exact Nat.lt_floor_add_one _
    refine ⟨i, ?_⟩
    by_contra hcon
    obtain ⟨s, hs, hs'⟩ := hmult i (by linarith)
    obtain ⟨s2, hs2, hs2'⟩ := hmult (i + 1) (by push_cast; linarith)
    have hi0 : 0 ≤ (i : ℝ) * e := by positivity
    have hi1 : 0 ≤ ((i + 1 : ℕ) : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0.le
    have h1 := hSA _ hs' s hs a ha b hb (by
      rw [add_sub_cancel_left, abs_of_nonneg hi0]; exact hcon)
    have h2 := hSA _ hs2' s2 hs2 a ha b hb (by
      rw [add_sub_cancel_left, abs_of_nonneg hi1]
      push_cast
      exact hf2.ne)
    rw [add_sub_cancel_left, abs_of_nonneg hi0, abs_of_nonneg (by linarith)] at h1
    rw [add_sub_cancel_left, abs_of_nonneg hi1] at h2
    push_cast at h2
    rw [abs_of_neg (by linarith)] at h2
    linarith
  set Δ' := Δ.filter (fun d => R < d) with hΔ'
  have hΔ'card : (Δ'.card : ℝ) ≤ D - R + 1 := by
    have hSD' : (S.card : ℝ) - 1 ≤ D := by
      have h := two_step hSne (Finset.empty_subset S) hS1 hSD (by simp)
      rw [Finset.card_empty, Nat.cast_zero] at h
      have h2 := gap_le hSne (c := 1) hS1
      linarith [le_trans (le_abs_self _)
        (hSD _ (Finset.max'_mem S hSne) _ (Finset.min'_mem S hSne))]
    rcases Δ'.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero]; linarith
    · have h := gap_le_of_mem (c := 1) (lo := R) (hi := D) h0
        (fun s hs t ht hst => hΔsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hst)
        (fun s hs => (Finset.mem_filter.mp hs).2.le)
        (by
          intro s hs
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
          exact hD a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2)
      linarith
  -- exceptional points of the line
  set E1 := B.filter (fun a => X a + e ∉ S)
  have hE1 : E1.card ≤ M := by
    refine le_trans (Finset.card_le_card_of_injOn X (t := bad) ?_ ?_) hbadcard
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, h1, rfl⟩, h2⟩)
    · exact hinj.mono (fun a ha => (Finset.mem_filter.mp ha).1)
  set E3 := B.filter (fun a => X a = X p - e / 2)
  have hE3 : E3.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hb
    exact hinj h1 h3 (h2.trans h4.symm)
  have hη : 0 < (c - Y p) ^ 2 := by
    have : c - Y p ≠ 0 := fun h => hpc (by linarith)
    positivity
  set G := B.filter (fun a => X a + e ∈ S ∧ X a ≠ X p - e / 2)
  -- the larger one of the distances from `p` to the points `X a`, `X a + e` exceeds `R`
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ, ∀ a, f a = √((|X a + e / 2 - X p| + e / 2) ^ 2 + (c - Y p) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  have hGf : ∀ a ∈ G, f a ∈ Δ' := by
    intro a ha
    obtain ⟨haB, hae, haf⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp hae
    have h1 : dist a p ^ 2 = (X a - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hBc a haB]
    have h2 : dist b p ^ 2 = (X a + e - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hbt, hBc b hb]
    have hd1 : |X a - X p| < dist a p := abs_lt_of_sq_lt_sq (by rw [h1]; linarith) dist_nonneg
    have hd2 : |X a + e - X p| < dist b p :=
      abs_lt_of_sq_lt_sq (by rw [h2]; linarith) dist_nonneg
    have hdne : dist b p ≠ dist a p := by
      intro h
      rw [h, h1] at h2
      have h3 : e * (2 * (X a - X p) + e) = 0 := by linear_combination -h2
      rcases mul_eq_zero.mp h3 with h3 | h3
      · linarith
      · exact haf (by linarith)
    have hkey : |dist b p - dist a p| * (dist b p + dist a p) = e * |2 * (X a - X p) + e| := by
      have hs : 0 ≤ dist b p + dist a p := by positivity
      rw [abs_mul_nn _ hs, mul_comm e, abs_mul_nn _ (show 0 ≤ e by linarith)]
      congr 1
      linear_combination h2 - h1
    have htri : |2 * (X a - X p) + e| ≤ |X a - X p| + |X a + e - X p| := by
      have := abs_add_le (X a - X p) (X a + e - X p)
      rwa [show X a - X p + (X a + e - X p) = 2 * (X a - X p) + e by ring] at this
    have hs0 : 0 < dist b p + dist a p := by
      linarith [abs_nonneg (X a - X p), abs_nonneg (X a + e - X p)]
    have hlt : |dist b p - dist a p| < e := by
      by_contra hge
      have h4 : e * (dist b p + dist a p) ≤ e * |2 * (X a - X p) + e| := by
        rw [← hkey]; exact mul_le_mul_of_nonneg_right (not_lt.mp hge) hs0.le
      have h5 := le_of_mul_le_mul_left h4 (by linarith)
      linarith
    -- both distances cannot be multiples of `e`
    have hbig : ¬ (dist a p ≤ R ∧ dist b p ≤ R) := by
      rintro ⟨hra, hrb⟩
      obtain ⟨i, hi⟩ := hsmall a (hBA haB) p hp hra
      obtain ⟨j, hj⟩ := hsmall b (hBA hb) p hp hrb
      rw [hi, hj, ← sub_mul, abs_mul, abs_of_pos he0] at hlt
      have h3 : |(j : ℝ) - i| < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.mp h) he0.le
        linarith
      have h4 : ((j : ℤ) - i) = 0 := by
        have : |(j : ℤ) - i| < 1 := by exact_mod_cast h3
        exact Int.abs_lt_one_iff.mp this
      have h5 : j = i := by omega
      exact hdne (by rw [hi, hj, h5])
    rcases le_total 0 (X a + e / 2 - X p) with h | h
    · have hfa : f a = dist b p := by
        rw [hf, abs_of_nonneg h, show X a + e / 2 - X p + e / 2 = X a + e - X p by ring, ← h2,
          Real.sqrt_sq dist_nonneg]
      have hle : dist a p ≤ dist b p := by
        refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
        rw [h1, h2]; nlinarith
      rw [hfa]
      refine Finset.mem_filter.mpr ⟨hΔmem b (hBA hb) p hp, ?_⟩
      by_contra hcon
      exact hbig ⟨le_trans hle (not_lt.mp hcon), not_lt.mp hcon⟩
    · have hfa : f a = dist a p := by
        rw [hf, abs_of_nonpos h,
          show (-(X a + e / 2 - X p) + e / 2) ^ 2 = (X a - X p) ^ 2 by ring, ← h1,
          Real.sqrt_sq dist_nonneg]
      have hle : dist b p ≤ dist a p := by
        refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
        rw [h1, h2]; nlinarith
      rw [hfa]
      refine Finset.mem_filter.mpr ⟨hΔmem a (hBA haB) p hp, ?_⟩
      by_contra hcon
      exact hbig ⟨not_lt.mp hcon, le_trans hle (not_lt.mp hcon)⟩
  have hGcard : G.card ≤ 2 * Δ'.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := f) hGf 2 ?_
    intro r _
    have hF : ∀ z ∈ G.filter (fun a => f a = r), ∀ w ∈ G.filter (fun a => f a = r),
        |X z + e / 2 - X p| = |X w + e / 2 - X p| := by
      intro z hz w hw
      have h1 := (Finset.mem_filter.mp hz).2
      have h2 := (Finset.mem_filter.mp hw).2
      rw [← h2, hf, hf, Real.sqrt_inj (by positivity) (by positivity)] at h1
      have h3 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (add_right_cancel h1)
      linarith
    have hside : ∀ P : E → Prop, [DecidablePred P] →
        (∀ a ∈ G.filter (fun a => f a = r), ∀ b ∈ G.filter (fun a => f a = r),
          P a → P b → X a = X b) → ((G.filter (fun a => f a = r)).filter P).card ≤ 1 := by
      intro P _ hP
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hb
      exact hinj (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).1 (hP a h1 b h3 h2 h4)
    have hsum := Finset.card_filter_add_card_filter_not (s := G.filter (fun a => f a = r))
      (fun a => 0 ≤ X a + e / 2 - X p)
    have r1 := hside (fun a => 0 ≤ X a + e / 2 - X p) (by
      intro a ha b hb h1 h2
      have h3 := hF a ha b hb
      rw [abs_of_nonneg h1, abs_of_nonneg h2] at h3
      linarith)
    have r2 := hside (fun a => ¬ 0 ≤ X a + e / 2 - X p) (by
      intro a ha b hb h1 h2
      have h3 := hF a ha b hb
      rw [abs_of_neg (not_le.mp h1), abs_of_neg (not_le.mp h2)] at h3
      linarith)
    omega
  have hcover : B ⊆ E1 ∪ E3 ∪ G := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : X a + e ∈ S
    · by_cases h2 : X a = X p - e / 2
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h1, h2⟩)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨ha, h1⟩))
  have hfin : S.card ≤ M + 1 + 2 * Δ'.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (E1 ∪ E3) G
    have h3 := Finset.card_union_le E1 E3
    omega
  have hfin' : (S.card : ℝ) ≤ M + 1 + 2 * Δ'.card := by exact_mod_cast hfin
  linarith

/-- The almost collinear case in coordinates. -/
lemma line_rich_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} (hcard : A.card = n) {D : ℝ}
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : 100 * M ≤ 24 * n) (hn0 : 10000 ≤ n) : False := by
  classical
  have hall : ∀ p ∈ A, Y p = c := fun p hp =>
    line_rich hXY hsep hD hDn hBA hBc hBcard hn hn0 hp
  have hd : ∀ a ∈ A, ∀ b ∈ A, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hall a ha, hall b hb])
  have hinj : Set.InjOn X (A : Set E) := by
    intro a ha b hb hab
    have h := hd a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  have hSc : (A.image X).card = n := by rw [Finset.card_image_of_injOn hinj, hcard]
  have hne : (A.image X).Nonempty := Finset.card_pos.mp (by omega)
  have h := gap_le hne (c := 1) (by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hd a ha b hb]
    exact one_le_dist hsep ha hb (fun h => hst (by rw [h])))
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  rw [← ha', ← hb', hSc] at h
  linarith [le_trans (le_abs_self _) (abs_X_le hXY a b), hD a ha b hb]

end Plane

open scoped EuclideanGeometry

lemma dist_sq_coords (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Rotated coordinates: `a * p 0 + b * p 1` is the coordinate in direction (a, b). -/
lemma dist_sq_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p q : ℝ²) :
    dist p q ^ 2 = ((b * p 0 - a * p 1) - (b * q 0 - a * q 1)) ^ 2 +
      ((a * p 0 + b * p 1) - (a * q 0 + b * q 1)) ^ 2 := by
  rw [dist_sq_coords]
  linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * hab

lemma dist_le_diam (A : Finset ℝ²) : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) :=
  fun _ hp _ hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq


end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 10000] with n hn0 A hcard hsep hs
  obtain ⟨B, hBA, hBcard10, hcol⟩ := hs
  have hBcard : n ≤ B.card + 6 * n / 25 := by omega
  have hn : 100 * (6 * n / 25) ≤ 24 * n := by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hp)).mp hcol
  obtain ⟨r, hr⟩ := hv q (Finset.mem_coe.mpr hq)
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hpq
    rw [hr]; simp
  have hnorm : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hcon
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv0
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := ⟨_, rfl⟩
  have hpos : 0 < h := hh ▸ Real.sqrt_pos.mpr hnorm
  have hsq : h ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [hh, Real.sq_sqrt hnorm.le]
  have hab : (-(v 1) / h) ^ 2 + (v 0 / h) ^ 2 = 1 := by
    field_simp
    linarith
  refine line_rich_false (dist_sq_rot hab) hsep hcard (dist_le_diam A) hlt (c :=
    -(v 1) / h * p 0 + v 0 / h * p 1) hBA ?_ hBcard hn hn0
  intro z hz
  obtain ⟨s, hs⟩ := hv z (Finset.mem_coe.mpr hz)
  have h0 : z 0 = s * v 0 + p 0 := by rw [hs]; simp
  have h1 : z 1 = s * v 1 + p 1 := by rw [hs]; simp
  rw [h0, h1]
  ring

import OMAStatements.S_mo_283401

namespace ZetaAux

lemma exists_lower {A : Type*} [Fintype A] [DecidableEq A] (c : A → ℝ) (k : ℕ)
    (hk : k ≤ Fintype.card A) :
    ∃ S : Finset A, S.card = k ∧ ∀ a ∈ S, ∀ b ∉ S, c a ≤ c b := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, hS, hlow⟩ := ih (by omega)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ]
      omega
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.univ \ S) c hne
    have hbS : b ∉ S := by simpa using hb
    refine ⟨insert b S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hbS, hS]
    · intro a ha b' hb'
      rw [Finset.mem_insert] at ha
      rw [Finset.mem_insert, not_or] at hb'
      rcases ha with rfl | ha
      · exact hbmin b' (by simpa using hb'.2)
      · exact hlow a ha b' hb'.2

lemma key_ineq {A : Type*} [Fintype A] [DecidableEq A] (c s : A → ℝ) (S : Finset A)
    (hc : ∀ a, 0 ≤ c a) (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∀ a, s a ≤ 1)
    (hlow : ∀ a ∈ S, ∀ b ∉ S, c a ≤ c b) (hsum : (S.card : ℝ) ≤ ∑ a, s a) :
    ∑ a ∈ S, c a ≤ ∑ a, s a * c a := by
  have hsplit : ∑ a, s a * c a = ∑ b ∈ Finset.univ \ S, s b * c b + ∑ a ∈ S, s a * c a :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hsplit2 : ∑ a, s a = ∑ b ∈ Finset.univ \ S, s b + ∑ a ∈ S, s a :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hcardS : ∑ a ∈ S, (1 : ℝ) = S.card := by simp
  by_cases hT : (Finset.univ \ S).Nonempty
  · obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image (Finset.univ \ S) c hT
    have hb0S : b0 ∉ S := by simpa using hb0
    have h1 : ∑ a ∈ S, (s a * c b0 - c b0) ≤ ∑ a ∈ S, (s a * c a - c a) :=
      Finset.sum_le_sum fun a ha => by
        have := hlow a ha b0 hb0S
        have h1 := hs1 a
        nlinarith
    have h2 : ∑ b ∈ Finset.univ \ S, s b * c b0 ≤ ∑ b ∈ Finset.univ \ S, s b * c b :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hmin b hb) (hs0 b)
    have e1 : ∑ a ∈ S, (s a * c b0 - c b0) = (∑ a ∈ S, s a) * c b0 - S.card * c b0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ b ∈ Finset.univ \ S, s b * c b0 = (∑ b ∈ Finset.univ \ S, s b) * c b0 := by
      rw [Finset.sum_mul]
    have e3 : ∑ a ∈ S, (s a * c a - c a) = ∑ a ∈ S, s a * c a - ∑ a ∈ S, c a :=
      Finset.sum_sub_distrib _ _
    have hnn : 0 ≤ c b0 := hc b0
    have hfin : 0 ≤ ((∑ a, s a) - S.card) * c b0 := mul_nonneg (by linarith) hnn
    nlinarith
  · have hTe : Finset.univ \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have hSu : S = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset] at hTe
      exact Finset.eq_univ_of_forall fun a => hTe (Finset.mem_univ a)
    subst hSu
    have hz : ∑ a, (1 - s a) = 0 := by
      apply le_antisymm
      · rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum ⊢
        linarith
      · exact Finset.sum_nonneg fun a _ => by linarith [hs1 a]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by linarith [hs1 a])).mp hz
    have hs : ∀ a, s a = 1 := fun a => by linarith [hz' a (Finset.mem_univ a)]
    simp [hs]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx0 hx1 hdeg
  set s : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e with hs
  have hs_ge : ∀ a, 1 / 2 ≤ s a := fun a => (hdeg a).1
  have hs_le : ∀ a, s a ≤ 1 := fun a => (hdeg a).2
  have hs0 : ∀ a, 0 ≤ s a := fun a => by linarith [hs_ge a]
  have hne : ∀ a, ∃ e ∈ E, e.1 = a ∧ ∀ e' ∈ E, e'.1 = a → w e ≤ w e' := by
    intro a
    have hn : (E.filter (fun e => e.1 = a)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hs_ge a
      simp only [hs, h, Finset.sum_empty] at this
      linarith
    obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image _ w hn
    exact ⟨e0, (Finset.mem_filter.mp he0).1, (Finset.mem_filter.mp he0).2,
      fun e' he' h' => hmin e' (Finset.mem_filter.mpr ⟨he', h'⟩)⟩
  choose g hgE hg1 hgmin using hne
  have htot : ∑ e ∈ E, x e = ∑ a, s a :=
    (Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := fun e => e.1)
      (fun _ _ => Finset.mem_univ _) x).symm
  have hcost : ∑ e ∈ E, x e * w e = ∑ a, ∑ e ∈ E.filter (fun e => e.1 = a), x e * w e :=
    (Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := fun e => e.1)
      (fun _ _ => Finset.mem_univ _) (fun e => x e * w e)).symm
  have hcost2 : ∑ a, s a * w (g a) ≤ ∑ e ∈ E, x e * w e := by
    rw [hcost]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    have he' := Finset.mem_filter.mp he
    exact mul_le_mul_of_nonneg_left (hgmin a e he'.1 he'.2) (hx0 e he'.1)
  have hsA : ∑ a, s a ≤ Fintype.card A := by
    calc ∑ a, s a ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => hs_le a
      _ = Fintype.card A := by simp
  have hk_le : ((Nat.floor (∑ e ∈ E, x e) : ℕ) : ℝ) ≤ ∑ a, s a := by
    rw [← htot]
    exact Nat.floor_le (Finset.sum_nonneg fun e he => hx0 e he)
  have hkA : Nat.floor (∑ e ∈ E, x e) ≤ Fintype.card A := by
    have : ((Nat.floor (∑ e ∈ E, x e) : ℕ) : ℝ) ≤ (Fintype.card A : ℝ) := hk_le.trans hsA
    exact_mod_cast this
  obtain ⟨S, hScard, hlow⟩ := ZetaAux.exists_lower (fun a => w (g a)) _ hkA
  have hinj : Function.Injective g := by
    intro a b hab
    have := congrArg Prod.fst hab
    rwa [hg1, hg1] at this
  refine ⟨S.image g, ?_, ?_, ?_, ?_⟩
  · exact Finset.image_subset_iff.mpr fun a _ => hgE a
  · intro a
    rw [Finset.card_le_one]
    intro e1 h1 e2 h2
    rw [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨a1, _, rfl⟩, h1'⟩ := h1
    obtain ⟨⟨a2, _, rfl⟩, h2'⟩ := h2
    rw [hg1] at h1' h2'
    rw [h1', h2']
  · rw [Finset.card_image_of_injective _ hinj, hScard]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine le_trans ?_ hcost2
    refine ZetaAux.key_ineq (fun a => w (g a)) s S (fun a => hw _ (hgE a)) hs0 hs_le hlow ?_
    rw [hScard]
    exact hk_le

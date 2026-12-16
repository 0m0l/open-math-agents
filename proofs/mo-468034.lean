import OMAStatements.S_mo_468034

namespace OMA.P_mo_468034

open OMA.S_mo_468034

private lemma val_one {Prime G : Type} [CommGroup G] {ord : Prime → G → ℤ}
    (hval : IsValFamily ord) (D : Prime) : ord D 1 = 0 := by
  have h : ord D (1 * 1) = ord D 1 + ord D 1 := hval D 1 1
  rw [mul_one] at h
  have h0 : ord D 1 + 0 = ord D 1 + ord D 1 := by
    rw [Int.add_zero]
    exact h
  exact (Int.add_left_cancel h0).symm

private lemma val_inv {Prime G : Type} [CommGroup G] {ord : Prime → G → ℤ}
    (hval : IsValFamily ord) (D : Prime) (f : G) : ord D f⁻¹ = -ord D f := by
  have h : ord D (f * f⁻¹) = ord D f + ord D f⁻¹ := hval D f f⁻¹
  rw [mul_inv_cancel, val_one hval] at h
  have h0 : ord D f + ord D f⁻¹ = ord D f + (-ord D f) := by
    rw [Int.add_right_neg]
    exact h.symm
  exact Int.add_left_cancel h0

private lemma val_mul_inv {Prime G : Type} [CommGroup G] {ord : Prime → G → ℤ}
    (hval : IsValFamily ord) (D : Prime) (f g : G) :
    ord D (f * g⁻¹) = ord D f - ord D g := by
  rw [hval, val_inv hval, Int.sub_eq_add_neg]

private lemma int_sub_shift (a b c d : ℤ) :
    (a + c) - (b + d) - (a - b) = c - d := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h : a + c + (-b + -d) + (-a + b) = c + -d + ((a + -a) + (-b + b)) := by ac_rfl
  rw [h, Int.add_right_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]

private lemma int_sub_cancel_right (a b c : ℤ) :
    (a - c) - (b - c) = a - b := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h : a + -c + (-b + c) = a + -b + (-c + c) := by ac_rfl
  rw [h, Int.add_left_neg, Int.add_zero]

private lemma int_sub_sub_eq (a b c : ℤ) :
    (a - c) - (b - c) = a - b :=
  int_sub_cancel_right a b c

private lemma rel_canonical_part {PrimeX PrimeY G : Type} [CommGroup G]
    (strict : PrimeX → PrimeY)
    (ordX : PrimeX → G → ℤ) (ordY : PrimeY → G → ℤ)
    (KX : PrimeX → ℤ) (hStarKX KY : PrimeY → ℤ)
    (hvalY : IsValFamily ordY)
    (hagree : ∀ P f, ordY (strict P) f = ordX P f)
    (hhartogs : ∀ f, (∀ P, ordX P f = 0) → ∀ D, ordY D f = 0)
    (hpull : ∀ P, hStarKX (strict P) = KX P)
    (hform : ∃ ωY : PrimeY → ℤ, LinearEquivDiv ordY ωY KY ∧ ∀ P, ωY (strict P) = KX P) :
    (∀ (u v : G),
      LinearEquivDiv ordY
        (fun D => (KY D + ordY D v) - (hStarKX D + ordY D u))
        (fun D => KY D - hStarKX D)) ∧
    (∃ E : PrimeY → ℤ,
      SupportedOnExc strict E ∧
      LinearEquivDiv ordY E (fun D => KY D - hStarKX D)) ∧
    (∀ E₁ E₂ : PrimeY → ℤ,
      SupportedOnExc strict E₁ →
      SupportedOnExc strict E₂ →
      LinearEquivDiv ordY E₁ (fun D => KY D - hStarKX D) →
      LinearEquivDiv ordY E₂ (fun D => KY D - hStarKX D) →
      E₁ = E₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    refine ⟨v * u⁻¹, fun D => ?_⟩
    rw [int_sub_shift, val_mul_inv hvalY]
  · rcases hform with ⟨ωY, ⟨f, hf⟩, hωX⟩
    refine ⟨fun D => ωY D - hStarKX D, ?_, ⟨f, fun D => ?_⟩⟩
    · rintro D ⟨P, rfl⟩
      dsimp only
      rw [hωX P, hpull P, Int.sub_self]
    · rw [int_sub_cancel_right, hf D]
  · intro E₁ E₂ hE₁ hE₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    have hdiff : ∀ D, E₁ D - E₂ D = ordY D (f₁ * f₂⁻¹) := by
      intro D
      rw [val_mul_inv hvalY, ← hf₁ D, ← hf₂ D, int_sub_sub_eq]
    have hX : ∀ P, ordX P (f₁ * f₂⁻¹) = 0 := by
      intro P
      rw [← hagree P (f₁ * f₂⁻¹), ← hdiff (strict P),
        hE₁ (strict P) ⟨P, rfl⟩, hE₂ (strict P) ⟨P, rfl⟩, Int.sub_self]
    have hY : ∀ D, ordY D (f₁ * f₂⁻¹) = 0 := hhartogs (f₁ * f₂⁻¹) hX
    funext D
    have h0 : E₁ D - E₂ D = 0 := by
      rw [hdiff D, hY D]
    exact Int.sub_eq_zero.mp h0

private def partialPullback {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R)
    (m : ℕ) : Fin d → (Fin d → R) :=
  fun j => if j.1 < m then stdBasis d j else blowupPullback u j

private lemma partialPullback_one {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R) :
    partialPullback u 1 = blowupPullback u := by
  funext j
  dsimp only [partialPullback]
  by_cases hj : j.1 < 1
  · have hj0 : j.1 = 0 := Nat.lt_one_iff.mp hj
    rw [if_pos hj]
    dsimp only [blowupPullback]
    rw [dif_pos hj0]
  · rw [if_neg hj]

private lemma partialPullback_full {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R) :
    partialPullback u d = stdBasis d := by
  funext j
  dsimp only [partialPullback]
  rw [if_pos j.2]

private lemma partialPullback_step {R : Type} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (ω : (Fin d → (Fin d → R)) → R) (hω : IsAltMultilinear d ω)
    (u : Fin d → R) (m : ℕ) (hm1 : 1 ≤ m) (hmd : m < d) :
    ω (partialPullback u m) = u ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ *
      ω (partialPullback u (m + 1)) := by
  let k : Fin d := ⟨m, hmd⟩
  let z : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  have hzk : z ≠ k := by
    intro h
    have h0 : (0 : ℕ) = m := congrArg Fin.val h
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1) h0
  have hupd : partialPullback u m =
      updateSlot (partialPullback u (m + 1)) k (blowupPullback u k) := by
    funext j
    dsimp only [partialPullback, updateSlot]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_neg (Nat.lt_irrefl m)]
    · rw [if_neg hjk]
      have hjne : j.1 ≠ m := fun h => hjk (Fin.ext h)
      by_cases hjm : j.1 < m
      · rw [if_pos hjm, if_pos (Nat.lt_succ_of_lt hjm)]
      · have hjm1 : ¬ j.1 < m + 1 := by
          intro h
          cases Nat.lt_succ_iff_lt_or_eq.mp h with
          | inl hlt => exact hjm hlt
          | inr heq => exact hjne heq
        rw [if_neg hjm, if_neg hjm1]
  have hbk : blowupPullback u k =
      vecAdd (vecSmul (u k) (stdBasis d z)) (vecSmul (u z) (stdBasis d k)) := by
    dsimp only [blowupPullback]
    have hkne : k.1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
    rw [dif_neg hkne]
  rw [hupd, hbk, hω.1, hω.2.1, hω.2.1]
  have hzero : ω (updateSlot (partialPullback u (m + 1)) k (stdBasis d z)) = 0 := by
    apply hω.2.2 _ z k hzk
    dsimp only [updateSlot, partialPullback]
    rw [if_neg hzk, if_pos rfl, if_pos (Nat.zero_lt_succ m)]
  have hsame : updateSlot (partialPullback u (m + 1)) k (stdBasis d k) =
      partialPullback u (m + 1) := by
    funext j
    dsimp only [updateSlot, partialPullback]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos (Nat.lt_succ_self m)]
    · rw [if_neg hjk]
  rw [hzero, hsame, mul_zero, zero_add]

private lemma blowup_jacobian_det {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → (Fin d → R)) → R) (u : Fin d → R)
    (hω : IsAltMultilinear d ω) :
    ω (blowupPullback u) = (u ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩) ^ (d - 1) *
      ω (stdBasis d) := by
  have hind : ∀ r : ℕ, r ≤ d - 1 →
      ω (partialPullback u (d - r)) =
        (u ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩) ^ r * ω (stdBasis d) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero, partialPullback_full, pow_zero, one_mul]
    | succ r ih =>
      intro hr
      have hm1 : 1 ≤ d - (r + 1) := by
        have h1 : r + 1 + 1 ≤ d := by
          have := Nat.add_le_add_right hr 1
          rwa [Nat.sub_add_cancel hd] at this
        exact Nat.le_sub_of_add_le' h1
      have hmd : d - (r + 1) < d := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) (Nat.succ_pos r)
      have hsucc : d - (r + 1) + 1 = d - r := by
        have hr1 : r + 1 ≤ d := Nat.le_trans hr (Nat.sub_le d 1)
        have hsub : d - r = d - (r + 1) + 1 := by
          rw [Nat.sub_succ]
          exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hr1))).symm
        exact hsub.symm
      rw [partialPullback_step hd ω hω u (d - (r + 1)) hm1 hmd, hsucc,
        ih (Nat.le_of_succ_le hr), ← mul_assoc, pow_succ']
  have h1 : d - (d - 1) = 1 := by
    have := Nat.sub_sub_self hd
    exact this
  have hres := hind (d - 1) (Nat.le_refl (d - 1))
  rwa [h1, partialPullback_one] at hres

private lemma cyclic_alt_bilinear_zero {R M N : Type} [CommRing R] [AddCommGroup N]
    (act : R → M → M) (actN : R → N → N) (η : M → M → N)
    (hact0 : ∀ r : R, actN r 0 = 0)
    (hη : IsAltBilinear act actN η)
    (hcyc : ∃ g : M, ∀ x : M, ∃ r : R, x = act r g) :
    ∀ x y : M, η x y = 0 := by
  rcases hcyc with ⟨g, hg⟩
  intro x y
  rcases hg x with ⟨r, rfl⟩
  rcases hg y with ⟨s, rfl⟩
  rw [hη.1, hη.2.1, hη.2.2, hact0, hact0]

end OMA.P_mo_468034

theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro PrimeX PrimeY G _ strict ordX ordY KX hStarKX KY hvalY hagree hhartogs hpull hform
    exact OMA.P_mo_468034.rel_canonical_part strict ordX ordY KX hStarKX KY
      hvalY hagree hhartogs hpull hform
  · intro R _ d hd ω u hω
    exact OMA.P_mo_468034.blowup_jacobian_det d hd ω u hω
  · intro R M N _ _ act actN η hact0 hη hcyc
    exact OMA.P_mo_468034.cyclic_alt_bilinear_zero act actN η hact0 hη hcyc

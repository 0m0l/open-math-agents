import OMAStatements.S_oeis_a343419

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma mem_diffSet_iff (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : ℤ) :
    z ∈ OMA.S_oeis_a343419.diffSet n σ ↔
      ∃ i j : Fin n, i ≤ j ∧ ((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ) = z := by
  unfold OMA.S_oeis_a343419.diffSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

private lemma diffSet_revPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a343419.diffSet n (Fin.revPerm.trans σ) =
      (OMA.S_oeis_a343419.diffSet n σ).image (fun z : ℤ => -z) := by
  ext z
  simp only [Finset.mem_image, mem_diffSet_iff, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    refine ⟨-(z), ⟨j.rev, i.rev, Fin.rev_le_rev.mpr hij, ?_⟩, neg_neg z⟩
    linarith
  · rintro ⟨w, ⟨i, j, hij, hw⟩, rfl⟩
    refine ⟨j.rev, i.rev, Fin.rev_le_rev.mpr hij, ?_⟩
    rw [Fin.rev_rev, Fin.rev_rev]
    linarith

private lemma neg_image_involutive (D : Finset ℤ) :
    (D.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) = D := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨-z, ⟨z, hz, rfl⟩, neg_neg z⟩

private lemma diameter_sign_dichotomy {n : ℕ} (hn2 : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (- ((n - 1 : ℕ) : ℤ) ∈ OMA.S_oeis_a343419.diffSet n σ) ↔
      ¬ (((n - 1 : ℕ) : ℤ) ∈ OMA.S_oeis_a343419.diffSet n σ) := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [u₀, u₁] at hv
    omega
  have hpos_ne : σ.symm u₀ ≠ σ.symm u₁ := fun h => hu_ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · constructor
    · intro _ hpos
      rw [mem_diffSet_iff] at hpos
      rcases hpos with ⟨i, j, hij, heq⟩
      have hi_lt : (σ i : ℕ) < n := (σ i).isLt
      have hj_lt : (σ j : ℕ) < n := (σ j).isLt
      have hi_eq : σ i = u₁ := by
        ext
        dsimp [u₁]
        omega
      have hj_eq : σ j = u₀ := by
        ext
        dsimp [u₀]
        omega
      have hi_symm : i = σ.symm u₁ := by rw [← hi_eq, Equiv.symm_apply_apply]
      have hj_symm : j = σ.symm u₀ := by rw [← hj_eq, Equiv.symm_apply_apply]
      rw [hi_symm, hj_symm] at hij
      exact not_le_of_gt hlt hij
    · intro _
      rw [mem_diffSet_iff]
      refine ⟨σ.symm u₀, σ.symm u₁, le_of_lt hlt, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp [u₀, u₁]
      omega
  · constructor
    · intro hneg
      exfalso
      rw [mem_diffSet_iff] at hneg
      rcases hneg with ⟨i, j, hij, heq⟩
      have hi_lt : (σ i : ℕ) < n := (σ i).isLt
      have hj_lt : (σ j : ℕ) < n := (σ j).isLt
      have hi_eq : σ i = u₀ := by
        ext
        dsimp [u₀]
        omega
      have hj_eq : σ j = u₁ := by
        ext
        dsimp [u₁]
        omega
      have hi_symm : i = σ.symm u₀ := by rw [← hi_eq, Equiv.symm_apply_apply]
      have hj_symm : j = σ.symm u₁ := by rw [← hj_eq, Equiv.symm_apply_apply]
      rw [hi_symm, hj_symm] at hij
      exact not_le_of_gt hgt hij
    · intro hnot_pos
      exfalso
      apply hnot_pos
      rw [mem_diffSet_iff]
      refine ⟨σ.symm u₁, σ.symm u₀, le_of_lt hgt, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp [u₀, u₁]
      omega

private noncomputable def negHalf (n : ℕ) : Finset (Finset ℤ) :=
  (((Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (OMA.S_oeis_a343419.diffSet n)).filter
      fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)

private lemma a343419_eq_two_mul_negHalf {n : ℕ} (hn2 : 2 ≤ n) :
    OMA.S_oeis_a343419.a343419 n = 2 * (negHalf n).card := by
  unfold OMA.S_oeis_a343419.a343419 negHalf
  set allD := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (OMA.S_oeis_a343419.diffSet n)
  let negD := allD.filter (fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)
  let posD := allD.filter (fun D => ¬ (- ((n - 1 : ℕ) : ℤ) ∈ D))
  have hsplit : allD.card = negD.card + posD.card :=
    (Finset.card_filter_add_card_filter_not (fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)).symm
  have himg_eq : negD.image (fun D : Finset ℤ => D.image (fun z : ℤ => -z)) = posD := by
    ext E
    simp only [Finset.mem_image, negD, posD, Finset.mem_filter, allD, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨D, ⟨⟨σ, rfl⟩, hneg_mem⟩, rfl⟩
      refine ⟨⟨Fin.revPerm.trans σ, diffSet_revPerm n σ⟩, ?_⟩
      rw [← diffSet_revPerm n σ, diameter_sign_dichotomy hn2 (Fin.revPerm.trans σ), not_not,
        diffSet_revPerm n σ, Finset.mem_image]
      exact ⟨- ((n - 1 : ℕ) : ℤ), hneg_mem, neg_neg _⟩
    · rintro ⟨⟨σ, rfl⟩, hnot_neg⟩
      refine ⟨OMA.S_oeis_a343419.diffSet n (Fin.revPerm.trans σ),
        ⟨⟨Fin.revPerm.trans σ, rfl⟩, ?_⟩, ?_⟩
      · rw [diameter_sign_dichotomy hn2 σ, not_not] at hnot_neg
        rw [diffSet_revPerm n σ, Finset.mem_image]
        exact ⟨((n - 1 : ℕ) : ℤ), hnot_neg, rfl⟩
      · rw [diffSet_revPerm n σ, neg_image_involutive]
  have hinj : Set.InjOn (fun D : Finset ℤ => D.image (fun z : ℤ => -z)) (negD : Set (Finset ℤ)) := by
    intro D₁ _ D₂ _ heq
    have h1 : (D₁.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) =
        (D₂.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) :=
      congrArg (fun S : Finset ℤ => S.image (fun z : ℤ => -z)) heq
    rwa [neg_image_involutive, neg_image_involutive] at h1
  have hcard_eq : negD.card = posD.card := by
    rw [← himg_eq, Finset.card_image_of_injOn hinj]
  change allD.card = 2 * negD.card
  omega

private lemma a343419_zero : OMA.S_oeis_a343419.a343419 0 = 1 := by
  unfold OMA.S_oeis_a343419.a343419
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.image_singleton, Finset.card_singleton]

private lemma a343419_one : OMA.S_oeis_a343419.a343419 1 = 1 := by
  unfold OMA.S_oeis_a343419.a343419
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.image_singleton, Finset.card_singleton]

private lemma a343419_two : OMA.S_oeis_a343419.a343419 2 = 2 := by
  rw [a343419_eq_two_mul_negHalf (by omega)]
  have hneg2 : negHalf 2 = {OMA.S_oeis_a343419.diffSet 2 1} := by
    ext D
    simp only [negHalf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨σ, rfl⟩, hmem⟩
      rw [mem_diffSet_iff] at hmem
      rcases hmem with ⟨i, j, hij, heq⟩
      have hi_lt : (σ i : ℕ) < 2 := (σ i).isLt
      have hj_lt : (σ j : ℕ) < 2 := (σ j).isLt
      have hij_lt : (i : ℕ) < 2 ∧ (j : ℕ) < 2 := ⟨i.isLt, j.isLt⟩
      have h_ij_le : (i : ℕ) ≤ (j : ℕ) := hij
      have h_si_0 : (σ i : ℕ) = 0 := by omega
      have h_sj_1 : (σ j : ℕ) = 1 := by omega
      have hij_ne : i ≠ j := by
        intro h
        rw [h] at h_si_0
        omega
      have hi0 : i = 0 := by
        ext
        change (i : ℕ) = 0
        have : (i : ℕ) ≠ (j : ℕ) := fun h => hij_ne (Fin.ext h)
        omega
      have hj1 : j = 1 := by
        ext
        change (j : ℕ) = 1
        have : (i : ℕ) ≠ (j : ℕ) := fun h => hij_ne (Fin.ext h)
        omega
      have hσ1 : σ = 1 := by
        ext k
        rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by have := k.isLt; omega) with hk0 | hk1
        · have hk : k = i := Fin.ext (by rw [hk0]; exact (congrArg Fin.val hi0).symm)
          rw [hk, h_si_0, Equiv.Perm.one_apply, hi0]
          rfl
        · have hk : k = j := Fin.ext (by rw [hk1]; exact (congrArg Fin.val hj1).symm)
          rw [hk, h_sj_1, Equiv.Perm.one_apply, hj1]
          rfl
      rw [hσ1]
    · rintro rfl
      refine ⟨⟨1, rfl⟩, ?_⟩
      rw [mem_diffSet_iff]
      exact ⟨0, 1, by decide, by decide⟩
  rw [hneg2, Finset.card_singleton]

private lemma main_from_hyps
    (h1 : ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → (negHalf n).card ≤ OMA.S_oeis_a343419.a343419 (n - 1))
    (h2 : ∀ n : ℕ, 4 ≤ n → n % 2 = 0 → (negHalf n).card ≤ OMA.S_oeis_a343419.a343419 (n - 1)) :
    type_of% @OMA.S_oeis_a343419.main := by
  intro n hn1
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
  · rw [a343419_one, Nat.sub_self, a343419_zero]
    omega
  · rw [a343419_two, show 2 - 1 = 1 from rfl, a343419_one]
  · rw [a343419_eq_two_mul_negHalf (by omega)]
    by_cases hodd : n % 2 = 1
    · exact Nat.mul_le_mul_left 2 (h1 n hn3 hodd)
    · exact Nat.mul_le_mul_left 2 (h2 n (by omega) (by omega))

namespace OMA.R_oeis_a343419_R1

/-- Half-space difference-set bound for odd n ≥ 3 after factoring out the reversal-negation
involution: the number of permutation difference sets containing -(n - 1) is at most a343419(n - 1). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).image
      (OMA.S_oeis_a343419.diffSet n)).filter
        fun D => - ((n - 1 : ℕ) : ℤ) ∈ D).card ≤
      OMA.S_oeis_a343419.a343419 (n - 1)

/-- Half-space difference-set bound for even n ≥ 4 after factoring out the reversal-negation
involution: the number of permutation difference sets containing -(n - 1) is at most a343419(n - 1). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).image
      (OMA.S_oeis_a343419.diffSet n)).filter
        fun D => - ((n - 1 : ℕ) : ℤ) ∈ D).card ≤
      OMA.S_oeis_a343419.a343419 (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343419.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a343419.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n hn3 _
    have h := hmain n (by omega)
    rw [a343419_eq_two_mul_negHalf (by omega)] at h
    unfold negHalf at h
    omega
  · intro n hn4 _
    have h := hmain n (by omega)
    rw [a343419_eq_two_mul_negHalf (by omega)] at h
    unfold negHalf at h
    omega

end OMA.R_oeis_a343419_R1

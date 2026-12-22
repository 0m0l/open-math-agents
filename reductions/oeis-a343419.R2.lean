import OMAStatements.S_oeis_a343419

/-!
# Reduction of OEIS A343419

Official target: `OMA.S_oeis_a343419.main`,
`∀ n, 1 ≤ n → a343419 n ≤ 2 * a343419 (n - 1)`.
The official `a343419 n` is the number of distinct `diffSet`s
`{ σ i - σ j | i ≤ j }` as `σ` ranges over `Equiv.Perm (Fin n)`.

Working fingerprints use later-minus-earlier differences
`{ σ j - σ i | i ≤ j }`. That set is the negation of the official
`diffSet`, so the two images have the same cardinality.
-/

noncomputable section

open scoped Classical
open Set Equiv

namespace OMA.R_oeis_a343419_R2

open OMA.S_oeis_a343419

variable {n : ℕ}

/-! ## Later-minus-earlier fingerprints -/

/-- Later-minus-earlier differences. The official `diffSet` is the
negation of this set (including `0` when `n ≥ 1`). -/
private def laterDiff (n : ℕ) (σ : Perm (Fin n)) : Set ℤ :=
  {z | ∃ i j : Fin n, i ≤ j ∧ z = ((σ j : ℕ) : ℤ) - ((σ i : ℕ) : ℤ)}

private def missPos (S : Set ℤ) (n : ℕ) : Set ℕ :=
  {g | 1 ≤ g ∧ g ≤ n - 1 ∧ (g : ℤ) ∉ S}

private def missNeg (S : Set ℤ) (n : ℕ) : Set ℕ :=
  {g | 1 ≤ g ∧ g ≤ n - 1 ∧ -(g : ℤ) ∉ S}

private def DS (n : ℕ) (σ : Perm (Fin n)) : Set ℕ × Set ℕ :=
  (missPos (laterDiff n σ) n, missNeg (laterDiff n σ) n)

private def Sset (n : ℕ) : Finset (Set ℕ × Set ℕ) :=
  (Finset.univ : Finset (Perm (Fin n))).image (DS n)

/-- Fingerprint count. Equal to official `a343419 n`. -/
private def a_fp (n : ℕ) : ℕ := (Sset n).card

private def oneSided (n : ℕ) : Finset (Set ℕ × Set ℕ) :=
  (Sset n).filter (fun D => D.1 = ∅ ∨ D.2 = ∅)

private def mixed (n : ℕ) : Finset (Set ℕ × Set ℕ) :=
  (Sset n).filter (fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅)

private def M (n : ℕ) : ℕ := (mixed n).card

lemma mem_Sset {D : Set ℕ × Set ℕ} :
    D ∈ Sset n ↔ ∃ σ : Perm (Fin n), DS n σ = D := by
  simp [Sset]

lemma a_fp_eq_oneSided_add_M (n : ℕ) :
    a_fp n = (oneSided n).card + M n := by
  unfold a_fp M oneSided mixed
  have hdisj : Disjoint
      ((Sset n).filter (fun D => D.1 = ∅ ∨ D.2 = ∅))
      ((Sset n).filter (fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅)) := by
    rw [Finset.disjoint_filter]
    intro D _ h1 h2
    rcases h1 with h1 | h1
    · exact h2.1 h1
    · exact h2.2 h1
  have hun :
      (Sset n).filter (fun D => D.1 = ∅ ∨ D.2 = ∅) ∪
        (Sset n).filter (fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅) = Sset n := by
    ext D
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hA : D.1 = ∅
      · exact Or.inl ⟨h, Or.inl hA⟩
      · by_cases hB : D.2 = ∅
        · exact Or.inl ⟨h, Or.inr hB⟩
        · exact Or.inr ⟨h, ⟨hA, hB⟩⟩
  calc
    (Sset n).card
        = ((Sset n).filter (fun D => D.1 = ∅ ∨ D.2 = ∅) ∪
            (Sset n).filter (fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅)).card := by rw [hun]
    _ = ((Sset n).filter (fun D => D.1 = ∅ ∨ D.2 = ∅)).card +
          ((Sset n).filter (fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅)).card :=
        Finset.card_union_of_disjoint hdisj

/-! ## Membership lemmas -/

lemma pos_mem_laterDiff (σ : Perm (Fin n)) {g : ℕ} (hg : 1 ≤ g) :
    (g : ℤ) ∈ laterDiff n σ ↔
      ∃ v w : Fin n, (w : ℕ) = (v : ℕ) + g ∧ σ.symm v < σ.symm w := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    refine ⟨σ i, σ j, ?_, ?_⟩
    · have : ((σ j : ℕ) : ℤ) = ((σ i : ℕ) : ℤ) + (g : ℤ) := by linarith
      exact_mod_cast this
    · simp only [symm_apply_apply]
      rcases lt_or_eq_of_le hij with h' | h'
      · exact h'
      · subst h'
        omega
  · rintro ⟨v, w, hw, hlt⟩
    refine ⟨σ.symm v, σ.symm w, le_of_lt hlt, ?_⟩
    simp only [apply_symm_apply]
    omega

lemma neg_mem_laterDiff (σ : Perm (Fin n)) {g : ℕ} (hg : 1 ≤ g) :
    -(g : ℤ) ∈ laterDiff n σ ↔
      ∃ v w : Fin n, (w : ℕ) = (v : ℕ) + g ∧ σ.symm w < σ.symm v := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    refine ⟨σ j, σ i, ?_, ?_⟩
    · have : ((σ i : ℕ) : ℤ) = ((σ j : ℕ) : ℤ) + (g : ℤ) := by linarith
      exact_mod_cast this
    · simp only [symm_apply_apply]
      rcases lt_or_eq_of_le hij with h' | h'
      · exact h'
      · subst h'
        omega
  · rintro ⟨v, w, hw, hlt⟩
    refine ⟨σ.symm w, σ.symm v, le_of_lt hlt, ?_⟩
    simp only [apply_symm_apply]
    omega

lemma mem_missPos (σ : Perm (Fin n)) (g : ℕ) :
    g ∈ missPos (laterDiff n σ) n ↔
      1 ≤ g ∧ g ≤ n - 1 ∧
        ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm w < σ.symm v := by
  simp only [missPos, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun v w hw => ?_⟩
    by_contra hc
    have hle : σ.symm v ≤ σ.symm w := le_of_not_gt hc
    have hne : σ.symm v ≠ σ.symm w := by
      intro he
      have := σ.symm.injective he
      subst this
      omega
    exact h3 ((pos_mem_laterDiff σ h1).2 ⟨v, w, hw, lt_of_le_of_ne hle hne⟩)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hm => ?_⟩
    obtain ⟨v, w, hw, hlt⟩ := (pos_mem_laterDiff σ h1).1 hm
    exact lt_asymm hlt (h3 v w hw)

lemma mem_missNeg (σ : Perm (Fin n)) (g : ℕ) :
    g ∈ missNeg (laterDiff n σ) n ↔
      1 ≤ g ∧ g ≤ n - 1 ∧
        ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm v < σ.symm w := by
  simp only [missNeg, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun v w hw => ?_⟩
    by_contra hc
    have hle : σ.symm w ≤ σ.symm v := le_of_not_gt hc
    have hne : σ.symm v ≠ σ.symm w := by
      intro he
      have := σ.symm.injective he
      subst this
      omega
    exact h3 ((neg_mem_laterDiff σ h1).2 ⟨v, w, hw, lt_of_le_of_ne hle hne.symm⟩)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hm => ?_⟩
    obtain ⟨v, w, hw, hlt⟩ := (neg_mem_laterDiff σ h1).1 hm
    exact lt_asymm hlt (h3 v w hw)

lemma missPos_add (σ : Perm (Fin n)) {g₁ g₂ : ℕ}
    (h₁ : g₁ ∈ missPos (laterDiff n σ) n)
    (h₂ : g₂ ∈ missPos (laterDiff n σ) n)
    (h : g₁ + g₂ ≤ n - 1) :
    g₁ + g₂ ∈ missPos (laterDiff n σ) n := by
  rw [mem_missPos] at *
  obtain ⟨a1, _, a3⟩ := h₁
  obtain ⟨_, _, b3⟩ := h₂
  refine ⟨by omega, h, fun v w hw => ?_⟩
  have hu : (v : ℕ) + g₁ < n := by omega
  exact lt_trans (b3 ⟨v.val + g₁, hu⟩ w (by simp; omega))
    (a3 v ⟨v.val + g₁, hu⟩ rfl)

lemma missNeg_add (σ : Perm (Fin n)) {g₁ g₂ : ℕ}
    (h₁ : g₁ ∈ missNeg (laterDiff n σ) n)
    (h₂ : g₂ ∈ missNeg (laterDiff n σ) n)
    (h : g₁ + g₂ ≤ n - 1) :
    g₁ + g₂ ∈ missNeg (laterDiff n σ) n := by
  rw [mem_missNeg] at *
  obtain ⟨a1, _, a3⟩ := h₁
  obtain ⟨_, _, b3⟩ := h₂
  refine ⟨by omega, h, fun v w hw => ?_⟩
  have hu : (v : ℕ) + g₁ < n := by omega
  exact lt_trans (a3 v ⟨v.val + g₁, hu⟩ rfl)
    (b3 ⟨v.val + g₁, hu⟩ w (by simp; omega))

lemma Sset_sub {D : Set ℕ × Set ℕ} (hD : D ∈ Sset n) :
    D.1 ⊆ Icc 1 (n - 1) ∧ D.2 ⊆ Icc 1 (n - 1) := by
  obtain ⟨σ, rfl⟩ := mem_Sset.1 hD
  exact ⟨fun g hg => ⟨hg.1, hg.2.1⟩, fun g hg => ⟨hg.1, hg.2.1⟩⟩

lemma top_side (hn : 2 ≤ n) {D : Set ℕ × Set ℕ} (hD : D ∈ Sset n) :
    (n - 1 ∈ D.1 ↔ n - 1 ∉ D.2) := by
  obtain ⟨σ, rfl⟩ := mem_Sset.1 hD
  simp only [DS, mem_missPos, mem_missNeg]
  have key : ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + (n - 1) →
      (v : ℕ) = 0 ∧ (w : ℕ) = n - 1 := by
    intro v w hw
    have := w.isLt
    omega
  have h0 : σ.symm ⟨0, by omega⟩ ≠ σ.symm ⟨n - 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val (σ.symm.injective h)
    simp at this
    omega
  constructor
  · rintro ⟨-, -, h1⟩ ⟨-, -, h2⟩
    exact lt_asymm (h1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp))
      (h2 ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp))
  · intro h
    rcases lt_or_gt_of_ne h0 with h' | h'
    · exfalso
      apply h
      refine ⟨by omega, le_rfl, fun v w hw => ?_⟩
      obtain ⟨hv, hw'⟩ := key v w hw
      rw [show v = ⟨0, by omega⟩ from Fin.ext hv,
          show w = ⟨n - 1, by omega⟩ from Fin.ext hw']
      exact h'
    · refine ⟨by omega, le_rfl, fun v w hw => ?_⟩
      obtain ⟨hv, hw'⟩ := key v w hw
      rw [show v = ⟨0, by omega⟩ from Fin.ext hv,
          show w = ⟨n - 1, by omega⟩ from Fin.ext hw']
      exact h'

/-! ## Official `a343419` equals the fingerprint count -/

private def laterDiffSet (n : ℕ) (σ : Perm (Fin n)) : Finset ℤ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≤ p.2).image
    fun p => ((σ p.2 : ℕ) : ℤ) - ((σ p.1 : ℕ) : ℤ)

lemma laterDiffSet_coe (n : ℕ) (σ : Perm (Fin n)) :
    (laterDiffSet n σ : Set ℤ) = laterDiff n σ := by
  ext z
  simp only [laterDiffSet, laterDiff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨⟨i, j⟩, hij, rfl⟩

lemma official_eq_neg (n : ℕ) (σ : Perm (Fin n)) :
    diffSet n σ = (laterDiffSet n σ).map ⟨Neg.neg, neg_injective⟩ := by
  ext z
  simp only [diffSet, laterDiffSet, Finset.mem_map, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    refine ⟨((σ j : ℕ) : ℤ) - ((σ i : ℕ) : ℤ), ⟨⟨i, j⟩, hij, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨⟨i, j⟩, hij, rfl⟩, hneg⟩
    exact ⟨⟨i, j⟩, hij, by linarith⟩

lemma map_neg_injective :
    Function.Injective (fun s : Finset ℤ => s.map ⟨Neg.neg, neg_injective⟩) := by
  intro a b h
  ext z
  have := Finset.ext_iff.mp h (-z)
  simpa [Finset.mem_map] using this

lemma a343419_eq_later (n : ℕ) :
    a343419 n = (Finset.univ.image (laterDiffSet n)).card := by
  unfold a343419
  have himg :
      (Finset.univ.image (diffSet n)) =
        (Finset.univ.image (laterDiffSet n)).image
          (fun s => s.map ⟨Neg.neg, neg_injective⟩) := by
    ext s
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨laterDiffSet n σ, ⟨σ, hσ, rfl⟩, (official_eq_neg n σ).symm⟩
    · rintro ⟨t, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, official_eq_neg n σ⟩
  rw [himg, Finset.card_image_of_injective _ map_neg_injective]

/-- Recover a later-difference set from its fingerprint. Correct for `n ≥ 1`. -/
private def laterOfDS (n : ℕ) (D : Set ℕ × Set ℕ) : Finset ℤ :=
  {0} ∪
    ((Finset.Icc 1 (n - 1)).filter (fun g => g ∉ D.1)).image Int.ofNat ∪
    ((Finset.Icc 1 (n - 1)).filter (fun g => g ∉ D.2)).image (fun g => -Int.ofNat g)

lemma laterDiff_bounds (n : ℕ) (σ : Perm (Fin n)) {z : ℤ}
    (hz : z ∈ laterDiff n σ) : -((n - 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((n - 1 : ℕ) : ℤ) := by
  obtain ⟨i, j, _, rfl⟩ := hz
  have := (σ i).isLt
  have := (σ j).isLt
  omega

lemma mem_laterOfDS {n : ℕ} {D : Set ℕ × Set ℕ} {z : ℤ} :
    z ∈ laterOfDS n D ↔
      z = 0 ∨
        (∃ g, g ∈ Finset.Icc 1 (n - 1) ∧ g ∉ D.1 ∧ z = (g : ℤ)) ∨
        (∃ g, g ∈ Finset.Icc 1 (n - 1) ∧ g ∉ D.2 ∧ z = -((g : ℤ))) := by
  set P := (Finset.Icc 1 (n - 1)).filter (fun g => g ∉ D.1)
  set N := (Finset.Icc 1 (n - 1)).filter (fun g => g ∉ D.2)
  unfold laterOfDS
  constructor
  · intro hz
    change z ∈ ({0} : Finset ℤ) ∪ P.image Int.ofNat ∪
        N.image (fun g => -Int.ofNat g) at hz
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with (h0 | hP) | hN
    · exact Or.inl h0
    · rw [Finset.mem_image (s := P) (f := Int.ofNat) (b := z)] at hP
      obtain ⟨g, hg, rfl⟩ := hP
      obtain ⟨hgI, hnot⟩ := Finset.mem_filter.mp hg
      exact Or.inr (Or.inl ⟨g, hgI, hnot, rfl⟩)
    · rw [Finset.mem_image (s := N) (f := fun g => -Int.ofNat g) (b := z)] at hN
      obtain ⟨g, hg, he⟩ := hN
      obtain ⟨hgI, hnot⟩ := Finset.mem_filter.mp hg
      exact Or.inr (Or.inr ⟨g, hgI, hnot, he.symm⟩)
  · intro h
    change z ∈ ({0} : Finset ℤ) ∪ P.image Int.ofNat ∪
        N.image (fun g => -Int.ofNat g)
    rcases h with h0 | ⟨g, hgI, hnot, rfl⟩ | ⟨g, hgI, hnot, rfl⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_singleton.mpr h0))))
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      exact Finset.mem_image_of_mem Int.ofNat
        (Finset.mem_filter.mpr ⟨hgI, hnot⟩)
    · refine Finset.mem_union.mpr (Or.inr ?_)
      exact Finset.mem_image_of_mem (fun g => -Int.ofNat g)
        (Finset.mem_filter.mpr ⟨hgI, hnot⟩)

lemma nat_cast_ne_zero_of {g : ℕ} (hg : 1 ≤ g) : (g : ℤ) ≠ 0 := by omega

lemma nat_cast_pos_ne_neg {g g' : ℕ} (hg : 1 ≤ g) : (g : ℤ) ≠ -((g' : ℤ)) := by
  have : (0 : ℤ) < g := by exact_mod_cast hg
  have : (0 : ℤ) ≤ g' := Nat.cast_nonneg _
  omega

lemma zero_mem_laterDiffSet (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    (0 : ℤ) ∈ laterDiffSet n σ := by
  let i : Fin n := ⟨0, by omega⟩
  exact Finset.mem_image.2 ⟨⟨i, i⟩, by simp, by simp⟩

lemma laterDiffSet_eq_laterOfDS (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    laterDiffSet n σ = laterOfDS n (DS n σ) := by
  ext z
  constructor
  · intro hz
    have hzS : z ∈ laterDiff n σ := by
      rw [← laterDiffSet_coe]; exact hz
    have hb := laterDiff_bounds n σ hzS
    rw [mem_laterOfDS]
    by_cases h0 : z = 0
    · exact Or.inl h0
    · by_cases hz0 : 0 ≤ z
      · refine Or.inr (Or.inl ⟨z.toNat, ?_, ?_, ?_⟩)
        · exact Finset.mem_Icc.mpr
            ⟨Nat.succ_le_of_lt (Int.pos_iff_toNat_pos.mp
              (lt_of_le_of_ne hz0 (Ne.symm h0))),
              Int.toNat_le.mpr hb.2⟩
        · intro hmiss
          have hzZ : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
          have : (z.toNat : ℤ) ∈ laterDiff n σ := by rwa [hzZ]
          exact hmiss.2.2 this
        · exact (Int.toNat_of_nonneg hz0).symm
      · refine Or.inr (Or.inr ⟨(-z).toNat, ?_, ?_, ?_⟩)
        · exact Finset.mem_Icc.mpr
            ⟨Nat.succ_le_of_lt (Int.pos_iff_toNat_pos.mp (by omega)),
              Int.toNat_le.mpr (by omega : -z ≤ ((n - 1 : ℕ) : ℤ))⟩
        · intro hmiss
          have hzZ : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          have hneg : -(((-z).toNat : ℤ)) = z := by rw [hzZ]; ring
          have : -(((-z).toNat : ℤ)) ∈ laterDiff n σ := by rwa [hneg]
          exact hmiss.2.2 this
        · have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          omega
  · intro hz
    rw [mem_laterOfDS] at hz
    rcases hz with h0 | ⟨g, hgI, hnot, rfl⟩ | ⟨g, hgI, hnot, rfl⟩
    · subst h0
      exact zero_mem_laterDiffSet hn σ
    · have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hgI).1
      have : (g : ℤ) ∈ laterDiff n σ := by
        by_contra h
        exact hnot ⟨hg1, (Finset.mem_Icc.mp hgI).2, h⟩
      simpa [← laterDiffSet_coe] using this
    · have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hgI).1
      have : -((g : ℤ)) ∈ laterDiff n σ := by
        by_contra h
        exact hnot ⟨hg1, (Finset.mem_Icc.mp hgI).2, h⟩
      simpa [← laterDiffSet_coe] using this

lemma laterOfDS_injOn (hn : 1 ≤ n) :
    (Sset n : Set (Set ℕ × Set ℕ)).InjOn (laterOfDS n) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hsub1 := Sset_sub (show D₁ ∈ Sset n from hD₁)
  have hsub2 := Sset_sub (show D₂ ∈ Sset n from hD₂)
  have recov_pos : ∀ D : Set ℕ × Set ℕ, D.1 ⊆ Icc 1 (n - 1) →
      ∀ g, g ∈ D.1 ↔ 1 ≤ g ∧ g ≤ n - 1 ∧ (g : ℤ) ∉ laterOfDS n D := by
    intro D hsub g
    constructor
    · intro hg
      have ⟨hg1, hg2⟩ : 1 ≤ g ∧ g ≤ n - 1 := hsub hg
      refine ⟨hg1, hg2, ?_⟩
      intro hmem
      rw [mem_laterOfDS] at hmem
      rcases hmem with hz0 | ⟨g', _, hnot, he⟩ | ⟨g', _, _, he⟩
      · exact (nat_cast_ne_zero_of hg1) hz0
      · have hgg' : g' = g := Nat.cast_injective he.symm
        subst hgg'
        exact hnot hg
      · exact nat_cast_pos_ne_neg (g' := g') hg1 he
    · intro ⟨hg1, hg2, hnot⟩
      by_contra hne
      have : (g : ℤ) ∈ laterOfDS n D := by
        rw [mem_laterOfDS]
        exact Or.inr (Or.inl ⟨g, Finset.mem_Icc.2 ⟨hg1, hg2⟩, hne, rfl⟩)
      exact hnot this
  have recov_neg : ∀ D : Set ℕ × Set ℕ, D.2 ⊆ Icc 1 (n - 1) →
      ∀ g, g ∈ D.2 ↔ 1 ≤ g ∧ g ≤ n - 1 ∧ -((g : ℤ)) ∉ laterOfDS n D := by
    intro D hsub g
    constructor
    · intro hg
      have ⟨hg1, hg2⟩ : 1 ≤ g ∧ g ≤ n - 1 := hsub hg
      refine ⟨hg1, hg2, ?_⟩
      intro hmem
      rw [mem_laterOfDS] at hmem
      rcases hmem with hz0 | ⟨g', _, _, he⟩ | ⟨g', _, hnot, he⟩
      · have : -((g : ℤ)) ≠ 0 := by omega
        exact this hz0
      · have : (0 : ℤ) ≤ g' := Nat.cast_nonneg _
        have : -((g : ℤ)) < 0 := by omega
        omega
      · have hgg' : g' = g := by
          have := congrArg Int.natAbs he
          simpa using this.symm
        subst hgg'
        exact hnot hg
    · intro ⟨hg1, hg2, hnot⟩
      by_contra hne
      have : -((g : ℤ)) ∈ laterOfDS n D := by
        rw [mem_laterOfDS]
        exact Or.inr (Or.inr ⟨g, Finset.mem_Icc.2 ⟨hg1, hg2⟩, hne, rfl⟩)
      exact hnot this
  apply Prod.ext
  · ext g
    constructor
    · intro hg
      have h := (recov_pos D₁ hsub1.1 g).1 hg
      have : (g : ℤ) ∉ laterOfDS n D₂ := heq ▸ h.2.2
      exact (recov_pos D₂ hsub2.1 g).2 ⟨h.1, h.2.1, this⟩
    · intro hg
      have h := (recov_pos D₂ hsub2.1 g).1 hg
      have : (g : ℤ) ∉ laterOfDS n D₁ := heq.symm ▸ h.2.2
      exact (recov_pos D₁ hsub1.1 g).2 ⟨h.1, h.2.1, this⟩
  · ext g
    constructor
    · intro hg
      have h := (recov_neg D₁ hsub1.2 g).1 hg
      have : -((g : ℤ)) ∉ laterOfDS n D₂ := heq ▸ h.2.2
      exact (recov_neg D₂ hsub2.2 g).2 ⟨h.1, h.2.1, this⟩
    · intro hg
      have h := (recov_neg D₂ hsub2.2 g).1 hg
      have : -((g : ℤ)) ∉ laterOfDS n D₁ := heq.symm ▸ h.2.2
      exact (recov_neg D₁ hsub1.2 g).2 ⟨h.1, h.2.1, this⟩

lemma card_univ_perm_fin0 :
    (Finset.univ : Finset (Perm (Fin 0))).card = 1 := by
  simp [Finset.card_univ, Fintype.card_perm]

lemma image_card_of_card_one {α β : Type*} [DecidableEq β]
    (f : α → β) {s : Finset α} (h : s.card = 1) : (s.image f).card = 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  simp [ha]

theorem a343419_eq_a_fp : ∀ n, a343419 n = a_fp n := by
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hc := card_univ_perm_fin0
    have h1 : a343419 0 = 1 := by
      unfold a343419
      exact image_card_of_card_one (diffSet 0) hc
    have h2 : a_fp 0 = 1 := by
      unfold a_fp Sset
      exact image_card_of_card_one (DS 0) hc
    omega
  · have hn' : 1 ≤ n := hn
    rw [a_fp, a343419_eq_later]
    refine (Finset.card_nbij (laterOfDS n) ?_ (laterOfDS_injOn hn') ?_).symm
    · intro D hD
      have : D ∈ Sset n := hD
      rcases mem_Sset.1 this with ⟨σ, rfl⟩
      rw [← laterDiffSet_eq_laterOfDS hn']
      exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩
    · intro t ht
      rcases Finset.mem_image.mp (show t ∈ Finset.univ.image (laterDiffSet n) from ht)
        with ⟨σ, _, rfl⟩
      refine ⟨DS n σ, mem_Sset.2 ⟨σ, rfl⟩, (laterDiffSet_eq_laterOfDS hn' σ).symm⟩

/-! ## Sum-closed sets and `c(m)` (A326083) -/

private def SumClosedOn (m : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 m ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ≤ m → a + b ∈ S

private def sumClosedSets (m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter
    (fun S => ∀ a ∈ S, ∀ b ∈ S, a + b ≤ m → a + b ∈ S)

private def c (m : ℕ) : ℕ := (sumClosedSets m).card

lemma mem_sumClosedSets {m : ℕ} {S : Finset ℕ} :
    S ∈ sumClosedSets m ↔ SumClosedOn m S := by
  simp only [sumClosedSets, SumClosedOn, Finset.mem_filter, Finset.mem_powerset]

lemma Icc_one_zero : Finset.Icc (1 : ℕ) 0 = ∅ := by
  ext x
  simp [Finset.mem_Icc]

lemma c_zero : c 0 = 1 := by
  have h : sumClosedSets 0 = {∅} := by
    simp [sumClosedSets, Icc_one_zero]
  simp [c, h]

/-! ## L2. Top-deletion is at most 2-to-1. -/

lemma erase_subset_Icc {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.Icc 1 m) :
    S.erase m ⊆ Finset.Icc 1 (m - 1) := by
  intro x hx
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hxne : x ≠ m := Finset.ne_of_mem_erase hx
  have := h hxS
  simp only [Finset.mem_Icc] at this ⊢
  omega

lemma sumClosed_erase {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (h : SumClosedOn m S) : SumClosedOn (m - 1) (S.erase m) := by
  refine ⟨erase_subset_Icc h.1, fun a ha b hb hab => ?_⟩
  have haS : a ∈ S := Finset.mem_of_mem_erase ha
  have hbS : b ∈ S := Finset.mem_of_mem_erase hb
  have hsum : a + b ∈ S := h.2 a haS b hbS (le_trans hab (Nat.sub_le m 1))
  exact Finset.mem_erase.2 ⟨by omega, hsum⟩

lemma sumClosed_insert {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (h : SumClosedOn (m - 1) S) : SumClosedOn m (insert m S) := by
  refine ⟨?sub, fun a ha b hb hab => ?sum⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp [Finset.mem_Icc]; omega
    · have := h.1 hxS
      simp only [Finset.mem_Icc] at this ⊢
      omega
  · have ha' := Finset.mem_insert.mp ha
    have hb' := Finset.mem_insert.mp hb
    rcases ha' with rfl | haS
    · have : 1 ≤ b := by
        rcases hb' with rfl | hbS
        · omega
        · exact (Finset.mem_Icc.mp (h.1 hbS)).1
      omega
    · rcases hb' with rfl | hbS
      · have := (Finset.mem_Icc.mp (h.1 haS)).1
        omega
      · rcases lt_or_eq_of_le hab with hlt | heq
        · have : a + b ≤ m - 1 := by omega
          exact Finset.mem_insert_of_mem (h.2 a haS b hbS this)
        · simpa [heq] using Finset.mem_insert_self m S

lemma erase_eq_or_insert {m : ℕ} {S T : Finset ℕ} (h : S.erase m = T) :
    S = T ∨ S = insert m T := by
  by_cases hm : m ∈ S
  · right
    rw [← h, Finset.insert_erase hm]
  · left
    rw [← h, Finset.erase_eq_of_notMem hm]

lemma fiber_subset_pair (m : ℕ) (T : Finset ℕ) :
    (sumClosedSets m).filter (fun S => S.erase m = T) ⊆
      ({T, insert m T} : Finset _) := by
  intro S hS
  have h := (Finset.mem_filter.mp hS).2
  rcases erase_eq_or_insert h with h' | h'
  · simp [h']
  · simp [h']

lemma fiber_card_le_two (m : ℕ) (T : Finset ℕ) :
    ((sumClosedSets m).filter (fun S => S.erase m = T)).card ≤ 2 := by
  refine (Finset.card_le_card (fiber_subset_pair m T)).trans ?_
  exact (Finset.card_insert_le T {insert m T}).trans (by simp)

lemma mapsTo_erase (m : ℕ) (hm : 1 ≤ m) :
    (sumClosedSets m : Set (Finset ℕ)).MapsTo (fun S => S.erase m)
      (sumClosedSets (m - 1)) := by
  intro S hS
  exact mem_sumClosedSets.2 (sumClosed_erase hm (mem_sumClosedSets.1 hS))

/-- Lemma D (PAPER / LEAN): `c(m) ≤ 2 c(m-1)` for all `m ≥ 1`. -/
theorem c_le_two_mul (m : ℕ) (hm : 1 ≤ m) : c m ≤ 2 * c (m - 1) := by
  have hsum :
      (sumClosedSets m).card =
        ∑ T ∈ sumClosedSets (m - 1),
          ((sumClosedSets m).filter (fun S => S.erase m = T)).card :=
    Finset.card_eq_sum_card_fiberwise (mapsTo_erase m hm)
  have hle :
      ∑ T ∈ sumClosedSets (m - 1),
          ((sumClosedSets m).filter (fun S => S.erase m = T)).card ≤
        ∑ T ∈ sumClosedSets (m - 1), 2 :=
    Finset.sum_le_sum fun T _ => fiber_card_le_two m T
  have hconst :
      ∑ T ∈ sumClosedSets (m - 1), 2 = 2 * (sumClosedSets (m - 1)).card := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold c
  linarith

lemma insert_top_sumClosed {m : ℕ} {S : Finset ℕ}
    (h : SumClosedOn m S) : SumClosedOn (m + 1) (insert (m + 1) S) :=
  sumClosed_insert (m := m + 1) (by omega)
    (by
      -- S is sum-closed on [1,m], which is (m+1)-1
      simpa [Nat.add_sub_cancel] using h)

lemma erase_top_of_mem {m : ℕ} {A : Finset ℕ} (hA : m ∈ A)
    (h : SumClosedOn m A) : SumClosedOn (m - 1) (A.erase m) :=
  sumClosed_erase (by
    have : 1 ≤ m := by
      have := Finset.mem_Icc.mp (h.1 hA)
      exact this.1
    exact this) h

/-! ## Rec construction (note14 Lemma R) -/

/-- Canonical realiser list of a (not necessarily sum-closed) subset of `[1, m]`.
The list is the one-line notation, position → value, of a permutation of `0..m`. -/
private def recList : ℕ → Finset ℕ → List ℕ
  | 0, _ => [0]
  | m + 1, S =>
      if (m + 1) ∈ S then
        (m + 1) :: recList m (S.erase (m + 1))
      else
        let q := recList m S
        let k := q.idxOf 0
        q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)

lemma recList_perm : ∀ m (S : Finset ℕ), (recList m S).Perm (List.range (m + 1))
  | 0, _ => by simp [recList]
  | m + 1, S => by
      simp only [recList]
      split_ifs with hmem
      · have ih := recList_perm m (S.erase (m + 1))
        have hr : List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := by
          simpa using (List.range_succ (n := m + 1))
        rw [hr]
        exact (ih.cons (m + 1)).trans
          (List.perm_append_comm (l₁ := [m + 1]) (l₂ := List.range (m + 1)))
      · have ih := recList_perm m S
        set q := recList m S
        set k := q.idxOf 0
        have hinsert :
            (q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)).Perm (q ++ [m + 1]) := by
          rw [List.append_assoc]
          refine (List.Perm.append_left (q.take (k + 1)) List.perm_append_comm).trans ?_
          rw [← List.append_assoc, List.take_append_drop]
        have hr : List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := by
          simpa using (List.range_succ (n := m + 1))
        exact hinsert.trans ((ih.append_right [m + 1]).trans (by rw [hr]))

lemma recList_length (m : ℕ) (S : Finset ℕ) : (recList m S).length = m + 1 := by
  simpa using (recList_perm m S).length_eq

lemma recList_nodup (m : ℕ) (S : Finset ℕ) : (recList m S).Nodup :=
  (recList_perm m S).nodup_iff.mpr List.nodup_range

lemma recList_lt (m : ℕ) (S : Finset ℕ) {x : ℕ} (hx : x ∈ recList m S) : x < m + 1 := by
  have := (recList_perm m S).mem_iff.1 hx
  simpa [List.mem_range] using this

lemma recList_zero_mem (m : ℕ) (S : Finset ℕ) : 0 ∈ recList m S :=
  (recList_perm m S).mem_iff.mpr (by simp [List.mem_range])

/-- The permutation of `Fin (m+1)` with one-line notation `recList m S`. -/
private def recPerm (m : ℕ) (S : Finset ℕ) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (m + 1) =>
      ⟨(recList m S).get ⟨i.val, by rw [recList_length]; exact i.isLt⟩,
        recList_lt m S (List.get_mem (recList m S) _)⟩)
    (by
      refine Finite.injective_iff_bijective.1 ?_
      intro a b h
      have hlen : (recList m S).length = m + 1 := recList_length m S
      let ia : Fin (recList m S).length := ⟨a.val, by rw [hlen]; exact a.isLt⟩
      let ib : Fin (recList m S).length := ⟨b.val, by rw [hlen]; exact b.isLt⟩
      have hget : (recList m S).get ia = (recList m S).get ib :=
        Fin.ext_iff.mp h
      have hinj : Function.Injective (recList m S).get :=
        List.nodup_iff_injective_get.mp (recList_nodup m S)
      have hia : ia = ib := hinj hget
      have hvals : a.val = b.val := by
        change ia.val = ib.val
        exact congrArg Fin.val hia
      exact Fin.ext hvals)

/-- Cast `recPerm (n-1)` to a permutation of `Fin n`, for `n ≥ 1`. -/
private def recPermn (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ) : Perm (Fin n) :=
  Equiv.permCongr (finCongr (Nat.sub_add_cancel hn)) (recPerm (n - 1) S)

lemma recPerm_symm_coe (m : ℕ) (S : Finset ℕ) (v : Fin (m + 1)) :
    ((recPerm m S).symm v : ℕ) = (recList m S).idxOf (v : ℕ) := by
  have hv : (v : ℕ) < m + 1 := v.isLt
  have hmem : (v : ℕ) ∈ recList m S :=
    (recList_perm m S).mem_iff.mpr (by simp [List.mem_range, hv])
  have hidx : (recList m S).idxOf (v : ℕ) < m + 1 := by
    simpa [recList_length] using List.idxOf_lt_length_of_mem hmem
  have happ : recPerm m S ⟨(recList m S).idxOf (v : ℕ), hidx⟩ = v := by
    apply Fin.ext
    change (recList m S).get ⟨(recList m S).idxOf (v : ℕ), _⟩ = (v : ℕ)
    exact List.idxOf_get _
  have := congrArg (recPerm m S).symm happ
  simp only [Equiv.symm_apply_apply] at this
  exact congrArg Fin.val this.symm

/-- Prefix fact: the values before `0` in `recList m S` are exactly `S`
(in decreasing order). Requires `S ⊆ Icc 1 m` (false for arbitrary `S` at `m = 0`). -/
lemma recList_before_zero :
    ∀ m (S : Finset ℕ), S ⊆ Finset.Icc 1 m → ∀ {x : ℕ},
      x ∈ (recList m S).take ((recList m S).idxOf 0) ↔ x ∈ S
  | 0, S, hS, x => by
      have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa [Icc_one_zero] using hS)
      subst hS0
      simp [recList]
  | m + 1, S, hS, x => by
      simp only [recList]
      split_ifs with hmem
      · set q := recList m (S.erase (m + 1))
        have hsub' : S.erase (m + 1) ⊆ Finset.Icc 1 m := by
          intro y hy
          have hyS := hS (Finset.mem_of_mem_erase hy)
          have hyne : y ≠ m + 1 := Finset.ne_of_mem_erase hy
          simp [Finset.mem_Icc] at hyS ⊢
          omega
        have ih := recList_before_zero m (S.erase (m + 1)) hsub' (x := x)
        have hne : (m + 1 == 0) = false := by simp
        have hidx : (((m + 1) :: q).idxOf 0) = q.idxOf 0 + 1 := by
          simp [List.idxOf_cons, hne]
        rw [hidx, List.take_succ_cons]
        constructor
        · intro hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hmem
          · exact Finset.mem_of_mem_erase (ih.mp hx)
        · intro hx
          rw [List.mem_cons]
          rcases eq_or_ne x (m + 1) with rfl | hne'
          · exact Or.inl rfl
          · exact Or.inr (ih.mpr (Finset.mem_erase.mpr ⟨hne', hx⟩))
      · set q := recList m S
        set k := q.idxOf 0
        have hsub' : S ⊆ Finset.Icc 1 m := by
          intro y hy
          have hyS := hS hy
          have hyne : y ≠ m + 1 := fun h => hmem (by simpa [h] using hy)
          simp [Finset.mem_Icc] at hyS ⊢
          omega
        have ih := recList_before_zero m S hsub' (x := x)
        have hklen : k < q.length :=
          List.idxOf_lt_length_of_mem (recList_zero_mem m S)
        have hlen_eq : (q.take k).length = k := by
          simp [List.length_take]
          exact Nat.le_of_lt (by simpa [recList_length] using hklen)
        have htake0 : q.take (k + 1) = q.take k ++ [0] := by
          have := List.take_succ_eq_append_getElem hklen
          have hget : q[k] = 0 := List.getElem_idxOf (by simpa [k] using hklen)
          simpa [hget] using this
        have h0mem : 0 ∈ q.take (k + 1) := by
          rw [htake0, List.mem_append]; right; simp
        have hidx0 : (q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)).idxOf 0 = k := by
          have hpre : (q.take (k + 1)).idxOf 0 = k := by
            have := (List.take_prefix (k + 1) q).idxOf_eq_of_mem h0mem
            simpa [k] using this
          have h0a : 0 ∈ q.take (k + 1) ++ [m + 1] := by
            simp [List.mem_append, h0mem]
          simp [List.idxOf_append, h0a, h0mem, hpre]
        have htakeL :
            (q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)).take k = q.take k := by
          rw [htake0, List.append_assoc, List.append_assoc]
          rw [List.take_append_of_le_length (le_of_eq hlen_eq.symm)]
          simp [hlen_eq]
        show x ∈ (q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)).take
            ((q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1)).idxOf 0) ↔ x ∈ S
        rw [hidx0, htakeL]
        exact ih

lemma recList_cons_of_mem {m : ℕ} {S : Finset ℕ} (hm : 0 < m) (h : m ∈ S) :
    recList m S = m :: recList (m - 1) (S.erase m) := by
  cases m with
  | zero => omega
  | succ k => simp [recList, h]

lemma recList_eq_insert (m : ℕ) {S : Finset ℕ} (hnot : m + 1 ∉ S) :
    recList (m + 1) S =
      (recList m S).take ((recList m S).idxOf 0 + 1) ++ [m + 1] ++
        (recList m S).drop ((recList m S).idxOf 0 + 1) := by
  simp [recList, hnot]

lemma recList_idxOf_cons_ne (m : ℕ) {S : Finset ℕ} (hmem : m + 1 ∈ S) {x : ℕ}
    (hx : x ≠ m + 1) :
    (recList (m + 1) S).idxOf x = (recList m (S.erase (m + 1))).idxOf x + 1 := by
  have hne : (m + 1 == x) = false := beq_eq_false_iff_ne.mpr hx.symm
  simp [recList, hmem, List.idxOf_cons, hne]

lemma recList_idxOf_cons_self (m : ℕ) {S : Finset ℕ} (hmem : m + 1 ∈ S) :
    (recList (m + 1) S).idxOf (m + 1) = 0 := by
  simp [recList, hmem, List.idxOf_cons_self]

lemma recList_idxOf_of_lt (m : ℕ) {S : Finset ℕ} (hnot : m + 1 ∉ S)
    {x : ℕ} (hx : x < m + 1) :
    (recList (m + 1) S).idxOf x =
      if (recList m S).idxOf x ≤ (recList m S).idxOf 0 then
        (recList m S).idxOf x
      else
        (recList m S).idxOf x + 1 := by
  set q := recList m S
  set k := q.idxOf 0
  set L := recList (m + 1) S
  have hL : L = q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1) := by
    simp [L, recList, hnot, q, k]
  have hxmem : x ∈ q := (recList_perm m S).mem_iff.mpr (by simp [List.mem_range, hx])
  have hxne : x ≠ m + 1 := Nat.ne_of_lt hx
  have hklen : k < q.length := List.idxOf_lt_length_of_mem (recList_zero_mem m S)
  have hlen_take : (q.take (k + 1)).length = k + 1 := by
    simp [List.length_take]
    exact Nat.succ_le_of_lt (by simpa [recList_length] using hklen)
  by_cases hle : q.idxOf x ≤ k
  · have hxpre : x ∈ q.take (k + 1) :=
      (List.mem_take_iff_idxOf_lt hxmem).2 (Nat.lt_succ_of_le hle)
    have hidx : L.idxOf x = (q.take (k + 1)).idxOf x := by
      have hxpre' : x ∈ q.take (k + 1) ++ [m + 1] := by
        simp [List.mem_append, hxpre]
      simp [hL, List.idxOf_append, hxpre', hxpre]
    have : (q.take (k + 1)).idxOf x = q.idxOf x :=
      (List.take_prefix (k + 1) q).idxOf_eq_of_mem hxpre
    simp [hle, hidx, this]
  · have hxnotpre : x ∉ q.take (k + 1) := by
      rw [List.mem_take_iff_idxOf_lt hxmem]
      omega
    have hxnot1 : x ∉ q.take (k + 1) ++ [m + 1] := by
      simp [List.mem_append, hxnotpre, hxne]
    have hidx : L.idxOf x = (q.drop (k + 1)).idxOf x + (k + 1 + 1) := by
      have hL' : L = (q.take (k + 1) ++ [m + 1]) ++ q.drop (k + 1) := by
        rw [hL, List.append_assoc]
      rw [hL', List.idxOf_append, if_neg hxnot1, List.length_append, hlen_take]
      simp
    have hidxq : q.idxOf x = (q.drop (k + 1)).idxOf x + (k + 1) := by
      have h := List.idxOf_append (l₁ := q.take (k + 1)) (l₂ := q.drop (k + 1)) (a := x)
      rw [List.take_append_drop, if_neg hxnotpre, hlen_take] at h
      exact h
    have : L.idxOf x = q.idxOf x + 1 := by rw [hidx, hidxq]; omega
    simp [hle, this]

lemma recList_idxOf_top_insert (m : ℕ) {S : Finset ℕ} (hnot : m + 1 ∉ S) :
    (recList (m + 1) S).idxOf (m + 1) = (recList m S).idxOf 0 + 1 := by
  set q := recList m S
  set k := q.idxOf 0
  have hL : recList (m + 1) S = q.take (k + 1) ++ [m + 1] ++ q.drop (k + 1) :=
    recList_eq_insert m hnot
  have hnotpre : m + 1 ∉ q.take (k + 1) := by
    intro h
    have : m + 1 ∈ q := (List.take_prefix (k + 1) q).mem h
    exact (Nat.lt_irrefl _) (recList_lt m S this)
  have hklen : k < q.length := List.idxOf_lt_length_of_mem (recList_zero_mem m S)
  have hlen_take : (q.take (k + 1)).length = k + 1 := by
    simp [List.length_take]
    exact Nat.succ_le_of_lt (by simpa [recList_length] using hklen)
  have hin : m + 1 ∈ q.take (k + 1) ++ [m + 1] := by simp
  simp [hL, List.idxOf_append, hin, hnotpre, List.idxOf_cons_self, hlen_take]

lemma recList_idxOf_insert_mono (m : ℕ) {S : Finset ℕ} (hnot : m + 1 ∉ S)
    {x y : ℕ} (hx : x < m + 1) (hy : y < m + 1) :
    (recList (m + 1) S).idxOf x < (recList (m + 1) S).idxOf y ↔
      (recList m S).idxOf x < (recList m S).idxOf y := by
  rw [recList_idxOf_of_lt m hnot hx, recList_idxOf_of_lt m hnot hy]
  split_ifs <;> omega

lemma sumClosed_of_not_top {m : ℕ} {S : Finset ℕ}
    (hS : SumClosedOn (m + 1) S) (hnot : m + 1 ∉ S) :
    SumClosedOn m S := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxI := hS.1 hx
    have hxne : x ≠ m + 1 := fun h => hnot (by simpa [h] using hx)
    simp [Finset.mem_Icc] at hxI ⊢
    omega
  · intro a ha b hb hab
    exact hS.2 a ha b hb (Nat.le_succ_of_le hab)

lemma recPerm_missPos_iff (m : ℕ) (S : Finset ℕ) (g : ℕ) :
    g ∈ missPos (laterDiff (m + 1) (recPerm m S)) (m + 1) ↔
      1 ≤ g ∧ g ≤ m ∧
        ∀ v w : ℕ, w = v + g → w < m + 1 →
          (recList m S).idxOf w < (recList m S).idxOf v := by
  rw [mem_missPos]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (by simpa using h2), fun v w hw hwv => ?_⟩
    have hv : v < m + 1 := by omega
    have hlt := h3 ⟨v, hv⟩ ⟨w, hwv⟩ (by exact_mod_cast hw)
    have hlt' : ((recPerm m S).symm ⟨w, hwv⟩ : ℕ) <
        ((recPerm m S).symm ⟨v, hv⟩ : ℕ) := hlt
    simpa [recPerm_symm_coe] using hlt'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (by simpa using h2), fun v w hw => ?_⟩
    have hlt := h3 v.val w.val (by exact_mod_cast hw) w.isLt
    have hlt' : ((recPerm m S).symm w : ℕ) < ((recPerm m S).symm v : ℕ) := by
      simpa [recPerm_symm_coe] using hlt
    exact hlt'

/-- Lemma R, missPos direction: the later-minus-earlier missing positives of
`recPerm m S` are exactly `S`, when `S` is sum-closed in `[1, m]`. -/
theorem recPerm_missPos (m : ℕ) {S : Finset ℕ} (hS : SumClosedOn m S) :
    missPos (laterDiff (m + 1) (recPerm m S)) (m + 1) = (S : Set ℕ) := by
  induction m generalizing S with
  | zero =>
      have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa [Icc_one_zero] using hS.1)
      subst hS0
      ext g
      simp [missPos]
      omega
  | succ m ih =>
      ext g
      rcases em (m + 1 ∈ S) with hmem | hnot
      · have hSerase : SumClosedOn m (S.erase (m + 1)) :=
          sumClosed_erase (m := m + 1) (by omega) hS
        have ih' := ih hSerase
        have hgS : g ∈ S ↔ g = m + 1 ∨ g ∈ (S.erase (m + 1) : Set ℕ) := by
          constructor
          · intro hg
            rcases eq_or_ne g (m + 1) with rfl | hne
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_erase.2 ⟨hne, hg⟩)
          · rintro (rfl | h)
            · exact hmem
            · exact Finset.mem_of_mem_erase (show g ∈ S.erase (m + 1) from h)
        constructor
        · intro hgmiss
          rw [recPerm_missPos_iff] at hgmiss
          obtain ⟨hg1, hg2, hpos⟩ := hgmiss
          rcases eq_or_lt_of_le hg2 with hgE | hgL
          · exact hgS.mpr (Or.inl hgE)
          · have : g ∈ missPos (laterDiff (m + 1)
                (recPerm m (S.erase (m + 1)))) (m + 1) := by
              rw [recPerm_missPos_iff]
              refine ⟨hg1, Nat.le_of_lt_succ hgL, fun v w hw hwv => ?_⟩
              have hne_w : w ≠ m + 1 := Nat.ne_of_lt hwv
              have hne_v : v ≠ m + 1 := by omega
              have := hpos v w hw (Nat.lt_succ_of_lt hwv)
              rw [recList_idxOf_cons_ne m hmem hne_w,
                  recList_idxOf_cons_ne m hmem hne_v] at this
              omega
            exact hgS.mpr (Or.inr (by simpa [ih'] using this))
        · intro hg
          rw [recPerm_missPos_iff]
          rcases (hgS.mp hg) with rfl | hg'
          · refine ⟨by omega, le_rfl, fun v w hw hwv => ?_⟩
            have hwE : w = m + 1 := by omega
            subst hwE
            rw [recList_idxOf_cons_self m hmem]
            have hne0 : (0 : ℕ) ≠ m + 1 := by omega
            have hv0 : v = 0 := by omega
            rw [hv0, recList_idxOf_cons_ne m hmem hne0]
            exact Nat.succ_pos _
          · have hgmiss : g ∈ missPos (laterDiff (m + 1)
                (recPerm m (S.erase (m + 1)))) (m + 1) := by
              simpa [ih'] using hg'
            rw [recPerm_missPos_iff] at hgmiss
            obtain ⟨hg1, hg2, hpos⟩ := hgmiss
            refine ⟨hg1, Nat.le_succ_of_le hg2, fun v w hw hwv => ?_⟩
            rcases eq_or_ne w (m + 1) with hwE | hwne
            · have : (recList (m + 1) S).idxOf w = 0 := by
                simpa [hwE] using recList_idxOf_cons_self m hmem
              rw [this]
              have hvne : v ≠ m + 1 := by omega
              rw [recList_idxOf_cons_ne m hmem hvne]
              exact Nat.succ_pos _
            · have hvne : v ≠ m + 1 := by omega
              have hwv' : w < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hwv) hwne
              have := hpos v w hw hwv'
              rw [recList_idxOf_cons_ne m hmem hwne,
                  recList_idxOf_cons_ne m hmem hvne]
              omega
      · have hS' : SumClosedOn m S := sumClosed_of_not_top hS hnot
        have ih' := ih hS'
        constructor
        · intro hgmiss
          rw [recPerm_missPos_iff] at hgmiss
          obtain ⟨hg1, hg2, hpos⟩ := hgmiss
          have hgle : g ≤ m := by
            refine Nat.lt_succ.mp (lt_of_le_of_ne hg2 ?_)
            intro hgE
            subst hgE
            have hcontra := hpos 0 (m + 1) (by omega) (by omega)
            rw [recList_idxOf_top_insert m hnot] at hcontra
            have h0 : (recList (m + 1) S).idxOf 0 = (recList m S).idxOf 0 := by
              have h := recList_idxOf_of_lt m hnot (Nat.succ_pos m)
              simpa using h
            omega
          have hgold : g ∈ missPos (laterDiff (m + 1) (recPerm m S)) (m + 1) := by
            rw [recPerm_missPos_iff]
            refine ⟨hg1, hgle, fun v w hw hwv => ?_⟩
            have := hpos v w hw (Nat.lt_succ_of_lt hwv)
            exact (recList_idxOf_insert_mono m hnot hwv (by omega)).1 this
          simpa [ih'] using hgold
        · intro hg
          have hgI := hS'.1 (by simpa using (show g ∈ S from hg))
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hgI).1
          have hg2 : g ≤ m := (Finset.mem_Icc.mp hgI).2
          have hgold : g ∈ missPos (laterDiff (m + 1) (recPerm m S)) (m + 1) := by
            simpa [ih'] using hg
          rw [recPerm_missPos_iff] at hgold
          obtain ⟨_, _, hpos⟩ := hgold
          rw [recPerm_missPos_iff]
          refine ⟨hg1, Nat.le_succ_of_le hg2, fun v w hw hwv => ?_⟩
          rcases eq_or_ne w (m + 1) with hwE | hwne
          · have hvE : v = m + 1 - g := by omega
            have hvlt : v < m + 1 := by omega
            have hvneS : v ∉ S := by
              intro hvS
              have hsum := hS.2 v hvS g (by simpa using (show g ∈ S from hg)) (by omega)
              have : v + g = m + 1 := by omega
              exact hnot (by simpa [this] using hsum)
            have hbefore := recList_before_zero m S hS'.1 (x := v)
            have hnotpre : v ∉ (recList m S).take ((recList m S).idxOf 0) := by
              simpa [hbefore] using hvneS
            have hvmem : v ∈ recList m S :=
              (recList_perm m S).mem_iff.mpr (by simp [List.mem_range, hvlt])
            have hgt : ¬ (recList m S).idxOf v < (recList m S).idxOf 0 := by
              simpa [List.mem_take_iff_idxOf_lt hvmem] using hnotpre
            have : (recList m S).idxOf 0 < (recList m S).idxOf v := by
              have hvne0 : v ≠ 0 := by omega
              have hidx_ne : (recList m S).idxOf v ≠ (recList m S).idxOf 0 := by
                intro heq
                have hvlen : (recList m S).idxOf v < (recList m S).length :=
                  List.idxOf_lt_length_of_mem hvmem
                have h0len : (recList m S).idxOf 0 < (recList m S).length :=
                  List.idxOf_lt_length_of_mem (recList_zero_mem m S)
                have hvget : (recList m S).get ⟨(recList m S).idxOf v, hvlen⟩ = v :=
                  List.idxOf_get _
                have h0get : (recList m S).get ⟨(recList m S).idxOf 0, h0len⟩ = 0 :=
                  List.idxOf_get _
                have hFin :
                    (⟨(recList m S).idxOf v, hvlen⟩ : Fin (recList m S).length) =
                      ⟨(recList m S).idxOf 0, h0len⟩ := Fin.ext heq
                have : v = 0 := by rw [← hvget, hFin, h0get]
                exact hvne0 this
              omega
            have hwidx : (recList (m + 1) S).idxOf w =
                (recList m S).idxOf 0 + 1 := by
              simpa [hwE] using recList_idxOf_top_insert m hnot
            have hvidx : (recList (m + 1) S).idxOf v =
                (recList m S).idxOf v + 1 := by
              have : ¬ (recList m S).idxOf v ≤ (recList m S).idxOf 0 := by omega
              simpa [recList_idxOf_of_lt m hnot hvlt, this]
            omega
          · have hvne : v ≠ m + 1 := by omega
            have hwv' : w < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hwv) hwne
            have hvlt : v < m + 1 := by omega
            have := hpos v w hw hwv'
            exact (recList_idxOf_insert_mono m hnot hwv' hvlt).2 this

/-- If `m ∈ S`, then `recPerm` starts with value `m`, so every negative
difference occurs (pairs `(m, later)`). -/
theorem recPerm_missNeg_of_top (m : ℕ) {S : Finset ℕ}
    (hS : SumClosedOn m S) (htop : m ∈ S) :
    missNeg (laterDiff (m + 1) (recPerm m S)) (m + 1) = ∅ := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have := hS.1 htop
      simp [Finset.mem_Icc] at this
    · exact hpos
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  rw [mem_missNeg] at hg
  obtain ⟨hg1, hg2, hpos⟩ := hg
  have hvlt : m - g < m + 1 := by omega
  have hwlt : m < m + 1 := Nat.lt_succ_self m
  have hsum : ((⟨m, hwlt⟩ : Fin (m + 1)) : ℕ) =
      ((⟨m - g, hvlt⟩ : Fin (m + 1)) : ℕ) + g := by
    change m = m - g + g
    have hm1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    have hgle : g ≤ m := hm1 ▸ hg2
    exact (Nat.sub_add_cancel hgle).symm
  have hlt := hpos ⟨m - g, hvlt⟩ ⟨m, hwlt⟩ hsum
  have hcons := recList_cons_of_mem hm htop
  have hposm : (recList m S).idxOf m = 0 := by
    simp [hcons, List.idxOf_cons_self]
  have hne : m - g ≠ m := (Nat.sub_lt hm hg1).ne
  have hbeq : (m == m - g) = false := beq_eq_false_iff_ne.mpr hne.symm
  have hposv : 0 < (recList m S).idxOf (m - g) := by
    rw [hcons, List.idxOf_cons]
    simp [hbeq]
  have hlt' : ((recPerm m S).symm ⟨m - g, hvlt⟩ : ℕ) <
      ((recPerm m S).symm ⟨m, hwlt⟩ : ℕ) := hlt
  rw [recPerm_symm_coe, recPerm_symm_coe, hposm] at hlt'
  exact Nat.not_lt_zero _ hlt'

lemma laterDiff_recPermn (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ) :
    laterDiff n (recPermn n hn S) = laterDiff (n - 1 + 1) (recPerm (n - 1) S) := by
  let e := finCongr (Nat.sub_add_cancel hn)
  have he_symm_coe : ∀ x : Fin n, (e.symm x : ℕ) = x :=
    fun x => finCongr_apply_coe (Nat.sub_add_cancel hn).symm x
  have he_coe : ∀ x : Fin (n - 1 + 1), (e x : ℕ) = x :=
    fun x => finCongr_apply_coe (Nat.sub_add_cancel hn) x
  ext z
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨e.symm i, e.symm j, ?_, ?_⟩
    · rw [Fin.le_def, he_symm_coe, he_symm_coe]
      exact Fin.le_def.mp hij
    · have hi : (recPermn n hn S i : ℕ) =
          (recPerm (n - 1) S (e.symm i) : ℕ) := by
        change (e (recPerm (n - 1) S (e.symm i)) : ℕ) =
          (recPerm (n - 1) S (e.symm i) : ℕ)
        exact he_coe _
      have hj : (recPermn n hn S j : ℕ) =
          (recPerm (n - 1) S (e.symm j) : ℕ) := by
        change (e (recPerm (n - 1) S (e.symm j)) : ℕ) =
          (recPerm (n - 1) S (e.symm j) : ℕ)
        exact he_coe _
      simp [hi, hj]
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨e i, e j, ?_, ?_⟩
    · rw [Fin.le_def, he_coe, he_coe]
      exact Fin.le_def.mp hij
    · have hi : (recPermn n hn S (e i) : ℕ) =
          (recPerm (n - 1) S i : ℕ) := by
        change (e (recPerm (n - 1) S (e.symm (e i))) : ℕ) =
          (recPerm (n - 1) S i : ℕ)
        rw [he_coe, Equiv.symm_apply_apply]
      have hj : (recPermn n hn S (e j) : ℕ) =
          (recPerm (n - 1) S j : ℕ) := by
        change (e (recPerm (n - 1) S (e.symm (e j))) : ℕ) =
          (recPerm (n - 1) S j : ℕ)
        rw [he_coe, Equiv.symm_apply_apply]
      simp [hi, hj]

lemma recPerm_realises_oneSided (n : ℕ) (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : SumClosedOn (n - 1) A) (htop : n - 1 ∈ A) :
    DS n (recPermn n (by omega) A) = ((A : Set ℕ), (∅ : Set ℕ)) := by
  have hn1 : 1 ≤ n := by omega
  have hlen : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hLD := laterDiff_recPermn n hn1 A
  apply Prod.ext
  · change missPos (laterDiff n (recPermn n hn1 A)) n = (A : Set ℕ)
    have : missPos (laterDiff n (recPermn n hn1 A)) n =
        missPos (laterDiff (n - 1 + 1) (recPerm (n - 1) A)) (n - 1 + 1) := by
      rw [hLD]; simp [hlen]
    rw [this, recPerm_missPos (n - 1) hA]
  · change missNeg (laterDiff n (recPermn n hn1 A)) n = ∅
    have : missNeg (laterDiff n (recPermn n hn1 A)) n =
        missNeg (laterDiff (n - 1 + 1) (recPerm (n - 1) A)) (n - 1 + 1) := by
      rw [hLD]; simp [hlen]
    rw [this, recPerm_missNeg_of_top (n - 1) hA htop]

/-- Value complement swaps the two sides of a fingerprint. -/
private def valueRev (σ : Perm (Fin n)) : Perm (Fin n) := σ.trans Fin.revPerm

lemma laterDiff_valueRev (σ : Perm (Fin n)) (hn : 1 ≤ n) :
    laterDiff n (valueRev σ) = {z | -z ∈ laterDiff n σ} := by
  ext z
  simp only [laterDiff, valueRev, Set.mem_ofPred_eq, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨i, j, hij, ?_⟩
    have hsub : ∀ k : Fin n, ((k.rev : ℕ) : ℤ) = ((n : ℤ) - 1) - (k : ℕ) := by
      intro k
      have hk := k.isLt
      have hle : k.val + 1 ≤ n := by omega
      simp [Fin.val_rev, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsub (σ j), hsub (σ i)]
    ring
  · rintro ⟨i, j, hij, hz⟩
    refine ⟨i, j, hij, ?_⟩
    have hsub : ∀ k : Fin n, ((k.rev : ℕ) : ℤ) = ((n : ℤ) - 1) - (k : ℕ) := by
      intro k
      have hk := k.isLt
      have hle : k.val + 1 ≤ n := by omega
      simp [Fin.val_rev, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    have : (((σ j).rev : ℕ) : ℤ) - (((σ i).rev : ℕ) : ℤ) =
        -(((σ j : ℕ) : ℤ) - ((σ i : ℕ) : ℤ)) := by
      rw [hsub (σ j), hsub (σ i)]; ring
    omega

lemma DS_valueRev (σ : Perm (Fin n)) (hn : 1 ≤ n) :
    DS n (valueRev σ) = ((DS n σ).2, (DS n σ).1) := by
  apply Prod.ext <;> ext g <;>
    simp [DS, missPos, missNeg, laterDiff_valueRev σ hn]

private def topSumClosed (n : ℕ) : Finset (Finset ℕ) :=
  (sumClosedSets (n - 1)).filter (fun A => n - 1 ∈ A)

lemma topSumClosed_card (hn : 2 ≤ n) : (topSumClosed n).card = c (n - 2) := by
  -- bijection A ↦ A.erase (n-1) onto sumClosedSets (n-2)
  have hn1 : 1 ≤ n - 1 := by omega
  refine Finset.card_nbij (fun A => A.erase (n - 1)) ?_ ?_ ?_
  · intro A hA
    have hA' := Finset.mem_filter.mp (show A ∈ topSumClosed n from hA)
    have hsc : SumClosedOn (n - 1) A := mem_sumClosedSets.1 hA'.1
    exact mem_sumClosedSets.2 (sumClosed_erase hn1 hsc)
  · intro A hA B hB h
    have hA' := (Finset.mem_filter.mp (show A ∈ topSumClosed n from hA))
    have hB' := (Finset.mem_filter.mp (show B ∈ topSumClosed n from hB))
    have hAeq : A = insert (n - 1) (A.erase (n - 1)) :=
      (Finset.insert_erase hA'.2).symm
    have hBeq : B = insert (n - 1) (B.erase (n - 1)) :=
      (Finset.insert_erase hB'.2).symm
    calc
      A = insert (n - 1) (A.erase (n - 1)) := hAeq
      _ = insert (n - 1) (B.erase (n - 1)) := by
          simpa using congrArg (insert (n - 1)) h
      _ = B := hBeq.symm
  · intro T hT
    have hTsc : SumClosedOn (n - 2) T := mem_sumClosedSets.1 hT
    have : n - 1 = (n - 2) + 1 := by omega
    have hins : SumClosedOn (n - 1) (insert (n - 1) T) := by
      simpa [this] using insert_top_sumClosed (m := n - 2) hTsc
    refine ⟨insert (n - 1) T, ?_, ?_⟩
    · simp [topSumClosed, mem_sumClosedSets, hins]
    · have hnot : n - 1 ∉ T := by
        intro hmem
        have := Finset.mem_Icc.mp (hTsc.1 hmem)
        omega
      simp [Finset.erase_insert hnot]

/-- Necessity: a one-sided fingerprint with empty negative side is a
sum-closed subset of `[1, n-1]` containing `n-1`. The swap is symmetric. -/
lemma oneSided_necessity_pos (hn : 2 ≤ n) {A B : Set ℕ}
    (hD : (A, B) ∈ oneSided n) (hB : B = ∅) :
    (n - 1 ∈ A) ∧ (∀ a b, a ∈ A → b ∈ A → a + b ≤ n - 1 → a + b ∈ A) ∧
      A ⊆ Icc 1 (n - 1) := by
  have hS : (A, B) ∈ Sset n := (Finset.mem_filter.mp hD).1
  refine ⟨?top, ?add, (Sset_sub hS).1⟩
  · have t := top_side hn hS
    simp [hB] at t
    exact t
  · intro a b ha hb hab
    obtain ⟨σ, hσ⟩ := mem_Sset.1 hS
    have hA : A = missPos (laterDiff n σ) n := by
      simpa [DS] using (congrArg Prod.fst hσ).symm
    have ha' : a ∈ missPos (laterDiff n σ) n := by simpa [hA] using ha
    have hb' : b ∈ missPos (laterDiff n σ) n := by simpa [hA] using hb
    have := missPos_add σ ha' hb' hab
    simpa [hA] using this

/-- Sufficiency will use `recPerm` and `valueRev`. Isolated until Rec is complete. -/
lemma oneSided_sufficiency (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : SumClosedOn (n - 1) A) (htop : n - 1 ∈ A) :
    ((A : Set ℕ), (∅ : Set ℕ)) ∈ Sset n ∧
      ((∅ : Set ℕ), (A : Set ℕ)) ∈ Sset n := by
  refine ⟨?_, ?_⟩
  · exact mem_Sset.2 ⟨recPermn n (by omega) A, recPerm_realises_oneSided n hn hA htop⟩
  · have hDS := recPerm_realises_oneSided n hn hA htop
    have : DS n (valueRev (recPermn n (by omega) A)) =
        ((∅ : Set ℕ), (A : Set ℕ)) := by
      have hn1 : 1 ≤ n := by omega
      rw [DS_valueRev _ hn1, hDS]
    exact mem_Sset.2 ⟨valueRev (recPermn n (by omega) A), this⟩

lemma oneSided_necessity_neg (hn : 2 ≤ n) {A B : Set ℕ}
    (hD : (A, B) ∈ oneSided n) (hA : A = ∅) :
    (n - 1 ∈ B) ∧ (∀ a b, a ∈ B → b ∈ B → a + b ≤ n - 1 → a + b ∈ B) ∧
      B ⊆ Icc 1 (n - 1) := by
  have hS : (A, B) ∈ Sset n := (Finset.mem_filter.mp hD).1
  obtain ⟨σ, hσ⟩ := mem_Sset.1 hS
  have hDS : DS n (valueRev σ) = (B, A) := by
    have hn1 : 1 ≤ n := by omega
    rw [DS_valueRev σ hn1, hσ]
  have hS' : (B, A) ∈ Sset n := mem_Sset.2 ⟨valueRev σ, hDS⟩
  have hOS : (B, A) ∈ oneSided n := Finset.mem_filter.2 ⟨hS', Or.inr hA⟩
  exact oneSided_necessity_pos hn hOS hA

private def toSide (n : ℕ) (A : Set ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter (fun g => g ∈ A)

lemma toSide_coe {A : Set ℕ} (hA : A ⊆ Icc 1 (n - 1)) :
    (toSide n A : Set ℕ) = A := by
  ext g
  constructor
  · intro hg
    have hg' : g ∈ toSide n A := hg
    unfold toSide at hg'
    exact (Finset.mem_filter.mp hg').2
  · intro hg
    have h : 1 ≤ g ∧ g ≤ n - 1 := hA hg
    have hI : g ∈ Finset.Icc (1 : ℕ) (n - 1) := Iff.mpr Finset.mem_Icc h
    have : g ∈ toSide n A := by
      unfold toSide
      rw [Finset.mem_filter]
      exact ⟨hI, hg⟩
    exact this

lemma toSide_sumClosed (hn : 2 ≤ n) {A : Set ℕ}
    (hsub : A ⊆ Icc 1 (n - 1))
    (hadd : ∀ a b, a ∈ A → b ∈ A → a + b ≤ n - 1 → a + b ∈ A) :
    SumClosedOn (n - 1) (toSide n A) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (by simpa [toSide] using hx)).1
  · intro a ha b hb hab
    have ha1 := Finset.mem_filter.mp ha
    have hb1 := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨?_, hadd a b ha1.2 hb1.2 hab⟩
    have haI := Finset.mem_Icc.mp ha1.1
    have hbI := Finset.mem_Icc.mp hb1.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma toSide_mem_top (hn : 2 ≤ n) {A : Set ℕ}
    (hsub : A ⊆ Icc 1 (n - 1))
    (hadd : ∀ a b, a ∈ A → b ∈ A → a + b ≤ n - 1 → a + b ∈ A)
    (htop : n - 1 ∈ A) :
    toSide n A ∈ topSumClosed n := by
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · exact mem_sumClosedSets.2 (toSide_sumClosed hn hsub hadd)
  · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, htop⟩

theorem oneSided_card (hn : 2 ≤ n) : (oneSided n).card = 2 * c (n - 2) := by
  let f : Finset ℕ → Set ℕ × Set ℕ := fun A => (↑A, (∅ : Set ℕ))
  let g : Finset ℕ → Set ℕ × Set ℕ := fun A => ((∅ : Set ℕ), ↑A)
  have hf : ∀ A ∈ topSumClosed n, f A ∈ oneSided n := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    have hsc : SumClosedOn (n - 1) A := mem_sumClosedSets.1 hA'.1
    have hS : ((A : Set ℕ), (∅ : Set ℕ)) ∈ Sset n :=
      (oneSided_sufficiency hn hsc hA'.2).1
    exact Finset.mem_filter.2 ⟨hS, Or.inr rfl⟩
  have hg : ∀ A ∈ topSumClosed n, g A ∈ oneSided n := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    have hsc : SumClosedOn (n - 1) A := mem_sumClosedSets.1 hA'.1
    have hS : ((∅ : Set ℕ), (A : Set ℕ)) ∈ Sset n :=
      (oneSided_sufficiency hn hsc hA'.2).2
    exact Finset.mem_filter.2 ⟨hS, Or.inl rfl⟩
  have himf : (topSumClosed n).image f ⊆ oneSided n := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨A, hA, rfl⟩
    exact hf A hA
  have himg : (topSumClosed n).image g ⊆ oneSided n := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨A, hA, rfl⟩
    exact hg A hA
  have hfinj : Set.InjOn f (topSumClosed n : Set (Finset ℕ)) := by
    intro A _ B _ h
    exact Finset.coe_injective (congrArg Prod.fst h)
  have hginj : Set.InjOn g (topSumClosed n : Set (Finset ℕ)) := by
    intro A _ B _ h
    exact Finset.coe_injective (congrArg Prod.snd h)
  have hdisj : Disjoint ((topSumClosed n).image f) ((topSumClosed n).image g) := by
    refine Finset.disjoint_left.2 ?_
    intro D hfD hgD
    rcases Finset.mem_image.mp hfD with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hgD with ⟨B, hB, hEq⟩
    have htopA : n - 1 ∈ A := (Finset.mem_filter.mp hA).2
    have hEq' : ((∅ : Set ℕ), (B : Set ℕ)) = ((A : Set ℕ), (∅ : Set ℕ)) := by
      simpa [f, g] using hEq
    have hAempty : (A : Set ℕ) = ∅ := (Prod.ext_iff.mp hEq').1.symm
    have : n - 1 ∈ (∅ : Set ℕ) := by
      rw [← hAempty]; exact htopA
    exact this
  have hunion : oneSided n =
      (topSumClosed n).image f ∪ (topSumClosed n).image g := by
    ext D
    constructor
    · intro hD
      have hS : D ∈ Sset n := (Finset.mem_filter.mp hD).1
      have hside : D.1 = ∅ ∨ D.2 = ∅ := (Finset.mem_filter.mp hD).2
      have htop' := top_side hn hS
      rcases hside with h1 | h2
      · have hnec := oneSided_necessity_neg hn (A := D.1) (B := D.2)
            (by simpa [Prod.mk.eta] using hD) h1
        have hT := toSide_mem_top hn hnec.2.2 hnec.2.1 hnec.1
        have hcoe : (toSide n D.2 : Set ℕ) = D.2 := toSide_coe hnec.2.2
        apply Finset.mem_union.2
        right
        refine Finset.mem_image.2 ⟨toSide n D.2, hT, ?_⟩
        apply Prod.ext
        · simp [g, h1]
        · simpa [g] using hcoe
      · have hnec := oneSided_necessity_pos hn (A := D.1) (B := D.2)
            (by simpa [Prod.mk.eta] using hD) h2
        have hT := toSide_mem_top hn hnec.2.2 hnec.2.1 hnec.1
        have hcoe : (toSide n D.1 : Set ℕ) = D.1 := toSide_coe hnec.2.2
        apply Finset.mem_union.2
        left
        refine Finset.mem_image.2 ⟨toSide n D.1, hT, ?_⟩
        apply Prod.ext
        · simpa [f] using hcoe
        · simp [f, h2]
    · intro hD
      rcases Finset.mem_union.mp hD with h | h
      · exact himf h
      · exact himg h
  rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hfinj, Finset.card_image_of_injOn hginj,
      topSumClosed_card hn]
  ring

theorem split_eq (hn : 2 ≤ n) : a_fp n = 2 * c (n - 2) + M n := by
  rw [a_fp_eq_oneSided_add_M, oneSided_card hn]

/-! ## The reduction -/

/-- Finite base: the official inequality on `1 ≤ n ≤ 15`. This covers the
six even indices at which `M` borrows from one-sided slack, and the odd
rows in the same range. -/
def H1 : Prop :=
  ∀ n, 1 ≤ n → n ≤ 15 → a343419 n ≤ 2 * a343419 (n - 1)

/-- Infinite tail: from `n ≥ 16` the mixed count doubles unaided
(numerically through `n = 25`; taken as a hypothesis here). -/
def H2 : Prop :=
  ∀ n, 16 ≤ n → M n ≤ 2 * M (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343419.main := by
  intro hBase hTail n hn
  rcases le_or_gt n 15 with hle | hgt
  · exact hBase n hn hle
  · have hn16 : 16 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn2' : 2 ≤ n - 1 := by omega
    have ha : a343419 n = 2 * c (n - 2) + M n := by
      rw [a343419_eq_a_fp, split_eq hn2]
    have hap : a343419 (n - 1) = 2 * c (n - 3) + M (n - 1) := by
      have : n - 3 = (n - 1) - 2 := by omega
      rw [a343419_eq_a_fp, split_eq hn2', this]
    have hc : c (n - 2) ≤ 2 * c (n - 3) :=
      c_le_two_mul (n - 2) (by omega)
    have hM : M n ≤ 2 * M (n - 1) := hTail n hn16
    calc
      a343419 n = 2 * c (n - 2) + M n := ha
      _ ≤ 2 * (2 * c (n - 3)) + 2 * M (n - 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) hM
      _ = 2 * (2 * c (n - 3) + M (n - 1)) := by ring
      _ = 2 * a343419 (n - 1) := by rw [hap]

end OMA.R_oeis_a343419_R2

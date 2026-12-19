import OMAReductions.R_CernyConjecture_cerny_conjecture_R3

/-!
# Splitting the small-state Černý bound into n ≤ 4 and n ∈ {5, 6}

We separate the `n ≤ 4` cases from `n = 5, 6`. On five and six states, every
pair has reset distance at most `n.choose 2`, Pin's compression estimate
combined with pair reserve excludes every admissible map of rank at most three,
and no composition of two admissible maps drops the rank to two or less.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1

open OMA.R_CernyConjecture_cerny_conjecture_R3

/-- Every subset of cardinality at most two has height at most `n.choose 2`. -/
theorem pair_height_le {n : ℕ} (h : Finset (Fin n) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) : h S ≤ n.choose 2 := by
  classical
  by_cases h1 : S.card ≤ 1
  · rw [(zero S).2 h1]
    exact Nat.zero_le _
  have h2 : S.card = 2 := by omega
  have level : ∀ (U : Finset (Fin n)), U.card = 2 → ∀ k, 1 ≤ k → k ≤ h U →
      ∃ P : Finset (Fin n), P.card = 2 ∧ h P = k := by
    intro U hU k hk1 hkU
    induction hd : h U using Nat.strong_induction_on generalizing U with
    | h d ih =>
      by_cases hsame : k = h U
      · exact ⟨U, hU, hsame.symm⟩
      obtain ⟨f, hf, hlt⟩ := down U (by omega)
      have hstep := hf U
      have hpos : 1 ≤ h (U.image f) := by omega
      have hgt1 : 1 < (U.image f).card := by
        by_contra! hle1
        have := (zero (U.image f)).2 hle1
        omega
      have hle2 : (U.image f).card ≤ 2 := Finset.card_image_le.trans hU.le
      exact ih _ (hd ▸ hlt) (U.image f) (by omega) (by omega) rfl
  have hsub : Finset.Icc 1 (h S) ⊆ (Finset.univ.powersetCard 2).image h := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨P, hP2, hPk⟩ := level S h2 k hk.1 hk.2
    exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hP2⟩, hPk⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Nat.card_Icc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- For five or six states, an admissible map of rank at most three forces the
Černý bound `h univ ≤ (n - 1)^2`. -/
theorem cerny_of_rank_three_small {n : ℕ} (hn : n = 5 ∨ n = 6)
    (h : Finset (Fin n) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (f : Fin n → Fin n) (hf : ∀ T, h T ≤ h (T.image f) + 1)
    (hr : (Finset.univ.image f).card ≤ 3) :
    h Finset.univ ≤ (n - 1) ^ 2 := by
  classical
  by_cases hr2 : (Finset.univ.image f).card ≤ 2
  · have hpair := pair_height_le h zero down (Finset.univ.image f) hr2
    have hstep := hf Finset.univ
    rcases hn with rfl | rfl <;> norm_num [Nat.choose] at hpair hstep ⊢ <;> omega
  have hr3 : (Finset.univ.image f).card = 3 := by omega
  let A := {g : Fin n → Fin n // ∀ T, h T ≤ h (T.image g) + 1}
  let q0 : Fin n := ⟨0, by omega⟩
  let C : DFA A (Fin n) := ⟨fun q a => a.val q, q0, ∅⟩
  have step (q : Fin n) (a : A) : C.step q a = a.val q := rfl
  have cs : C.IsSynchronizing := by
    obtain ⟨v, hv⟩ := canonical_word h C step down Finset.univ
    exact ⟨v, sync_of_one C hv⟩
  have lower (v : List A) (hv : C.IsSynchronizingWord v) : h Finset.univ ≤ v.length := by
    obtain ⟨p, hp⟩ := hv
    have z : (Finset.univ.image (fun q => C.evalFrom q v)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro _ hx _ hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hp x).trans (hp y).symm
    simpa only [(zero _).2 z, Nat.zero_add] using canonical_bound h C step Finset.univ v
  let a : A := ⟨f, hf⟩
  have himg_a : Finset.univ.image (fun q => C.evalFrom q [a]) = Finset.univ.image f := rfl
  obtain ⟨v, hv_card, hv_len⟩ := pin_image_compression C cs [a] (by rw [himg_a, hr3]; omega)
  rw [himg_a, hr3] at hv_card
  rw [himg_a, hr3, List.length_singleton, Fintype.card_fin] at hv_len
  obtain ⟨w, hw_card, hw_len⟩ := pair_merge_with_reserve C cs a
    (Finset.univ.image (fun q => C.evalFrom q v)) (by omega)
  rw [himg_a, hr3, Fintype.card_fin] at hw_len
  have hcomp : Finset.univ.image (fun q => C.evalFrom q (v ++ w)) =
      (Finset.univ.image (fun q => C.evalFrom q v)).image (fun q => C.evalFrom q w) := by
    simp [Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  have hsync_vw : C.IsSynchronizingWord (v ++ w) := sync_of_one C (hcomp ▸ hw_card)
  have hle := lower (v ++ w) hsync_vw
  rw [List.length_append] at hle
  rcases hn with rfl | rfl <;> norm_num [Nat.choose] at hv_len hw_len hle ⊢ <;> omega

/-- The Černý subset-height bound on at most four states. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    h Finset.univ ≤ (n-1)^2

/-- The five- and six-state cases after pruning low-rank letters and two-step
collapses to rank at most two. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 5 ∨ n = 6) → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ S, S.card ≤ 2 → h S ≤ n.choose 2) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      4 ≤ (Finset.univ.image f).card) →
    (∀ f g : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) → (∀ T, h T ≤ h (T.image g) + 1) →
      3 ≤ (Finset.univ.image (g ∘ f)).card) →
    h Finset.univ ≤ (n-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3.H1 := by
  intro hsmall hmid n hn h zero mono finiteH down
  by_cases h4 : n ≤ 4
  · exact hsmall n h4 h zero mono finiteH down
  have h56 : n = 5 ∨ n = 6 := by omega
  by_contra hbad
  apply hbad
  apply hmid n h56 h zero mono finiteH down
  · exact pair_height_le h zero down
  · intro f hf
    by_contra! hlt
    exact hbad (cerny_of_rank_three_small h56 h zero down f hf (by omega))
  · intro f g hf hg
    by_contra! hlt
    have hcomp : Finset.univ.image (g ∘ f) = (Finset.univ.image f).image g := by
      rw [Finset.image_image]
    have hpair := pair_height_le h zero down (Finset.univ.image (g ∘ f)) (by omega)
    have h1 := hf Finset.univ
    have h2 := hg (Finset.univ.image f)
    rw [← hcomp] at h2
    rcases h56 with rfl | rfl <;> norm_num [Nat.choose] at hpair h1 h2 hbad ⊢ <;> omega

end OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1

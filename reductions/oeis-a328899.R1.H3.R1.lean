import OMAReductions.R_oeis_a328899_R1

/-! Certify the factor counts needed to discard small challengers and cancel shared
prime factors at the two crossings. The remaining arithmetic problem concerns
only the high-count challengers and the indicated finite rank. -/
namespace OMA.R_oeis_a328899_R1_H3_R1
open OMA.S_oeis_a328899
open scoped Classical

/-- Lower bounds from coprime blocks, including blocks exclusive to the later index. -/
def H1 : Prop :=
  let F := fun k => (repunit k).primeFactors
  159 ≤ (F 4620).card ∧ 162 ≤ (F 5040).card ∧ 178 ≤ (F 6300).card ∧
    107 ≤ (F 5040 \ F 4620).card ∧ 84 ≤ (F 6300 \ F 5040).card

/-- An initial rank and a uniform upper bound for an initial interval of competitors. -/
def H2 : Prop :=
  Nat.count IsRecord 43 = 9 ∧ ∀ k, k ≤ 600 → (repunit k).primeFactors.card < 159

/-- Residual rank and comparisons after applying the certified cutoffs. -/
def H3 : Prop :=
  let F := fun k => (repunit k).primeFactors
  Nat.count (fun j => IsRecord (43+j)) 4577 = 22 ∧
  (∀ k, 600 < k → k < 4620 → 159 ≤ (F k).card → (F k).card < (F 4620).card) ∧
  (162 ≤ (F 4620).card → 107 ≤ (F 4620 \ F 5040).card →
    (F 4620 \ F 5040).card < (F 5040 \ F 4620).card) ∧
  (∀ k, 4620 < k → k < 5040 → 159 < (F k).card → (F k).card ≤ (F 4620).card) ∧
  (178 ≤ (F 5040).card → 84 ≤ (F 5040 \ F 6300).card →
    (F 5040 \ F 6300).card < (F 6300 \ F 5040).card) ∧
  (∀ k, 5040 < k → k < 6300 → 162 < (F k).card → (F k).card ≤ (F 5040).card)

section RecordComparison
private theorem nth_eq_iff_recordCount_eq {n k : ℕ} (hk : k ≠ 0) :
    Nat.nth IsRecord n = k ↔ IsRecord k ∧ (Nat.count IsRecord) k = n := by
  constructor
  · rintro rfl
    exact ⟨Nat.nth_mem_of_ne_zero hk, Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hk)⟩
  · rintro ⟨hr, hc⟩
    rw [← hc]
    exact Nat.nth_count hr

private theorem recordCount_eq_succ_iff {r s : ℕ} (hr : IsRecord r) (hrs : r < s) :
    (Nat.count IsRecord) s = (Nat.count IsRecord) r + 1 ↔ ∀ k, r < k → k < s → ¬ IsRecord k := by
  have hsucc : (Nat.count IsRecord) (r + 1) = (Nat.count IsRecord) r + 1 := Nat.count_succ_eq_succ_count hr
  rw [← hsucc]
  have hle : (Nat.count IsRecord) (r + 1) ≤ (Nat.count IsRecord) s := Nat.count_monotone IsRecord hrs
  constructor
  · intro h k hrk hks hk
    have hleft : (Nat.count IsRecord) (r + 1) ≤ (Nat.count IsRecord) k := Nat.count_monotone IsRecord hrk
    have hright : (Nat.count IsRecord) k < (Nat.count IsRecord) s := Nat.count_strict_mono hk hks
    exact (not_lt_of_ge (h.le.trans hleft)) hright
  · intro h
    by_contra hne
    have hlt : (Nat.count IsRecord) (r + 1) < (Nat.count IsRecord) s := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨k, hk, hkr⟩ := Nat.exists_of_count_lt_count (p := IsRecord) hlt
    exact h k (Nat.lt_of_succ_le hk.1) hk.2 hkr

private theorem nextRecord_iff {r s : ℕ} (hr : IsRecord r) (hrs : r < s) :
    ((fun k => (repunit k).primeFactors.card) r < (fun k => (repunit k).primeFactors.card) s ∧
      ∀ k, r < k → k < s → (fun k => (repunit k).primeFactors.card) k ≤ (fun k => (repunit k).primeFactors.card) r) ↔
    (IsRecord s ∧ ∀ k, r < k → k < s → ¬ IsRecord k) := by
  constructor
  · rintro ⟨hgt, hbound⟩
    refine ⟨⟨hr.1.trans hrs.le, ?_⟩, ?_⟩
    · intro j hj hjs
      rcases lt_trichotomy j r with hjr | rfl | hrj
      · exact (hr.2 j hj hjr).trans hgt
      · exact hgt
      · exact (hbound j hrj hjs).trans_lt hgt
    · intro j hrj hjs hj
      exact (not_lt_of_ge (hbound j hrj hjs)) (hj.2 r hr.1 hrj)
  · rintro ⟨hs, hgap⟩
    refine ⟨hs.2 r hr.1 hrs, ?_⟩
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hrj hjs
      by_contra! hj
      apply hgap j hrj hjs
      refine ⟨hr.1.trans hrj.le, ?_⟩
      intro k hk hkj
      rcases lt_trichotomy k r with hkr | rfl | hrk
      · exact (hr.2 k hk hkr).trans hj
      · exact hj
      · exact (ih k hkj hrk (hkj.trans hjs)).trans_lt hj

/-- Terms 32–34 are determined by finite record counts and comparisons through index 6300. -/
private theorem h3_iff :
    OMA.R_oeis_a328899_R1.H3 ↔
      (Nat.count IsRecord) 4620 = 31 ∧ IsRecord 4620 ∧
      (fun k => (repunit k).primeFactors.card) 4620 < (fun k => (repunit k).primeFactors.card) 5040 ∧
      (∀ k, 4620 < k → k < 5040 → (fun k => (repunit k).primeFactors.card) k ≤ (fun k => (repunit k).primeFactors.card) 4620) ∧
      (fun k => (repunit k).primeFactors.card) 5040 < (fun k => (repunit k).primeFactors.card) 6300 ∧
      (∀ k, 5040 < k → k < 6300 → (fun k => (repunit k).primeFactors.card) k ≤ (fun k => (repunit k).primeFactors.card) 5040) := by
  change (Nat.nth IsRecord 31 = 4620 ∧ Nat.nth IsRecord 32 = 5040 ∧
    Nat.nth IsRecord 33 = 6300) ↔ _
  rw [nth_eq_iff_recordCount_eq (by decide : 4620 ≠ 0),
    nth_eq_iff_recordCount_eq (by decide : 5040 ≠ 0),
    nth_eq_iff_recordCount_eq (by decide : 6300 ≠ 0)]
  have hrs : 4620 < 5040 := by decide
  have hst : 5040 < 6300 := by decide
  constructor
  · rintro ⟨⟨hr, h31⟩, ⟨hs, h32⟩, ⟨ht, h33⟩⟩
    have hgap₁ := (recordCount_eq_succ_iff hr hrs).mp (by rw [h31, h32])
    have hgap₂ := (recordCount_eq_succ_iff hs hst).mp (by rw [h32, h33])
    obtain ⟨hgt₁, hbound₁⟩ := (nextRecord_iff hr hrs).mpr ⟨hs, hgap₁⟩
    obtain ⟨hgt₂, hbound₂⟩ := (nextRecord_iff hs hst).mpr ⟨ht, hgap₂⟩
    exact ⟨h31, hr, hgt₁, hbound₁, hgt₂, hbound₂⟩
  · rintro ⟨h31, hr, hgt₁, hbound₁, hgt₂, hbound₂⟩
    obtain ⟨hs, hgap₁⟩ := (nextRecord_iff hr hrs).mp ⟨hgt₁, hbound₁⟩
    obtain ⟨ht, hgap₂⟩ := (nextRecord_iff hs hst).mp ⟨hgt₂, hbound₂⟩
    have h32 : (Nat.count IsRecord) 5040 = 32 := by
      rw [(recordCount_eq_succ_iff hr hrs).mpr hgap₁, h31]
    have h33 : (Nat.count IsRecord) 6300 = 33 := by
      rw [(recordCount_eq_succ_iff hs hst).mpr hgap₂, h32]
    exact ⟨⟨hr, h31⟩, ⟨hs, h32⟩, ⟨ht, h33⟩⟩

end RecordComparison

theorem main : H1 → H2 → H3 → OMA.R_oeis_a328899_R1.H3 := by
  rintro ⟨hA,hB,hC,hAB,hBC⟩ ⟨hrank,hinit⟩ ⟨hr,hbefore,hab,hgap,hbc,hgap'⟩
  dsimp only at hA hB hC hAB hBC hbefore hab hgap hbc hgap'
  apply h3_iff.mpr
  dsimp only
  refine ⟨?_, ⟨by decide,?_⟩, ?_, ?_, ?_, ?_⟩
  · change Nat.count IsRecord (43+4577) = 31
    rw [Nat.count_add,hrank,hr]
  · intro k _ hk
    by_cases small : k ≤ 600
    · exact (hinit k small).trans_le hA
    · specialize hbefore k (by omega) hk
      omega
  · by_cases high : 162 ≤ (repunit 4620).primeFactors.card
    · apply Finset.card_sdiff_lt_card_sdiff_iff.mp
      by_cases excess : 107 ≤ ((repunit 4620).primeFactors \ (repunit 5040).primeFactors).card
      · exact hab high excess
      · omega
    · omega
  · intro k hlo hhi
    specialize hgap k hlo hhi
    omega
  · by_cases high : 178 ≤ (repunit 5040).primeFactors.card
    · apply Finset.card_sdiff_lt_card_sdiff_iff.mp
      by_cases excess : 84 ≤ ((repunit 5040).primeFactors \ (repunit 6300).primeFactors).card
      · exact hbc high excess
      · omega
    · omega
  · intro k hlo hhi
    specialize hgap' k hlo hhi
    omega

end OMA.R_oeis_a328899_R1_H3_R1

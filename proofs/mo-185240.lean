import OMAStatements.S_mo_185240
import Mathlib

namespace OMA.W261Bol

noncomputable def w (r s : ℕ) : ℚ := 1 / ((r + s).choose s : ℚ)

lemma wid (r t : ℕ) : ((r + (t+1) : ℕ) : ℚ) * w r (t+1) = ((t+1 : ℕ) : ℚ) * w r t := by
  have h := Nat.add_one_mul_choose_eq (r+t) t
  have h1 : ((r + (t+1)).choose (t+1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((r+t).choose t : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold w
  rw [show r + (t+1) = r + t + 1 by ring] at h1 ⊢
  field_simp
  have h' : (((r + t + 1) * (r+t).choose t : ℕ) : ℚ) = (((r + t + 1).choose (t + 1) * (t + 1) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h' ⊢
  linarith

lemma sumid {α : Type*} [DecidableEq α] (X R S : Finset α) (hR : R ⊆ X) (hS : S ⊆ X)
    (hd : Disjoint R S) (hne : S.Nonempty) :
    ∑ x ∈ X, (if x ∉ R then w R.card (S.erase x).card else 0) = (X.card : ℚ) * w R.card S.card := by
  obtain ⟨t, ht⟩ : ∃ t, S.card = t + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  have key : ∀ x ∈ X, (if x ∉ R then w R.card (S.erase x).card else 0) =
      w R.card S.card - (if x ∈ R then w R.card S.card else 0)
        - (if x ∈ S then (w R.card S.card - w R.card t) else 0) := by
    intro x _
    by_cases hxR : x ∈ R
    · have hxS : x ∉ S := Finset.disjoint_left.mp hd hxR
      simp [hxR, hxS]
    · by_cases hxS : x ∈ S
      · have : (S.erase x).card = t := by rw [Finset.card_erase_of_mem hxS]; omega
        simp [hxR, hxS, this]
      · simp [hxR, hxS]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hR, Finset.inter_eq_right.mpr hS]
  have hw := wid R.card t
  rw [← ht] at hw
  have hc : ((R.card + S.card : ℕ) : ℚ) = (R.card : ℚ) + S.card := by push_cast; ring
  rw [hc] at hw
  rw [ht] at hw ⊢
  push_cast at hw ⊢
  linarith

theorem bol {α ι : Type*} [DecidableEq α] (n : ℕ) : ∀ (X : Finset α), X.card = n →
    ∀ (T : Finset ι) (R S : ι → Finset α), (∀ i ∈ T, R i ⊆ X) → (∀ i ∈ T, S i ⊆ X) →
    (∀ i ∈ T, Disjoint (R i) (S i)) → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → (R i ∩ S j).Nonempty) →
    ∑ i ∈ T, w (R i).card (S i).card ≤ 1 := by
  classical
  induction n with
  | zero =>
    intro X hX T R S hR hS hd hc
    rcases T.eq_empty_or_nonempty with hT | ⟨i, hi⟩
    · simp [hT]
    · have hSi : S i = ∅ := Finset.subset_empty.mp (Finset.card_eq_zero.mp hX ▸ hS i hi)
      rw [Finset.sum_eq_single i]
      · simp [w, hSi]
      · intro j hj hji
        have := hc j hj i hi hji
        simp [hSi] at this
      · intro h; exact absurd hi h
  | succ n ih =>
    intro X hX T R S hR hS hd hc
    by_cases hA : ∃ i ∈ T, S i = ∅
    · obtain ⟨i, hi, hSi⟩ := hA
      rw [Finset.sum_eq_single i]
      · simp [w, hSi]
      · intro j hj hji
        have := hc j hj i hi hji
        simp [hSi] at this
      · intro h; exact absurd hi h
    push Not at hA
    have hne : ∀ i ∈ T, (S i).Nonempty := hA
    have hx : ∀ x ∈ X, ∑ i ∈ T, (if x ∉ R i then w (R i).card ((S i).erase x).card else 0) ≤ 1 := by
      intro x hxX
      rw [← Finset.sum_filter]
      apply ih (X.erase x) (by rw [Finset.card_erase_of_mem hxX, hX]; rfl)
        (T.filter (fun i => x ∉ R i)) R (fun i => (S i).erase x)
      · intro i hi
        rw [Finset.mem_filter] at hi
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hi.2 (h ▸ hy), hR i hi.1 hy⟩
      · intro i hi
        exact Finset.erase_subset_erase x (hS i (Finset.mem_filter.mp hi).1)
      · intro i hi
        exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hd i (Finset.mem_filter.mp hi).1)
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        obtain ⟨y, hy⟩ := hc i hi.1 j hj.1 hij
        rw [Finset.mem_inter] at hy
        refine ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨?_, hy.2⟩⟩⟩
        rintro rfl
        exact hi.2 hy.1
    have htot := Finset.sum_le_sum hx
    rw [Finset.sum_comm] at htot
    rw [Finset.sum_congr rfl (fun i hi => sumid X (R i) (S i) (hR i hi) (hS i hi) (hd i hi) (hne i hi)),
      ← Finset.mul_sum] at htot
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hX] at htot
    have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith

end OMA.W261Bol

theorem OMA.solution : type_of% @OMA.S_mo_185240.main := by
  intro n I _ R S hd hc
  classical
  have := OMA.W261Bol.bol (Finset.univ : Finset (Fin n)).card Finset.univ rfl Finset.univ R S
    (fun i _ => Finset.subset_univ _) (fun i _ => Finset.subset_univ _) (fun i _ => hd i)
    (fun i _ j _ h => hc i j h)
  simpa [OMA.W261Bol.w] using this

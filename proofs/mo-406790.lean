import OMAStatements.S_mo_406790
import Mathlib

namespace OMA.H_mo_406790

theorem greedy {G : Type*} [MetricSpace G] [DecidableEq G] (r : G → ℕ) :
    ∀ (E : Finset G), ∃ B : Finset (G × ℕ),
      (∀ b ∈ B, b.1 ∈ E ∧ b.2 = r b.1) ∧
      (∀ x ∈ E, ∃ b ∈ B, dist x b.1 ≤ (b.2 : ℝ)) ∧
      (∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → max (b1.2 : ℝ) (b2.2 : ℝ) < dist b1.1 b2.1) := by
  intro E
  induction h : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨x0, hx0, hmax⟩ := E.exists_max_image r hne
    set E' := E.filter (fun x => (r x0 : ℝ) < dist x x0) with hE'
    have hlt : E'.card < n := by
      rw [← h]
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have := hsub hx0
      simp [hE'] at this
      exact (not_lt.2 (Nat.cast_nonneg (r x0))) this.2
    obtain ⟨B', hB1, hB2, hB3⟩ := ih _ hlt E' rfl
    have hx0B' : ∀ b ∈ B', b.1 ≠ x0 := by
      intro b hb heq
      have := (hB1 b hb).1
      simp [hE', heq] at this
      exact (not_lt.2 (Nat.cast_nonneg (r x0))) this.2
    refine ⟨insert (x0, r x0) B', ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨hx0, rfl⟩
      · exact ⟨(Finset.mem_filter.1 (hB1 b hb).1).1, (hB1 b hb).2⟩
    · intro x hx
      by_cases hc : dist x x0 ≤ (r x0 : ℝ)
      · exact ⟨(x0, r x0), Finset.mem_insert_self _ _, hc⟩
      · have hxE' : x ∈ E' := Finset.mem_filter.2 ⟨hx, lt_of_not_ge hc⟩
        obtain ⟨b, hb, hd⟩ := hB2 x hxE'
        exact ⟨b, Finset.mem_insert_of_mem hb, hd⟩
    · have key : ∀ b ∈ B', max ((r x0 : ℕ) : ℝ) (b.2 : ℝ) < dist x0 b.1 := by
        intro b hb
        obtain ⟨hbE, hbr⟩ := hB1 b hb
        have hd := (Finset.mem_filter.1 hbE).2
        have hle : (b.2 : ℝ) ≤ (r x0 : ℝ) := by
          rw [hbr]; exact_mod_cast hmax _ (Finset.mem_filter.1 hbE).1
        rw [max_eq_left hle, dist_comm]
        exact hd
      intro b1 hb1 b2 hb2 hne12
      rcases Finset.mem_insert.1 hb1 with rfl | hb1
      · rcases Finset.mem_insert.1 hb2 with rfl | hb2
        · exact absurd rfl hne12
        · exact key b2 hb2
      · rcases Finset.mem_insert.1 hb2 with rfl | hb2
        · rw [max_comm, dist_comm]; exact key b1 hb1
        · exact hB3 b1 hb1 b2 hb2 hne12

end OMA.H_mo_406790

theorem OMA.solution : type_of% @OMA.S_mo_406790.main := by
  intro G _ _ hinv k color hcol F E hE
  classical
  choose! r hr using hE
  obtain ⟨B, hB1, hB2, hB3⟩ := OMA.H_mo_406790.greedy r E
  refine ⟨B, ?_, hB2, ?_⟩
  · intro b hb
    obtain ⟨hbE, hbr⟩ := hB1 b hb
    refine ⟨?_, hbE⟩
    have := hr b.1 hbE
    rw [← hbr] at this
    exact this
  · intro p
    have hcard := Finset.card_le_card_of_injOn (fun b : G × ℕ => color (p⁻¹ * b.1))
      (s := B.filter (fun b => dist p b.1 ≤ (b.2 : ℝ))) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    · simpa using hcard
    intro b1 hb1 b2 hb2 hc
    by_contra hne
    have hb1' := Finset.mem_filter.1 (Finset.mem_coe.1 hb1)
    have hb2' := Finset.mem_filter.1 (Finset.mem_coe.1 hb2)
    have h := hcol hc
    have e1 : dist (p⁻¹ * b1.1) (p⁻¹ * b2.1) = dist b1.1 b2.1 := hinv _ _ _
    have e2 : dist (1 : G) (p⁻¹ * b1.1) = dist p b1.1 := by
      rw [← hinv p⁻¹ p b1.1, inv_mul_cancel]
    have e3 : dist (1 : G) (p⁻¹ * b2.1) = dist p b2.1 := by
      rw [← hinv p⁻¹ p b2.1, inv_mul_cancel]
    rw [e1, e2, e3] at h
    have hsep := hB3 b1 hb1'.1 b2 hb2'.1 hne
    have : max (dist p b1.1) (dist p b2.1) ≤ max (b1.2 : ℝ) (b2.2 : ℝ) :=
      max_le_max hb1'.2 hb2'.2
    linarith

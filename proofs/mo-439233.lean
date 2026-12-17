import OMAStatements.S_mo_439233
import Mathlib

namespace OMA.W439233
open OMA.S_mo_439233

theorem D1 : ∀ a ∈ points, ∀ b ∈ points,
    (points.filter (fun w => OnLine a w ∧ OnLine b w)).card = if a = b then 4 else 1 := by
  decide +kernel

theorem D2 : points.card = 13 := by decide +kernel

theorem S (A : Finset (Fin 3 → ZMod 3)) (v : Fin 3 → ZMod 3) :
    ∑ w ∈ points.filter (fun w => OnLine v w), (A.filter (fun b => OnLine b w)).card
      = ∑ b ∈ A, (points.filter (fun w => OnLine v w ∧ OnLine b w)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : OnLine v w
  · simp [h]
  · simp [h]

theorem main' : ∀ A : Finset (Fin 3 → ZMod 3), IsArc A → A.card ≤ 4 := by
  intro A hA
  obtain ⟨hsub, harc⟩ := hA
  by_contra hcon
  have h5 : 5 ≤ A.card := by omega
  -- for a in A
  have key : ∀ a ∈ A, A.card + 3 = ∑ w ∈ points.filter (fun w => OnLine a w),
      (A.filter (fun b => OnLine b w)).card := by
    intro a ha
    rw [S]
    have : ∀ b ∈ A, (points.filter (fun w => OnLine a w ∧ OnLine b w)).card
        = 1 + (if a = b then 3 else 0) := by
      intro b hb
      rw [D1 a (hsub ha) b (hsub hb)]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [ha]
  have hL : ∀ a ∈ points, (points.filter (fun w => OnLine a w)).card = 4 := by
    intro a ha
    have := D1 a ha a ha
    simpa using this
  have hle : ∀ a ∈ A, ∑ w ∈ points.filter (fun w => OnLine a w),
      (A.filter (fun b => OnLine b w)).card ≤ ∑ w ∈ points.filter (fun w => OnLine a w), 2 := by
    intro a ha
    exact Finset.sum_le_sum (fun w hw => harc w (Finset.mem_filter.mp hw).1)
  have hc2 : ∀ a ∈ A, ∑ w ∈ points.filter (fun w => OnLine a w), 2 = 8 := by
    intro a ha
    rw [Finset.sum_const, hL a (hsub ha)]; rfl
  have hcard : A.card = 5 := by
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := key a ha
    have h2 := hle a ha
    have h3 := hc2 a ha
    omega
  have htwo : ∀ a ∈ A, ∀ w ∈ points, OnLine a w → (A.filter (fun b => OnLine b w)).card = 2 := by
    intro a ha w hw haw
    have heq : ∑ w ∈ points.filter (fun w => OnLine a w),
        (A.filter (fun b => OnLine b w)).card = ∑ w ∈ points.filter (fun w => OnLine a w), 2 := by
      have h1 := key a ha
      have h3 := hc2 a ha
      omega
    have := (Finset.sum_eq_sum_iff_of_le
      (fun w hw => harc w (Finset.mem_filter.mp hw).1)).mp heq
    exact this w (Finset.mem_filter.mpr ⟨hw, haw⟩)
  have heven : ∀ w ∈ points, 2 ∣ (A.filter (fun b => OnLine b w)).card := by
    intro w hw
    by_cases hne : (A.filter (fun b => OnLine b w)).Nonempty
    · obtain ⟨a, ha⟩ := hne
      rw [Finset.mem_filter] at ha
      rw [htwo a ha.1 w hw ha.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  obtain ⟨x, hxP, hxA⟩ : ∃ x ∈ points, x ∉ A :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [hcard, D2]; norm_num)
  have hsum : ∑ w ∈ points.filter (fun w => OnLine x w),
      (A.filter (fun b => OnLine b w)).card = 5 := by
    rw [S]
    have : ∀ b ∈ A, (points.filter (fun w => OnLine x w ∧ OnLine b w)).card = 1 := by
      intro b hb
      rw [D1 x hxP b (hsub hb)]
      have : x ≠ b := fun h => hxA (h ▸ hb)
      simp [this]
    rw [Finset.sum_congr rfl this]
    simp [hcard]
  have hdvd : 2 ∣ ∑ w ∈ points.filter (fun w => OnLine x w),
      (A.filter (fun b => OnLine b w)).card :=
    Finset.dvd_sum (fun w hw => heven w (Finset.mem_filter.mp hw).1)
  rw [hsum] at hdvd
  omega

end OMA.W439233

theorem OMA.solution : type_of% @OMA.S_mo_439233.main := OMA.W439233.main'

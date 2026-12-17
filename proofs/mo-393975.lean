import OMAStatements.S_mo_393975
import Mathlib
open OMA.S_mo_393975 in
theorem ws_add393975 (n : ℕ) (y z : M n) : weightSum n (y + z) = weightSum n y + weightSum n z := by
  simp [weightSum, mul_add, Finset.sum_add_distrib]
open OMA.S_mo_393975 in
theorem ins_sub393975 (n : ℕ) (y z : M n) (h : InS n (y + z)) (hy : InS n y) : InS n z := by
  unfold InS at *
  rw [ws_add393975, Nat.modEq_zero_iff_dvd] at h
  rw [Nat.modEq_zero_iff_dvd] at hy ⊢
  exact (Nat.dvd_add_right hy).mp h
theorem OMA.solution : type_of% @OMA.S_mo_393975.main := by
  intro n hn
  have B : ∀ x : OMA.S_mo_393975.M n, OMA.S_mo_393975.Irred n x ↔ OMA.S_mo_393975.MinimalZeroSum n x := by
    intro x; constructor
    · rintro ⟨hx, h0, hirr⟩
      refine ⟨hx, h0, fun y hy hy0 hyx hle => ?_⟩
      have hxyz : x = y + (x - y) := by
        funext i; have : y i ≤ x i := hle i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      have hz : OMA.S_mo_393975.InS n (x - y) := ins_sub393975 n y (x - y) (by rw [← hxyz]; exact hx) hy
      rcases hirr y (x - y) hy hz hxyz with h | h
      · exact hy0 h
      · apply hyx; rw [h, add_zero] at hxyz; exact hxyz.symm
    · rintro ⟨hx, h0, hmin⟩
      refine ⟨hx, h0, fun y z hy hz hxyz => ?_⟩
      by_contra hc; push_neg at hc
      obtain ⟨hy0, hz0⟩ := hc
      apply hmin y hy hy0
      · intro hyx; apply hz0; funext i
        have h := congrFun hxyz i; simp only [Pi.add_apply] at h; rw [hyx] at h
        show z i = 0; omega
      · intro i; rw [hxyz]; exact Nat.le_add_right _ _
  have pos : ∀ w : OMA.S_mo_393975.M n, w ≠ 0 → 0 < ∑ i, w i := by
    intro w hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have key : ∀ s, ∀ x : OMA.S_mo_393975.M n, (∑ i, x i) = s → OMA.S_mo_393975.InS n x →
      ∃ l : List (OMA.S_mo_393975.M n), (∀ y ∈ l, OMA.S_mo_393975.Irred n y) ∧ l.sum = x := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x hs hx
      by_cases h0 : x = 0
      · exact ⟨[], by simp, by simp [h0]⟩
      by_cases hirr : OMA.S_mo_393975.Irred n x
      · exact ⟨[x], by simpa using hirr, by simp⟩
      · unfold OMA.S_mo_393975.Irred at hirr; push_neg at hirr
        obtain ⟨y, z, hy, hz, hxyz, hy0, hz0⟩ := hirr hx h0
        have hsum : ∑ i, x i = ∑ i, y i + ∑ i, z i := by
          rw [hxyz]; simp [Finset.sum_add_distrib]
        obtain ⟨l1, h1, e1⟩ := ih (∑ i, y i) (by have := pos z hz0; omega) y rfl hy
        obtain ⟨l2, h2, e2⟩ := ih (∑ i, z i) (by have := pos y hy0; omega) z rfl hz
        exact ⟨l1 ++ l2, fun w hw => (List.mem_append.mp hw).elim (h1 w) (h2 w), by simp [e1, e2, hxyz]⟩
  have hb : ∀ x, OMA.S_mo_393975.Irred n x → ∀ i, x i ≤ n := by
    intro x hx i
    by_contra hlt; push_neg at hlt
    have hmin := (B x).1 hx
    have he : OMA.S_mo_393975.InS n (Pi.single i n) := by
      unfold OMA.S_mo_393975.InS OMA.S_mo_393975.weightSum
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      rw [Nat.modEq_zero_iff_dvd]; simp
    apply hmin.2.2 _ he
    · intro h; have := congrFun h i; simp at this; omega
    · intro h; have := congrFun h i; simp at this; omega
    · intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Pi.single_apply, hj]
  exact ⟨fun x hx => key _ x rfl hx, B,
    (Set.finite_Iic (fun _ : Fin (n - 1) => n)).subset (fun x hx i => hb x hx i)⟩

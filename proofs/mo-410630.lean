import OMAStatements.S_mo_410630
import Mathlib

def OMA.gA : ℕ → ℤ →+ ℤ
  | 0 => 2 • AddMonoidHom.id ℤ
  | 1 => -AddMonoidHom.id ℤ
  | _ + 2 => 0

def OMA.gB : ℕ → ℤ →+ ℤ
  | 0 => 0
  | 1 => AddMonoidHom.id ℤ
  | _ + 2 => 0

theorem OMA.gA_A6 : OMA.S_mo_410630.A6 ℤ OMA.gA := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    simp [OMA.gA]
  · rcases N with _ | _ | n
    · have h0 := hN 0 (by omega)
      simp [OMA.gA] at h0
      simp [h0]
    · have h0 := hN 1 (by omega)
      simp [OMA.gA] at h0
      simp [h0, OMA.gA]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [OMA.gA]
      ring
  · have h0 : lam = 0 := by
      simp [OMA.gA] at hlam
      omega
    subst h0
    simp

theorem OMA.gB_A6 : OMA.S_mo_410630.A6 ℤ OMA.gB := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    simp [OMA.gB]
  · rcases N with _ | _ | n
    · have h0 := hN 1 (by omega)
      simp [OMA.gB] at h0
      simp [h0]
    · have h0 := hN 1 (by omega)
      simp [OMA.gB] at h0
      simp [h0, OMA.gB]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [OMA.gB]
  · have h0 : lam = 0 := by
      simpa [OMA.gB, eq_comm] using hlam
    subst h0
    simp

theorem OMA.gB_unique : OMA.S_mo_410630.Unique ℤ OMA.gB := by
  intro A N B hB hA r hr
  have hB0 : B 0 = 0 := by
    obtain ⟨x, hx⟩ := hB 0
    rw [← hx]; rfl
  have hB2 : ∀ k, B (k + 2) = 0 := by
    intro k
    obtain ⟨x, hx⟩ := hB (k + 2)
    rw [← hx]; rfl
  rcases N with _ | _ | n
  · omega
  · have : r = 0 := by omega
    subst this
    simp at hA
    rw [hB0]; rfl
  · rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hA
    simp only [hB2, Finset.sum_const_zero, hB0, zero_add, add_zero] at hA
    subst hA
    rcases r with _ | _ | k
    · rw [hB0]; rfl
    · rfl
    · rw [hB2]; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  intro h
  rcases h with h | h | h
  · have := h ℤ OMA.gA OMA.gA_A6 0 2 (fun r => match r with | 0 => 2 | 1 => -2 | _ + 2 => 0)
      (fun r => ?_) ?_ 0 (by norm_num)
    · simp [OMA.gA] at this
    · rcases r with _ | _ | k
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    · simp [Finset.sum_range_succ]
  · obtain ⟨x, hx⟩ := h ℤ OMA.gB OMA.gB_A6 OMA.gB_unique
    simp [OMA.gB] at hx
  · have := h ℤ OMA.gB OMA.gB_A6 OMA.gB_unique 1 (by norm_num) 1 ⟨1, rfl⟩
      (fun A s => by simp)
    norm_num at this

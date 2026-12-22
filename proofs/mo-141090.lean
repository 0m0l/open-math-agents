import OMAStatements.S_mo_141090
import Mathlib

theorem OMA.iff141090 (n : ℕ) (m : ℕ → ℤ) (hn : 2 ≤ n)
    (h0 : ∀ i < n, 0 ≤ m i) (s : ℤ) :
    OMA.S_mo_141090.branches n m s ↔
      m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
  unfold OMA.S_mo_141090.branches
  have hn1 : n - 1 ≠ 0 := by omega
  simp only [hn1, if_false, abs_zero]
  constructor
  · rintro ⟨h, -⟩
    refine ⟨?_, ?_, fun i hi hin => ?_⟩
    · have := (h 0 (by omega)).2
      simpa using this
    · have := (h 0 (by omega)).1
      simpa using this
    · have h1 := (h (i-1) (by omega)).2
      have hne : i - 1 ≠ 0 := by omega
      simp only [hne, if_false, show i - 1 + 1 = i by omega] at h1
      have := h0 i hin
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, h0 _ (by omega)⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [if_true]
      exact ⟨h2, h1⟩
    · have hne : i ≠ 0 := by omega
      simp only [hne, if_false]
      exact ⟨h0 i (by omega), by rw [h3 (i+1) (by omega) hi]⟩

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  refine ⟨fun n m hn h0 hmono => ⟨fun s => OMA.iff141090 n m hn h0 s, fun s hs => ?_⟩, ?_⟩
  · have hs' := (OMA.iff141090 n m hn h0 s).1 hs
    obtain ⟨a, b, c⟩ := hs'
    have hm : m 1 ≤ m 0 := hmono 0 (by omega)
    have b1 : OMA.S_mo_141090.branches n m (m 1) :=
      (OMA.iff141090 n m hn h0 _).2 ⟨le_refl _, hm, c⟩
    have b0 : OMA.S_mo_141090.branches n m (m 0) :=
      (OMA.iff141090 n m hn h0 _).2 ⟨hm, le_refl _, c⟩
    refine ⟨⟨fun H => le_antisymm a (H _ b1), fun H t ht => ?_⟩,
      ⟨fun H => le_antisymm (H _ b0) b, fun H t ht => ?_⟩⟩
    · rw [← H]; exact ((OMA.iff141090 n m hn h0 t).1 ht).1
    · rw [← H]; exact ((OMA.iff141090 n m hn h0 t).1 ht).2.1
  · intro m s
    unfold OMA.S_mo_141090.branches
    simp [abs_le]

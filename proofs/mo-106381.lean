import OMAStatements.S_mo_106381
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_106381 in
theorem aux106381 {M : Type*} [CommMonoidWithZero M] [Nontrivial M]
      (wedge : (ℕ → M) → M)
      (hw : ∀ (f : ℕ → M) (z : M), wedge f * z = 0 ↔ ∀ n, f n * z = 0) :
    ((∃ f : ℕ → M, (∀ n, Atom (f n)) ∧
        ∀ z : M, wedge f * z = 0 ↔ 1 * z = 0) ↔
      ((∃ f : ℕ → M, (∀ n, Atom (f n)) ∧
          ∀ a : M, Atom a → ∃ n, BLe a (f n) ∧ BLe (f n) a) ∧
       (∀ x : M, x ≠ 0 → ∃ a : M, Atom a ∧ BLe a x) ∧
       (∀ a : M, Atom a → a * a ≠ 0))) := by
  have trans : ∀ x y w : M, BLe x y → BLe y w → BLe x w := fun x y w h1 h2 z hz => h1 z (h2 z hz)
  constructor
  · rintro ⟨f, hf, hz⟩
    have key : ∀ z : M, z ≠ 0 → ∃ n, f n * z ≠ 0 := by
      intro z hz0
      by_contra hc
      push Not at hc
      exact hz0 (by simpa using (hz z).1 ((hw f z).2 hc))
    -- if f n * x ≠ 0 then f n ≤ x
    have below : ∀ n x, f n * x ≠ 0 → BLe (f n) x ∧ BLe (f n * x) (f n) ∧ BLe (f n * x) x := by
      intro n x h
      have h1 : BLe (f n * x) (f n) := fun z hz => by rw [mul_right_comm, hz, zero_mul]
      have h2 : BLe (f n * x) x := fun z hz => by rw [mul_assoc, hz, mul_zero]
      exact ⟨trans _ _ _ ((hf n).2 _ h h1) h2, h1, h2⟩
    have atomEq : ∀ a, Atom a → ∃ n, f n * a ≠ 0 ∧ BLe a (f n) ∧ BLe (f n) a := by
      intro a ha
      obtain ⟨n, hn⟩ := key a ha.1
      obtain ⟨h0, h1, h2⟩ := below n a hn
      exact ⟨n, hn, trans _ _ _ (ha.2 _ hn h2) h1, h0⟩
    refine ⟨⟨f, hf, fun a ha => ?_⟩, fun x hx => ?_, fun a ha => ?_⟩
    · obtain ⟨n, -, h⟩ := atomEq a ha; exact ⟨n, h⟩
    · obtain ⟨n, hn⟩ := key x hx
      exact ⟨f n, hf n, (below n x hn).1⟩
    · obtain ⟨n, hn, h1, h2⟩ := atomEq a ha
      intro haa
      exact hn (h2 a haa)
  · rintro ⟨⟨f, hf, hall⟩, hx, hsq⟩
    refine ⟨f, hf, fun z => ?_⟩
    rw [hw, one_mul]
    constructor
    · intro h
      by_contra hz0
      obtain ⟨a, ha, hle⟩ := hx z hz0
      obtain ⟨n, h1, h2⟩ := hall a ha
      have : a * f n = 0 := hle (f n) (by rw [mul_comm]; exact h n)
      exact hsq a ha (h1 a (by rw [mul_comm]; exact this))
    · rintro rfl n; exact mul_zero _

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hw
  exact aux106381 wedge hw

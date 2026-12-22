import OMAReductions.R_oeis_a214321_R1

-- Step oeis-a214321.R1.H1: hypothesis H1 of reduction oeis-a214321.R1
-- Credit: @AbelCz

namespace OMAW
open OMA.S_oeis_a214321

def kl : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 17, 22, 25, 28, 36, 37, 38, 43, 44, 47, 49, 54, 57, 60, 65,
    70, 73, 75, 78, 80, 87, 105, 109, 112, 115, 137, 143, 147, 174, 179, 180, 184, 187, 206, 216,
    244, 253, 259, 295, 301, 334, 376, 393, 442, 727, 933]

lemma mem_known_iff (v : ℕ) : v ∈ known ↔ v ∈ kl := by
  simp [known, kl]

def E (x y z : ℕ) : Prop :=
  (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0) ∧ 933 < x ∧ 933 < y ∧ 933 < z

instance (x y z : ℕ) : Decidable (E x y z) := by unfold E; infer_instance

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, z => decide (E x y z)
  | n + 1, x, y, z => decide (933 < x ∨ x ∈ kl) && scan n y z ((z + x) / Nat.gcd z x)

lemma a_step (k : ℕ) : a (k + 3) = (a (k + 2) + a k) / Nat.gcd (a (k + 2)) (a k) := by
  rw [a]

lemma scan_spec : ∀ n k : ℕ, scan n (a k) (a (k + 1)) (a (k + 2)) = true →
    (∀ i < n, a (k + i) ≤ 933 → a (k + i) ∈ kl) ∧ E (a (k + n)) (a (k + n + 1)) (a (k + n + 2)) := by
  intro n
  induction n with
  | zero =>
    intro k h
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | succ n ih =>
    intro k h
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← a_step k] at h2
    obtain ⟨g1, g2⟩ := ih (k + 1) h2
    refine ⟨?_, ?_⟩
    · intro i hi hle
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rcases h1 with h1 | h1
        · exact absurd hle (by simpa using h1)
        · exact h1
      · have := g1 (i - 1) (by omega)
        rw [show k + 1 + (i - 1) = k + i by omega] at this
        exact this hle
    · rw [show k + (n + 1) = k + 1 + n by omega]
      exact g2

lemma scan_run : scan 10000 1 1 1 = true := by
  decide +kernel

def step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (s.2.1, s.2.2, (s.2.2 + s.1) / Nat.gcd s.2.2 s.1)

lemma step_iter (i : ℕ) : step^[i] (1, 1, 1) = (a i, a (i + 1), a (i + 2)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step]
    rw [← a_step i]

lemma wit : ∀ v ∈ kl, v ≤ 933 ∧ ∃ i < 73, (step^[i] (1, 1, 1)).1 = v := by
  decide +kernel

end OMAW

open OMA.S_oeis_a214321 OMAW

theorem OMA.solution : OMA.R_oeis_a214321_R1.H1 := by
  have hs := scan_spec 10000 0 scan_run
  obtain ⟨hs1, hE⟩ := hs
  simp only [Nat.zero_add] at hs1 hE
  obtain ⟨hpar, hx, hy, hz⟩ := hE
  refine ⟨?_, hpar⟩
  ext v
  simp only [Set.mem_setOf_eq]
  rw [mem_known_iff]
  constructor
  · rintro ⟨hv, i, hi, rfl⟩
    rcases Nat.lt_or_ge i 10000 with h | h
    · exact hs1 i h hv
    · exfalso
      have hcases : i = 10000 ∨ i = 10000 + 1 ∨ i = 10000 + 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> omega
  · intro hv
    obtain ⟨hle, i, hi, hiv⟩ := wit v hv
    rw [step_iter] at hiv
    exact ⟨hle, i, by omega, hiv⟩

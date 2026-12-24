import OMAReductions.R_Erdos393_erdos_393_R1

/-! Once m² divides n!, the two factors can be divided by m to give consecutive
integers. A uniform exponential bound for consecutive smooth numbers would then
suffice, since factorial growth beats every fixed exponential. -/

namespace OMA.R_Erdos393_erdos_393_R1_H1_R2

open Filter
open scoped Nat

/-- Elementary divisibility needed to remove the gap. -/
def H1 : Prop := ∀ m a : ℕ, 0 < m → m ^ 2 ∣ a * (a + m) → m ∣ a

/-- A bound for consecutive smooth numbers, independent of the original gap. -/
def H2 : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : ℕ,
  (∀ p : ℕ, p.Prime → p ∣ x * (x + 1) → p ≤ n) → x * (x + 1) ≤ C ^ n

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1.H1 := by
  intro h₁ h₂ m hm
  obtain ⟨C, hC⟩ := h₂
  have hg : ∀ᶠ n : ℕ in atTop, m ^ 2 * C ^ n < n ! := by
    simpa using Nat.eventually_mul_pow_lt_factorial_sub (m ^ 2) C 0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hC.and hg).and (eventually_ge_atTop (m ^ 2)))
  refine (Set.finite_Iio N).subset ?_
  rintro n ⟨a, ha⟩
  change n < N
  by_contra! hn
  obtain ⟨⟨hs, hl⟩, hd⟩ := hN n hn
  have hdv : m ^ 2 ∣ a * (a + m) := ha.symm ▸ Nat.dvd_factorial (by positivity) hd
  obtain ⟨x, rfl⟩ := h₁ m a hm hdv
  have he : n ! = m ^ 2 * (x * (x + 1)) := by rw [← ha]; ring
  have hb := hs x (by
    intro p hp hpdiv
    apply hp.dvd_factorial.mp
    rw [he]
    exact dvd_mul_of_dvd_right hpdiv _)
  exact hl.not_ge (he.le.trans (Nat.mul_le_mul_left _ hb))

end OMA.R_Erdos393_erdos_393_R1_H1_R2

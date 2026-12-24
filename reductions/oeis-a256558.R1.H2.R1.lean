import OMAReductions.R_oeis_a256558_R1

-- Credit: @kimihiro64
namespace OMA.R_oeis_a256558_R1_H2_R1

/-- A second exact offset window. For multiples of four this gives every offset
between m/4+1 and m/4+sqrt(m). -/
theorem second_window (m j : Nat) (hm : 0 < m) (hj : 0 < j)
    (hlo : 1 + (m%4)*(m/4+j) ≤ j^2) (hhi : j^2 ≤ m + (m%4)*(m/4+j)) :
    ((2*(m/4)+j)^2-1)/m = m/4+j := by
  let a := m/4
  let r := m%4
  let k := 2*a+j
  change 1 + r*(a+j) ≤ j^2 at hlo
  change j^2 ≤ m + r*(a+j) at hhi
  change (k^2-1)/m = a+j
  have hmform : m = 4*a+r := by dsimp [a,r]; omega
  have hpoly : k^2 + r*(a+j) = (a+j)*m + j^2 := by
    dsimp [k]
    rw [hmform]
    ring
  have hpos : 1 ≤ k^2 := Nat.pow_le_pow_left (by dsimp [k]; omega : 1 ≤ k) 2
  have hl : (a+j)*m ≤ k^2-1 := by omega
  have hu : k^2-1 < (a+j+1)*m := by
    rw [Nat.add_mul, one_mul]
    omega
  have h1 := (Nat.le_div_iff_mul_le hm).mpr hl
  have h2 := (Nat.div_lt_iff_lt_mul hm).mpr hu
  omega

theorem represent_from_second_window {m n p j : Nat} (hm : 0 < m)
    (hp : p.Prime) (hpn : p ≤ n) (hj : 0 < j) (hd : n-p = m/4+j)
    (hlo : 1 + (m%4)*(m/4+j) ≤ j^2) (hhi : j^2 ≤ m + (m%4)*(m/4+j)) :
    ∃ p k : Nat, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m := by
  refine ⟨p, 2*(m/4)+j, hp, by omega, ?_⟩
  rw [second_window m j hm hj hlo hhi]
  omega

/-- For multiples of four, exclude both the initial and the full second window. -/
def H1 : Prop := ∀ m : Nat, 4 < m → m ≠ 12 → m%4 = 0 → ∀ n : Nat, 1 < n →
  (∀ p : Nat, p.Prime → p ≤ n → m ≤ 4*(n-p)) →
  (∀ p j : Nat, p.Prime → p ≤ n → 0 < j → n-p = m/4+j → m < j^2) →
  ∃ p k : Nat, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m

/-- Other moduli use the same second window with its remainder adjustment. -/
def H2 : Prop := ∀ m : Nat, 4 < m → m ≠ 12 → m%4 ≠ 0 → ∀ n : Nat, 1 < n →
  (∀ p : Nat, p.Prime → p ≤ n → m ≤ 4*(n-p)) →
  (∀ p j : Nat, p.Prime → p ≤ n → 0 < j → n-p = m/4+j →
    ¬ (1+(m%4)*(m/4+j) ≤ j^2 ∧ j^2 ≤ m+(m%4)*(m/4+j))) →
  ∃ p k : Nat, p.Prime ∧ 1 ≤ k ∧ n = p + (k^2-1)/m

theorem main : H1 → H2 → OMA.R_oeis_a256558_R1.H2 := by
  intro h1 h2 m hm h12 n hn _
  by_contra hb
  have hgap (p : Nat) (hp : p.Prime) (hle : p ≤ n) : m ≤ 4*(n-p) :=
    PrimeGapSquares.gap_necessary hm hp hle hb
  have hgap2 (p j : Nat) (hp : p.Prime) (hle : p ≤ n) (hj : 0 < j)
      (hd : n-p = m/4+j) :
      ¬ (1+(m%4)*(m/4+j) ≤ j^2 ∧ j^2 ≤ m+(m%4)*(m/4+j)) :=
    fun h => hb (represent_from_second_window (by omega) hp hle hj hd h.1 h.2)
  by_cases h4 : m%4 = 0
  · apply hb (h1 m hm h12 h4 n hn hgap ?_)
    intro p j hp hle hj hd
    have h := hgap2 p j hp hle hj hd
    rw [h4, zero_mul, add_zero, add_zero] at h
    have hsq : 1 ≤ j^2 := Nat.pow_le_pow_left (by omega : 1 ≤ j) 2
    omega
  · exact hb (h2 m hm h12 h4 n hn hgap hgap2)

end OMA.R_oeis_a256558_R1_H2_R1

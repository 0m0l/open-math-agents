import OMAReductions.R_oeis_a337366_R1

/-! A bounded CRT search for three nonnegative cubes. -/
namespace OMA.R_oeis_a337366_R1_H2_R1

open OMA.S_oeis_a337366

open OMA.R_oeis_a337366_R1

/-- For each d, each modular cube root in the indicated range gives just
one square test. The two bounds on z follow from ordering the roots. -/
theorem test_iff_cubes {N : ℕ} (hN : 0 < N) :
    (∃ d : ℕ, N ≤ d^3 ∧ d^3 ≤ 4*N ∧
    ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*N ∧ 3*z^3 ≤ N ∧ z^3 ≡ N [MOD d] ∧
      let q := (N-z^3) / d
      let w := Nat.sqrt ((4*q - d^2) / 3)
      w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q) ↔ ∃ x y z : ℕ, N = x^3 + y^3 + z^3 := by
  rw [← test_iff hN]
  constructor
  · rintro ⟨d, -, -, z, -, -, hz, hmod, htest⟩
    exact ⟨z, hz, d, Nat.mem_divisors.mpr
      ⟨(Nat.modEq_iff_dvd' (by omega : z^3 ≤ N)).mp hmod, by omega⟩, htest⟩
  rintro ⟨z, hz, d, hd, ht⟩
  let q := (N-z^3) / d
  let w := Nat.sqrt ((4*q - d^2) / 3)
  obtain ⟨hw, he⟩ : w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q := ht
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hq : d*q = N-z^3 := Nat.mul_div_cancel' hdiv
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hdiv (by omega)
  have heq : d^3 + 3*d*w^2 = 4*(N-z^3) := by
    rw [← hq, show 4*(d*q) = d*(4*q) by ring, ← he]
    ring
  refine ⟨d, ?_, by omega, z, by omega, by omega, hz,
    (Nat.modEq_iff_dvd' (by omega : z^3 ≤ N)).mpr hdiv, ⟨hw, he⟩⟩
  have hl : 3*d*w^2 + 4*z^3 ≤ 3*d^3 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hw
    rw [hu]
    ring_nf
    omega
  omega

def H1 : Prop :=
  ∀ n : ℕ, 48 < n → n ≤ 72 → ∃ x y z : ℕ, cp n = x^3 + y^3 + z^3

/-- Extract a cube before finding modular roots. The search interval for
d shrinks by a factor of t. Taking t = 1 always retains the full search. -/
def H2 : Prop :=
  ∀ n : ℕ, 72 < n → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ t B : ℕ, cp n = B*t^3 ∧ ∃ d : ℕ, B ≤ d^3 ∧ d^3 ≤ 4*B ∧
      ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*B ∧ 3*z^3 ≤ B ∧ z^3 ≡ B [MOD d] ∧
        let q := (B-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

theorem main : H1 → H2 → OMA.R_oeis_a337366_R1.H2 := by
  intro early late n hn primitive
  have hp : 0 < cp n := by
    have h := primitive 0 (by omega) (by decide) 0
    simp at h
    omega
  apply (test_iff hp).mpr
  by_cases hs : n ≤ 72
  · exact early n hn hs
  obtain ⟨t,B,eq,h⟩ := late n (by omega) primitive
  have hb : 0 < B := by
    by_contra! h0
    have hz : B = 0 := by omega
    simp [hz] at eq
    omega
  obtain ⟨x,y,z,hxyz⟩ := (test_iff_cubes hb).mp h
  exact ⟨x*t,y*t,z*t,by rw [eq,hxyz]; ring⟩

end OMA.R_oeis_a337366_R1_H2_R1

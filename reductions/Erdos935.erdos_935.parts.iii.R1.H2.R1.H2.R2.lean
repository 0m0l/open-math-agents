import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

/-!
# Two radical estimates for the three-term powerful product

The earlier reduction uses the full abc conjecture. The estimate needed
for this step is the weaker growth of the square of the radical past
each constant times the cube of the starting point.

On an even start `2r`, remove a factor of four to leave the pairwise
coprime factors `r, r+1, 2r+1`. On an odd start `2r+1`, remove a
factor of two to leave the pairwise coprime factors `r+1, 2r+1, 2r+3`.
The radical of each reduced product divides the original radical.
The two hypotheses ask for growth in these two explicit families.

The elementary bound on `B₂(m) * rad(m)^2` is reused from
@GearoidDC's accepted proof of the elementary hypothesis of the
earlier reduction by @tox5tox5. See
https://lefttosolve.com/r/27462#proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2.lean.
-/

open Finset

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2

private theorem powerful_radical (m : ℕ) (hm : 0 < m) :
    Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2 := by
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)

private theorem radical_square_mono {a m : ℕ} (hm : 0 < m) (ham : a ∣ m) :
    (∏ p ∈ a.primeFactors, p) ^ 2 ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := by
  have hsubset : a.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono ham hm.ne'
  have hdvd : (∏ p ∈ a.primeFactors, p) ∣ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsubset
  have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hpos hdvd) 2

private theorem control_powerful {k n : ℕ} (hn : 1 ≤ n)
    (hr : 64 * k * n^3 ≤ (∏ p ∈ (n * (n + 1) * (n + 2)).primeFactors, p) ^ 2) :
    k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n^3 := by
  let m := n * (n + 1) * (n + 2)
  let B := Erdos367.B 2 m
  have hn0 : 0 < n := by omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : m ≤ (2*n)^3 := by
    calc
      m ≤ (n + 1)^3 := by dsimp [m]; nlinarith
      _ ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) 3
  have h : (k*B) * (64*n^3) ≤ n^3 * (64*n^3) := by
    calc
      _ = B * (64 * k * n^3) := by ring
      _ ≤ B * (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.mul_le_mul_left B hr
      _ ≤ m^2 := powerful_radical m hm
      _ ≤ ((2*n)^3)^2 := Nat.pow_le_pow_left hM 2
      _ = n^3 * (64*n^3) := by ring
  exact Nat.le_of_mul_le_mul_right h (by positivity)

/-- Radical-square growth for the primitive factors of an even-start triple. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * r^3 ≤ (∏ p ∈ (r * (r + 1) * (2*r + 1)).primeFactors, p) ^ 2

/-- Radical-square growth for the primitive factors of an odd-start triple. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * (r + 1)^3 ≤ (∏ p ∈ ((r + 1) * (2*r + 1) * (2*r + 3)).primeFactors, p) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H2 := by
  intro hEven hOdd k hk
  obtain ⟨R₁, h₁⟩ := hEven (512*k) (by omega)
  obtain ⟨R₂, h₂⟩ := hOdd (512*k) (by omega)
  refine ⟨2 * max R₁ R₂ + 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn₁ : 2*R₁ + 2 ≤ n := by have := le_max_left R₁ R₂; omega
  have hn₂ : 2*R₂ + 2 ≤ n := by have := le_max_right R₁ R₂; omega
  let m := n * (n + 1) * (n + 2)
  have hm : 0 < m := by dsimp [m]; positivity
  apply control_powerful hn1
  change 64*k*n^3 ≤ (∏ p ∈ m.primeFactors, p)^2
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hre : n = 2*r := by omega
    let a := r * (r + 1) * (2*r + 1)
    have hd : a ∣ m := by
      refine ⟨4, ?_⟩
      dsimp [m, a]
      rw [hre]
      ring
    calc
      _ = (512*k)*r^3 := by rw [hre]; ring
      _ ≤ (∏ p ∈ a.primeFactors, p)^2 := h₁ r (by omega)
      _ ≤ _ := radical_square_mono hm hd
  · have hro : n = 2*r + 1 := by omega
    let a := (r + 1) * (2*r + 1) * (2*r + 3)
    have hd : a ∣ m := by
      refine ⟨2, ?_⟩
      dsimp [m, a]
      rw [hro]
      ring
    calc
      _ ≤ 64*k*(2*(r + 1))^3 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) 3)
      _ = (512*k)*(r + 1)^3 := by ring
      _ ≤ (∏ p ∈ a.primeFactors, p)^2 := h₂ r (by omega)
      _ ≤ _ := radical_square_mono hm hd

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2

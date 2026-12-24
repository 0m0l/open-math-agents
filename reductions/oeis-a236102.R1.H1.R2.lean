import OMAReductions.R_oeis_a236102_R1

-- Reduction oeis-a236102.R1.H1.R2 of step oeis-a236102.R1.H1
-- Credit: @winsid96

/-!
# Partition products and the first Hardy–Ramanujan term

Write P for the partition function, A for the leading exponential term with
its derivative correction, and order the factors as x = P(i) ≤ y = P(j).
The square-root error in H2 permits an absolute approximation to A(k)/A(j)
when x³ ≤ y. For x³ > y we instead approximate the whole product by A(i)A(j).
Neither separation problem involves partition counts or primality.

The cutoff and constants are chosen for convenience. H2 is a remainder
estimate of the kind studied by Lehmer (see also DeSalvo and Pak,
arXiv:1310.7982, Section 2). H3 and H4 are new open separation estimates.
-/

namespace OMA.R_oeis_a236102_R1_H1_R2

private theorem compare_main {x a : ℝ} (hx : 1 ≤ x) (ha : 4 * (a - x)^2 ≤ x) :
    x ≤ 2*a ∧ a ≤ 2*x := by
  constructor
  · by_contra! h
    have := mul_pos (show 0 < x - 2*a by linarith) (show 0 < 3*x - 2*a by linarith)
    nlinarith
  · by_contra! h
    have := mul_pos (show 0 < 2*a - 3*x by linarith) (show 0 < 2*a - x by linarith)
    nlinarith

/-- At a small multiplier the quotient of main terms must be close to an integer. -/
private theorem small_error {x y b c : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hb : 4 * (b - y)^2 ≤ y) (hc : 4 * (c - x*y)^2 ≤ x*y) :
    (c - x*b)^2 ≤ 2 * x^2 * b := by
  have hxy : x*y ≤ x^2*y :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hby := mul_le_mul_of_nonneg_left (compare_main hy hb).1 (sq_nonneg x)
  have heb := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
  linarith only [hc, heb, hxy, hby, sq_nonneg ((c - x*y) + x*(b - y))]

private theorem three_squares (r s t : ℝ) :
    (r - s - t)^2 ≤ 3 * (r^2 + s^2 + t^2) := by
  linear_combination sq_nonneg (r+s) + sq_nonneg (r+t) + sq_nonneg (s-t)

/-- For a large multiplier, replace it by its own main term as well. -/
private theorem large_error {x y a b c : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (ha : 4 * (a - x)^2 ≤ x) (hb : 4 * (b - y)^2 ≤ y)
    (hc : 4 * (c - x*y)^2 ≤ x*y) :
    (c - a*b)^2 ≤ 18 * c * b := by
  have xp : 0 ≤ x := by linarith
  have yp : 0 ≤ y := by linarith
  obtain ⟨bl, bu⟩ := compare_main (hx.trans hxy) hb
  have cl := (compare_main (one_le_mul_of_one_le_of_one_le hx (hx.trans hxy)) hc).1
  have cp : 0 ≤ c := by nlinarith
  have hcb := mul_le_mul cl bl yp (by linarith)
  have h1 : x*y ≤ x*y^2 := mul_le_mul_of_nonneg_left (by nlinarith) xp
  have h2 : x^2*y ≤ x*y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_nonneg xp yp)]
  have h3 : b^2*x ≤ (2*y)^2*x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) bu 2) xp
  have hs := three_squares (c - x*y) (x*(b-y)) (b*(a-x))
  rw [show c - x*y - x*(b-y) - b*(a-x) = c - a*b by ring] at hs
  linarith only [hs, hcb, hc, h1, h2, h3, mul_le_mul_of_nonneg_left hb (sq_nonneg x),
    mul_le_mul_of_nonneg_left ha (sq_nonneg b)]

private theorem sorted_product (P : ℕ → ℕ) (A : ℕ → ℝ)
    (mono : Monotone P) (at_one : P 1 = 1)
    (finite : P 2000 ^ 2 < P 10000 ∧
      ∀ i j k : ℕ, 2 ≤ i → i ≤ j → j < 2000 → j < k → k < 10000 →
        ((P i).Prime ∨ (P j).Prime) → P k = P i * P j →
        P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ))
    (error : ∀ n : ℕ, 1 ≤ n → 4 * (A n - (P n : ℝ))^2 ≤ (P n : ℝ))
    (small : ∀ j k m : ℕ, 2000 ≤ j → j < k → 2 ≤ m → (m : ℝ)^3 ≤ 2 * A j →
      2 * (m : ℝ)^2 * A j < (A k - (m : ℝ) * A j)^2)
    (large : ∀ i j k : ℕ, 2 ≤ i → i ≤ j → 2000 ≤ j → j < k → A j ≤ 16 * (A i)^3 →
      18 * A k * A j < (A k - A i * A j)^2)
    {i j k : ℕ} (hij : i ≤ j) (hi : 1 < P i)
    (hp : (P i).Prime ∨ (P j).Prime) (eq : P k = P i * P j) :
    P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ) := by
  have hi2 : 2 ≤ i := by
    by_contra! h
    have := mono (show i ≤ 1 by omega)
    omega
  have hxy := mono hij
  have hjk : j < k := by
    apply lt_of_not_ge
    intro h
    have hlt : P j < P i * P j := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hi (show 0 < P j by omega)
    exact hlt.not_ge (eq.ge.trans (mono h))
  by_cases hj : j < 2000
  · have bound : P k < P 10000 := by
      apply lt_of_le_of_lt _ finite.1
      rw [eq, sq]
      exact Nat.mul_le_mul (mono (hij.trans hj.le)) (mono hj.le)
    have hk : k < 10000 := lt_of_not_ge fun h => bound.not_ge (mono h)
    exact finite.2 i j k hi2 hij hj hjk hk hp eq
  have hj2 : 2000 ≤ j := by omega
  have hx : 1 ≤ (P i : ℝ) := by exact_mod_cast hi.le
  have hxy' : (P i : ℝ) ≤ P j := by exact_mod_cast hxy
  have ei := error i (by omega)
  have ej := error j (by omega)
  have ek := error k (by omega)
  rw [eq, Nat.cast_mul] at ek
  obtain ⟨bl, bu⟩ := compare_main (hx.trans hxy') ej
  rcases le_total ((P i : ℝ)^3) (P j : ℝ) with hs | hl
  · exact False.elim ((small j k (P i) hj2 hjk hi (hs.trans bl)).not_ge
      (small_error hx (hx.trans hxy') ej ek))
  · have hpow := pow_le_pow_left₀ (by positivity) (compare_main hx ei).1 3
    have hscale : A j ≤ 16 * (A i)^3 := by linarith only [bu, hl, hpow]
    exact False.elim ((large i j k hi2 hij hj2 hjk hscale).not_ge
      (large_error hx hxy' ei ej ek))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/reductions/oeis-a236102.R1.H1.R1.lean#L14-L22 (via LTS Wiki)
private theorem partition_mono : Monotone (fun n : ℕ => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  let f (p : Nat.Partition n) : Nat.Partition (n + 1) :=
    ⟨1 ::ₘ p.parts, by grind, by simp [p.parts_sum, add_comm]⟩
  apply Fintype.card_le_of_injective f
  intro p q h
  have hp : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hp)

/-- Finite verification for the two small indices. -/
def H1 : Prop :=
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  P 2000 ^ 2 < P 10000 ∧
    ∀ i j k : ℕ, 2 ≤ i → i ≤ j → j < 2000 → j < k → k < 10000 →
      ((P i).Prime ∨ (P j).Prime) → P k = P i * P j →
      P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ)

/-- A uniform square-root error estimate. -/
def H2 : Prop :=
  let A := fun n : ℕ =>
    let u := Real.pi * Real.sqrt (24 * (n : ℝ) - 1) / 6
    Real.exp u * (1 - 1/u) / (4 * Real.sqrt 3 * ((n : ℝ) - 1/24))
  ∀ n : ℕ, 1 ≤ n →
    let p : ℝ := Fintype.card (Nat.Partition n)
    4 * (A n - p)^2 ≤ p

/-- Separation from the smaller integral multiples of A(j). -/
def H3 : Prop :=
  let A := fun n : ℕ =>
    let u := Real.pi * Real.sqrt (24 * (n : ℝ) - 1) / 6
    Real.exp u * (1 - 1/u) / (4 * Real.sqrt 3 * ((n : ℝ) - 1/24))
  ∀ j k m : ℕ, 2000 ≤ j → j < k → 2 ≤ m → (m : ℝ)^3 ≤ 2 * A j →
    2 * (m : ℝ)^2 * A j < (A k - (m : ℝ) * A j)^2

/-- Separation from products whose smaller factor is above the cube-root scale. -/
def H4 : Prop :=
  let A := fun n : ℕ =>
    let u := Real.pi * Real.sqrt (24 * (n : ℝ) - 1) / 6
    Real.exp u * (1 - 1/u) / (4 * Real.sqrt 3 * ((n : ℝ) - 1/24))
  ∀ i j k : ℕ, 2 ≤ i → i ≤ j → 2000 ≤ j → j < k → A j ≤ 16 * (A i)^3 →
    18 * A k * A j < (A k - A i * A j)^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a236102_R1.H1 := by
  intro finite error small large q b hq hb ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  let A := fun n : ℕ =>
    let u := Real.pi * Real.sqrt (24 * (n : ℝ) - 1) / 6
    Real.exp u * (1 - 1/u) / (4 * Real.sqrt 3 * ((n : ℝ) - 1/24))
  have classify := @sorted_product P A partition_mono Fintype.card_unique finite error small large
  change P i = q at hi
  change P j = b at hj
  change P k = q * b at hk
  rw [← hk]
  rcases le_total i j with h | h
  · exact @classify i j k h (by rw [hi]; exact hq.one_lt)
      (Or.inl (by rw [hi]; exact hq)) (by rw [hi, hj, hk])
  · exact @classify j i k h (by rw [hj]; exact hb)
      (Or.inr (by rw [hi]; exact hq)) (by rw [hi, hj, hk, Nat.mul_comm])

end OMA.R_oeis_a236102_R1_H1_R2

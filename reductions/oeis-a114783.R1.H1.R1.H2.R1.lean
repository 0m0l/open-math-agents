import OMAReductions.R_oeis_a114783_R1_H1_R1

-- Reduction oeis-a114783.R1.H1.R1.H2.R1 of step oeis-a114783.R1.H1.R1.H2
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a114783_R1_H1_R1_H2_R1

/-!
Put A = 10^k, so that a factorization at length 2k+1 gives
10 A² − 1 = 9pq. Dirichlet approximation to A/p supplies a short
vector (j,r) with r = jA mod p. Its norm j² − 10r² is a nonzero
multiple cp with |c| ≤ 3. This gives an integral factorization

    (j + r√10)(s + t√10) = c(1 + A√10).

The two systems below separate the unit multiplier from the nonunit
multipliers. They are arithmetically distinct: reducing j² = cp mod 5
for p ≠ 5 puts p in the square classes ±1 in the first system and the
nonsquare classes ±2 in the second. All four coordinates are bounded on the
square-root scale of the associated prime. No unique factorization is assumed.
-/

private lemma short_vector (A : ℤ) {p : ℕ} (hp : 0 < p) :
    ∃ j t : ℤ, 0 < j ∧ j^2 ≤ 3*(p:ℤ) ∧ 3*(j*A-(p:ℤ)*t)^2 < (p:ℤ) := by
  let n := Nat.sqrt (3*p)
  have lo : n * n ≤ 3*p := Nat.sqrt_le _
  have hi : 3*p < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have pos : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hi
    omega
  obtain ⟨t,j,hj,le,err⟩ := Real.exists_int_int_abs_mul_sub_le ((A:ℝ)/p) pos
  refine ⟨j,t,hj,?_,?_⟩
  · have hl : (n:ℤ)*(n:ℤ) ≤ 3*(p:ℤ) := by exact_mod_cast lo
    rw [sq]
    exact (mul_self_le_mul_self hj.le le).trans hl
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have np : (0:ℝ) < (n:ℝ)+1 := by positivity
  have bound : |(j:ℝ)*A-(p:ℝ)*t| * ((n:ℝ)+1) ≤ (p:ℝ) := by
    have E : (j:ℝ)*((A:ℝ)/p)-t = ((j:ℝ)*A-(p:ℝ)*t)/p := by
      field_simp
    rw [E, abs_div, abs_of_pos pp, div_le_div_iff₀ pp np, one_mul] at err
    exact err
  have h1 : ((j:ℝ)*A-(p:ℝ)*t)^2 * ((n:ℝ)+1)^2 ≤ (p:ℝ)^2 := by
    have h := pow_le_pow_left₀ (by positivity) bound 2
    rwa [mul_pow, sq_abs] at h
  have h2 : 3*(p:ℝ) < ((n:ℝ)+1)^2 := by rw [sq]; exact_mod_cast hi
  have h3 : 3*((j:ℝ)*A-(p:ℝ)*t)^2 < (p:ℝ) := by
    by_contra! bad
    have h4 := mul_le_mul_of_nonneg_right bad (sq_nonneg ((n:ℝ)+1))
    linarith only [h4, h1, mul_lt_mul_of_pos_left h2 pp]
  exact_mod_cast h3

private lemma nonzero_norm {j r : ℤ} (hj : 0 < j) : j^2 - 10*r^2 ≠ 0 := by
  intro h
  have ne : r ≠ 0 := by
    rintro rfl
    nlinarith
  have ns : ¬ IsSquare (10 : ℕ) := by
    rintro ⟨w,hw⟩
    have : w ≤ 3 := by nlinarith
    nlinarith
  apply ns
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(j:ℚ)/r, ?_⟩
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast ne
  have hq : (j:ℚ)^2 - 10*(r:ℚ)^2 = 0 := by exact_mod_cast h
  push_cast
  field_simp
  nlinarith

/-- Both coordinates on the other side are also on the square-root scale.
The two weighted square inequalities avoid square roots and rounding. -/
private lemma other_vector {A p q j r s t : ℤ}
    (pp : 0 < p) (big : 8 ≤ p*q) (eq : 10*A^2 = 9*p*q+1)
    (jb : j^2 ≤ 3*p) (rb : 3*r^2 < p)
    (es : p*s = j-10*A*r) (et : p*t = A*j-r) :
    s^2 < 40*q ∧ t^2 < 4*q := by
  have pe := congrArg (fun z => p*z) eq
  have pq := mul_le_mul_of_nonneg_left big pp.le
  have weight (x y : ℤ) : 4*(x-y)^2 ≤ 5*x^2 + 20*y^2 := by
    nlinarith only [sq_nonneg (x+4*y)]
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    have bound : 4*(p*s)^2 ≤ 5*(10*A*r)^2 + 20*j^2 := by
      rw [es, sub_sq_comm]
      exact weight _ _
    linarith only [bound,jb,pe,pq,pp,mul_lt_mul_of_pos_left rb
      (show 0 < A^2 by nlinarith only [big,eq])]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    have bound : 4*(p*t)^2 ≤ 5*(A*j)^2 + 20*r^2 := by
      rw [et]
      exact weight _ _
    linarith only [bound,rb,pe,pq,pp,mul_le_mul_of_nonneg_left jb (sq_nonneg A)]

/-- Produce both norms and the two coefficients of the product from a
single application of Dirichlet approximation. -/
theorem bounded_norm_factorization (A : ℤ) {p q : ℕ} (hp : 0 < p)
    (big : 8 ≤ (p:ℤ)*q) (eq : 10*A^2 = 9*(p:ℤ)*q+1) :
    ∃ j r s t c : ℤ, (|c| = 1 ∨ |c| = 2 ∨ |c| = 3) ∧
      0 < j ∧ j^2 ≤ 3*(p:ℤ) ∧ 3*r^2 < (p:ℤ) ∧ s^2 < 40*(q:ℤ) ∧ t^2 < 4*(q:ℤ) ∧
      j^2 - 10*r^2 = c*p ∧ s^2 - 10*t^2 = -9*c*q ∧
      j*s + 10*r*t = c ∧ j*t + r*s = c*A := by
  obtain ⟨j,t,hj,jb,rb⟩ := short_vector A hp
  let r := j*A-(p:ℤ)*t
  let s := 10*A*t-9*(q:ℤ)*j
  let c := j*s+10*r*t
  have norm : j^2 - 10*r^2 = c*p := by
    dsimp [c,s,r]
    linear_combination -j^2 * eq
  have small : |c| = 1 ∨ |c| = 2 ∨ |c| = 3 := by
    have pp : (0:ℤ) < p := by exact_mod_cast hp
    have nz : c ≠ 0 := fun h => nonzero_norm hj (r := r) (by rw [norm,h,zero_mul])
    have upper : c ≤ 3 := by
      apply le_of_mul_le_mul_right _ pp
      nlinarith only [norm,jb,sq_nonneg r]
    have lower : -4 < c := by
      apply lt_of_mul_lt_mul_right _ pp.le
      change 3*r^2 < (p:ℤ) at rb
      nlinarith only [norm,rb,pp,sq_nonneg j]
    rcases le_total 0 c with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have es : (p:ℤ)*s = j-10*A*r := by
    dsimp [s,r]
    linear_combination j * eq
  have et : (p:ℤ)*t = A*j-r := by dsimp [r]; ring
  obtain ⟨sb,tb⟩ := other_vector (by exact_mod_cast hp) big eq jb rb es et
  refine ⟨j,r,s,t,c,small,hj,jb,rb,sb,tb,norm,?_,rfl,?_⟩
  · dsimp [c,s,r]
    linear_combination 10*t^2 * eq
  · dsimp [c,s,r]
    linear_combination -j*t * eq

/-- Unit multiplier. Bound the exponents in the bilinear system with
first norm ±p and second norm ∓9q. -/
def H1 : Prop := ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
  ∀ j r s t c : ℤ, |c| = 1 →
    0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) → s^2 < 40*(q:ℤ) → t^2 < 4*(q:ℤ) →
    j^2 - 10*r^2 = c*p → s^2 - 10*t^2 = -9*c*q →
    j*s + 10*r*t = c → j*t + r*s ≠ c*10^k

/-- Nonunit multiplier. The same bounded vector problem now has
first norm ±2p or ±3p and second norm ∓18q or ∓27q, respectively. -/
def H2 : Prop := ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
  ∀ j r s t c : ℤ, (|c| = 2 ∨ |c| = 3) →
    0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) → s^2 < 40*(q:ℤ) → t^2 < 4*(q:ℤ) →
    j^2 - 10*r^2 = c*p → s^2 - 10*t^2 = -9*c*q →
    j*s + 10*r*t = c → j*t + r*s ≠ c*10^k

theorem main : H1 → H2 → OMA.R_oeis_a114783_R1_H1_R1.H2 := by
  rintro ⟨b,hb⟩ ⟨d,hd⟩
  change ∃ B : ℕ, ∀ e > B, e.Prime → ∀ p q : ℕ, p.Prime → q.Prime →
    p ≤ q → q < 10*p → (10^e-1)/9 ≠ p*q
  refine ⟨2*(max b d)+3, ?_⟩
  intro e he hep p q hp hq le ratio fac
  obtain ⟨k,rfl⟩ := hep.odd_of_ne_two (by omega)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a114783.R1.lean#L17-L20 (via LTS Wiki)
  have id := OMA.R_oeis_a114783_R1.repunit_identity (2*k+1)
  rw [fac, pow_succ, Nat.mul_comm 2 k, pow_mul] at id
  have eq : 10*(10^k:ℤ)^2 = 9*(p:ℤ)*q+1 := by
    have hn : 10*(10^k:ℕ)^2 = 9*p*q+1 := by linarith
    exact_mod_cast hn
  have big : 8 ≤ (p:ℤ)*q := by
    have ten : (10:ℤ)^1 ≤ (10:ℤ)^k := pow_le_pow_right₀ (by decide) (by omega)
    nlinarith
  obtain ⟨j,r,s,t,c,small,hj,jb,rb,sb,tb,norm,norm',unit,coeff⟩ :=
    bounded_norm_factorization (10^k) hp.pos big eq
  rcases small with h|h
  · exact hb k (by omega) hep p q hp hq le ratio j r s t c h hj jb rb sb tb norm norm' unit coeff
  · exact hd k (by omega) hep p q hp hq le ratio j r s t c h hj jb rb sb tb norm norm' unit coeff

end OMA.R_oeis_a114783_R1_H1_R1_H2_R1

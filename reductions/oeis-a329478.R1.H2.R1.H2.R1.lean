import OMAReductions.R_oeis_a329478_R1_H2_R1

-- Reduction oeis-a329478.R1.H2.R1.H2.R1 of step oeis-a329478.R1.H2.R1.H2
-- Credit: @MK-Henry

/-!
# The value of `e F_p(x) F_p(y)` for `p = x0² + 15 y0²`: transfer to one root in the Witt vectors

Notation: `F(z) = Σ_{n<p} beta(n) zⁿ`, `P₈ = k⁸ + k⁷ + 7k⁶ - 7k⁵ + 7k³ + 7k² - k + 1`, `z(k)` and `y(k)` the two CM
points of the parent reduction, `gt` with `5 gt = …` the root of `gt² - gt + 4 = 0` in `ℤ[k]/(P₈)`.

* `H1` (proved by the author, from the development of the sibling step `oeis-a329478.R1.H2.R1.H1`): for `p ≡ 1, 4`
  (mod 15) with `(-15/p) = 1` there is a sequence `th` (the second solution `Θ` of the Apéry recurrence modulo `p`)
  such that in every commutative ring `A` with a Frobenius lift `σ` modulo `p²` the fixpoint equation
  `F(x) (xᵖ - σ x) + p xᵖ Θ(x) = 0` holds, and the square `F(x)² = Z` (resp. `(x F(x))² = Z`) of an integer `Z`
  already gives `e F(x) F(y) = Z σ(e)`.
* `H2` (the global part): over a local domain `O` of characteristic `0` with maximal ideal `(p)` and `⋂ pⁿO = 0`, at a
  root `k` of `P₈`, for `p = m0² + m0 n0 + 4 n0² = la lb` with `la = m0 + n0 gt`, `lb` a unit, there are polynomials
  `A`, `B` of the formal-group shape (`A ≡ a_p Xᵖ`, `B ≡ B(0)` modulo `p`) solving the differential equation of the
  multiplication-by-`la` isogeny on the curve `y² = 4X³ + (z² + 6z + 1) X² + 2z(1 + z) X + z²`, with the stated
  behaviour at the 5-torsion point `X = -z`.
* `H3` (the elliptic part, Satz E): from `H2`'s conclusion, `Θ`, the exact Frobenius at `z` (`s = z` resp.
  `s z = -1`) and the fixpoint congruence it follows that `F(z)² ≡ 4x0² - 2p` (resp. `(z F(z))²`) modulo `p²`.

Proof of `main`: `O = W(GaloisField p 2)` (Witt vectors) is such a ring; the Teichmüller lift `ζ` of an element of
order 15 gives the eight roots `g(ζᵃ)` of `P₈` with exact Frobenius; `H1` (in `W/(p²)`), `H2` and `H3` give
`(xᵉ F(x))² ≡ Z` at all eight roots; interpolation modulo `Φ₁₅` (the differences `ζᵃ - ζᵇ` are units) makes the
polynomial identity hold modulo `p²`, and `ζ_A = z(k)` transports it to every ring `A`; `H1` finishes.
-/

namespace OMA.R_oeis_a329478_R1_H2_R1_H2_R1

open OMA.S_oeis_a329478 Polynomial

/-- Paket A and T2: the fixpoint equation with an explicit `Θ`, and the product identity from the square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 → (p % 15 = 1 ∨ p % 15 = 4) →
    ∃ th : ℕ → ℤ, th 0 = 0 ∧ th 1 = 5 ∧ (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) ∧
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * (∑ n ∈ Finset.range p, ((th n : ℤ) : A) * x ^ n) = 0 ∧
      ∀ Z : ℤ, (p % 15 = 1 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A)) →
        (p % 15 = 4 → (x * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n)) ^ 2 = ((Z : ℤ) : A)) →
        (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x)

/-- The global part: the polynomials `A`, `B` of the isogeny of degree `p` at the root `k`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z : O), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    ∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)

/-- The elliptic part: Satz E with the choice of the conjugate `(m0, n0)` from `p = x0² + 15 y0²`. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    (∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 5 = 1 → s = z) → (p % 5 = 4 → s * z = -1) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
      (p % 5 = 1 → (p : O) ^ 2 ∣ F ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ (z * F) ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O))

/-! ## Number theory -/

theorem b12u_mod15 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) (hmod : p % 5 = 1 ∨ p % 5 = 4) (x0 y0 : ℤ)
    (hxy : (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2) : p % 15 = 1 ∨ p % 15 = 4 := by
  have h3 : (p : ℤ) % 3 = (x0 % 3) * (x0 % 3) % 3 := by
    rw [hxy, show x0 ^ 2 + 15 * y0 ^ 2 = x0 * x0 + 3 * (5 * y0 ^ 2) by ring, Int.add_mul_emod_self_left,
      Int.mul_emod]
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
    omega
  have hx : x0 % 3 = 0 ∨ x0 % 3 = 1 ∨ x0 % 3 = 2 := by omega
  rcases hx with h | h | h <;> rw [h] at h3 <;> norm_num at h3 <;> omega

theorem b12u_nd10 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : ¬ p ∣ 10 := by
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> first | (norm_num at hp; done) | (norm_num at hd; done) | omega

theorem b12u_inv10 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : ∃ c m : ℤ, 10 * c = 1 + (p : ℤ) ^ 2 * m := by
  have hnd := b12u_nd10 p hp h5
  have hco : IsCoprime (10 : ℤ) ((p : ℤ) ^ 2) := by
    apply IsCoprime.pow_right
    have : Nat.Coprime 10 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  obtain ⟨a, b, hab⟩ := hco
  exact ⟨a, -b, by linear_combination hab⟩

/-! ## Witt vectors over a perfect field of characteristic `p` -/

section Witt

variable (p : ℕ) [hpf : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]

theorem b12u_W_dvd_of_coeff [PerfectRing κ p] (x : WittVector p κ) (hx : x.coeff 0 = 0) :
    (p : WittVector p κ) ∣ x := by
  by_cases h0 : x = 0
  · rw [h0]; exact dvd_zero _
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  cases m with
  | zero =>
    exfalso
    have hu : IsUnit (WittVector.constantCoeff x) := by
      rw [hb, pow_zero, one_mul]; exact (b.isUnit).map _
    rw [WittVector.constantCoeff_apply, hx] at hu
    exact not_isUnit_zero hu
  | succ m => exact ⟨(p : WittVector p κ) ^ m * b, by rw [hb, pow_succ']; ring⟩

theorem b12u_W_loc [PerfectRing κ p] : ∀ x : WittVector p κ, IsUnit x ∨ (p : WittVector p κ) ∣ x := by
  intro x
  by_cases h : x.coeff 0 = 0
  · exact Or.inr (b12u_W_dvd_of_coeff p x h)
  · exact Or.inl (WittVector.isUnit_of_coeff_zero_ne_zero x h)

theorem b12u_W_nu : ¬ IsUnit (p : WittVector p κ) := (WittVector.irreducible (k := κ) p).not_isUnit

theorem b12u_W_sep [PerfectRing κ p] :
    ∀ x : WittVector p κ, x ≠ 0 → ∃ n : ℕ, ¬ (p : WittVector p κ) ^ (n + 1) ∣ x := by
  intro x hx
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x hx
  refine ⟨m, fun ⟨c, hc⟩ => b12u_W_nu p (κ := κ) ?_⟩
  have hp0 : (p : WittVector p κ) ^ m ≠ 0 := pow_ne_zero _ (WittVector.p_nonzero p κ)
  have h1 : (p : WittVector p κ) ^ m * ((b : WittVector p κ) - p * c) = 0 := by
    rw [mul_sub, ← hb, hc]; ring
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp0)
  exact isUnit_of_dvd_unit ⟨c, h2⟩ b.isUnit

theorem b12u_W_intdvd : ∀ (j : ℕ) (n : ℤ), (p : WittVector p κ) ^ j ∣ (n : WittVector p κ) →
    (p : ℤ) ^ j ∣ n := by
  intro j
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
    intro n hn
    have hp1 : (p : WittVector p κ) ∣ (n : WittVector p κ) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j)) hn
    obtain ⟨c, hc⟩ := hp1
    have h0 : (n : κ) = 0 := by
      have := congrArg WittVector.constantCoeff hc
      rw [map_intCast, map_mul, map_natCast, CharP.cast_eq_zero κ p, zero_mul] at this
      exact this
    obtain ⟨n1, rfl⟩ := (CharP.intCast_eq_zero_iff κ p n).mp h0
    have hp0 : (p : WittVector p κ) ≠ 0 := WittVector.p_nonzero p κ
    have h2 : (p : WittVector p κ) ^ j ∣ (n1 : WittVector p κ) := by
      rw [pow_succ', Int.cast_mul, Int.cast_natCast] at hn
      exact (mul_dvd_mul_iff_left hp0).mp hn
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih n1 h2)

theorem b12u_W_charZero : CharZero (WittVector p κ) := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h := b12u_W_intdvd p (κ := κ) n ((n : ℕ) : ℤ) (by rw [Int.cast_natCast, hn]; exact dvd_zero _)
  have h' : p ^ n ∣ n := by exact_mod_cast h
  exact Nat.eq_zero_of_dvd_of_lt h' (Nat.lt_pow_self hpf.out.one_lt)

theorem b12u_W_frob [PerfectRing κ p] (a : WittVector p κ) :
    ∃ b : WittVector p κ, WittVector.frobenius a = a ^ p + (p : WittVector p κ) * b := by
  have h0 : (WittVector.frobenius a - a ^ p).coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.coeff_frobenius_charP, sub_self]
  obtain ⟨b, hb⟩ := b12u_W_dvd_of_coeff p _ h0
  exact ⟨b, by linear_combination hb⟩

theorem b12u_W_unit (n : ℕ) (hn : ¬ p ∣ n) : IsUnit (n : WittVector p κ) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  exact fun h => hn ((CharP.cast_eq_zero_iff κ p n).mp h)

end Witt

/-- A unit of order 15 in `GaloisField p 2`. -/
theorem b12u_zeta (p : ℕ) [Fact p.Prime] (h15 : p % 15 = 1 ∨ p % 15 = 4) :
    ∃ u : (GaloisField p 2)ˣ, orderOf u = 15 := by
  have hpm : p ^ 2 % 15 = 1 := by
    rcases h15 with h | h <;> simp [Nat.pow_mod, h]
  have h15d : 15 ∣ p ^ 2 - 1 := by
    generalize p ^ 2 = N at hpm ⊢
    omega
  have hcard : Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, GaloisField.card p 2 (by norm_num)]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField p 2)ˣ) 3
    (by rw [hcard]; exact dvd_trans (by norm_num) h15d)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField p 2)ˣ) 5
    (by rw [hcard]; exact dvd_trans (by norm_num) h15d)
  refine ⟨a * b, ?_⟩
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]

theorem b12u_pow15 {R : Type*} [Monoid R] (w : R) (h : w ^ 15 = 1) (n : ℕ) : w ^ n = w ^ (n % 15) := by
  conv_lhs => rw [← Nat.div_add_mod n 15, pow_add, pow_mul, h, one_pow, one_mul]

/-- A primitive 15th root of unity in a domain is a root of the 15th cyclotomic polynomial. -/
theorem b12u_cyc {R : Type*} [CommRing R] [IsDomain R] (w : R) (h15 : w ^ 15 = 1) (h3 : w ^ 3 ≠ 1)
    (h5 : w ^ 5 ≠ 1) : w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1 = 0 := by
  have e1 : (w ^ 5 - 1) * (w ^ 10 + w ^ 5 + 1) = 0 := by linear_combination h15
  have e2 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h5)
  have e3 : (w ^ 2 + w + 1) * (w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1) = 0 := by linear_combination e2
  have e4 : w ^ 2 + w + 1 ≠ 0 := fun h => h3 (by linear_combination (w - 1) * h)
  exact (mul_eq_zero.mp e3).resolve_left e4

/-! ## Interpolation modulo `p^2` -/

theorem b12u_prod_dvd {Q : Type*} [CommRing Q] (l : List Q) (hl : l.Pairwise fun a b => IsUnit (a - b))
    (f : Q[X]) (hz : ∀ a ∈ l, f.eval a = 0) : (l.map fun a => X - C a).prod ∣ f := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have hfa : f.IsRoot a := hz a (List.mem_cons_self ..)
    have hf : (X - C a) * (f /ₘ (X - C a)) = f := mul_divByMonic_eq_iff_isRoot.mpr hfa
    have hg : ∀ b ∈ l, (f /ₘ (X - C a)).eval b = 0 := by
      intro b hb
      have h1 := hz b (List.mem_cons_of_mem a hb)
      rw [← hf, eval_mul, eval_sub, eval_X, eval_C] at h1
      have hu : IsUnit (b - a) := by rw [← neg_sub]; exact (hl.1 b hb).neg
      exact hu.mul_right_eq_zero.mp h1
    rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [← hf]
    exact mul_dvd_mul_left _ (ih hl.2 _ hg)

theorem b12u_interp {Q : Type*} [CommRing Q] [Nontrivial Q] (l : List Q)
    (hl : l.Pairwise fun a b => IsUnit (a - b)) (f : Q[X]) (hz : ∀ a ∈ l, f.eval a = 0)
    (hdeg : f.natDegree < l.length) : f = 0 := by
  obtain ⟨h, hh⟩ := b12u_prod_dvd l hl f hz
  by_contra hf0
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hf0 hh
  have e : (l.map fun a => X - C a).prod = ((l : Multiset Q).map fun a => X - C a).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hmon : ((l : Multiset Q).map fun a => X - C a).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hd := natDegree_multiset_prod_X_sub_C_eq_card (l : Multiset Q)
  rw [hh, e, hmon.natDegree_mul' hh0, hd, Multiset.coe_card] at hdeg
  omega

/-! ## One root `w = zeta^a` in `W(GaloisField p 2)` -/

set_option maxHeartbeats 8000000 in
theorem b12u_root (p : ℕ) [hpf : Fact p.Prime] (h5 : 5 < p) (h15 : p % 15 = 1 ∨ p % 15 = 4)
    (x0 y0 : ℤ) (hxy : (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2) (Z : ℤ) (hZ : Z = 4 * x0 ^ 2 - 2 * p)
    (h2 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z : O), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    ∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) (h3 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    (∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 5 = 1 → s = z) → (p % 5 = 4 → s * z = -1) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
      (p % 5 = 1 → (p : O) ^ 2 ∣ F ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ (z * F) ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)))
    (th : ℕ → ℤ) (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0)
    (e : ℕ) (he : (p % 15 = 1 ∧ e = 0) ∨ (p % 15 = 4 ∧ e = 1))
    (w : WittVector p (GaloisField p 2)) (hw15 : w ^ 15 = 1) (hw3 : w ^ 3 ≠ 1) (hw5 : w ^ 5 ≠ 1)
    (hwf : WittVector.frobenius w = w ^ p) (tW : WittVector p (GaloisField p 2)) (htW : 10 * tW = 1)
    (kW zW : WittVector p (GaloisField p 2)) (hkW : kW = (w ^ 2 + w ^ 4 + w ^ 5 + w ^ 7)) (hzW : zW = tW ^ 3 * (875 - 1000 * kW + 4625 * kW ^ 2 + 3250 * kW ^ 3 - 6750 * kW ^ 4 + 4125 * kW ^ 5 + 250 * kW ^ 6 + 625 * kW ^ 7)) :
    (p : WittVector p (GaloisField p 2)) ^ 2 ∣ (zW ^ e * ∑ n ∈ Finset.range p, ((beta n : ℤ) : WittVector p (GaloisField p 2)) * zW ^ n) ^ 2 - ((Z : ℤ) : WittVector p (GaloisField p 2)) := by
  have h13 : 13 ≤ p := by omega
  haveI : CharZero (WittVector p (GaloisField p 2)) := b12u_W_charZero p
  have hloc := b12u_W_loc p (κ := GaloisField p 2)
  have hnu := b12u_W_nu p (κ := GaloisField p 2)
  have hsep := b12u_W_sep p (κ := GaloisField p 2)
  have hΦ := b12u_cyc w hw15 hw3 hw5
  have hk8 : kW ^ 8 + kW ^ 7 + 7 * kW ^ 6 - 7 * kW ^ 5 + 7 * kW ^ 3 + 7 * kW ^ 2 - kW + 1 = 0 := by
    rw [hkW]; linear_combination (w ^ 48 + w ^ 47 + 9*w ^ 46 + 16*w ^ 45 + 44*w ^ 44 + 99*w ^ 43 + 175*w ^ 42 + 364*w ^ 41 + 587*w ^ 40 + 986*w ^ 39 + 1552*w ^ 38 + 2211*w ^ 37 + 3218*w ^ 36 + 4213*w ^ 35 + 5439*w ^ 34 + 6701*w ^ 33 + 7745*w ^ 32 + 8803*w ^ 31 + 9314*w ^ 30 + 9579*w ^ 29 + 9290*w ^ 28 + 8576*w ^ 27 + 7532*w ^ 26 + 6104*w ^ 25 + 4787*w ^ 24 + 3247*w ^ 23 + 2105*w ^ 22 + 1124*w ^ 21 + 348*w ^ 20 + 48*w ^ 19 - 244*w ^ 18 - 251*w ^ 17 - 172*w ^ 16 - 131*w ^ 15 - 5*w ^ 14 + 57*w ^ 13 + 79*w ^ 12 + 121*w ^ 11 + 93*w ^ 10 + 85*w ^ 9 + 63*w ^ 8 + 33*w ^ 7 + 25*w ^ 6 + 4*w ^ 5 + 5*w ^ 4 - w ^ 3 + w + 1) * hΦ
  obtain ⟨yW, hyW⟩ : ∃ yW : WittVector p (GaloisField p 2), yW = tW ^ 3 * (-121875 - 21000 * kW + 93375 * kW ^ 2 + 60750 * kW ^ 3 - 149250 * kW ^ 4 + 50875 * kW ^ 5 - 2250 * kW ^ 6 + 9375 * kW ^ 7) := ⟨_, rfl⟩
  -- the Frobenius on t, k, z
  have hσt : WittVector.frobenius tW = tW := by
    have h := congrArg WittVector.frobenius htW
    rw [map_mul, map_ofNat, map_one] at h
    linear_combination tW * h - WittVector.frobenius tW * htW
  have hwp : w ^ p = w ^ (p % 15) := b12u_pow15 w hw15 p
  have hs1 : p % 5 = 1 → WittVector.frobenius zW = zW := by
    intro h
    have h1 : p % 15 = 1 := by omega
    have hσw : WittVector.frobenius w = w := by rw [hwf, hwp, h1, pow_one]
    have hσk : WittVector.frobenius kW = kW := by
      rw [hkW]; simp only [map_add, map_pow, hσw]
    rw [hzW]; simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, hσt, hσk]
  have hs4 : p % 5 = 4 → WittVector.frobenius zW * zW = -1 := by
    intro h
    have h1 : p % 15 = 4 := by omega
    have hσw : WittVector.frobenius w = w ^ 4 := by rw [hwf, hwp, h1]
    obtain ⟨k4, hk4⟩ : ∃ k4 : WittVector p (GaloisField p 2), k4 = ((w ^ 4) ^ 2 + (w ^ 4) ^ 4 + (w ^ 4) ^ 5 + (w ^ 4) ^ 7) := ⟨_, rfl⟩
    have hσk : WittVector.frobenius kW = k4 := by
      rw [hkW, hk4]; simp only [map_add, map_pow, hσw]
    have hkk : kW * k4 = -1 := by
      rw [hkW, hk4]; linear_combination (w ^ 27 + w ^ 26 + 2*w ^ 25 + 2*w ^ 24 + 2*w ^ 23 + w ^ 22 - w ^ 20 - w ^ 19 - w ^ 18 + w ^ 16 + 2*w ^ 15 + 2*w ^ 14 + 2*w ^ 13 + 2*w ^ 12 + w ^ 11 + w ^ 10 - w ^ 7 - w ^ 6 - w ^ 5 + w ^ 2 + w + 1) * hΦ
    have hk4R : k4 = (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) := by
      linear_combination k4 * hk8 - (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) * hkk
    have hσz : WittVector.frobenius zW = tW ^ 3 * (875 - 1000 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) + 4625 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 2 + 3250 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 3 - 6750 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 4 + 4125 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 5 + 250 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 6 + 625 * (kW ^ 7 + kW ^ 6 + 7 * kW ^ 5 - 7 * kW ^ 4 + 7 * kW ^ 2 + 7 * kW - 1) ^ 7) := by
      rw [hzW]; simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, hσt, hσk, hk4R]
    rw [hσz, hzW]
    linear_combination (390625*kW ^ 48*tW ^ 6 + 2500000*kW ^ 47*tW ^ 6 + 25781250*kW ^ 46*tW ^ 6 + 93593750*kW ^ 45*tW ^ 6 + 528046875*kW ^ 44*tW ^ 6 + 1002265625*kW ^ 43*tW ^ 6 + 4460937500*kW ^ 42*tW ^ 6 + 974843750*kW ^ 41*tW ^ 6 + 20139984375*kW ^ 40*tW ^ 6 - 36033187500*kW ^ 39*tW ^ 6 + 118977140625*kW ^ 38*tW ^ 6 - 219196375000*kW ^ 37*tW ^ 6 + 725302562500*kW ^ 36*tW ^ 6 - 1095544406250*kW ^ 35*tW ^ 6 + 2223484843750*kW ^ 34*tW ^ 6 - 3981975890625*kW ^ 33*tW ^ 6 + 5515282984375*kW ^ 32*tW ^ 6 - 4084265781250*kW ^ 31*tW ^ 6 + 6794766265625*kW ^ 30*tW ^ 6 - 5224604734375*kW ^ 29*tW ^ 6 - 6924638000000*kW ^ 28*tW ^ 6 + 6372904265625*kW ^ 27*tW ^ 6 + 34799834203125*kW ^ 26*tW ^ 6 - 30163062515625*kW ^ 25*tW ^ 6 - 44667206875000*kW ^ 24*tW ^ 6 + 50161948515625*kW ^ 23*tW ^ 6 + 68628643750000*kW ^ 22*tW ^ 6 - 65477971890625*kW ^ 21*tW ^ 6 - 68129843328125*kW ^ 20*tW ^ 6 + 68983209218750*kW ^ 19*tW ^ 6 + 71754297625000*kW ^ 18*tW ^ 6 - 49734143968750*kW ^ 17*tW ^ 6 - 52956052171875*kW ^ 16*tW ^ 6 + 33086404343750*kW ^ 15*tW ^ 6 + 40121780125000*kW ^ 14*tW ^ 6 - 9679634968750*kW ^ 13*tW ^ 6 - 17904267218750*kW ^ 12*tW ^ 6 + 3519153734375*kW ^ 11*tW ^ 6 + 8375563671875*kW ^ 10*tW ^ 6 + 1694192656250*kW ^ 9*tW ^ 6 - 628966000000*kW ^ 8*tW ^ 6 + 161450406250*kW ^ 7*tW ^ 6 + 86885312500*kW ^ 6*tW ^ 6 - 77319015625*kW ^ 5*tW ^ 6 - 17235750000*kW ^ 4*tW ^ 6 + 18256140625*kW ^ 3*tW ^ 6 - 3857218750*kW ^ 2*tW ^ 6 + 308250000*kW*tW ^ 6 - 6000000*tW ^ 6) * hk8 + (-100000*tW ^ 5 - 10000*tW ^ 4 - 1000*tW ^ 3 - 100*tW ^ 2 - 10*tW - 1) * htW
  -- the fixpoint equation M(z) = 0 modulo p^2 (Paket A in W / (p^2))
  have hI : Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2} ≤ (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}).comap WittVector.frobenius := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at *
    obtain ⟨c, rfl⟩ := ha
    exact ⟨WittVector.frobenius c, by rw [map_mul, map_pow, map_natCast]⟩
  have hM : (p : WittVector p (GaloisField p 2)) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : WittVector p (GaloisField p 2)) * zW ^ n) *
      (zW ^ p - WittVector.frobenius zW) + (p : WittVector p (GaloisField p 2)) * zW ^ p * ∑ n ∈ Finset.range p, ((th n : ℤ) : WittVector p (GaloisField p 2)) * zW ^ n := by
    have hpp : ((p : ℕ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ^ 2 = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hσ : ∀ a : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}, ∃ b : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2},
        Ideal.quotientMap _ WittVector.frobenius hI a = a ^ p + ((p : ℕ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) * b := by
      intro a
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b0, hb0⟩ := b12u_W_frob p a0
      exact ⟨Ideal.Quotient.mk _ b0, by rw [Ideal.quotientMap_mk, hb0, map_add, map_mul, map_pow, map_natCast]⟩
    have hk' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) hk8
    have ht' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) htW
    have hz' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) hzW
    have hy' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) hyW
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, map_neg] at hk' ht' hz' hy'
    have key := hPA _ _ _ _ _ (Ideal.quotientMap _ WittVector.frobenius hI) hk' ht' hz' hy' hpp hσ
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_add, map_sub, map_mul, map_pow, map_sum, map_intCast, map_natCast]
    simpa only [Ideal.quotientMap_mk] using key
  have hglob := h2 p hpf.out h13 _ hloc hnu hsep kW tW zW hk8 htW hzW
  have hconc := h3 p hpf.out h13 _ hloc hnu kW tW zW (WittVector.frobenius zW) _ _ th hk8 htW hzW rfl rfl
    hglob hth0 hth1 hrel hs1 hs4 hM x0 y0 hxy
  rw [hZ]
  rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [pow_zero, one_mul]; exact hconc.1 (by omega)
  · rw [pow_one]; exact hconc.2 (by omega)

/-! ## The square `F(x)^2 = Z` (resp. `(x F(x))^2 = Z`) in an arbitrary ring -/

set_option maxHeartbeats 8000000 in
theorem b12u_sqA (p : ℕ) [hpf : Fact p.Prime] (h5 : 5 < p) (h15 : p % 15 = 1 ∨ p % 15 = 4)
    (x0 y0 : ℤ) (hxy : (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2)
    (h2 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z : O), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    ∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) (h3 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    (∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 5 = 1 → s = z) → (p % 5 = 4 → s * z = -1) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
      (p % 5 = 1 → (p : O) ^ 2 ∣ F ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ (z * F) ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)))
    (th : ℕ → ℤ) (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0)
    (e : ℕ) (he : (p % 15 = 1 ∧ e = 0) ∨ (p % 15 = 4 ∧ e = 1))
    (A : Type) [CommRing A] (k t x : A) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (ht : 10 * t = 1) (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0) :
    (x ^ e * ∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((4 * x0 ^ 2 - 2 * p : ℤ) : A) := by
  obtain ⟨c, m, hcm⟩ := b12u_inv10 p hpf.out h5
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = 4 * x0 ^ 2 - 2 * p := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨H, hH⟩ : ∃ H : ℤ[X], H = (((C c ^ 3 * (875 - 1000 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) + 4625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 + 3250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 - 6750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 + 4125 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 + 250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 + 625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7))) ^ e * ∑ n ∈ Finset.range p, C (beta n) * ((C c ^ 3 * (875 - 1000 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) + 4625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 + 3250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 - 6750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 + 4125 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 + 250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 + 625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7))) ^ n) ^ 2 - C Z := ⟨_, rfl⟩
  have hev : ∀ (R : Type) [CommRing R] (v : R), aeval v H = (((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ e * ∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) := by
    intro R _ v
    rw [hH]
    simp only [map_sub, map_mul, map_pow, map_add, map_sum, aeval_X, aeval_C, algebraMap_int_eq,
      eq_intCast, map_ofNat, map_intCast]
  have hev' : ∀ (R : Type) [CommRing R] (v : R), (H.map (Int.castRingHom R)).eval v = (((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ e * ∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hev R v
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ[X], Φ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := ⟨_, rfl⟩
  have hΦm : Φ.Monic := by rw [hΦ]; monicity!
  have hΦd : Φ.natDegree = 8 := by rw [hΦ]; compute_degree!
  have hΦ1 : Φ ≠ 1 := by intro h; rw [h, natDegree_one] at hΦd; omega
  have hΦev : ∀ (R : Type) [CommRing R] (v : R), aeval v Φ = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [hΦ]
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]
  have hΦev' : ∀ (R : Type) [CommRing R] (v : R), (Φ.map (Int.castRingHom R)).eval v = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hΦev R v
  -- step 1: all coefficients of H mod Phi are divisible by p^2 (eight roots in W(GaloisField p 2))
  have hcoef : ∀ i : ℕ, (p : ℤ) ^ 2 ∣ (H %ₘ Φ).coeff i := by
    haveI : CharZero (WittVector p (GaloisField p 2)) := b12u_W_charZero p
    obtain ⟨u, hu⟩ := b12u_zeta p h15
    have hfin : IsOfFinOrder (u : GaloisField p 2) := orderOf_pos_iff.mp (by rw [orderOf_units, hu]; norm_num)
    have hord : orderOf (u : GaloisField p 2) = 15 := by rw [orderOf_units, hu]
    have hζ1 : ∀ n : ℕ, (WittVector.teichmuller p (u : GaloisField p 2)) ^ n = 1 ↔ 15 ∣ n := by
      intro n
      constructor
      · intro h
        have h' := congrArg WittVector.constantCoeff h
        rw [map_pow, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h'
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h'
      · rintro ⟨j, rfl⟩
        rw [← map_pow, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, map_one]
    have hζu : ∀ a b : ℕ, a % 15 ≠ b % 15 →
        IsUnit ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a - (WittVector.teichmuller p (u : GaloisField p 2)) ^ b) := by
      intro a b hab
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_pow, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_ne_zero]
      intro h
      have := hfin.pow_inj_mod.mp h
      rw [hord] at this
      exact hab this
    have hζf : WittVector.frobenius (WittVector.teichmuller p (u : GaloisField p 2)) =
        (WittVector.teichmuller p (u : GaloisField p 2)) ^ p := by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
    have hnd := b12u_nd10 p hpf.out h5
    obtain ⟨tW, htW⟩ : ∃ tW : WittVector p (GaloisField p 2), 10 * tW = 1 := by
      have h10 := b12u_W_unit p (κ := GaloisField p 2) 10 hnd
      rw [Nat.cast_ofNat] at h10
      exact h10.exists_right_inv
    have hcQ : ((c : ℤ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) = Ideal.Quotient.mk _ tW := by
      have hp2 : ((p : ℕ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ^ 2 = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})), ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have h10 : (10 : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) * ((c : ℤ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) = 1 := by
        have := congrArg (Int.cast : ℤ → WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) hcm
        push_cast at this
        rw [this, hp2, zero_mul, add_zero]
      have ht' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) htW
      rw [map_mul, map_ofNat, map_one] at ht'
      linear_combination (Ideal.Quotient.mk _ tW) * h10 - ((c : ℤ) : WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) * ht'
    haveI : Nontrivial (WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) := by
      rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff two_ne_zero]
      exact b12u_W_nu p
    have hvan : ∀ a ∈ ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ),
        (H.map (Int.castRingHom (WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}))).eval (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a)) = 0 := by
      intro a ha
      have hw15 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 15 = 1 := by
        rw [← pow_mul, hζ1]; exact Dvd.intro_left a rfl
      have hw3 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 3 ≠ 1 := by
        rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hw5 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 5 ≠ 1 := by
        rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hwf : WittVector.frobenius ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) =
          ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ p := by
        rw [map_pow, hζf, ← pow_mul, ← pow_mul, mul_comm]
      obtain ⟨kW, hkW⟩ : ∃ kW : WittVector p (GaloisField p 2), kW = ((WittVector.teichmuller p (u : GaloisField p 2) ^ a) ^ 2 + (WittVector.teichmuller p (u : GaloisField p 2) ^ a) ^ 4 + (WittVector.teichmuller p (u : GaloisField p 2) ^ a) ^ 5 + (WittVector.teichmuller p (u : GaloisField p 2) ^ a) ^ 7) := ⟨_, rfl⟩
      obtain ⟨zW, hzW⟩ : ∃ zW : WittVector p (GaloisField p 2), zW = tW ^ 3 * (875 - 1000 * kW + 4625 * kW ^ 2 + 3250 * kW ^ 3 - 6750 * kW ^ 4 + 4125 * kW ^ 5 + 250 * kW ^ 6 + 625 * kW ^ 7) := ⟨_, rfl⟩
      have hdv := b12u_root p h5 h15 x0 y0 hxy Z hZ h2 h3 th hth0 hth1 hrel hPA e he _ hw15 hw3 hw5 hwf
        tW htW kW zW hkW hzW
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr hdv)
      rw [hzW, hkW] at h0
      rw [hev', hcQ]
      simpa only [map_sub, map_mul, map_pow, map_add, map_sum, map_intCast, map_ofNat] using h0
    have hl : List.Pairwise (fun a b => IsUnit (a - b)) (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a)) := by
      rw [List.pairwise_map]
      have hd : ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).Pairwise (fun a b => a % 15 ≠ b % 15) := by decide
      exact hd.imp fun {a b} hab => by rw [← map_sub]; exact (hζu a b hab).map _
    have hz : ∀ v ∈ (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a)), ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}))).eval v = 0 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      have hsplit := modByMonic_add_div H Φ
      rw [eq_sub_of_add_eq hsplit, Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, hvan a ha, hΦev']
      have hw15 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 15 = 1 := by
        rw [← pow_mul, hζ1]; exact Dvd.intro_left a rfl
      have hw3 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 3 ≠ 1 := by
        rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hw5 : ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a) ^ 5 ≠ 1 := by
        rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) (b12u_cyc _ hw15 hw3 hw5)
      simp only [map_add, map_sub, map_pow, map_one, map_zero] at hc ⊢
      rw [hc, zero_mul, sub_zero]
    have hdeg : ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}))).natDegree < List.length (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 2)) ^ a)) := by
      have h1 := natDegree_modByMonic_lt H hΦm hΦ1
      have h2 := natDegree_map_le (f := Int.castRingHom (WittVector p (GaloisField p 2) ⧸ Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})) (p := H %ₘ Φ)
      simp only [List.length_map, List.length_cons, List.length_nil]
      omega
    have hzero := b12u_interp _ hl _ hz hdeg
    intro i
    have hci := congrArg (fun f => f.coeff i) hzero
    simp only [coeff_map, coeff_zero, eq_intCast] at hci
    rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 2)) ^ 2})), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hci
    exact b12u_W_intdvd p 2 _ hci
  -- step 2: descend to A through zeta_A = z(k)
  obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).mpr hcoef
  obtain ⟨s, hs⟩ : ∃ s : A, 40 * s = 1 := ⟨25 * t ^ 3, by linear_combination (100 * t ^ 2 + 10 * t + 1) * ht⟩
  obtain ⟨vA, hvA⟩ : ∃ v : A, v = s * (-3 + 92 * k + 127 * k ^ 2 - 26 * k ^ 3 - 82 * k ^ 4 + 107 * k ^ 5 + 18 * k ^ 6 + 15 * k ^ 7) := ⟨_, rfl⟩
  have hΦA : vA ^ 8 - vA ^ 7 + vA ^ 5 - vA ^ 4 + vA ^ 3 - vA + 1 = 0 := by
    rw [hvA]; linear_combination (2562890625*k ^ 48*s ^ 8 + 22040859375*k ^ 47*s ^ 8 + 209610281250*k ^ 46*s ^ 8 + 1018513237500*k ^ 45*s ^ 8 + 5137752796875*k ^ 44*s ^ 8 + 15564505752000*k ^ 43*s ^ 8 + 51029238808575*k ^ 42*s ^ 8 + 88890514903440*k ^ 41*s ^ 8 + 213192858000681*k ^ 40*s ^ 8 + 120738372580026*k ^ 39*s ^ 8 + 532562862574008*k ^ 38*s ^ 8 + 28677257012079*k ^ 37*s ^ 8 + 2617867363503087*k ^ 36*s ^ 8 + 1279214195020200*k ^ 35*s ^ 8 + 5467595469784692*k ^ 34*s ^ 8 - 1907477194122504*k ^ 33*s ^ 8 - 718391252690867*k ^ 32*s ^ 8 + 17428616828942899*k ^ 31*s ^ 8 + 23473558388493264*k ^ 30*s ^ 8 + 28358430218460418*k ^ 29*s ^ 8 - 43829299446980266*k ^ 28*s ^ 8 - 76498121613306643*k ^ 27*s ^ 8 + 229361559358499131*k ^ 26*s ^ 8 + 236089791268650860*k ^ 25*s ^ 8 - 418185260504880894*k ^ 24*s ^ 8 - 255936333748574692*k ^ 23*s ^ 8 + 756177995374164339*k ^ 22*s ^ 8 + 375983903162528947*k ^ 21*s ^ 8 - 812186832091579474*k ^ 20*s ^ 8 - 279117635063198642*k ^ 19*s ^ 8 + 871017023331796344*k ^ 18*s ^ 8 + 362162656951697677*k ^ 17*s ^ 8 - 575672797581698299*k ^ 16*s ^ 8 - 234775675118696880*k ^ 15*s ^ 8 + 407410447779598836*k ^ 14*s ^ 8 + 250431395246466928*k ^ 13*s ^ 8 - 128364357503114521*k ^ 12*s ^ 8 - 112514844532344143*k ^ 11*s ^ 8 + 52551841525745984*k ^ 10*s ^ 8 + 72921649080702966*k ^ 9*s ^ 8 + 13670888775143993*k ^ 8*s ^ 8 - 11359779347469976*k ^ 7*s ^ 8 - 4860833680664593*k ^ 6*s ^ 8 + 1001408088036960*k ^ 5*s ^ 8 + 865071218041547*k ^ 4*s ^ 8 + 5431538405116*k ^ 3*s ^ 8 - 86576929267302*k ^ 2*s ^ 8 - 7748985606631*k*s ^ 8 + 7042132382041*s ^ 8) * hk + (170859375*k ^ 49*s ^ 7 + 1435218750*k ^ 48*s ^ 7 + 13698365625*k ^ 47*s ^ 7 + 65222718750*k ^ 46*s ^ 7 + 330109880625*k ^ 45*s ^ 7 + 973372883175*k ^ 44*s ^ 7 + 3217640480145*k ^ 43*s ^ 7 + 5290533842787*k ^ 42*s ^ 7 + 13220957548071*k ^ 41*s ^ 7 + 5308059874131*k ^ 40*s ^ 7 + 34909036510698*k ^ 39*s ^ 7 - 5503526148519*k ^ 38*s ^ 7 + 181004283681900*k ^ 37*s ^ 7 + 50194650505923*k ^ 36*s ^ 7 + 379546968136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 - 214565349332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 + 33403237342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 + 1133267192082446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 + 1468296002739951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 + 1858893438607430*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 - 3288745250546748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 - 4457480019394111*k ^ 28*s ^ 7 + 4490386200*k ^ 28*s ^ 6 + 112259655*k ^ 28*s ^ 5 + 50625*k ^ 28*s ^ 4 + 15865848773773622*k ^ 27*s ^ 7 - 191401210200*k ^ 27*s ^ 6 - 4785030255*k ^ 27*s ^ 5 + 243000*k ^ 27*s ^ 4 + 13522563159132603*k ^ 26*s ^ 7 + 199594334400*k ^ 26*s ^ 6 + 4989858360*k ^ 26*s ^ 5 + 1881900*k ^ 26*s ^ 4 - 27490347200308806*k ^ 25*s ^ 7 - 1028416071080*k ^ 25*s ^ 6 - 25710401777*k ^ 25*s ^ 5 + 4443120*k ^ 25*s ^ 4 - 13245746830903370*k ^ 24*s ^ 7 - 445057597600*k ^ 24*s ^ 6 - 11126439940*k ^ 24*s ^ 5 + 17465166*k ^ 24*s ^ 4 + 47793011627461785*k ^ 23*s ^ 7 - 991365786400*k ^ 23*s ^ 6 - 24784144660*k ^ 23*s ^ 5 + 11569716*k ^ 23*s ^ 4 + 21223346002549020*k ^ 22*s ^ 7 + 838757939400*k ^ 22*s ^ 6 + 20968948485*k ^ 22*s ^ 5 + 44454900*k ^ 22*s ^ 4 - 48356871325706735*k ^ 21*s ^ 7 + 2483369469600*k ^ 21*s ^ 6 + 62084236740*k ^ 21*s ^ 5 - 57596544*k ^ 21*s ^ 4 - 3375*k ^ 21*s ^ 3 - 15325337248188320*k ^ 20*s ^ 7 - 8179217175320*k ^ 20*s ^ 6 - 204480429383*k ^ 20*s ^ 5 + 115414849*k ^ 20*s ^ 4 - 12150*k ^ 20*s ^ 3 + 51078807004449710*k ^ 19*s ^ 7 - 9431652764000*k ^ 19*s ^ 6 - 235791319100*k ^ 19*s ^ 5 + 28028104*k ^ 19*s ^ 4 - 86805*k ^ 19*s ^ 3 + 23056178717495835*k ^ 18*s ^ 7 + 14717781657200*k ^ 18*s ^ 6 + 367944541430*k ^ 18*s ^ 5 + 415106534*k ^ 18*s ^ 4 - 123822*k ^ 18*s ^ 3 - 30391044671205556*k ^ 17*s ^ 7 + 8276619310800*k ^ 17*s ^ 6 + 206915482770*k ^ 17*s ^ 5 + 130948800*k ^ 17*s ^ 4 - 468819*k ^ 17*s ^ 3 - 14395717996311863*k ^ 16*s ^ 7 - 26819837720000*k ^ 16*s ^ 6 - 670495943000*k ^ 16*s ^ 5 - 895374856*k ^ 16*s ^ 4 + 207513*k ^ 16*s ^ 3 + 21572583212575212*k ^ 15*s ^ 7 - 12951406899560*k ^ 15*s ^ 6 - 323785172489*k ^ 15*s ^ 5 + 445220316*k ^ 15*s ^ 4 - 572219*k ^ 15*s ^ 3 + 16545511585855836*k ^ 14*s ^ 7 + 24108634972400*k ^ 14*s ^ 6 + 602715874310*k ^ 14*s ^ 5 + 2192103580*k ^ 14*s ^ 4 + 1068465*k ^ 14*s ^ 3 - 4006952756150583*k ^ 13*s ^ 7 + 6810673861800*k ^ 13*s ^ 6 + 170266846545*k ^ 13*s ^ 5 - 506825940*k ^ 13*s ^ 4 - 3026934*k ^ 13*s ^ 3 - 6101082829738350*k ^ 12*s ^ 7 - 23633129000800*k ^ 12*s ^ 6 - 590828225020*k ^ 12*s ^ 5 - 2085845320*k ^ 12*s ^ 4 - 4146443*k ^ 12*s ^ 3 + 1933968397071861*k ^ 11*s ^ 7 - 9961350290400*k ^ 11*s ^ 6 - 249033757260*k ^ 11*s ^ 5 + 1191452880*k ^ 11*s ^ 4 + 4506711*k ^ 11*s ^ 3 + 4342167980254994*k ^ 10*s ^ 7 + 10267001041720*k ^ 10*s ^ 6 + 256675026043*k ^ 10*s ^ 5 + 2382201550*k ^ 10*s ^ 4 + 2972847*k ^ 10*s ^ 3 + 1793687761953781*k ^ 9*s ^ 7 + 3611019116400*k ^ 9*s ^ 6 + 90275477910*k ^ 9*s ^ 5 - 386497416*k ^ 9*s ^ 4 - 8879395*k ^ 9*s ^ 3 - 30286511470323*k ^ 8*s ^ 7 - 6132775045000*k ^ 8*s ^ 6 - 153319376125*k ^ 8*s ^ 5 - 1171520431*k ^ 8*s ^ 4 - 5348442*k ^ 8*s ^ 3 - 184333027364903*k ^ 7*s ^ 7 - 3911570011000*k ^ 7*s ^ 6 - 97789250275*k ^ 7*s ^ 5 + 391707720*k ^ 7*s ^ 4 + 4439451*k ^ 7*s ^ 3 + 600*k ^ 7*s ^ 2 + 15*k ^ 7*s - 6164646680293*k ^ 6*s ^ 7 - 33155142400*k ^ 6*s ^ 6 - 828878560*k ^ 6*s ^ 5 + 835586284*k ^ 6*s ^ 4 + 1880603*k ^ 6*s ^ 3 + 720*k ^ 6*s ^ 2 + 18*k ^ 6*s + 11830033591685*k ^ 5*s ^ 7 + 273683164520*k ^ 5*s ^ 6 + 6842079113*k ^ 5*s ^ 5 + 196160476*k ^ 5*s ^ 4 - 3818329*k ^ 5*s ^ 3 + 4280*k ^ 5*s ^ 2 + 107*k ^ 5*s - 4974893264061*k ^ 4*s ^ 7 - 122906952000*k ^ 4*s ^ 6 - 3072673800*k ^ 4*s ^ 5 - 96503226*k ^ 4*s ^ 4 - 3251665*k ^ 4*s ^ 3 - 3280*k ^ 4*s ^ 2 - 82*k ^ 4*s - 2176765351102*k ^ 3*s ^ 7 - 54471338800*k ^ 3*s ^ 6 - 1361783470*k ^ 3*s ^ 5 - 32450536*k ^ 3*s ^ 4 - 609274*k ^ 3*s ^ 3 - 1040*k ^ 3*s ^ 2 - 26*k ^ 3*s + 738329688289*k ^ 2*s ^ 7 + 18459305800*k ^ 2*s ^ 6 + 461482645*k ^ 2*s ^ 5 + 11481220*k ^ 2*s ^ 4 + 275947*k ^ 2*s ^ 3 + 5080*k ^ 2*s ^ 2 + 127*k ^ 2*s + 369777909476*k*s ^ 7 + 9244436000*k*s ^ 6 + 231110900*k*s ^ 5 + 5778704*k*s ^ 4 + 144716*k*s ^ 3 + 3680*k*s ^ 2 + 92*k*s - 176053309387*s ^ 7 - 4401332680*s ^ 6 - 110033317*s ^ 5 - 2750839*s ^ 4 - 68773*s ^ 3 - 1720*s ^ 2 - 43*s - 1) * hs
  have hgA : (vA ^ 2 + vA ^ 4 + vA ^ 5 + vA ^ 7) = k := by
    rw [hvA]; linear_combination (6834375000*k ^ 41*s ^ 8 + 50574375000*k ^ 40*s ^ 8 + 449519625000*k ^ 39*s ^ 8 + 1853209125000*k ^ 38*s ^ 8 + 8558569350000*k ^ 37*s ^ 8 + 20502678852000*k ^ 36*s ^ 8 + 60863557528800*k ^ 35*s ^ 8 + 63655206043680*k ^ 34*s ^ 8 + 166581583891560*k ^ 33*s ^ 8 - 46284232605480*k ^ 32*s ^ 8 + 520136000184240*k ^ 31*s ^ 8 + 186925374913680*k ^ 30*s ^ 8 + 2228617107328920*k ^ 29*s ^ 8 + 540346638932040*k ^ 28*s ^ 8 - 489502650874720*k ^ 27*s ^ 8 + 511329161165760*k ^ 26*s ^ 8 + 2876316398995520*k ^ 25*s ^ 8 + 19121834913110480*k ^ 24*s ^ 8 + 3405963244181960*k ^ 23*s ^ 8 - 40979503080371480*k ^ 22*s ^ 8 + 17902600065047040*k ^ 21*s ^ 8 + 89738985184286880*k ^ 20*s ^ 8 - 19652255591333160*k ^ 19*s ^ 8 - 98258580283338920*k ^ 18*s ^ 8 + 46957355269624560*k ^ 17*s ^ 8 + 120793099738863520*k ^ 16*s ^ 8 - 20229139118627360*k ^ 15*s ^ 8 - 81868652387422080*k ^ 14*s ^ 8 + 23720376595533240*k ^ 13*s ^ 8 + 71225723826781480*k ^ 12*s ^ 8 + 10277525288377360*k ^ 11*s ^ 8 - 24258472472131280*k ^ 10*s ^ 8 - 1992356468637080*k ^ 9*s ^ 8 + 15149224735534040*k ^ 8*s ^ 8 + 9411700840129280*k ^ 7*s ^ 8 + 1451428543669760*k ^ 6*s ^ 8 - 271829293294080*k ^ 5*s ^ 8 + 143582017311120*k ^ 4*s ^ 8 + 164657196002840*k ^ 3*s ^ 8 + 23477715507480*k ^ 2*s ^ 8 - 8800569020440*k*s ^ 8 + 37055720520*s ^ 8) * hk + (-170859375*k ^ 49*s ^ 7 - 1435218750*k ^ 48*s ^ 7 - 13698365625*k ^ 47*s ^ 7 - 65222718750*k ^ 46*s ^ 7 - 330109880625*k ^ 45*s ^ 7 - 973372883175*k ^ 44*s ^ 7 - 3217640480145*k ^ 43*s ^ 7 - 5290533842787*k ^ 42*s ^ 7 - 13220957548071*k ^ 41*s ^ 7 - 5308059874131*k ^ 40*s ^ 7 - 34909036510698*k ^ 39*s ^ 7 + 5503526148519*k ^ 38*s ^ 7 - 181004283681900*k ^ 37*s ^ 7 - 50194650505923*k ^ 36*s ^ 7 - 379549398136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 + 214550769332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 - 33524899342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 - 1133658778482446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 - 1469966641779951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 - 1861482648665030*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 + 3281173716434748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 + 4457832770290111*k ^ 28*s ^ 7 + 4328386200*k ^ 28*s ^ 6 + 108209655*k ^ 28*s ^ 5 - 50625*k ^ 28*s ^ 4 - 15881191974589622*k ^ 27*s ^ 7 - 192178810200*k ^ 27*s ^ 6 - 4804470255*k ^ 27*s ^ 5 - 243000*k ^ 27*s ^ 4 - 13506836495580603*k ^ 26*s ^ 7 + 193572254400*k ^ 26*s ^ 6 + 4839306360*k ^ 26*s ^ 5 - 1881900*k ^ 26*s ^ 4 + 27407505195262406*k ^ 25*s ^ 7 - 1042634055080*k ^ 25*s ^ 6 - 26065851377*k ^ 25*s ^ 5 - 4443120*k ^ 25*s ^ 4 + 13207906681847370*k ^ 24*s ^ 7 - 500946128800*k ^ 24*s ^ 6 - 12523653220*k ^ 24*s ^ 5 - 17465166*k ^ 24*s ^ 4 - 47873801814021785*k ^ 23*s ^ 7 - 1028388877600*k ^ 23*s ^ 6 - 25709721940*k ^ 23*s ^ 5 - 11569716*k ^ 23*s ^ 4 - 21161935594597020*k ^ 22*s ^ 7 + 696502259400*k ^ 22*s ^ 6 + 17412556485*k ^ 22*s ^ 5 - 44454900*k ^ 22*s ^ 4 + 48562904600906735*k ^ 21*s ^ 7 + 2667462410400*k ^ 21*s ^ 6 + 66686560260*k ^ 21*s ^ 5 + 57461544*k ^ 21*s ^ 4 + 14656195669490720*k ^ 20*s ^ 7 - 8549322292120*k ^ 20*s ^ 6 - 213733057303*k ^ 20*s ^ 5 - 115900849*k ^ 20*s ^ 4 - 51837149043681710*k ^ 19*s ^ 7 - 9526898216800*k ^ 19*s ^ 6 - 238172455420*k ^ 19*s ^ 5 - 31500304*k ^ 19*s ^ 4 - 21932206805591835*k ^ 18*s ^ 7 + 13381516140400*k ^ 18*s ^ 6 + 334537903510*k ^ 18*s ^ 5 - 420059414*k ^ 18*s ^ 4 + 31035212593029556*k ^ 17*s ^ 7 + 7827578734800*k ^ 17*s ^ 6 + 195689468370*k ^ 17*s ^ 5 - 149701560*k ^ 17*s ^ 4 + 12365270193559863*k ^ 16*s ^ 7 - 23941357348800*k ^ 16*s ^ 6 - 598533933720*k ^ 16*s ^ 5 + 903675376*k ^ 16*s ^ 4 - 22667148845628012*k ^ 15*s ^ 7 - 14412733926760*k ^ 15*s ^ 6 - 360318348169*k ^ 15*s ^ 5 - 468109076*k ^ 15*s ^ 4 - 14894697815903836*k ^ 14*s ^ 7 + 17161709276400*k ^ 14*s ^ 6 + 429042731910*k ^ 14*s ^ 5 - 2149724980*k ^ 14*s ^ 4 - 9000*k ^ 14*s ^ 3 - 225*k ^ 14*s ^ 2 + 4608876138374583*k ^ 13*s ^ 7 + 8237410693800*k ^ 13*s ^ 6 + 205935267345*k ^ 13*s ^ 5 + 384884580*k ^ 13*s ^ 4 - 21600*k ^ 13*s ^ 3 - 540*k ^ 13*s ^ 2 + 4466443934954350*k ^ 12*s ^ 7 - 17232843368800*k ^ 12*s ^ 6 - 430821084220*k ^ 12*s ^ 5 + 1914333200*k ^ 12*s ^ 4 - 141360*k ^ 12*s ^ 3 - 3534*k ^ 12*s ^ 2 - 2871987749583861*k ^ 11*s ^ 7 - 13489133522400*k ^ 11*s ^ 6 - 337228338060*k ^ 11*s ^ 5 - 1013411640*k ^ 11*s ^ 4 - 55680*k ^ 11*s ^ 3 - 1392*k ^ 11*s ^ 2 - 3818909427797394*k ^ 10*s ^ 7 + 2814462769720*k ^ 10*s ^ 6 + 70361569243*k ^ 10*s ^ 5 - 2275634870*k ^ 10*s ^ 4 - 308680*k ^ 10*s ^ 3 - 7717*k ^ 10*s ^ 2 - 1476563196993781*k ^ 9*s ^ 7 + 4317095007600*k ^ 9*s ^ 6 + 107927375190*k ^ 9*s ^ 5 + 54800016*k ^ 9*s ^ 4 + 586960*k ^ 9*s ^ 3 + 14674*k ^ 9*s ^ 2 - 324942469281677*k ^ 8*s ^ 7 - 2747949473800*k ^ 8*s ^ 6 - 68698736845*k ^ 8*s ^ 5 + 943995551*k ^ 8*s ^ 4 - 339680*k ^ 8*s ^ 3 - 8492*k ^ 8*s ^ 2 - 170915760715097*k ^ 7*s ^ 7 - 4969649691000*k ^ 7*s ^ 6 - 124241242275*k ^ 7*s ^ 5 - 269592080*k ^ 7*s ^ 4 - 1386560*k ^ 7*s ^ 3 - 34664*k ^ 7*s ^ 2 - 98569892583707*k ^ 6*s ^ 7 - 2585208339200*k ^ 6*s ^ 6 - 64630208480*k ^ 6*s ^ 5 - 759446964*k ^ 6*s ^ 4 + 22880*k ^ 6*s ^ 3 + 572*k ^ 6*s ^ 2 - 22531841998085*k ^ 5*s ^ 7 - 541228374680*k ^ 5*s ^ 6 - 13530709367*k ^ 5*s ^ 5 - 313159236*k ^ 5*s ^ 4 + 893360*k ^ 5*s ^ 3 + 22334*k ^ 5*s ^ 2 - 2041621167939*k ^ 4*s ^ 7 - 52505908800*k ^ 4*s ^ 6 - 1312647720*k ^ 4*s ^ 5 - 52502574*k ^ 4*s ^ 4 - 473480*k ^ 4*s ^ 3 - 11837*k ^ 4*s ^ 2 - 1995872184898*k ^ 3*s ^ 7 - 49844599600*k ^ 3*s ^ 6 - 1246114990*k ^ 3*s ^ 5 - 29558824*k ^ 3*s ^ 4 - 940960*k ^ 3*s ^ 3 - 23524*k ^ 3*s ^ 2 - 813441864289*k ^ 2*s ^ 7 - 20337110200*k ^ 2*s ^ 6 - 508427755*k ^ 2*s ^ 5 - 12766540*k ^ 2*s ^ 4 - 308080*k ^ 2*s ^ 3 - 7702*k ^ 2*s ^ 2 + 220940618524*k*s ^ 7 + 5523527200*k*s ^ 6 + 138088180*k*s ^ 5 + 3453136*k*s ^ 4 + 86080*k*s ^ 3 + 2152*k*s ^ 2 + 40*k*s + k - 926393013*s ^ 7 - 23159880*s ^ 6 - 578997*s ^ 5 - 14481*s ^ 4 - 360*s ^ 3 - 9*s ^ 2) * hs
  have hcA : ((c : ℤ) : A) = t := by
    have h10 : (10 : A) * ((c : ℤ) : A) = 1 := by
      have := congrArg (Int.cast : ℤ → A) hcm
      push_cast at this
      rw [this, hpp, zero_mul, add_zero]
    linear_combination t * h10 - ((c : ℤ) : A) * ht
  have key := congrArg (aeval vA) (modByMonic_add_div H Φ)
  rw [map_add, map_mul, hev, hΦev, hΦA, zero_mul, add_zero, hr, map_mul, aeval_C, algebraMap_int_eq,
    eq_intCast, Int.cast_pow, Int.cast_natCast, hpp, zero_mul, hcA, hgA, ← hx] at key
  linear_combination -key

/-! ## Assembly -/

theorem b12u_glue (h1 : ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 → (p % 15 = 1 ∨ p % 15 = 4) →
    ∃ th : ℕ → ℤ, th 0 = 0 ∧ th 1 = 5 ∧ (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) ∧
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * (∑ n ∈ Finset.range p, ((th n : ℤ) : A) * x ^ n) = 0 ∧
      ∀ Z : ℤ, (p % 15 = 1 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A)) →
        (p % 15 = 4 → (x * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n)) ^ 2 = ((Z : ℤ) : A)) →
        (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x)) (h2 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z : O), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    ∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) (h3 : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    (∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 5 = 1 → s = z) → (p % 5 = 4 → s * z = -1) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
      (p % 5 = 1 → (p : O) ^ 2 ∣ F ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ (z * F) ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O))) : ∀ p : ℕ, p.Prime → 5 < p → (p % 5 = 1 ∨ p % 5 = 4) →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z) →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((4 * x0 ^ 2 - 2 * p : ℤ) : A) * σ (1 + y * x) := by
  intro p hp h5 hmod x0 y0 hxy A _ k t x y σ hk ht hx hy hpp hinj hσ
  haveI := Fact.mk hp
  have h15 := b12u_mod15 p hp h5 hmod x0 y0 hxy
  have hj := OMA.R_oeis_a329478_R1_H2_R1.jac p hp h5 x0 y0 hxy
  obtain ⟨th, hth0, hth1, hrel, hA⟩ := h1 p hp h5 hj h15
  have hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0 := by
    intro B _ k t x y σ hk ht hx hy hpp hσ
    exact (hA B k t x y σ hk ht hx hy hpp hσ).1
  refine (hA A k t x y σ hk ht hx hy hpp hσ).2 _ (fun h => ?_) (fun h => ?_)
  · have := b12u_sqA p h5 h15 x0 y0 hxy h2 h3 th hth0 hth1 hrel hPA 0 (Or.inl ⟨h, rfl⟩) A k t x hk ht hx hpp
    rwa [pow_zero, one_mul] at this
  · have := b12u_sqA p h5 h15 x0 y0 hxy h2 h3 th hth0 hth1 hrel hPA 1 (Or.inr ⟨h, rfl⟩) A k t x hk ht hx hpp
    rwa [pow_one] at this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329478_R1_H2_R1.H2 :=
  fun h1 h2 h3 => b12u_glue h1 h2 h3

end OMA.R_oeis_a329478_R1_H2_R1_H2_R1

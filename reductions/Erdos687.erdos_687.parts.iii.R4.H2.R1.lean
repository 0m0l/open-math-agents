import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4

-- Reduction Erdos687.erdos_687.parts.iii.R4.H2.R1 of Erdos Problem 687 part iii (core H2)
-- Credit: @mucoucah

/-!
Proves unconditional coprimality and window-witness theorems for:
1. Kanold split-primorial linear combinations `a * u + d * (primorial x / u)` and
   `a * u - d * (primorial x / u)` for arbitrary `u ∣ primorial x`, `a.Coprime (primorial x / u)`,
   and `d.Coprime u` (strictly generalizing single reduced-denominator steps `d = 1`),
2. `x`-rough integers (all prime factors `> x`), including all prime powers `p ^ k` (`x < p`,
   `1 ≤ k`) and all semiprimes `p * q` (`x < p`, `x < q`) landing in `[b + 1, b + L]`,
then splits the remaining Jacobsthal exponent range into:
- `H1`: quadratic and superquadratic regime `1 ≤ ε` (proved by Iwaniec 1978),
- `H2`: subquadratic open core `0 < ε < 1`.
-/

open Filter Erdos687
open scoped Asymptotics

namespace OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1

private lemma dvd_of_dvd_left_of_dvd_add {g m n : ℕ} (hm : g ∣ m) (hmn : g ∣ m + n) :
    g ∣ n := by
  rcases hm with ⟨q₁, h1⟩
  rcases hmn with ⟨q₂, h2⟩
  refine ⟨q₂ - q₁, ?_⟩
  rw [Nat.mul_sub, ← h2, ← h1]
  omega

private lemma coprime_split_primorial_add {x u a d : ℕ} (hu : u ∣ primorial x)
    (ha : a.Coprime (primorial x / u)) (hd : d.Coprime u) :
    (a * u + d * (primorial x / u)).Coprime (primorial x) := by
  let v := primorial x / u
  have hmul : v * u = primorial x := Nat.div_mul_cancel hu
  have huv : v.Coprime u := Nat.coprime_of_squarefree_mul (hmul ▸ squarefree_primorial x)
  have hu_sum : u.Coprime (a * u + d * v) := by
    rw [Nat.coprime_add_iff_right (dvd_mul_left u a)]
    exact Nat.coprime_mul_iff_right.mpr ⟨hd.symm, huv.symm⟩
  have hv_sum : v.Coprime (a * u + d * v) := by
    rw [add_comm, Nat.coprime_add_iff_right (dvd_mul_left v d)]
    exact Nat.coprime_mul_iff_right.mpr ⟨ha.symm, huv⟩
  have hprod : (v * u).Coprime (a * u + d * v) :=
    Nat.coprime_mul_iff_left.mpr ⟨hv_sum, hu_sum⟩
  rw [hmul] at hprod
  exact hprod.symm

private lemma coprime_split_primorial_sub {x u a d : ℕ} (hu : u ∣ primorial x)
    (ha : a.Coprime (primorial x / u)) (hd : d.Coprime u)
    (hle : d * (primorial x / u) ≤ a * u) :
    (a * u - d * (primorial x / u)).Coprime (primorial x) := by
  let v := primorial x / u
  let w := a * u - d * v
  have hmul : v * u = primorial x := Nat.div_mul_cancel hu
  have huv : v.Coprime u := Nat.coprime_of_squarefree_mul (hmul ▸ squarefree_primorial x)
  have hw_eq : w + d * v = a * u := Nat.sub_add_cancel hle
  have hu_dv : u.Coprime (d * v) := Nat.coprime_mul_iff_right.mpr ⟨hd.symm, huv.symm⟩
  have hv_au : v.Coprime (a * u) := Nat.coprime_mul_iff_right.mpr ⟨ha.symm, huv⟩
  have hu_w : u.Coprime w := by
    apply Nat.eq_one_of_dvd_one
    have h1 : u.gcd (d * v) = 1 := hu_dv
    rw [← h1]
    refine Nat.dvd_gcd (Nat.gcd_dvd_left u w) ?_
    have hdvd_sum : u.gcd w ∣ w + d * v := by
      rw [hw_eq]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left u w) a
    exact dvd_of_dvd_left_of_dvd_add (Nat.gcd_dvd_right u w) hdvd_sum
  have hv_w : v.Coprime w := by
    apply Nat.eq_one_of_dvd_one
    have h1 : v.gcd (a * u) = 1 := hv_au
    rw [← h1]
    refine Nat.dvd_gcd (Nat.gcd_dvd_left v w) ?_
    rw [← hw_eq]
    exact dvd_add (Nat.gcd_dvd_right v w) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left v w) d)
  have hprod : (v * u).Coprime w := Nat.coprime_mul_iff_left.mpr ⟨hv_w, hu_w⟩
  rw [hmul] at hprod
  exact hprod.symm

private lemma coprime_of_rough_witness {x n : ℕ}
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → x < p) :
    n.Coprime (primorial x) := by
  by_contra hnc
  obtain ⟨p, hp, hpn, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact (not_le.mpr (hrough p hp hpn)) (hp.dvd_primorial_iff.mp hpx)

private lemma coprime_prime_pow_of_lt {x p k : ℕ} (hp : p.Prime) (hxp : x < p) :
    (p ^ k).Coprime (primorial x) := by
  apply coprime_of_rough_witness
  intro q hq hqp
  have hqdvd : q ∣ p := hq.dvd_of_dvd_pow hqp
  rcases hp.eq_one_or_self_of_dvd q hqdvd with rfl | rfl
  · exact False.elim (hq.ne_one rfl)
  · exact hxp

private lemma coprime_semiprime_of_lt {x p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hxp : x < p) (hxq : x < q) :
    (p * q).Coprime (primorial x) := by
  apply coprime_of_rough_witness
  intro r hr hrpq
  rcases hr.dvd_mul.mp hrpq with hrp | hrq
  · rcases hp.eq_one_or_self_of_dvd r hrp with rfl | rfl
    · exact False.elim (hr.ne_one rfl)
    · exact hxp
  · rcases hq.eq_one_or_self_of_dvd r hrq with rfl | rfl
    · exact False.elim (hr.ne_one rfl)
    · exact hxq

private lemma close_block_or_apply {x b L : ℕ}
    (hcore :
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k → b < p ^ k → b + L < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q → b < p * q → b + L < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) → b + L < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + L < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 L, (b + m).Coprime (primorial x)) :
    ∃ m ∈ Finset.Icc 1 L, (b + m).Coprime (primorial x) := by
  by_cases hpow : ∃ p k : ℕ, p.Prime ∧ x < p ∧ 1 ≤ k ∧ b < p ^ k ∧ p ^ k ≤ b + L
  · obtain ⟨p, k, hp, hxp, _, hlo, hhi⟩ := hpow
    refine ⟨p ^ k - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show b + (p ^ k - b) = p ^ k by omega]
    exact coprime_prime_pow_of_lt hp hxp
  by_cases hsemi : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ x < q ∧ b < p * q ∧ p * q ≤ b + L
  · obtain ⟨p, q, hp, hq, hxp, hxq, hlo, hhi⟩ := hsemi
    refine ⟨p * q - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show b + (p * q - b) = p * q by omega]
    exact coprime_semiprime_of_lt hp hq hxp hxq
  by_cases hsplit : ∃ u a d : ℕ, u ∣ primorial x ∧ primorial x / u ≤ x ^ 2 ∧
      a * u ≤ primorial x ∧ 1 ≤ d ∧ d ≤ x ∧ a.Coprime (primorial x / u) ∧ d.Coprime u ∧
      ((b < a * u + d * (primorial x / u) ∧ a * u + d * (primorial x / u) ≤ b + L) ∨
        (d * (primorial x / u) ≤ a * u ∧ b < a * u - d * (primorial x / u) ∧
          a * u - d * (primorial x / u) ≤ b + L))
  · obtain ⟨u, a, d, hu, _, _, _, _, ha, hd, hwin⟩ := hsplit
    rcases hwin with ⟨hlo, hhi⟩ | ⟨hle, hlo, hhi⟩
    · refine ⟨a * u + d * (primorial x / u) - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show b + (a * u + d * (primorial x / u) - b) = a * u + d * (primorial x / u) by omega]
      exact coprime_split_primorial_add hu ha hd
    · refine ⟨a * u - d * (primorial x / u) - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show b + (a * u - d * (primorial x / u) - b) = a * u - d * (primorial x / u) by omega]
      exact coprime_split_primorial_sub hu ha hd hle
  refine hcore ?_ ?_ ?_
  · intro p k hp hxp hk hlo
    exact lt_of_not_ge fun hhi => hpow ⟨p, k, hp, hxp, hk, hlo, hhi⟩
  · intro p q hp hq hxp hxq hlo
    exact lt_of_not_ge fun hhi => hsemi ⟨p, q, hp, hq, hxp, hxq, hlo, hhi⟩
  · intro u a d hu hv hau hd1 hdx ha hd
    refine ⟨fun hlo => lt_of_not_ge fun hhi =>
      hsplit ⟨u, a, d, hu, hv, hau, hd1, hdx, ha, hd, Or.inl ⟨hlo, hhi⟩⟩, ?_⟩
    exact fun hle hlo => lt_of_not_ge fun hhi =>
      hsplit ⟨u, a, d, hu, hv, hau, hd1, hdx, ha, hd, Or.inr ⟨hle, hlo, hhi⟩⟩

/-- Quadratic and superquadratic Jacobsthal exponent regime 1 <= epsilon (proved by Iwaniec 1978)
for blocks avoiding prime powers, semiprimes, and medium-denominator Kanold split-primorial
combinations. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 ≤ ε → ∀ᶠ x : ℕ in atTop,
    ∀ b : ℕ, ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ 3 < b ^ 2 →
      2 * b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < primorial x → b.Coprime (primorial x) →
      (∀ c ≤ primorial x, b ≤ c + ⌈(x : ℝ) ^ (1 + ε)⌉₊ →
        c ≤ b + 2 * ⌈(x : ℝ) ^ (1 + ε)⌉₊ + 1 →
        ⌈(x : ℝ) ^ (1 + ε)⌉₊ < 4 * (primorial x / (primorial x).gcd c) * x) →
      (∀ c ≤ primorial x,
        (b < c + primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c + primorial x / (primorial x).gcd c) ∧
        (b < c - primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c - primorial x / (primorial x).gcd c)) →
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k →
        b < p ^ k → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q →
        b < p * q → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊, (b + m).Coprime (primorial x)

/-- Subquadratic Jacobsthal exponent core 0 < epsilon < 1 for blocks avoiding prime powers,
semiprimes, and medium-denominator Kanold split-primorial combinations. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ x : ℕ in atTop,
    ∀ b : ℕ, ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ 3 < b ^ 2 →
      2 * b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < primorial x → b.Coprime (primorial x) →
      (∀ c ≤ primorial x, b ≤ c + ⌈(x : ℝ) ^ (1 + ε)⌉₊ →
        c ≤ b + 2 * ⌈(x : ℝ) ^ (1 + ε)⌉₊ + 1 →
        ⌈(x : ℝ) ^ (1 + ε)⌉₊ < 4 * (primorial x / (primorial x).gcd c) * x) →
      (∀ c ≤ primorial x,
        (b < c + primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c + primorial x / (primorial x).gcd c) ∧
        (b < c - primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c - primorial x / (primorial x).gcd c)) →
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k →
        b < p ^ k → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q →
        b < p * q → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊, (b + m).Coprime (primorial x)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R4.H2 := by
  intro h1 h2 ε hε
  by_cases hε1 : (1 : ℝ) ≤ ε
  · filter_upwards [h1 ε hε1] with x hx b hbig hhalf hcop hcent hstep
    exact close_block_or_apply (hx b hbig hhalf hcop hcent hstep)
  · push Not at hε1
    filter_upwards [h2 ε hε hε1] with x hx b hbig hhalf hcop hcent hstep
    exact close_block_or_apply (hx b hbig hhalf hcop hcent hstep)

end OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1

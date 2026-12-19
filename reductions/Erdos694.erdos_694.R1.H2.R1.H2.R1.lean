import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1

-- Reduction Erdos694.erdos_694.R1.H2.R1.H2.R1 of step Erdos694.erdos_694.R1.H2.R1.H2
-- Credit: @ennui2342

/-! The sieve theorem of Matomäki–Merikoski–Teräväinen (arXiv:2401.17570, Theorem 1.4 and its
application in Section 11) for the class `1 mod q`, split into its sieve-theoretic core and the
rest, which is proved here.

* `H1` (their Lemmas 4.1 and 8.1 for `aₙ = 1_{n ≡ 1 (q)}`, followed by the first reduction of
  Section 10): the reciprocal mass of primes `≡ 1 (mod q)` in `(x^{1/2}, x]`, `x = q^B`, is at
  least the mass of products `p₁p₂p₃ ≡ 1` of primes from `(x^{1/6}, x^{1/3}]` with `p₂` the
  strict minimum, minus `(2/φ(q)) (J_B + ε)`. Here `J_B = log 2 · log(1/(1-4/B)) / (1-2/B)` bounds
  their integral `∫_{1/2}^1 ∫_{θ/2}^{1/2} 2/((θ-β)β) dβ dρ/ρ` (`θ = 1 - 1/(ρB)`), because the inner
  integral is `(1/θ) log(1/(2θ-1))`, decreasing in `θ ≥ 1 - 2/B`. Its proof needs the linear sieve
  at `s = 2` (`f(2) = 0`, `F(2) = e^γ`) for the density `1_{p ∤ q}/p`.
* `H2` sharp Brun–Titchmarsh and `H3` Mertens: verbatim the steps `H1` and `H4` of
  `Erdos694.erdos_694.R1.H2.R1`.
* `H4` their Proposition 9.1 (triple convolutions in a finite abelian group) in the range where the
  quadratic characters dominate.

`main` is their Section 10: symmetrise the triple sum, regroup it by residue classes, apply `H4`
to the normalised class masses, and check the numbers (`0.0741 > 0.0682` at `B = 250`). -/

open scoped Classical

namespace OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1

open Finset

/-- The sieve lower bound (MMT Lemmas 4.1, 8.1 and the start of Section 10) for `n ≡ 1 (mod q)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 250 ≤ B → B ≤ 1000 → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0)
      - 2 / (Nat.totient q : ℝ) * (Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) + ε) ≤
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 2) < p ∧ q ∣ p - 1), (1 / p : ℝ)

/-- Sharp Brun–Titchmarsh for the reciprocal-prime mass of a reduced class. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u v : ℝ, 1 < u → u < v → ∃ q₀ : ℕ, ∀ q b : ℕ, q₀ ≤ q → b.Coprime q →
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p ≡ b [MOD q]),
      (1 / p : ℝ)) ≤ 2 / (Nat.totient q : ℝ) * (Real.log ((v - 1) / (u - 1)) + ε)

/-- Mertens' second theorem with an error term `O(1 / log x)`. -/
def H3 : Prop :=
  ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x

/-- Triple convolutions in a finite abelian group (MMT Proposition 9.1, quadratic range). -/
def H4 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (g : G → ℝ) (δ η : ℝ),
    (∀ b, 0 ≤ g b) → (∀ b, g b ≤ 1) → ∑ b, g b = δ * Fintype.card G → 2546 / 7200 ≤ δ - η →
    (∀ H : Subgroup G, H.index = 2 → η / 2 * Fintype.card G ≤ ∑ b, if b ∈ H then g b else 0) →
    (Fintype.card G : ℝ) ^ 2 * (δ ^ 3 - (δ - η) * (δ - δ ^ 2)) ≤
      ∑ b₁, ∑ b₂, g b₁ * g b₂ * g (b₁ * b₂)⁻¹

/-! ### Symmetrisation of the triple sum -/

lemma sum3_rotate (P : Finset ℕ) (H : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, H b c a) = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, H a b c := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

lemma sym_le (P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) (hF0 : ∀ a b c, 0 ≤ F a b c)
    (hcyc : ∀ a b c, F a b c = F b c a) :
    (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a ≠ b ∧ b ≠ c ∧ a ≠ c then F a b c else 0) ≤
      3 * ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if b < a ∧ b < c then F a b c else 0 := by
  have hpt : ∀ a b c : ℕ, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then F a b c else 0) ≤
      (if b < a ∧ b < c then F a b c else 0) + (if c < b ∧ c < a then F a b c else 0) +
        (if a < c ∧ a < b then F a b c else 0) := by
    intro a b c
    have h0 := hF0 a b c
    by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · rw [if_pos hd]
      obtain ⟨h1, h2, h3⟩ := hd
      rcases lt_or_gt_of_ne h1 with hab | hab <;> rcases lt_or_gt_of_ne h2 with hbc | hbc <;>
        rcases lt_or_gt_of_ne h3 with hac | hac <;>
        simp only [hab, hbc, hac, and_self, if_true, if_false, not_lt.mpr, true_and, and_true] <;>
        split_ifs <;> first | linarith | omega
    · rw [if_neg hd]
      have := fun (c' : Prop) [Decidable c'] => (show (0:ℝ) ≤ if c' then F a b c else 0 by
        split_ifs <;> linarith)
      linarith [this (b < a ∧ b < c), this (c < b ∧ c < a), this (a < c ∧ a < b)]
  -- the second and third sums are rotations of the first
  set K : ℕ → ℕ → ℕ → ℝ := fun a b c => if b < a ∧ b < c then F a b c else 0 with hK
  have h2 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if c < b ∧ c < a then F a b c else 0) =
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K a b c := by
    calc _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K b c a :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
            simp only [hK]; rw [hcyc a b c]
      _ = _ := sum3_rotate P K
  have h3 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a < c ∧ a < b then F a b c else 0) =
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K a b c := by
    calc _ = ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K c a b :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
            simp only [hK]; rw [hcyc c a b, hcyc a b c]
      _ = _ := (sum3_rotate P (fun a b c => K c a b)).symm
  calc _ ≤ ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ((if b < a ∧ b < c then F a b c else 0) +
          (if c < b ∧ c < a then F a b c else 0) + (if a < c ∧ a < b then F a b c else 0)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => hpt a b c
    _ = _ := by simp only [sum_add_distrib]; rw [h2, h3]; simp only [hK]; ring

lemma nondistinct_le (P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) (hF0 : ∀ a b c, 0 ≤ F a b c)
    (hF1 : ∀ a b c, F a b c ≤ 1 / ((a : ℝ) * b * c)) :
    (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a ≠ b ∧ b ≠ c ∧ a ≠ c then 0 else F a b c) ≤
      3 * ((∑ a ∈ P, 1 / (a : ℝ) ^ 2) * ∑ c ∈ P, 1 / (c : ℝ)) := by
  have hpt : ∀ a b c : ℕ, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then 0 else F a b c) ≤
      (if a = b then 1 / ((a : ℝ) * b * c) else 0) + (if b = c then 1 / ((a : ℝ) * b * c) else 0) +
        (if a = c then 1 / ((a : ℝ) * b * c) else 0) := by
    intro a b c
    have h1 := hF1 a b c
    have h0 : 0 ≤ 1 / ((a : ℝ) * b * c) := le_trans (hF0 a b c) h1
    by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · rw [if_pos hd]; split_ifs <;> linarith
    · rw [if_neg hd]
      push Not at hd
      by_cases hab : a = b
      · rw [if_pos hab]; split_ifs <;> linarith
      · rw [if_neg hab]
        by_cases hbc : b = c
        · rw [if_pos hbc]; split_ifs <;> linarith
        · rw [if_neg hbc, if_pos (hd hab hbc)]; linarith
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => hpt a b c).trans ?_
  simp only [sum_add_distrib]
  have e1 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a = b then 1 / ((a : ℝ) * b * c) else 0) =
      (∑ a ∈ P, 1 / (a : ℝ) ^ 2) * ∑ c ∈ P, 1 / (c : ℝ) := by
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq P a (fun b => 1 / ((a : ℝ) * b * c)), if_pos ha]
    field_simp
  have e2 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if b = c then 1 / ((a : ℝ) * b * c) else 0) =
      (∑ a ∈ P, 1 / (a : ℝ) ^ 2) * ∑ c ∈ P, 1 / (c : ℝ) := by
    rw [sum_mul, sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq P b (fun c => 1 / ((a : ℝ) * b * c)), if_pos hb]
    field_simp
  have e3 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a = c then 1 / ((a : ℝ) * b * c) else 0) =
      (∑ a ∈ P, 1 / (a : ℝ) ^ 2) * ∑ c ∈ P, 1 / (c : ℝ) := by
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_ite_eq P a (fun c => 1 / ((a : ℝ) * b * c)), if_pos ha]
    field_simp
  rw [e1, e2, e3]; linarith

/-! ### Regrouping by residue classes -/

section Classes

variable (q : ℕ) [NeZero q]

lemma modEq_one_iff (n : ℕ) (hn : 1 ≤ n) : q ∣ n - 1 ↔ ((n : ℕ) : ZMod q) = 1 := by
  rw [← Nat.modEq_iff_dvd' hn, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]

/-- Summing a function of the class of a coprime `p` over all units picks out its class. -/
lemma sum_units_ite (p : ℕ) (hp : p.Coprime q) (f : (ZMod q)ˣ → ℝ) :
    (∑ b : (ZMod q)ˣ, if (p : ZMod q) = (b : ZMod q) then f b else 0) =
      f (ZMod.unitOfCoprime p hp) := by
  rw [sum_eq_single (ZMod.unitOfCoprime p hp)]
  · rw [if_pos (ZMod.coe_unitOfCoprime p hp).symm]
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; rw [← h, ZMod.coe_unitOfCoprime]
  · intro h; exact absurd (mem_univ _) h

lemma sum_units_mul (p : ℕ) (hp : p.Coprime q) (X : (ZMod q)ˣ → ℝ) :
    (∑ β : (ZMod q)ˣ, (if (p : ZMod q) = (β : ZMod q) then 1 / (p : ℝ) else 0) * X β) =
      1 / (p : ℝ) * X (ZMod.unitOfCoprime p hp) := by
  rw [← sum_units_ite q p hp (fun β => 1 / (p : ℝ) * X β)]
  refine sum_congr rfl fun β _ => ?_
  split_ifs <;> simp

lemma eq_inv_iff (w : (ZMod q)ˣ) (c : ZMod q) : c = ((w⁻¹ : (ZMod q)ˣ) : ZMod q) ↔ (w : ZMod q) * c = 1 := by
  constructor
  · intro h; rw [h, Units.mul_inv]
  · intro h
    have := congrArg (fun t => ((w⁻¹ : (ZMod q)ˣ) : ZMod q) * t) h
    simp only [mul_one, ← mul_assoc, Units.inv_mul, one_mul] at this
    exact this

lemma triple_regroup (P : Finset ℕ) (hP : ∀ p ∈ P, p.Coprime q) (hpos : ∀ p ∈ P, 1 ≤ p) :
    (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if q ∣ a * b * c - 1 then 1 / ((a * b * c : ℕ) : ℝ) else 0) =
      ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ,
        (∑ p ∈ P, if (p : ZMod q) = (b₁ : ZMod q) then 1 / (p : ℝ) else 0) *
        (∑ p ∈ P, if (p : ZMod q) = (b₂ : ZMod q) then 1 / (p : ℝ) else 0) *
        (∑ p ∈ P, if (p : ZMod q) = (((b₁ * b₂)⁻¹ : (ZMod q)ˣ) : ZMod q) then 1 / (p : ℝ) else 0) := by
  set I : ℕ → (ZMod q)ˣ → ℝ := fun p β => if (p : ZMod q) = (β : ZMod q) then 1 / (p : ℝ) else 0
    with hI
  have hexp : ∀ b₁ b₂ : (ZMod q)ˣ,
      (∑ p ∈ P, I p b₁) * (∑ p ∈ P, I p b₂) * (∑ p ∈ P, I p (b₁ * b₂)⁻¹) =
        ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ := by
    intro b₁ b₂
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
  change _ = ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ,
    (∑ p ∈ P, I p b₁) * (∑ p ∈ P, I p b₂) * (∑ p ∈ P, I p (b₁ * b₂)⁻¹)
  simp_rw [hexp]
  -- move the unit sums inside
  have hsw : (∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P,
      I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹) =
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ,
        I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ := by
    calc _ = ∑ b₁ : (ZMod q)ˣ, ∑ a ∈ P, ∑ b₂ : (ZMod q)ˣ, ∑ b ∈ P, ∑ c ∈ P,
          I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ := sum_congr rfl fun b₁ _ => sum_comm
      _ = ∑ a ∈ P, ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ, ∑ b ∈ P, ∑ c ∈ P,
          I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ := sum_comm
      _ = ∑ a ∈ P, ∑ b₁ : (ZMod q)ˣ, ∑ b ∈ P, ∑ b₂ : (ZMod q)ˣ, ∑ c ∈ P,
          I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ :=
            sum_congr rfl fun a _ => sum_congr rfl fun b₁ _ => sum_comm
      _ = ∑ a ∈ P, ∑ b ∈ P, ∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ, ∑ c ∈ P,
          I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ := sum_congr rfl fun a _ => sum_comm
      _ = ∑ a ∈ P, ∑ b ∈ P, ∑ b₁ : (ZMod q)ˣ, ∑ c ∈ P, ∑ b₂ : (ZMod q)ˣ,
          I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹ :=
            sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun b₁ _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
  rw [hsw]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
  -- evaluate the unit sums
  have hstep : ∀ b₁ : (ZMod q)ˣ, (∑ b₂ : (ZMod q)ˣ, I a b₁ * I b b₂ * I c (b₁ * b₂)⁻¹) =
      I a b₁ * (1 / (b : ℝ) * I c (b₁ * ZMod.unitOfCoprime b (hP b hb))⁻¹) := by
    intro b₁
    simp_rw [mul_assoc]
    rw [← mul_sum, sum_units_mul q b (hP b hb) (fun b₂ => I c (b₁ * b₂)⁻¹)]
  simp_rw [hstep]
  rw [sum_units_mul q a (hP a ha) (fun b₁ => 1 / (b : ℝ) *
    I c (b₁ * ZMod.unitOfCoprime b (hP b hb))⁻¹)]
  -- `c` lies in the inverse class iff `q ∣ abc - 1`
  have ha1 : 1 ≤ a * b * c := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (hpos a ha) (hpos b hb)) (hpos c hc)
    simpa using this
  have hiff : (c : ZMod q) = (((ZMod.unitOfCoprime a (hP a ha) *
      ZMod.unitOfCoprime b (hP b hb))⁻¹ : (ZMod q)ˣ) : ZMod q) ↔ q ∣ a * b * c - 1 := by
    rw [modEq_one_iff q _ ha1, eq_inv_iff, Units.val_mul, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime]
    push_cast; rfl
  simp only [hI]
  by_cases h : q ∣ a * b * c - 1
  · rw [if_pos (hiff.mpr h), if_pos h]; push_cast; field_simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring

end Classes

/-! ### Numerical facts -/

lemma Lam_le (B : ℝ) (hB : 250 ≤ B) :
    Real.log ((B / 3 - 1) / (B / 6 - 1)) ≤ Real.log 2 + 3 / 244 := by
  have hB6 : B - 6 ≠ 0 := by intro h; linarith
  have hB6' : B / 6 - 1 ≠ 0 := by intro h; linarith
  have e : (B / 3 - 1) / (B / 6 - 1) = 2 * ((B - 3) / (B - 6)) := by
    rw [div_eq_iff hB6']
    have : (B - 3) / (B - 6) * (B - 6) = B - 3 := div_mul_cancel₀ _ hB6
    nlinarith [this]
  have hpos : 0 < (B - 3) / (B - 6) := div_pos (by linarith) (by linarith)
  rw [e, Real.log_mul (by norm_num) hpos.ne']
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 : (B - 3) / (B - 6) - 1 ≤ 3 / 244 := by
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

lemma Lam_pos (B : ℝ) (hB : 250 ≤ B) : 0 < Real.log ((B / 3 - 1) / (B / 6 - 1)) := by
  apply Real.log_pos; rw [one_lt_div (by linarith)]; linarith

lemma J_le (B : ℝ) (hB : 250 ≤ B) :
    Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) ≤ 11363 / 1000000 := by
  have hy : 4 / B ≤ 4 / 250 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hy0 : 0 < 4 / B := by positivity
  have hz : 2 / B ≤ 2 / 250 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have h1 : Real.log (1 / (1 - 4 / B)) ≤ (4 / B) / (1 - 4 / B) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - 4 / B) by
      apply div_pos one_pos; linarith)
    have hne : 1 - 4 / B ≠ 0 := by intro h; linarith
    have e : 1 / (1 - 4 / B) - 1 = (4 / B) / (1 - 4 / B) := by
      rw [div_sub_one hne]; ring
    linarith
  have h2 : (4 / B) / (1 - 4 / B) ≤ (4 / 250) / (1 - 4 / 250) :=
    div_le_div₀ (by norm_num) hy (by norm_num) (by linarith)
  have hl0 : 0 ≤ Real.log (1 / (1 - 4 / B)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
  have hL := Real.log_two_lt_d9
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (by linarith)]
  have h3 : Real.log 2 * Real.log (1 / (1 - 4 / B)) ≤ 0.6931471808 * ((4 / 250) / (1 - 4 / 250)) :=
    mul_le_mul (by linarith) (h1.trans h2) hl0 (by norm_num)
  nlinarith

lemma qpow_big (q : ℕ) (B : ℝ) (hq : (3 : ℝ) ≤ q) (hB : 250 ≤ B) :
    (q : ℝ) * 1000000 ≤ (q : ℝ) ^ (B / 6) := by
  have h1 : (q : ℝ) ^ ((41 : ℕ) : ℝ) ≤ (q : ℝ) ^ (B / 6) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [Real.rpow_natCast] at h1
  have h3 : (1000000 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq 40)
  have h2 : (q : ℝ) ^ (41 : ℕ) = q * q ^ (40 : ℕ) := by ring
  nlinarith

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos694_erdos_694_R1_H2_R1.H2 := by
  intro hA hBT hM hF B hB1 hB2
  obtain ⟨qA, hqA⟩ := hA (1 / 10000) (by norm_num) B hB1 hB2
  obtain ⟨qT, hqT⟩ := hBT (1 / 10000) (by norm_num) (B / 6) (B / 3) (by linarith) (by linarith)
  obtain ⟨qM, hqM⟩ := OMA.R_Erdos694_erdos_694_R1_H2_R1.win_mertens hM (1 / 10000) (by norm_num)
  refine ⟨qA + qT + qM + 3, fun q hq hA4 => ?_⟩
  by_contra hno
  have hq3 : 3 ≤ q := by omega
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  set P := (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
    (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q) with hPdef
  have hPc : ∀ p ∈ P, p.Coprime q := fun p hp => (mem_filter.mp hp).2.2.2
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (mem_filter.mp hp).2.1.one_lt.le
  have hPlow : ∀ p ∈ P, (q : ℝ) ^ (B / 6) < p := fun p hp => (mem_filter.mp hp).2.2.1
  -- (1) no prime `≡ 1` below `q^B`, so the left side of `H1` vanishes
  have hLHS : (∑ p ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 2) < p ∧ q ∣ p - 1), (1 / p : ℝ)) = 0 := by
    apply sum_eq_zero
    intro p hp
    exfalso; apply hno
    simp only [mem_filter, mem_Iic] at hp
    exact ⟨p, hp.2.1, hp.2.2.2, (Nat.le_floor_iff (by positivity)).mp hp.1⟩
  have hAq := hqA q (by omega)
  rw [hLHS] at hAq
  -- (2) the triple sum `T`, symmetrised
  set F : ℕ → ℕ → ℕ → ℝ := fun a b c =>
    if q ∣ a * b * c - 1 then 1 / ((a * b * c : ℕ) : ℝ) else 0 with hFdef
  have hF0 : ∀ a b c, 0 ≤ F a b c := fun a b c => by
    simp only [hFdef]; split_ifs <;> positivity
  have hF1 : ∀ a b c, F a b c ≤ 1 / ((a : ℝ) * b * c) := fun a b c => by
    simp only [hFdef]; split_ifs
    · push_cast; rfl
    · positivity
  have hcyc : ∀ a b c, F a b c = F b c a := fun a b c => by
    simp only [hFdef]; rw [show b * c * a = a * b * c by ring]
  have hT : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P,
      if b < a ∧ b < c ∧ q ∣ a * b * c - 1 then (1 / ((a * b * c : ℕ) : ℝ)) else 0) =
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if b < a ∧ b < c then F a b c else 0 := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp only [hFdef]
    by_cases h1 : b < a ∧ b < c
    · rw [if_pos h1]; by_cases h2 : q ∣ a * b * c - 1
      · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h2]
      · rw [if_neg (by tauto), if_neg h2]
    · rw [if_neg (by tauto), if_neg h1]
  rw [hT] at hAq
  have hsym := sym_le P F hF0 hcyc
  have hnd := nondistinct_le P F hF0 hF1
  have hsplit : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F a b c) =
      (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a ≠ b ∧ b ≠ c ∧ a ≠ c then F a b c else 0) +
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if a ≠ b ∧ b ≠ c ∧ a ≠ c then 0 else F a b c := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  -- (3) regroup by residue classes
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have hreg := triple_regroup q P hPc hP1
  change (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F a b c) = _ at hreg
  -- (4) class masses
  set W : (ZMod q)ˣ → ℝ := fun b => ∑ p ∈ P, if (p : ZMod q) = (b : ZMod q) then 1 / (p : ℝ) else 0
    with hWdef
  set S1 := ∑ p ∈ P, (1 / (p : ℝ)) with hS1def
  have hW0 : ∀ b, 0 ≤ W b := fun b => sum_nonneg fun p _ => by split_ifs <;> positivity
  have hWsum : ∑ b, W b = S1 := by
    simp only [hWdef]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    exact sum_units_ite q p (hPc p hp) (fun _ => 1 / (p : ℝ))
  have hWle : ∀ b : (ZMod q)ˣ, W b ≤ 2 / (Nat.totient q : ℝ) *
      (Real.log ((B / 3 - 1) / (B / 6 - 1)) + 1 / 10000) := by
    intro b
    refine le_trans (le_of_eq ?_) (hqT q ((b : ZMod q).val) (by omega) (ZMod.val_coe_unit_coprime b))
    simp only [hWdef, hPdef]
    rw [← sum_filter, filter_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Iic]
    have hmod : p ≡ (b : ZMod q).val [MOD q] ↔ (p : ZMod q) = (b : ZMod q) := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [hmod]
    constructor
    · rintro ⟨h1, ⟨h2, h3, -⟩, h5⟩; exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h5⟩
      refine ⟨h1, ⟨h2, h3, ?_⟩, h5⟩
      have : IsUnit (p : ZMod q) := by rw [h5]; exact b.isUnit
      exact (ZMod.isUnit_iff_coprime p q).mp this
  have hWH : ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
      (249 / 2000 : ℝ) * S1 ≤ ∑ b, if b ∈ H then W b else 0 := by
    intro H hH
    have e1 : (∑ b, if b ∈ H then W b else 0) =
        ∑ p ∈ P, if (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p) then 1 / (p : ℝ) else 0 := by
      have hin : ∀ b : (ZMod q)ˣ, (if b ∈ H then W b else 0) =
          ∑ p ∈ P, if (p : ZMod q) = (b : ZMod q) then (if b ∈ H then 1 / (p : ℝ) else 0) else 0 := by
        intro b
        simp only [hWdef]
        split_ifs with hb
        · refine sum_congr rfl fun p _ => ?_; split_ifs <;> rfl
        · symm; exact sum_eq_zero fun p _ => by split_ifs <;> rfl
      simp_rw [hin]
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_units_ite q p (hPc p hp) (fun b => if b ∈ H then 1 / (p : ℝ) else 0)]
      have hiff : ZMod.unitOfCoprime p (hPc p hp) ∈ H ↔
          ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p := by
        constructor
        · intro h; exact ⟨_, h, ZMod.coe_unitOfCoprime p (hPc p hp)⟩
        · rintro ⟨h, hh, he⟩
          have : h = ZMod.unitOfCoprime p (hPc p hp) := by
            ext; rw [he, ZMod.coe_unitOfCoprime]
          rw [← this]; exact hh
      by_cases h : ZMod.unitOfCoprime p (hPc p hp) ∈ H
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [e1]
    refine le_trans (hA4 H hH) (le_of_eq ?_)
    rw [hPdef, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hh : ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p
    · have hcop : p.Coprime q := by
        obtain ⟨u, -, hu⟩ := hh
        have : IsUnit (p : ZMod q) := by rw [← hu]; exact u.isUnit
        exact (ZMod.isUnit_iff_coprime p q).mp this
      simp only [hh, hcop, and_true, if_true]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · simp only [hh, and_false, if_false, ite_self]
  -- (5) Mertens for the total mass
  have hS1 := hqM q (by omega) (B / 6) (B / 3) (by linarith) (by linarith)
  rw [← hPdef, ← hS1def, show B / 3 / (B / 6) = 2 by field_simp; ring] at hS1
  have hsq : (∑ a ∈ P, 1 / (a : ℝ) ^ 2) ≤ S1 / (q : ℝ) ^ (B / 6) := by
    rw [hS1def, sum_div]
    refine sum_le_sum fun a ha => ?_
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (hP1 a ha)
    have hlow := hPlow a ha
    have hqB : 0 < (q : ℝ) ^ (B / 6) := by positivity
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  clear_value W S1 F P
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hSa := abs_le.mp hS1
  have hs0 : (69304 / 100000 : ℝ) ≤ S1 := by norm_num at hL1; linarith [hSa.1]
  have hs1 : S1 ≤ 1 := by norm_num at hL2; linarith [hSa.2]
  -- (6) the normalised class masses and the Fourier bound
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) = Nat.totient q := by
    rw [ZMod.card_units_eq_totient]
  have hΛ0 := Lam_pos B hB1
  have hΛ1 := Lam_le B hB1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * (Real.log ((B / 3 - 1) / (B / 6 - 1)) + 1 / 10000) :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 14111 / 10000 := by rw [hcdef]; norm_num at hL2; linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = c / (Nat.totient q : ℝ) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos hc0 hφ
  have hWκ : ∀ b, W b ≤ κ := fun b => by
    have := hWle b
    rw [hκdef, hcdef, div_eq_mul_inv, mul_comm]
    rw [div_eq_mul_inv] at this
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = S1 / c := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 249 / 1000 * δ := ⟨_, rfl⟩
  have hδlo : (4911 / 10000 : ℝ) ≤ δ := by
    rw [hδdef, le_div_iff₀ hc0]; nlinarith
  have hmean : ∑ b, W b / κ = δ * (Fintype.card (ZMod q)ˣ : ℝ) := by
    rw [← sum_div, hWsum, hcard, hκdef, hδdef]; field_simp
  have hHyp : ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
      η / 2 * (Fintype.card (ZMod q)ˣ : ℝ) ≤ ∑ b, if b ∈ H then W b / κ else 0 := by
    intro H hH
    have h1 := hWH H hH
    have e : (∑ b, if b ∈ H then W b / κ else 0) = (∑ b, if b ∈ H then W b else 0) / κ := by
      rw [sum_div]; refine sum_congr rfl fun b _ => ?_; split_ifs <;> simp
    rw [e, hcard, le_div_iff₀ hκ]
    have : η / 2 * (Nat.totient q : ℝ) * κ = 249 / 2000 * S1 := by
      rw [hηdef, hδdef, hκdef]; field_simp; ring
    linarith
  have hFour := hF (ZMod q)ˣ (fun b => W b / κ) δ η (fun b => div_nonneg (hW0 b) hκ.le)
    (fun b => (div_le_one hκ).mpr (hWκ b)) hmean (by rw [hηdef]; nlinarith) hHyp
  rw [hcard] at hFour
  -- the class triple sum is `U / κ³`
  have hU : (∑ b₁ : (ZMod q)ˣ, ∑ b₂ : (ZMod q)ˣ, W b₁ / κ * (W b₂ / κ) * (W (b₁ * b₂)⁻¹ / κ)) =
      (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F a b c) / κ ^ 3 := by
    rw [hreg, sum_div]; refine sum_congr rfl fun b₁ _ => ?_
    rw [sum_div]; refine sum_congr rfl fun b₂ _ => ?_
    simp only [hWdef]
    field_simp
  rw [hU] at hFour
  -- (7) upper bound for `U` and the numerical contradiction
  obtain ⟨Jv, hJv⟩ : ∃ J : ℝ, J = Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) := ⟨_, rfl⟩
  have hJ : Jv ≤ 11363 / 1000000 := hJv ▸ J_le B hB1
  rw [← hJv] at hAq
  have hqB41 := qpow_big q B hq3' hB1
  have hqBpos : (0 : ℝ) < (q : ℝ) ^ (B / 6) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Nat.totient q : ℝ) / (q : ℝ) ^ (B / 6) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 1000000 := by
    rw [ht, div_le_div_iff₀ hqBpos (by norm_num)]; nlinarith
  have hsq' : (∑ a ∈ P, 1 / (a : ℝ) ^ 2) * (Nat.totient q : ℝ) ≤ S1 * t := by
    have := mul_le_mul_of_nonneg_right hsq hφ.le
    rw [ht]; calc _ ≤ S1 / (q : ℝ) ^ (B / 6) * (Nat.totient q : ℝ) := this
      _ = _ := by ring
  -- `U ≤ 3T + 3 S1 Σ 1/a²` and `T ≤ 2/φ (J + ε)`
  have hUle : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F a b c) * (Nat.totient q : ℝ) ≤
      6 * (Jv + 1 / 10000) + 3 * S1 ^ 2 * t := by
    rw [hsplit]
    have hT2 : (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, if b < a ∧ b < c then F a b c else 0) *
        (Nat.totient q : ℝ) ≤ 2 * (Jv + 1 / 10000) := by
      have := mul_le_mul_of_nonneg_right (sub_nonpos.mp hAq) hφ.le
      calc _ ≤ 2 / (Nat.totient q : ℝ) * (Jv + 1 / 10000) * (Nat.totient q : ℝ) := this
        _ = _ := by field_simp
    have h3 := mul_le_mul_of_nonneg_right hsym hφ.le
    have h4 := mul_le_mul_of_nonneg_right hnd hφ.le
    have h5 : 3 * ((∑ a ∈ P, 1 / (a : ℝ) ^ 2) * S1) * (Nat.totient q : ℝ) ≤ 3 * S1 ^ 2 * t := by
      have := mul_le_mul_of_nonneg_left hsq' (by linarith : (0 : ℝ) ≤ 3 * S1)
      nlinarith
    nlinarith
  -- the Fourier lower bound in terms of `S1` and `c`
  have hLow : (1751 / 1000 * S1 ^ 3 - 751 / 1000 * c * S1 ^ 2) ≤
      (∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F a b c) * (Nat.totient q : ℝ) := by
    have h1 := (le_div_iff₀ (by positivity : 0 < κ ^ 3)).mp hFour
    have hkey : (Nat.totient q : ℝ) ^ 2 * (δ ^ 3 - (δ - η) * (δ - δ ^ 2)) * κ ^ 3 *
        (Nat.totient q : ℝ) = 1751 / 1000 * S1 ^ 3 - 751 / 1000 * c * S1 ^ 2 := by
      rw [hηdef, hδdef, hκdef]; field_simp; ring
    rw [← hkey]
    exact mul_le_mul_of_nonneg_right h1 hφ.le
  have hfin := hLow.trans hUle
  have hfac : (1537 / 10000 : ℝ) ≤ 1751 / 1000 * S1 - 751 / 1000 * c := by nlinarith
  have hS1sq : (4803 / 10000 : ℝ) ≤ S1 ^ 2 := by nlinarith
  have hprod : (4803 / 10000 : ℝ) * (1537 / 10000) ≤ S1 ^ 2 * (1751 / 1000 * S1 - 751 / 1000 * c) :=
    mul_le_mul hS1sq hfac (by norm_num) (by positivity)
  have htail : 3 * S1 ^ 2 * t ≤ 3 / 1000000 := by
    have : S1 ^ 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith


end OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1

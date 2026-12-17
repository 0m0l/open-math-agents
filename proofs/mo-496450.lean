import OMAStatements.S_mo_496450

open OMA.S_mo_496450

namespace MO496450

/-- 2-adic valuation ≥ r on ℚ: odd denominator and 2^r divides the numerator. -/
private def ValGe (r : ℕ) (q : ℚ) : Prop :=
  Odd q.den ∧ ((2 : ℤ) ^ r) ∣ q.num

private lemma valGe_iff (r : ℕ) (q : ℚ) :
    ValGe r q ↔ ∃ a b : ℤ, Odd b ∧ ((2 : ℤ) ^ r) ∣ a ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · rintro ⟨hden, hnum⟩
    refine ⟨q.num, (q.den : ℤ), ?_, hnum, (Rat.num_div_den q).symm⟩
    rcases hden with ⟨m, hm⟩
    exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  · rintro ⟨a, b, hb, ha, hq⟩
    have hb_ne_int : b ≠ 0 := by
      rintro rfl
      rcases hb with ⟨k, hk⟩
      omega
    have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne_int
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, hq]
      field_simp [hden_ne, hb_ne] at h1
      linarith
    have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_q
    have hb_nat_odd : Odd b.natAbs := by
      rcases hb with ⟨k, rfl⟩
      rw [Nat.odd_iff]
      omega
    have hden_dvd_b : q.den ∣ b.natAbs := by
      have h1 : q.den ∣ q.num.natAbs * b.natAbs := by
        have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
          have := congrArg Int.natAbs hcross
          simpa [Int.natAbs_mul] using this
        rw [hnat]
        exact dvd_mul_left q.den a.natAbs
      exact q.reduced.symm.dvd_of_dvd_mul_left h1
    have hden_odd : Odd q.den := by
      rcases hden_dvd_b with ⟨m, hm⟩
      by_contra he
      rw [Nat.not_odd_iff_even] at he
      rcases he with ⟨t, ht⟩
      have heven : b.natAbs % 2 = 0 := by
        rw [hm, ht, ← two_mul, mul_assoc]
        exact Nat.mul_mod_right 2 _
      rw [Nat.odd_iff] at hb_nat_odd
      omega
    have hnum_dvd : ((2 : ℤ) ^ r) ∣ q.num := by
      have hdvd_prod : (2 ^ r : ℕ) ∣ q.num.natAbs * b.natAbs := by
        have ha_nat : (2 ^ r : ℕ) ∣ a.natAbs := by
          rcases ha with ⟨k, hk⟩
          refine ⟨k.natAbs, ?_⟩
          have := congrArg Int.natAbs hk
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
          have := congrArg Int.natAbs hcross
          simpa [Int.natAbs_mul] using this
        rw [hnat]
        exact dvd_mul_of_dvd_left ha_nat q.den
      have hcop : Nat.Coprime (2 ^ r) b.natAbs := by
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_two_left]
        exact hb_nat_odd
      have hnat_dvd : (2 ^ r : ℕ) ∣ q.num.natAbs := hcop.dvd_of_dvd_mul_right hdvd_prod
      have h1 : ((2 ^ r : ℕ) : ℤ) ∣ (q.num.natAbs : ℤ) := Int.ofNat_dvd.mpr hnat_dvd
      simpa [Int.natAbs_dvd] using h1
    exact ⟨hden_odd, hnum_dvd⟩

private lemma valGe_of_int_div {a b : ℤ} {r : ℕ} (hb : Odd b) (ha : ((2 : ℤ) ^ r) ∣ a) :
    ValGe r ((a : ℚ) / (b : ℚ)) :=
  (valGe_iff r _).mpr ⟨a, b, hb, ha, rfl⟩

private lemma valGe_zero (r : ℕ) : ValGe r 0 :=
  (valGe_iff r 0).mpr ⟨0, 1, odd_one, dvd_zero _, by simp⟩

private lemma valGe_mono {r₁ r₂ : ℕ} {q : ℚ} (h : r₁ ≤ r₂) (hq : ValGe r₂ q) : ValGe r₁ q :=
  ⟨hq.1, dvd_trans (pow_dvd_pow (2 : ℤ) h) hq.2⟩

private lemma valGe_int (n : ℤ) : ValGe 0 (n : ℚ) :=
  (valGe_iff 0 (n : ℚ)).mpr ⟨n, 1, odd_one, by simp, by simp⟩

private lemma valGe_add {r : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r q₁) (h₂ : ValGe r q₂) :
    ValGe r (q₁ + q₂) := by
  rw [valGe_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨a₁, b₁, hb₁, ha₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, ha₂, rfl⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; rintro rfl; rcases hb₁ with ⟨k, hk⟩; omega
  have hb₂' : (b₂ : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; rintro rfl; rcases hb₂ with ⟨k, hk⟩; omega
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul hb₂,
    dvd_add (dvd_mul_of_dvd_left ha₁ b₂) (dvd_mul_of_dvd_left ha₂ b₁), ?_⟩
  push_cast
  field_simp [hb₁', hb₂']

private lemma valGe_neg {r : ℕ} {q : ℚ} (hq : ValGe r q) : ValGe r (-q) := by
  rw [valGe_iff] at hq ⊢
  rcases hq with ⟨a, b, hb, ha, rfl⟩
  exact ⟨-a, b, hb, dvd_neg.mpr ha, by push_cast; ring⟩

private lemma valGe_sub {r : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r q₁) (h₂ : ValGe r q₂) :
    ValGe r (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact valGe_add h₁ (valGe_neg h₂)

private lemma valGe_mul {r₁ r₂ : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r₁ q₁) (h₂ : ValGe r₂ q₂) :
    ValGe (r₁ + r₂) (q₁ * q₂) := by
  rw [valGe_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨a₁, b₁, hb₁, ha₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, ha₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_, by push_cast; ring⟩
  rw [pow_add]
  exact mul_dvd_mul ha₁ ha₂

private lemma valGe_pow {r k : ℕ} {q : ℚ} (hq : ValGe r q) : ValGe (k * r) (q ^ k) := by
  induction k with
  | zero =>
    simpa using valGe_int 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact valGe_mul ih hq

private lemma one_add_ne_zero_of_valGe {u : ℚ} (hu : ValGe 1 u) : 1 + u ≠ 0 := by
  rw [valGe_iff] at hu
  rcases hu with ⟨a, b, hb, ha, rfl⟩
  have hb_ne : (b : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; rintro rfl; rcases hb with ⟨k, hk⟩; omega
  have hba_odd : Odd (b + a) := by
    rcases hb with ⟨k, rfl⟩
    rcases ha with ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    simp only [pow_one] at hm
    omega
  have hba_ne : (b + a : ℤ) ≠ 0 := by
    rintro h; rw [h] at hba_odd; rcases hba_odd with ⟨k, hk⟩; omega
  have hba_q : ((b + a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hba_ne
  have heq : (1 : ℚ) + (a : ℚ) / (b : ℚ) = ((b + a : ℤ) : ℚ) / (b : ℚ) := by
    push_cast; field_simp [hb_ne]
  rw [heq]
  exact div_ne_zero hba_q hb_ne

private lemma valGe_div_one_add {r : ℕ} {q u : ℚ} (hq : ValGe r q) (hu : ValGe 1 u) :
    ValGe r (q / (1 + u)) := by
  rw [valGe_iff] at hq hu ⊢
  rcases hq with ⟨a₁, b₁, hb₁, ha₁, rfl⟩
  rcases hu with ⟨a₂, b₂, hb₂, ha₂, rfl⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; rintro rfl; rcases hb₁ with ⟨k, hk⟩; omega
  have hb₂' : (b₂ : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr; rintro rfl; rcases hb₂ with ⟨k, hk⟩; omega
  have hba_odd : Odd (b₂ + a₂) := by
    rcases hb₂ with ⟨k, rfl⟩
    rcases ha₂ with ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    simp only [pow_one] at hm
    omega
  have hba' : (b₂ : ℚ) + (a₂ : ℚ) ≠ 0 := by
    have : (b₂ + a₂ : ℤ) ≠ 0 := by
      rintro h; rw [h] at hba_odd; rcases hba_odd with ⟨k, hk⟩; omega
    exact_mod_cast this
  refine ⟨a₁ * b₂, b₁ * (b₂ + a₂), hb₁.mul hba_odd, dvd_mul_of_dvd_left ha₁ b₂, ?_⟩
  push_cast
  field_simp [hb₁', hb₂', hba']

private lemma valGe_of_two_mul {r : ℕ} {q : ℚ} (h : ValGe (r + 1) (2 * q)) : ValGe r q := by
  rw [valGe_iff] at h ⊢
  rcases h with ⟨a, b, hb, ⟨k, hk⟩, hq⟩
  refine ⟨(2 : ℤ) ^ r * k, b, hb, dvd_mul_right _ _, ?_⟩
  have ha : a = 2 * ((2 : ℤ) ^ r * k) := by
    rw [hk, pow_succ]
    ring
  have hq2 : 2 * q = 2 * (((2 : ℤ) ^ r * k : ℤ) : ℚ) / (b : ℚ) := by
    rw [hq, ha]
    push_cast
    ring
  linarith [hq2, mul_div_assoc (2 : ℚ) (((2 : ℤ) ^ r * k : ℤ) : ℚ) (b : ℚ)]

private lemma valGe_of_odd_mul {r n : ℕ} {q : ℚ} (hn : Odd n) (h : ValGe r ((n : ℚ) * q)) :
    ValGe r q := by
  rw [valGe_iff] at h ⊢
  rcases h with ⟨a, b, hb, ha, hq⟩
  have hn_int : Odd (n : ℤ) := by
    rcases hn with ⟨m, rfl⟩
    exact ⟨(m : ℤ), by push_cast; ring⟩
  have hn_ne : (n : ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr; rintro rfl; rcases hn with ⟨m, hm⟩; omega
  refine ⟨a, (n : ℤ) * b, hn_int.mul hb, ha, ?_⟩
  push_cast
  rw [← div_div, div_right_comm, ← hq, mul_div_cancel_left₀ q hn_ne]

private lemma exists_exact_val {q : ℚ} (hq0 : q ≠ 0) (hq1 : ValGe 1 q) :
    ∃ r : ℕ, 1 ≤ r ∧ ValGe r q ∧ ¬ ValGe (r + 1) q := by
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hna_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum0
  have hex : ∃ k : ℕ, ¬ ValGe k q := by
    refine ⟨q.num.natAbs + 1, fun h => ?_⟩
    rcases h.2 with ⟨m, hm⟩
    have hnat : (2 ^ (q.num.natAbs + 1) : ℕ) ∣ q.num.natAbs := by
      refine ⟨m.natAbs, ?_⟩
      have := congrArg Int.natAbs hm
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hle : 2 ^ (q.num.natAbs + 1) ≤ q.num.natAbs := Nat.le_of_dvd hna_pos hnat
    have hlt : q.num.natAbs < 2 ^ (q.num.natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
    omega
  classical
  let k := Nat.find hex
  have hk_not : ¬ ValGe k q := Nat.find_spec hex
  have hk_gt : 1 < k := by
    by_contra hle
    push Not at hle
    have hk01 : k ≤ 1 := hle
    exact hk_not (valGe_mono hk01 hq1)
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    by_contra hnot
    exact Nat.find_min hex hlt hnot
  · have heq : k - 1 + 1 = k := by omega
    rw [heq]
    exact hk_not

/-- Pure algebraic Vieta / chord-tangent identity for the formal group on `y^2 = x^3 + c`. -/
private lemma cubic_vieta_x_sum (c α β z₁ z₂ z_r : ℚ)
    (hA : 1 + c * α ^ 3 ≠ 0) (hβ : β ≠ 0)
    (hw1 : α * z₁ + β ≠ 0) (hw2 : α * z₂ + β ≠ 0)
    (hF1 : z₁ ^ 3 + c * (α * z₁ + β) ^ 3 - (α * z₁ + β) = 0)
    (hF2 : z₂ ^ 3 + c * (α * z₂ + β) ^ 3 - (α * z₂ + β) = 0)
    (hα_eq : z₁ = z₂ → 3 * z₁ ^ 2 + (3 * c * (α * z₁ + β) ^ 2 - 1) * α = 0)
    (hzr : z_r = -z₁ - z₂ - 3 * c * α ^ 2 * β / (1 + c * α ^ 3)) :
    α * z_r + β ≠ 0 ∧
    z₁ / (α * z₁ + β) + z₂ / (α * z₂ + β) + z_r / (α * z_r + β) = α ^ 2 / β ^ 2 := by
  set A : ℚ := 1 + c * α ^ 3
  have he1 : A * (z₁ + z₂ + z_r) + 3 * c * α ^ 2 * β = 0 := by
    rw [hzr]
    field_simp [hA]
    ring
  set p : ℚ := (3 * c * α * β ^ 2 - α) - A * (z₁ * z₂ + z₁ * z_r + z₂ * z_r)
  set q : ℚ := (c * β ^ 3 - β) + A * (z₁ * z₂ * z_r)
  have hG : ∀ t : ℚ, (t ^ 3 + c * (α * t + β) ^ 3 - (α * t + β)) -
      A * (t - z₁) * (t - z₂) * (t - z_r) = p * t + q := by
    intro t
    dsimp only [p, q]
    linear_combination t ^ 2 * he1
  have hG1 : p * z₁ + q = 0 := by
    have := hG z₁
    rw [hF1] at this
    linarith
  have hG2 : p * z₂ + q = 0 := by
    have := hG z₂
    rw [hF2] at this
    linarith
  have hp0 : p = 0 := by
    by_cases h12 : z₁ = z₂
    · have hd := hα_eq h12
      dsimp only [p]
      subst h12
      linear_combination hd - 2 * z₁ * he1
    · have hmul : p * (z₁ - z₂) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h12)
  have hq0 : q = 0 := by
    rw [hp0] at hG1
    linarith
  have hFr : z_r ^ 3 + c * (α * z_r + β) ^ 3 - (α * z_r + β) = 0 := by
    have := hG z_r
    rw [hp0, hq0] at this
    linarith
  have hwr : α * z_r + β ≠ 0 := by
    intro h0
    rw [h0] at hFr
    have hzr0 : z_r = 0 := by
      have hcube : z_r * (z_r * z_r) = 0 := by linarith
      rcases mul_eq_zero.mp hcube with h | h
      · exact h
      · exact (mul_eq_zero.mp h).elim id id
    rw [hzr0] at h0
    exact hβ (by linarith)
  refine ⟨hwr, ?_⟩
  have hmain : A * (β ^ 2 * (z₁ * (α * z₂ + β) * (α * z_r + β) +
      z₂ * (α * z₁ + β) * (α * z_r + β) +
      z_r * (α * z₁ + β) * (α * z₂ + β)) -
      α ^ 2 * (α * z₁ + β) * (α * z₂ + β) * (α * z_r + β)) = 0 := by
    have he2 : (3 * c * α * β ^ 2 - α) - A * (z₁ * z₂ + z₁ * z_r + z₂ * z_r) = 0 := hp0
    have he3 : (c * β ^ 3 - β) + A * (z₁ * z₂ * z_r) = 0 := hq0
    linear_combination
      β ^ 2 * (β ^ 2 - α ^ 3) * he1 +
      α * β * (α ^ 3 - 2 * β ^ 2) * he2 -
      α ^ 2 * (α ^ 3 - 3 * β ^ 2) * he3
  have hzero : β ^ 2 * (z₁ * (α * z₂ + β) * (α * z_r + β) +
      z₂ * (α * z₁ + β) * (α * z_r + β) +
      z_r * (α * z₁ + β) * (α * z₂ + β)) -
      α ^ 2 * (α * z₁ + β) * (α * z₂ + β) * (α * z_r + β) = 0 :=
    (mul_eq_zero.mp hmain).resolve_left hA
  rw [div_add_div _ _ hw1 hw2, div_add_div _ _ (mul_ne_zero hw1 hw2) hwr,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hw1 hw2) hwr) (pow_ne_zero 2 hβ)]
  linear_combination hzero

private lemma pell_eq (k : ℕ) :
    ((pell k).1 : ℤ) ^ 2 - 3 * ((pell k).2 : ℤ) ^ 2 = 1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ih

private lemma pell_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (pell k).2 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [pell]
    have ha : 1 ≤ (pell k).1 := by
      have h := pell_eq k
      nlinarith
    omega

section FormalGroup

variable (c : ℤ)

private def Wc : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := (c : ℚ) }

private def zPt : (Wc c).toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => -x / y

private def InE1 (r : ℕ) (P : (Wc c).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ (x y : ℚ) (h : (Wc c).toAffine.Nonsingular x y),
    P = .some x y h ∧ y ≠ 0 ∧ ValGe r (-x / y) ∧ ValGe (3 * r) (-1 / y)

private lemma wc_equation_iff (x y : ℚ) :
    (Wc c).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + (c : ℚ) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [Wc]

private lemma wc_negY (x y : ℚ) : (Wc c).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, Wc]

private lemma w_val_upgrade {x y : ℚ} {r : ℕ}
    (heq : y ^ 2 = x ^ 3 + (c : ℚ)) (hy : y ≠ 0)
    (hz : ValGe r (-x / y)) (hw1 : ValGe 1 (-1 / y)) :
    ValGe (3 * r) (-1 / y) := by
  set z : ℚ := -x / y
  set w : ℚ := -1 / y
  have hzw : w = z ^ 3 + (c : ℚ) * w ^ 3 := by
    dsimp only [z, w]
    field_simp [hy]
    linear_combination -heq
  have hcw2 : ValGe 1 (-(c : ℚ) * w ^ 2) := by
    have h1 : ValGe (2 * 1) (w ^ 2) := valGe_pow hw1
    have h2 : ValGe (0 + 2 * 1) ((-(c : ℚ)) * w ^ 2) :=
      valGe_mul (valGe_neg (valGe_int c)) h1
    have h3 : ValGe 1 ((-(c : ℚ)) * w ^ 2) := valGe_mono (by omega) h2
    simpa [neg_mul] using h3
  have hden : 1 + (-(c : ℚ) * w ^ 2) ≠ 0 := one_add_ne_zero_of_valGe hcw2
  have hw_eq : w = z ^ 3 / (1 + (-(c : ℚ) * w ^ 2)) := by
    rw [eq_div_iff hden]
    linear_combination hzw
  rw [hw_eq]
  exact valGe_div_one_add (valGe_pow hz) hcw2

private lemma inE1_upgrade {P : (Wc c).toAffine.Point} {r : ℕ}
    (h1 : InE1 c 1 P) (hz : ValGe r (zPt c P)) : InE1 c r P := by
  rcases h1 with rfl | ⟨x, y, hns, rfl, hy, _, hw1⟩
  · exact Or.inl rfl
  · right
    have heq : y ^ 2 = x ^ 3 + (c : ℚ) := (wc_equation_iff c x y).mp hns.1
    have hw1' : ValGe 1 (-1 / y) := valGe_mono (by omega) hw1
    have hzr : ValGe r (-x / y) := by simpa [zPt] using hz
    exact ⟨x, y, hns, rfl, hy, hzr, w_val_upgrade c heq hy hzr hw1'⟩

private lemma inE1_add {r : ℕ} (hr : 1 ≤ r) {P₁ P₂ : (Wc c).toAffine.Point}
    (h₁ : InE1 c r P₁) (h₂ : InE1 c r P₂) :
    InE1 c r (P₁ + P₂) ∧ ValGe (7 * r) (zPt c (P₁ + P₂) - (zPt c P₁ + zPt c P₂)) := by
  rcases h₁ with rfl | ⟨x₁, y₁, hns₁, rfl, hy₁, hz₁, hw₁⟩
  · refine ⟨by simpa using h₂, ?_⟩
    simp only [zero_add, zPt]
    simpa using valGe_zero (7 * r)
  rcases h₂ with rfl | ⟨x₂, y₂, hns₂, rfl, hy₂, hz₂, hw₂⟩
  · refine ⟨by rw [add_zero]; exact Or.inr ⟨x₁, y₁, hns₁, rfl, hy₁, hz₁, hw₁⟩, ?_⟩
    simp only [add_zero, zPt]
    simpa using valGe_zero (7 * r)
  by_cases hxy : x₁ = x₂ ∧ y₁ = (Wc c).toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨Or.inl rfl, ?_⟩
    have hy_eq : y₁ = -y₂ := by rw [wc_negY] at hxy; exact hxy.2
    have hsum : zPt c (0 : (Wc c).toAffine.Point) -
        (zPt c (.some x₁ y₁ hns₁) + zPt c (.some x₂ y₂ hns₂)) = 0 := by
      simp only [zPt, hxy.1, hy_eq]
      field_simp [hy₂]
      ring
    rw [hsum]
    exact valGe_zero (7 * r)
  · rw [WeierstrassCurve.Affine.Point.add_some hxy]
    let s : ℚ := (Wc c).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ : ℚ := (Wc c).toAffine.addX x₁ x₂ s
    let y₃ : ℚ := (Wc c).toAffine.addY x₁ x₂ y₁ s
    have hx₃_def : x₃ = s ^ 2 - x₁ - x₂ := by
      change s ^ 2 + 0 * s - 0 - x₁ - x₂ = s ^ 2 - x₁ - x₂; ring
    have hy₃_def : y₃ = -(s * (x₃ - x₁) + y₁) := by
      dsimp only [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY]
      change -(s * (x₃ - x₁) + y₁) - 0 * x₃ - 0 = -(s * (x₃ - x₁) + y₁); ring
    have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (c : ℚ) := (wc_equation_iff c x₁ y₁).mp hns₁.1
    have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (c : ℚ) := (wc_equation_iff c x₂ y₂).mp hns₂.1
    set z₁ : ℚ := -x₁ / y₁
    set w₁ : ℚ := -1 / y₁
    set z₂ : ℚ := -x₂ / y₂
    set w₂ : ℚ := -1 / y₂
    have hw₁_ne : w₁ ≠ 0 := by dsimp only [w₁]; exact div_ne_zero (by norm_num) hy₁
    have hw₂_ne : w₂ ≠ 0 := by dsimp only [w₂]; exact div_ne_zero (by norm_num) hy₂
    have hx₁_eq : x₁ = z₁ / w₁ := by dsimp only [z₁, w₁]; field_simp [hy₁]
    have hy₁_eq : y₁ = -1 / w₁ := by dsimp only [w₁]; field_simp [hy₁]
    have hx₂_eq : x₂ = z₂ / w₂ := by dsimp only [z₂, w₂]; field_simp [hy₂]
    have hy₂_eq : y₂ = -1 / w₂ := by dsimp only [w₂]; field_simp [hy₂]
    have hzw₁ : w₁ = z₁ ^ 3 + (c : ℚ) * w₁ ^ 3 := by
      dsimp only [z₁, w₁]; field_simp [hy₁]; linear_combination -heq₁
    have hzw₂ : w₂ = z₂ ^ 3 + (c : ℚ) * w₂ ^ 3 := by
      dsimp only [z₂, w₂]; field_simp [hy₂]; linear_combination -heq₂
    set U : ℚ := -(c : ℚ) * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2)
    have hU_val : ValGe 1 U := by
      have hw12 : ValGe (6 * r) (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2) := by
        have h_a : ValGe (6 * r) (w₂ ^ 2) := by
          simpa [show 2 * (3 * r) = 6 * r by omega] using valGe_pow (k := 2) hw₂
        have h_b : ValGe (6 * r) (w₁ * w₂) := by
          simpa [show 3 * r + 3 * r = 6 * r by omega] using valGe_mul hw₁ hw₂
        have h_c : ValGe (6 * r) (w₁ ^ 2) := by
          simpa [show 2 * (3 * r) = 6 * r by omega] using valGe_pow (k := 2) hw₁
        exact valGe_add (valGe_add h_a h_b) h_c
      have h_all : ValGe (0 + 6 * r) ((-(c : ℚ)) * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2)) :=
        valGe_mul (valGe_neg (valGe_int c)) hw12
      exact valGe_mono (r₂ := 6 * r) (by omega) (by simpa [U, neg_mul] using h_all)
    set D : ℚ := 1 + U
    have hD_ne : D ≠ 0 := one_add_ne_zero_of_valGe hU_val
    set α : ℚ := (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) / D
    set β : ℚ := w₁ - α * z₁
    have hα_val : ValGe (2 * r) α := by
      have hnum : ValGe (2 * r) (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) := by
        have h_a : ValGe (2 * r) (z₂ ^ 2) := valGe_pow (k := 2) hz₂
        have h_b : ValGe (2 * r) (z₁ * z₂) := by
          simpa [two_mul] using valGe_mul hz₁ hz₂
        have h_c : ValGe (2 * r) (z₁ ^ 2) := valGe_pow (k := 2) hz₁
        exact valGe_add (valGe_add h_a h_b) h_c
      exact valGe_div_one_add hnum hU_val
    have hβ_val : ValGe (3 * r) β := by
      have hαz : ValGe (3 * r) (α * z₁) := by
        simpa [show 2 * r + r = 3 * r by omega] using valGe_mul hα_val hz₁
      exact valGe_sub hw₁ hαz
    have hw_diff : w₂ - w₁ = α * (z₂ - z₁) := by
      have hsub : (w₂ - w₁) * D = (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) := by
        dsimp only [D, U]
        linear_combination hzw₂ - hzw₁
      dsimp only [α]
      field_simp [hD_ne]
      linarith
    have hline₁ : α * z₁ + β = w₁ := by dsimp only [β]; ring
    have hline₂ : α * z₂ + β = w₂ := by dsimp only [β]; linarith
    have hline_xy₁ : α * x₁ - 1 = β * y₁ := by
      have := hline₁
      dsimp only [z₁, w₁] at this
      field_simp [hy₁] at this
      linarith
    have hline_xy₂ : α * x₂ - 1 = β * y₂ := by
      have := hline₂
      dsimp only [z₂, w₂] at this
      field_simp [hy₂] at this
      linarith
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      by_cases hx12 : x₁ = x₂
      · have hy12 : y₁ = y₂ := by
          have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx12]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact h
          · exfalso; exact hxy ⟨hx12, by rw [wc_negY]; exact h⟩
        have hz12 : z₁ = z₂ := by dsimp only [z₁, z₂]; rw [hx12, hy12]
        have hw12 : w₁ = w₂ := by dsimp only [w₁, w₂]; rw [hy12]
        have hD_eq : D = 1 - 3 * (c : ℚ) * w₁ ^ 2 := by
          dsimp only [D, U]; rw [hw12]; ring
        have hα_eq : α = 3 * z₁ ^ 2 / D := by
          dsimp only [α]; rw [hz12]; ring
        have hβ_eq : β * D = -2 * w₁ := by
          dsimp only [β]
          rw [hα_eq]
          field_simp [hD_ne]
          rw [hD_eq]
          linear_combination 3 * hzw₁
        rw [hβ0, zero_mul] at hβ_eq
        exact hw₁_ne (by linarith)
      · rw [hβ0, zero_mul] at hline_xy₁ hline_xy₂
        have hα_ne : α ≠ 0 := by
          intro hα0; rw [hα0, zero_mul] at hline_xy₁; norm_num at hline_xy₁
        exact hx12 (mul_left_cancel₀ hα_ne (by linarith))
    have hs_eq : s = α / β := by
      by_cases hx12 : x₁ = x₂
      · have hy_ne_neg : y₁ ≠ (Wc c).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
        have hy12 : y₁ = y₂ := by
          have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx12]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact h
          · exfalso; exact hy_ne_neg (by rw [wc_negY]; exact h)
        have hs_val : s = 3 * x₁ ^ 2 / (2 * y₁) := by
          dsimp only [s]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy_ne_neg]
          simp [Wc, WeierstrassCurve.Affine.negY]
          ring
        have hz12 : z₁ = z₂ := by dsimp only [z₁, z₂]; rw [hx12, hy12]
        have hw12 : w₁ = w₂ := by dsimp only [w₁, w₂]; rw [hy12]
        have hD_eq : D = 1 - 3 * (c : ℚ) * w₁ ^ 2 := by
          dsimp only [D, U]; rw [hw12]; ring
        have hα_eq : α = 3 * z₁ ^ 2 / D := by
          dsimp only [α]; rw [hz12]; ring
        have hβ_eq : β * D = -2 * w₁ := by
          dsimp only [β]
          rw [hα_eq]
          field_simp [hD_ne]
          rw [hD_eq]
          linear_combination 3 * hzw₁
        rw [hs_val]
        rw [eq_div_iff hβ_ne]
        have h1 : 3 * x₁ ^ 2 / (2 * y₁) * β * D = α * D := by
          rw [hα_eq, mul_assoc, hβ_eq, div_mul_cancel₀ _ hD_ne]
          dsimp only [z₁, w₁]
          field_simp [hy₁]
        exact mul_right_cancel₀ hD_ne h1
      · have hs_val : s = (y₁ - y₂) / (x₁ - x₂) := by
          dsimp only [s]
          exact WeierstrassCurve.Affine.slope_of_X_ne hx12
        rw [hs_val, div_eq_div_iff (sub_ne_zero.mpr hx12) hβ_ne]
        linear_combination -(hline_xy₁ - hline_xy₂)
    have hy₃_line : β * y₃ = 1 - α * x₃ := by
      rw [hy₃_def, hs_eq]
      field_simp [hβ_ne]
      linear_combination hline_xy₁
    have hcα3_val : ValGe 1 ((c : ℚ) * α ^ 3) := by
      have h1 : ValGe (3 * (2 * r)) (α ^ 3) := valGe_pow (k := 3) hα_val
      have h2 : ValGe (0 + 3 * (2 * r)) ((c : ℚ) * α ^ 3) := valGe_mul (valGe_int c) h1
      exact valGe_mono (by omega) h2
    set A : ℚ := 1 + (c : ℚ) * α ^ 3
    have hA_ne : A ≠ 0 := one_add_ne_zero_of_valGe hcα3_val
    have heq₃ : y₃ ^ 2 = x₃ ^ 3 + (c : ℚ) := by
      have hns₃ := WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy
      exact (wc_equation_iff c x₃ y₃).mp hns₃.1
    have hy₃_ne : y₃ ≠ 0 := by
      intro hy₃0
      rw [hy₃0, mul_zero] at hy₃_line
      have hαx₃ : α * x₃ = 1 := by linarith
      have hA0 : A = 0 := by
        dsimp only [A]
        rw [hy₃0] at heq₃
        calc 1 + (c : ℚ) * α ^ 3
            = (α * x₃) ^ 3 + (c : ℚ) * α ^ 3 := by rw [hαx₃]; ring
          _ = α ^ 3 * (x₃ ^ 3 + (c : ℚ)) := by ring
          _ = α ^ 3 * (0 ^ 2) := by rw [← heq₃]
          _ = 0 := by ring
      exact hA_ne hA0
    set z_r : ℚ := -z₁ - z₂ - 3 * (c : ℚ) * α ^ 2 * β / A
    have hF1 : z₁ ^ 3 + (c : ℚ) * (α * z₁ + β) ^ 3 - (α * z₁ + β) = 0 := by
      rw [hline₁]; linarith
    have hF2 : z₂ ^ 3 + (c : ℚ) * (α * z₂ + β) ^ 3 - (α * z₂ + β) = 0 := by
      rw [hline₂]; linarith
    have hα_deriv : z₁ = z₂ → 3 * z₁ ^ 2 + (3 * (c : ℚ) * (α * z₁ + β) ^ 2 - 1) * α = 0 := by
      intro hz12
      have hw12 : w₁ = w₂ := by
        have h := hw_diff
        rw [hz12, sub_self, mul_zero] at h
        linarith
      have hD_eq : D = 1 - 3 * (c : ℚ) * w₁ ^ 2 := by
        dsimp only [D, U]; rw [hw12]; ring
      have hα_eq : α = 3 * z₁ ^ 2 / D := by
        dsimp only [α]; rw [hz12]; ring
      rw [hline₁, hα_eq]
      field_simp [hD_ne]
      rw [hD_eq]
      ring
    have ⟨hwr_ne, hvieta⟩ := cubic_vieta_x_sum (c : ℚ) α β z₁ z₂ z_r hA_ne hβ_ne
      (by rw [hline₁]; exact hw₁_ne) (by rw [hline₂]; exact hw₂_ne)
      hF1 hF2 hα_deriv rfl
    have hx₃_eq_zr : x₃ = z_r / (α * z_r + β) := by
      rw [hx₃_def, hs_eq]
      have h1 : z₁ / (α * z₁ + β) = x₁ := by rw [hline₁, hx₁_eq]
      have h2 : z₂ / (α * z₂ + β) = x₂ := by rw [hline₂, hx₂_eq]
      rw [h1, h2] at hvieta
      have hsq : (α / β) ^ 2 = α ^ 2 / β ^ 2 := by ring
      rw [hsq]
      linarith
    set z₃ : ℚ := -x₃ / y₃
    set w₃ : ℚ := -1 / y₃
    have hline₃ : α * (-z₃) + β = -w₃ := by
      dsimp only [z₃, w₃]
      field_simp [hy₃_ne]
      linarith [hy₃_line]
    have hx₃_eq_z₃ : x₃ = (-z₃) / (α * (-z₃) + β) := by
      rw [hline₃]
      dsimp only [z₃, w₃]
      field_simp [hy₃_ne]
    have hz₃_eq : -z₃ = z_r := by
      have heq_frac : (-z₃) / (α * (-z₃) + β) = z_r / (α * z_r + β) := by
        rw [← hx₃_eq_z₃, hx₃_eq_zr]
      have hden3 : α * (-z₃) + β ≠ 0 := by
        rw [hline₃]; dsimp only [w₃]; exact neg_ne_zero.mpr (div_ne_zero (by norm_num) hy₃_ne)
      rw [div_eq_div_iff hden3 hwr_ne] at heq_frac
      have hmul : β * (-z₃ - z_r) = 0 := by linarith
      have hsub := (mul_eq_zero.mp hmul).resolve_left hβ_ne
      linarith
    have hδ_val : ValGe (7 * r) (3 * (c : ℚ) * α ^ 2 * β / A) := by
      have hα2 : ValGe (4 * r) (α ^ 2) := by
        simpa [show 2 * (2 * r) = 4 * r by omega] using valGe_pow (k := 2) hα_val
      have hα2β : ValGe (7 * r) (α ^ 2 * β) := by
        simpa [show 4 * r + 3 * r = 7 * r by omega] using valGe_mul hα2 hβ_val
      have hnum : ValGe (7 * r) (3 * (c : ℚ) * α ^ 2 * β) := by
        have h3c : ValGe 0 (3 * (c : ℚ)) := by
          simpa using valGe_int (3 * c)
        have hprod := valGe_mul h3c hα2β
        simpa [mul_assoc] using hprod
      exact valGe_div_one_add hnum hcα3_val
    have hz₃_diff : z₃ - (z₁ + z₂) = 3 * (c : ℚ) * α ^ 2 * β / A := by
      dsimp only [z_r] at hz₃_eq
      linarith
    have hz₃_val : ValGe r z₃ := by
      have h1 : ValGe r (z₁ + z₂) := valGe_add hz₁ hz₂
      have h2 : ValGe r (3 * (c : ℚ) * α ^ 2 * β / A) := valGe_mono (by omega) hδ_val
      have heq : z₃ = (z₁ + z₂) + 3 * (c : ℚ) * α ^ 2 * β / A := by linarith
      rw [heq]
      exact valGe_add h1 h2
    have hw₃_val : ValGe (3 * r) w₃ := by
      have hw₃_eq : w₃ = α * z₃ - β := by linarith [hline₃]
      rw [hw₃_eq]
      have hαz₃ : ValGe (3 * r) (α * z₃) := by
        simpa [show 2 * r + r = 3 * r by omega] using valGe_mul hα_val hz₃_val
      exact valGe_sub hαz₃ hβ_val
    refine ⟨Or.inr ⟨x₃, y₃, WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy,
      rfl, hy₃_ne, hz₃_val, hw₃_val⟩, ?_⟩
    change ValGe (7 * r) (z₃ - (z₁ + z₂))
    rw [hz₃_diff]
    exact hδ_val

private lemma inE1_nsmul {r : ℕ} (hr : 1 ≤ r) {P : (Wc c).toAffine.Point}
    (hP : InE1 c r P) (m : ℕ) :
    InE1 c r (m • P) ∧ ValGe (7 * r) (zPt c (m • P) - (m : ℚ) * zPt c P) := by
  induction m with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, zPt]
    exact valGe_zero (7 * r)
  | succ m ih =>
    rw [succ_nsmul]
    obtain ⟨hm_in, hm_val⟩ := ih
    obtain ⟨hadd_in, hadd_val⟩ := inE1_add c hr hm_in hP
    refine ⟨hadd_in, ?_⟩
    have hsplit : zPt c (m • P + P) - ((m + 1 : ℕ) : ℚ) * zPt c P =
        (zPt c (m • P + P) - (zPt c (m • P) + zPt c P)) +
        (zPt c (m • P) - (m : ℚ) * zPt c P) := by
      push_cast; ring
    rw [hsplit]
    exact valGe_add hadd_val hm_val

private lemma inE1_torsion_free {Q : (Wc c).toAffine.Point}
    (hQ : InE1 c 1 Q) (hQ_ne : Q ≠ 0) : addOrderOf Q = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  obtain ⟨n, hn_pos, hn_zero⟩ := hfin
  have hno_torsion : ∀ m : ℕ, 0 < m → ∀ P : (Wc c).toAffine.Point,
      InE1 c 1 P → P ≠ 0 → m • P ≠ 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm_pos P hP hP_ne hzero
      by_cases heven : Even m
      · obtain ⟨k, rfl⟩ := heven
        have hk_pos : 0 < k := by omega
        have hk_lt : k < k + k := by omega
        by_cases hkP : k • P = 0
        · exact ih k hk_lt hk_pos P hP hP_ne hkP
        · have hkP_in : InE1 c 1 (k • P) := (inE1_nsmul c le_rfl hP k).1
          have h2kP : 2 • (k • P) = 0 := by
            rw [← mul_nsmul', two_mul]
            exact hzero
          have hz_ne : zPt c (k • P) ≠ 0 := by
            rcases hkP_in with h0 | ⟨x, y, hns, hEq, hy, _, hw1⟩
            · exact absurd h0 hkP
            · rw [hEq]; dsimp only [zPt]
              intro hx0
              have hx : x = 0 := by
                have := div_eq_zero_iff.mp hx0
                rcases this with h | h
                · linarith
                · exact absurd h hy
              have heq := (wc_equation_iff c x y).mp hns.1
              rw [hx] at heq
              have hw_val : ValGe 1 (-1 / y) := valGe_mono (by omega) hw1
              have h1 : ValGe 1 (1 / y ^ 2) := by
                have h2 := valGe_pow (k := 2) hw_val
                have : (-1 / y) ^ 2 = 1 / y ^ 2 := by ring
                rw [this] at h2
                exact valGe_mono (by omega) h2
              have hc1 : ValGe 1 (1 : ℚ) := by
                have hmul := valGe_mul (valGe_int c) h1
                have heq1 : (c : ℚ) * (1 / y ^ 2) = 1 := by
                  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
                  field_simp [hy2]
                  linarith
                rw [heq1] at hmul
                simpa using hmul
              have : ((2 : ℤ) ^ 1) ∣ (1 : ℤ) := hc1.2
              omega
          have hz_val1 : ValGe 1 (zPt c (k • P)) := by
            rcases hkP_in with h0 | ⟨x, y, _, hEq, _, hz1, _⟩
            · exact absurd h0 hkP
            · simpa [hEq, zPt] using hz1
          obtain ⟨r, hr1, hzr, hzr1⟩ := exists_exact_val hz_ne hz_val1
          have hkP_r : InE1 c r (k • P) := inE1_upgrade c hkP_in hzr
          have hcong := (inE1_nsmul c hr1 hkP_r 2).2
          have hz0 : zPt c (0 : (Wc c).toAffine.Point) = 0 := rfl
          rw [h2kP, hz0, Nat.cast_ofNat, zero_sub] at hcong
          have h2z : ValGe (r + 2) (2 * zPt c (k • P)) := by
            simpa [neg_neg] using valGe_mono (r₂ := 7 * r) (by omega) (valGe_neg hcong)
          exact hzr1 (valGe_of_two_mul h2z)
      · have hodd : Odd m := Nat.not_even_iff_odd.mp heven
        have hz_ne : zPt c P ≠ 0 := by
          rcases hP with h0 | ⟨x, y, hns, hEq, hy, _, hw1⟩
          · exact absurd h0 hP_ne
          · rw [hEq]; dsimp only [zPt]
            intro hx0
            have hx : x = 0 := by
              rcases div_eq_zero_iff.mp hx0 with h | h
              · linarith
              · exact absurd h hy
            have heq := (wc_equation_iff c x y).mp hns.1
            rw [hx] at heq
            have hw_val : ValGe 1 (-1 / y) := valGe_mono (by omega) hw1
            have h1 : ValGe 1 (1 / y ^ 2) := by
              have h2 := valGe_pow (k := 2) hw_val
              have : (-1 / y) ^ 2 = 1 / y ^ 2 := by ring
              rw [this] at h2
              exact valGe_mono (by omega) h2
            have hc1 : ValGe 1 (1 : ℚ) := by
              have hmul := valGe_mul (valGe_int c) h1
              have heq1 : (c : ℚ) * (1 / y ^ 2) = 1 := by
                have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
                field_simp [hy2]
                linarith
              rw [heq1] at hmul
              simpa using hmul
            have : ((2 : ℤ) ^ 1) ∣ (1 : ℤ) := hc1.2
            omega
        have hz_val1 : ValGe 1 (zPt c P) := by
          rcases hP with h0 | ⟨x, y, _, hEq, _, hz1, _⟩
          · exact absurd h0 hP_ne
          · simpa [hEq, zPt] using hz1
        obtain ⟨r, hr1, hzr, hzr1⟩ := exists_exact_val hz_ne hz_val1
        have hP_r : InE1 c r P := inE1_upgrade c hP hzr
        have hcong := (inE1_nsmul c hr1 hP_r m).2
        have hz0 : zPt c (0 : (Wc c).toAffine.Point) = 0 := rfl
        rw [hzero, hz0, zero_sub] at hcong
        have hmz : ValGe (r + 1) ((m : ℚ) * zPt c P) := by
          simpa [neg_neg] using valGe_mono (r₂ := 7 * r) (by omega) (valGe_neg hcong)
        exact hzr1 (valGe_of_odd_mul hodd hmz)
  exact hno_torsion n hn_pos Q hQ hQ_ne hn_zero

end FormalGroup

end MO496450

theorem OMA.solution : type_of% @OMA.S_mo_496450.main := by
  intro k hk
  set a : ℤ := ((pell k).1 : ℤ)
  set b : ℤ := ((pell k).2 : ℤ)
  set c : ℤ := -(a ^ 2)
  have hE_eq : E k = MO496450.Wc c := by
    simp [E, MO496450.Wc, c, a]
  rw [hE_eq]
  have hpell : a ^ 2 - 3 * b ^ 2 = 1 := MO496450.pell_eq k
  have hb_pos : 1 ≤ b := by
    dsimp only [b]
    exact_mod_cast MO496450.pell_pos k hk
  set x0 : ℤ := a ^ 2 + b ^ 2
  set y0 : ℤ := b * (3 * a ^ 2 - b ^ 2)
  have hx0_odd : Odd x0 := by
    have : x0 = 4 * b ^ 2 + 1 := by dsimp only [x0]; linarith
    rw [this]
    exact ⟨2 * b ^ 2, by ring⟩
  have hy0_pos : 0 < y0 := by
    have h1 : 3 * a ^ 2 - b ^ 2 = 8 * b ^ 2 + 3 := by linarith
    dsimp only [y0]
    rw [h1]
    nlinarith
  have hy0_ne : (y0 : ℚ) ≠ 0 := by exact_mod_cast hy0_pos.ne'
  have heq0_int : y0 ^ 2 = x0 ^ 3 + c := by
    dsimp only [x0, y0, c]
    have h1 : a ^ 2 = 3 * b ^ 2 + 1 := by linarith
    rw [h1]
    ring
  have heq0 : (y0 : ℚ) ^ 2 = (x0 : ℚ) ^ 3 + (c : ℚ) := by exact_mod_cast heq0_int
  have hns0 : (MO496450.Wc c).toAffine.Nonsingular (x0 : ℚ) (y0 : ℚ) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨(MO496450.wc_equation_iff c _ _).mpr heq0, Or.inr ?_⟩
    simp [MO496450.Wc]
    intro h
    exact hy0_ne (by linarith)
  let P0 : (MO496450.Wc c).toAffine.Point := .some (x0 : ℚ) (y0 : ℚ) hns0
  let Q : (MO496450.Wc c).toAffine.Point := P0 + P0
  have hy_ne_neg : (y0 : ℚ) ≠ (MO496450.Wc c).toAffine.negY (x0 : ℚ) (y0 : ℚ) := by
    rw [MO496450.wc_negY]
    intro h
    exact hy0_ne (by linarith)
  have hQ_eq : Q = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hns0 hns0
      (fun h => hy_ne_neg h.2)) :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg
  have hQ_ne : Q ≠ 0 := by
    rw [hQ_eq]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  set n : ℤ := 3 * x0 ^ 2
  set d : ℤ := 2 * y0
  have hn_odd : Odd n := by
    have h3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
    exact h3.mul (hx0_odd.pow)
  have hd_ne : (d : ℚ) ≠ 0 := by
    dsimp only [d]; push_cast; exact mul_ne_zero (by norm_num) hy0_ne
  set Nx : ℤ := n ^ 2 - 2 * x0 * d ^ 2
  set Ny : ℤ := -(n * (n ^ 2 - 3 * x0 * d ^ 2) + y0 * d ^ 3)
  have hNy_odd : Odd Ny := by
    have hd_even : Even d := ⟨y0, by dsimp only [d]; ring⟩
    rcases hd_even with ⟨m, hm⟩
    rcases hn_odd.pow (n := 3) with ⟨k, hk⟩
    refine ⟨-(k + 1) + 6 * n * x0 * m ^ 2 - 4 * y0 * m ^ 3, ?_⟩
    dsimp only [Ny]
    have h3 : n ^ 3 = 2 * k + 1 := hk
    have hd2 : d = 2 * m := by linarith
    rw [hd2]
    linear_combination -h3
  have hNy_ne : (Ny : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    rintro h; rw [h] at hNy_odd; rcases hNy_odd with ⟨k, hk⟩; omega
  let s : ℚ := (MO496450.Wc c).toAffine.slope (x0 : ℚ) (x0 : ℚ) (y0 : ℚ) (y0 : ℚ)
  let x1 : ℚ := (MO496450.Wc c).toAffine.addX (x0 : ℚ) (x0 : ℚ) s
  let y1 : ℚ := (MO496450.Wc c).toAffine.addY (x0 : ℚ) (x0 : ℚ) (y0 : ℚ) s
  have hs_eq : s = (n : ℚ) / (d : ℚ) := by
    dsimp only [s, n, d]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
    change (3 * (x0 : ℚ) ^ 2 + 2 * 0 * (x0 : ℚ) + 0 - 0 * (y0 : ℚ)) /
      ((y0 : ℚ) - (-(y0 : ℚ) - 0 * (x0 : ℚ) - 0)) = _
    push_cast
    ring
  have hx1_eq : x1 = (Nx : ℚ) / (d : ℚ) ^ 2 := by
    have hx1_def : x1 = s ^ 2 - (x0 : ℚ) - (x0 : ℚ) := by
      change s ^ 2 + 0 * s - 0 - (x0 : ℚ) - (x0 : ℚ) = _; ring
    rw [hx1_def, hs_eq]
    dsimp only [Nx]
    push_cast
    field_simp [hd_ne]
    ring
  have hy1_eq : y1 = (Ny : ℚ) / (d : ℚ) ^ 3 := by
    have hy1_def : y1 = -(s * (x1 - (x0 : ℚ)) + (y0 : ℚ)) := by
      dsimp only [y1, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY]
      change -(s * (x1 - (x0 : ℚ)) + (y0 : ℚ)) - 0 * x1 - 0 = _; ring
    rw [hy1_def, hx1_eq, hs_eq]
    dsimp only [Ny, Nx]
    push_cast
    field_simp [hd_ne]
    ring
  have hy1_ne : y1 ≠ 0 := by
    rw [hy1_eq]
    exact div_ne_zero hNy_ne (pow_ne_zero 3 hd_ne)
  have hz1_val : MO496450.ValGe 1 (-x1 / y1) := by
    have heq : -x1 / y1 = (((-d * Nx : ℤ) : ℚ) / (Ny : ℚ)) := by
      rw [hx1_eq, hy1_eq]
      push_cast
      field_simp [hd_ne, hNy_ne]
    rw [heq]
    apply MO496450.valGe_of_int_div hNy_odd
    refine ⟨-y0 * Nx, ?_⟩
    dsimp only [d]; ring
  have hw1_val : MO496450.ValGe (3 * 1) (-1 / y1) := by
    have heq : -1 / y1 = (((-(d ^ 3) : ℤ) : ℚ) / (Ny : ℚ)) := by
      rw [hy1_eq]
      push_cast
      field_simp [hd_ne, hNy_ne]
    rw [heq]
    apply MO496450.valGe_of_int_div hNy_odd
    refine ⟨-(y0 ^ 3), ?_⟩
    dsimp only [d]; ring
  have hQ_in : MO496450.InE1 c 1 Q :=
    Or.inr ⟨x1, y1, WeierstrassCurve.Affine.nonsingular_add hns0 hns0 (fun h => hy_ne_neg h.2),
      hQ_eq, hy1_ne, hz1_val, hw1_val⟩
  exact ⟨Q, MO496450.inE1_torsion_free c hQ_in hQ_ne⟩

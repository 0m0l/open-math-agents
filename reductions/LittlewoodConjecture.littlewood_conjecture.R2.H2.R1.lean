import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2
import Mathlib.NumberTheory.DiophantineApproximation.Basic

-- Credit: @KOTATOYADA
-- Uniform integer grid certificates. The n in each factor pays for rounding
-- a point in the unit square. Dilation removes the lower cutoff on n.
namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1

-- Inside the diagonal strip
def H1 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| ≤ D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

-- Off the diagonal strip
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| > D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

theorem diagonal : H1 := by
  intro M hm
  refine ⟨64*M^2, ?_⟩
  intro D hl hd a b _ _ _ _ hab
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  obtain ⟨n, hn, hn', he⟩ := Real.exists_nat_abs_mul_sub_round_le
    ((a:ℝ)/D) (show 0 < 8*M by positivity)
  let p := round ((n:ℝ) * ((a:ℝ)/D))
  refine ⟨n,hn,p,p,?_⟩
  have he' : |(n:ℝ)*a-p*D| * ((8*M:ℕ) + 1 : ℝ) ≤ D := by
    have hx := (le_div_iff₀ (by positivity : (0:ℝ) < ((8*M:ℕ):ℝ)+1)).mp he
    have hy := mul_le_mul_of_nonneg_left hx hd'.le
    rw [mul_one, ← mul_assoc, ← abs_of_pos hd', ← abs_mul] at hy
    simp only [abs_of_pos hd'] at hy
    have hh : (D:ℝ)*(n*((a:ℝ)/D)-p) = n*a-p*D := by field_simp
    change |(D:ℝ)*(n*((a:ℝ)/D)-p)| * _ ≤ _ at hy
    rwa [hh] at hy
  have e : |(n:ℤ)*a-p*D| * (8*(M:ℤ)+1) ≤ D := by exact_mod_cast he'
  have hnz : (n:ℤ) ≤ 8*(M:ℤ) := by exact_mod_cast hn'
  have hlz : 64*(M:ℤ)^2 ≤ D := by exact_mod_cast hl
  have hmz : (1:ℤ) ≤ M := by exact_mod_cast hm
  have ln : 8*(M:ℤ)*n ≤ D := by nlinarith [mul_le_mul_of_nonneg_left hnz (show (0:ℤ) ≤ M by positivity)]
  have diff : 8*(M:ℤ)*n*|a-b| ≤ D := by
    apply le_trans _ hab
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hnz (show (0:ℤ) ≤ M by positivity),
      mul_le_mul_of_nonneg_left hmz (sq_nonneg (M:ℤ))]
  have triangle : |(n:ℤ)*b-p*D| ≤ |(n:ℤ)*a-p*D| + n*|a-b| := by
    have t := abs_sub_le ((n:ℤ)*a-p*D) 0 ((n:ℤ)*(a-b))
    rw [sub_zero, zero_sub, abs_neg, abs_mul (n:ℤ), abs_of_nonneg (Int.natCast_nonneg n),
        show (n:ℤ)*a-p*D-n*(a-b) = n*b-p*D by ring] at t
    exact t
  have A : 8*(M:ℤ)*(|(n:ℤ)*a-p*D|+n) ≤ 2*D := by
    linarith [abs_nonneg ((n:ℤ)*a-p*D)]
  have B : 8*(M:ℤ)*(|(n:ℤ)*b-p*D|+n) ≤ 3*D := by
    linarith [mul_le_mul_of_nonneg_left triangle (show (0:ℤ) ≤ M by positivity)]
  have prod := mul_le_mul A B (by positivity) (by positivity)
  have coeff : (M:ℤ)*n ≤ 8*(M:ℤ)^2 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right coeff (by positivity)) (by positivity))
  linarith [sq_nonneg (D:ℤ)]

theorem cell (D : ℕ) (hD : 0 < D) (x : ℝ) :
    ∃ a : ℤ, 0 ≤ a ∧ a < D ∧ ∀ (n : ℕ) (p : ℤ),
    (D : ℝ) * distToNearestInt (n * x) ≤ |(n : ℝ) * a - p * D| + n := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  let y := (D : ℝ) * Int.fract x
  let a := ⌊y⌋
  have ha : (a : ℝ) ≤ y := Int.floor_le _
  have hb : y < (a : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨a, Int.floor_nonneg.mpr (mul_nonneg hd.le (Int.fract_nonneg _)), ?_, ?_⟩
  · have hy : y < D := by simpa [y] using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hd
    exact_mod_cast ha.trans_lt hy
  intro n p
  have h := mul_le_mul_of_nonneg_left (round_le ((n : ℝ)*x) ((n:ℤ)*⌊x⌋ + p)) hd.le
  apply h.trans
  conv_lhs => rw [← abs_of_pos hd, ← abs_mul]
  push_cast
  have eq : (D : ℝ) * (n*x - (n * (⌊x⌋ : ℝ) + p)) =
      (n * (a:ℝ) - p * D) + n * (y - a) := by unfold y; rw [Int.fract]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ n by positivity), abs_of_nonneg (sub_nonneg.mpr ha)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (show (0:ℝ) ≤ n by positivity) (show y - (a:ℝ) ≤ 1 by linarith))

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R2.H2 := by
  intro h₁ h₂ α β m N
  let M := (m+1)*(N+1)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨L,u⟩ := h₁ M hM
  obtain ⟨K,v⟩ := h₂ M hM
  let D := L+K+1
  have hd : 0 < D := by unfold D; omega
  let x := ((N:ℝ)+1)*α
  let y := ((N:ℝ)+1)*β
  obtain ⟨a,ha,ha',A⟩ := cell D hd x
  obtain ⟨b,hb,hb',B⟩ := cell D hd y
  specialize u D (by unfold D; omega) hd a b ha ha' hb hb'
  specialize v D (by unfold D; omega) hd a b ha ha' hb hb'
  obtain ⟨n,hn,p,q,h⟩ := (le_or_gt (64 * (M:ℤ)^3 * |a-b|) (D:ℤ)).elim u v
  refine ⟨n*(N+1), by nlinarith, ?_⟩
  have hr : (M:ℝ)*n*(|(n:ℝ)*a-p*D|+n)*(|(n:ℝ)*b-q*D|+n) ≤ (D:ℝ)^2 := by exact_mod_cast h
  have hA := A n p
  have hB := B n q
  have h0 := distToNearestInt_nonneg ((n:ℝ)*x)
  have h1 := distToNearestInt_nonneg ((n:ℝ)*y)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hA (show 0 ≤ (M:ℝ)*n by positivity))
    hB (mul_nonneg (Nat.cast_nonneg _) h1) (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (D:ℝ)^2 by positivity)
  rw [mul_one]
  apply le_trans _ (h2.trans hr)
  unfold x y M
  push_cast
  rw [mul_assoc (n:ℝ) _ α, mul_assoc (n:ℝ) _ β]
  exact le_of_eq (by ring)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1

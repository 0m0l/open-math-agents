import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1

-- Reduction LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R2 of step LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2
-- Credit: @connoranderson

/-!
# A finite covering problem for small linear forms

At scale K it suffices to find one modulus D. Cover all pairs of residues by
strips a*x + B*y ≈ 0 modulo D, allowing interchange of coordinates. Charge each
strip its multiplicative height (|a|+1)*B and reserve |a|+1+B for rounding.
The inequality itself bounds all the coefficients for fixed K,D and reduced x,y.
We prove the transference from these strips to a small simultaneous product.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2

open Filter

/-- Anisotropic Dirichlet approximation with the exact denominator cutoff. -/
def H1 : Prop :=
  ∀ (α β : ℝ) (X Y : ℕ), 0 < X → 0 < Y →
    ∃ n : ℕ, 0 < n ∧ n ≤ X * Y ∧ ∃ u v : ℤ,
      (X : ℝ) * |n * α - u| ≤ 1 ∧ (Y : ℝ) * |n * β - v| ≤ 1

/-- A finite modular cover at each resolution. Both inequalities are periodic
in x,y modulo D after adjusting c. Swapping x,y also allows either axis. -/
def H2 : Prop :=
  ∀ K : ℕ, 8 ≤ K → ∃ D : ℕ, 0 < D ∧ ∀ x y : ℤ,
    ∃ (a : ℤ) (A B : ℕ) (c : ℤ), |a| < (A : ℤ) ∧ 0 < B ∧
      (2 * (K : ℤ)^2 * A * B * (|a*x + B*y - c*D| + A + B) ≤ D ∨
       2 * (K : ℤ)^2 * A * B * (|a*y + B*x - c*D| + A + B) ≤ D)

/-- A strip of width 2/K cannot cross to a different integer in a half cell. -/
theorem squeeze_cell (K u v t : ℝ) (z : ℤ) (hk : 8 ≤ K)
    (hu : K * |u| ≤ 1) (hv : 2 * |v| ≤ 1) (ht : K * |t| ≤ 1)
    (he : (z : ℝ) = u + v - t) : K * |v| ≤ 2 := by
  have kp : 0 < K := by linarith
  have i := (le_div_iff₀' kp).mpr hu
  have j := (le_div_iff₀' kp).mpr ht
  have f : 1 / K ≤ 1 / (8 : ℝ) := one_div_le_one_div_of_le (by norm_num) hk
  have hz : |(z : ℝ)| < 1 := by
    rw [he]
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _))
      (by linarith)
  have iz : |z| < 1 := by exact_mod_cast hz
  rw [Int.abs_lt_one_iff.mp iz,Int.cast_zero] at he
  rw [show v = t-u by linarith only [he]]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) kp.le).trans (by rw [mul_add]; linarith)

theorem transfer (h : H1) (α β : ℝ) (K A B : ℕ) (a c : ℤ)
    (hk : 8 ≤ K) (ha : |a| < (A : ℤ)) (hb : 0 < B)
    (he : 2 * (K : ℝ)^2 * A * B * |(a : ℝ)*α + B*β - c| ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (K : ℝ) * (n * distToNearestInt (n*α) * distToNearestInt (n*β)) ≤ 4 := by
  have hA : 0 < A := by have := abs_nonneg a; omega
  have hK : 0 < K := by omega
  obtain ⟨n,hn,hn',p,q,hp,hq⟩ := h α β (K*A) (2*B) (by positivity) (by positivity)
  push_cast at hp hq
  have nr : (n : ℝ) ≤ K*A*(2*(B : ℝ)) := by exact_mod_cast hn'
  have hr : |(a : ℝ)| ≤ A := by exact_mod_cast ha.le
  have hu : (K : ℝ) * |a * (n*α - p)| ≤ 1 := by
    rw [abs_mul,← mul_assoc]
    exact le_trans (by gcongr) hp
  have ht : (K : ℝ) * |(n : ℝ) * (a*α + B*β - c)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),← mul_assoc]
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left nr (Nat.cast_nonneg K)]
  have hv : 2 * |(B : ℝ)*(n*β - q)| ≤ 1 := by
    rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg B),← mul_assoc]
  have hz := squeeze_cell K _ _ _ ((n : ℤ)*c-a*p-(B : ℤ)*q)
    (by exact_mod_cast hk) hu hv ht (by push_cast; ring)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B),← mul_assoc] at hz
  refine ⟨n,hn,?_⟩
  calc
    _ ≤ (K : ℝ) * (K*A*(2*(B : ℝ)) * |n*α - p| * |n*β - q|) := by
      have hp' : distToNearestInt (n*α) ≤ |n*α - p| := round_le _ _
      have hq' : distToNearestInt (n*β) ≤ |n*β - q| := round_le _ _
      have nn := distToNearestInt_nonneg (n*α)
      have mm := distToNearestInt_nonneg (n*β)
      gcongr
    _ = 2 * ((K : ℝ) * A * |n*α - p|) * (K * B * |n*β - q|) := by ring
    _ ≤ 2 * (1 : ℝ) * 2 := by gcongr
    _ = 4 := by norm_num

theorem unsnap (α β : ℝ) (D K A B : ℕ) (a c : ℤ)
    (hd : 0 < D) (ha : |a| < (A : ℤ))
    (hg : 2 * (K : ℤ)^2 * A * B *
      (|a*⌊D*α⌋ + B*⌊D*β⌋ - c*D| + A + B) ≤ D) :
    2 * (K : ℝ)^2 * A * B * |(a : ℝ)*α + B*β - c| ≤ 1 := by
  let x := ⌊D*α⌋
  let y := ⌊D*β⌋
  have g : 2 * (K : ℝ)^2 * A * B *
      (|a*(x : ℝ) + B*(y : ℝ) - c*(D : ℝ)| + A + B) ≤ D := by
    exact_mod_cast hg
  have frac (z : ℝ) : |z - ⌊z⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  have e1 : |(a : ℝ)*((D : ℝ)*α - x)| ≤ (A : ℝ) := by
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (frac _)) (by exact_mod_cast ha.le)
  have e2 : |(B : ℝ)*((D : ℝ)*β - y)| ≤ (B : ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (frac _)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < D by exact_mod_cast hd)
  have prod_abs (x : ℝ) : |x| * D = |x * D| := by
    rw [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ D from Nat.cast_nonneg D)]
  rw [one_mul,mul_assoc,prod_abs]
  apply le_trans _ g
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show ((a : ℝ)*α + B*β - c)*D =
    (a*(x : ℝ) + B*(y : ℝ) - c*(D : ℝ)) + a*(D*α-x) + B*(D*β-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add le_rfl e1)) e2)

theorem small_product (h : H1) (cover : H2) (α β : ℝ) (K : ℕ) (hk : 8 ≤ K) :
    ∃ n : ℕ, 0 < n ∧ (K : ℝ) * (n * distToNearestInt (n*α) * distToNearestInt (n*β)) ≤ 4 := by
  obtain ⟨D,hd,H⟩ := cover K hk
  obtain ⟨a,A,B,c,ha,hb,g|g⟩ := H ⌊D*α⌋ ⌊D*β⌋
  · exact transfer h α β K A B a c hk ha hb (unsnap α β D K A B a c hd ha g)
  · obtain ⟨n,hn,e⟩ := transfer h β α K A B a c hk ha hb (unsnap β α D K A B a c hd ha g)
    exact ⟨n,hn,by rwa [mul_right_comm (n : ℝ)]⟩

/-- Scaling the input reals turns a positive denominator into one past any cutoff. -/
theorem all_pairs
    (f : ∀ (α β : ℝ) (K : ℕ), 8 ≤ K →
      ∃ n : ℕ, 0 < n ∧ (K : ℝ) * (n * distToNearestInt (n*α) * distToNearestInt (n*β)) ≤ 4)
    (α β : ℝ) :
    atTop.liminf (fun n : ℕ => n * distToNearestInt (n*α) * distToNearestInt (n*β)) = 0 := by
  have nonneg (n : ℕ) : 0 ≤ (n : ℝ) * distToNearestInt (n*α) * distToNearestInt (n*β) :=
    mul_nonneg (mul_nonneg n.cast_nonneg (abs_nonneg _)) (abs_nonneg _)
  have freq (ε : ℝ) (he : 0 < ε) : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * distToNearestInt (n*α) * distToNearestInt (n*β) ≤ ε := by
    rw [frequently_atTop]
    intro N
    let M := N+1
    obtain ⟨K,hk⟩ := exists_nat_gt (max (8 : ℝ) (4*M/ε))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
    obtain ⟨n,hn,h⟩ := f (M*α) (M*β) K (by exact_mod_cast h₁.le)
    refine ⟨n*M,le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ hn),?_⟩
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < K by linarith)
    rw [Nat.cast_mul,mul_assoc (n : ℝ) _ α,mul_assoc (n : ℝ) _ β]
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M), (div_lt_iff₀ he).mp h₂]
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_)
    (le_liminf_of_le (IsCoboundedUnder.of_frequently_le (freq 1 one_pos))
      (Eventually.of_forall nonneg))
  rw [zero_add]
  exact liminf_le_of_frequently_le (freq ε he) (isBoundedUnder_of ⟨0,nonneg⟩)

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H2 := by
  intro h₁ h₂ α β _ _ _ _
  exact all_pairs (small_product h₁ h₂) α β

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2

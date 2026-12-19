import OMAReductions.R_oeis_a096537_R1

/-!
# Dominance of the linear term in the outer exponential of A096537
Credit: @sashaMSU

At level k write T for the tower and U for the tower starting one level
deeper. All comparisons are of coefficients, with sufficient height.
A level shift gains at least (k+n)/k in degree n. Conversely, when a > 0
we can graft a tree counted by U[b] into the first branch of a tree
counted by T[a], obtaining T[a] U[b] ≤ T[a+b]. This is implemented
directly by injecting summands in a polynomial product.

Together these estimates bound the self-convolution at level 2 by
a constant times the original coefficient. Two applications bound
the nonlinear remainder one degree lower than the linear term.
-/

namespace TowerBounds
open Polynomial Finset OMA.S_oeis_a096537

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe0aa3322911901b30d0ca83c686577aca54f5e/reductions/oeis-a096537.R1.lean
-- The following four nonnegativity lemmas are due to @tarnhold.
lemma coeff_nonneg_mul {p q : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (hq : ∀ i : ℕ, 0 ≤ q.coeff i) (r : ℕ) :
    0 ≤ (p * q).coeff r := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

lemma coeff_nonneg_pow {p : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (j r : ℕ) :
    0 ≤ (p ^ j).coeff r := by
  induction j generalizing r with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hp r

lemma coeff_expTrunc_nonneg (d : ℕ) {p : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (r : ℕ) :
    0 ≤ (OMA.S_oeis_a096537.expTrunc d p).coeff r := by
  rw [OMA.S_oeis_a096537.expTrunc, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hj : (0 : ℚ) ≤ (j.factorial : ℚ)⁻¹ := by positivity
  exact mul_nonneg hj (coeff_nonneg_pow hp j r)

lemma coeff_tower_nonneg (d m k r : ℕ) :
    0 ≤ (OMA.S_oeis_a096537.tower d m k).coeff r := by
  induction m generalizing k r with
  | zero =>
    rw [OMA.S_oeis_a096537.tower, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [OMA.S_oeis_a096537.tower]
    apply coeff_expTrunc_nonneg
    intro i
    cases i with
    | zero =>
      simp
    | succ i =>
      have hmul : ((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d m (k + 1) =
          (k : ℚ) • (Polynomial.X * OMA.S_oeis_a096537.tower d m (k + 1)) :=
        smul_mul_assoc (k : ℚ) Polynomial.X _
      rw [hmul, Polynomial.coeff_smul, Polynomial.coeff_X_mul, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg k) (ih (k + 1) i)

noncomputable def arg (k : ℕ) (p : ℚ[X]) := ((k : ℚ) • X) * p

lemma arg_zero (k : ℕ) (p : ℚ[X]) : (arg k p).coeff 0 = 0 := by
  simp [arg]

lemma arg_succ (k i : ℕ) (p : ℚ[X]) :
    (arg k p).coeff (i+1) = k * p.coeff i := by
  rw [arg, smul_mul_assoc, coeff_smul, coeff_X_mul, smul_eq_mul]

lemma arg_nn {p : ℚ[X]} (k : ℕ) (hp : ∀ i, 0 ≤ p.coeff i) (i : ℕ) :
    0 ≤ (arg k p).coeff i := by
  cases i with
  | zero => exact (arg_zero k p).ge
  | succ i => rw [arg_succ]; exact mul_nonneg (by positivity) (hp _)

lemma coeff_zero (d m k : ℕ) : (tower d m k).coeff 0 = 1 := by
  cases m with
  | zero => simp [tower]
  | succ m =>
    rw [tower,expTrunc,finsetSum_coeff,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [pow_succ]

lemma exp_comparison {p q : ℚ[X]} (d n : ℕ) (a b : ℚ)
    (h : ∀ j : ℕ, a * (p^j).coeff n ≤ b * (q^j).coeff n) :
    a * (expTrunc d p).coeff n ≤ b * (expTrunc d q).coeff n := by
  simp only [expTrunc,finsetSum_coeff,coeff_smul,smul_eq_mul,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm a, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h j) (by positivity)

lemma scale_mul {k i j : ℕ} (hk : 0 < k) {a b c d : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : ((k:ℚ)+i)*a ≤ k*c) (h2 : ((k:ℚ)+j)*b ≤ k*d) :
    ((k:ℚ)+(i+j:ℕ))*(a*b) ≤ k*(c*d) := by
  have hac : a ≤ c := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < k)
    nlinarith only [h1,mul_nonneg (Nat.cast_nonneg (α:=ℚ) i) ha]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h1 hb, mul_le_mul_of_nonneg_left h2 hc,
    mul_le_mul_of_nonneg_right hac (mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) hb)]

lemma scale_pow {p q : ℚ[X]} {k : ℕ} (hk : 0 < k)
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (n : ℕ) (h : ∀ i ≤ n, ((k:ℚ)+i)*p.coeff i ≤ k*q.coeff i) (j : ℕ) :
    ((k:ℚ)+n)*(p^j).coeff n ≤ k*(q^j).coeff n := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,pow_zero,coeff_one]
    split_ifs with he
    · subst n; simp
    · simp
  | succ j ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul, mul_sum, mul_sum]
    apply sum_le_sum
    rintro ⟨u,v⟩ huv
    have e : u+v=n := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    subst n
    exact scale_mul hk (coeff_nonneg_pow hp j u) (hp v) (coeff_nonneg_pow hq j u)
      (ih u fun i hi => h i (by omega)) (h v (by omega))

/-- The extra factor from changing k to k+1 telescopes along a path.
At a branch point, multiplying the estimates can only improve it. -/
lemma shift (d m l k n : ℕ) (hk : 0 < k) (hm : n ≤ m) (hl : n ≤ l) :
    ((k:ℚ)+n)*(tower d m k).coeff n ≤ k*(tower d l (k+1)).coeff n := by
  induction n using Nat.strong_induction_on generalizing m l k with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; simp [coeff_zero]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    simp only [tower]
    apply exp_comparison
    apply scale_pow hk (arg_nn k (coeff_tower_nonneg _ _ _))
      (arg_nn (k+1) (coeff_tower_nonneg _ _ _))
    intro i hi
    cases i with
    | zero => rw [arg_zero,arg_zero,mul_zero,mul_zero]
    | succ i =>
      rw [arg_succ,arg_succ]
      have h := ih i (by omega) m l (k+1) (by omega) (by omega) (by omega)
      push_cast at h ⊢
      nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) k)]

end TowerBounds

namespace TowerBounds
open Polynomial Finset OMA.S_oeis_a096537

lemma level_mono (d m l k n : ℕ) (hk : 0 < k) (hm : n ≤ m) (hl : n ≤ l) :
    (tower d m k).coeff n ≤ (tower d l (k+1)).coeff n := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < k)
  nlinarith only [shift d m l k n hk hm hl, mul_nonneg (Nat.cast_nonneg (α:=ℚ) n)
    (coeff_tower_nonneg d m k n)]

/-- Increase the size of one distinguished factor. When the original
coefficient is zero in degree zero the argument works also at that endpoint. -/
lemma move {p q : ℚ[X]} {a b : ℕ} {u : ℚ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (h : ∀ i ≤ a, q.coeff i * u ≤ q.coeff (i+b)) :
    (p*q).coeff a * u ≤ (p*q).coeff (a+b) := by
  rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
  have sub : range (a+1) ⊆ range (a+b+1) := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => mul_nonneg (hp i) (hq (a+b-i))))
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc, show a+b-i = a-i+b by omega]
  exact mul_le_mul_of_nonneg_left (h _ (by omega)) (hp i)

/-- The last factor of each nonconstant power carries the graft.
No factorial changes because its parent still has the same number of children. -/
lemma graft_at_level {d m k a b : ℕ} (ha : 0 < a)
    (h : ∀ t < a, (tower d m (k+1)).coeff t * (tower d m (k+1)).coeff b ≤
      (tower d m (k+1)).coeff (t+b)) :
    (tower d (m+1) k).coeff a * (tower d m (k+1)).coeff b ≤
      (tower d (m+1) k).coeff (a+b) := by
  let U := tower d m (k+1)
  let p := arg k U
  have hn := arg_nn k (coeff_tower_nonneg d m (k+1))
  have step (i : ℕ) (hi : i ≤ a) : p.coeff i * U.coeff b ≤ p.coeff (i+b) := by
    cases i with
    | zero => rw [show p.coeff 0 = 0 from arg_zero _ _,zero_mul]; exact hn _
    | succ i =>
      change (arg k U).coeff (i+1) * U.coeff b ≤ (arg k U).coeff (i+1+b)
      rw [show i+1+b=i+b+1 by omega,arg_succ,arg_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i (by omega)) (by positivity)
  have power (j : ℕ) : (p^j).coeff a * U.coeff b ≤ (p^j).coeff (a+b) := by
    cases j with
    | zero => simp [coeff_one,ha.ne']
    | succ j =>
      rw [pow_succ]
      exact move (coeff_nonneg_pow hn j) hn step
  change (expTrunc d p).coeff a * U.coeff b ≤ (expTrunc d p).coeff (a+b)
  rw [expTrunc,finsetSum_coeff,finsetSum_coeff,sum_mul]
  apply sum_le_sum
  intro j _
  rw [coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power j) (by positivity)

lemma graft (d m k a b : ℕ) (hk : 0 < k) (hm : a+b ≤ m) :
    (tower d m k).coeff a * (tower d m k).coeff b ≤ (tower d m k).coeff (a+b) := by
  induction m generalizing a k with
  | zero =>
    have : a = 0 := by omega
    rw [this,coeff_zero,one_mul,zero_add]
  | succ m ih =>
    by_cases hz : a = 0
    · rw [hz,coeff_zero,one_mul,zero_add]
    refine le_trans (mul_le_mul_of_nonneg_left
      (level_mono d (m+1) m k b hk (by omega) (by omega)) (coeff_tower_nonneg _ _ _ _)) ?_
    exact graft_at_level (by omega) (fun t ht => ih (k+1) t (by omega) (by omega))

lemma graft_strong (d m k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hm : a+b ≤ m) :
    ((k:ℚ)+b) * ((tower d m k).coeff a * (tower d m k).coeff b) ≤
      k * (tower d m k).coeff (a+b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := graft_at_level (d:=d) (m:=m) (k:=k) (b:=b) ha
    (fun t ht => graft d m (k+1) t b (by omega) (by omega))
  have s := shift d (m+1) m k b hk (by omega) (by omega)
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) k),
    mul_le_mul_of_nonneg_left s (coeff_tower_nonneg d (m+1) k a)]

end TowerBounds

namespace TowerBounds
open Polynomial Finset OMA.S_oeis_a096537

lemma middle {d m n : ℕ} (hm : n+2 ≤ m) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (tower d m 2).coeff (ij.1+1) * (tower d m 2).coeff (ij.2+1)) ≤
      4 * (tower d m 2).coeff (n+2) := by
  let T := tower d m 2
  have hp : (0:ℚ) < n+1 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  have hmid (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal n) :
      ((n:ℚ)+1) * (T.coeff (ij.1+1) * T.coeff (ij.2+1)) ≤ 4 * T.coeff (n+2) := by
    obtain ⟨i,j⟩ := ij
    have e : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h₁ := graft_strong d m 2 (i+1) (j+1) (by decide) (by omega) (by omega)
    have h₂ := graft_strong d m 2 (j+1) (i+1) (by decide) (by omega) (by omega)
    rw [show i+1+(j+1) = n+2 by omega] at h₁
    rw [show j+1+(i+1) = n+2 by omega] at h₂
    have er : (i:ℚ)+j=n := by exact_mod_cast e
    push_cast at h₁ h₂
    change ((n:ℚ)+1)*((tower d m 2).coeff (i+1)*(tower d m 2).coeff (j+1)) ≤ _
    change _ ≤ 4 * (tower d m 2).coeff (n+2)
    rw [← er]
    nlinarith only [h₁,h₂,mul_nonneg (coeff_tower_nonneg d m 2 (i+1))
      (coeff_tower_nonneg d m 2 (j+1))]
  refine (sum_le_sum hmid).trans ?_
  rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma convolution (d m n : ℕ) (hm : n ≤ m) :
    (tower d m 2 * tower d m 2).coeff n ≤ 6 * (tower d m 2).coeff n := by
  rw [coeff_mul]
  have hn := coeff_tower_nonneg d m 2 n
  match n with
  | 0 => simp [coeff_zero]
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_zero]
    linarith
  | n+2 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [coeff_zero,one_mul,mul_one]
    linarith only [middle (d:=d) hm]

/-- Pull a fixed number of factors out of the exponential. Replacing
1/(j+r)! by 1/j! gives a coefficientwise upper bound on the tail. -/
lemma tail_le {p : ℚ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (d r n : ℕ) :
    (∑ j ∈ range d, (((j+r).factorial : ℚ)⁻¹ * (p^(j+r)).coeff n)) ≤
      (p^r * expTrunc d p).coeff n := by
  rw [expTrunc,mul_sum,finsetSum_coeff]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ d)) ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [mul_smul_comm, coeff_smul, smul_eq_mul, add_comm j r,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (coeff_nonneg_mul
      (coeff_nonneg_pow hp _) (coeff_nonneg_pow hp _) _)
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.factorial_le (Nat.le_add_left _ _)
  · intro j _ _
    rw [mul_smul_comm,coeff_smul,smul_eq_mul]
    exact mul_nonneg (by positivity) (coeff_nonneg_mul (coeff_nonneg_pow hp _)
      (coeff_nonneg_pow hp _) _)

lemma first_estimate {p : ℚ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (d i : ℕ) :
    p.coeff (i+1) ≤ (expTrunc (d+1) p).coeff (i+1) ∧
    (expTrunc (d+1) p).coeff (i+1) ≤ (p * expTrunc (d+1) p).coeff (i+1) := by
  constructor
  · rw [expTrunc,finsetSum_coeff]
    have h := single_le_sum (f:=fun j : ℕ => (((j.factorial:ℚ)⁻¹ • (p^j)).coeff (i+1)))
      (s:=range (d+1+1)) (fun j _ => by
        rw [coeff_smul,smul_eq_mul]
        exact mul_nonneg (by positivity) (coeff_nonneg_pow hp j _))
      (mem_range.mpr (by omega : 1 < d+1+1))
    simpa using h
  · have h := tail_le hp (d+1) 1 (i+1)
    rw [pow_one] at h
    refine le_trans ?_ h
    simp only [expTrunc,finsetSum_coeff,coeff_smul,smul_eq_mul]
    rw [sum_range_succ']
    simp [coeff_one]

end TowerBounds

namespace TowerBounds
open Polynomial Finset OMA.S_oeis_a096537

lemma linear (d m k i : ℕ) :
    k * (tower (d+1) m (k+1)).coeff i ≤ (tower (d+1) (m+1) k).coeff (i+1) := by
  rw [tower, ← arg_succ]
  exact (first_estimate (arg_nn k (coeff_tower_nonneg _ _ _)) d i).1

lemma positive (d m k i : ℕ) (hk : 0 < k) (hm : i ≤ m) :
    0 < (tower (d+1) m k).coeff i := by
  induction i generalizing m k with
  | zero => rw [coeff_zero]; exact one_pos
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact lt_of_lt_of_le (mul_pos (by positivity) (ih m (k+1) (by omega) (by omega)))
      (linear d m k i)

lemma outer (d m i : ℕ) :
    (tower (d+1) (m+1) 1).coeff (i+1) ≤
      (tower (d+1) m 2 * tower (d+1) (m+1) 1).coeff i := by
  have h := (first_estimate (arg_nn 1 (coeff_tower_nonneg (d+1) m 2)) d i).2
  rw [show arg 1 (tower (d+1) m 2) = X * tower (d+1) m 2 by simp [arg],
    mul_assoc,coeff_X_mul] at h
  simpa only [tower,Nat.cast_one,one_smul] using h

lemma outer_le (d m i : ℕ) (hm : i ≤ m) :
    (tower (d+1) (m+1) 1).coeff (i+1) ≤ 6 * (tower (d+1) m 2).coeff i := by
  refine (outer d m i).trans (le_trans ?_ (convolution _ _ _ hm))
  rw [coeff_mul,coeff_mul]
  refine sum_le_sum ?_
  rintro ⟨u,v⟩ huv
  have h : u+v=i := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  exact mul_le_mul_of_nonneg_left (level_mono _ _ _ 1 v (by decide) (by omega) (by omega))
    (coeff_tower_nonneg _ _ _ _)

/-- Splitting off the endpoint of the convolution leaves an error
controlled by two applications of the level-two convolution bound. -/
lemma upper (d m i : ℕ) (hm : i ≤ m) :
    (tower (d+1) (m+1) 1).coeff (i+1+1) ≤
      (tower (d+1) m 2).coeff (i+1) + 36 * (tower (d+1) m 2).coeff i := by
  refine (outer d m (i+1)).trans ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ', coeff_zero,mul_one]
  apply add_le_add le_rfl
  let A := tower (d+1) m 2
  refine le_trans (b:=6 * (A*A).coeff i) ?_ ?_
  · rw [coeff_mul,mul_sum]
    refine sum_le_sum ?_
    rintro ⟨u,v⟩ huv
    have h : u+v=i := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (outer_le d m v (by omega)) (coeff_tower_nonneg _ _ _ _)
  · change 6 * (A*A).coeff i ≤ 36 * A.coeff i
    linarith only [show (A*A).coeff i ≤ 6 * A.coeff i from convolution _ _ _ hm]

lemma growth (d i : ℕ) :
    ((i:ℚ)+2) * (tower (d+1) (i+1) 2).coeff i ≤ (tower (d+1) (i+1) 2).coeff (i+1) := by
  rw [add_comm]
  simpa using (shift (d+1) (i+1) i 2 i (by decide) (by omega) le_rfl).trans (linear d i 2 i)

lemma bounds (n : ℕ) (hn : 0 < n) :
    let a : ℝ := ((tower (n+1) n 2).coeff n : ℚ)
    let b : ℝ := ((tower (n+1) (n+1) 1).coeff (n+1) : ℚ)
    1 - 36 / (n+1:ℝ) ≤ a/b ∧ a/b ≤ 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := (tower (i+1+1) (i+1) 2).coeff (i+1)
  let b := (tower (i+1+1) (i+1+1) 1).coeff (i+1+1)
  have hlo : a ≤ b := by simpa [a,b] using linear (i+1) (i+1) 1 (i+1)
  have hhi : ((i:ℚ)+2)*(b-a) ≤ 36*b := by
    have h := upper (i+1) (i+1) i (by omega)
    change b ≤ a + 36 * _ at h
    nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ i+2 by positivity),
      growth (i+1) i,hlo]
  have hb : (0:ℝ) < b := by
    exact_mod_cast (show 0 < b from positive _ _ _ _ (by decide) le_rfl)
  have hhi' : ((i:ℝ)+2)*((b:ℝ)-a) ≤ 36*b := by exact_mod_cast hhi
  constructor
  · rw [le_div_iff₀ hb, Nat.cast_succ,add_assoc,one_add_one_eq_two]
    field_simp
    linarith only [hhi']
  · apply (div_le_one hb).mpr
    exact_mod_cast hlo

end TowerBounds

open Filter TowerBounds in
theorem OMA.solution : OMA.R_oeis_a096537_R1.H1 := by
  have hz : Tendsto (fun n : ℕ => 36 / ((n:ℝ)+1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 36
  have hl : Tendsto (fun n : ℕ => 1 - 36 / ((n:ℝ)+1)) atTop (nhds 1) := by
    simpa using hz.const_sub 1
  unfold OMA.R_oeis_a096537_R1.H1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds n hn).2

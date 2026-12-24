import OMAStatements.S_mo_488609
import Mathlib

/-!
Proof of the four recursions for the Stirling numbers of both kinds conjectured in
MathOverflow question 488609.

Write `c n k` for the unsigned Stirling numbers of the first kind and `S n k` for those of the
second kind, put `j = i + 2`, and multiply through by `n - k`. Using
`binomial(-k, j) * (-1)^j = binomial(k + j - 1, j)` (lemma `gchoose_neg`), the four claims become

1. `sum_i binomial(k+i+1, i+2) * c n (k+i+1) = (n - k) * c n k`,
2. `sum_{i+m=n-1} i! * binomial(n, i+2) * c m k = (n - k) * c n k`,
3. `sum_i (-1)^i * i! * binomial(k+i+1, i+2) * S n (k+i+1) = (n - k) * S n k`,
4. `sum_{i+m=n-1} (-1)^i * binomial(n, i+2) * S m k = (n - k) * S n k`,

where the sums may be extended over all indices because the extra terms vanish.
We prove (1) and (3) together by induction along a row, and (2) and (4) together
by summing along an antidiagonal. The coefficient in the Stirling recurrence is
`a * n + (1-a) * (k+1)`, with `a = 1` for the first kind and `a = 0` for the second.

Source: https://mathoverflow.net/questions/488609 and https://math.stackexchange.com/questions/5088744
Earlier Lean proof: #60473.
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_488609

open Finset

/-- The common recurrence and boundary values needed for both sums. -/
private structure StirlingRec (T : ℕ → ℕ → ℚ) (a : ℚ) : Prop where
  zero : ∀ n : ℕ, T (n + 1) 0 = 0
  above : ∀ {n k : ℕ}, n < k → T n k = 0
  step : ∀ n k : ℕ, T (n + 1) (k + 1) =
    (a * n + (1 - a) * ((k : ℚ) + 1)) * T n (k + 1) + T n k

private lemma first_rec : StirlingRec (fun n k => (Nat.stirlingFirst n k : ℚ)) 1 := by
  constructor
  · intro n; simp
  · intro n k h; simp [Nat.stirlingFirst_eq_zero_of_lt h]
  · intro n k; simp [Nat.stirlingFirst_succ_succ]

private lemma second_rec : StirlingRec (fun n k => (Nat.stirlingSecond n k : ℚ)) 0 := by
  constructor
  · intro n; simp
  · intro n k h; simp [Nat.stirlingSecond_eq_zero_of_lt h]
  · intro n k; simp [Nat.stirlingSecond_succ_succ]

/-- Pascal's rule, in the rationals. -/
lemma pascal (a b : ℕ) :
    ((a + 1).choose (b + 1) : ℚ) = (a.choose b : ℚ) + (a.choose (b + 1) : ℚ) := by
  rw [Nat.choose_succ_succ']; push_cast; ring

lemma choose_two_succ (k : ℕ) : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]

/-- A sum over `2 ≤ j ≤ d + 1` as a sum over `i < d`, with `j = i + 2`. -/
lemma sum_Icc_two (F : ℕ → ℚ) (d : ℕ) :
    ∑ j ∈ Icc 2 (d + 1), F j = ∑ i ∈ range d, F (i + 2) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- The generalized binomial coefficient at a negative integer. -/
lemma gchoose_neg (k j : ℕ) :
    gchoose (-((k + 1 : ℕ) : ℤ)) j = (-1) ^ j * ((k + j).choose j : ℚ) := by
  induction j with
  | zero => simp [gchoose]
  | succ j ih =>
    have hstep : gchoose (-((k + 1 : ℕ) : ℤ)) (j + 1) =
        gchoose (-((k + 1 : ℕ) : ℤ)) j * (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) - (j : ℚ)) /
          ((j : ℚ) + 1) := by
      unfold gchoose
      rw [prod_range_succ, Nat.factorial_succ]
      have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    have hc : ((k + (j + 1)).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
        ((k : ℚ) + j + 1) * ((k + j).choose j : ℚ) := by
      have h2 := Nat.add_one_mul_choose_eq (k + j) j
      have h3 : ((k + j + 1 : ℕ) : ℚ) * ((k + j).choose j : ℚ) =
          ((k + j + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast h2
      rw [show k + (j + 1) = k + j + 1 from by omega]
      push_cast at h3
      linear_combination -h3
    have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    rw [hstep, ih, div_eq_iff hj1, pow_succ]
    push_cast
    linear_combination ((-1 : ℚ) ^ j) * hc

/-- The weight in the first identity. -/
def w1 (k i : ℕ) : ℚ := ((k + i + 1).choose (i + 2) : ℚ)

lemma w1_zero_left (i : ℕ) : w1 0 i = 0 := by
  unfold w1; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma w1_step (k i : ℕ) : w1 (k + 1) (i + 1) = w1 (k + 1) i + w1 k (i + 1) := by
  unfold w1
  rw [show k + 1 + (i + 1) + 1 = (k + 1 + i + 1) + 1 from by omega,
    show k + (i + 1) + 1 = k + 1 + i + 1 from by omega,
    show i + 1 + 2 = (i + 2) + 1 from by omega]
  exact pascal _ _

lemma w1_zero_right (k : ℕ) : w1 (k + 1) 0 = w1 k 0 + ((k : ℚ) + 1) := by
  unfold w1
  simp only [Nat.add_zero, Nat.zero_add]
  rw [choose_two_succ]; push_cast; ring

/-- The weight in the third identity. -/
def w3 (k i : ℕ) : ℚ := (-1) ^ i * (i.factorial : ℚ) * ((k + i + 1).choose (i + 2) : ℚ)

lemma w3_zero_left (i : ℕ) : w3 0 i = 0 := by
  unfold w3; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma w3_step (k i : ℕ) : ((i : ℚ) + 1) * w3 (k + 1) i + w3 (k + 1) (i + 1) = w3 k (i + 1) := by
  unfold w3
  rw [show k + 1 + (i + 1) + 1 = (k + 1 + i + 1) + 1 from by omega,
    show k + (i + 1) + 1 = k + 1 + i + 1 from by omega,
    show i + 1 + 2 = (i + 2) + 1 from by omega, pascal (k + 1 + i + 1) (i + 2),
    Nat.factorial_succ, pow_succ]
  push_cast; ring

lemma w3_zero_right (k : ℕ) : w3 (k + 1) 0 = w3 k 0 + ((k : ℚ) + 1) := by
  have h : ∀ a : ℕ, w3 a 0 = w1 a 0 := by intro a; simp [w3, w1]
  rw [h, h, w1_zero_right]

/-- The identities summing across a single row of the Stirling triangle. -/
private lemma row_sum {T : ℕ → ℕ → ℚ} {a : ℚ} (recT : StirlingRec T a)
    (w : ℕ → ℕ → ℚ) (hleft : ∀ i, w 0 i = 0)
    (hright : ∀ k, w (k + 1) 0 = w k 0 + ((k : ℚ) + 1))
    (hstep : ∀ k i, w (k + 1) (i + 1) =
      (a - (1 - a) * ((i : ℚ) + 1)) * w (k + 1) i + w k (i + 1)) :
    ∀ n k N : ℕ, n ≤ N + k →
      ∑ i ∈ range N, w k i * T n (k + i + 1) = ((n : ℚ) - k) * T n k := by
  intro n
  induction n with
  | zero =>
    intro k N _
    have hz : ∀ i ∈ range N, w k i * T 0 (k + i + 1) = 0 :=
      fun i _ => by rw [recT.above (by omega : 0 < k + i + 1), mul_zero]
    rw [sum_eq_zero hz]
    cases k with
    | zero => simp
    | succ k => rw [recT.above (by omega : 0 < k + 1), mul_zero]
  | succ n ih =>
    intro k N h
    cases k with
    | zero => simp [hleft, recT.zero]
    | succ k =>
      cases N with
      | zero =>
        rw [range_zero, sum_empty]
        rcases Nat.lt_or_ge n k with hlt | hge
        · rw [recT.above (by omega : n + 1 < k + 1), mul_zero]
        · have hnk : n = k := by omega
          subst n; ring
      | succ N =>
        have ihA := ih (k + 1) N (by omega)
        have ihB := ih k (N + 1) (by omega)
        rw [sum_range_succ'] at ihB
        have hz : T n (k + 1 + N + 1) = 0 := recT.above (by omega)
        let b (i : ℕ) := a * n + (1 - a) * ((k : ℚ) + 1 + i + 1)
        let c := a * ((n : ℚ) + 1) + (1 - a) * ((k : ℚ) + 1)
        have expand : ∀ i ∈ range (N + 1),
            w (k + 1) i * T (n + 1) (k + 1 + i + 1) =
              b i * (w (k + 1) i * T n (k + 1 + i + 1)) +
                w (k + 1) i * T n (k + 1 + i) := by
          intro i _
          rw [recT.step]
          unfold b
          push_cast
          ring
        have shift : ∀ i ∈ range N,
            w (k + 1) (i + 1) * T n (k + 1 + (i + 1)) =
              c * (w (k + 1) i * T n (k + 1 + i + 1)) +
                w k (i + 1) * T n (k + (i + 1) + 1) -
                b i * (w (k + 1) i * T n (k + 1 + i + 1)) := by
          intro i _
          rw [hstep, show k + 1 + (i + 1) = k + 1 + i + 1 by omega,
            show k + (i + 1) + 1 = k + 1 + i + 1 by omega]
          unfold b c
          ring
        rw [sum_congr rfl expand, sum_add_distrib, sum_range_succ, sum_range_succ', hz,
          sum_congr rfl shift, sum_sub_distrib, sum_add_distrib, ← mul_sum, ihA, recT.step n k,
          hright]
        simp only [Nat.add_zero] at ihB ⊢
        unfold c
        push_cast
        linear_combination ihB

/-- The other pair of identities, summed along i + m = N. -/
private lemma diagonal_sum {T : ℕ → ℕ → ℚ} {a : ℚ} (recT : StirlingRec T a)
    (f : ℕ → ℚ) (hf : f 0 = 1)
    (hstep : ∀ i : ℕ, f (i + 1) = (a * ((i : ℚ) + 1) - (1 - a)) * f i) :
    ∀ N k : ℕ, ∑ p ∈ antidiagonal N, f p.1 * ((N + 1).choose (p.1 + 2) : ℚ) * T p.2 k =
      ((N : ℚ) + 1 - k) * T (N + 1) k := by
  have hk0 : ∀ N : ℕ, ∑ p ∈ antidiagonal N, f p.1 *
      ((N + 1).choose (p.1 + 2) : ℚ) * T p.2 0 = 0 := by
    intro N
    apply sum_eq_zero
    rintro ⟨i, m⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    cases m with
    | zero => rw [Nat.choose_eq_zero_of_lt (by omega : N + 1 < i + 2)]; simp
    | succ m => rw [recT.zero, mul_zero]
  intro N
  induction N with
  | zero =>
    intro k
    cases k with
    | zero => rw [hk0, recT.zero, mul_zero]
    | succ k =>
      rw [Finset.Nat.antidiagonal_zero, sum_singleton]
      dsimp only
      rw [recT.above (by omega : 0 < k + 1), mul_zero]
      cases k with
      | zero => simp
      | succ k => rw [recT.above (by omega : 0 + 1 < k + 1 + 1), mul_zero]
  | succ N ih =>
    intro k
    cases k with
    | zero => rw [hk0, recT.zero, mul_zero]
    | succ k =>
      -- Pascal splits the summand into two sums. Shift opposite coordinates
      -- so that on i + m = N their combined coefficient is constant.
      have splitChoose (i : ℕ) : ((N + 1 + 1).choose (i + 2) : ℚ) =
          ((N + 1).choose (i + 1) : ℚ) + ((N + 1).choose (i + 2) : ℚ) :=
        pascal _ (i + 1)
      have expand :
          ∑ p ∈ antidiagonal (N + 1), f p.1 * ((N + 1 + 1).choose (p.1 + 2) : ℚ) *
              T p.2 (k + 1) =
            ((N : ℚ) + 1) * T (N + 1) (k + 1) +
            ((a * ((N : ℚ) + 1) + (1 - a) * k) *
              (∑ p ∈ antidiagonal N, f p.1 * ((N + 1).choose (p.1 + 2) : ℚ) * T p.2 (k + 1)) +
               ∑ p ∈ antidiagonal N, f p.1 * ((N + 1).choose (p.1 + 2) : ℚ) * T p.2 k) := by
        conv_lhs => simp only [splitChoose, mul_add, add_mul]
        rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ']
        dsimp only
        rw [Nat.choose_eq_zero_of_lt (by omega : N + 1 < N + 1 + 2)]
        simp only [hf, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
          mul_zero, zero_mul, zero_add, one_mul]
        rw [add_assoc]
        congr 1
        rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        have hN : (p.1 : ℚ) + (p.2 : ℚ) = (N : ℚ) := by
          exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [hstep, recT.step, ← hN]
        ring
      rw [expand, ih (k + 1), ih k, recT.step (N + 1) k]
      push_cast
      ring

/-- Passing from the truncated sum over `i < N + 1 - k` to the sum over all pairs. -/
lemma sum_trunc (N k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ → ℚ) (hg : ∀ i m, m < k → g i m = 0) :
    ∑ i ∈ range (N + 1 - k), g i (N + 1 - (i + 2) + 1) = ∑ p ∈ antidiagonal N, g p.1 p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i m => g i m) N]
  have hsub : range (N + 1 - k) ⊆ range (N + 1) := range_mono (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show N + 1 - (i + 2) + 1 = N - i from by omega]
  · intro i hi hni
    rw [mem_range] at hi hni
    exact hg i (N - i) (by omega)

end OMA.S_mo_488609

open OMA.S_mo_488609 in
theorem OMA.solution : type_of% @OMA.S_mo_488609.main := by
  intro n k hk hkn
  have hne : (n : ℚ) - (k : ℚ) ≠ 0 := by
    have hlt : (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  have key : ∀ x s : ℚ, s = ((n : ℚ) - (k : ℚ)) * x → x = 1 / ((n : ℚ) - (k : ℚ)) * s := by
    intro x s hs; rw [hs]; field_simp
  have hsq : ∀ i : ℕ, ((-1 : ℚ) ^ (i + 2)) * (-1) ^ (i + 2) = 1 := by
    intro i; rw [← mul_pow]; norm_num
  have hsg : ∀ i : ℕ, ((-1 : ℚ) ^ (i + 2)) = (-1) ^ i := by
    intro i; rw [pow_add]; norm_num
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have aux1 := row_sum first_rec w1 w1_zero_left w1_zero_right (by
    intro k i; simp [w1_step])
  have aux3 := row_sum second_rec w3 w3_zero_left w3_zero_right (by
    intro k i; linear_combination w3_step k i)
  have aux2 := diagonal_sum first_rec (fun i => (i.factorial : ℚ)) (by simp) (by
    intro i; simp [Nat.factorial_succ])
  have aux4 := diagonal_sum second_rec (fun i => (-1 : ℚ) ^ i) (by simp) (by
    intro i; rw [pow_succ]; ring)
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
  · rw [sum_Icc_two, ← aux1 (N + 1) (k + 1) (N + 1 - (k + 1)) (by omega)]
    apply Finset.sum_congr rfl
    intro i _
    rw [gchoose_neg, show k + 1 + (i + 2) - 1 = k + 1 + i + 1 from by omega]
    unfold w1
    rw [show k + (i + 2) = k + 1 + i + 1 from by omega]
    linear_combination (((k + 1 + i + 1).choose (i + 2) : ℚ) *
      (Nat.stirlingFirst (N + 1) (k + 1 + i + 1) : ℚ)) * hsq i
  · have h2 := aux2 N (k + 1)
    rw [← sum_trunc N (k + 1) (by omega)
      (fun i m => (i.factorial : ℚ) * ((N + 1).choose (i + 2) : ℚ) *
        (Nat.stirlingFirst m (k + 1) : ℚ))
      (fun i m hm => by
        show (i.factorial : ℚ) * ((N + 1).choose (i + 2) : ℚ) *
          (Nat.stirlingFirst m (k + 1) : ℚ) = 0
        rw [Nat.stirlingFirst_eq_zero_of_lt hm]; simp)] at h2
    rw [sum_Icc_two]
    push_cast at h2 ⊢
    simpa using h2
  · rw [sum_Icc_two, ← aux3 (N + 1) (k + 1) (N + 1 - (k + 1)) (by omega)]
    apply Finset.sum_congr rfl
    intro i _
    rw [gchoose_neg, show k + 1 + (i + 2) - 1 = k + 1 + i + 1 from by omega,
      show i + 2 - 2 = i from by omega]
    unfold w3
    rw [show k + (i + 2) = k + 1 + i + 1 from by omega, hsg]
    ring
  · have h4 := aux4 N (k + 1)
    rw [← sum_trunc N (k + 1) (by omega)
      (fun i m => (-1 : ℚ) ^ i * ((N + 1).choose (i + 2) : ℚ) *
        (Nat.stirlingSecond m (k + 1) : ℚ))
      (fun i m hm => by
        show (-1 : ℚ) ^ i * ((N + 1).choose (i + 2) : ℚ) *
          (Nat.stirlingSecond m (k + 1) : ℚ) = 0
        rw [Nat.stirlingSecond_eq_zero_of_lt hm]; simp)] at h4
    rw [sum_Icc_two]
    push_cast at h4 ⊢
    rw [← h4]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsg]; ring

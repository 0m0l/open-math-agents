import OMAStatements.S_mo_218758
import Mathlib

open OMA.S_mo_218758 Filter Topology

namespace OMA_H_S

lemma bounds (a b : ℝ) (hb : 0 < b) (h : b ≤ a) (n : ℕ) :
    b ≤ agmB a b n ∧ agmB a b n ≤ agmA a b n ∧ agmA a b n ≤ a := by
  induction n with
  | zero => exact ⟨le_refl _, h, le_refl _⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have eA : agmA a b (n+1) = (agmA a b n + agmB a b n)/2 := rfl
    have eB : agmB a b (n+1) = Real.sqrt (agmA a b n * agmB a b n) := rfl
    have hB : 0 ≤ agmB a b n := by linarith
    have hA : 0 ≤ agmA a b n := by linarith
    have g1 : agmB a b n ≤ Real.sqrt (agmA a b n * agmB a b n) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have g2 : Real.sqrt (agmA a b n * agmB a b n) ≤ (agmA a b n + agmB a b n)/2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg (agmA a b n - agmB a b n)]
    rw [eA, eB]
    exact ⟨le_trans h1 g1, g2, by linarith⟩

lemma step (a b : ℝ) (hb : 0 < b) (h : b ≤ a) (n : ℕ) :
    agmB a b n ≤ agmB a b (n+1) ∧ agmA a b (n+1) ≤ agmA a b n ∧
    agmA a b (n + 1) - agmB a b (n + 1) ≤ (agmA a b n - agmB a b n) ^ 2 / (8 * b) ∧
    agmA a b (n + 1) ^ 2 - agmB a b (n + 1) ^ 2 = ((agmA a b n - agmB a b n) / 2) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := bounds a b hb h n
  have eA : agmA a b (n+1) = (agmA a b n + agmB a b n)/2 := rfl
  have eB : agmB a b (n+1) = Real.sqrt (agmA a b n * agmB a b n) := rfl
  have hB : 0 ≤ agmB a b n := by linarith
  have hA : 0 ≤ agmA a b n := by linarith
  refine ⟨?_, by rw [eA]; linarith, ?_, ?_⟩
  · rw [eB]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [eA, eB, Real.sqrt_mul hA, le_div_iff₀ (by linarith)]
    have x2 := Real.sq_sqrt hA
    have y2 := Real.sq_sqrt hB
    have hx : Real.sqrt b ≤ Real.sqrt (agmA a b n) := Real.sqrt_le_sqrt (by linarith)
    have hy : Real.sqrt b ≤ Real.sqrt (agmB a b n) := Real.sqrt_le_sqrt h1
    have z2 := Real.sq_sqrt hb.le
    have z0 := Real.sqrt_nonneg b
    generalize Real.sqrt (agmA a b n) = x at *
    generalize Real.sqrt (agmB a b n) = y at *
    generalize Real.sqrt b = z at *
    rw [← x2, ← y2, ← z2]
    have k : 4 * z^2 ≤ (x+y)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg (x-y))]
  · rw [eA, eB, Real.sq_sqrt (mul_nonneg hA hB)]; ring

lemma quad (a b : ℝ) (hb : 0 < b) (h : b ≤ a) (n : ℕ) :
    (agmA a b n - agmB a b n) / (8 * b) ≤ ((a - b) / (8 * b)) ^ (2 ^ n) := by
  induction n with
  | zero => simp [agmA, agmB, agmPair]
  | succ n ih =>
    have h8 : (0:ℝ) < 8*b := by linarith
    have h0 : 0 ≤ (agmA a b n - agmB a b n) / (8 * b) :=
      div_nonneg (by linarith [(bounds a b hb h n).2.1]) h8.le
    rw [pow_succ, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ h0 ih 2)
    rw [div_pow, div_le_iff₀ h8]
    refine le_trans (step a b hb h n).2.2.1 (le_of_eq ?_)
    field_simp

noncomputable def F (n : ℕ) : ℝ := ∏ j ∈ Finset.range (n+1), ((2*j+1 : ℕ) : ℝ)
noncomputable def S (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ)

lemma Fs (n : ℕ) : F (n+1) = F n * (2*(n:ℝ)+3) := by
  unfold F; rw [Finset.prod_range_succ]; push_cast; ring
lemma Ss (n : ℕ) : S (n+1) = S n + (-1)^(n+1) / (2*(n:ℝ)+3) := by
  unfold S; rw [Finset.sum_range_succ]; push_cast; ring

lemma PQ (n : ℕ) : brounckerP 1 n = F n ∧ brounckerQ 1 n = F n * S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [brounckerP, brounckerQ, F, S]
  | one =>
    simp [brounckerP, brounckerQ, F, S, Finset.sum_range_succ, Finset.prod_range_succ]
    norm_num
  | more n h1 h2 =>
    have e3 : (2*(n:ℝ)+3) ≠ 0 := by positivity
    have e5 : (2*(n:ℝ)+5) ≠ 0 := by positivity
    have c : (2*((n+1 : ℕ):ℝ)+3) = 2*(n:ℝ)+5 := by push_cast; ring
    constructor
    · rw [brounckerP, h1.1, h2.1, Fs (n+1), Fs n, c]; push_cast; ring
    · rw [brounckerQ, h1.2, h2.2, Fs (n+1), Ss (n+1), Fs n, Ss n, c]
      push_cast
      rw [pow_succ (-1 : ℝ) (n+1), pow_succ (-1 : ℝ) n]
      field_simp
      ring

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_218758.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hb h
    constructor
    · intro n
      have s := step a b hb h n
      exact ⟨(bounds a b hb h n).1, s.1, (bounds a b hb h (n+1)).2.1, s.2.1, (bounds a b hb h n).2.2,
        s.2.2.1, quad a b hb h n, s.2.2.2⟩
    · have hA : Antitone (agmA a b) := antitone_nat_of_succ_le (fun n => (step a b hb h n).2.1)
      have hB : Monotone (agmB a b) := monotone_nat_of_le_succ (fun n => (step a b hb h n).1)
      have bA : BddBelow (Set.range (agmA a b)) := ⟨b, by
        rintro _ ⟨n, rfl⟩; exact le_trans (bounds a b hb h n).1 (bounds a b hb h n).2.1⟩
      have bB : BddAbove (Set.range (agmB a b)) := ⟨a, by
        rintro _ ⟨n, rfl⟩; exact le_trans (bounds a b hb h n).2.1 (bounds a b hb h n).2.2⟩
      obtain ⟨L, tA⟩ : ∃ L, Tendsto (agmA a b) atTop (𝓝 L) := ⟨_, tendsto_atTop_ciInf hA bA⟩
      obtain ⟨M, tB⟩ : ∃ M, Tendsto (agmB a b) atTop (𝓝 M) := ⟨_, tendsto_atTop_ciSup hB bB⟩
      have e : L = (L+M)/2 :=
        tendsto_nhds_unique (tA.comp (tendsto_add_atTop_nat 1)) ((tA.add tB).div_const 2)
      have hML : M = L := by linarith
      rw [hML] at tB
      refine ⟨L, ?_, ?_, tA, tB, ?_, ?_⟩
      · exact ge_of_tendsto' tA (fun n => le_trans (bounds a b hb h n).1 (bounds a b hb h n).2.1)
      · exact le_of_tendsto' tA (fun n => (bounds a b hb h n).2.2)
      · have e1 : ∀ n, agmPair ((a + b) / 2) (Real.sqrt (a * b)) n = agmPair a b (n+1) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [agmPair, ih]; rfl
        refine (tA.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
        simp only [Function.comp, agmA, e1]
      · intro c hc
        have e2 : ∀ n, agmPair (c*a) (c*b) n = (c * agmA a b n, c * agmB a b n) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [agmPair, ih]
            have eA : agmA a b (n+1) = (agmA a b n + agmB a b n)/2 := rfl
            have eB : agmB a b (n+1) = Real.sqrt (agmA a b n * agmB a b n) := rfl
            rw [eA, eB]
            refine Prod.ext (by simp only; ring) ?_
            simp only
            rw [show c * agmA a b n * (c * agmB a b n) = c^2 * (agmA a b n * agmB a b n) by ring,
              Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
        refine (tA.const_mul c).congr (fun n => ?_)
        show _ = (agmPair (c*a) (c*b) n).1
        rw [e2]
  · intro x n
    induction n with
    | zero => simp [brounckerP, brounckerQ]; ring
    | succ n ih =>
      rw [Finset.prod_range_succ, brounckerP, brounckerQ, pow_succ]
      have c : ((2*(n+1)+1 : ℕ) : ℝ) = ((2*n+3 : ℕ) : ℝ) := by push_cast; ring
      rw [c]
      linear_combination (-((2*n+3 : ℕ) : ℝ)^2) * ih
  · have key : ∀ n : ℕ, brounckerP 1 n / brounckerQ 1 n = (S n)⁻¹ := by
      intro n
      have hF : F n ≠ 0 := by
        unfold F; exact Finset.prod_ne_zero_iff.2 (fun j _ => by positivity)
      rw [(PQ n).1, (PQ n).2, div_mul_cancel_left₀ hF]
    refine ⟨key, ?_⟩
    have t : Tendsto S atTop (𝓝 (Real.pi/4)) := by
      refine (Real.tendsto_sum_pi_div_four.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
      unfold S
      simp only [Function.comp]
      push_cast
      rfl
    have t2 := t.inv₀ (by positivity)
    rw [inv_div] at t2
    exact t2.congr (fun n => (key n).symm)
  · intro n hn
    refine ⟨(-1)^(n+1) * 2^(2*n-1) * bernoulli (2*n) / (Nat.factorial (2*n) : ℚ), ?_⟩
    rw [riemannZeta_two_mul_nat (by omega)]
    push_cast
    ring

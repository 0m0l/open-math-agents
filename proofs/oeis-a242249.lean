import OMAStatements.S_oeis_a242249
import Mathlib

namespace OMA.S_oeis_a242249_Proof

open Filter Topology

private noncomputable def B (n : ℕ) : ℝ :=
  ((n : ℝ) ^ (n - 1)) / (Nat.factorial n : ℝ)

private lemma B_pos {n : ℕ} (hn : 1 ≤ n) : 0 < B n := by
  unfold B
  positivity

private lemma B_one : B 1 = 1 := by
  simp [B]

private lemma finite_diff_succ (m : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℝ) * g k =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * (g (k + 1) - g k) := by
  have h1 :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * (g (k + 1) - g k) =
        (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g (k + 1)) -
        (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  rw [Finset.sum_range_succ']
  have hlast :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1 - (k + 1)) * (Nat.choose (m + 1) (k + 1) : ℝ) * g (k + 1) =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * ((Nat.choose m k : ℝ) + (Nat.choose m (k + 1) : ℝ)) * g (k + 1)) +
          (-1 : ℝ) ^ 0 * (Nat.choose (m + 1) (m + 1) : ℝ) * g (m + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (Nat.choose (m + 1) (k + 1) : ℝ) = (Nat.choose m k : ℝ) + (Nat.choose m (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m k
      rw [Nat.succ_sub_succ, hc]
    · simp
  rw [hlast]
  have hsplit :
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * ((Nat.choose m k : ℝ) + (Nat.choose m (k + 1) : ℝ)) * g (k + 1) =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g (k + 1)) +
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (Nat.choose m (k + 1) : ℝ) * g (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit]
  have hA :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g (k + 1) =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g (k + 1)) +
          (-1 : ℝ) ^ 0 * (Nat.choose m m : ℝ) * g (m + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have hB :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * g k =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℝ) * g (k + 1)) +
          (-1 : ℝ) ^ m * (Nat.choose m 0 : ℝ) * g 0 := by
    rw [Finset.sum_range_succ']
    simp
  rw [hA, hB]
  have hneg :
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (Nat.choose m (k + 1) : ℝ) * g (k + 1) =
        - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℝ) * g (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have heq : m - k = (m - (k + 1)) + 1 := by omega
    rw [heq, pow_succ]
    ring
  rw [hneg]
  simp [pow_succ]
  ring

private lemma finite_diff_pow_eq_zero :
    ∀ m d : ℕ, d < m → ∀ x : ℝ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * (x + (k : ℝ)) ^ d = 0 := by
  intro m
  induction m with
  | zero =>
    intro d hd
    omega
  | succ m ih =>
    intro d hd x
    rw [finite_diff_succ]
    have hdiff : ∀ k : ℕ, (x + ((k + 1 : ℕ) : ℝ)) ^ d - (x + (k : ℝ)) ^ d =
        ∑ r ∈ Finset.range d, (Nat.choose d r : ℝ) * (x + (k : ℝ)) ^ r := by
      intro k
      have h1 : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [h1, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun r _ => by ring
    calc
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) *
          ((x + ((k + 1 : ℕ) : ℝ)) ^ d - (x + (k : ℝ)) ^ d)
        = ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) *
            ∑ r ∈ Finset.range d, (Nat.choose d r : ℝ) * (x + (k : ℝ)) ^ r := by
          refine Finset.sum_congr rfl fun k _ => by rw [hdiff k]
      _ = ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range d,
            (Nat.choose d r : ℝ) * ((-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * (x + (k : ℝ)) ^ r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ Finset.range d, (Nat.choose d r : ℝ) *
            ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (Nat.choose m k : ℝ) * (x + (k : ℝ)) ^ r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrm : r < m := by
            have := Finset.mem_range.mp hr
            omega
          rw [ih r hrm x, mul_zero]

private lemma choose_succ_mul_sub (m k : ℕ) (hk : k ≤ m) :
    Nat.choose (m + 1) k * (m + 1 - k) = (m + 1) * Nat.choose m k := by
  have h1 : Nat.choose (m + 1) (m + 1 - k) = Nat.choose (m + 1) k :=
    Nat.choose_symm (by omega)
  have h2 : Nat.choose m (m - k) = Nat.choose m k := Nat.choose_symm hk
  have h3 : (m + 1 - k) * Nat.choose (m + 1) (m + 1 - k) = (m + 1) * Nat.choose m (m - k) := by
    have hsucc : m + 1 - k = (m - k) + 1 := by omega
    rw [hsucc]
    have := Nat.add_one_mul_choose_eq m (m - k)
    linarith
  rw [h1, h2] at h3
  linarith

private lemma abel_poly :
    ∀ m : ℕ, ∀ x y : ℝ,
      y ^ m + ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (y - (k : ℝ)) ^ (m - k) =
        (x + y) ^ m := by
  intro m
  induction m with
  | zero =>
    intro x y
    simp
  | succ m ih =>
    intro x y
    let F : ℝ → ℝ := fun t =>
      t ^ (m + 1) +
        (∑ k ∈ Finset.Icc 1 (m + 1),
          (Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m + 1 - k)) -
        (x + t) ^ (m + 1)
    have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have h3 : HasDerivAt (fun t : ℝ => (x + t) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (x + t) ^ m) t := by
        have ht : HasDerivAt (fun t : ℝ => x + t) 1 t := by
          simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id t)
        simpa using ht.fun_pow (m + 1)
      have h2_term : ∀ k ∈ Finset.Icc 1 (m + 1),
          HasDerivAt (fun t : ℝ => (Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m + 1 - k))
            (if k ≤ m then ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) else 0) t := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        by_cases hle : k ≤ m
        · rw [if_pos hle]
          have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 t := by
            simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (k : ℝ))
          have hpow : HasDerivAt (fun t : ℝ => (t - (k : ℝ)) ^ (m + 1 - k))
              (((m + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (m - k)) t := by
            have heq : m + 1 - k - 1 = m - k := by omega
            simpa [heq] using hsub.fun_pow (m + 1 - k)
          have hmul := hpow.const_mul ((Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1))
          have hch : (Nat.choose (m + 1) k : ℝ) * ((m + 1 - k : ℕ) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
            exact_mod_cast choose_succ_mul_sub m k hle
          have hdeq :
              (Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (((m + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (m - k)) =
                ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) := by
            calc
              (Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (((m + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (m - k))
                = ((Nat.choose (m + 1) k : ℝ) * ((m + 1 - k : ℕ) : ℝ)) * (x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) := by ring
              _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * (x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) := by rw [hch]
              _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) := by ring
          rwa [hdeq] at hmul
        · rw [if_neg hle]
          have heq : k = m + 1 := by omega
          subst heq
          simpa using hasDerivAt_const t ((Nat.choose (m + 1) (m + 1) : ℝ) * x * (x + ((m + 1 : ℕ) : ℝ)) ^ m * 1)
      have h2 := HasDerivAt.fun_sum h2_term
      have htot := (h1.fun_add h2).fun_sub h3
      have hsum_eq :
          (∑ k ∈ Finset.Icc 1 (m + 1),
            if k ≤ m then ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k)) else 0) =
            ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (m - k) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ => rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hzero_deriv :
          (((m + 1 : ℕ) : ℝ) * t ^ m +
            ∑ i ∈ Finset.Icc 1 (m + 1),
              if i ≤ m then ((m + 1 : ℕ) : ℝ) * ((Nat.choose m i : ℝ) * x * (x + (i : ℝ)) ^ (i - 1) * (t - (i : ℝ)) ^ (m - i)) else 0) -
            ((m + 1 : ℕ) : ℝ) * (x + t) ^ m = 0 := by
        rw [hsum_eq]
        have hih := congrArg (((m + 1 : ℕ) : ℝ) * ·) (ih x t)
        linarith
      rwa [hzero_deriv] at htot
    have hconst : F y = F (-x) :=
      is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
        (fun t => (hderiv t).deriv) y (-x)
    have hzero : F (-x) = 0 := by
      dsimp only [F]
      have hxm : (x + -x) ^ (m + 1) = 0 := by simp
      rw [hxm, sub_zero]
      have hrewrite :
          (-x) ^ (m + 1) +
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (Nat.choose (m + 1) k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (-x - (k : ℝ)) ^ (m + 1 - k) =
            x * ∑ k ∈ Finset.range (m + 2),
              (-1 : ℝ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℝ) * (x + (k : ℝ)) ^ m := by
        rw [Finset.sum_range_succ', mul_add]
        have h0 : x * ((-1 : ℝ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℝ) * (x + ((0 : ℕ) : ℝ)) ^ m) =
            (-x) ^ (m + 1) := by
          rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, neg_pow, pow_succ]
          ring
        rw [add_comm, h0]
        congr 1
        rw [Finset.mul_sum]
        have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hneg : -x - ((j + 1 : ℕ) : ℝ) = -(x + ((j + 1 : ℕ) : ℝ)) := by ring
        rw [hneg, neg_pow]
        have hexp : (x + ((j + 1 : ℕ) : ℝ)) ^ j * (x + ((j + 1 : ℕ) : ℝ)) ^ (m - j) =
            (x + ((j + 1 : ℕ) : ℝ)) ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hj1 : j + 1 - 1 = j := by omega
        rw [hsub, hj1]
        calc
          (Nat.choose (m + 1) (j + 1) : ℝ) * x * (x + ((j + 1 : ℕ) : ℝ)) ^ j *
              ((-1 : ℝ) ^ (m - j) * (x + ((j + 1 : ℕ) : ℝ)) ^ (m - j))
            = x * ((-1 : ℝ) ^ (m - j) * (Nat.choose (m + 1) (j + 1) : ℝ) *
                ((x + ((j + 1 : ℕ) : ℝ)) ^ j * (x + ((j + 1 : ℕ) : ℝ)) ^ (m - j))) := by ring
          _ = x * ((-1 : ℝ) ^ (m - j) * (Nat.choose (m + 1) (j + 1) : ℝ) * (x + ((j + 1 : ℕ) : ℝ)) ^ m) := by
                rw [hexp]
      rw [hrewrite, finite_diff_pow_eq_zero (m + 1) m (by omega) x, mul_zero]
    dsimp only [F] at hconst
    linarith

private lemma abel_cayley {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (k : ℝ) ^ (k - 1) * ((m - k : ℕ) : ℝ) ^ (m - k) =
      (m : ℝ) ^ m := by
  let g : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((m : ℝ) - (k : ℝ)) ^ (m - k)
  have hfun : (fun x : ℝ => (m : ℝ) ^ m + x * g x) = (fun x : ℝ => (x + (m : ℝ)) ^ m) := by
    ext x
    have h := abel_poly m x (m : ℝ)
    dsimp only [g]
    rw [Finset.mul_sum]
    convert h using 2
    refine Finset.sum_congr rfl fun k _ => by ring
  have hgd : DifferentiableAt ℝ g 0 := by
    dsimp only [g]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    exact (((differentiableAt_id.add (differentiableAt_const _)).pow _).const_mul _).mul_const _
  have hL : HasDerivAt (fun x : ℝ => (m : ℝ) ^ m + x * g x) (g 0) 0 := by
    have hm1 : HasDerivAt (fun x : ℝ => x * g x) (1 * g 0 + 0 * deriv g 0) 0 :=
      (hasDerivAt_id 0).fun_mul hgd.hasDerivAt
    have hadd := (hasDerivAt_const (0 : ℝ) ((m : ℝ) ^ m)).fun_add hm1
    have h0 : 0 + (1 * g 0 + 0 * deriv g 0) = g 0 := by ring
    rwa [h0] at hadd
  have hR : HasDerivAt (fun x : ℝ => (x + (m : ℝ)) ^ m) ((m : ℝ) ^ m) 0 := by
    have hx : HasDerivAt (fun x : ℝ => x + (m : ℝ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_add (hasDerivAt_const (0 : ℝ) (m : ℝ))
    have hp := hx.fun_pow m
    have h0 : (m : ℝ) * (0 + (m : ℝ)) ^ (m - 1) * 1 = (m : ℝ) ^ m := by
      rw [zero_add, mul_one, ← pow_succ', Nat.sub_add_cancel hm]
    rwa [h0] at hp
  rw [hfun] at hL
  have heq : g 0 = (m : ℝ) ^ m := hL.unique hR
  rw [← heq]
  dsimp only [g]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  rw [zero_add, Nat.cast_sub hkm]

private lemma B_rec {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * B j * B (n + 1 - j) = (n : ℝ) * B (n + 1) := by
  let m := n + 1
  have hm : 1 ≤ m := by omega
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (j : ℝ) * B j * B (m - j) =
        ((Nat.choose m (m - j) : ℝ) * ((m - j : ℕ) : ℝ) ^ (m - j - 1) * (j : ℝ) ^ j) / (Nat.factorial m : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hjm : j ≤ m := by omega
    unfold B
    have hch : (Nat.choose m (m - j) : ℝ) * (Nat.factorial (m - j) : ℝ) * (Nat.factorial j : ℝ) =
        (Nat.factorial m : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show m - j ≤ m by omega)
      have hsub : m - (m - j) = j := by omega
      rw [hsub] at this
      exact_mod_cast this
    have hjf : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hmf : (Nat.factorial (m - j) : ℝ) ≠ 0 := by positivity
    have hjpow : (j : ℝ) * (j : ℝ) ^ (j - 1) = (j : ℝ) ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel hj1]
    field_simp [hfac, hjf, hmf]
    calc
      (j : ℝ) * (j : ℝ) ^ (j - 1) * ((m - j : ℕ) : ℝ) ^ (m - j - 1) * (Nat.factorial m : ℝ)
        = (j : ℝ) ^ j * ((m - j : ℕ) : ℝ) ^ (m - j - 1) *
            ((Nat.choose m (m - j) : ℝ) * (Nat.factorial (m - j) : ℝ) * (Nat.factorial j : ℝ)) := by
          rw [hjpow, hch]
      _ = (Nat.factorial j : ℝ) * ((m - j : ℕ) : ℝ) ^ (m - j - 1) * (Nat.factorial (m - j) : ℝ) *
            (Nat.choose m (m - j) : ℝ) * (j : ℝ) ^ j := by ring
  calc
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * B j * B (m - j)
      = ∑ j ∈ Finset.Icc 1 n,
          ((Nat.choose m (m - j) : ℝ) * ((m - j : ℕ) : ℝ) ^ (m - j - 1) * (j : ℝ) ^ j) / (Nat.factorial m : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ j ∈ Finset.Icc 1 n,
          (Nat.choose m (m - j) : ℝ) * ((m - j : ℕ) : ℝ) ^ (m - j - 1) * (j : ℝ) ^ j) / (Nat.factorial m : ℝ) := by
        rw [Finset.sum_div]
    _ = (∑ k ∈ Finset.Icc 1 n,
          (Nat.choose m k : ℝ) * (k : ℝ) ^ (k - 1) * ((m - k : ℕ) : ℝ) ^ (m - k)) / (Nat.factorial m : ℝ) := by
        congr 1
        refine Finset.sum_nbij (fun j => m - j) ?_ ?_ ?_ ?_
        · intro j hj
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          have ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
          have ⟨_, hb2⟩ := Finset.mem_Icc.mp hb
          dsimp at hab
          omega
        · intro k hk
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          refine ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp
          omega
        · intro j hj
          have ⟨_, h2⟩ := Finset.mem_Icc.mp hj
          have hsub : m - (m - j) = j := by omega
          rw [hsub]
    _ = ((m : ℝ) ^ m - (m : ℝ) ^ (m - 1)) / (Nat.factorial m : ℝ) := by
        congr 1
        have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 n) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m ∉ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc]
          omega
        have hcay := abel_cayley hm
        rw [hsplit, Finset.sum_insert hnotmem] at hcay
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, pow_zero, mul_one] at hcay
        linarith
    _ = (n : ℝ) * B (n + 1) := by
        unfold B
        have hm1 : (m : ℝ) ^ m - (m : ℝ) ^ (m - 1) = (n : ℝ) * (m : ℝ) ^ (m - 1) := by
          have hmpow : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * (m : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hm]
          have hmn : (m : ℝ) - 1 = (n : ℝ) := by dsimp [m]; push_cast; ring
          rw [hmpow]
          calc
            (m : ℝ) ^ (m - 1) * (m : ℝ) - (m : ℝ) ^ (m - 1)
              = ((m : ℝ) - 1) * (m : ℝ) ^ (m - 1) := by ring
            _ = (n : ℝ) * (m : ℝ) ^ (m - 1) := by rw [hmn]
        rw [hm1]
        dsimp [m]
        simp [mul_div_assoc]

private lemma two_mul_B_step {m : ℕ} (hm : 1 ≤ m) :
    2 * ((m : ℝ) * B m) ≤ ((m + 1 : ℕ) : ℝ) * B (m + 1) := by
  unfold B
  have hmf : (Nat.factorial m : ℝ) > 0 := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (m : ℝ) * ((m : ℝ) ^ (m - 1) / (Nat.factorial m : ℝ)) = (m : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    rw [← mul_div_assoc]
    congr 1
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have h2 : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (m + 1 - 1) / (Nat.factorial (m + 1) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hm1ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1ne, hmf.ne']
  rw [h1, h2, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hmf.le
  have hbern : (1 : ℝ) + (m : ℝ) * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ m :=
    one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (m : ℝ) by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]) m
  have hsimp : (1 : ℝ) + (m : ℝ) * (1 / (m : ℝ)) = 2 := by
    field_simp [hmpos.ne']
    ring
  rw [hsimp] at hbern
  have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hmpos.le m)
  calc
    2 * (m : ℝ) ^ m ≤ (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := hmul
    _ = ((1 + 1 / (m : ℝ)) * (m : ℝ)) ^ m := by rw [← mul_pow]
    _ = ((m + 1 : ℕ) : ℝ) ^ m := by
      congr 1
      field_simp [hmpos.ne']
      push_cast
      ring

private lemma mul_B_mono_two {d j : ℕ} (hd : 1 ≤ d) (hdj : d ≤ j) :
    (d : ℝ) * B d * 2 ^ (j - d) ≤ (j : ℝ) * B j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdj
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    have hstep := two_mul_B_step (show 1 ≤ d + r by omega)
    have hih := ih (by omega)
    calc
      (d : ℝ) * B d * 2 ^ r * 2 ≤ ((d + r : ℕ) : ℝ) * B (d + r) * 2 := by linarith
      _ = 2 * (((d + r : ℕ) : ℝ) * B (d + r)) := by ring
      _ ≤ (((d + r + 1 : ℕ) : ℝ)) * B (d + r + 1) := hstep

private lemma geom_Icc_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, r ^ i ≤ r / (1 - r) := by
  have h1 : ∑ i ∈ Finset.Icc 1 m, r ^ i = r * ∑ i ∈ Finset.range m, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      have ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
      have ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
      dsimp at hab
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp
    · intro i hi
      have ⟨h1, _⟩ := Finset.mem_Icc.mp hi
      have : i = (i - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
  rw [h1, geom_sum_eq hr1.ne]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hnum : 1 - r ^ m ≤ 1 := by
    have : 0 ≤ r ^ m := pow_nonneg hr0.le m
    linarith
  calc
    r * ((r ^ m - 1) / (r - 1)) = r * ((1 - r ^ m) / (1 - r)) := by
      congr 1
      field_simp [hden.ne', (sub_ne_zero.mpr hr1.ne)]
      ring
    _ ≤ r * (1 / (1 - r)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden.le) hr0.le
    _ = r / (1 - r) := by ring

private lemma A_bounds {A : ℕ → ℕ → ℕ} (hA : OMA.S_oeis_a242249.IsA242249 A)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      (k : ℝ) ^ (n - 1) * B n ≤ (A n k : ℝ) ∧
        (A n k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (n - 1) * B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have h1 := (hA k).2.1
      simp [h1, B_one]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      have hm1 : 1 ≤ m := by omega
      have hrec := (hA k).2.2 m hm1
      have hrecR :
          (m : ℝ) * (A (m + 1) k : ℝ) =
            ∑ j ∈ Finset.Icc 1 m,
              (∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ)) * (A (m + 1 - j) k : ℝ) := by
        exact_mod_cast hrec
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      constructor
      · -- Lower bound
        have hlow : (m : ℝ) * ((k : ℝ) ^ m * B (m + 1)) ≤ (m : ℝ) * (A (m + 1) k : ℝ) := by
          rw [hrecR]
          calc
            (m : ℝ) * ((k : ℝ) ^ m * B (m + 1))
              = (k : ℝ) ^ m * ((m : ℝ) * B (m + 1)) := by ring
            _ = (k : ℝ) ^ m * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * B j * B (m + 1 - j) := by
                rw [B_rec hm1]
            _ = ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * (k : ℝ) * ((k : ℝ) ^ (j - 1) * B j)) *
                  ((k : ℝ) ^ (m - j) * B (m + 1 - j)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
                have hexp : (k : ℝ) * (k : ℝ) ^ (j - 1) * (k : ℝ) ^ (m - j) = (k : ℝ) ^ m := by
                  rw [← pow_succ', ← pow_add]
                  congr 1
                  omega
                calc
                  (k : ℝ) ^ m * ((j : ℝ) * B j * B (m + 1 - j))
                    = ((k : ℝ) * (k : ℝ) ^ (j - 1) * (k : ℝ) ^ (m - j)) * ((j : ℝ) * B j * B (m + 1 - j)) := by
                      rw [hexp]
                  _ = ((j : ℝ) * (k : ℝ) * ((k : ℝ) ^ (j - 1) * B j)) * ((k : ℝ) ^ (m - j) * B (m + 1 - j)) := by
                      ring
            _ ≤ ∑ j ∈ Finset.Icc 1 m,
                  (∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ)) * (A (m + 1 - j) k : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
                have hAj := (ih j (by omega) hj1).1
                have hAmj := (ih (m + 1 - j) (by omega) (by omega)).1
                have hsub : m + 1 - j - 1 = m - j := by omega
                rw [hsub] at hAmj
                have hdiv : (j : ℝ) * (k : ℝ) * ((k : ℝ) ^ (j - 1) * B j) ≤
                    ∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ) := by
                  have hmem : j ∈ j.divisors := Nat.mem_divisors_self j (by omega)
                  have hle1 : (j : ℝ) * (k : ℝ) * ((k : ℝ) ^ (j - 1) * B j) ≤
                      (j : ℝ) * (k : ℝ) * (A j k : ℝ) := by
                    refine mul_le_mul_of_nonneg_left hAj (by positivity)
                  have hle2 : (j : ℝ) * (k : ℝ) * (A j k : ℝ) ≤
                      ∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ) :=
                    Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) * (k : ℝ) * (A d k : ℝ))
                      (fun d _ => by positivity) hmem
                  linarith
                have hnn1 : 0 ≤ (j : ℝ) * (k : ℝ) * ((k : ℝ) ^ (j - 1) * B j) :=
                  mul_nonneg (by positivity) (mul_nonneg (by positivity) (B_pos hj1).le)
                have hnn2 : 0 ≤ (k : ℝ) ^ (m - j) * B (m + 1 - j) :=
                  mul_nonneg (by positivity) (B_pos (by omega)).le
                exact mul_le_mul hdiv hAmj hnn2 (le_trans hnn1 hdiv)
        have := le_of_mul_le_mul_left hlow hmpos
        simpa [Nat.add_sub_cancel] using this
      · -- Upper bound
        let C : ℝ := ((k + 1 : ℕ) : ℝ)
        have hCpos : 0 < C := by dsimp [C]; positivity
        have hCge2 : (2 : ℝ) ≤ C := by
          dsimp [C]
          have : (2 : ℕ) ≤ k + 1 := by omega
          exact_mod_cast this
        have hupp : (m : ℝ) * (A (m + 1) k : ℝ) ≤ (m : ℝ) * (C ^ m * B (m + 1)) := by
          rw [hrecR]
          calc
            ∑ j ∈ Finset.Icc 1 m,
                (∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ)) * (A (m + 1 - j) k : ℝ)
              ≤ ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * C ^ j * B j) * (C ^ (m - j) * B (m + 1 - j)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
                have hAmj := (ih (m + 1 - j) (by omega) (by omega)).2
                have hsub : m + 1 - j - 1 = m - j := by omega
                rw [hsub] at hAmj
                have hdiv_bound : ∑ d ∈ j.divisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ) ≤
                    (j : ℝ) * C ^ j * B j := by
                  have hsplit : j.divisors = insert j j.properDivisors := by
                    ext d
                    simp [Nat.mem_divisors, Nat.mem_properDivisors]
                    constructor
                    · rintro ⟨hdj, hjne⟩
                      rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hdj) with rfl | hlt
                      · left; rfl
                      · right; exact ⟨hdj, hlt⟩
                    · rintro (rfl | ⟨hdj, _⟩)
                      · exact ⟨dvd_refl _, by omega⟩
                      · exact ⟨hdj, by omega⟩
                  have hnotmem : j ∉ j.properDivisors := by
                    simp [Nat.mem_properDivisors]
                  rw [hsplit, Finset.sum_insert hnotmem]
                  have hAj := (ih j (by omega) hj1).2
                  have hmain : (j : ℝ) * (k : ℝ) * (A j k : ℝ) ≤
                      (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) := by
                    have := mul_le_mul_of_nonneg_left hAj (show 0 ≤ (j : ℝ) * (k : ℝ) by positivity)
                    linarith
                  have hprop : ∑ d ∈ j.properDivisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ) ≤
                      (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) * (1 / (2 * C - 1)) := by
                    have h1 : ∑ d ∈ j.properDivisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ) ≤
                        ∑ d ∈ j.properDivisors,
                          (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) * (1 / (2 * C)) ^ (j - d) := by
                      refine Finset.sum_le_sum fun d hd => ?_
                      have ⟨hdj, hdlt⟩ := Nat.mem_properDivisors.mp hd
                      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj (by omega)
                      have hAd := (ih d (by omega) hd1).2
                      have hmono := mul_B_mono_two hd1 hdlt.le
                      have hCpow : C ^ (d - 1) * C ^ (j - d) = C ^ (j - 1) := by
                        rw [← pow_add]
                        congr 1
                        omega
                      have h2Cpos : (0 : ℝ) < (2 * C) ^ (j - d) := by positivity
                      have hmul1 : (d : ℝ) * (k : ℝ) * (A d k : ℝ) ≤
                          (k : ℝ) * ((d : ℝ) * B d * C ^ (d - 1)) := by
                        have := mul_le_mul_of_nonneg_left hAd (show 0 ≤ (d : ℝ) * (k : ℝ) by positivity)
                        linarith
                      have hmul2 : (d : ℝ) * B d * C ^ (d - 1) ≤
                          (j : ℝ) * C ^ (j - 1) * B j * (1 / (2 * C)) ^ (j - d) := by
                        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2Cpos]
                        rw [mul_pow]
                        calc
                          (d : ℝ) * B d * C ^ (d - 1) * (2 ^ (j - d) * C ^ (j - d))
                            = ((d : ℝ) * B d * 2 ^ (j - d)) * (C ^ (d - 1) * C ^ (j - d)) := by ring
                          _ ≤ ((j : ℝ) * B j) * C ^ (j - 1) := by
                            rw [hCpow]
                            exact mul_le_mul_of_nonneg_right hmono (by positivity)
                          _ = (j : ℝ) * C ^ (j - 1) * B j := by ring
                      calc
                        (d : ℝ) * (k : ℝ) * (A d k : ℝ)
                          ≤ (k : ℝ) * ((d : ℝ) * B d * C ^ (d - 1)) := hmul1
                        _ ≤ (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j * (1 / (2 * C)) ^ (j - d)) :=
                          mul_le_mul_of_nonneg_left hmul2 (by positivity)
                        _ = (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) * (1 / (2 * C)) ^ (j - d) := by ring
                    refine le_trans h1 ?_
                    rw [← Finset.mul_sum]
                    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (mul_nonneg (by positivity) (B_pos hj1).le))
                    have hsub_sum : ∑ d ∈ j.properDivisors, (1 / (2 * C)) ^ (j - d) ≤
                        ∑ i ∈ Finset.Icc 1 (j - 1), (1 / (2 * C)) ^ i := by
                      have himg : (j.properDivisors.image (fun d => j - d)) ⊆ Finset.Icc 1 (j - 1) := by
                        intro i hi
                        rcases Finset.mem_image.mp hi with ⟨d, hd, rfl⟩
                        have ⟨hdj, hdlt⟩ := Nat.mem_properDivisors.mp hd
                        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj (by omega)
                        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                      have hinj : Set.InjOn (fun d => j - d) (j.properDivisors : Set ℕ) := by
                        intro a ha b hb hab
                        have ⟨_, halt⟩ := Nat.mem_properDivisors.mp ha
                        have ⟨_, hblt⟩ := Nat.mem_properDivisors.mp hb
                        dsimp at hab
                        omega
                      rw [← Finset.sum_image hinj]
                      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
                    refine le_trans hsub_sum ?_
                    have hgeom := geom_Icc_le (r := 1 / (2 * C)) (by positivity)
                      (by rw [div_lt_one (by positivity)]; linarith) (j - 1)
                    refine le_trans hgeom ?_
                    have hden : (2 * C - 1 : ℝ) ≠ 0 := by linarith
                    have : (1 / (2 * C)) / (1 - 1 / (2 * C)) = 1 / (2 * C - 1) := by
                      field_simp [hCpos.ne', hden]
                    rw [this]
                  have hk_rat : (k : ℝ) * (1 / (2 * C - 1)) ≤ 1 := by
                    have h2C1 : 0 < 2 * C - 1 := by linarith
                    rw [mul_one_div, div_le_one h2C1]
                    dsimp [C]
                    push_cast
                    linarith
                  have hnn : 0 ≤ (j : ℝ) * C ^ (j - 1) * B j :=
                    mul_nonneg (by positivity) (B_pos hj1).le
                  have hCj : C ^ j = C * C ^ (j - 1) := by
                    have : j = (j - 1) + 1 := by omega
                    conv_lhs => rw [this, pow_succ']
                  have hCk : (k : ℝ) + 1 = C := by dsimp [C]; push_cast; ring
                  calc
                    (j : ℝ) * (k : ℝ) * (A j k : ℝ) + ∑ d ∈ j.properDivisors, (d : ℝ) * (k : ℝ) * (A d k : ℝ)
                      ≤ (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) +
                          ((k : ℝ) * (1 / (2 * C - 1))) * ((j : ℝ) * C ^ (j - 1) * B j) := by
                        linarith
                    _ ≤ (k : ℝ) * ((j : ℝ) * C ^ (j - 1) * B j) + 1 * ((j : ℝ) * C ^ (j - 1) * B j) := by
                        linarith [mul_le_mul_of_nonneg_right hk_rat hnn]
                    _ = ((k : ℝ) + 1) * ((j : ℝ) * C ^ (j - 1) * B j) := by ring
                    _ = (j : ℝ) * C ^ j * B j := by rw [hCk, hCj]; ring
                exact mul_le_mul hdiv_bound hAmj (by positivity) (mul_nonneg (by positivity) (B_pos hj1).le)
            _ = C ^ m * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * B j * B (m + 1 - j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have ⟨_, hjm⟩ := Finset.mem_Icc.mp hj
                have hexp : C ^ j * C ^ (m - j) = C ^ m := by
                  rw [← pow_add]
                  congr 1
                  omega
                calc
                  (j : ℝ) * C ^ j * B j * (C ^ (m - j) * B (m + 1 - j))
                    = (C ^ j * C ^ (m - j)) * ((j : ℝ) * B j * B (m + 1 - j)) := by ring
                  _ = C ^ m * ((j : ℝ) * B j * B (m + 1 - j)) := by rw [hexp]
            _ = (m : ℝ) * (C ^ m * B (m + 1)) := by
                rw [B_rec hm1]
                ring
        have := le_of_mul_le_mul_left hupp hmpos
        simpa [Nat.add_sub_cancel, C] using this

private lemma exp_one_le_one_add_inv_pow (n : ℕ) (hn : 1 ≤ n) :
    Real.exp 1 ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) - 1 / ((n : ℝ) + 1) ≤ Real.exp (-(1 / ((n : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    linarith
  have h2 : (n : ℝ) / ((n : ℝ) + 1) ≤ (Real.exp (1 / ((n : ℝ) + 1)))⁻¹ := by
    rw [← Real.exp_neg]
    have heq : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
      field_simp [hn1pos.ne']
      ring
    rw [heq]
    exact h1
  have h3 : Real.exp (1 / ((n : ℝ) + 1)) ≤ 1 + 1 / (n : ℝ) := by
    have hposL : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hnpos hn1pos
    have hinv := inv_anti₀ hposL h2
    rw [inv_inv] at hinv
    have heq : ((n : ℝ) / ((n : ℝ) + 1))⁻¹ = 1 + 1 / (n : ℝ) := by
      field_simp [hnpos.ne', hn1pos.ne']
    rwa [heq] at hinv
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h3 (n + 1)
  rw [← Real.exp_nat_mul] at hpow
  have hmul : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
    push_cast
    field_simp [hn1pos.ne']
  rwa [hmul] at hpow

private lemma B_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 ^ n / (Real.exp 1 * (n : ℝ) ^ 2) ≤ B n := by
  have hmain : ∀ m : ℕ, 1 ≤ m → Real.exp 1 ^ m / (Real.exp 1 * (m : ℝ)) ≤ (m : ℝ) * B m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simp [B_one]
      · have hm1 : 1 ≤ m := hmpos
        have hih := ih hm1
        have hmR : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hmf : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
        have hexp := exp_one_le_one_add_inv_pow m hm1
        have hstep : ((m + 1 : ℕ) : ℝ) * B (m + 1) = (1 + 1 / (m : ℝ)) ^ m * ((m : ℝ) * B m) := by
          unfold B
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hm1pow : (m : ℝ) * (m : ℝ) ^ (m - 1) = (m : ℝ) ^ m := by
            rw [← pow_succ', Nat.sub_add_cancel hm1]
          have h1add : (1 + 1 / (m : ℝ)) * (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
            field_simp [hmR.ne']
            push_cast
            ring
          have hLHS : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ))) =
              ((m + 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ) := by
            field_simp [hm1R.ne', hmf.ne']
          rw [hLHS, ← mul_div_assoc, hm1pow, ← mul_div_assoc, ← mul_pow, h1add]
        rw [hstep]
        have hratio : Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ m := by
          have h1addpos : 0 < 1 + 1 / (m : ℝ) := by positivity
          have heq : (1 + 1 / (m : ℝ)) ^ (m + 1) = (1 + 1 / (m : ℝ)) ^ m * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
            rw [pow_succ]
            congr 1
            field_simp [hmR.ne']
            push_cast
            ring
          rw [heq] at hexp
          have := mul_le_mul_of_nonneg_right hexp (show 0 ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
          have hcancel : (1 + 1 / (m : ℝ)) ^ m * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
              (1 + 1 / (m : ℝ)) ^ m := by
            field_simp [hmR.ne', hm1R.ne']
          linarith
        calc
          Real.exp 1 ^ (m + 1) / (Real.exp 1 * ((m + 1 : ℕ) : ℝ))
            = (Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) * (Real.exp 1 ^ m / (Real.exp 1 * (m : ℝ))) := by
              rw [pow_succ]
              field_simp [(Real.exp_pos 1).ne', hmR.ne', hm1R.ne']
          _ ≤ (1 + 1 / (m : ℝ)) ^ m * ((m : ℝ) * B m) :=
              mul_le_mul hratio hih (by positivity) (by positivity)
  have h := hmain n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have := div_le_div_of_nonneg_right h hnpos.le
  rw [mul_div_cancel_left₀ _ hnpos.ne'] at this
  refine le_trans ?_ this
  rw [div_div]
  have heq : Real.exp 1 * (n : ℝ) * (n : ℝ) = Real.exp 1 * (n : ℝ) ^ 2 := by ring
  rw [heq]

private lemma B_upper {n : ℕ} (hn : 1 ≤ n) :
    B n ≤ Real.exp 1 ^ n / (n : ℝ) := by
  unfold B
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]] at h1
  have h2 := div_le_div_of_nonneg_right h1 hnpos.le
  refine le_trans ?_ h2
  rw [div_div]
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, mul_div_mul_right _ _ hnpos.ne']

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h := (Real.continuousAt_const_rpow (b := (0 : ℝ)) hc.ne').tendsto.comp h0
  simpa [Function.comp_def] using h

private lemma tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ => ((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg h1) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
      have hle : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [← Real.sq_sqrt hnpos.le, Real.log_pow]
          norm_num
        rw [hsq]
        have := Real.log_le_sub_one_of_pos hspos
        linarith
      rw [div_le_div_iff₀ hnpos hspos]
      calc
        Real.log (n : ℝ) * Real.sqrt (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hle hspos.le
        _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hnpos.le]
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply, Real.rpow_def_of_pos hnpos]
  congr 1
  ring

private lemma growth_sandwich {A : ℕ → ℕ → ℕ} (hA : OMA.S_oeis_a242249.IsA242249 A)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.exp 1 ≤ OMA.S_oeis_a242249.growth A k ∧
      OMA.S_oeis_a242249.growth A k ≤ ((k + 1 : ℕ) : ℝ) * Real.exp 1 := by
  let f : ℕ → ℝ := fun n => ((A n k : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
  let L : ℕ → ℝ := fun n =>
    (k : ℝ) * Real.exp 1 * ((k : ℝ) * Real.exp 1) ^ (-((1 : ℝ) / (n : ℝ))) *
      (((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2)⁻¹
  let U : ℕ → ℝ := fun n =>
    ((k + 1 : ℕ) : ℝ) * Real.exp 1 * (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹ *
      (((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))))⁻¹
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hL_le : ∀ᶠ n : ℕ in atTop, L n ≤ f n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlow1 := (A_bounds hA hk n hn).1
    have hlow2 := B_lower hn
    have hlow : (k : ℝ) ^ (n - 1) * (Real.exp 1 ^ n / (Real.exp 1 * (n : ℝ) ^ 2)) ≤ (A n k : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hlow2 (by positivity)) hlow1
    have hrpow := Real.rpow_le_rpow (by positivity) hlow (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
    refine le_trans ?_ hrpow
    have hrewrite :
        (k : ℝ) ^ (n - 1) * (Real.exp 1 ^ n / (Real.exp 1 * (n : ℝ) ^ 2)) =
          ((k : ℝ) * Real.exp 1) ^ n * (((k : ℝ) * Real.exp 1)⁻¹ * (((n : ℝ) ^ 2)⁻¹)) := by
      have hkn : (k : ℝ) ^ n = (k : ℝ) ^ (n - 1) * (k : ℝ) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [mul_pow, hkn]
      field_simp [hkpos.ne', hepos.ne', hnpos.ne']
    rw [hrewrite]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast ((k : ℝ) * Real.exp 1) n, ← Real.rpow_mul (by positivity)]
    rw [mul_one_div_cancel hnpos.ne', Real.rpow_one]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    rw [Real.inv_rpow (by positivity)]
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le, mul_comm ((2 : ℕ) : ℝ),
      Real.rpow_mul hnpos.le, Real.rpow_natCast]
    dsimp only [L]
    ring_nf
    rfl
  have hf_le : ∀ᶠ n : ℕ in atTop, f n ≤ U n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hupp1 := (A_bounds hA hk n hn).2
    have hupp2 := B_upper hn
    have hupp : (A n k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (n - 1) * (Real.exp 1 ^ n / (n : ℝ)) :=
      le_trans hupp1 (mul_le_mul_of_nonneg_left hupp2 (by positivity))
    have hrpow := Real.rpow_le_rpow (by positivity) hupp (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
    refine le_trans hrpow ?_
    have hrewrite :
        ((k + 1 : ℕ) : ℝ) ^ (n - 1) * (Real.exp 1 ^ n / (n : ℝ)) =
          (((k + 1 : ℕ) : ℝ) * Real.exp 1) ^ n * ((((k + 1 : ℕ) : ℝ)⁻¹) * (n : ℝ)⁻¹) := by
      have hkn : ((k + 1 : ℕ) : ℝ) ^ n = ((k + 1 : ℕ) : ℝ) ^ (n - 1) * ((k + 1 : ℕ) : ℝ) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [mul_pow, hkn]
      field_simp [hk1pos.ne', hnpos.ne']
    rw [hrewrite]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) * Real.exp 1) n, ← Real.rpow_mul (by positivity)]
    rw [mul_one_div_cancel hnpos.ne', Real.rpow_one]
    rw [Real.inv_rpow (by positivity), Real.inv_rpow (by positivity)]
    dsimp only [U]
    ring_nf
    rfl
  have hL_tend : Tendsto L atTop (𝓝 ((k : ℝ) * Real.exp 1)) := by
    have h1 : Tendsto (fun n : ℕ => ((k : ℝ) * Real.exp 1) ^ (-((1 : ℝ) / (n : ℝ)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => -((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).neg
      have h := (Real.continuousAt_const_rpow (b := (0 : ℝ)) (mul_pos hkpos hepos).ne').tendsto.comp h0
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun n : ℕ => (((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_nat_rpow_inv.pow 2).inv₀ (by norm_num))
    simpa [L] using (tendsto_const_nhds.mul h1).mul h2
  have hU_tend : Tendsto U atTop (𝓝 (((k + 1 : ℕ) : ℝ) * Real.exp 1)) := by
    have h1 : Tendsto (fun n : ℕ => (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_rpow_inv hk1pos).inv₀ (by norm_num)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_nat_rpow_inv.inv₀ (by norm_num)
    simpa [U] using (tendsto_const_nhds.mul h1).mul h2
  have hU_bdd : IsBoundedUnder (· ≤ ·) atTop U := hU_tend.isBoundedUnder_le
  have hL_cobdd : IsCoboundedUnder (· ≤ ·) atTop L := hL_tend.isCoboundedUnder_le
  have hf_bdd : IsBoundedUnder (· ≤ ·) atTop f := hU_bdd.mono_le hf_le
  have hf_cobdd : IsCoboundedUnder (· ≤ ·) atTop f := by
    rcases hL_cobdd with ⟨b, hb⟩
    refine ⟨b, fun a ha => hb a ?_⟩
    rw [Filter.eventually_map] at ha ⊢
    filter_upwards [hL_le, ha] with n hLn hna
    exact le_trans hLn hna
  constructor
  · have h1 := Filter.limsup_le_limsup hL_le hL_cobdd hf_bdd
    rwa [hL_tend.limsup_eq] at h1
  · have h2 := Filter.limsup_le_limsup hf_le hf_cobdd hU_bdd
    rwa [hU_tend.limsup_eq] at h2

end OMA.S_oeis_a242249_Proof

open Filter Topology OMA.S_oeis_a242249_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a242249.main := by
  intro A hA
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      simp only [Pi.div_apply]
      have hden : 0 < (k : ℝ) * Real.exp 1 := mul_pos (by positivity) (Real.exp_pos 1)
      rw [le_div_iff₀ hden, one_mul]
      exact (growth_sandwich hA hk).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      simp only [Pi.div_apply]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hden : 0 < (k : ℝ) * Real.exp 1 := mul_pos hkpos (Real.exp_pos 1)
      rw [div_le_iff₀ hden]
      have h2 := (growth_sandwich hA hk).2
      refine le_trans h2 ?_
      push_cast
      field_simp [hkpos.ne']
      ring_nf
      rfl
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (mul_pos (by positivity) (Real.exp_pos 1)).ne'

import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R2
import Mathlib

/-!
# Proof of `Erdos967.erdos_967.variants.two_three_five.R2.H1`

For every real `r > 2002`, at least one of
`exp(i * pi * r)`, `exp(i * pi * r * log 3 / log 2)`, `exp(i * pi * r * log 5 / log 2)`
is transcendental over `ℚ`.

This is an instance of the Six Exponentials Theorem (Alaoglu-Erdos / Lang / Ramachandra)
with rows `(1, i * pi * r / log 2)` and columns `(log 2, log 3, log 5)`.
The proof is completely self-contained:
1. Monic integer polynomial reduction onto a finite monomial basis for algebraic numbers.
2. Siegel's lemma by pigeonhole on integer lattices.
3. Linear independence of exponentials with distinct frequencies.
4. Liouville's lower bound for nonzero algebraic integers via the characteristic polynomial
   of the multiplication matrix.
5. Schwarz's lemma via iterated `dslope` and the maximum modulus principle.
6. Final parameter comparison at `M = k^2`, `L = 2 * d * k^3`, `k = 2 * d * Q + 1`.
-/

namespace OMA.Erdos967R2H1Proof

open scoped BigOperators
open Polynomial Finset

/- Section 0. Small arithmetic & norm helpers -/

private lemma natAbs_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma neg_natAbs_le (a : ℤ) : -(a.natAbs : ℤ) ≤ a := by
  omega

private lemma natAbs_cast_eq_abs (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity), Nat.cast_succ]

private lemma norm_list_prod (l : List ℂ) : ‖l.prod‖ = (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma frontier_ball_subset_sphere_zero (R : ℝ) :
    frontier (Metric.ball (0 : ℂ) R) ⊆ Metric.sphere (0 : ℂ) R := by
  intro w hw
  have hcl : w ∈ Metric.closedBall (0 : ℂ) R := Metric.closure_ball_subset_closedBall hw.1
  have hnot : w ∉ Metric.ball (0 : ℂ) R := by
    have h2 := hw.2
    rwa [Metric.isOpen_ball.interior_eq] at h2
  simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt] at hcl hnot ⊢
  exact le_antisymm hcl hnot

/- Section 1. Clearing denominators and monic integer polynomial reduction -/

private lemma degree_sum_range_lt {d : ℕ} (_hd : 0 < d) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range d, Polynomial.C (f i) * Polynomial.X ^ i).degree < (d : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi => ?_
  have hi' : i < d := Finset.mem_range.mp hi
  calc
    (Polynomial.C (f i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (f i) * Polynomial.X ^ i).natDegree := Polynomial.degree_le_natDegree
    _ ≤ (i : WithBot ℕ) := WithBot.coe_le_coe.mpr (Polynomial.natDegree_C_mul_X_pow_le (f i) i)
    _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi'

private lemma exists_monic_int_poly_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∃ (D : ℕ) (P : ℤ[X]), 0 < D ∧ P.Monic ∧ 0 < P.natDegree ∧
      Polynomial.aeval ((D : ℂ) * z) P = 0 := by
  classical
  obtain ⟨p, hp0, hpz⟩ := hz
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp0
      rw [hpC, hc, map_zero]
    rw [hpC, Polynomial.aeval_C] at hpz
    exact hc0 ((algebraMap ℚ ℂ).injective (by simpa using hpz))
  let N : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hden_dvd : ∀ i, (p.coeff i).den ∣ N := fun i => by
    by_cases hi : i ∈ p.support
    · exact Finset.dvd_prod_of_mem _ hi
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  let q : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i (((N : ℚ) * p.coeff i).num)
  have hq_cast : ∀ i, ((q.coeff i : ℤ) : ℚ) = (N : ℚ) * p.coeff i := by
    intro i
    have hcoeff : q.coeff i = if i ∈ p.support then ((N : ℚ) * p.coeff i).num else 0 := by
      simp [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [hcoeff]
    split_ifs with hi
    · obtain ⟨k, hk⟩ := hden_dvd i
      have hmul : (N : ℚ) * p.coeff i = (((k : ℤ) * (p.coeff i).num : ℤ) : ℚ) := by
        have hmul_den : p.coeff i * ((p.coeff i).den : ℚ) = ((p.coeff i).num : ℚ) :=
          Rat.mul_den_eq_num (p.coeff i)
        rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        calc
          ((p.coeff i).den : ℚ) * (k : ℚ) * p.coeff i
              = (k : ℚ) * (p.coeff i * ((p.coeff i).den : ℚ)) := by ring
          _ = (k : ℚ) * ((p.coeff i).num : ℚ) := by rw [hmul_den]
      rw [hmul, Rat.num_intCast]
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * p := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    exact hq_cast i
  have hq_deg : q.natDegree = p.natDegree := by
    have h1 : (q.map (Int.castRingHom ℚ)).natDegree = q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [← h1, hq_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hN_pos.ne')]
  have hq_eval : Polynomial.aeval z q = 0 := by
    have hcomp : Polynomial.aeval z q = Polynomial.aeval z (q.map (Int.castRingHom ℚ)) := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    rw [hcomp, hq_map, map_mul, hpz, mul_zero]
  have hq_lc_ne : q.leadingCoeff ≠ 0 := by
    intro hlc
    have hq0 : q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hq0, Polynomial.natDegree_zero] at hq_deg
    omega
  let q' : ℤ[X] := if 0 < q.leadingCoeff then q else -q
  have hq'_deg : q'.natDegree = p.natDegree := by
    dsimp [q']
    split_ifs
    · exact hq_deg
    · rw [Polynomial.natDegree_neg]; exact hq_deg
  have hq'_lc_pos : 0 < q'.leadingCoeff := by
    dsimp [q']
    split_ifs with hpos
    · exact hpos
    · rw [Polynomial.leadingCoeff_neg]; omega
  have hq'_eval : Polynomial.aeval z q' = 0 := by
    dsimp [q']
    split_ifs
    · exact hq_eval
    · rw [map_neg, hq_eval, neg_zero]
  let d : ℕ := q'.natDegree
  have hd_pos : 0 < d := by dsimp [d]; rw [hq'_deg]; exact hdeg_pos
  let a : ℤ := q'.leadingCoeff
  let D : ℕ := a.toNat
  have hD_cast : (D : ℤ) = a := Int.toNat_of_nonneg hq'_lc_pos.le
  have hD_pos : 0 < D := by omega
  let tail : ℤ[X] := ∑ i ∈ Finset.range d, Polynomial.C (q'.coeff i * a ^ (d - 1 - i)) * Polynomial.X ^ i
  let P : ℤ[X] := Polynomial.X ^ d + tail
  have htail_deg : tail.degree < (d : WithBot ℕ) :=
    degree_sum_range_lt hd_pos (fun i => q'.coeff i * a ^ (d - 1 - i))
  have hP_monic : P.Monic := by
    dsimp [P]
    exact (Polynomial.monic_X_pow d).add_of_left (by rw [Polynomial.degree_X_pow]; exact htail_deg)
  have hP_deg : P.natDegree = d := by
    have hdeg_eq : P.degree = (d : WithBot ℕ) := by
      dsimp [P]
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact htail_deg),
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hP_eval : Polynomial.aeval ((D : ℂ) * z) P = 0 := by
    have hD_c : (D : ℂ) = (a : ℂ) := by exact_mod_cast hD_cast
    rw [hD_c]
    have hq'_sum : Polynomial.aeval z q' =
        (a : ℂ) * z ^ d + ∑ i ∈ Finset.range d, (q'.coeff i : ℂ) * z ^ i := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, add_comm]
      simp only [zsmul_eq_mul]
      rfl
    have hP_expand : Polynomial.aeval ((a : ℂ) * z) P =
        (a : ℂ) ^ (d - 1) * ((a : ℂ) * z ^ d +
          ∑ i ∈ Finset.range d, (q'.coeff i : ℂ) * z ^ i) := by
      simp only [P, tail, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      simp only [eq_intCast]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < d := Finset.mem_range.mp hi
        rw [mul_pow]
        have hexp : d - 1 - i + i = d - 1 := by omega
        calc
          (q'.coeff i : ℂ) * (a : ℂ) ^ (d - 1 - i) * ((a : ℂ) ^ i * z ^ i)
              = (a : ℂ) ^ (d - 1 - i + i) * ((q'.coeff i : ℂ) * z ^ i) := by
                  rw [pow_add]; ring
          _ = (a : ℂ) ^ (d - 1) * ((q'.coeff i : ℂ) * z ^ i) := by rw [hexp]
    rw [hP_expand, ← hq'_sum, hq'_eval, mul_zero]
  exact ⟨D, P, hD_pos, hP_monic, by rw [hP_deg]; exact hd_pos, hP_eval⟩

private lemma pow_reduce {w : ℂ} {P : ℤ[X]} (hmon : P.Monic) (hd : 0 < P.natDegree)
    (heval : Polynomial.aeval w P = 0) :
    ∀ e : ℕ, ∃ c : Fin P.natDegree → ℤ,
      w ^ e = ∑ i : Fin P.natDegree, (c i : ℂ) * w ^ i.val ∧
      ∀ i : Fin P.natDegree,
        (c i).natAbs ≤ (1 + ∑ j ∈ Finset.range P.natDegree, (P.coeff j).natAbs) ^ e := by
  set d := P.natDegree
  set C := 1 + ∑ j ∈ Finset.range d, (P.coeff j).natAbs
  have hw_d : w ^ d = -∑ i : Fin d, (P.coeff i.val : ℂ) * w ^ i.val := by
    have h0 := heval
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ] at h0
    simp only [zsmul_eq_mul] at h0
    have hlc : (P.coeff d : ℂ) = 1 := by
      have : P.coeff d = 1 := hmon.coeff_natDegree
      exact_mod_cast this
    rw [hlc, one_mul] at h0
    rw [Fin.sum_univ_eq_sum_range (fun i => (P.coeff i : ℂ) * w ^ i) d]
    linear_combination h0
  intro e
  induction e with
  | zero =>
    refine ⟨fun i => if i.val = 0 then 1 else 0, ?_, ?_⟩
    · have h0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
      · intro h; exact (h h0).elim
    · intro i
      dsimp only
      split_ifs <;> simp
  | succ e ih =>
    obtain ⟨c, hsum, hbd⟩ := ih
    let last : ℤ := c ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    let c' : Fin d → ℤ := fun i =>
      (if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0) - last * P.coeff i.val
    refine ⟨c', ?_, ?_⟩
    · have h1 : w ^ (e + 1) = ∑ i : Fin d, (c i : ℂ) * w ^ (i.val + 1) := by
        rw [pow_succ, hsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, pow_succ]
      rw [h1]
      have hsplit : ∑ i : Fin d, (c i : ℂ) * w ^ (i.val + 1) =
          (∑ i : Fin d, (if h : 0 < i.val then (c ⟨i.val - 1, by omega⟩ : ℂ) else 0) * w ^ i.val) +
          (last : ℂ) * w ^ d := by
        have hstep : ∀ i : Fin d, (c i : ℂ) * w ^ (i.val + 1) =
            (if i.val + 1 < d then (c i : ℂ) * w ^ (i.val + 1) else 0) +
            (if i.val = d - 1 then (last : ℂ) * w ^ d else 0) := by
          intro i
          by_cases hlt : i.val + 1 < d
          · have hne : i.val ≠ d - 1 := by omega
            simp [hlt, hne]
          · have heq : i.val = d - 1 := by omega
            have hi : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext heq
            have hpow : d - 1 + 1 = d := Nat.sub_add_cancel hd
            simp [hi, last, hpow]
        have hsum_shift :
            (∑ i : Fin d, if i.val + 1 < d then (c i : ℂ) * w ^ (i.val + 1) else 0) =
            ∑ i : Fin d, (if h : 0 < i.val then (c ⟨i.val - 1, by omega⟩ : ℂ) else 0) * w ^ i.val := by
          have hl : (∑ i : Fin d, if i.val + 1 < d then (c i : ℂ) * w ^ (i.val + 1) else 0) =
              ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => i.val + 1 < d),
                (c i : ℂ) * w ^ (i.val + 1) := (Finset.sum_filter _ _).symm
          have hr : (∑ i : Fin d, (if h : 0 < i.val then (c ⟨i.val - 1, by omega⟩ : ℂ) else 0) * w ^ i.val) =
              ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => 0 < i.val),
                (if h : 0 < i.val then (c ⟨i.val - 1, by omega⟩ : ℂ) else 0) * w ^ i.val := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [hl, hr]
          refine Finset.sum_bij (fun i hi => ⟨i.val + 1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro i₁ _ i₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            have hj0 : 0 < j.val := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro i _
            have hpos : 0 < i.val + 1 := Nat.succ_pos _
            simp [hpos]
        calc
          ∑ i : Fin d, (c i : ℂ) * w ^ (i.val + 1)
              = (∑ i : Fin d, if i.val + 1 < d then (c i : ℂ) * w ^ (i.val + 1) else 0) +
                (∑ i : Fin d, if i.val = d - 1 then (last : ℂ) * w ^ d else 0) := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ => hstep i
          _ = (∑ i : Fin d, (if h : 0 < i.val then (c ⟨i.val - 1, by omega⟩ : ℂ) else 0) * w ^ i.val) +
              (last : ℂ) * w ^ d := by
                rw [hsum_shift]
                congr 1
                rw [Finset.sum_eq_single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩]
                · simp
                · intro j _ hj
                  have hne : j.val ≠ d - 1 := fun h => hj (Fin.ext h)
                  simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsplit, hw_d, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c']
      push_cast
      split_ifs <;> ring
    · intro i
      have hterm1 : (if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0).natAbs ≤ C ^ e := by
        split_ifs
        · exact hbd _
        · simp
      have hterm2 : (last * P.coeff i.val).natAbs ≤ C ^ e * (P.coeff i.val).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (hbd _)
      have hcoeff_le : 1 + (P.coeff i.val).natAbs ≤ C := by
        dsimp [C]
        exact Nat.add_le_add_left (Finset.single_le_sum (f := fun j => (P.coeff j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr i.isLt)) 1
      calc
        (c' i).natAbs ≤ (if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0).natAbs +
            (last * P.coeff i.val).natAbs := Int.natAbs_sub_le _ _
        _ ≤ C ^ e + C ^ e * (P.coeff i.val).natAbs := Nat.add_le_add hterm1 hterm2
        _ = C ^ e * (1 + (P.coeff i.val).natAbs) := by ring
        _ ≤ C ^ e * C := Nat.mul_le_mul_left _ hcoeff_le
        _ = C ^ (e + 1) := by rw [pow_succ]

/- Section 2. Siegel's Lemma -/

private lemma siegel_lemma {N_var N_eq B : ℕ} (hN : 0 < N_var) (hB : 0 < B)
    (hdim : 2 * N_eq ≤ N_var) (A : Fin N_eq → Fin N_var → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ c : Fin N_var → ℤ, (∃ j, c j ≠ 0) ∧
      (∀ j, (c j).natAbs ≤ 2 * N_var * B) ∧
      (∀ i, ∑ j, A i j * c j = 0) := by
  classical
  by_cases hEq0 : N_eq = 0
  · refine ⟨fun _ => 1, ⟨⟨0, hN⟩, one_ne_zero⟩, ?_, ?_⟩
    · intro _; simp; nlinarith
    · intro i; exact (Nat.not_lt_zero i.val (hEq0 ▸ i.isLt)).elim
  have hEq_pos : 0 < N_eq := Nat.pos_of_ne_zero hEq0
  let H : ℕ := 2 * N_var * B
  have hH_pos : 0 < H := by positivity
  have hsum_bd : ∀ (x : Fin N_var → Fin (H + 1)) (i : Fin N_eq),
      (∑ j : Fin N_var, A i j * (x j : ℤ)).natAbs ≤ N_var * B * H := by
    intro x i
    calc
      (∑ j : Fin N_var, A i j * (x j : ℤ)).natAbs
          ≤ ∑ j : Fin N_var, (A i j * (x j : ℤ)).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _j : Fin N_var, B * H := Finset.sum_le_sum fun j _ => by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (hA i j) (Nat.lt_succ_iff.mp (x j).isLt)
      _ = N_var * B * H := by simp [mul_assoc]
  let φ : (Fin N_var → Fin (H + 1)) → (Fin N_eq → Fin (H ^ 2 + 1)) := fun x i =>
    let val : ℤ := (∑ j : Fin N_var, A i j * (x j : ℤ)) + ((N_var * B * H : ℕ) : ℤ)
    ⟨val.toNat, by
      have habs : ((∑ j : Fin N_var, A i j * (x j : ℤ)).natAbs : ℤ) ≤ ((N_var * B * H : ℕ) : ℤ) := by
        exact_mod_cast hsum_bd x i
      have hge : -((N_var * B * H : ℕ) : ℤ) ≤ ∑ j : Fin N_var, A i j * (x j : ℤ) :=
        (neg_le_neg habs).trans (neg_natAbs_le _)
      have hle : ∑ j : Fin N_var, A i j * (x j : ℤ) ≤ ((N_var * B * H : ℕ) : ℤ) :=
        (Int.le_natAbs).trans habs
      have h2eq : ((2 * (N_var * B * H) : ℕ) : ℤ) = ((H ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * (N_var * B * H) = H ^ 2 by dsimp [H]; ring)
      have hval_le : val ≤ ((H ^ 2 : ℕ) : ℤ) := by
        rw [← h2eq]
        have hval_def : val = (∑ j : Fin N_var, A i j * (x j : ℤ)) + ((N_var * B * H : ℕ) : ℤ) := rfl
        rw [hval_def]
        have htwice : ((2 * (N_var * B * H) : ℕ) : ℤ) = ((N_var * B * H : ℕ) : ℤ) + ((N_var * B * H : ℕ) : ℤ) := by
          push_cast; ring
        rw [htwice]
        linarith
      have hval_nn : 0 ≤ val := by
        have hval_def : val = (∑ j : Fin N_var, A i j * (x j : ℤ)) + ((N_var * B * H : ℕ) : ℤ) := rfl
        rw [hval_def]
        linarith
      have hcast : (val.toNat : ℤ) = val := Int.toNat_of_nonneg hval_nn
      omega⟩
  have hcard : Fintype.card (Fin N_eq → Fin (H ^ 2 + 1)) <
      Fintype.card (Fin N_var → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hlt : H ^ 2 + 1 < (H + 1) ^ 2 := by nlinarith
    calc
      (H ^ 2 + 1) ^ N_eq < ((H + 1) ^ 2) ^ N_eq := Nat.pow_lt_pow_left hlt hEq_pos.ne'
      _ = (H + 1) ^ (2 * N_eq) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ N_var := Nat.pow_le_pow_right (Nat.succ_pos H) hdim
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  refine ⟨fun j => (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hxy
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    have hx : (x j).val ≤ H := Nat.lt_succ_iff.mp (x j).isLt
    have hy : (y j).val ≤ H := Nat.lt_succ_iff.mp (y j).isLt
    have hsub : ((x j : ℤ) - (y j : ℤ)).natAbs ≤ H := by omega
    exact hsub
  · intro i
    have hi := congrArg Fin.val (congrFun hφ i)
    have hnn : ∀ z : Fin N_var → Fin (H + 1),
        0 ≤ (∑ j : Fin N_var, A i j * (z j : ℤ)) + ((N_var * B * H : ℕ) : ℤ) := by
      intro z
      have habs : ((∑ j : Fin N_var, A i j * (z j : ℤ)).natAbs : ℤ) ≤ ((N_var * B * H : ℕ) : ℤ) := by
        exact_mod_cast hsum_bd z i
      have hge := (neg_le_neg habs).trans (neg_natAbs_le _)
      linarith
    have hzx := Int.toNat_of_nonneg (hnn x)
    have hzy := Int.toNat_of_nonneg (hnn y)
    have hiZ : (((φ x i).val : ℕ) : ℤ) = (((φ y i).val : ℕ) : ℤ) := by exact_mod_cast hi
    dsimp [φ] at hiZ
    push_cast at hzx hzy
    rw [hzx, hzy] at hiZ
    have heq : (∑ j : Fin N_var, A i j * (x j : ℤ)) = ∑ j : Fin N_var, A i j * (y j : ℤ) := by
      linarith
    change ∑ j : Fin N_var, A i j * ((x j : ℤ) - (y j : ℤ)) = 0
    calc
      ∑ j : Fin N_var, A i j * ((x j : ℤ) - (y j : ℤ))
          = (∑ j : Fin N_var, A i j * (x j : ℤ)) - ∑ j : Fin N_var, A i j * (y j : ℤ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := sub_eq_zero.mpr heq

/- Section 3. Linear independence of exponentials -/

private lemma exp_linear_indep {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f μ : ι → ℂ) (hinj : Set.InjOn μ (s : Set ι))
    (hzero : ∀ w : ℂ, ∑ i ∈ s, f i * Complex.exp (μ i * w) = 0) :
    ∀ i ∈ s, f i = 0 := by
  induction s using Finset.induction_on generalizing f μ with
  | empty => intro i hi; simp at hi
  | @insert a s ha ih =>
    have hzero' : ∀ w : ℂ,
        f a + ∑ i ∈ s, f i * Complex.exp ((μ i - μ a) * w) = 0 := by
      intro w
      have hw := hzero w
      rw [Finset.sum_insert ha] at hw
      have hmul := congrArg (fun x => Complex.exp (-(μ a * w)) * x) hw
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      have hfa : Complex.exp (-(μ a * w)) * (f a * Complex.exp (μ a * w)) = f a := by
        calc
          Complex.exp (-(μ a * w)) * (f a * Complex.exp (μ a * w))
              = f a * (Complex.exp (-(μ a * w)) * Complex.exp (μ a * w)) := by ring
          _ = f a * Complex.exp (-(μ a * w) + μ a * w) := by rw [← Complex.exp_add]
          _ = f a := by rw [neg_add_cancel, Complex.exp_zero, mul_one]
      have hrest : ∀ i ∈ s,
          Complex.exp (-(μ a * w)) * (f i * Complex.exp (μ i * w)) =
          f i * Complex.exp ((μ i - μ a) * w) := by
        intro i _
        calc
          Complex.exp (-(μ a * w)) * (f i * Complex.exp (μ i * w))
              = f i * (Complex.exp (-(μ a * w)) * Complex.exp (μ i * w)) := by ring
          _ = f i * Complex.exp (-(μ a * w) + μ i * w) := by rw [← Complex.exp_add]
          _ = f i * Complex.exp ((μ i - μ a) * w) := by congr 2; ring
      rw [hfa, Finset.sum_congr rfl hrest] at hmul
      exact hmul
    have hderiv : ∀ w : ℂ,
        ∑ i ∈ s, (f i * (μ i - μ a)) * Complex.exp ((μ i - μ a) * w) = 0 := by
      intro w
      have hd_sum : HasDerivAt (fun z : ℂ => ∑ i ∈ s, f i * Complex.exp ((μ i - μ a) * z))
          (∑ i ∈ s, f i * (Complex.exp ((μ i - μ a) * w) * (μ i - μ a))) w := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hlin : HasDerivAt (fun z : ℂ => (μ i - μ a) * z) (μ i - μ a) w := by
          simpa using (hasDerivAt_id w).const_mul (μ i - μ a)
        exact (hlin.cexp).const_mul (f i)
      have hd1 : HasDerivAt (fun z : ℂ => f a + ∑ i ∈ s, f i * Complex.exp ((μ i - μ a) * z))
          (0 + ∑ i ∈ s, f i * (Complex.exp ((μ i - μ a) * w) * (μ i - μ a))) w :=
        (hasDerivAt_const w (f a)).add hd_sum
      have hd2 : HasDerivAt (fun z : ℂ => f a + ∑ i ∈ s, f i * Complex.exp ((μ i - μ a) * z)) 0 w := by
        have hfun : (fun z : ℂ => f a + ∑ i ∈ s, f i * Complex.exp ((μ i - μ a) * z)) = fun _ => 0 :=
          funext hzero'
        rw [hfun]
        exact hasDerivAt_const w 0
      have heq := hd1.unique hd2
      rw [zero_add] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hinj' : Set.InjOn (fun i => μ i - μ a) (s : Set ι) := by
      intro x hx y hy hxy
      exact hinj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) (sub_left_inj.mp hxy)
    have hs_zero : ∀ i ∈ s, f i * (μ i - μ a) = 0 := ih _ _ hinj' hderiv
    have hs_f : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hne : μ i - μ a ≠ 0 := by
        intro heq
        have := hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (sub_eq_zero.mp heq)
        exact ha (this ▸ hi)
      exact (mul_eq_zero.mp (hs_zero i hi)).resolve_right hne
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · have h0 := hzero' 0
      have hsum0 : ∑ j ∈ s, f j * Complex.exp ((μ j - μ i) * 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hs_f j hj, zero_mul]
      rw [hsum0, add_zero] at h0
      exact h0
    · exact hs_f i his

/- Section 4. Liouville's lower bound via `Matrix.charpoly` -/

private lemma coeff_prod_linear_bound (L : List (ℤ × ℤ)) (K : ℕ)
    (hL : ∀ p ∈ L, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ K) :
    ∀ j : ℕ, ((L.map (fun (p : ℤ × ℤ) => Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2)).prod.coeff j).natAbs ≤
      (1 + K) ^ L.length := by
  induction L with
  | nil =>
    intro j
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons p ps ih =>
    intro j
    have hp := hL p (by simp)
    have hps := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    set Q := (ps.map (fun (q : ℤ × ℤ) => Polynomial.C q.1 * Polynomial.X + Polynomial.C q.2)).prod
    have hcoeff : ((Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2) * Q).coeff j =
        (if 0 < j then p.1 * Q.coeff (j - 1) else 0) + p.2 * Q.coeff j := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
      congr 1
      cases j with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have h1 : (if 0 < j then p.1 * Q.coeff (j - 1) else 0).natAbs ≤ (1 + K) ^ ps.length := by
      split_ifs
      · rw [Int.natAbs_mul]
        calc
          p.1.natAbs * (Q.coeff (j - 1)).natAbs ≤ 1 * (1 + K) ^ ps.length :=
            Nat.mul_le_mul hp.1 (hps (j - 1))
          _ = (1 + K) ^ ps.length := one_mul _
      · simp
    have h2 : (p.2 * Q.coeff j).natAbs ≤ K * (1 + K) ^ ps.length := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hp.2 (hps j)
    calc
      ((if 0 < j then p.1 * Q.coeff (j - 1) else 0) + p.2 * Q.coeff j).natAbs
          ≤ (if 0 < j then p.1 * Q.coeff (j - 1) else 0).natAbs + (p.2 * Q.coeff j).natAbs :=
            Int.natAbs_add_le _ _
      _ ≤ (1 + K) ^ ps.length + K * (1 + K) ^ ps.length := Nat.add_le_add h1 h2
      _ = (1 + K) ^ ps.length * (1 + K) := by ring

private lemma charpoly_coeff_bound {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℤ) (K : ℕ) (hM : ∀ u v, (M u v).natAbs ≤ K) :
    ∀ j : ℕ, (M.charpoly.coeff j).natAbs ≤ (Fintype.card Idx).factorial * (1 + K) ^ Fintype.card Idx := by
  intro j
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  calc
    (∑ σ : Equiv.Perm Idx, ((Equiv.Perm.sign σ • ∏ u : Idx, M.charmatrix (σ u) u).coeff j)).natAbs
        ≤ ∑ σ : Equiv.Perm Idx, ((Equiv.Perm.sign σ • ∏ u : Idx, M.charmatrix (σ u) u).coeff j).natAbs :=
          natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm Idx, (1 + K) ^ Fintype.card Idx := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [Polynomial.coeff_smul, Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
          have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          change ((Equiv.Perm.sign σ : ℤ)).natAbs * ((∏ u : Idx, M.charmatrix (σ u) u).coeff j).natAbs ≤ _
          rw [hsign, one_mul]
          let L : List (ℤ × ℤ) := (Finset.univ : Finset Idx).toList.map fun u =>
            if σ u = u then (1, -M u u) else (0, -M (σ u) u)
          have hprod : (∏ u : Idx, M.charmatrix (σ u) u) =
              (L.map (fun (p : ℤ × ℤ) => Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2)).prod := by
            have h1 : (∏ u : Idx, M.charmatrix (σ u) u) =
                ((Finset.univ : Finset Idx).toList.map (fun u => M.charmatrix (σ u) u)).prod := by
              rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList (Finset.univ : Finset Idx),
                Multiset.map_coe, Multiset.prod_coe]
            rw [h1]
            simp only [L, List.map_map]
            congr 1
            refine List.map_congr_left fun u _ => ?_
            simp only [Function.comp_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
              Matrix.diagonal_apply]
            split_ifs with h
            · simp [h, sub_eq_add_neg]
            · simp [sub_eq_add_neg]
          rw [hprod]
          have hlen : L.length = Fintype.card Idx := by
            simp [L, Finset.length_toList]
          rw [← hlen]
          refine coeff_prod_linear_bound L K ?_ j
          intro p hp
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
          split_ifs
          · exact ⟨by simp, by simpa using hM u u⟩
          · exact ⟨by simp, by simpa using hM (σ u) u⟩
    _ = (Fintype.card Idx).factorial * (1 + K) ^ Fintype.card Idx := by
          simp [Fintype.card_perm]

private lemma liouville_matrix_lower_bound {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℤ) (basis : Idx → ℂ) (u₀ : Idx) (hu₀ : basis u₀ ≠ 0)
    (β : ℂ) (hβ : β ≠ 0)
    (heig : ∀ u : Idx, ∑ v : Idx, (M u v : ℂ) * basis v = β * basis u)
    (K : ℕ) (hM : ∀ u v, (M u v).natAbs ≤ K) :
    1 ≤ ((Fintype.card Idx * (Fintype.card Idx).factorial * (1 + K) ^ Fintype.card Idx : ℕ) : ℝ) * ‖β‖ := by
  classical
  let d := Fintype.card Idx
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨u₀⟩
  have hpow : ∀ n : ℕ, ∀ u : Idx, ∑ v : Idx, ((M ^ n) u v : ℂ) * basis v = β ^ n * basis u := by
    intro n
    induction n with
    | zero =>
      intro u
      simp [Matrix.one_apply]
    | succ n ih =>
      intro u
      have hmul : ∀ v, ((M ^ (n + 1)) u v : ℂ) = ∑ k : Idx, (M u k : ℂ) * ((M ^ n) k v : ℂ) := by
        intro v
        rw [pow_succ', Matrix.mul_apply]
        push_cast
        rfl
      calc
        ∑ v : Idx, ((M ^ (n + 1)) u v : ℂ) * basis v
            = ∑ v : Idx, (∑ k : Idx, (M u k : ℂ) * ((M ^ n) k v : ℂ)) * basis v :=
              Finset.sum_congr rfl fun v _ => by rw [hmul v]
        _ = ∑ k : Idx, (M u k : ℂ) * (∑ v : Idx, ((M ^ n) k v : ℂ) * basis v) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
        _ = ∑ k : Idx, (M u k : ℂ) * (β ^ n * basis k) :=
              Finset.sum_congr rfl fun k _ => by rw [ih k]
        _ = β ^ n * ∑ k : Idx, (M u k : ℂ) * basis k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = β ^ (n + 1) * basis u := by
              rw [heig u, pow_succ]; ring
  let P : ℤ[X] := M.charpoly
  have hP_eval : Polynomial.aeval β P = 0 := by
    have hzeroM : Polynomial.aeval M P = 0 := Matrix.aeval_self_charpoly M
    have hpoly : ∀ Q : ℤ[X],
        ∑ v : Idx, ((Polynomial.aeval M Q) u₀ v : ℂ) * basis v = Polynomial.aeval β Q * basis u₀ := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [map_add, Matrix.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
        rw [ihp, ihq]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, eq_intCast]
        have hmat : ∀ v, (((algebraMap ℤ (Matrix Idx Idx ℤ) a * M ^ n) u₀ v) : ℂ) =
            (a : ℂ) * ((M ^ n) u₀ v : ℂ) := by
          intro v
          rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
          push_cast; rfl
        calc
          ∑ v : Idx, (((algebraMap ℤ (Matrix Idx Idx ℤ) a * M ^ n) u₀ v) : ℂ) * basis v
              = ∑ v : Idx, (a : ℂ) * (((M ^ n) u₀ v : ℂ) * basis v) :=
                  Finset.sum_congr rfl fun v _ => by rw [hmat v, mul_assoc]
          _ = (a : ℂ) * (∑ v : Idx, ((M ^ n) u₀ v : ℂ) * basis v) := (Finset.mul_sum _ _ _).symm
          _ = (a : ℂ) * (β ^ n * basis u₀) := by rw [hpow n u₀]
          _ = (a : ℂ) * β ^ n * basis u₀ := by ring
    have h0 := hpoly P
    rw [hzeroM] at h0
    simp only [Matrix.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right hu₀
  have hP_deg : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim M
  have hP_mon : P.Monic := Matrix.charpoly_monic M
  have hex : ∃ j : ℕ, P.coeff j ≠ 0 := ⟨d, by rw [← hP_deg]; exact hP_mon.coeff_natDegree ▸ one_ne_zero⟩
  let r := Nat.find hex
  have hr_ne : P.coeff r ≠ 0 := Nat.find_spec hex
  have hr_le : r ≤ d := Nat.find_min' hex (by rw [← hP_deg]; exact hP_mon.coeff_natDegree ▸ one_ne_zero)
  have hr_min : ∀ j < r, P.coeff j = 0 := fun j hj => of_not_not (Nat.find_min hex hj)
  have hsplit : Polynomial.aeval β P =
      β ^ r * ((P.coeff r : ℂ) + ∑ j ∈ Finset.Ioc r d, (P.coeff j : ℂ) * β ^ (j - r)) := by
    rw [Polynomial.aeval_eq_sum_range' (show P.natDegree < d + 1 by omega)]
    simp only [zsmul_eq_mul]
    rw [show Finset.range (d + 1) = Finset.range r ∪ (Finset.Icc r d) from by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
    have hlow : ∑ j ∈ Finset.range r, (P.coeff j : ℂ) * β ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hr_min j (Finset.mem_range.mp hj), Int.cast_zero, zero_mul]
    rw [hlow, zero_add]
    have hIcc : Finset.Icc r d = insert r (Finset.Ioc r d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : r ≤ j := (Finset.mem_Ioc.mp hj).1.le
      calc
        (P.coeff j : ℂ) * β ^ j = (P.coeff j : ℂ) * (β ^ r * β ^ (j - r)) := by
          rw [← pow_add, Nat.add_sub_of_le hjr]
        _ = β ^ r * ((P.coeff j : ℂ) * β ^ (j - r)) := by ring
  have hrel : -(P.coeff r : ℂ) = ∑ j ∈ Finset.Ioc r d, (P.coeff j : ℂ) * β ^ (j - r) := by
    rw [hsplit] at hP_eval
    have hzero := (mul_eq_zero.mp hP_eval).resolve_left (pow_ne_zero r hβ)
    linear_combination -hzero
  by_cases hβ1 : ‖β‖ < 1
  · have hcr1 : (1 : ℝ) ≤ ‖-(P.coeff r : ℂ)‖ := by
      rw [norm_neg, Complex.norm_intCast, ← natAbs_cast_eq_abs]
      have hpos : (1 : ℕ) ≤ (P.coeff r).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr_ne)
      exact_mod_cast hpos
    have hbd_sum : ‖∑ j ∈ Finset.Ioc r d, (P.coeff j : ℂ) * β ^ (j - r)‖ ≤
        ((d * d.factorial * (1 + K) ^ d : ℕ) : ℝ) * ‖β‖ := by
      calc
        ‖∑ j ∈ Finset.Ioc r d, (P.coeff j : ℂ) * β ^ (j - r)‖
            ≤ ∑ j ∈ Finset.Ioc r d, ‖(P.coeff j : ℂ) * β ^ (j - r)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Ioc r d, ((d.factorial * (1 + K) ^ d : ℕ) : ℝ) * ‖β‖ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul, norm_pow, Complex.norm_intCast, ← natAbs_cast_eq_abs]
              have hcoeff_bd : ((P.coeff j).natAbs : ℝ) ≤ ((d.factorial * (1 + K) ^ d : ℕ) : ℝ) := by
                exact_mod_cast charpoly_coeff_bound M K hM j
              have hpow_le : ‖β‖ ^ (j - r) ≤ ‖β‖ := by
                have hge1 : 1 ≤ j - r := by have := (Finset.mem_Ioc.mp hj).1; omega
                calc
                  ‖β‖ ^ (j - r) ≤ ‖β‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hβ1.le hge1
                  _ = ‖β‖ := pow_one _
              exact mul_le_mul hcoeff_bd hpow_le (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = ((Finset.Ioc r d).card : ℝ) * (((d.factorial * (1 + K) ^ d : ℕ) : ℝ) * ‖β‖) := by
              simp
        _ ≤ (d : ℝ) * (((d.factorial * (1 + K) ^ d : ℕ) : ℝ) * ‖β‖) := by
              have hcard : (Finset.Ioc r d).card ≤ d := by
                rw [Nat.card_Ioc]; exact Nat.sub_le d r
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = ((d * d.factorial * (1 + K) ^ d : ℕ) : ℝ) * ‖β‖ := by
              push_cast; ring
    rw [← hrel] at hbd_sum
    exact hcr1.trans hbd_sum
  · push Not at hβ1
    have hcoeff_ge : (1 : ℝ) ≤ ((d * d.factorial * (1 + K) ^ d : ℕ) : ℝ) := by
      have h1 : 1 ≤ d * d.factorial * (1 + K) ^ d := by
        have hfac : 1 ≤ d.factorial := Nat.factorial_pos d
        have hpow_pos : 1 ≤ (1 + K) ^ d := Nat.one_le_pow d (1 + K) (by omega)
        exact Nat.mul_pos (Nat.mul_pos hd_pos hfac) hpow_pos
      exact_mod_cast h1
    nlinarith

/- Section 5. Schwarz's Lemma via iterated `dslope` and maximum modulus principle -/

private lemma factor_zeros (zs : List ℂ) (hnodup : zs.Nodup) :
    ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ c ∈ zs, F c = 0) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ z : ℂ, F z = (zs.map (fun c => z - c)).prod * g z := by
  induction zs with
  | nil =>
    intro F hF _
    exact ⟨F, hF, fun z => by simp⟩
  | cons c cs ih =>
    intro F hF hzeros
    rw [List.nodup_cons] at hnodup
    let F₁ : ℂ → ℂ := dslope F c
    have hF₁_diff : Differentiable ℂ F₁ := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hF.differentiableOn
    have hF_eq : ∀ z : ℂ, F z = (z - c) * F₁ z := by
      intro z
      by_cases hz : z = c
      · rw [hz, sub_self, zero_mul, hzeros c (by simp)]
      · dsimp [F₁]
        rw [dslope_of_ne _ hz, slope_def_field, hzeros c (by simp), sub_zero]
        have hne : z - c ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hne]
    have hF₁_zeros : ∀ c' ∈ cs, F₁ c' = 0 := by
      intro c' hc'
      have hne : c' - c ≠ 0 := sub_ne_zero.mpr (fun heq => hnodup.1 (heq ▸ hc'))
      have h0 := hzeros c' (by simp [hc'])
      rw [hF_eq c'] at h0
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨g, hg_diff, hg_eq⟩ := ih hnodup.2 F₁ hF₁_diff hF₁_zeros
    refine ⟨g, hg_diff, fun z => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hF_eq z, hg_eq z, mul_assoc]

private lemma schwarz_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {zs : List ℂ} (hnodup : zs.Nodup) (hzeros : ∀ c ∈ zs, F c = 0)
    {R B : ℝ} (hR : 0 < R) (_hB : 0 ≤ B)
    (hbound : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ B)
    (hzs_le : ∀ c ∈ zs, ‖c‖ ≤ R / 5)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ R / 5) :
    ‖F w₀‖ ≤ (1 / 2 : ℝ) ^ zs.length * B := by
  obtain ⟨g, hg_diff, hg_eq⟩ := factor_zeros zs hnodup F hF hzeros
  have hprod_lb : ∀ w : ℂ, ‖w‖ = R →
      (4 * R / 5) ^ zs.length ≤ ‖(zs.map (fun c => w - c)).prod‖ := by
    intro w hw
    rw [norm_list_prod, List.map_map]
    have hgen : ∀ l : List ℂ, (∀ c ∈ l, ‖c‖ ≤ R / 5) →
        (4 * R / 5) ^ l.length ≤ (l.map (fun c => ‖w - c‖)).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
        have hc : 4 * R / 5 ≤ ‖w - c‖ := by
          have htri := norm_sub_norm_le w c
          have hcle := hl c (by simp)
          linarith
        exact mul_le_mul hc (ih (fun x hx => hl x (by simp [hx])))
          (pow_nonneg (by linarith) _) (norm_nonneg _)
    exact hgen zs hzs_le
  have hprod_ub : ‖(zs.map (fun c => w₀ - c)).prod‖ ≤ (2 * R / 5) ^ zs.length := by
    rw [norm_list_prod, List.map_map]
    have hgen : ∀ l : List ℂ, (∀ c ∈ l, ‖c‖ ≤ R / 5) →
        (l.map (fun c => ‖w₀ - c‖)).prod ≤ (2 * R / 5) ^ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
        have hc : ‖w₀ - c‖ ≤ 2 * R / 5 := by
          calc
            ‖w₀ - c‖ ≤ ‖w₀‖ + ‖c‖ := norm_sub_le _ _
            _ ≤ R / 5 + R / 5 := add_le_add hw₀ (hl c (by simp))
            _ = 2 * R / 5 := by ring
        have hnn : 0 ≤ (cs.map (fun x => ‖w₀ - x‖)).prod :=
          List.prod_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
        exact mul_le_mul hc (ih (fun x hx => hl x (by simp [hx]))) hnn (by linarith)
    exact hgen zs hzs_le
  have hg_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R),
      ‖g w‖ ≤ B / (4 * R / 5) ^ zs.length := by
    intro w hw
    have hwsph : w ∈ Metric.sphere (0 : ℂ) R := frontier_ball_subset_sphere_zero R hw
    have hwnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hwsph
    have hpos : 0 < (4 * R / 5) ^ zs.length := pow_pos (by linarith) _
    have hple := hprod_lb w hwnorm
    have hFg := hbound w hwnorm
    rw [hg_eq w, norm_mul] at hFg
    rw [le_div_iff₀ hpos]
    calc
      ‖g w‖ * (4 * R / 5) ^ zs.length ≤ ‖g w‖ * ‖(zs.map (fun c => w - c)).prod‖ :=
        mul_le_mul_of_nonneg_left hple (norm_nonneg _)
      _ = ‖(zs.map (fun c => w - c)).prod‖ * ‖g w‖ := mul_comm _ _
      _ ≤ B := hFg
  have hw₀_cl : w₀ ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR.ne']
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hg_w₀ : ‖g w₀‖ ≤ B / (4 * R / 5) ^ zs.length :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg_diff.differentiableOn.diffContOnCl hg_front hw₀_cl
  rw [hg_eq w₀, norm_mul]
  have hratio : (2 * R / 5) / (4 * R / 5) = 1 / 2 := by
    field_simp [hR.ne']
    ring
  calc
    ‖(zs.map (fun c => w₀ - c)).prod‖ * ‖g w₀‖
        ≤ (2 * R / 5) ^ zs.length * (B / (4 * R / 5) ^ zs.length) :=
          mul_le_mul hprod_ub hg_w₀ (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = ((2 * R / 5) / (4 * R / 5)) ^ zs.length * B := by
          rw [← mul_div_assoc, mul_comm ((2 * R / 5) ^ zs.length) B, mul_div_assoc, ← div_pow,
            mul_comm]
    _ = (1 / 2 : ℝ) ^ zs.length * B := by rw [hratio]

/- Section 6. Main Six Exponentials proof for `{2, 3, 5}` -/

private lemma log235_injective :
    Function.Injective (fun n : ℕ × ℕ × ℕ =>
      (n.1 : ℂ) * (Real.log 2 : ℂ) + (n.2.1 : ℂ) * (Real.log 3 : ℂ) + (n.2.2 : ℂ) * (Real.log 5 : ℂ)) := by
  intro a b hab
  have hre : (a.1 : ℝ) * Real.log 2 + (a.2.1 : ℝ) * Real.log 3 + (a.2.2 : ℝ) * Real.log 5 =
      (b.1 : ℝ) * Real.log 2 + (b.2.1 : ℝ) * Real.log 3 + (b.2.2 : ℝ) * Real.log 5 := by
    have := congrArg Complex.re hab
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    exact this
  have hexp := congrArg Real.exp hre
  simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hexp
  have hnat : 2 ^ a.1 * 3 ^ a.2.1 * 5 ^ a.2.2 = 2 ^ b.1 * 3 ^ b.2.1 * 5 ^ b.2.2 := by
    exact_mod_cast hexp
  have hfac := congrArg Nat.factorization hnat
  have h2 : a.1 = b.1 := by
    have := congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    simp [Nat.factorization_mul, Nat.prime_two, Nat.prime_three, Nat.prime_five] at this
    exact this
  have h3 : a.2.1 = b.2.1 := by
    have := congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    simp [Nat.factorization_mul, Nat.prime_two, Nat.prime_three, Nat.prime_five] at this
    exact this
  have h5 : a.2.2 = b.2.2 := by
    have := congrArg (fun f : ℕ →₀ ℕ => f 5) hfac
    simp [Nat.factorization_mul, Nat.prime_two, Nat.prime_three, Nat.prime_five] at this
    exact this
  exact Prod.ext h2 (Prod.ext h3 h5)

private structure AlgTripleData where
  z₀ : ℂ
  z₁ : ℂ
  z₂ : ℂ
  D₀ : ℕ
  D₁ : ℕ
  D₂ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  C₀ : ℕ
  C₁ : ℕ
  C₂ : ℕ
  hD₀ : 0 < D₀
  hD₁ : 0 < D₁
  hD₂ : 0 < D₂
  hd₀ : 0 < d₀
  hd₁ : 0 < d₁
  hd₂ : 0 < d₂
  hC₀ : 1 ≤ C₀
  hC₁ : 1 ≤ C₁
  hC₂ : 1 ≤ C₂
  hred3 : ∀ e₀ e₁ e₂ : ℕ, ∃ c : (Fin d₀ × Fin d₁ × Fin d₂) → ℤ,
    ((D₀ : ℂ) * z₀) ^ e₀ * ((D₁ : ℂ) * z₁) ^ e₁ * ((D₂ : ℂ) * z₂) ^ e₂ =
      ∑ u : Fin d₀ × Fin d₁ × Fin d₂, (c u : ℂ) *
        (((D₀ : ℂ) * z₀) ^ u.1.val * ((D₁ : ℂ) * z₁) ^ u.2.1.val * ((D₂ : ℂ) * z₂) ^ u.2.2.val) ∧
    ∀ u, (c u).natAbs ≤ C₀ ^ e₀ * C₁ ^ e₁ * C₂ ^ e₂

private def AlgTripleData.Idx (T : AlgTripleData) := Fin T.d₀ × Fin T.d₁ × Fin T.d₂

private instance (T : AlgTripleData) : Fintype T.Idx := by
  dsimp [AlgTripleData.Idx]; infer_instance

private instance (T : AlgTripleData) : DecidableEq T.Idx := by
  dsimp [AlgTripleData.Idx]; infer_instance

private def AlgTripleData.basis (T : AlgTripleData) (u : T.Idx) : ℂ :=
  ((T.D₀ : ℂ) * T.z₀) ^ u.1.val * ((T.D₁ : ℂ) * T.z₁) ^ u.2.1.val * ((T.D₂ : ℂ) * T.z₂) ^ u.2.2.val

private def AlgTripleData.D_prod (T : AlgTripleData) : ℕ := T.D₀ * T.D₁ * T.D₂

private def AlgTripleData.B₀ (T : AlgTripleData) : ℕ :=
  30 * (T.D₀ * T.D₁ * T.D₂) * (T.C₀ * T.C₁ * T.C₂)

private lemma mk_algTripleData {z₀ z₁ z₂ : ℂ}
    (hz₀ : IsAlgebraic ℚ z₀) (hz₁ : IsAlgebraic ℚ z₁) (hz₂ : IsAlgebraic ℚ z₂) :
    ∃ T : AlgTripleData, T.z₀ = z₀ ∧ T.z₁ = z₁ ∧ T.z₂ = z₂ := by
  obtain ⟨D₀, P₀, hD₀, hP₀_mon, hP₀_deg, hP₀_ev⟩ := exists_monic_int_poly_of_isAlgebraic hz₀
  obtain ⟨D₁, P₁, hD₁, hP₁_mon, hP₁_deg, hP₁_ev⟩ := exists_monic_int_poly_of_isAlgebraic hz₁
  obtain ⟨D₂, P₂, hD₂, hP₂_mon, hP₂_deg, hP₂_ev⟩ := exists_monic_int_poly_of_isAlgebraic hz₂
  have hred₀ := pow_reduce hP₀_mon hP₀_deg hP₀_ev
  have hred₁ := pow_reduce hP₁_mon hP₁_deg hP₁_ev
  have hred₂ := pow_reduce hP₂_mon hP₂_deg hP₂_ev
  refine ⟨{
    z₀ := z₀, z₁ := z₁, z₂ := z₂
    D₀ := D₀, D₁ := D₁, D₂ := D₂
    d₀ := P₀.natDegree, d₁ := P₁.natDegree, d₂ := P₂.natDegree
    C₀ := 1 + ∑ j ∈ Finset.range P₀.natDegree, (P₀.coeff j).natAbs
    C₁ := 1 + ∑ j ∈ Finset.range P₁.natDegree, (P₁.coeff j).natAbs
    C₂ := 1 + ∑ j ∈ Finset.range P₂.natDegree, (P₂.coeff j).natAbs
    hD₀ := hD₀, hD₁ := hD₁, hD₂ := hD₂
    hd₀ := hP₀_deg, hd₁ := hP₁_deg, hd₂ := hP₂_deg
    hC₀ := Nat.le_add_right 1 _, hC₁ := Nat.le_add_right 1 _, hC₂ := Nat.le_add_right 1 _
    hred3 := fun e₀ e₁ e₂ => by
      obtain ⟨c₀, hs₀, hb₀⟩ := hred₀ e₀
      obtain ⟨c₁, hs₁, hb₁⟩ := hred₁ e₁
      obtain ⟨c₂, hs₂, hb₂⟩ := hred₂ e₂
      refine ⟨fun u => c₀ u.1 * c₁ u.2.1 * c₂ u.2.2, ?_, ?_⟩
      · rw [hs₀, hs₁, hs₂]
        calc
          (∑ i : Fin P₀.natDegree, (c₀ i : ℂ) * ((D₀ : ℂ) * z₀) ^ i.val) *
            (∑ j : Fin P₁.natDegree, (c₁ j : ℂ) * ((D₁ : ℂ) * z₁) ^ j.val) *
            (∑ l : Fin P₂.natDegree, (c₂ l : ℂ) * ((D₂ : ℂ) * z₂) ^ l.val)
              = (∑ i : Fin P₀.natDegree, ∑ j : Fin P₁.natDegree,
                  ((c₀ i : ℂ) * ((D₀ : ℂ) * z₀) ^ i.val) * ((c₁ j : ℂ) * ((D₁ : ℂ) * z₁) ^ j.val)) *
                (∑ l : Fin P₂.natDegree, (c₂ l : ℂ) * ((D₂ : ℂ) * z₂) ^ l.val) := by
                  congr 1
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i : Fin P₀.natDegree, ∑ j : Fin P₁.natDegree, ∑ l : Fin P₂.natDegree,
                ((c₀ i * c₁ j * c₂ l : ℤ) : ℂ) *
                  (((D₀ : ℂ) * z₀) ^ i.val * ((D₁ : ℂ) * z₁) ^ j.val * ((D₂ : ℂ) * z₂) ^ l.val) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by push_cast; ring
          _ = ∑ u : Fin P₀.natDegree × Fin P₁.natDegree × Fin P₂.natDegree,
                ((c₀ u.1 * c₁ u.2.1 * c₂ u.2.2 : ℤ) : ℂ) *
                  (((D₀ : ℂ) * z₀) ^ u.1.val * ((D₁ : ℂ) * z₁) ^ u.2.1.val * ((D₂ : ℂ) * z₂) ^ u.2.2.val) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun i _ => ?_
                exact (Fintype.sum_prod_type (fun p : Fin P₁.natDegree × Fin P₂.natDegree =>
                  ((c₀ i * c₁ p.1 * c₂ p.2 : ℤ) : ℂ) *
                    (((D₀ : ℂ) * z₀) ^ i.val * ((D₁ : ℂ) * z₁) ^ p.1.val * ((D₂ : ℂ) * z₂) ^ p.2.val))).symm
      · intro u
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hb₀ u.1) (hb₁ u.2.1)) (hb₂ u.2.2)
  }, rfl, rfl, rfl⟩

private lemma algTripleData_expand (T : AlgTripleData) (L S n₁ n₂ n₃ : ℕ)
    (hn₁ : n₁ ≤ S) (hn₂ : n₂ ≤ S) (hn₃ : n₃ ≤ S) (a b : Fin L) :
    ∃ coeff : T.Idx → ℤ,
      ((T.D_prod : ℂ) ^ (S * L)) *
        ((2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ : ℕ) : ℂ) ^ a.val *
        (T.z₀ ^ n₁ * T.z₁ ^ n₂ * T.z₂ ^ n₃) ^ b.val =
        ∑ u : T.Idx, (coeff u : ℂ) * T.basis u ∧
      ∀ u : T.Idx, (coeff u).natAbs ≤ T.B₀ ^ (S * L) := by
  obtain ⟨c, hceq, hcbd⟩ := T.hred3 (n₁ * b.val) (n₂ * b.val) (n₃ * b.val)
  have hle1 : n₁ * b.val ≤ S * L := Nat.mul_le_mul hn₁ b.isLt.le
  have hle2 : n₂ * b.val ≤ S * L := Nat.mul_le_mul hn₂ b.isLt.le
  have hle3 : n₃ * b.val ≤ S * L := Nat.mul_le_mul hn₃ b.isLt.le
  let scale : ℕ := (2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃) ^ a.val *
    T.D₀ ^ (S * L - n₁ * b.val) * T.D₁ ^ (S * L - n₂ * b.val) * T.D₂ ^ (S * L - n₃ * b.val)
  refine ⟨fun u => (scale : ℤ) * c u, ?_, ?_⟩
  · have hpow_id : ((T.D_prod : ℂ) ^ (S * L)) *
        ((2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ : ℕ) : ℂ) ^ a.val *
        (T.z₀ ^ n₁ * T.z₁ ^ n₂ * T.z₂ ^ n₃) ^ b.val =
        (scale : ℂ) *
          (((T.D₀ : ℂ) * T.z₀) ^ (n₁ * b.val) * ((T.D₁ : ℂ) * T.z₁) ^ (n₂ * b.val) *
           ((T.D₂ : ℂ) * T.z₂) ^ (n₃ * b.val)) := by
      dsimp [scale, AlgTripleData.D_prod]
      push_cast
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      simp only [← pow_mul]
      have h0 : (T.D₀ : ℂ) ^ (S * L - n₁ * b.val) * (T.D₀ : ℂ) ^ (n₁ * b.val) = (T.D₀ : ℂ) ^ (S * L) := by
        rw [← pow_add, Nat.sub_add_cancel hle1]
      have h1 : (T.D₁ : ℂ) ^ (S * L - n₂ * b.val) * (T.D₁ : ℂ) ^ (n₂ * b.val) = (T.D₁ : ℂ) ^ (S * L) := by
        rw [← pow_add, Nat.sub_add_cancel hle2]
      have h2 : (T.D₂ : ℂ) ^ (S * L - n₃ * b.val) * (T.D₂ : ℂ) ^ (n₃ * b.val) = (T.D₂ : ℂ) ^ (S * L) := by
        rw [← pow_add, Nat.sub_add_cancel hle3]
      calc
        (T.D₀ : ℂ) ^ (S * L) * (T.D₁ : ℂ) ^ (S * L) * (T.D₂ : ℂ) ^ (S * L) *
            (2 ^ (n₁ * a.val) * 3 ^ (n₂ * a.val) * 5 ^ (n₃ * a.val)) *
            (T.z₀ ^ (n₁ * b.val) * T.z₁ ^ (n₂ * b.val) * T.z₂ ^ (n₃ * b.val))
            = (2 ^ (n₁ * a.val) * 3 ^ (n₂ * a.val) * 5 ^ (n₃ * a.val)) *
              ((T.D₀ : ℂ) ^ (S * L) * T.z₀ ^ (n₁ * b.val)) *
              ((T.D₁ : ℂ) ^ (S * L) * T.z₁ ^ (n₂ * b.val)) *
              ((T.D₂ : ℂ) ^ (S * L) * T.z₂ ^ (n₃ * b.val)) := by ring
        _ = (2 ^ (n₁ * a.val) * 3 ^ (n₂ * a.val) * 5 ^ (n₃ * a.val)) *
              ((T.D₀ : ℂ) ^ (S * L - n₁ * b.val) * (T.D₀ : ℂ) ^ (n₁ * b.val) * T.z₀ ^ (n₁ * b.val)) *
              ((T.D₁ : ℂ) ^ (S * L - n₂ * b.val) * (T.D₁ : ℂ) ^ (n₂ * b.val) * T.z₁ ^ (n₂ * b.val)) *
              ((T.D₂ : ℂ) ^ (S * L - n₃ * b.val) * (T.D₂ : ℂ) ^ (n₃ * b.val) * T.z₂ ^ (n₃ * b.val)) := by
                rw [h0, h1, h2]
        _ = _ := by ring
    rw [hpow_id, hceq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by dsimp [AlgTripleData.basis]; push_cast; ring
  · intro u
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hbase30 : 2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ ≤ 30 ^ S := by
      calc
        2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ ≤ 2 ^ S * 3 ^ S * 5 ^ S :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn₁)
            (Nat.pow_le_pow_right (by decide) hn₂))
            (Nat.pow_le_pow_right (by decide) hn₃)
        _ = 30 ^ S := by rw [← mul_pow, ← mul_pow]; norm_num
    have ha_le : (2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃) ^ a.val ≤ 30 ^ (S * L) := by
      calc
        (2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃) ^ a.val ≤ (30 ^ S) ^ a.val := Nat.pow_le_pow_left hbase30 _
        _ ≤ (30 ^ S) ^ L := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) a.isLt.le
        _ = 30 ^ (S * L) := by rw [← pow_mul]
    have hD_le : T.D₀ ^ (S * L - n₁ * b.val) * T.D₁ ^ (S * L - n₂ * b.val) * T.D₂ ^ (S * L - n₃ * b.val) ≤
        T.D_prod ^ (S * L) := by
      dsimp [AlgTripleData.D_prod]
      rw [mul_pow, mul_pow]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_right T.hD₀ (Nat.sub_le _ _))
          (Nat.pow_le_pow_right T.hD₁ (Nat.sub_le _ _)))
        (Nat.pow_le_pow_right T.hD₂ (Nat.sub_le _ _))
    have hC_le : (c u).natAbs ≤ (T.C₀ * T.C₁ * T.C₂) ^ (S * L) := by
      refine (hcbd u).trans ?_
      rw [mul_pow, mul_pow]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_right T.hC₀ hle1)
          (Nat.pow_le_pow_right T.hC₁ hle2))
        (Nat.pow_le_pow_right T.hC₂ hle3)
    have hscale_eq : scale = (2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃) ^ a.val *
        (T.D₀ ^ (S * L - n₁ * b.val) * T.D₁ ^ (S * L - n₂ * b.val) * T.D₂ ^ (S * L - n₃ * b.val)) := by
      dsimp [scale]; ring
    calc
      scale * (c u).natAbs
          ≤ (30 ^ (S * L) * T.D_prod ^ (S * L)) * (T.C₀ * T.C₁ * T.C₂) ^ (S * L) := by
            rw [hscale_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul ha_le hD_le) hC_le
      _ = T.B₀ ^ (S * L) := by dsimp [AlgTripleData.B₀, AlgTripleData.D_prod]; rw [← mul_pow, ← mul_pow]

private lemma pt_norm_le (S n₁ n₂ n₃ : ℕ) (h1 : n₁ ≤ S) (h2 : n₂ ≤ S) (h3 : n₃ ≤ S) :
    ‖(n₁ : ℂ) * (Real.log 2 : ℂ) + (n₂ : ℂ) * (Real.log 3 : ℂ) + (n₃ : ℂ) * (Real.log 5 : ℂ)‖ ≤
      10 * (S : ℝ) := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlog2_le : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog3_le : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog5_le : Real.log 5 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hn1R : (n₁ : ℝ) ≤ S := by exact_mod_cast h1
  have hn2R : (n₂ : ℝ) ≤ S := by exact_mod_cast h2
  have hn3R : (n₃ : ℝ) ≤ S := by exact_mod_cast h3
  calc
    ‖(n₁ : ℂ) * (Real.log 2 : ℂ) + (n₂ : ℂ) * (Real.log 3 : ℂ) + (n₃ : ℂ) * (Real.log 5 : ℂ)‖
        ≤ ‖(n₁ : ℂ) * (Real.log 2 : ℂ) + (n₂ : ℂ) * (Real.log 3 : ℂ)‖ +
          ‖(n₃ : ℂ) * (Real.log 5 : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖(n₁ : ℂ) * (Real.log 2 : ℂ)‖ + ‖(n₂ : ℂ) * (Real.log 3 : ℂ)‖ +
        ‖(n₃ : ℂ) * (Real.log 5 : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = (n₁ : ℝ) * Real.log 2 + (n₂ : ℝ) * Real.log 3 + (n₃ : ℝ) * Real.log 5 := by
          simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hlog2_nn, abs_of_nonneg hlog3_nn, abs_of_nonneg hlog5_nn]
    _ ≤ (S : ℝ) * 2 + (S : ℝ) * 3 + (S : ℝ) * 5 := by nlinarith
    _ = 10 * (S : ℝ) := by ring

private lemma nonvanish_on_cubes (F : ℂ → ℂ) (hF_diff : Differentiable ℂ F)
    (hF_nz : ∃ w : ℂ, F w ≠ 0) (M A_base B_exp : ℕ) (hM_pos : 0 < M)
    (hbound : ∀ U : ℕ, M ≤ U → ∀ w : ℂ, ‖w‖ = 50 * (U : ℝ) →
      ‖F w‖ ≤ (A_base : ℝ) * (3 : ℝ) ^ (B_exp * U)) :
    ∃ U : ℕ, ¬ (∀ n₁ n₂ n₃ : ℕ, n₁ < U → n₂ < U → n₃ < U →
      F ((n₁ : ℂ) * (Real.log 2 : ℂ) + (n₂ : ℂ) * (Real.log 3 : ℂ) + (n₃ : ℂ) * (Real.log 5 : ℂ)) = 0) := by
  classical
  let pt : ℕ × ℕ × ℕ → ℂ := fun n =>
    (n.1 : ℂ) * (Real.log 2 : ℂ) + (n.2.1 : ℂ) * (Real.log 3 : ℂ) + (n.2.2 : ℂ) * (Real.log 5 : ℂ)
  by_contra hall_zero
  push Not at hall_zero
  obtain ⟨w_star, hw_star⟩ := hF_nz
  have hnorm_pos : 0 < ‖F w_star‖ := norm_pos_iff.mpr hw_star
  let A_up : ℕ := (A_base + 1) * (3 ^ B_exp)
  obtain ⟨K_up, hK_up⟩ : ∃ K_up : ℕ, A_up ≤ 2 ^ K_up := ⟨A_up, Nat.le_of_lt Nat.lt_two_pow_self⟩
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (‖w_star‖ / 10 + 1 / ‖F w_star‖)
  let U : ℕ := max (max M (T₀ + 1)) (K_up + 2)
  have hUM : M ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU_pos : 0 < U := lt_of_lt_of_le hM_pos hUM
  have hR_pos : 0 < 50 * (U : ℝ) := by positivity
  have hw_star_le : ‖w_star‖ ≤ 50 * (U : ℝ) / 5 := by
    have h1 : ‖w_star‖ / 10 < (T₀ : ℝ) := lt_of_le_of_lt (by linarith [div_pos one_pos hnorm_pos]) hT₀
    have h2 : (T₀ : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ T₀) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  let cube : Finset (Fin U × Fin U × Fin U) := Finset.univ
  let zs : List ℂ := cube.toList.map (fun n => pt (n.1.val, n.2.1.val, n.2.2.val))
  have hzs_nodup : zs.Nodup := by
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro a b hab
    have heq := log235_injective hab
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq))
      (Prod.ext (Fin.ext (congrArg (fun x => x.2.1) heq))
        (Fin.ext (congrArg (fun x => x.2.2) heq)))
  have hzs_len : zs.length = U ^ 3 := by
    simp [zs, cube, Finset.length_toList, pow_three]
  have hzs_zeros : ∀ x ∈ zs, F x = 0 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact hall_zero U n.1.val n.2.1.val n.2.2.val n.1.isLt n.2.1.isLt n.2.2.isLt
  have hzs_le : ∀ x ∈ zs, ‖x‖ ≤ 50 * (U : ℝ) / 5 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    have h10 := pt_norm_le U n.1.val n.2.1.val n.2.2.val n.1.isLt.le n.2.1.isLt.le n.2.2.isLt.le
    linarith
  have hB_le : (A_base : ℝ) * (3 : ℝ) ^ (B_exp * U) ≤ ((2 : ℝ) ^ K_up) ^ U := by
    have h1 : A_base ≤ (A_base + 1) ^ U :=
      (Nat.le_succ A_base).trans (Nat.le_self_pow hU_pos.ne' _)
    have h2 : A_base * 3 ^ (B_exp * U) ≤ A_up ^ U := by
      have hmul_pow : A_up ^ U = (A_base + 1) ^ U * 3 ^ (B_exp * U) := by
        dsimp [A_up]
        rw [mul_pow, ← pow_mul]
      rw [hmul_pow]
      exact Nat.mul_le_mul_right _ h1
    have h3 : A_up ^ U ≤ (2 ^ K_up) ^ U := Nat.pow_le_pow_left hK_up U
    have h4 : A_base * 3 ^ (B_exp * U) ≤ (2 ^ K_up) ^ U := h2.trans h3
    exact_mod_cast h4
  have hsch := schwarz_bound hF_diff hzs_nodup hzs_zeros hR_pos (by positivity)
    (hbound U hUM) hzs_le hw_star_le
  rw [hzs_len] at hsch
  have hU3_gt : K_up * U + U < U ^ 3 := by
    have hUK : K_up + 2 ≤ U := le_max_right _ _
    have hU2 : 2 ≤ U := by omega
    nlinarith [sq_nonneg U]
  have hinv : 1 / ‖F w_star‖ < (2 : ℝ) ^ U := by
    have h1 : 1 / ‖F w_star‖ < (T₀ : ℝ) := lt_of_le_of_lt (by linarith [norm_nonneg w_star]) hT₀
    have h2 : (T₀ : ℝ) < (U : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self T₀) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 : (U : ℝ) < (2 : ℝ) ^ U := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hmul : ((1 / 2 : ℝ) ^ (U ^ 3)) * ((2 : ℝ) ^ K_up) ^ U < ‖F w_star‖ := by
    rw [← pow_mul, one_div, inv_pow, ← div_eq_inv_mul]
    rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have h1 : (2 : ℝ) ^ (K_up * U) * (1 / ‖F w_star‖) < (2 : ℝ) ^ (K_up * U) * (2 : ℝ) ^ U :=
      mul_lt_mul_of_pos_left hinv (pow_pos (by norm_num) _)
    have h2 : (2 : ℝ) ^ (K_up * U) * (2 : ℝ) ^ U < (2 : ℝ) ^ (U ^ 3) := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hU3_gt
    have h3 : (2 : ℝ) ^ (K_up * U) / ‖F w_star‖ < (2 : ℝ) ^ (U ^ 3) := by
      rw [div_eq_mul_inv]
      simpa [one_div] using h1.trans h2
    have h4 := (div_lt_iff₀ hnorm_pos).mp h3
    linarith
  have hcontra : ‖F w_star‖ < ‖F w_star‖ :=
    calc
      ‖F w_star‖ ≤ (1 / 2 : ℝ) ^ (U ^ 3) * ((A_base : ℝ) * (3 : ℝ) ^ (B_exp * U)) := hsch
      _ ≤ (1 / 2 : ℝ) ^ (U ^ 3) * ((2 : ℝ) ^ K_up) ^ U :=
            mul_le_mul_of_nonneg_left hB_le (pow_nonneg (by norm_num) _)
      _ < ‖F w_star‖ := hmul
  exact lt_irrefl _ hcontra

private lemma combine_nat_bound (d C_mul D_prod B₀ T_re M L S K_β : ℕ)
    (hB₀ : 2 ≤ B₀) (hMS : M ≤ S) (hS_pos : 0 < S) (hL_pos : 0 < L)
    (hK_le : K_β ≤ d * (2 * L ^ 4 * B₀ ^ (2 * (S * L))) * C_mul) :
    (d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) *
      (2 * L ^ 4 * B₀ ^ (M * L)) * 3 ^ (T_re * (S * L)) ≤
      ((d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod *
        (2 ^ (4 * d + 8)) * (B₀ ^ (2 * d + 2)) * (3 ^ T_re)) ^ (S * L) := by
  have hSL_pos : 0 < S * L := Nat.mul_pos hS_pos hL_pos
  have hL_le_2SL : L ≤ 2 ^ (S * L) := by
    calc
      L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (S * L) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left L hS_pos)
  have h1K_le : 1 + K_β ≤ (2 * d * C_mul + 2) * (2 ^ (4 * (S * L))) * (B₀ ^ (2 * (S * L))) := by
    have h4 : (2 ^ (S * L)) ^ 4 = 2 ^ (4 * (S * L)) := by rw [← pow_mul, mul_comm]
    have hH_le : 2 * L ^ 4 * B₀ ^ (2 * (S * L)) ≤ 2 * (2 ^ (4 * (S * L))) * B₀ ^ (2 * (S * L)) := by
      rw [← h4]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hL_le_2SL 4))
    have h1_le : 1 ≤ 2 * (2 ^ (4 * (S * L))) * B₀ ^ (2 * (S * L)) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))
    calc
      1 + K_β ≤ 2 * (2 ^ (4 * (S * L))) * B₀ ^ (2 * (S * L)) +
          d * (2 * (2 ^ (4 * (S * L))) * B₀ ^ (2 * (S * L))) * C_mul :=
            Nat.add_le_add h1_le (hK_le.trans (Nat.mul_le_mul_right C_mul (Nat.mul_le_mul_left d hH_le)))
      _ = (2 * d * C_mul + 2) * 2 ^ (4 * (S * L)) * B₀ ^ (2 * (S * L)) := by ring
  have h1K_pow : (1 + K_β) ^ d ≤
      (2 * d * C_mul + 2) ^ d * 2 ^ (4 * d * (S * L)) * B₀ ^ (2 * d * (S * L)) := by
    calc
      (1 + K_β) ^ d ≤ ((2 * d * C_mul + 2) * 2 ^ (4 * (S * L)) * B₀ ^ (2 * (S * L))) ^ d :=
        Nat.pow_le_pow_left h1K_le d
      _ = (2 * d * C_mul + 2) ^ d * 2 ^ (4 * d * (S * L)) * B₀ ^ (2 * d * (S * L)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
  have h2L4 : 2 * L ^ 4 ≤ 2 ^ (8 * (S * L)) := by
    calc
      2 * L ^ 4 ≤ 2 ^ (4 * (S * L)) * (2 ^ (S * L)) ^ 4 := by
        have h2le : 2 ≤ 2 ^ (4 * (S * L)) := by
          calc
            2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (4 * (S * L)) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mul_le_mul h2le (Nat.pow_le_pow_left hL_le_2SL 4)
      _ = 2 ^ (8 * (S * L)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hBM : B₀ ^ (M * L) ≤ B₀ ^ (2 * (S * L)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hbase_pow : (d * d.factorial * (2 * d * C_mul + 2) ^ d) ≤
      (d * d.factorial * (2 * d * C_mul + 2) ^ d) ^ (S * L) :=
    Nat.le_self_pow hSL_pos.ne' _
  calc
    (d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) *
        (2 * L ^ 4 * B₀ ^ (M * L)) * 3 ^ (T_re * (S * L))
        ≤ (d * d.factorial * ((2 * d * C_mul + 2) ^ d * 2 ^ (4 * d * (S * L)) * B₀ ^ (2 * d * (S * L)))) *
          D_prod ^ (S * L) * (2 ^ (8 * (S * L)) * B₀ ^ (2 * (S * L))) * 3 ^ (T_re * (S * L)) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1K_pow))
              (Nat.mul_le_mul h2L4 hBM))
    _ = (d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod ^ (S * L) *
        (2 ^ (4 * d + 8)) ^ (S * L) * (B₀ ^ (2 * d + 2)) ^ (S * L) * (3 ^ T_re) ^ (S * L) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
          have h2exp : 2 ^ (4 * d * (S * L)) * 2 ^ (8 * (S * L)) = 2 ^ ((4 * d + 8) * (S * L)) := by
            rw [← pow_add]; congr 1; ring
          have hBexp : B₀ ^ (2 * d * (S * L)) * B₀ ^ (2 * (S * L)) = B₀ ^ ((2 * d + 2) * (S * L)) := by
            rw [← pow_add]; congr 1; ring
          calc
            (d * d.factorial * ((2 * d * C_mul + 2) ^ d * 2 ^ (4 * d * (S * L)) * B₀ ^ (2 * d * (S * L)))) *
                D_prod ^ (S * L) * (2 ^ (8 * (S * L)) * B₀ ^ (2 * (S * L))) * 3 ^ (T_re * (S * L))
                = (d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod ^ (S * L) *
                  (2 ^ (4 * d * (S * L)) * 2 ^ (8 * (S * L))) *
                  (B₀ ^ (2 * d * (S * L)) * B₀ ^ (2 * (S * L))) * 3 ^ (T_re * (S * L)) := by ring
            _ = _ := by rw [h2exp, hBexp]
    _ ≤ (d * d.factorial * (2 * d * C_mul + 2) ^ d) ^ (S * L) * D_prod ^ (S * L) *
        (2 ^ (4 * d + 8)) ^ (S * L) * (B₀ ^ (2 * d + 2)) ^ (S * L) * (3 ^ T_re) ^ (S * L) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ hbase_pow)))
    _ = ((d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod *
        (2 ^ (4 * d + 8)) * (B₀ ^ (2 * d + 2)) * (3 ^ T_re)) ^ (S * L) := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]

private lemma combine_real_to_nat (d C_mul D_prod B₀ T_re M L S K_β : ℕ) (a_norm : ℝ)
    (hB₀ : 2 ≤ B₀) (hMS : M ≤ S) (hS_pos : 0 < S) (hL_pos : 0 < L)
    (hK_le : K_β ≤ d * (2 * L ^ 4 * B₀ ^ (2 * (S * L))) * C_mul)
    (hliouv : 1 ≤ ((d * d.factorial * (1 + K_β) ^ d : ℕ) : ℝ) * (((D_prod ^ (S * L) : ℕ) : ℝ) * a_norm))
    (hschS : a_norm ≤ (1 / 2 : ℝ) ^ (S ^ 3) * (((2 * L ^ 4 * B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L)))) :
    2 ^ (S ^ 3) ≤
      ((d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod *
        (2 ^ (4 * d + 8)) * (B₀ ^ (2 * d + 2)) * (3 ^ T_re)) ^ (S * L) := by
  have hprod1 : (1 : ℝ) ≤
      (((d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) : ℕ) : ℝ) *
      (((2 * L ^ 4 * B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L))) *
      (1 / 2 : ℝ) ^ (S ^ 3) := by
    have hliouv' : (1 : ℝ) ≤ (((d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) : ℕ) : ℝ) * a_norm := by
      push_cast at hliouv ⊢
      linarith
    calc
      (1 : ℝ) ≤ (((d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) : ℕ) : ℝ) * a_norm := hliouv'
      _ ≤ (((d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) ^ (S ^ 3) * (((2 * L ^ 4 * B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L)))) :=
            mul_le_mul_of_nonneg_left hschS (by positivity)
      _ = _ := by ring
  have hprod2 : (2 : ℝ) ^ (S ^ 3) ≤
      (((d * d.factorial * (1 + K_β) ^ d) * D_prod ^ (S * L) *
        (2 * L ^ 4 * B₀ ^ (M * L)) * 3 ^ (T_re * (S * L)) : ℕ) : ℝ) := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (S ^ 3) := pow_pos (by norm_num) _
    have hmul2 := mul_le_mul_of_nonneg_right hprod1 hpos2.le
    rw [one_mul, mul_assoc, one_div, inv_pow, inv_mul_cancel₀ hpos2.ne', mul_one] at hmul2
    push_cast at hmul2 ⊢
    linarith
  have hnat_le := combine_nat_bound d C_mul D_prod B₀ T_re M L S K_β hB₀ hMS hS_pos hL_pos hK_le
  have hreal : ((2 ^ (S ^ 3) : ℕ) : ℝ) ≤
      ((((d * d.factorial * (2 * d * C_mul + 2) ^ d) * D_prod *
        (2 ^ (4 * d + 8)) * (B₀ ^ (2 * d + 2)) * (3 ^ T_re)) ^ (S * L) : ℕ) : ℝ) := by
    have hcast : (((2 ^ (S ^ 3) : ℕ) : ℝ)) = (2 : ℝ) ^ (S ^ 3) := by push_cast; rfl
    rw [hcast]
    exact hprod2.trans (by exact_mod_cast hnat_le)
  exact_mod_cast hreal

private lemma six_exp_from_data (T : AlgTripleData) (t : ℂ)
    (ht_re : t.re = 0) (ht_im_ne : t.im ≠ 0)
    (hz₀_eq : Complex.exp (t * (Real.log 2 : ℂ)) = T.z₀)
    (hz₁_eq : Complex.exp (t * (Real.log 3 : ℂ)) = T.z₁)
    (hz₂_eq : Complex.exp (t * (Real.log 5 : ℂ)) = T.z₂) : False := by
  classical
  let d : ℕ := Fintype.card T.Idx
  have hd_eq : d = T.d₀ * (T.d₁ * T.d₂) := by
    dsimp [d, AlgTripleData.Idx]
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.mul_pos T.hd₀ (Nat.mul_pos T.hd₁ T.hd₂)
  have hD_prod_pos : 0 < T.D_prod := Nat.mul_pos (Nat.mul_pos T.hD₀ T.hD₁) T.hD₂
  have hC_prod_pos : 1 ≤ T.C₀ * T.C₁ * T.C₂ := Nat.mul_pos (Nat.mul_pos T.hC₀ T.hC₁) T.hC₂
  have hB₀_ge : 2 ≤ T.B₀ := by
    dsimp [AlgTripleData.B₀]
    have h1 : 1 ≤ T.D₀ * T.D₁ * T.D₂ := hD_prod_pos
    nlinarith
  let u₀ : T.Idx := (⟨0, T.hd₀⟩, ⟨0, T.hd₁⟩, ⟨0, T.hd₂⟩)
  have hbasis_u₀ : T.basis u₀ = 1 := by simp [AlgTripleData.basis, u₀]
  choose M_prod hM_prod_eq hM_prod_bd using fun (u v : T.Idx) =>
    T.hred3 (u.1.val + v.1.val) (u.2.1.val + v.2.1.val) (u.2.2.val + v.2.2.val)
  let C_mul : ℕ := T.C₀ ^ (2 * T.d₀) * T.C₁ ^ (2 * T.d₁) * T.C₂ ^ (2 * T.d₂)
  have hM_prod_le : ∀ u v k : T.Idx, (M_prod u v k).natAbs ≤ C_mul := by
    intro u v k
    refine (hM_prod_bd u v k).trans ?_
    dsimp [C_mul]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right T.hC₀ (by omega))
        (Nat.pow_le_pow_right T.hC₁ (by omega)))
      (Nat.pow_le_pow_right T.hC₂ (by omega))
  have hbasis_mul : ∀ u v : T.Idx, T.basis u * T.basis v = ∑ k : T.Idx, (M_prod u v k : ℂ) * T.basis k := by
    intro u v
    have hmul : T.basis u * T.basis v =
        ((T.D₀ : ℂ) * T.z₀) ^ (u.1.val + v.1.val) *
        ((T.D₁ : ℂ) * T.z₁) ^ (u.2.1.val + v.2.1.val) *
        ((T.D₂ : ℂ) * T.z₂) ^ (u.2.2.val + v.2.2.val) := by
      dsimp [AlgTripleData.basis]; rw [pow_add, pow_add, pow_add]; ring
    rw [hmul, hM_prod_eq u v]
    rfl
  let T_re : ℕ := Nat.ceil (50 * (1 + ‖t‖)) + 1
  let C_comb : ℕ :=
    (d * d.factorial * (2 * d * C_mul + 2) ^ d) *
    T.D_prod *
    (2 ^ (4 * d + 8)) *
    (T.B₀ ^ (2 * d + 2)) *
    (3 ^ T_re)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, C_comb ≤ 2 ^ Q := ⟨C_comb, Nat.le_of_lt Nat.lt_two_pow_self⟩
  let k : ℕ := 2 * d * Q + 1
  have hk_pos : 0 < k := by omega
  let M : ℕ := k ^ 2
  let L : ℕ := 2 * d * k ^ 3
  have hM_pos : 0 < M := Nat.pow_pos hk_pos
  have hL_pos : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) (Nat.pow_pos hk_pos)
  -- Siegel system
  let EqIdx := (Fin M × Fin M × Fin M) × T.Idx
  let VarIdx := Fin L × Fin L
  have hcard_var : Fintype.card VarIdx = L * L := by simp [VarIdx]
  have hcard_eq : Fintype.card EqIdx = M * M * M * d := by
    dsimp [EqIdx, d]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let eVar : VarIdx ≃ Fin (L * L) := Fintype.equivFinOfCardEq hcard_var
  let eEq : EqIdx ≃ Fin (M * M * M * d) := Fintype.equivFinOfCardEq hcard_eq
  choose coeffM hcoeffM_eq hcoeffM_bd using fun (n : Fin M × Fin M × Fin M) (p : VarIdx) =>
    algTripleData_expand T L M n.1.val n.2.1.val n.2.2.val n.1.isLt.le n.2.1.isLt.le n.2.2.isLt.le p.1 p.2
  let A_mat : Fin (M * M * M * d) → Fin (L * L) → ℤ := fun i j =>
    coeffM (eEq.symm i).1 (eVar.symm j) (eEq.symm i).2
  have hdim_siegel : 2 * (M * M * M * d) ≤ L * L := by
    have h1 : 2 * (M * M * M * d) = 2 * d * (k ^ 3) ^ 2 := by dsimp [M]; ring
    have h2 : L * L = 4 * d * d * (k ^ 3) ^ 2 := by dsimp [L]; ring
    rw [h1, h2]
    have hdd : 2 * d ≤ 4 * d * d := by nlinarith
    exact Nat.mul_le_mul_right _ hdd
  obtain ⟨c_raw, hc_ne, hc_bd, hc_sol⟩ := siegel_lemma (N_var := L * L) (N_eq := M * M * M * d)
    (B := T.B₀ ^ (M * L)) (Nat.mul_pos hL_pos hL_pos) (Nat.pow_pos (by omega)) hdim_siegel A_mat
    (fun i j => hcoeffM_bd (eEq.symm i).1 (eVar.symm j) (eEq.symm i).2)
  let c : VarIdx → ℤ := fun p => c_raw (eVar p)
  have hc_exists : ∃ p : VarIdx, c p ≠ 0 := by
    obtain ⟨j, hj⟩ := hc_ne
    exact ⟨eVar.symm j, by simpa [c] using hj⟩
  have hc_bound : ∀ p : VarIdx, (c p).natAbs ≤ 2 * (L * L) * T.B₀ ^ (M * L) := fun p => hc_bd (eVar p)
  -- Auxiliary function F
  let freq : VarIdx → ℂ := fun p => (p.1.val : ℂ) + (p.2.val : ℂ) * t
  have hfreq_inj : Function.Injective freq := by
    intro p q hpq
    have hre := congrArg Complex.re hpq
    have him := congrArg Complex.im hpq
    simp only [freq, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
      Complex.mul_re, Complex.mul_im, ht_re, mul_zero, sub_zero, zero_mul, add_zero, zero_add] at hre him
    have h1 : p.1 = q.1 := Fin.ext (by exact_mod_cast hre)
    have h2 : p.2 = q.2 := Fin.ext (by
      have : (p.2.val : ℝ) = (q.2.val : ℝ) := mul_right_cancel₀ ht_im_ne him
      exact_mod_cast this)
    exact Prod.ext h1 h2
  let F : ℂ → ℂ := fun w => ∑ p : VarIdx, (c p : ℂ) * Complex.exp (freq p * w)
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun p _ => ?_
    exact ((differentiable_id.const_mul (freq p)).cexp).const_mul (c p : ℂ)
  let pt : ℕ × ℕ × ℕ → ℂ := fun n =>
    (n.1 : ℂ) * (Real.log 2 : ℂ) + (n.2.1 : ℂ) * (Real.log 3 : ℂ) + (n.2.2 : ℂ) * (Real.log 5 : ℂ)
  have hF_at_pt : ∀ n : ℕ × ℕ × ℕ,
      F (pt n) = ∑ p : VarIdx, (c p : ℂ) *
        (((2 ^ n.1 * 3 ^ n.2.1 * 5 ^ n.2.2 : ℕ) : ℂ) ^ p.1.val *
         (T.z₀ ^ n.1 * T.z₁ ^ n.2.1 * T.z₂ ^ n.2.2) ^ p.2.val) := by
    intro n
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have h1 : freq p * pt n = ((p.1.val : ℂ) * pt n) + ((p.2.val : ℂ) * (t * pt n)) := by
      dsimp [freq]; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
    congr 1
    · dsimp [pt]
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
        Complex.exp_nat_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      push_cast; ring
    · dsimp [pt]
      have hmul : t * ((n.1 : ℂ) * (Real.log 2 : ℂ) + (n.2.1 : ℂ) * (Real.log 3 : ℂ) +
          (n.2.2 : ℂ) * (Real.log 5 : ℂ)) =
          (n.1 : ℂ) * (t * (Real.log 2 : ℂ)) + (n.2.1 : ℂ) * (t * (Real.log 3 : ℂ)) +
          (n.2.2 : ℂ) * (t * (Real.log 5 : ℂ)) := by ring
      rw [hmul, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
        Complex.exp_nat_mul, hz₀_eq, hz₁_eq, hz₂_eq]
  have hF_zero_M : ∀ n₁ n₂ n₃ : ℕ, n₁ < M → n₂ < M → n₃ < M → F (pt (n₁, n₂, n₃)) = 0 := by
    intro n₁ n₂ n₃ h1 h2 h3
    let nf : Fin M × Fin M × Fin M := (⟨n₁, h1⟩, ⟨n₂, h2⟩, ⟨n₃, h3⟩)
    have hD_ne : ((T.D_prod : ℂ) ^ (M * L)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_prod_pos.ne')
    apply (mul_eq_zero.mp _).resolve_left hD_ne
    rw [hF_at_pt (n₁, n₂, n₃), Finset.mul_sum]
    have hrew : ∑ p : VarIdx, ((T.D_prod : ℂ) ^ (M * L)) *
        ((c p : ℂ) * (((2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ : ℕ) : ℂ) ^ p.1.val *
          (T.z₀ ^ n₁ * T.z₁ ^ n₂ * T.z₂ ^ n₃) ^ p.2.val)) =
        ∑ u : T.Idx, (∑ p : VarIdx, (coeffM nf p u : ℂ) * (c p : ℂ)) * T.basis u := by
      calc
        ∑ p : VarIdx, ((T.D_prod : ℂ) ^ (M * L)) *
            ((c p : ℂ) * (((2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ : ℕ) : ℂ) ^ p.1.val *
              (T.z₀ ^ n₁ * T.z₁ ^ n₂ * T.z₂ ^ n₃) ^ p.2.val))
            = ∑ p : VarIdx, (c p : ℂ) * (∑ u : T.Idx, (coeffM nf p u : ℂ) * T.basis u) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [← hcoeffM_eq nf p]; ring
        _ = ∑ u : T.Idx, (∑ p : VarIdx, (coeffM nf p u : ℂ) * (c p : ℂ)) * T.basis u := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hsol := hc_sol (eEq (nf, u))
    have hsum0 : ∑ p : VarIdx, coeffM nf p u * c p = 0 := by
      have hbij : ∑ p : VarIdx, coeffM nf p u * c p =
          ∑ j : Fin (L * L), A_mat (eEq (nf, u)) j * c_raw j := by
        rw [← Equiv.sum_comp eVar.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [A_mat, c]
      rw [hbij, hsol]
    have hsum0C : (∑ p : VarIdx, (coeffM nf p u : ℂ) * (c p : ℂ)) = 0 := by
      exact_mod_cast hsum0
    rw [hsum0C, zero_mul]
  have hF_circle_bound : ∀ (S : ℕ), M ≤ S → ∀ w : ℂ, ‖w‖ = 50 * (S : ℝ) →
      ‖F w‖ ≤ ((2 * L ^ 4 * T.B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L)) := by
    intro S _ w hw
    have hexp_le : ∀ p : VarIdx, ‖Complex.exp (freq p * w)‖ ≤ (3 : ℝ) ^ (T_re * (S * L)) := by
      intro p
      rw [Complex.norm_exp]
      have hre_le : (freq p * w).re ≤ ((T_re * (S * L) : ℕ) : ℝ) := by
        have h1 : (freq p * w).re ≤ ‖freq p * w‖ := Complex.re_le_norm _
        have h2 : ‖freq p‖ ≤ (L : ℝ) * (1 + ‖t‖) := by
          dsimp [freq]
          have ha : (p.1.val : ℝ) ≤ L := by exact_mod_cast p.1.isLt.le
          have hb : (p.2.val : ℝ) ≤ L := by exact_mod_cast p.2.isLt.le
          calc
            ‖(p.1.val : ℂ) + (p.2.val : ℂ) * t‖
                ≤ ‖(p.1.val : ℂ)‖ + ‖(p.2.val : ℂ) * t‖ := norm_add_le _ _
            _ = (p.1.val : ℝ) + (p.2.val : ℝ) * ‖t‖ := by
                  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
            _ ≤ (L : ℝ) + (L : ℝ) * ‖t‖ := by nlinarith [norm_nonneg t]
            _ = (L : ℝ) * (1 + ‖t‖) := by ring
        have h3 : 50 * (1 + ‖t‖) ≤ (T_re : ℝ) := by
          dsimp [T_re]
          push_cast
          linarith [Nat.le_ceil (50 * (1 + ‖t‖))]
        calc
          (freq p * w).re ≤ ‖freq p‖ * ‖w‖ := h1.trans (norm_mul _ _).le
          _ ≤ ((L : ℝ) * (1 + ‖t‖)) * (50 * (S : ℝ)) := by
                rw [hw]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (50 * (1 + ‖t‖)) * ((S : ℝ) * (L : ℝ)) := by ring
          _ ≤ (T_re : ℝ) * ((S : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = ((T_re * (S * L) : ℕ) : ℝ) := by push_cast; ring
      have he_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc
        Real.exp (freq p * w).re ≤ Real.exp ((T_re * (S * L) : ℕ) : ℝ) := Real.exp_le_exp.mpr hre_le
        _ = (Real.exp 1) ^ (T_re * (S * L)) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (3 : ℝ) ^ (T_re * (S * L)) := pow_le_pow_left₀ (Real.exp_nonneg 1) he_le3 _
    calc
      ‖F w‖ ≤ ∑ p : VarIdx, ‖(c p : ℂ) * Complex.exp (freq p * w)‖ := norm_sum_le _ _
      _ ≤ ∑ _p : VarIdx, ((2 * (L * L) * T.B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_mul, Complex.norm_intCast, ← natAbs_cast_eq_abs]
            have hcR : ((c p).natAbs : ℝ) ≤ ((2 * (L * L) * T.B₀ ^ (M * L) : ℕ) : ℝ) := by
              exact_mod_cast hc_bound p
            exact mul_le_mul hcR (hexp_le p) (norm_nonneg _) (by positivity)
      _ = ((2 * L ^ 4 * T.B₀ ^ (M * L) : ℕ) : ℝ) * (3 : ℝ) ^ (T_re * (S * L)) := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_var, nsmul_eq_mul]
            push_cast; ring
  have hF_nz : ∃ w : ℂ, F w ≠ 0 := by
    by_contra hident
    push Not at hident
    obtain ⟨p, hp⟩ := hc_exists
    have h0 := exp_linear_indep (Finset.univ : Finset VarIdx) (fun q => (c q : ℂ)) freq
      (fun x _ y _ h => hfreq_inj h) hident p (Finset.mem_univ p)
    exact hp (Int.cast_eq_zero.mp h0)
  have hF_nonvanish_cube : ∃ U : ℕ, ¬ (∀ n₁ n₂ n₃ : ℕ, n₁ < U → n₂ < U → n₃ < U → F (pt (n₁, n₂, n₃)) = 0) :=
    nonvanish_on_cubes F hF_diff hF_nz M (2 * L ^ 4 * T.B₀ ^ (M * L)) (T_re * L) hM_pos
      (fun U hUM w hw => by
        have h := hF_circle_bound U hUM w hw
        rwa [show T_re * (U * L) = T_re * L * U by ring] at h)
  let S' : ℕ := Nat.find hF_nonvanish_cube
  have hS'_spec : ¬ (∀ n₁ n₂ n₃ : ℕ, n₁ < S' → n₂ < S' → n₃ < S' → F (pt (n₁, n₂, n₃)) = 0) :=
    Nat.find_spec hF_nonvanish_cube
  have hM_lt_S' : M < S' := by
    by_contra hle
    push Not at hle
    exact hS'_spec fun n₁ n₂ n₃ h1 h2 h3 =>
      hF_zero_M n₁ n₂ n₃ (lt_of_lt_of_le h1 hle) (lt_of_lt_of_le h2 hle) (lt_of_lt_of_le h3 hle)
  let S : ℕ := S' - 1
  have hMS : M ≤ S := by omega
  have hS_pos : 0 < S := lt_of_lt_of_le hM_pos hMS
  have hF_zero_S : ∀ n₁ n₂ n₃ : ℕ, n₁ < S → n₂ < S → n₃ < S → F (pt (n₁, n₂, n₃)) = 0 :=
    of_not_not (Nat.find_min hF_nonvanish_cube (by omega))
  push Not at hS'_spec
  obtain ⟨n₁, n₂, n₃, hn₁', hn₂', hn₃', hα_ne⟩ := hS'_spec
  have hn₁ : n₁ ≤ S := by omega
  have hn₂ : n₂ ≤ S := by omega
  have hn₃ : n₃ ≤ S := by omega
  let α : ℂ := F (pt (n₁, n₂, n₃))
  let β : ℂ := ((T.D_prod : ℂ) ^ (S * L)) * α
  have hβ_ne : β ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_prod_pos.ne')) hα_ne
  choose coeffS hcoeffS_eq hcoeffS_bd using fun (p : VarIdx) =>
    algTripleData_expand T L S n₁ n₂ n₃ hn₁ hn₂ hn₃ p.1 p.2
  let b_vec : T.Idx → ℤ := fun u => ∑ p : VarIdx, c p * coeffS p u
  have hβ_expand : β = ∑ u : T.Idx, (b_vec u : ℂ) * T.basis u := by
    dsimp [β, α]
    rw [hF_at_pt (n₁, n₂, n₃), Finset.mul_sum]
    calc
      ∑ p : VarIdx, ((T.D_prod : ℂ) ^ (S * L)) *
          ((c p : ℂ) * (((2 ^ n₁ * 3 ^ n₂ * 5 ^ n₃ : ℕ) : ℂ) ^ p.1.val *
            (T.z₀ ^ n₁ * T.z₁ ^ n₂ * T.z₂ ^ n₃) ^ p.2.val))
          = ∑ p : VarIdx, (c p : ℂ) * (∑ u : T.Idx, (coeffS p u : ℂ) * T.basis u) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← hcoeffS_eq p]; ring
      _ = ∑ u : T.Idx, (b_vec u : ℂ) * T.basis u := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [b_vec]
            push_cast
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
  let H_β : ℕ := 2 * L ^ 4 * T.B₀ ^ (2 * (S * L))
  have hb_bd : ∀ u : T.Idx, (b_vec u).natAbs ≤ H_β := by
    intro u
    have hML_le : M * L ≤ S * L := Nat.mul_le_mul_right L hMS
    calc
      (b_vec u).natAbs ≤ ∑ p : VarIdx, (c p * coeffS p u).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _p : VarIdx, (2 * (L * L) * T.B₀ ^ (M * L)) * T.B₀ ^ (S * L) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hc_bound p) (hcoeffS_bd p u)
      _ = (L * L) * ((2 * (L * L) * T.B₀ ^ (M * L)) * T.B₀ ^ (S * L)) := by
            simp [hcard_var]
      _ ≤ 2 * L ^ 4 * T.B₀ ^ (2 * (S * L)) := by
            have hpow : T.B₀ ^ (M * L) * T.B₀ ^ (S * L) ≤ T.B₀ ^ (2 * (S * L)) := by
              rw [← pow_add, two_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hML_le _)
            have hmul : (L * L) * ((2 * (L * L) * T.B₀ ^ (M * L)) * T.B₀ ^ (S * L)) =
                2 * L ^ 4 * (T.B₀ ^ (M * L) * T.B₀ ^ (S * L)) := by ring
            rw [hmul]
            exact Nat.mul_le_mul_left _ hpow
  let M_β : Matrix T.Idx T.Idx ℤ := Matrix.of fun u v => ∑ q : T.Idx, b_vec q * M_prod q u v
  have hM_β_eig : ∀ u : T.Idx, ∑ v : T.Idx, (M_β u v : ℂ) * T.basis v = β * T.basis u := by
    intro u
    calc
      ∑ v : T.Idx, (M_β u v : ℂ) * T.basis v
          = ∑ v : T.Idx, (∑ q : T.Idx, (b_vec q : ℂ) * (M_prod q u v : ℂ)) * T.basis v := by
              refine Finset.sum_congr rfl fun v _ => by simp [M_β]
      _ = ∑ q : T.Idx, (b_vec q : ℂ) * (∑ v : T.Idx, (M_prod q u v : ℂ) * T.basis v) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]
      _ = ∑ q : T.Idx, (b_vec q : ℂ) * (T.basis q * T.basis u) :=
            Finset.sum_congr rfl fun q _ => by rw [← hbasis_mul q u]
      _ = β * T.basis u := by
            rw [hβ_expand, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
  let K_β : ℕ := d * H_β * C_mul
  have hM_β_bd : ∀ u v : T.Idx, (M_β u v).natAbs ≤ K_β := by
    intro u v
    dsimp [M_β]
    calc
      (∑ q : T.Idx, b_vec q * M_prod q u v).natAbs
          ≤ ∑ q : T.Idx, (b_vec q * M_prod q u v).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _q : T.Idx, H_β * C_mul := Finset.sum_le_sum fun q _ => by
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hb_bd q) (hM_prod_le q u v)
      _ = K_β := by simp [d, K_β, mul_assoc]
  have hliouv := liouville_matrix_lower_bound M_β T.basis u₀ (by rw [hbasis_u₀]; exact one_ne_zero)
    β hβ_ne hM_β_eig K_β hM_β_bd
  let cubeS : Finset (Fin S × Fin S × Fin S) := Finset.univ
  let zsS : List ℂ := cubeS.toList.map (fun n => pt (n.1.val, n.2.1.val, n.2.2.val))
  have hzsS_nodup : zsS.Nodup := by
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro a b hab
    have heq := log235_injective hab
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq))
      (Prod.ext (Fin.ext (congrArg (fun x => x.2.1) heq))
        (Fin.ext (congrArg (fun x => x.2.2) heq)))
  have hzsS_len : zsS.length = S ^ 3 := by
    simp [zsS, cubeS, Finset.length_toList, pow_three]
  have hzsS_zeros : ∀ x ∈ zsS, F x = 0 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact hF_zero_S n.1.val n.2.1.val n.2.2.val n.1.isLt n.2.1.isLt n.2.2.isLt
  have hzsS_le : ∀ x ∈ zsS, ‖x‖ ≤ 50 * (S : ℝ) / 5 := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    have h10 := pt_norm_le S n.1.val n.2.1.val n.2.2.val n.1.isLt.le n.2.1.isLt.le n.2.2.isLt.le
    linarith
  have hpt_star_le : ‖pt (n₁, n₂, n₃)‖ ≤ 50 * (S : ℝ) / 5 := by
    have h10 := pt_norm_le S n₁ n₂ n₃ hn₁ hn₂ hn₃
    linarith
  have hschS := schwarz_bound hF_diff hzsS_nodup hzsS_zeros (by positivity : (0 : ℝ) < 50 * (S : ℝ))
    (by positivity) (hF_circle_bound S hMS) hzsS_le hpt_star_le
  rw [hzsS_len] at hschS
  have hβ_norm : ‖β‖ = ((T.D_prod ^ (S * L) : ℕ) : ℝ) * ‖α‖ := by
    dsimp [β]
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    push_cast; rfl
  rw [hβ_norm] at hliouv
  have hpow_nat : 2 ^ (S ^ 3) ≤ C_comb ^ (S * L) :=
    combine_real_to_nat d C_mul T.D_prod T.B₀ T_re M L S K_β ‖α‖ hB₀_ge hMS hS_pos hL_pos le_rfl
      hliouv hschS
  have h2pow : 2 ^ (S ^ 3) ≤ 2 ^ (Q * (S * L)) := by
    calc
      2 ^ (S ^ 3) ≤ C_comb ^ (S * L) := hpow_nat
      _ ≤ (2 ^ Q) ^ (S * L) := Nat.pow_le_pow_left hQ _
      _ = 2 ^ (Q * (S * L)) := by rw [← pow_mul]
  have hexp_le : S ^ 3 ≤ Q * (S * L) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  have hS2_le : S ^ 2 ≤ Q * L := by
    have : S * S ^ 2 ≤ S * (Q * L) := by
      calc
        S * S ^ 2 = S ^ 3 := by ring
        _ ≤ Q * (S * L) := hexp_le
        _ = S * (Q * L) := by ring
    exact Nat.le_of_mul_le_mul_left this hS_pos
  have hk4_le : k ^ 4 ≤ 2 * d * Q * k ^ 3 := by
    calc
      k ^ 4 = M ^ 2 := by dsimp [M]; ring
      _ ≤ S ^ 2 := Nat.pow_le_pow_left hMS 2
      _ ≤ Q * L := hS2_le
      _ = 2 * d * Q * k ^ 3 := by dsimp [L]; ring
  have hk4_gt : 2 * d * Q * k ^ 3 < k ^ 4 := by
    have hk_eq : k = 2 * d * Q + 1 := rfl
    have hk3_pos : 0 < k ^ 3 := Nat.pow_pos hk_pos
    calc
      2 * d * Q * k ^ 3 < (2 * d * Q + 1) * k ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk3_pos
      _ = k ^ 4 := by rw [← hk_eq]; ring
  omega

private lemma six_exponentials_235 {r : ℝ} (hr : 0 < r) :
    let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
    let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
    ∃ i : Fin 3, ¬ IsAlgebraic ℚ (phaseTerm r i) := by
  classical
  intro frequency phaseTerm
  by_contra hall
  push Not at hall
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  let t : ℂ := ((r * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I
  have ht_re : t.re = 0 := by
    dsimp [t]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have ht_im_pos : 0 < t.im := by
    dsimp [t]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_one, zero_mul, add_zero]
    exact div_pos (mul_pos hr Real.pi_pos) hlog2_pos
  obtain ⟨T, hT0, hT1, hT2⟩ := mk_algTripleData (hall 0) (hall 1) (hall 2)
  have hz₀_eq : Complex.exp (t * (Real.log 2 : ℂ)) = T.z₀ := by
    rw [hT0]; dsimp [phaseTerm, frequency, t]
    congr 1; push_cast; field_simp [hlog2_ne]
  have hz₁_eq : Complex.exp (t * (Real.log 3 : ℂ)) = T.z₁ := by
    rw [hT1]; dsimp [phaseTerm, frequency, t]
    congr 1; push_cast; field_simp [hlog2_ne]
  have hz₂_eq : Complex.exp (t * (Real.log 5 : ℂ)) = T.z₂ := by
    rw [hT2]; dsimp [phaseTerm, frequency, t]
    congr 1; push_cast; field_simp [hlog2_ne]
  exact six_exp_from_data T t ht_re ht_im_pos.ne' hz₀_eq hz₁_eq hz₂_eq

end OMA.Erdos967R2H1Proof

theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_two_three_five_R2.H1 := by
  intro r hr
  exact OMA.Erdos967R2H1Proof.six_exponentials_235 (by linarith)

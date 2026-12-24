import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Rectangle completion from unit-frequency multiplicative shift (H2)

Standalone Lean formalization for the joint cyclic formal duality reduction
`OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1` (`H2`).

Given `N = p ^ a * q ^ b` with `2 < p < q` primes, `2 ≤ a`, `2 ≤ b`, and `r ∈ {p, q}`,
if `S : Finset (ZMod N)` satisfies the unit-frequency shift relation
`∑ s ∈ S, chi N (u * (1 + N / r)) s = chi N (u * (N / r)) c * ∑ s ∈ S, chi N u s`
for all `u : (ZMod N)ˣ`, then every `x ∈ S` with `x.val % r ≠ c.val % r` must have either
all `N / p`-translates or all `N / q`-translates contained in `S`.
-/

namespace CyclicRectH2

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

private lemma chi_natCast_mul_left {N : ℕ} [NeZero N] (k : ℕ) (y x : ZMod N) :
    chi N ((k : ZMod N) * y) x = (chi N y x) ^ k := by
  rw [← nsmul_eq_mul, chi_nsmul_left]

private lemma mul_div_zmod_eq_zero_iff {N r : ℕ} [NeZero N]
    (hr : r ∣ N) (hrpos : 0 < r) (s c : ZMod N) :
    ((N / r : ℕ) : ZMod N) * (s - c) = 0 ↔ s.val % r = c.val % r := by
  have hdiv_pos : 0 < N / r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hr) hrpos
  have hmul : N / r * r = N := Nat.div_mul_cancel hr
  rw [mul_sub, sub_eq_zero]
  have lhs_eq : ((N / r : ℕ) : ZMod N) * s = ((N / r * s.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have rhs_eq : ((N / r : ℕ) : ZMod N) * c = ((N / r * c.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [lhs_eq, rhs_eq, ZMod.natCast_eq_natCast_iff]
  change (N / r * s.val) % N = (N / r * c.val) % N ↔ s.val % r = c.val % r
  have hs : (N / r * s.val) % N = N / r * (s.val % r) := by
    rw [← Nat.mul_mod_mul_left (N / r) s.val r, hmul]
  have hc : (N / r * c.val) % N = N / r * (c.val % r) := by
    rw [← Nat.mul_mod_mul_left (N / r) c.val r, hmul]
  rw [hs, hc]
  exact mul_right_inj' (Nat.ne_of_gt hdiv_pos)

private lemma div_sq_eq_zero {N r : ℕ} (hr2 : r ^ 2 ∣ N) (hrpos : 0 < r) :
    ((N / r : ℕ) : ZMod N) * ((N / r : ℕ) : ZMod N) = 0 := by
  obtain ⟨t, ht⟩ := hr2
  have hdiv : N / r = r * t := by
    rw [ht, sq, mul_assoc, Nat.mul_div_cancel_left _ hrpos]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine ⟨t, ?_⟩
  rw [hdiv, ht, sq]
  ring

private def shiftUnit {N : ℕ} (m : ZMod N) (hm2 : m * m = 0) (j : ℕ) : (ZMod N)ˣ where
  val := 1 + (j : ZMod N) * m
  inv := 1 - (j : ZMod N) * m
  val_inv := by
    calc
      (1 + (j : ZMod N) * m) * (1 - (j : ZMod N) * m)
          = 1 - (j : ZMod N) * (j : ZMod N) * (m * m) := by ring
      _ = 1 := by rw [hm2, mul_zero, sub_zero]
  inv_val := by
    calc
      (1 - (j : ZMod N) * m) * (1 + (j : ZMod N) * m)
          = 1 - (j : ZMod N) * (j : ZMod N) * (m * m) := by ring
      _ = 1 := by rw [hm2, mul_zero, sub_zero]

private lemma iter_shift {N : ℕ} [NeZero N] {m c : ZMod N} (hm2 : m * m = 0)
    (S : Finset (ZMod N))
    (hS : ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u * (1 + m)) s) = chi N (↑u * m) c * ∑ s ∈ S, chi N ↑u s) :
    ∀ (j : ℕ) (u : (ZMod N)ˣ),
      (∑ s ∈ S, chi N (↑u * (1 + (j : ZMod N) * m)) s) =
        (chi N (↑u * m) c) ^ j * ∑ s ∈ S, chi N ↑u s := by
  intro j
  induction j with
  | zero =>
    intro u
    simp
  | succ j ih =>
    intro u
    let u' : (ZMod N)ˣ := u * shiftUnit m hm2 j
    have hu'_val : (u' : ZMod N) = (u : ZMod N) * (1 + (j : ZMod N) * m) := rfl
    have h1 : (u' : ZMod N) * (1 + m) = (u : ZMod N) * (1 + ((j + 1 : ℕ) : ZMod N) * m) := by
      rw [hu'_val, Nat.cast_succ]
      calc
        (u : ZMod N) * (1 + (j : ZMod N) * m) * (1 + m)
            = (u : ZMod N) * (1 + ((j : ZMod N) + 1) * m) +
                (u : ZMod N) * (j : ZMod N) * (m * m) := by ring
        _ = (u : ZMod N) * (1 + ((j : ZMod N) + 1) * m) := by rw [hm2, mul_zero, add_zero]
    have h2 : (u' : ZMod N) * m = (u : ZMod N) * m := by
      rw [hu'_val]
      calc
        (u : ZMod N) * (1 + (j : ZMod N) * m) * m
            = (u : ZMod N) * m + (u : ZMod N) * (j : ZMod N) * (m * m) := by ring
        _ = (u : ZMod N) * m := by rw [hm2, mul_zero, add_zero]
    have hstep := hS u'
    rw [h1, h2, hu'_val, ih u] at hstep
    rw [hstep, pow_succ', mul_assoc]

private lemma vanish_on_units {N r : ℕ} [NeZero N] (hr2 : r ^ 2 ∣ N) (hrpos : 0 < r)
    (S : Finset (ZMod N)) (c : ZMod N)
    (hS : ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u * (1 + ((N / r : ℕ) : ZMod N))) s) =
        chi N (↑u * ((N / r : ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) :
    ∀ u : (ZMod N)ˣ,
      ∑ s ∈ S.filter (fun s => s.val % r ≠ c.val % r), chi N ↑u s = 0 := by
  intro u
  set m : ZMod N := ((N / r : ℕ) : ZMod N)
  have hr : r ∣ N := dvd_trans (dvd_pow_self r (by omega)) hr2
  have hm2 : m * m = 0 := div_sq_eq_zero hr2 hrpos
  have hrm : (r : ZMod N) * m = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hr, ZMod.natCast_self]
  have hstep : ∀ j : ℕ,
      ∑ s ∈ S, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j = ∑ s ∈ S, chi N ↑u s := by
    intro j
    have hij := iter_shift hm2 S hS j u
    have hmul := congrArg (fun z => (chi N (↑u * m) (-c)) ^ j * z) hij
    have hlhs :
        (chi N (↑u * m) (-c)) ^ j * ∑ s ∈ S, chi N (↑u * (1 + (j : ZMod N) * m)) s =
          ∑ s ∈ S, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have harg : (u : ZMod N) * (1 + (j : ZMod N) * m) = (u : ZMod N) + (j : ZMod N) * ((u : ZMod N) * m) := by
        ring
      rw [harg, chi_add_left, chi_natCast_mul_left]
      calc
        (chi N (↑u * m) (-c)) ^ j * (chi N ↑u s * (chi N (↑u * m) s) ^ j)
            = chi N ↑u s * ((chi N (↑u * m) s * chi N (↑u * m) (-c)) ^ j) := by
              rw [mul_pow]; ring
        _ = chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j := by
              rw [← chi_add_right, ← sub_eq_add_neg]
    have hrhs :
        (chi N (↑u * m) (-c)) ^ j * ((chi N (↑u * m) c) ^ j * ∑ s ∈ S, chi N ↑u s) =
          ∑ s ∈ S, chi N ↑u s := by
      rw [← mul_assoc, ← mul_pow, ← chi_add_right, neg_add_cancel, chi_zero_right, one_pow,
        one_mul]
    rw [← hlhs, hmul, hrhs]
  have hsum :
      ∑ j ∈ Finset.range r, ∑ s ∈ S, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j =
        (r : ℂ) * ∑ s ∈ S, chi N ↑u s := by
    calc
      ∑ j ∈ Finset.range r, ∑ s ∈ S, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j
          = ∑ _j ∈ Finset.range r, ∑ s ∈ S, chi N ↑u s :=
            Finset.sum_congr rfl fun j _ => hstep j
      _ = (r : ℂ) * ∑ s ∈ S, chi N ↑u s := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_comm] at hsum
  have hgeom : ∀ s : ZMod N,
      ∑ j ∈ Finset.range r, (chi N (↑u * m) (s - c)) ^ j =
        if s.val % r = c.val % r then (r : ℂ) else 0 := by
    intro s
    set ζ : ℂ := chi N (↑u * m) (s - c)
    have hpow : ζ ^ r = 1 := by
      rw [← chi_natCast_mul_left]
      have hz : (r : ZMod N) * ((u : ZMod N) * m) = 0 := by
        calc
          (r : ZMod N) * ((u : ZMod N) * m) = (u : ZMod N) * ((r : ZMod N) * m) := by ring
          _ = 0 := by rw [hrm, mul_zero]
      rw [hz, chi_zero_left]
    split_ifs with hmod
    · have hmsc : m * (s - c) = 0 := (mul_div_zmod_eq_zero_iff hr hrpos s c).mpr hmod
      have hζ : ζ = 1 := (chi_eq_one_iff _ _).mpr (by rw [mul_assoc, hmsc, mul_zero])
      simp [hζ]
    · have hmsc : m * (s - c) ≠ 0 := by
        intro h0
        exact hmod ((mul_div_zmod_eq_zero_iff hr hrpos s c).mp h0)
      have hζne : ζ ≠ 1 := by
        intro h1
        have h0 : (u : ZMod N) * (m * (s - c)) = 0 := by
          rw [← mul_assoc]
          exact (chi_eq_one_iff _ _).mp h1
        exact hmsc (u.isUnit.mul_right_eq_zero.mp h0)
      have hmg := mul_geom_sum ζ r
      rw [hpow, sub_self] at hmg
      exact (mul_eq_zero.mp hmg).resolve_left (sub_ne_zero.mpr hζne)
  have hlhs_eval :
      ∑ s ∈ S, ∑ j ∈ Finset.range r, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j =
        (r : ℂ) * ∑ s ∈ S.filter (fun s => s.val % r = c.val % r), chi N ↑u s := by
    calc
      ∑ s ∈ S, ∑ j ∈ Finset.range r, chi N ↑u s * (chi N (↑u * m) (s - c)) ^ j
          = ∑ s ∈ S, chi N ↑u s * (∑ j ∈ Finset.range r, (chi N (↑u * m) (s - c)) ^ j) := by
            refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ s ∈ S, (if s.val % r = c.val % r then (r : ℂ) * chi N ↑u s else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hgeom s]
            split_ifs <;> ring
      _ = ∑ s ∈ S.filter (fun s => s.val % r = c.val % r), (r : ℂ) * chi N ↑u s := by
            rw [Finset.sum_filter]
      _ = (r : ℂ) * ∑ s ∈ S.filter (fun s => s.val % r = c.val % r), chi N ↑u s := by
            rw [← Finset.mul_sum]
  rw [hlhs_eval] at hsum
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos)
  have heq : ∑ s ∈ S.filter (fun s => s.val % r = c.val % r), chi N ↑u s =
      ∑ s ∈ S, chi N ↑u s := mul_left_cancel₀ hrC hsum
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun s => s.val % r = c.val % r)
    (fun s => chi N ↑u s)
  rw [heq] at hsplit
  have hzero : ∑ s ∈ S.filter (fun s => ¬ s.val % r = c.val % r), chi N ↑u s = 0 :=
    add_left_cancel (by rw [add_zero]; exact hsplit)
  exact hzero

private lemma fourier_inversion_ind {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (x : ZMod N) :
    ∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-x) =
      (N : ℂ) * (if x ∈ T then 1 else 0) := by
  calc
    ∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-x)
        = ∑ y : ZMod N, ∑ s ∈ T, chi N y (s + (-x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => (chi_add_right y s (-x)).symm
    _ = ∑ s ∈ T, ∑ y : ZMod N, chi N y (s - x) := by
          rw [Finset.sum_comm]
          simp_rw [sub_eq_add_neg]
    _ = ∑ s ∈ T, (if s - x = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => sum_chi_eq (s - x)
    _ = (N : ℂ) * (if x ∈ T then 1 else 0) := by
          simp only [sub_eq_zero, Finset.sum_ite_eq']
          split_ifs <;> ring

private lemma chi_mul_div_eq_one_of_dvd {N p k : ℕ} [NeZero N] (hpN : p ∣ N)
    {y : ZMod N} (hpy : p ∣ y.val) :
    chi N y (-((k * (N / p) : ℕ) : ZMod N)) = 1 := by
  rw [chi_eq_one_iff]
  obtain ⟨t, ht⟩ := hpy
  have hmul : y * ((k * (N / p) : ℕ) : ZMod N) = 0 := by
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨t * k, ?_⟩
    calc
      y.val * (k * (N / p)) = (p * t) * (k * (N / p)) := by rw [ht]
      _ = (p * (N / p)) * (t * k) := by ring
      _ = N * (t * k) := by rw [Nat.mul_div_cancel' hpN]
  rw [mul_neg, hmul, neg_zero]

private lemma mixed_diff_zero {N p q a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N = p ^ a * q ^ b)
    (T : Finset (ZMod N))
    (hvan : ∀ u : (ZMod N)ˣ, ∑ s ∈ T, chi N ↑u s = 0)
    (x : ZMod N) (k l : ℕ) :
    (if x ∈ T then (1 : ℂ) else 0) -
      (if x + ((k * (N / p) : ℕ) : ZMod N) ∈ T then 1 else 0) -
      (if x + ((l * (N / q) : ℕ) : ZMod N) ∈ T then 1 else 0) +
      (if x + ((k * (N / p) : ℕ) : ZMod N) + ((l * (N / q) : ℕ) : ZMod N) ∈ T then 1 else 0) =
      0 := by
  set dx : ZMod N := ((k * (N / p) : ℕ) : ZMod N)
  set dy : ZMod N := ((l * (N / q) : ℕ) : ZMod N)
  have hpN : p ∣ N := by
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqN : q ∣ N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply mul_left_cancel₀ hN0
  rw [mul_zero]
  have hinv :
      (N : ℂ) * ((if x ∈ T then (1 : ℂ) else 0) - (if x + dx ∈ T then 1 else 0) -
        (if x + dy ∈ T then 1 else 0) + (if x + dx + dy ∈ T then 1 else 0)) =
      ∑ y : ZMod N, (∑ s ∈ T, chi N y s) *
        (chi N y (-x) * (1 - chi N y (-dx)) * (1 - chi N y (-dy))) := by
    calc
      (N : ℂ) * ((if x ∈ T then (1 : ℂ) else 0) - (if x + dx ∈ T then 1 else 0) -
          (if x + dy ∈ T then 1 else 0) + (if x + dx + dy ∈ T then 1 else 0))
          = (N : ℂ) * (if x ∈ T then 1 else 0) - (N : ℂ) * (if x + dx ∈ T then 1 else 0) -
            (N : ℂ) * (if x + dy ∈ T then 1 else 0) + (N : ℂ) * (if x + dx + dy ∈ T then 1 else 0) := by
              ring
      _ = (∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-x)) -
          (∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-(x + dx))) -
          (∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-(x + dy))) +
          (∑ y : ZMod N, (∑ s ∈ T, chi N y s) * chi N y (-(x + dx + dy))) := by
            rw [fourier_inversion_ind, fourier_inversion_ind, fourier_inversion_ind,
              fourier_inversion_ind]
      _ = ∑ y : ZMod N, (∑ s ∈ T, chi N y s) *
            (chi N y (-x) * (1 - chi N y (-dx)) * (1 - chi N y (-dy))) := by
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            have h1 : chi N y (-(x + dx)) = chi N y (-x) * chi N y (-dx) := by
              rw [neg_add, chi_add_right]
            have h2 : chi N y (-(x + dy)) = chi N y (-x) * chi N y (-dy) := by
              rw [neg_add, chi_add_right]
            have h3 : chi N y (-(x + dx + dy)) = chi N y (-x) * chi N y (-dx) * chi N y (-dy) := by
              rw [neg_add, neg_add, chi_add_right, chi_add_right]
            rw [h1, h2, h3]
            ring
  rw [hinv]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hpy : p ∣ y.val
  · rw [chi_mul_div_eq_one_of_dvd hpN hpy, sub_self, mul_zero, zero_mul, mul_zero]
  · by_cases hqy : q ∣ y.val
    · rw [chi_mul_div_eq_one_of_dvd hqN hqy, sub_self, mul_zero, mul_zero]
    · have hcop_p : Nat.Coprime y.val p := (hp.coprime_iff_not_dvd.mpr hpy).symm
      have hcop_q : Nat.Coprime y.val q := (hq.coprime_iff_not_dvd.mpr hqy).symm
      have hcop_N : Nat.Coprime y.val N := by
        have hcop_pq : Nat.Coprime y.val (p ^ a * q ^ b) :=
          (hcop_p.pow_right a).mul_right (hcop_q.pow_right b)
        exact hN.symm ▸ hcop_pq
      let u : (ZMod N)ˣ := ZMod.unitOfCoprime y.val hcop_N
      have huy : (u : ZMod N) = y := by
        simp [u, ZMod.coe_unitOfCoprime]
      rw [← huy, hvan u, zero_mul]

theorem rect_completion :
    ∀ (N p q a b r : ℕ) [NeZero N], p.Prime → q.Prime → p < q → 2 < p →
      2 ≤ a → 2 ≤ b → N = p ^ a * q ^ b → (r = p ∨ r = q) →
      ∀ S : Finset (ZMod N), (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
        (∑ s ∈ S, chi N (↑u * (1 + ((N / r : ℕ) : ZMod N))) s) =
          chi N (↑u * ((N / r : ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) →
      (∃ c : ZMod N, ∀ x ∈ S, x.val % r = c.val % r ∨
        (∀ k : ℕ, x + ((k * (N / p) : ℕ) : ZMod N) ∈ S) ∨
        (∀ k : ℕ, x + ((k * (N / q) : ℕ) : ZMod N) ∈ S)) := by
  intro N p q a b r _ hp hq _ _ ha hb hN hr S ⟨c, hS⟩
  have hr2 : r ^ 2 ∣ N := by
    rw [hN]
    rcases hr with rfl | rfl
    · exact dvd_mul_of_dvd_left (pow_dvd_pow r ha) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow r hb) _
  have hrpos : 0 < r := by
    rcases hr with rfl | rfl
    · exact hp.pos
    · exact hq.pos
  set T : Finset (ZMod N) := S.filter (fun s => s.val % r ≠ c.val % r)
  have hvan : ∀ u : (ZMod N)ˣ, ∑ s ∈ T, chi N ↑u s = 0 :=
    vanish_on_units hr2 hrpos S c hS
  refine ⟨c, fun x hx => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hmod, ⟨k, hk⟩, ⟨l, hl⟩⟩ := hnot
  have hdiff := mixed_diff_zero hp hq (by omega) (by omega) hN T hvan x k l
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hmod⟩
  have hxkT : x + ((k * (N / p) : ℕ) : ZMod N) ∉ T := fun h => hk (Finset.mem_filter.mp h).1
  have hxlT : x + ((l * (N / q) : ℕ) : ZMod N) ∉ T := fun h => hl (Finset.mem_filter.mp h).1
  rw [if_pos hxT, if_neg hxkT, if_neg hxlT] at hdiff
  by_cases hkl : x + ((k * (N / p) : ℕ) : ZMod N) + ((l * (N / q) : ℕ) : ZMod N) ∈ T
  · rw [if_pos hkl] at hdiff
    norm_num at hdiff
  · rw [if_neg hkl] at hdiff
    norm_num at hdiff

end CyclicRectH2

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := CyclicRectH2.rect_completion

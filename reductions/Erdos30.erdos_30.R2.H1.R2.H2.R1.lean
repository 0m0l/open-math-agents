import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2

/-!
# Midpoint tests at record deviations of square Sidon capacities

Write F(n) for the capacity at length n². At a new high of F(n) - n we
ask for one long chord with midpoint n. At a new high of n - F(n) we
ask for a chord of the opposite sign ending at a prime. The tests impose
no conditions at other indices and the two chords need not have the same span.

The upper estimate uses a maximum principle. A small linear tilt forces
attainment on a finite interval by the square upper bound. The long chord
then gains a fixed fraction of the power barrier, while the tilt cancels.
For the lower estimate, the prime endpoint bounds one deficit by one
and the record property bounds the other by the central deficit.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2

/-- One long midpoint comparison at each strict record of the excess. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (Erdos30.h (j ^ 2) : ℝ) - j < (Erdos30.h (n ^ 2) : ℝ) - n) →
    ∃ u v : ℕ, 4 * u ≤ n ∧ u + v = 2 * n ∧
      2 * (Erdos30.h (n ^ 2) : ℝ) ≤ (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (v ^ 2) : ℝ) + (n : ℝ) ^ e

/-- At a record deficit only one reflected pair with a prime endpoint is needed. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (j : ℝ) - (Erdos30.h (j ^ 2) : ℝ) < (n : ℝ) - (Erdos30.h (n ^ 2) : ℝ)) →
    ∃ u p : ℕ, p.Prime ∧ n < p ∧ u + p = 2 * n ∧
      (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (p ^ 2) : ℝ) ≤ 2 * (Erdos30.h (n ^ 2) : ℝ) + (n : ℝ) ^ e

lemma chord_gap {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n u v : ℕ, 0 < n → 4 * u ≤ n → u + v = 2 * n →
      C * (u : ℝ) ^ e + C * (v : ℝ) ^ e + (n : ℝ) ^ e < 2 * C * (n : ℝ) ^ e := by
  let t := (2 : ℝ) ^ e
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) he
  have ht2 : t ^ 2 ≤ 2 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show e * ((2 : ℕ) : ℝ) ≤ 1 by norm_num; linarith)).trans_eq (Real.rpow_one _)
  have hsmall : t < 3 / 2 := by nlinarith
  have hgap : 0 < 2 * t ^ 2 - 1 - t ^ 3 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1 + t - t ^ 2 by nlinarith)]
  let C := 2 * t ^ 2 / (2 * t ^ 2 - 1 - t ^ 3)
  have hC : 0 < C := by unfold C; positivity
  have hCe : C * (2 * t ^ 2 - 1 - t ^ 3) = 2 * t ^ 2 := div_mul_cancel₀ _ hgap.ne'
  refine ⟨C, hC, ?_⟩
  intro n u v hn hu huv
  have hu' : t ^ 2 * (u : ℝ) ^ e ≤ (n : ℝ) ^ e := by
    have h4 : (4 : ℝ) ^ e = t ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
    rw [← h4, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) he.le
  have hv' : (v : ℝ) ^ e ≤ t * (n : ℝ) ^ e := by
    unfold t
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show v ≤ 2 * n by omega)) he.le
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  have htN : 0 < t ^ 2 * (n : ℝ) ^ e := by positivity
  linarith only [mul_le_mul_of_nonneg_left hu' hC.le,
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ C * t ^ 2 by positivity),
    congrArg (fun z : ℝ => z * (n : ℝ) ^ e) hCe, htN]

private lemma tilted_max (C e η : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ n : ℕ, ∀ j : ℕ, (Erdos30.h (j ^ 2) : ℝ) - j - C * (j : ℝ) ^ e - η * j ≤
      (Erdos30.h (n ^ 2) : ℝ) - n - C * (n : ℝ) ^ e - η * n := by
  let g (j : ℕ) := (Erdos30.h (j ^ 2) : ℝ) - j - C * (j : ℝ) ^ e - η * j
  obtain ⟨N, hN⟩ := exists_nat_gt (((2 + |g 0|) / η) ^ 2)
  obtain ⟨n, _, hn⟩ := (Finset.Iic N).exists_max_image g ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  refine ⟨n, fun j => ?_⟩
  change g j ≤ g n
  by_cases hj : j ≤ N
  · exact hn j (Finset.mem_Iic.mpr hj)
  apply le_trans _ (hn 0 (Finset.mem_Iic.mpr (Nat.zero_le _)))
  have hj' : ((2 + |g 0|) / η) ^ 2 < (j : ℝ) :=
    hN.trans (by exact_mod_cast (show N < j by omega))
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  have hsj : 1 ≤ Real.sqrt (j : ℝ) := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith [Real.sqrt_nonneg (j : ℝ)]
  have hbig : (2 + |g 0|) / η < Real.sqrt (j : ℝ) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hbig).le
    (Real.sqrt_nonneg (j : ℝ))
  have hlow := mul_le_mul_of_nonneg_left hsj (abs_nonneg (g 0))
  have hup : (Erdos30.h (j ^ 2) : ℝ) ≤ (j : ℝ) + Real.sqrt j + 1 := square_upper j
  change (Erdos30.h (j ^ 2) : ℝ) - j - C * (j : ℝ) ^ e - η * j ≤ g 0
  linarith only [hprod, hlow, hsj, hup, neg_le_abs (g 0),
    congrArg (fun z : ℝ => z * η) hs, show 0 ≤ C * (j : ℝ) ^ e by positivity]

private lemma upper (h : H1) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 2) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ a : ℕ, (Erdos30.h (a ^ 2) : ℝ) - a ≤ B + C * (a : ℝ) ^ e := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h e he he')
  obtain ⟨C, hC, hch⟩ := chord_gap he he'
  refine ⟨C, (Erdos30.h (K ^ 2) : ℝ), hC, by positivity, ?_⟩
  intro a
  by_contra! hbad
  let η := ((Erdos30.h (a ^ 2) : ℝ) - a - ((Erdos30.h (K ^ 2) : ℝ) + C * (a : ℝ) ^ e)) / ((a : ℝ) + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hbad) (by positivity)
  have hηa : η * ((a : ℝ) + 1) = (Erdos30.h (a ^ 2) : ℝ) - a - ((Erdos30.h (K ^ 2) : ℝ) + C * (a : ℝ) ^ e) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨n, hn⟩ := tilted_max C e η hC hη
  have hnK : K < n := by
    by_contra! hle
    have hf : (Erdos30.h (n ^ 2) : ℝ) ≤ (Erdos30.h (K ^ 2) : ℝ) := by
      exact_mod_cast h_mono (Nat.pow_le_pow_left hle 2)
    linarith only [hn a, hηa, hη, hf, Nat.cast_nonneg (α := ℝ) n,
      show 0 ≤ C * (n : ℝ) ^ e by positivity, show 0 ≤ η * n by positivity]
  have hrec : ∀ j < n, (Erdos30.h (j ^ 2) : ℝ) - j < (Erdos30.h (n ^ 2) : ℝ) - n := by
    intro j hj
    have hj' : (j : ℝ) < n := by exact_mod_cast hj
    have hpow := Real.rpow_le_rpow (by positivity) hj'.le he.le
    linarith only [hn j, mul_le_mul_of_nonneg_left hpow hC.le, mul_lt_mul_of_pos_left hj' hη]
  obtain ⟨u, v, hu, huv, hmid⟩ := hK n hnK.le hrec
  have huv' : (u : ℝ) + v = 2 * n := by exact_mod_cast huv
  linarith only [hn u, hn v, hmid, hch n u v (by omega) hu huv, huv',
    congrArg (fun x : ℝ => η * x) huv']

private lemma lower (h : H2) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : ℕ, (a : ℝ) - (Erdos30.h (a ^ 2) : ℝ) ≤ D + (a : ℝ) ^ e := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h e he he')
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro a
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K
    · have hn' : (n : ℝ) < K := by exact_mod_cast hn
      linarith [show 0 ≤ (Erdos30.h (n ^ 2) : ℝ) by positivity, show 0 ≤ (n : ℝ) ^ e by positivity]
    by_cases hr : ∀ j < n, (j : ℝ) - (Erdos30.h (j ^ 2) : ℝ) < (n : ℝ) - (Erdos30.h (n ^ 2) : ℝ)
    · obtain ⟨u, p, hp, hnp, hup, hmid⟩ := hK n (by omega) hr
      have hp' : (p : ℝ) ≤ (Erdos30.h (p ^ 2) : ℝ) + 1 := prime_lower p hp
      have hup' : (u : ℝ) + p = 2 * n := by exact_mod_cast hup
      linarith only [hr u (by omega), hp', hmid, hup', Nat.cast_nonneg (α := ℝ) K]
    · push Not at hr
      obtain ⟨j, hj, hge⟩ := hr
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
      linarith only [ih j hj, hge, Real.rpow_le_rpow (by positivity) hj' he.le]

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R2.H2 := by
  intro h₁ h₂ δ hδ hδ'
  let e := δ / 2
  have he : 0 < e := by unfold e; linarith
  have he' : e ≤ 1 / 2 := by unfold e; linarith
  obtain ⟨C, B, hC, hB, hup⟩ := upper h₁ he he'
  obtain ⟨D, hD, hlo⟩ := lower h₂ he he'
  have ht : Tendsto (fun a : ℕ => (a : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (2 * B + D + 4 * C + 4))
  refine ⟨max K 1, ?_⟩
  intro a b ha hab hba
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hlarge : 2 * B + D + 4 * C + 4 ≤ (a : ℝ) ^ e := hK a (by omega)
  have hscale : ∀ m : ℕ, m ≤ 3 * a → (m : ℝ) ^ e ≤ 3 * (a : ℝ) ^ e := by
    intro m hm
    have h3 : (3 : ℝ) ^ e ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (show e ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
    calc
      (m : ℝ) ^ e ≤ (3 * (a : ℝ)) ^ e :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) he.le
      _ ≤ 3 * (a : ℝ) ^ e := by
        rw [Real.mul_rpow (by norm_num) ha'.le]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hlow := hlo (a + b)
  have hsum := hscale (a + b) (by omega)
  rw [Nat.cast_add] at hlow hsum
  rw [show δ = e + e by unfold e; ring, Real.rpow_add ha']
  have h1 : 1 ≤ (a : ℝ) ^ e := by linarith
  linarith only [hup a, hup b, hlow, mul_le_mul_of_nonneg_left (hscale b (by omega)) hC.le,
    hsum, mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (a : ℝ) ^ e),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * B + D by positivity),
    show 0 ≤ (a : ℝ) ^ e by positivity]

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1

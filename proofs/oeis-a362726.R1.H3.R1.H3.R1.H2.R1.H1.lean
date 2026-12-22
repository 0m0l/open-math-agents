import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1
open Finset renaming range → 𝒜,Ico → 𝒞,sum_range_succ → 𝒥,sum_congr → 𝒦,mul_sum → 𝒩,mem_range → 𝒬,sum_sub_distrib → 𝒶,sum_Ico_eq_sum_range → 𝒾,prod_Ico_succ_top → 𝒿,sum_neg_distrib → 𝓁,prod_range_succ → 𝓂,sum_range_succ' → 𝓅,sum_add_distrib → 𝓆,prod_empty → 𝓇,prod_congr → 𝓈,prod_range_succ' → 𝓉,mem_Ico → 𝓊,Ico_self → 𝓌,sum_range_reflect → 𝓒,sum_range_sub → 𝓘,range_zero → 𝓙,sum_eq_sum_Ico_succ_bot → 𝓚,prod_ne_zero_iff → 𝓠,prod_inv_distrib → 𝓢,sum_Ico_reflect → 𝓣,range_eq_Ico → 𝓦,sum_eq_zero → 𝓨,sum_empty → 𝓫,prod_pow → 𝓬,dvd_sum → 𝓭,sum_subset → 𝓳,prod_mul_distrib → 𝓴,mem_filter → 𝓵,dvd_prod_of_mem → 𝓶
open Int renaming cast_natCast → 𝓔,cast_mul → 𝓮,cast → 𝓱
open Nat renaming choose_eq_zero_of_lt → 𝒢,factorial_succ → 𝒪,cast_one → 𝒰,cast_add → 𝒱,le_of_dvd → 𝒲,cast_sub → 𝒳,add_sub_cancel → 𝒵,choose_mul_succ_eq → 𝒷,choose_mul_factorial_mul_factorial → 𝒸,add_one_mul_choose_eq → 𝒻,cast_mul → 𝒽,cast_zero → 𝓀,choose_succ_right_eq → 𝓃,le_induction → 𝓋,choose_self → 𝓍,cast_pow → 𝓏,cast → 𝓐,cast_ofNat → 𝓑,strong_induction_on → 𝓖,cast_sum → 𝓗,sub_zero → 𝓛,choose_succ_self_right → 𝓜,not_dvd_of_pos_of_lt → 𝓥,choose_zero_right → 𝓧,choose_succ_self → 𝓩,choose_one_right → 𝓪,choose → 𝓯
open ZMod renaming castHom → 𝒯,natCast_self → 𝒴,natCast_eq_zero_iff → 𝒹,natCast_zmod_val → 𝓎,inv_zero → 𝓓,mul_inv_of_unit → 𝓷,isUnit_natCast_iff_not_dvd_pow → 𝓸,inv_mul_of_unit → 𝓹


/-!
Step H1 of the reduction oeis-a362726.R1.H3.R1.H3.R1.H2.R1, as one self-contained file.
Part 0 is the split of that step into E and T (the reduction file of PR 227867, here in namespace OMA.P726L3, lemma
main: E and T give the step). Part 1 proves T (P726T.lean, work by the earlier P726T workers; the finite identity
credits are in the comment there). Part 2 proves E from T (P726E.lean). The closing theorem combines them.
-/

namespace OMA.P726L3
open OMA.S_oeis_a362726
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    let i : ℕ → ZMod (p ^ 3) := fun s => ((s : ℕ) : ZMod (p ^ 3))⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let d : ℕ → ZMod (p ^ 3) := fun s => 5⁻¹ * (2 * b s - b (s - 1))
    ∑ n ∈ 𝒞          1 p, i n ^ 2 * (1 + 10 * (-1) ^ n * c n * d n) = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let i : ℕ → ZMod (p ^ 3) := fun s => ((s : ℕ) : ZMod (p ^ 3))⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    ∀ Y : ℕ → ZMod (p ^ 3), Y 0 = 0 → Y 1 = 1 →
    (∀ s : ℕ, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * Y (s + 2) =
      (11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Y (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * Y s) →
    (p : ZMod (p ^ 3)) ^ 2 * ∑ n ∈ 𝒞          1 p, i n ^ 2 * c n * (5⁻¹ * (Y (p - n) + 2 * Y (p - n - 1))) = 0

theorem pcube (p : ℕ) : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
  rw [← 𝓏           , 𝒴                ]

theorem ushift (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    IsUnit (-(p : ZMod (p ^ 3)) + (s : ZMod (p ^ 3)) + 2) := by
  have hnd : ¬ p ∣ s + 2 := fun h => by have := 𝒲             (by omega) h; omega
  have hu := OMA.SisterS2Lemmas.unit_inv p (s + 2) hp hnd
  push_cast at hu
  refine isUnit_iff_exists_inv.mpr ⟨((s : ZMod (p ^ 3)) + 2)⁻¹ + (p : ZMod (p ^ 3)) * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 2 +
    (p : ZMod (p ^ 3)) ^ 2 * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 3, ?_⟩
  linear_combination (1 + (p : ZMod (p ^ 3)) * ((s : ZMod (p ^ 3)) + 2)⁻¹ + (p : ZMod (p ^ 3)) ^ 2 * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 2) * hu -
    (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 3 * pcube p

theorem xstep {R : Type*} [CommRing R] (e S B0 B1 B2 F0 F1 F2 K0 K1 K2 : R) (he : e ^ 3 = 0)
    (eB : (S + 2) ^ 2 * B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * B1 + (S + 1) ^ 2 * B0)
    (e1 : (S + 2) ^ 2 * F2 + 2 * (S + 2) * B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * F1 +
      (22 * (S + 1) + 11) * B1 + (S + 1) ^ 2 * F0 + 2 * (S + 1) * B0)
    (e2 : (S + 2) ^ 2 * K2 + 2 * (S + 2) * F2 + B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * K1 +
      (22 * (S + 1) + 11) * F1 + 11 * B1 + (S + 1) ^ 2 * K0 + 2 * (S + 1) * F0 + B0) :
    (e + S + 2) ^ 2 * (B2 + e * F2 + e ^ 2 * K2) = (11 * (e + S + 1) ^ 2 + 11 * (e + S + 1) + 3) * (B1 + e * F1 + e ^ 2 * K1) +
      (e + S + 1) ^ 2 * (B0 + e * F0 + e ^ 2 * K0) := by
  linear_combination eB + e * e1 + e ^ 2 * e2 + (2 * (S + 2) * K2 + F2 - (22 * (S + 1) + 11) * K1 - 11 * F1 - 2 * (S + 1) * K0 - F0 +
    e * (K2 - 11 * K1 - K0)) * he

theorem zstep {R : Type*} [CommRing R] (P N S A0 A1 A2 : R) (hP : P = N + S + 3)
    (eB : (N + 2) ^ 2 * A2 = (11 * (N + 1) ^ 2 + 11 * (N + 1) + 3) * A1 + (N + 1) ^ 2 * A0) :
    (-P + S + 2) ^ 2 * A0 = (11 * (-P + S + 1) ^ 2 + 11 * (-P + S + 1) + 3) * (-A1) + (-P + S + 1) ^ 2 * A2 := by
  subst hP
  linear_combination (-1 : R) * eB

theorem bm2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hb : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1) :
    Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2) = -3 + 5 * (p : ZMod (p ^ 3)) + 5 * (p : ZMod (p ^ 3)) ^ 2 := by
  have e := OMA.SisterS2Lemmas.bq_rec p (p - 2)
  have h1 : p - 2 + 2 = p := by omega
  have h2 : p - 2 + 1 = p - 1 := by omega
  have hc : ((p - 2 : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - 2 := by rw [𝒳            (by omega)]; norm_num
  rw [h1, h2, hc] at e
  have hbp : Classical.choose OMA.SisterS2Lemmas.bq_ex p p = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def]
    have := OMA.SisterS2Lemmas.bb_pm3 p 1 hp (by omega)
    rw [mul_one] at this
    rw [this, OMA.SisterRank1.bb_one]
    norm_num
  rw [hbp, hb] at e
  linear_combination (-(1 + 2 * (p : ZMod (p ^ 3)) + 3 * (p : ZMod (p ^ 3)) ^ 2)) * e +
    (17 - 24 * (p : ZMod (p ^ 3)) + 4 * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2) - 3 * (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2)) * pcube p

theorem refl3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hb : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1) :
    ∀ s, s < p → Classical.choose OMA.SisterS2Lemmas.bq_ex p s - (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p s + (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.G2_ex p s - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p s =
      (-1) ^ s * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - s) := by
  intro s hs
  have key := OMA.SisterS2Lemmas.homog_x p (-(p : ZMod (p ^ 3))) (fun s hs => ushift p s hp hs)
    (fun k => Classical.choose OMA.SisterS2Lemmas.bq_ex p k - (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p k + (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.G2_ex p k - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p k -
      (-1) ^ k * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - k)) ?_ ?_ ?_ s hs
  · exact sub_eq_zero.mp key
  · rw [OMA.SisterS2Lemmas.G1_z, OMA.SisterS2Lemmas.G2_z, OMA.SisterS2Lemmas.Y_z, 𝓛           , hb,
      OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  · have h11 : p - 1 - 1 = p - 2 := by omega
    rw [OMA.SisterS2Lemmas.G1_o, OMA.SisterS2Lemmas.G2_o, OMA.SisterS2Lemmas.Y_o, h11, bm2 p hp h7 hb,
      OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    push_cast
    ring
  · intro k hk
    obtain ⟨n, hn⟩ : ∃ n, p = n + k + 3 := ⟨p - k - 3, by omega⟩
    have e1 : p - 1 - k = n + 2 := by omega
    have e2 : p - 1 - (k + 1) = n + 1 := by omega
    have e3 : p - 1 - (k + 2) = n := by omega
    rw [e1, e2, e3]
    have hP : (p : ZMod (p ^ 3)) = (n : ZMod (p ^ 3)) + (k : ZMod (p ^ 3)) + 3 := by
      have := congrArg (𝓐        : ℕ → ZMod (p ^ 3)) hn
      push_cast at this
      exact this
    have hz := zstep (p : ZMod (p ^ 3)) (n : ZMod (p ^ 3)) (k : ZMod (p ^ 3)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p n) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 2)) hP
      (OMA.SisterS2Lemmas.bq_rec p n)
    have he : (-(p : ZMod (p ^ 3))) ^ 3 = 0 := by linear_combination (-1 : ZMod (p ^ 3)) * pcube p
    have hx := xstep (-(p : ZMod (p ^ 3))) (k : ZMod (p ^ 3)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p k) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (k + 2))
      (Classical.choose OMA.SisterS2Lemmas.G1_ex p k) (Classical.choose OMA.SisterS2Lemmas.G1_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.G1_ex p (k + 2))
      (Classical.choose OMA.SisterS2Lemmas.G2_ex p k - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p k) (Classical.choose OMA.SisterS2Lemmas.G2_ex p (k + 1) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.G2_ex p (k + 2) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (k + 2)) he
      (OMA.SisterS2Lemmas.bq_rec p k) (OMA.SisterS2Lemmas.G1_rec p k hp hk)
      (by linear_combination OMA.SisterS2Lemmas.G2_rec p k hp hk - 3 * OMA.SisterS2Lemmas.Y_rec p k hp hk)
    rw [pow_add, pow_add]
    linear_combination hx - (-1 : ZMod (p ^ 3)) ^ k * hz

theorem algA {R : Type*} [CommRing R] (P C C' s H a K : R) (hp3 : P ^ 3 = 0) (hu : K * a = 1)
    (e : C' * K = C * (P - K)) (ih : P * C = P * (s * (1 - P * H))) :
    P * C' = P * (-s * (1 - P * (H + a))) := by
  linear_combination (-P * C' - P * s * (1 - P * H)) * hu + P * a * e + a * (P - K) * ih - s * a * H * hp3

theorem algD {R : Type*} [CommRing R] (P D D' H a K : R) (hp3 : P ^ 3 = 0) (hu : K * a = 1)
    (e : (P + K) * D = D' * K) (ih : P * D = P * (1 + P * H)) :
    P * D' = P * (1 + P * (H + a)) := by
  linear_combination (-P * D' + P * (1 + P * H)) * hu - P * a * e + a * (P + K) * ih + H * a * hp3

theorem algT {R : Type*} [CommRing R] (P t C D H a k s : R) (hp3 : P ^ 3 = 0) (hu : k * a = 1)
    (e : t * (P + k) = C ^ 2 * D * P) (hA : P * C = P * (s * (1 - P * H))) (hD : P * D = P * (1 + P * H))
    (hs : s ^ 2 = 1) : t = P * a - P ^ 2 * a ^ 2 - P ^ 2 * a * H := by
  have s1 : t * (P + k) = P * (1 - P * H) := by
    linear_combination e + (C * D + s * (1 - P * H) * D) * hA + s ^ 2 * (1 - P * H) ^ 2 * hD +
      P * (1 - P * H) ^ 2 * (1 + P * H) * hs + (-H ^ 2 + P * H ^ 3) * hp3
  linear_combination a * (1 - P * a + P ^ 2 * a ^ 2) * s1 - t * (1 - P * a + P ^ 2 * a ^ 2) * hu +
    (a ^ 3 + H * a ^ 2 - P * H * a ^ 3 - t * a ^ 3) * hp3

theorem algR {R : Type*} [CommRing R] (P k z a : R) (hp3 : P ^ 3 = 0) (hu : k * a = 1) (hz : (P - k) * z = 1) :
    P * z = -P * a - P ^ 2 * a ^ 2 := by
  linear_combination P * (-a * (1 + P * a + P ^ 2 * a ^ 2)) * hz - P * z * (1 + P * a + P ^ 2 * a ^ 2) * hu +
    (P * a ^ 3 * z - a ^ 3) * hp3

theorem tri_sum {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ 𝒜            n, a k * ∑ j ∈ 𝒜            (k + 1), a j =
      (∑ k ∈ 𝒜            n, a k) ^ 2 + ∑ k ∈ 𝒜            n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝒥                     (fun k => a k * ∑ j ∈ 𝒜            (k + 1), a j), 𝒥                     a n,
      𝒥                     (fun k => a k ^ 2) n]
    linear_combination ih

theorem chA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * ((-1) ^ k * (1 - (p : ZMod (p ^ 3)) * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹)) := by
  intro k
  induction k with
  | zero => intro _; simp [𝓓            ]
  | succ k ih =>
    intro hk
    have e := 𝓃                        (p - 1) k
    have c := congrArg (𝓐        : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    rw [𝒳            (by omega : k ≤ p - 1), 𝒳            (by omega : 1 ≤ p), 𝒰           ] at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := 𝒲             (by omega) hd; omega)
    push_cast at hu
    rw [𝒥                     _ (k + 1), pow_succ (-1 : ZMod (p ^ 3)) k]
    have := algA (p : ZMod (p ^ 3)) _ _ ((-1 : ZMod (p ^ 3)) ^ k) _ _ _ (pcube p) hu
      (by rw [c]; ring) (ih (by omega))
    push_cast
    linear_combination this

theorem chD (p : ℕ) (hp : p.Prime) (_h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p + k).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (1 + (p : ZMod (p ^ 3)) * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) := by
  intro k
  induction k with
  | zero => intro _; simp [𝓓            ]
  | succ k ih =>
    intro hk
    have e := 𝒻                         (p + k) k
    have c := congrArg (𝓐        : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := 𝒲             (by omega) hd; omega)
    push_cast at hu
    rw [𝒥                     _ (k + 1), show p + (k + 1) = p + k + 1 by ring]
    have := algD (p : ZMod (p ^ 3)) (((p + k).choose k : ℕ) : ZMod (p ^ 3)) (((p + k + 1).choose (k + 1) : ℕ) : ZMod (p ^ 3)) (∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) ((k : ZMod (p ^ 3)) + 1)⁻¹ ((k : ZMod (p ^ 3)) + 1) (pcube p) hu (by linear_combination c) (ih (by omega))
    push_cast
    linear_combination this

theorem hb_term (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 3)) =
      (p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ := by
  have e := 𝒷                      (p - 1 + k) k
  rw [show p - 1 + k + 1 = p + k by omega, show p + k - k = p by omega] at e
  have c := congrArg (𝓐        : ℕ → ZMod (p ^ 3)) e
  push_cast at c
  have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := 𝒲             (by omega) hd; omega)
  have hs : ((-1 : ZMod (p ^ 3)) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact algT (p : ZMod (p ^ 3)) _ _ _ _ _ _ _ (pcube p) hu (by rw [mul_assoc, c]; ring) (chA p hp h7 k hk) (chD p hp h7 k hk) hs

theorem hF (p : ℕ) (_hp : p.Prime) : (𝒜            p).filter (fun l => ¬ p ∣ l) = 𝒞          1 p := by
  ext l
  simp only [𝓵                , 𝒬               , 𝓊             ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases Nat.eq_zero_or_pos l with rfl | h
    · exact absurd (dvd_zero p) h2
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun hd => by have := 𝒲             (by omega) hd; omega⟩

theorem w2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ 𝒞          1 p, ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 = 0 := by
  have := OMA.SisterKappa.p_kills p 3 1 2 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, hF p hp] at this
  exact this

theorem w1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
  have hr := 𝓣                      (fun j => (((j : ℕ) : ZMod (p ^ 3)))⁻¹) 1 (by omega : p ≤ p + 1)
  rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at hr
  have key : ∀ k ∈ 𝒞          1 p, (p : ZMod (p ^ 3)) * ((((p - k) : ℕ) : ZMod (p ^ 3)))⁻¹ = -(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 := by
    intro k hk
    rw [𝓊             ] at hk
    have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := 𝒲             (by omega) hd; omega)
    have hz := OMA.SisterS2Lemmas.unit_inv p (p - k) hp (fun hd => by
      have := (Nat.dvd_sub_iff_right (by omega : k ≤ p) (dvd_refl p)).mp hd
      have := 𝒲             (by omega) this; omega)
    rw [𝒳            hk.2.le] at hz ⊢
    exact algR (p : ZMod (p ^ 3)) _ _ _ (pcube p) hu hz
  have h2 : (2 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) = 0 := by
    have e1 : (p : ZMod (p ^ 3)) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = ∑ k ∈ 𝒞          1 p, (-(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2) := by
      rw [← 𝒦                rfl key, ← 𝒩             , hr]
    rw [𝒶                     , ← 𝒩             , ← 𝒩             , w2 p hp h7] at e1
    linear_combination e1
  have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
  push_cast at h2u
  linear_combination (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h2u

theorem rng (p : ℕ) (hp : p.Prime) (f : ℕ → ZMod (p ^ 3)) (h0 : f 0 = 0) :
    ∑ k ∈ 𝒜            p, f k = ∑ k ∈ 𝒞          1 p, f k := by
  rw [𝓦                  , 𝓚                              hp.pos, h0, zero_add]

theorem bpm1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := by
  rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  push_cast
  rw [Nat.sub_add_cancel hp.one_lt.le, 𝓦                  , 𝓚                              hp.pos]
  rw [𝒦                rfl (fun k hk => hb_term p k hp h7 (𝓊.mp              hk).1 (𝓊.mp              hk).2)]
  have hT := tri_sum (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) p
  rw [rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) (by simp [𝓓            ]), rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) (by simp [𝓓            ]),
    rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2) (by simp [𝓓            ])] at hT
  have h1 := w1 p hp h7
  have h2 := w2 p hp h7
  have hT2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = 0 := by
    have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
    push_cast at h2u
    linear_combination (2 : ZMod (p ^ 3))⁻¹ * (p : ZMod (p ^ 3)) ^ 2 * hT + (2 : ZMod (p ^ 3))⁻¹ * ((p : ZMod (p ^ 3)) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h1 +
      (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) * h2u
  rw [𝒶                     , 𝒶                     , ← 𝒩             ,
    show ∑ k ∈ 𝒞          1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 from (𝒩              _ _ _).symm,
    show ∑ k ∈ 𝒞          1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ by
      rw [𝒩             ]; exact 𝒦                rfl (fun k _ => by ring)]
  norm_num
  linear_combination h1 - h2 - hT2

theorem main : H1 → H2 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro hH2 hH3
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H1
  intro p hp h7 q B b g1 g2 hg1z hg1o hg2z hg2o hg1 hg2 i c h u v w S
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hbb : ∀ t, b t = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hG1 : ∀ n, g1 n = Classical.choose OMA.SisterS2Lemmas.G1_ex p n := by
    have key : ∀ n, g1 n = Classical.choose OMA.SisterS2Lemmas.G1_ex p n ∧ g1 (n + 1) = Classical.choose OMA.SisterS2Lemmas.G1_ex p (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg1z, OMA.SisterS2Lemmas.G1_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg1o, OMA.SisterS2Lemmas.G1_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg1 n, OMA.SisterS2Lemmas.G1_ss, ← ih.1, ← ih.2]
        simp only [hbb, q]
    exact fun n => (key n).1
  have hG2 : ∀ n, g2 n = Classical.choose OMA.SisterS2Lemmas.G2_ex p n := by
    have key : ∀ n, g2 n = Classical.choose OMA.SisterS2Lemmas.G2_ex p n ∧ g2 (n + 1) = Classical.choose OMA.SisterS2Lemmas.G2_ex p (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg2z, OMA.SisterS2Lemmas.G2_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg2o, OMA.SisterS2Lemmas.G2_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg2 n, OMA.SisterS2Lemmas.G2_ss, ← ih.1, ← ih.2]
        simp only [hbb, hG1, q]
    exact fun n => (key n).1
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := bpm1 p hp h7
  have hR : ∀ s, s < p → b s - (p : ZMod (p ^ 3)) * g1 s + (p : ZMod (p ^ 3)) ^ 2 * g2 s - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p s =
      (-1) ^ s * b (p - 1 - s) := by
    intro s hs
    rw [hbb, hbb, hG1, hG2]
    exact refl3 p hp h7 hb1 s hs
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
    exact_mod_cast this
  have hp3 := pcube p
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := 𝒲             (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  let G : ℕ → ZMod (p ^ 3) := fun n => -(i n ^ 2 * c n * ((-1) ^ n * (5⁻¹ * (2 * b n - b (n - 1))) +
    3 * (p : ZMod (p ^ 3)) ^ 2 * (5⁻¹ * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n - 1)))))
  have key : ∀ t, t < p - 1 → u (t + 1) * u (p - 1 - t) - (p : ZMod (p ^ 3)) * (v (t + 1) * u (p - 1 - t)) +
      (p : ZMod (p ^ 3)) ^ 2 * (w (t + 1) * u (p - 1 - t)) = G (p - 1 - t) := by
    intro t ht
    have ea : p - (p - 1 - t) = t + 1 := by omega
    have ec : p - 1 - (t + 1) = p - 1 - t - 1 := by omega
    have f1 := hiq (t + 1) (by omega) (by omega)
    have f2 := hiq (p - 1 - t) (by omega) (by omega)
    have f3 : q (t + 1) + q (p - 1 - t) = (p : ZMod (p ^ 3)) := by
      simp only [q]
      rw [← 𝒱           , show t + 1 + (p - 1 - t) = p by omega]
    have f4 := hc5 t
    have f7 := hR (t + 1) (by omega)
    have f8 := hR t (by omega)
    rw [ec, pow_succ (-1 : ZMod (p ^ 3)) t] at f7
    have f9 : (-1 : ZMod (p ^ 3)) ^ (p - 1 - t) = (-1) ^ t := by
      have k1 : (-1 : ZMod (p ^ 3)) ^ (p - 1 - t) * (-1) ^ t = 1 := by
        rw [← pow_add, show p - 1 - t + t = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
      have k2 : ((-1 : ZMod (p ^ 3)) ^ t) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ZMod (p ^ 3)) ^ t * k1 - (-1 : ZMod (p ^ 3)) ^ (p - 1 - t) * k2
    simp only [u, v, w, h, G, 𝒵                 , ea, f9]
    set Is := i (t + 1)
    set In := i (p - 1 - t)
    set F := (5 : ZMod (p ^ 3))⁻¹
    set J1 := F * (g1 (t + 1) + 2 * g1 t)
    set J2 := F * (g2 (t + 1) + 2 * g2 t)
    set Ls := Is * c (t + 1) - (p : ZMod (p ^ 3)) * (Is * (J1 - Is * c (t + 1))) + (p : ZMod (p ^ 3)) ^ 2 * (Is * (J2 - Is * J1 + Is ^ 2 * c (t + 1)))
    set R := (-1) ^ t * (F * (2 * b (p - 1 - t) - b (p - 1 - t - 1))) + 3 * (p : ZMod (p ^ 3)) ^ 2 * (F * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (t + 1) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p t))
    have hA : (q (t + 1) - (p : ZMod (p ^ 3))) * Ls = c (t + 1) - (p : ZMod (p ^ 3)) * J1 + (p : ZMod (p ^ 3)) ^ 2 * J2 := by
      linear_combination (c (t + 1) - (p : ZMod (p ^ 3)) * J1 + (p : ZMod (p ^ 3)) * Is * c (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * J2 - (p : ZMod (p ^ 3)) ^ 2 * Is * J1 +
        (p : ZMod (p ^ 3)) ^ 2 * Is ^ 2 * c (t + 1)) * f1 + (-Is * J2 + Is ^ 2 * J1 - Is ^ 3 * c (t + 1)) * hp3
    have hB : c (t + 1) - (p : ZMod (p ^ 3)) * J1 + (p : ZMod (p ^ 3)) ^ 2 * J2 = R := by
      linear_combination -c (t + 1) * h5 + F * f4 + F * f7 + 2 * F * f8
    have hC : Ls = -In * R := by
      linear_combination (-Ls) * f2 + In * Ls * f3 - In * (hA.trans hB)
    linear_combination In * c (p - 1 - t) * hC
  have hsum : S u u - (p : ZMod (p ^ 3)) * S v u + (p : ZMod (p ^ 3)) ^ 2 * S w u = ∑ t ∈ 𝒜            (p - 1), G (p - 1 - t) := by
    simp only [S, 𝒩             , ← 𝒶                     , ← 𝓆                     ]
    apply 𝒦                rfl
    intro t ht
    exact key t (𝒬.mp                ht)
  have hre : ∑ t ∈ 𝒜            (p - 1), G (p - 1 - t) = ∑ n ∈ 𝒞          1 p, G n := by
    rw [𝒾                          , ← 𝓒                        (fun k => G (1 + k)) (p - 1)]
    apply 𝒦                rfl
    intro t ht
    have := 𝒬.mp                ht
    rw [show 1 + (p - 1 - 1 - t) = p - 1 - t by omega]
  have hE : ∑ n ∈ 𝒞          1 p, i n ^ 2 * (1 + 10 * (-1) ^ n * c n * (5⁻¹ * (2 * b n - b (n - 1)))) = 0 :=
    hH2 p hp h7
  have hT : (p : ZMod (p ^ 3)) ^ 2 * ∑ n ∈ 𝒞          1 p, i n ^ 2 * c n * (5⁻¹ * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n - 1))) = 0 :=
    hH3 p hp h7 _ (OMA.SisterS2Lemmas.Y_z p) (OMA.SisterS2Lemmas.Y_o p) (fun s hs => OMA.SisterS2Lemmas.Y_rec p s hp hs)
  have hfin : ∀ n, 10 * G n = i n ^ 2 - i n ^ 2 * (1 + 10 * (-1) ^ n * c n * (5⁻¹ * (2 * b n - b (n - 1)))) -
      30 * ((p : ZMod (p ^ 3)) ^ 2 * (i n ^ 2 * c n * (5⁻¹ * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n - 1))))) := by
    intro n
    simp only [G]
    ring
  have h30 : ∑ n ∈ 𝒞          1 p, 30 * ((p : ZMod (p ^ 3)) ^ 2 * (i n ^ 2 * c n * (5⁻¹ * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n - 1))))) =
      30 * ((p : ZMod (p ^ 3)) ^ 2 * ∑ n ∈ 𝒞          1 p, i n ^ 2 * c n * (5⁻¹ * (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n) + 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - n - 1)))) := by
    rw [𝒩             , 𝒩             ]
  rw [hsum, hre, 𝒩             , 𝒦                rfl (fun n _ => hfin n), 𝒶                     ,
    𝒶                     , hE, h30, hT]
  ring


end OMA.P726L3

namespace OMA.P726T2P
open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (p : ZMod (p ^ 3)) * g1 (p - 1) = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    (p : ZMod (p ^ 3)) ^ 2 * g2 (p - 1) = 0

theorem main : H1 → H2 → OMA.P726L3.H2 := by
  intro hH1 hH2
  unfold OMA.P726L3.H2
  intro p hp h7 i c Y hY0 hY1 hYr
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp3 := OMA.P726L3.pcube p
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := OMA.P726L3.bpm1 p hp h7
  have hbb : ∀ t, ((∑ k ∈ 𝒜            (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hA1 : (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p (p - 1) = 0 := by
    refine hH1 p hp h7 (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) ?_
    intro s
    rw [OMA.SisterS2Lemmas.G1_ss]
    simp only [hbb]
  have hA2 : (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.G2_ex p (p - 1) = 0 := by
    refine hH2 p hp h7 (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (Classical.choose OMA.SisterS2Lemmas.G2_ex p) (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p)
      (OMA.SisterS2Lemmas.G2_z p) (OMA.SisterS2Lemmas.G2_o p) ?_ ?_
    · intro s
      rw [OMA.SisterS2Lemmas.G1_ss]
      simp only [hbb]
    · intro s
      rw [OMA.SisterS2Lemmas.G2_ss]
      simp only [hbb]
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hb0 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 0 = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  have hb1' : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    norm_num
  have hα3 : 3 * ((p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1)) = 0 := by
    have hR := OMA.P726L3.refl3 p hp h7 hb1 (p - 1) (by omega)
    rw [show p - 1 - (p - 1) = 0 by omega, hb0, show p - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at hR
    rw [show p - 1 = 2 * m by omega] at hb1 hA1 hA2 ⊢
    linear_combination -hR + hb1 - hA1 + hA2
  have h3u : (3 : ZMod (p ^ 3)) * 3⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 3 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
    exact_mod_cast this
  have hα : (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1) = 0 := by
    linear_combination (3 : ZMod (p ^ 3))⁻¹ * hα3 - ((p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1)) * h3u
  have hYc : ∀ n, n + 1 < p → Y n = Classical.choose OMA.SisterS2Lemmas.Y_ex p n ∧ Y (n + 1) = Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨by rw [hY0, OMA.SisterS2Lemmas.Y_z], by rw [show (0 : ℕ) + 1 = 1 from rfl, hY1, OMA.SisterS2Lemmas.Y_o]⟩
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      refine ⟨ih'.2, ?_⟩
      have e1 := hYr n (by omega)
      have e2 := OMA.SisterS2Lemmas.Y_rec p n hp (by omega)
      have hu := OMA.SisterS2Lemmas.sq_inv p n hp (by omega)
      rw [ih'.1, ih'.2] at e1
      rw [show n + 1 + 1 = n + 2 from rfl]
      linear_combination (((n : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * (e1 - e2) - (Y (n + 2) - Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 2)) * hu
  have hcas : ∀ n, n + 1 < p → ((n : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose OMA.SisterS2Lemmas.bq_ex p n * Y (n + 1) - Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1) * Y n) = (-1) ^ n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show (0 : ℕ) + 1 = 1 from rfl, hY0, hY1, hb0, hb1']
      simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have e1 := hYr n (by omega)
      have e2 := OMA.SisterS2Lemmas.bq_rec p n
      rw [show n + 1 + 1 = n + 2 from rfl]
      push_cast
      linear_combination (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) * e1 - (Y (n + 1)) * e2 - ih'
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  set φ : ZMod (p ^ 3) →+* ZMod p := 𝒯            hd (ZMod p) with hφ
  have hsp : ∀ n, ((-1 : ZMod p) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hαF : φ (Y (p - 1)) = 0 := by
    have e := (hYc (p - 2) (by omega)).2
    rw [show p - 2 + 1 = p - 1 by omega] at e
    rw [e]
    exact OMA.SisterS2Lemmas.unkill p hp hd _ hα
  have hcasF : ∀ n, n + 1 < p → ((n : ZMod p) + 1) ^ 2 * (φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n)) * φ (Y (n + 1)) - φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) * φ (Y (n))) = (-1) ^ n := by
    intro n hn
    have e := congrArg φ (hcas n hn)
    simp only [map_mul, map_sub, map_pow, map_add, map_natCast, map_one, map_neg] at e
    exact e
  have hYrF : ∀ s, s + 2 < p → ((s : ZMod p) + 2) ^ 2 * φ (Y (s + 2)) =
      (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * φ (Y (s + 1)) + ((s : ZMod p) + 1) ^ 2 * φ (Y (s)) := by
    intro s hs
    have e := congrArg φ (hYr s hs)
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
    exact e
  have hy2 : φ (Y (p - 2)) = 1 := by
    have e := hcasF (p - 2) (by omega)
    have hc : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [𝒳            (by omega), 𝒴                ]
      norm_num
    have hpow : (-1 : ZMod p) ^ (p - 2) = -1 := by
      rw [show p - 2 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    rw [show p - 2 + 1 = p - 1 by omega, hαF, hb1, map_one, hc, hpow] at e
    linear_combination (-1 : ZMod p) * e
  have hW : ∀ k, k + 1 < p → ((-1 : ZMod p) ^ k * φ (Y (p - 1 - k)) + φ (Y (k)) = 0) ∧
      ((-1 : ZMod p) ^ (k + 1) * φ (Y (p - 1 - (k + 1))) + φ (Y (k + 1)) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [pow_zero, one_mul, 𝓛           , hαF, hY0, map_zero, add_zero]
      · rw [show p - 1 - (0 + 1) = p - 2 by omega, show (0 : ℕ) + 1 = 1 from rfl, hY1, map_one, hy2]
        ring
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      refine ⟨ih'.2, ?_⟩
      obtain ⟨n, hn⟩ : ∃ n, p = n + k + 3 := ⟨p - k - 3, by omega⟩
      have w0 := ih'.1
      have w1 := ih'.2
      rw [show p - 1 - k = n + 2 by omega] at w0
      rw [show p - 1 - (k + 1) = n + 1 by omega] at w1
      rw [show p - 1 - (k + 1 + 1) = n by omega, show k + 1 + 1 = k + 2 from rfl]
      have eN := hYrF n (by omega)
      have eK := hYrF k (by omega)
      have hnF : (n : ZMod p) = -(k : ZMod p) - 3 := by
        have := congrArg (𝓐        : ℕ → ZMod p) hn
        push_cast at this
        rw [𝒴                ] at this
        linear_combination (-1 : ZMod p) * this
      rw [hnF] at eN
      have h2 : ((k : ZMod p) + 2) ^ 2 * ((-1 : ZMod p) ^ (k + 2) * φ (Y (n)) + φ (Y (k + 2))) = 0 := by
        linear_combination (-((-1 : ZMod p) ^ k)) * eN + eK + ((k : ZMod p) + 1) ^ 2 * w0 +
          (11 * ((k : ZMod p) + 1) ^ 2 + 11 * ((k : ZMod p) + 1) + 3) * w1
      have hu := OMA.SisterS2Lemmas.unit_inv p (k + 2) hp (fun hd => by have := 𝒲             (by omega) hd; omega)
      obtain ⟨u, hu2⟩ : ∃ u : ZMod p, ((k : ZMod p) + 2) * u = 1 := ⟨φ ((((k + 2 : ℕ)) : ZMod (p ^ 3))⁻¹), by
        have := congrArg φ hu
        rw [map_mul, map_one, map_natCast] at this
        push_cast at this ⊢
        exact this⟩
      linear_combination u ^ 2 * h2 - ((-1 : ZMod p) ^ (k + 2) * φ (Y (n)) + φ (Y (k + 2))) * (((k : ZMod p) + 2) * u + 1) * hu2
  have hyr : ∀ s, s < p → φ (Y (p - 1 - s)) = -((-1 : ZMod p) ^ s * φ (Y (s))) := by
    intro s hs
    have w : (-1 : ZMod p) ^ s * φ (Y (p - 1 - s)) + φ (Y (s)) = 0 := by
      rcases s with _ | k
      · exact (hW 0 (by omega)).1
      · exact (hW k (by omega)).2
    linear_combination ((-1 : ZMod p) ^ s) * w - φ (Y (p - 1 - s)) * hsp s
  have hβ : ∀ n, n < p → φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - n)) = (-1) ^ n * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n)) := by
    intro n hn
    have e := congrArg φ (OMA.P726L3.refl3 p hp h7 hb1 n hn)
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_natCast, 𝒴                , map_ofNat] at e
    linear_combination (-((-1 : ZMod p) ^ n)) * e + (-φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - n))) * hsp n
  have hpar : ∀ n, n < p → (-1 : ZMod p) ^ (p - 1 - n) = (-1) ^ n := by
    intro n hn
    have e := pow_add (-1 : ZMod p) (p - 1 - n) n
    rw [show p - 1 - n + n = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at e
    linear_combination (-((-1 : ZMod p) ^ n)) * e + (-((-1 : ZMod p) ^ (p - 1 - n))) * hsp n
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
    exact_mod_cast this
  have h5p : (5 : ZMod p) * φ 5⁻¹ = 1 := by
    have e := congrArg φ h5
    rwa [map_mul, map_ofNat, map_one] at e
  have h5φ : φ 5⁻¹ = (5 : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right h5p
  rw [h5φ] at h5p
  have hcF : ∀ t, φ (c (t + 1)) = (5 : ZMod p)⁻¹ * (φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) + 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t))) := by
    intro t
    have e0 : 5 * c (t + 1) = Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) + 2 * Classical.choose OMA.SisterS2Lemmas.bq_ex p t := by
      have := OMA.SisterS2Lemmas.five_q p t
      rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A] at this
      exact this
    have e := congrArg φ e0
    simp only [map_add, map_mul, map_ofNat] at e
    linear_combination (5 : ZMod p)⁻¹ * e - φ (c (t + 1)) * h5p
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ZMod p, ∀ t, J t = ((t : ZMod p) + 1)⁻¹ := ⟨_, fun t => rfl⟩
  have hiJe : ∀ t, t + 1 < p → ((t : ZMod p) + 1) * φ (i (t + 1)) = 1 := by
    intro t ht
    have hu := OMA.SisterS2Lemmas.unit_inv p (t + 1) hp (fun hd => by have := 𝒲             (by omega) hd; omega)
    have e0 : ((t + 1 : ℕ) : ZMod (p ^ 3)) * i (t + 1) = 1 := hu
    have e := congrArg φ e0
    rw [map_mul, map_one, map_natCast] at e
    push_cast at e
    exact e
  have hiJ : ∀ t, t + 1 < p → φ (i (t + 1)) = J t := by
    intro t ht
    rw [hJ]
    exact eq_inv_of_mul_eq_one_right (hiJe t ht)
  have hJ1 : ∀ t, t + 1 < p → J t * ((t : ZMod p) + 1) = 1 := by
    intro t ht
    rw [← hiJ t ht]
    linear_combination hiJe t ht
  have hJr : ∀ t, t + 1 < p → J (p - 1 - (t + 1)) = -J t := by
    intro t ht
    have hc : ((p - 1 - (t + 1) : ℕ) : ZMod p) = -(t : ZMod p) - 2 := by
      have h := congrArg (𝓐        : ℕ → ZMod p) (show p - 1 - (t + 1) + (t + 2) = p by omega)
      push_cast at h
      rw [𝒴                ] at h
      linear_combination h
    rw [hJ, hJ, hc, show -(t : ZMod p) - 2 + 1 = -((t : ZMod p) + 1) by ring, inv_neg]
  obtain ⟨Hf, hHf⟩ : ∃ Hf : ℕ → ZMod p, ∀ t, Hf t = (-1) ^ (t + 1) * J t ^ 2 * (φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) + 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t))) * (φ (Y (t)) - 2 * φ (Y (t + 1))) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℕ → ZMod p, ∀ t, Gf t = (-1) ^ (t + 1) * J t ^ 2 * (2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) - φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t))) * (φ (Y (t + 1)) + 2 * φ (Y (t))) :=
    ⟨_, fun t => rfl⟩
  have hP1 : ∀ t, t < p - 1 → φ (i (1 + t) ^ 2 * c (1 + t) * (5⁻¹ * (Y (p - (1 + t)) + 2 * Y (p - (1 + t) - 1)))) = (5 : ZMod p)⁻¹ * 5⁻¹ * Hf t := by
    intro t ht
    rw [show 1 + t = t + 1 from add_comm 1 t, show p - (t + 1) = p - 1 - t by omega, show p - 1 - t - 1 = p - 1 - (t + 1) by omega]
    simp only [map_mul, map_add, map_pow, map_ofNat]
    rw [h5φ, hiJ t (by omega), hcF t, hyr t (by omega), hyr (t + 1) (by omega), hHf]
    ring
  have hP2 : ∀ t, t < p - 1 → Gf (p - 2 - t) = Hf t := by
    intro t ht
    rw [hGf, hHf, show p - 2 - t + 1 = p - 1 - t by omega, show p - 2 - t = p - 1 - (t + 1) by omega,
      hβ t (by omega), hβ (t + 1) (by omega), hyr t (by omega), hyr (t + 1) (by omega), hpar t (by omega), hJr t (by omega)]
    linear_combination (-((-1 : ZMod p) ^ t) * (J t ^ 2 * (φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) + 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t))) * (φ (Y (t)) - 2 * φ (Y (t + 1))))) * hsp t
  have hP3 : ∀ t, t < p - 1 → Gf t = -Hf t + 5 * J t ^ 4 := by
    intro t ht
    have cas := hcasF t (by omega)
    have hj := hJ1 t (by omega)
    rw [hGf, hHf]
    linear_combination (5 * (-1 : ZMod p) ^ t * J t ^ 4) * cas +
      (-5 * (-1 : ZMod p) ^ t * J t ^ 2 * (φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t)) * φ (Y (t + 1)) - φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) * φ (Y (t))) * (J t * ((t : ZMod p) + 1) + 1)) * hj +
      (5 * J t ^ 4) * hsp t
  have hJ4 : ∑ t ∈ 𝒜            (p - 1), J t ^ 4 = 0 := by
    have hk := OMA.SisterKappa.p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
    rw [mul_one, OMA.P726L3.hF p hp] at hk
    have e := OMA.SisterS2Lemmas.unkill p hp hd _ hk
    rw [map_sum, 𝒾                          ] at e
    refine Eq.trans (𝒦                rfl (fun t ht => ?_)) e
    have ht' := 𝒬.mp                ht
    rw [map_pow, add_comm 1 t]
    exact (congrArg (· ^ 4) (hiJ t (by omega))).symm
  have hSH : ∑ t ∈ 𝒜            (p - 1), Hf t = 0 := by
    have e1 : ∑ t ∈ 𝒜            (p - 1), Hf t = ∑ t ∈ 𝒜            (p - 1), Gf (p - 1 - 1 - t) :=
      𝒦                rfl (fun t ht => by
        rw [show p - 1 - 1 - t = p - 2 - t by omega]
        exact (hP2 t (𝒬.mp                ht)).symm)
    have e2 := 𝓒                        Gf (p - 1)
    have e3 : ∑ t ∈ 𝒜            (p - 1), Gf t = ∑ t ∈ 𝒜            (p - 1), (-Hf t + 5 * J t ^ 4) :=
      𝒦                rfl (fun t ht => hP3 t (𝒬.mp                ht))
    rw [𝓆                     , 𝓁                     , ← 𝒩             , hJ4] at e3
    have h2S : 2 * ∑ t ∈ 𝒜            (p - 1), Hf t = 0 := by linear_combination e1 + e2 + e3
    have h2 : (2 : ZMod (p ^ 3)) * 2⁻¹ = 1 := by
      have := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := 𝒲             (by norm_num) hd; omega)
      exact_mod_cast this
    have h2F := congrArg φ h2
    rw [map_mul, map_one, map_ofNat] at h2F
    linear_combination φ 2⁻¹ * h2S - (∑ t ∈ 𝒜            (p - 1), Hf t) * h2F
  have hX : φ (∑ n ∈ 𝒞          1 p, i n ^ 2 * c n * (5⁻¹ * (Y (p - n) + 2 * Y (p - n - 1)))) = 0 := by
    rw [map_sum, 𝒾                          ]
    calc _ = ∑ t ∈ 𝒜            (p - 1), (5 : ZMod p)⁻¹ * 5⁻¹ * Hf t :=
          𝒦                rfl (fun t ht => hP1 t (𝒬.mp                ht))
      _ = 0 := by rw [← 𝒩             , hSH, mul_zero]
  exact OMA.SisterKappa.kill1 p 3 hp (by norm_num) hd _ hX

end OMA.P726T2P

namespace OMA.P726T1
open Polynomial

section gen
variable {R : Type*} [CommRing R]

def Dp (x : R) (k : ℕ) : R := ∏ j ∈ 𝒜            k, (x - (j : R))
def Ap (x : R) (k : ℕ) : R := ∏ j ∈ 𝒜            k, (x + ((j : R) + 1))
def Bt (w : ℕ → R) (x : R) (k : ℕ) : R := Dp x k ^ 2 * Ap x k * w k
def Sm (w : ℕ → R) (x : R) (K : ℕ) : R := ∑ k ∈ 𝒜            (K + 1), Bt w x k

theorem Dp_succ (x : R) (k : ℕ) : Dp x (k + 1) = Dp x k * (x - k) := 𝓂                      _ _
theorem Ap_succ (x : R) (k : ℕ) : Ap x (k + 1) = Ap x k * (x + ((k : R) + 1)) := 𝓂                      _ _

theorem Dp_up (x : R) (m : ℕ) : Dp (x + 1) (m + 1) = (x + 1) * Dp x m := by
  unfold Dp
  rw [𝓉                      , mul_comm]
  congr 1
  · simp
  · exact 𝓈                 rfl (fun j _ => by push_cast; ring)

theorem Dp_dn (x : R) (m : ℕ) : x * Dp (x - 1) (m + 1) = Dp x m * (x - m) * (x - m - 1) := by
  have h1 : Dp x (m + 2) = Dp (x - 1) (m + 1) * x := by
    unfold Dp
    rw [𝓉                       _ (m + 1)]
    congr 1
    · exact 𝓈                 rfl (fun j _ => by push_cast; ring)
    · simp
  have h2 : Dp x (m + 2) = Dp x m * (x - m) * (x - m - 1) := by
    rw [Dp_succ, Dp_succ]; push_cast; ring
  linear_combination h2 - h1

theorem Ap_dn (x : R) (m : ℕ) : Ap (x - 1) (m + 1) = x * Ap x m := by
  unfold Ap
  rw [𝓉                      , mul_comm]
  congr 1
  · simp
  · exact 𝓈                 rfl (fun j _ => by push_cast; ring)

theorem Ap_up (x : R) (m : ℕ) : (x + 1) * Ap (x + 1) (m + 1) = Ap x m * (x + m + 1) * (x + m + 2) := by
  have h1 : Ap x (m + 2) = Ap (x + 1) (m + 1) * (x + 1) := by
    unfold Ap
    rw [𝓉                       _ (m + 1)]
    congr 1
    · exact 𝓈                 rfl (fun j _ => by push_cast; ring)
    · simp
  have h2 : Ap x (m + 2) = Ap x m * (x + m + 1) * (x + m + 2) := by
    rw [Ap_succ, Ap_succ]; push_cast; ring
  linear_combination h2 - h1

theorem wz_step (w : ℕ → R) (x : R) (m : ℕ) (hw : w m = ((m : R) + 1) ^ 3 * w (m + 1)) :
    (x + 1) ^ 2 * Bt w (x + 1) (m + 1) - (11 * x ^ 2 + 11 * x + 3) * Bt w x (m + 1) - x ^ 2 * Bt w (x - 1) (m + 1) =
      Bt w x (m + 1) * (((m : R) + 2) ^ 2 + 6 * x * ((m : R) + 2) + ((m : R) + 2) - 11 * x ^ 2 - 15 * x - 4) -
      Bt w x m * (((m : R) + 1) ^ 2 + 6 * x * ((m : R) + 1) + ((m : R) + 1) - 11 * x ^ 2 - 15 * x - 4) := by
  have h2 := Ap_up x m
  have h5 := Dp_dn x m
  unfold Bt
  rw [Dp_up, Dp_succ x m, Ap_succ x m, Ap_dn]
  linear_combination ((x + 1) ^ 3 * Dp x m ^ 2 * w (m + 1)) * h2 -
    (x * Ap x m * w (m + 1) * (x * Dp (x - 1) (m + 1) + Dp x m * (x - m) * (x - m - 1))) * h5 +
    (Dp x m ^ 2 * Ap x m * (((m : R) + 1) ^ 2 + 6 * x * ((m : R) + 1) + ((m : R) + 1) - 11 * x ^ 2 - 15 * x - 4)) * hw

theorem wz_sum (w : ℕ → R) (x : R) (K : ℕ) (hw : ∀ m, m < K → w m = ((m : R) + 1) ^ 3 * w (m + 1)) :
    (x + 1) ^ 2 * Sm w (x + 1) K - (11 * x ^ 2 + 11 * x + 3) * Sm w x K - x ^ 2 * Sm w (x - 1) K =
      Bt w x K * (((K : R) + 1) ^ 2 + 6 * x * ((K : R) + 1) + ((K : R) + 1) - 11 * x ^ 2 - 15 * x - 4) := by
  induction K with
  | zero => simp [Sm, Bt, Dp, Ap]; ring
  | succ K ih =>
    have e := wz_step w x K (hw K (by omega))
    have ih' := ih (fun m hm => hw m (by omega))
    unfold Sm at *
    rw [𝒥                     _ (K + 1), 𝒥                     _ (K + 1), 𝒥                     _ (K + 1)]
    push_cast
    linear_combination ih' + e

end gen

section poly
variable {S : Type*} [CommRing S]

theorem dec2 (f : S[X]) : f = C (f.coeff 0) + X * C (f.coeff 1) + X ^ 2 * f.divX.divX := by
  have h1 := divX_mul_X_add f
  have h2 := divX_mul_X_add f.divX
  rw [coeff_divX] at h2
  simp only [zero_add] at h2
  linear_combination -h1 - X * h2

theorem dec3 (f : S[X]) : f = C (f.coeff 0) + X * C (f.coeff 1) + X ^ 2 * C (f.coeff 2) + X ^ 3 * f.divX.divX.divX := by
  have h1 := divX_mul_X_add f
  have h2 := divX_mul_X_add f.divX
  have h3 := divX_mul_X_add f.divX.divX
  rw [coeff_divX] at h2 h3
  rw [coeff_divX] at h3
  simp only [zero_add] at h2 h3
  linear_combination -h1 - X * h2 - X ^ 2 * h3

theorem c1_ev (f : S[X]) : f.coeff 1 = eval 0 (derivative f) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp

theorem x2z (f : S[X]) (h : X ^ 2 ∣ f) : f.coeff 0 = 0 ∧ f.coeff 1 = 0 := by
  obtain ⟨g, rfl⟩ := h
  simp [coeff_X_pow_mul']

theorem rec_ext (a : S) (f0 f1 f2 r : S[X])
    (E : (C a + X + 1) ^ 2 * f2 - (11 * (C a + X) ^ 2 + 11 * (C a + X) + 3) * f1 - (C a + X) ^ 2 * f0 = X ^ 2 * r) :
    (a + 1) ^ 2 * f2.coeff 0 = (11 * a ^ 2 + 11 * a + 3) * f1.coeff 0 + a ^ 2 * f0.coeff 0 ∧
    (a + 1) ^ 2 * f2.coeff 1 + 2 * (a + 1) * f2.coeff 0 =
      (11 * a ^ 2 + 11 * a + 3) * f1.coeff 1 + (22 * a + 11) * f1.coeff 0 + a ^ 2 * f0.coeff 1 + 2 * a * f0.coeff 0 := by
  have e0 := congrArg (fun f => eval 0 f) E
  have e1 := congrArg (fun f => eval 0 (derivative f)) E
  simp only [c1_ev, coeff_zero_eq_eval_zero]
  simp [sq, derivative_mul] at e0 e1
  constructor
  · linear_combination e0
  · linear_combination e1
end poly

theorem map_Sm {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (w : ℕ → R) (x : R) (K : ℕ) :
    f (Sm w x K) = Sm (fun k => f (w k)) (f x) K := by
  simp [Sm, Bt, Dp, Ap, map_sum, map_prod]

theorem Sm_neg1 {R : Type*} [CommRing R] (w : ℕ → R) (K : ℕ) : Sm w (-1) K = w 0 := by
  unfold Sm
  rw [𝓅                     ]
  have : ∀ k ∈ 𝒜            K, Bt w (-1) (k + 1) = 0 := by
    intro k _
    simp [Bt, Ap, 𝓉                      ]
  rw [𝓨                  this]
  simp [Bt, Dp, Ap]

theorem divis {S : Type*} [CommRing S] (w : ℕ → S[X]) (n k : ℕ) (h : n < k) : X ^ 2 ∣ Bt w (C (n : S) + X) k := by
  have h1 := 𝓶                      (fun j : ℕ => C (n : S) + X - (j : S[X])) (𝒬.2                h)
  have e : C (n : S) + X - ((n : ℕ) : S[X]) = X := by rw [← map_natCast (C : S →+* S[X]) n]; ring
  simp only [e] at h1
  unfold Bt
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _) _

section spec
variable (p : ℕ)

def uu (k : ℕ) : ZMod (p ^ 3) := ∏ j ∈ 𝒜            k, (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹
noncomputable def ww (k : ℕ) : (ZMod (p ^ 3))[X] := C (uu p k ^ 3)
noncomputable def ph (s : ℕ) : (ZMod (p ^ 3))[X] := Sm (ww p) (C (s : ZMod (p ^ 3)) + X) (p - 1)

theorem ww_ok (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    ∀ m, m < p - 1 → ww p m = ((m : (ZMod (p ^ 3))[X]) + 1) ^ 3 * ww p (m + 1) := by
  intro m hm
  have h := hu (m + 1) (by omega) (by omega)
  unfold ww uu
  rw [𝓂                     , show ((m : (ZMod (p ^ 3))[X]) + 1) = C ((m + 1 : ℕ) : ZMod (p ^ 3)) by simp, ← C_pow, ← C_mul]
  congr 1
  linear_combination (-(∏ j ∈ 𝒜            m, (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 *
    (1 + ((m + 1 : ℕ) : ZMod (p ^ 3)) * ((m + 1 : ℕ) : ZMod (p ^ 3))⁻¹ + (((m + 1 : ℕ) : ZMod (p ^ 3)) * ((m + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2)) * h

theorem ph_rec (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) (s : ℕ) (hs : s + 2 < p) :
    (((s + 1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (ph p (s + 2)).coeff 0 = (11 * ((s + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 + 11 * ((s + 1 : ℕ) : ZMod (p ^ 3)) + 3) * (ph p (s + 1)).coeff 0 + ((s + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 * (ph p s).coeff 0 ∧
    (((s + 1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (ph p (s + 2)).coeff 1 + 2 * (((s + 1 : ℕ) : ZMod (p ^ 3)) + 1) * (ph p (s + 2)).coeff 0 =
      (11 * ((s + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 + 11 * ((s + 1 : ℕ) : ZMod (p ^ 3)) + 3) * (ph p (s + 1)).coeff 1 + (22 * ((s + 1 : ℕ) : ZMod (p ^ 3)) + 11) * (ph p (s + 1)).coeff 0 + ((s + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 * (ph p s).coeff 1 + 2 * ((s + 1 : ℕ) : ZMod (p ^ 3)) * (ph p s).coeff 0 := by
  have W := wz_sum (ww p) (C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X) (p - 1) (ww_ok p hu)
  obtain ⟨r, hr⟩ := divis (ww p) (s + 1) (p - 1) (by omega)
  refine rec_ext _ _ _ _ (r * ((((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) ^ 2 + 6 * (C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X) * (((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) + (((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) - 11 * (C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X) ^ 2 - 15 * (C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X) - 4)) ?_
  unfold ph
  rw [show C ((s + 2 : ℕ) : ZMod (p ^ 3)) + X = C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X + 1 by
      rw [show ((s + 2 : ℕ) : ZMod (p ^ 3)) = ((s + 1 : ℕ) : ZMod (p ^ 3)) + 1 by push_cast; ring, map_add, map_one]; ring,
    show C ((s : ℕ) : ZMod (p ^ 3)) + X = C ((s + 1 : ℕ) : ZMod (p ^ 3)) + X - 1 by
      rw [show ((s + 1 : ℕ) : ZMod (p ^ 3)) = ((s : ℕ) : ZMod (p ^ 3)) + 1 by push_cast; ring, map_add, map_one]; ring,
    W, hr]
  ring

theorem ph0 (_h7 : 7 ≤ p) : (ph p 0).coeff 0 = 1 ∧ (ph p 0).coeff 1 = 0 := by
  unfold ph Sm
  rw [𝓅                     ]
  obtain ⟨g, hg⟩ : X ^ 2 ∣ ∑ k ∈ 𝒜            (p - 1), Bt (ww p) (C ((0 : ℕ) : ZMod (p ^ 3)) + X) (k + 1) :=
    𝓭              (fun k _ => divis (ww p) 0 (k + 1) (by omega))
  rw [hg]
  simp [Bt, Dp, Ap, ww, uu, coeff_X_pow_mul', coeff_one]

theorem ph1 (_h7 : 7 ≤ p) : (ph p 1).coeff 0 = 3 ∧ (ph p 1).coeff 1 = 5 := by
  unfold ph Sm
  rw [show p - 1 + 1 = p - 2 + 1 + 1 by omega, 𝓅                     , 𝓅                     ]
  obtain ⟨g, hg⟩ : X ^ 2 ∣ ∑ k ∈ 𝒜            (p - 2), Bt (ww p) (C ((1 : ℕ) : ZMod (p ^ 3)) + X) (k + 1 + 1) :=
    𝓭              (fun k _ => divis (ww p) 1 (k + 1 + 1) (by omega))
  rw [hg]
  simp only [c1_ev, coeff_zero_eq_eval_zero]
  simp [Bt, Dp, Ap, ww, uu, sq, derivative_mul]
  constructor <;> norm_num

theorem ev_ph (hp : 1 ≤ p) : eval (-(p : ZMod (p ^ 3))) (ph p (p - 1)) = 1 := by
  have := map_Sm (evalRingHom (-(p : ZMod (p ^ 3)))) (ww p) (C ((p - 1 : ℕ) : ZMod (p ^ 3)) + X) (p - 1)
  rw [coe_evalRingHom] at this
  unfold ph
  rw [this]
  have e : eval (-(p : ZMod (p ^ 3))) (C ((p - 1 : ℕ) : ZMod (p ^ 3)) + X) = -1 := by
    simp [𝒳            hp]; ring
  rw [e, Sm_neg1]
  simp [ww, uu]

theorem ev3 (f : (ZMod (p ^ 3))[X]) :
    eval (-(p : ZMod (p ^ 3))) f = f.coeff 0 - p * f.coeff 1 + p ^ 2 * f.coeff 2 := by
  have h := congrArg (eval (-(p : ZMod (p ^ 3)))) (dec3 f)
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← 𝓏           , 𝒴                ]
  simp at h
  rw [h]
  linear_combination (-eval (-(p : ZMod (p ^ 3))) f.divX.divX.divX) * hp3
end spec

theorem phi_eq (p : ℕ) (h7 : 7 ≤ p) (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1)
    (hsq : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1)
    (b g1 : ℕ → ZMod (p ^ 3)) (hb0 : b 0 = 1) (hb1 : b 1 = 3)
    (hbr : ∀ n : ℕ, ((n : ZMod (p ^ 3)) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * b (n + 1) + ((n : ZMod (p ^ 3)) + 1) ^ 2 * b n)
    (hg0 : g1 0 = 0) (hg1 : g1 1 = 5)
    (hgr : ∀ s : ℕ, g1 (s + 2) = (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * g1 (s + 1) + (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * b (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * g1 s + 2 * ((s : ZMod (p ^ 3)) + 1) * b s - 2 * ((s : ZMod (p ^ 3)) + 2) * b (s + 2))) :
    ∀ s, s + 1 < p → ((ph p s).coeff 0 = b s ∧ (ph p s).coeff 1 = g1 s) ∧
      ((ph p (s + 1)).coeff 0 = b (s + 1) ∧ (ph p (s + 1)).coeff 1 = g1 (s + 1)) := by
  intro s
  induction s with
  | zero =>
    intro _
    have h0 := ph0 p h7
    have h1 := ph1 p h7
    exact ⟨⟨by rw [h0.1, hb0], by rw [h0.2, hg0]⟩, ⟨by rw [h1.1, hb1], by rw [h1.2, hg1]⟩⟩
  | succ s ih =>
    intro hs
    obtain ⟨⟨a0, a1⟩, ⟨c0, c1⟩⟩ := ih (by omega)
    refine ⟨⟨c0, c1⟩, ?_⟩
    show (ph p (s + 2)).coeff 0 = b (s + 2) ∧ (ph p (s + 2)).coeff 1 = g1 (s + 2)
    obtain ⟨e0, e1⟩ := ph_rec p hu s (by omega)
    have hi := hsq s (by omega)
    have hb := hbr s
    have hg := hgr s
    simp only [a0, a1, c0, c1] at e0 e1
    push_cast at e0 e1
    have d0 : (ph p (s + 2)).coeff 0 = b (s + 2) := by
      linear_combination (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * (e0 - hb) - ((ph p (s + 2)).coeff 0 - b (s + 2)) * hi
    refine ⟨d0, ?_⟩
    rw [d0] at e1
    linear_combination (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * e1 - ((ph p (s + 2)).coeff 1) * hi - hg

theorem tri_sum2 {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ 𝒜            n, a k * ∑ j ∈ 𝒜            (k + 1), a j =
      (∑ k ∈ 𝒜            n, a k) ^ 2 + ∑ k ∈ 𝒜            n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝒥                     (fun k => a k * ∑ j ∈ 𝒜            (k + 1), a j), 𝒥                     a n,
      𝒥                     (fun k => a k ^ 2) n]
    linear_combination ih

theorem lin {F : Type*} [Field F] (c : ℕ → F) (n : ℕ) (hc : ∀ j, j < n → c j ≠ 0) :
    eval 0 (∏ j ∈ 𝒜            n, (X + C (c j))) = ∏ j ∈ 𝒜            n, c j ∧
    eval 0 (derivative (∏ j ∈ 𝒜            n, (X + C (c j)))) = (∏ j ∈ 𝒜            n, c j) * ∑ j ∈ 𝒜            n, (c j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih (fun j hj => hc j (by omega))
    have hn := mul_inv_cancel₀ (hc n (by omega))
    rw [𝓂                     , 𝓂                     , 𝒥                    , derivative_mul]
    constructor
    · simp [i0]
    · simp only [eval_mul, eval_add, eval_X, eval_C, derivative_add, derivative_X, derivative_C, add_zero, zero_add, mul_one, i0, i1]
      linear_combination (-(∏ j ∈ 𝒜            n, c j)) * hn

theorem modp_c2 (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (v : ℕ → ZMod p)
    (hv : ∀ k, k < p → v k = ∏ j ∈ 𝒜            k, ((j : ZMod p) + 1)⁻¹)
    (hS : ∑ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ = 0)
    (hS2 : ∑ m ∈ 𝒜            (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0) :
    (Sm (fun k => C (v k ^ 3)) (C (-1) + X) (p - 1)).coeff 2 = 0 := by
  have hnz : ∀ j, j + 1 < p → ((j : ZMod p) + 1) ≠ 0 := by
    intro j hj h
    have : ((j + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    rw [𝒹                       ] at this
    have := 𝒲             (by omega) this
    omega
  have term : ∀ m, m < p - 1 → (Bt (fun k => C (v k ^ 3)) (C (-1) + X) (m + 1)).coeff 2 =
      ((m : ZMod p) + 1)⁻¹ * (∑ j ∈ 𝒜            m, ((j : ZMod p) + 1)⁻¹ - 2 * ∑ j ∈ 𝒜            (m + 1), ((j : ZMod p) + 1)⁻¹) := by
    intro m hm
    have ex : (C (-1) + X : (ZMod p)[X]) = X - 1 := by simp; ring
    have hD : Dp (X - 1 : (ZMod p)[X]) (m + 1) = ∏ j ∈ 𝒜            (m + 1), (X + C (-((j : ZMod p) + 1))) :=
      𝓈                 rfl (fun j _ => by simp; ring)
    have hA : Ap (X : (ZMod p)[X]) m = ∏ j ∈ 𝒜            m, (X + C ((j : ZMod p) + 1)) :=
      𝓈                 rfl (fun j _ => by simp)
    obtain ⟨d0, d1⟩ := lin (fun j => -((j : ZMod p) + 1)) (m + 1) (fun j hj => neg_ne_zero.2 (hnz j (by omega)))
    obtain ⟨a0, a1⟩ := lin (fun j => ((j : ZMod p) + 1)) m (fun j hj => hnz j (by omega))
    unfold Bt
    rw [ex, Ap_dn, hD, hA, show ∀ D A V : (ZMod p)[X], D ^ 2 * (X * A) * V = X * (D ^ 2 * A * V) by intros; ring,
      coeff_X_mul, c1_ev]
    simp only [derivative_mul, derivative_pow, derivative_C, eval_mul, eval_add, eval_pow, eval_C, mul_zero, add_zero,
      d0, d1, a0, a1]
    have hP : (∏ j ∈ 𝒜            (m + 1), -((j : ZMod p) + 1)) ^ 2 = (∏ j ∈ 𝒜            m, ((j : ZMod p) + 1)) ^ 2 * ((m : ZMod p) + 1) ^ 2 := by
      rw [← 𝓬              , ← 𝓬              ]; simp only [neg_sq]; rw [𝓂                     ]
    have hV : v (m + 1) = (∏ j ∈ 𝒜            m, ((j : ZMod p) + 1))⁻¹ * ((m : ZMod p) + 1)⁻¹ := by
      rw [hv (m + 1) (by omega), 𝓂                     , 𝓢                      ]
    have hPA : (∏ j ∈ 𝒜            m, ((j : ZMod p) + 1)) ≠ 0 := 𝓠.2                       (fun j hj => hnz j (by simp at hj; omega))
    have hm1 := hnz m (by omega)
    have hneg : ∀ j ∈ 𝒜            (m + 1), (-((j : ZMod p) + 1))⁻¹ = -((j : ZMod p) + 1)⁻¹ := fun j _ => inv_neg
    rw [𝒦                rfl hneg, 𝓁                     , hV]
    have key : ((∏ j ∈ 𝒜            m, ((j : ZMod p) + 1))⁻¹ * ((m : ZMod p) + 1)⁻¹) ^ 3 * (∏ j ∈ 𝒜            (m + 1), -((j : ZMod p) + 1)) ^ 2 * (∏ j ∈ 𝒜            m, ((j : ZMod p) + 1)) = ((m : ZMod p) + 1)⁻¹ := by
      rw [hP]; field_simp
    linear_combination (∑ j ∈ 𝒜            m, ((j : ZMod p) + 1)⁻¹ - 2 * ∑ j ∈ 𝒜            (m + 1), ((j : ZMod p) + 1)⁻¹) * key
  unfold Sm
  rw [finsetSum_coeff, 𝓅                     , 𝒦                rfl (fun m hm => term m (𝒬.1                hm))]
  have z0 : (Bt (fun k => C (v k ^ 3)) (C (-1) + X : (ZMod p)[X]) 0).coeff 2 = 0 := by
    simp only [Bt, Dp, Ap, 𝓙                , 𝓇                , one_pow, one_mul]; rw [coeff_C]; simp
  rw [z0, add_zero]
  have e : ∀ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ * (∑ j ∈ 𝒜            m, ((j : ZMod p) + 1)⁻¹ - 2 * ∑ j ∈ 𝒜            (m + 1), ((j : ZMod p) + 1)⁻¹) =
      -(((m : ZMod p) + 1)⁻¹ * ∑ j ∈ 𝒜            (m + 1), ((j : ZMod p) + 1)⁻¹) - (((m : ZMod p) + 1)⁻¹) ^ 2 := by
    intro m _; rw [𝒥                    ]; ring
  rw [𝒦                rfl e, 𝒶                     , 𝓁                     , hS2]
  have T := tri_sum2 (fun m => ((m : ZMod p) + 1)⁻¹) (p - 1)
  simp only [] at T
  rw [hS, hS2] at T
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := hnz 1 (by omega); norm_num at this; exact this
  have := (mul_eq_zero.1 (show (2 : ZMod p) * _ = 0 by rw [T]; ring)).resolve_left h2
  rw [this]; ring

theorem kill_up (p : ℕ) (hd : p ∣ p ^ 3) (z : ZMod (p ^ 3)) [NeZero (p ^ 3)]
    (h : 𝒯            hd (ZMod p) z = 0) : (p : ZMod (p ^ 3)) ^ 2 * z = 0 := by
  rw [← 𝓎                     z] at h ⊢
  rw [map_natCast, 𝒹                       ] at h
  obtain ⟨m, hm⟩ := h
  rw [hm]
  push_cast
  rw [show (p : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) = (p : ZMod (p ^ 3)) ^ 3 * m by ring,
    OMA.P726L3.pcube p, zero_mul]

theorem cast_inv (p : ℕ) [Fact p.Prime] (hd : p ∣ p ^ 3) (k : ℕ)
    (hu : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    𝒯            hd (ZMod p) ((k : ZMod (p ^ 3))⁻¹) = (k : ZMod p)⁻¹ := by
  have := congrArg (𝒯            hd (ZMod p)) hu
  rw [map_mul, map_one, map_natCast] at this
  exact eq_inv_of_mul_eq_one_right this

theorem h1_full : OMA.P726T2P.H1 := by
  unfold OMA.P726T2P.H1
  intro p hp h7 q B b g1 hg0 hg1 hgr
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hbb : ∀ t, ((∑ k ∈ 𝒜            (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) =
      Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := 𝒲             h0 hdv; omega)
  have hsq : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1 :=
    fun s hs => OMA.SisterS2Lemmas.sq_inv p s hp hs
  have hb0 : b 0 = 1 := by
    show ((∑ k ∈ 𝒜            (0 + 1), ((𝓯          0 k : ℕ) : ℤ) ^ 2 * (((0 + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) = 1
    rw [hbb, OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  have hb1 : b 1 = 3 := by
    show ((∑ k ∈ 𝒜            (1 + 1), ((𝓯          1 k : ℕ) : ℤ) ^ 2 * (((1 + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) = 3
    rw [hbb, OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    norm_num
  have hbr : ∀ n : ℕ, ((n : ZMod (p ^ 3)) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * b (n + 1) + ((n : ZMod (p ^ 3)) + 1) ^ 2 * b n := by
    intro n
    have e := OMA.SisterS2Lemmas.bq_rec p n
    rw [← hbb, ← hbb, ← hbb] at e
    exact e
  have hbp : b (p - 1) = 1 := by
    have e := OMA.P726L3.bpm1 p hp h7
    rw [← hbb] at e
    exact e
  obtain ⟨_, ⟨c0, c1⟩⟩ := phi_eq p h7 hu hsq b g1 hb0 hb1 hbr hg0 hg1 hgr (p - 2) (by omega)
  rw [show p - 2 + 1 = p - 1 by omega] at c0 c1
  have hev := ev_ph p hp.one_lt.le
  rw [ev3, c0, c1] at hev
  have hv : ∀ k, k < p → 𝒯            hd (ZMod p) (uu p k) = ∏ j ∈ 𝒜            k, ((j : ZMod p) + 1)⁻¹ := by
    intro k hk
    unfold uu
    rw [map_prod]
    refine 𝓈                 rfl (fun j hj => ?_)
    rw [𝒬               ] at hj
    rw [cast_inv p hd (j + 1) (hu (j + 1) (by omega) (by omega))]
    push_cast
    rfl
  have hci : ∀ k ∈ 𝒞          1 p, 𝒯            hd (ZMod p) (((k : ℕ) : ZMod (p ^ 3))⁻¹) = ((k : ℕ) : ZMod p)⁻¹ := by
    intro k hk
    rw [𝓊             ] at hk
    exact cast_inv p hd k (hu k (by omega) hk.2)
  have hS : ∑ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ = 0 := by
    have w := OMA.P726L3.w1 p hp h7
    have w' : (p : ZMod (p ^ 3)) ^ (3 - 1) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, sq, mul_assoc, w, mul_zero]
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w'
    rw [map_sum, 𝒦                rfl hci, 𝒾                          ] at z
    rw [← z]
    refine 𝒦                rfl (fun m _ => ?_)
    push_cast; ring_nf
  have hS2 : ∑ m ∈ 𝒜            (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
    have w := OMA.P726L3.w2 p hp h7
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w
    rw [map_sum] at z
    rw [𝒦                rfl (fun k hk => by rw [map_pow, hci k hk])] at z
    rw [𝒾                          ] at z
    rw [← z]
    refine 𝒦                rfl (fun m _ => ?_)
    push_cast; ring_nf
  have key : (Polynomial.map (𝒯            hd (ZMod p)) (ph p (p - 1))).coeff 2 = 0 := by
    rw [← coe_mapRingHom]
    unfold ph
    rw [map_Sm]
    have ex : (mapRingHom (𝒯            hd (ZMod p))) (C ((p - 1 : ℕ) : ZMod (p ^ 3)) + X) = C (-1) + X := by
      simp [𝒳            hp.one_lt.le]
    have ew : (fun k => (mapRingHom (𝒯            hd (ZMod p))) (ww p k)) = fun k => C ((𝒯            hd (ZMod p) (uu p k)) ^ 3) := by
      funext k; simp [ww]
    rw [ex, ew]
    exact modp_c2 p h7 (fun k => 𝒯            hd (ZMod p) (uu p k)) hv hS hS2
  rw [coeff_map] at key
  have hc2 := kill_up p hd _ key
  linear_combination -hev + hbp + hc2

end OMA.P726T1

namespace OMA.P726Zeil

theorem zeil_le (j k : ℕ) :
    ((j : ℚ) + k + 1) * ((j : ℚ) + k + 2) ^ 2 *
      (((j : ℚ) + k + 2) ^ 2 * (((j + k + 2).choose k : ℕ) : ℚ) ^ 2 * (((j + 2 * k + 2).choose k : ℕ) : ℚ) -
        (11 * ((j : ℚ) + k + 1) ^ 2 + 11 * ((j : ℚ) + k + 1) + 3) * (((j + k + 1).choose k : ℕ) : ℚ) ^ 2 * (((j + 2 * k + 1).choose k : ℕ) : ℚ) -
        ((j : ℚ) + k + 1) ^ 2 * (((j + k).choose k : ℕ) : ℚ) ^ 2 * (((j + 2 * k).choose k : ℕ) : ℚ)) =
    (((j + k + 2).choose (k + 1) : ℕ) : ℚ) ^ 2 * (((j + 2 * k + 1).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) ^ 3 *
        (((k : ℚ) + 1) ^ 2 + (6 * ((j : ℚ) + k) + 7) * ((k : ℚ) + 1) - (11 * ((j : ℚ) + k) + 15) * ((j : ℚ) + k + 2)) -
      (((j + k + 2).choose k : ℕ) : ℚ) ^ 2 * (((j + 2 * k).choose k : ℕ) : ℚ) * (k : ℚ) ^ 3 *
        ((k : ℚ) ^ 2 + (6 * ((j : ℚ) + k) + 7) * k - (11 * ((j : ℚ) + k) + 15) * ((j : ℚ) + k + 2)) := by
  have h1 := 𝒷                      (j + k) k
  have h2 := 𝒷                      (j + k + 1) k
  have h3 := 𝓃                        (j + k + 2) k
  have h4 := 𝒷                      (j + 2 * k) k
  have h5 := 𝒷                      (j + 2 * k + 1) k
  have h6 := 𝒻                         (j + 2 * k) k
  rw [show j + k + 1 - k = j + 1 by omega] at h1
  rw [show j + k + 1 + 1 - k = j + 2 by omega, show j + k + 1 + 1 = j + k + 2 by omega] at h2
  rw [show j + k + 2 - k = j + 2 by omega] at h3
  rw [show j + 2 * k + 1 - k = j + k + 1 by omega] at h4
  rw [show j + 2 * k + 1 + 1 - k = j + k + 2 by omega, show j + 2 * k + 1 + 1 = j + 2 * k + 2 by omega] at h5
  have q1 : (((j + k).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 1) = (((j + k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + 1) := by exact_mod_cast h1
  have q2 : (((j + k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 2) = (((j + k + 2).choose k : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h2
  have q3 : (((j + k + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (((j + k + 2).choose k : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h3
  have q4 : (((j + 2 * k).choose k : ℕ) : ℚ) * ((j : ℚ) + 2 * k + 1) = (((j + 2 * k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 1) := by exact_mod_cast h4
  have q5 : (((j + 2 * k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + 2 * k + 2) = (((j + 2 * k + 2).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 2) := by exact_mod_cast h5
  have q6 : ((j : ℚ) + 2 * k + 1) * (((j + 2 * k).choose k : ℕ) : ℚ) = (((j + 2 * k + 1).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast h6
  have pj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have pj2 : (j : ℚ) + 2 ≠ 0 := by positivity
  have pk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have pjk1 : (j : ℚ) + k + 1 ≠ 0 := by positivity
  have pjk2 : (j : ℚ) + k + 2 ≠ 0 := by positivity
  set X := (((j + k).choose k : ℕ) : ℚ)
  set Y := (((j + 2 * k).choose k : ℕ) : ℚ)
  have e1 : (((j + k + 1).choose k : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) := by
    rw [eq_div_iff pj1]; linarith
  have e2 : (((j + k + 2).choose k : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) * ((j : ℚ) + k + 2) / ((j : ℚ) + 2) := by
    rw [eq_div_iff pj2, ← e1]; linarith
  have e3 : (((j + k + 2).choose (k + 1) : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) * ((j : ℚ) + k + 2) / ((j : ℚ) + 2) * ((j : ℚ) + 2) / ((k : ℚ) + 1) := by
    rw [eq_div_iff pk1, ← e2]; linarith
  have e4 : (((j + 2 * k + 1).choose k : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * k + 1) / ((j : ℚ) + k + 1) := by
    rw [eq_div_iff pjk1]; linarith
  have e5 : (((j + 2 * k + 2).choose k : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * k + 1) / ((j : ℚ) + k + 1) * ((j : ℚ) + 2 * k + 2) / ((j : ℚ) + k + 2) := by
    rw [eq_div_iff pjk2, ← e4]; linarith
  have e6 : (((j + 2 * k + 1).choose (k + 1) : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * k + 1) / ((k : ℚ) + 1) := by
    rw [eq_div_iff pk1]; linarith
  rw [e3, e2, e1, e5, e4, e6]
  field_simp
  ring


theorem zeil_q (n k : ℕ) :
    ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 *
      (((n : ℚ) + 2) ^ 2 * (((n + 2).choose k : ℕ) : ℚ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℚ) -
        (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℚ) -
        ((n : ℚ) + 1) ^ 2 * ((n.choose k : ℕ) : ℚ) ^ 2 * (((n + k).choose k : ℕ) : ℚ)) =
    (((n + 2).choose (k + 1) : ℕ) : ℚ) ^ 2 * (((n + (k + 1)).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) ^ 3 * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2)) -
      (((n + 2).choose k : ℕ) : ℚ) ^ 2 * (((n + k).choose k : ℕ) : ℚ) * (k : ℚ) ^ 3 * (((k : ℚ)) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ)) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2)) := by
  by_cases hk : k ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
    have h := zeil_le j k
    rw [show j + k + 2 + k = j + 2 * k + 2 by ring, show j + k + 1 + k = j + 2 * k + 1 by ring,
      show j + k + k = j + 2 * k by ring, show j + k + (k + 1) = j + 2 * k + 1 by ring]
    push_cast at h ⊢
    linear_combination h
  have pn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have pn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have s1 := 𝓃                        (2 * n + 2) (n + 1)
  have s2 := 𝒷                      (2 * n + 2) (n + 1)
  rw [show 2 * n + 2 - (n + 1) = n + 1 by omega] at s1
  rw [show 2 * n + 2 + 1 - (n + 1) = n + 2 by omega] at s2
  have q1 : (((2 * n + 2).choose (n + 2) : ℕ) : ℚ) * ((n : ℚ) + 2) = (((2 * n + 2).choose (n + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
    exact_mod_cast s1
  have q2 : (((2 * n + 2).choose (n + 1) : ℕ) : ℚ) * (2 * (n : ℚ) + 3) = (((2 * n + 3).choose (n + 1) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
    exact_mod_cast s2
  set V := (((2 * n + 2).choose (n + 1) : ℕ) : ℚ) with hV
  have eU : (((2 * n + 2).choose (n + 2) : ℕ) : ℚ) = V * ((n : ℚ) + 1) / ((n : ℚ) + 2) := by
    rw [eq_div_iff pn2]; linear_combination q1
  have eT : (((2 * n + 3).choose (n + 1) : ℕ) : ℚ) = V * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2) := by
    rw [eq_div_iff pn2]; linear_combination -q2
  rcases (show k = n + 1 ∨ k = n + 2 ∨ n + 3 ≤ k by omega) with h | h | h
  · subst h
    have s0 := 𝒻                         (2 * n + 1) n
    have q0 : (2 * (n : ℚ) + 1 + 1) * (((2 * n + 1).choose n : ℕ) : ℚ) = V * ((n : ℚ) + 1) := by
      rw [hV]; exact_mod_cast s0
    have eW : (((2 * n + 1).choose n : ℕ) : ℚ) = V / 2 := by
      rw [eq_div_iff (by norm_num)]
      apply mul_left_cancel₀ pn1
      linear_combination q0
    have c1 : (n + 2).choose (n + 1) = n + 2 := 𝓜                          (n + 1)
    have c2 : (n + 2).choose (n + 1 + 1) = 1 := 𝓍               _
    rw [show n + 2 + (n + 1) = 2 * n + 3 by ring, show n + 1 + (n + 1) = 2 * n + 2 by ring,
      show n + (n + 1 + 1) = 2 * n + 2 by ring, show n + (n + 1) = 2 * n + 1 by ring,
      𝓩                   , 𝓍              , c1, c2, Nat.choose_symm_half,
      show n + 1 + 1 = n + 2 by ring, eU, eT, eW]
    push_cast
    field_simp
    ring
  · subst h
    have s3 := 𝒻                         (2 * n + 3) (n + 1)
    have q3 : (2 * (n : ℚ) + 3 + 1) * (((2 * n + 3).choose (n + 1) : ℕ) : ℚ) = (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      exact_mod_cast s3
    have eR : (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) = (2 * (n : ℚ) + 4) * (V * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) / ((n : ℚ) + 2) := by
      rw [eq_div_iff pn2, ← eT]; linear_combination -q3
    rw [𝒢                        (show n + 1 < n + 2 by omega), 𝒢                        (show n < n + 2 by omega),
      𝒢                        (show n + 2 < n + 2 + 1 by omega), 𝓍              ,
      show n + 2 + (n + 2) = 2 * n + 4 by ring, show n + (n + 2) = 2 * n + 2 by ring, eR, eU]
    push_cast
    field_simp
    ring
  · rw [𝒢                        (show n + 2 < k by omega), 𝒢                        (show n + 1 < k by omega),
      𝒢                        (show n < k by omega), 𝒢                        (show n + 2 < k + 1 by omega)]
    push_cast
    ring

theorem zeil (n k : ℕ) :
    ((n : ℤ) + 1) * ((n : ℤ) + 2) ^ 2 *
      (((n : ℤ) + 2) ^ 2 * (((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℤ) -
        (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ) -
        ((n : ℤ) + 1) ^ 2 * ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) =
    (((n + 2).choose (k + 1) : ℕ) : ℤ) ^ 2 * (((n + (k + 1)).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 3 *
        (((k : ℤ) + 1) ^ 2 + (6 * (n : ℤ) + 7) * ((k : ℤ) + 1) - (11 * (n : ℤ) + 15) * ((n : ℤ) + 2)) -
      (((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) * (k : ℤ) ^ 3 *
        ((k : ℤ) ^ 2 + (6 * (n : ℤ) + 7) * (k : ℤ) - (11 * (n : ℤ) + 15) * ((n : ℤ) + 2)) := by
  have h := zeil_q n k
  exact_mod_cast h

theorem cdiff (n k : ℕ) (hk : k ≤ n) :
    (2 * ∑ m ∈ 𝒜            (n + 1), (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 +
        ∑ m ∈ 𝒜            k, (-1 : ℚ) ^ (n + 1 + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((n - m).factorial : ℕ) : ℚ) / (((n + 1 + m + 1).factorial : ℕ) : ℚ)) -
      (2 * ∑ m ∈ 𝒜            n, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 +
        ∑ m ∈ 𝒜            k, (-1 : ℚ) ^ (n + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((n - m - 1).factorial : ℕ) : ℚ) / (((n + m + 1).factorial : ℕ) : ℚ)) =
    2 * (-1 : ℚ) ^ (n + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((n - k).factorial : ℕ) : ℚ) / (((n : ℚ) + 1) * (((n + 1 + k).factorial : ℕ) : ℚ)) := by
  induction k with
  | zero =>
    rw [𝒥                    ]
    simp only [𝓙                , 𝓫               , add_zero, 𝓛           , Nat.factorial_zero, 𝒰           ]
    rw [show n + 1 = n + 0 + 1 by ring, 𝒪                 ]
    push_cast
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  | succ k ih =>
    have ih' := ih (by omega)
    rw [𝒥                     _ k, 𝒥                     _ k]
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - k - 1, by omega⟩
    have key : (-1 : ℚ) ^ (k + 1 + j + 1 + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k).factorial : ℕ) : ℚ) / (((k + 1 + j + 1 + k + 1).factorial : ℕ) : ℚ) -
        (-1 : ℚ) ^ (k + 1 + j + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k - 1).factorial : ℕ) : ℚ) / (((k + 1 + j + k + 1).factorial : ℕ) : ℚ) =
        2 * (-1 : ℚ) ^ (k + 1 + j + (k + 1)) * (((k + 1).factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - (k + 1)).factorial : ℕ) : ℚ) / (((((k + 1 + j : ℕ)) : ℚ) + 1) * (((k + 1 + j + 1 + (k + 1)).factorial : ℕ) : ℚ)) -
        2 * (-1 : ℚ) ^ (k + 1 + j + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k).factorial : ℕ) : ℚ) / (((((k + 1 + j : ℕ)) : ℚ) + 1) * (((k + 1 + j + 1 + k).factorial : ℕ) : ℚ)) := by
      rw [show k + 1 + j - k - 1 = j by omega, show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega,
        show k + 1 + j + 1 + k + 1 = (2 * k + j + 2) + 1 by ring, show k + 1 + j + 1 + (k + 1) = (2 * k + j + 2) + 1 by ring,
        show k + 1 + j + k + 1 = 2 * k + j + 2 by ring, show k + 1 + j + 1 + k = 2 * k + j + 2 by ring,
        𝒪                  (2 * k + j + 2), 𝒪                  j, 𝒪                  k,
        show k + 1 + j + (k + 1) = (2 * k + j + 1) + 1 by ring, show k + 1 + j + k = 2 * k + j + 1 by ring, pow_succ]
      push_cast
      have a1 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have a2 : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have a3 : (((2 * k + j + 2).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have a4 : (k : ℚ) + 1 + j + 1 ≠ 0 := by positivity
      have a5 : 2 * (k : ℚ) + j + 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    linear_combination ih' + key

theorem hcert (n k : ℕ) (hk : k ≤ n + 2) :
    (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) =
    (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (216 + 228 * ((k : ℚ) + 1) - 32 * ((k : ℚ) + 1) ^ 2 - 52 * ((k : ℚ) + 1) ^ 3 - 8 * ((k : ℚ) + 1) ^ 4 + (n : ℚ) * (636 + 534 * ((k : ℚ) + 1) - 71 * ((k : ℚ) + 1) ^ 2 - 70 * ((k : ℚ) + 1) ^ 3 - 5 * ((k : ℚ) + 1) ^ 4) + (n : ℚ) ^ 2 * (722 + 462 * ((k : ℚ) + 1) - 42 * ((k : ℚ) + 1) ^ 2 - 24 * ((k : ℚ) + 1) ^ 3) + (n : ℚ) ^ 3 * (397 + 174 * ((k : ℚ) + 1) - 6 * ((k : ℚ) + 1) ^ 2) + (n : ℚ) ^ 4 * (106 + 24 * ((k : ℚ) + 1)) + 11 * (n : ℚ) ^ 5)) / (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1 + ((k : ℚ) + 1)) * ((n : ℚ) + 2 + ((k : ℚ) + 1)) * ((n : ℚ) + 3 + ((k : ℚ) + 1))) -
      (((n + 2).choose k : ℕ) : ℚ) * (k : ℚ) * (216 + 228 * ((k : ℚ)) - 32 * ((k : ℚ)) ^ 2 - 52 * ((k : ℚ)) ^ 3 - 8 * ((k : ℚ)) ^ 4 + (n : ℚ) * (636 + 534 * ((k : ℚ)) - 71 * ((k : ℚ)) ^ 2 - 70 * ((k : ℚ)) ^ 3 - 5 * ((k : ℚ)) ^ 4) + (n : ℚ) ^ 2 * (722 + 462 * ((k : ℚ)) - 42 * ((k : ℚ)) ^ 2 - 24 * ((k : ℚ)) ^ 3) + (n : ℚ) ^ 3 * (397 + 174 * ((k : ℚ)) - 6 * ((k : ℚ)) ^ 2) + (n : ℚ) ^ 4 * (106 + 24 * ((k : ℚ))) + 11 * (n : ℚ) ^ 5) / (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1 + ((k : ℚ))) * ((n : ℚ) + 2 + ((k : ℚ))) * ((n : ℚ) + 3 + ((k : ℚ))))) := by
  have d1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have d2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have d3 : (n : ℚ) + 1 + (k : ℚ) ≠ 0 := by positivity
  have d4 : (n : ℚ) + 2 + (k : ℚ) ≠ 0 := by positivity
  have d5 : (n : ℚ) + 3 + (k : ℚ) ≠ 0 := by positivity
  have d6 : (n : ℚ) + 1 + ((k : ℚ) + 1) ≠ 0 := by positivity
  have d7 : (n : ℚ) + 2 + ((k : ℚ) + 1) ≠ 0 := by positivity
  have d8 : (n : ℚ) + 3 + ((k : ℚ) + 1) ≠ 0 := by positivity
  rcases (show k ≤ n ∨ k = n + 1 ∨ k = n + 2 by omega) with h | h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
    have h1 := 𝒷                      (j + k) k
    have h2 := 𝒷                      (j + k + 1) k
    have h3 := 𝓃                        (j + k + 2) k
    rw [show j + k + 1 - k = j + 1 by omega] at h1
    rw [show j + k + 1 + 1 - k = j + 2 by omega, show j + k + 1 + 1 = j + k + 2 by omega] at h2
    rw [show j + k + 2 - k = j + 2 by omega] at h3
    have q1 : (((j + k).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 1) = (((j + k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + 1) := by exact_mod_cast h1
    have q2 : (((j + k + 1).choose k : ℕ) : ℚ) * ((j : ℚ) + k + 2) = (((j + k + 2).choose k : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h2
    have q3 : (((j + k + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (((j + k + 2).choose k : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h3
    have pj1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have pj2 : (j : ℚ) + 2 ≠ 0 := by positivity
    have pk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    set X := (((j + k).choose k : ℕ) : ℚ)
    have e1 : (((j + k + 1).choose k : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) := by
      rw [eq_div_iff pj1]; linarith
    have e2 : (((j + k + 2).choose k : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) * ((j : ℚ) + k + 2) / ((j : ℚ) + 2) := by
      rw [eq_div_iff pj2, ← e1]; linarith
    have e3 : (((j + k + 2).choose (k + 1) : ℕ) : ℚ) = X * ((j : ℚ) + k + 1) / ((j : ℚ) + 1) * ((j : ℚ) + k + 2) / ((j : ℚ) + 2) * ((j : ℚ) + 2) / ((k : ℚ) + 1) := by
      rw [eq_div_iff pk1, ← e2]; linarith
    rw [e3, e2, e1]
    push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    field_simp
    ring
  · subst h
    have c1 : (n + 2).choose (n + 1) = n + 2 := 𝓜                          (n + 1)
    simp only [𝓩                   , 𝓍              , c1]
    push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    field_simp
    ring
  · subst h
    simp only [𝒢                        (show n + 1 < n + 2 by omega), 𝒢                        (show n < n + 2 by omega),
      𝒢                        (show n + 2 < n + 2 + 1 by omega), 𝓍              ]
    push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    field_simp
    ring

theorem stele (n : ℕ) :
    ∑ k ∈ 𝒜            (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) = 0 := by
  set H : ℕ → ℚ := fun i : ℕ => (-1 : ℚ) ^ (n + i) * (((n + 2).choose i : ℕ) : ℚ) * (i : ℚ) * (216 + 228 * ((i : ℚ)) - 32 * ((i : ℚ)) ^ 2 - 52 * ((i : ℚ)) ^ 3 - 8 * ((i : ℚ)) ^ 4 + (n : ℚ) * (636 + 534 * ((i : ℚ)) - 71 * ((i : ℚ)) ^ 2 - 70 * ((i : ℚ)) ^ 3 - 5 * ((i : ℚ)) ^ 4) + (n : ℚ) ^ 2 * (722 + 462 * ((i : ℚ)) - 42 * ((i : ℚ)) ^ 2 - 24 * ((i : ℚ)) ^ 3) + (n : ℚ) ^ 3 * (397 + 174 * ((i : ℚ)) - 6 * ((i : ℚ)) ^ 2) + (n : ℚ) ^ 4 * (106 + 24 * ((i : ℚ))) + 11 * (n : ℚ) ^ 5) / (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1 + ((i : ℚ))) * ((n : ℚ) + 2 + ((i : ℚ))) * ((n : ℚ) + 3 + ((i : ℚ)))) with hHdef
  have hH : ∀ k ∈ 𝒜            (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) = H (k + 1) - H k := by
    intro k hk
    rw [hcert n k (by simp only [𝒬               ] at hk; omega), hHdef]
    push_cast
    rw [show n + (k + 1) = n + k + 1 by ring, pow_succ]
    ring
  rw [𝒦                rfl hH, 𝓘                   , hHdef]
  simp only [𝒢                        (show n + 2 < n + 3 by omega), 𝓀            , mul_zero, zero_mul, zero_div, sub_zero]

theorem brec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * ∑ k ∈ 𝒜            (n + 2 + 1), ((((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℤ)) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ k ∈ 𝒜            (n + 1 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) -
      ((n : ℤ) + 1) ^ 2 * ∑ k ∈ 𝒜            (n + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) = 0 := by
  have e1 : ∑ k ∈ 𝒜            (n + 1 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) = ∑ k ∈ 𝒜            (n + 2 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) := by
    rw [𝒥                     _ (n + 2), 𝒢                        (show n + 1 < n + 2 by omega)]
    simp
  have e0 : ∑ k ∈ 𝒜            (n + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) = ∑ k ∈ 𝒜            (n + 2 + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) := by
    rw [𝒥                     _ (n + 2), 𝒥                     _ (n + 1), 𝒢                        (show n < n + 2 by omega),
      𝒢                        (show n < n + 1 by omega)]
    simp
  set G : ℕ → ℤ := fun i : ℕ => (((n + 2).choose i : ℕ) : ℤ) ^ 2 * (((n + i).choose i : ℕ) : ℤ) * (i : ℤ) ^ 3 * ((i : ℤ) ^ 2 + (6 * (n : ℤ) + 7) * (i : ℤ) - (11 * (n : ℤ) + 15) * ((n : ℤ) + 2)) with hG
  have key : ((n : ℤ) + 1) * ((n : ℤ) + 2) ^ 2 * (((n : ℤ) + 2) ^ 2 * ∑ k ∈ 𝒜            (n + 2 + 1), ((((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℤ)) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ k ∈ 𝒜            (n + 2 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) -
      ((n : ℤ) + 1) ^ 2 * ∑ k ∈ 𝒜            (n + 2 + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ))) = ∑ k ∈ 𝒜            (n + 2 + 1), (G (k + 1) - G k) := by
    rw [𝒩             , 𝒩             , 𝒩             , ← 𝒶                     , ← 𝒶                     , 𝒩             ]
    apply 𝒦                rfl
    intro k _
    rw [hG]
    push_cast
    linear_combination zeil n k
  rw [𝓘                   , hG] at key
  simp only [𝒢                        (show n + 2 < n + 2 + 1 by omega), 𝓀            ] at key
  rw [e1, e0]
  have hne : ((n : ℤ) + 1) * ((n : ℤ) + 2) ^ 2 ≠ 0 := by positivity
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [key]
  ring

theorem acol (i k : ℕ) (hk : k ≤ i) :
    ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((i - k).factorial : ℕ) : ℚ) =
      ((i.choose k : ℕ) : ℚ) * (((i + k).factorial : ℕ) : ℚ) := by
  have h1 := 𝒸                                      hk
  have h2 := 𝒸                                      (show k ≤ i + k by omega)
  rw [show i + k - k = i by omega] at h2
  have q1 : ((i.choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * (((i - k).factorial : ℕ) : ℚ) = ((i.factorial : ℕ) : ℚ) := by
    exact_mod_cast h1
  have q2 : (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * ((i.factorial : ℕ) : ℚ) = (((i + k).factorial : ℕ) : ℚ) := by
    exact_mod_cast h2
  linear_combination (((i.choose k : ℕ) : ℚ) * (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ)) * q1 + ((i.choose k : ℕ) : ℚ) * q2

theorem col2 (n k : ℕ) (q : ℚ) (hk : k ≤ n + 1) :
    (((n + 2).choose (k + 1) : ℕ) : ℚ) ^ 2 * (((n + (k + 1)).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) ^ 3 * q *
      ((-1 : ℚ) ^ (n + 2 + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((n + 2 - k - 1).factorial : ℕ) : ℚ) / (((n + 2 + k + 1).factorial : ℕ) : ℚ)) =
    (-1 : ℚ) ^ (n + k) * (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2) *
      ((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * q / (((n : ℚ) + 2) * ((n : ℚ) + 2 + k) * ((n : ℚ) + 3 + k))) := by
  have h1 := 𝒸                                      (show k + 1 ≤ n + 2 by omega)
  have h2 := 𝒸                                      (show k + 1 ≤ n + (k + 1) by omega)
  rw [show n + (k + 1) - (k + 1) = n by omega] at h2
  have hc : 0 < (n + 2).choose (k + 1) := Nat.choose_pos (by omega)
  have c1 : (((n + 2).choose (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have q1 : (((n + 2).choose (k + 1) : ℕ) : ℚ) * (((k + 1).factorial : ℕ) : ℚ) * (((n + 2 - (k + 1)).factorial : ℕ) : ℚ) = (((n + 2).factorial : ℕ) : ℚ) := by
    exact_mod_cast h1
  have q2 : (((n + (k + 1)).choose (k + 1) : ℕ) : ℚ) * (((k + 1).factorial : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) = (((n + (k + 1)).factorial : ℕ) : ℚ) := by
    exact_mod_cast h2
  have fk : (((k + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have fn : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have eX : (((n + 2 - (k + 1)).factorial : ℕ) : ℚ) = (((n + 2).factorial : ℕ) : ℚ) / ((((n + 2).choose (k + 1) : ℕ) : ℚ) * (((k + 1).factorial : ℕ) : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero c1 fk)]; linear_combination q1
  have eC : (((n + (k + 1)).choose (k + 1) : ℕ) : ℚ) = (((n + (k + 1)).factorial : ℕ) : ℚ) / ((((k + 1).factorial : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero fk fn)]; linear_combination q2
  rw [show n + 2 - k - 1 = n + 2 - (k + 1) by omega, eX, eC,
    show n + 2 + k + 1 = (n + (k + 1)) + 1 + 1 by ring, 𝒪                  (n + (k + 1) + 1), 𝒪                  (n + (k + 1)),
    show n + 2 = n + 1 + 1 by ring, 𝒪                  (n + 1), 𝒪                  n, 𝒪                  k,
    show n + 1 + 1 + k = n + k + 2 by ring, pow_add]
  push_cast
  have fk0 : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have fm : (((n + (k + 1)).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have d1 : (n : ℚ) + 1 + 1 + k ≠ 0 := by positivity
  have d2 : (n : ℚ) + 3 + k ≠ 0 := by positivity
  field_simp
  ring

theorem assembly (n : ℕ) :
    let a : ℕ → ℕ → ℚ := fun i k => ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ)
    let A : ℕ → ℚ := fun i => ∑ m ∈ 𝒜            i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2
    let c : ℕ → ℕ → ℚ := fun i k => 2 * A i + ∑ m ∈ 𝒜            k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)
    let F : ℕ → ℚ := fun i => ∑ k ∈ 𝒜            (i + 1), a i k * c i k
    ((n : ℚ) + 2) ^ 2 * F (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * F (n + 1) - ((n : ℚ) + 1) ^ 2 * F n =
      ∑ k ∈ 𝒜            (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) := by
  intro a A c F
  have ext : ∀ i, i ≤ n + 2 → F i = ∑ k ∈ 𝒜            (n + 3), a i k * c i k := by
    intro i hi
    apply 𝓳                 (fun x hx => by simp only [𝒬               ] at hx ⊢; omega)
    intro k hk hk'
    simp only [𝒬               ] at hk hk'
    simp only [a, 𝒢                        (show i < k by omega), 𝓀            ]
    ring
  set G : ℕ → ℚ := fun i => (((n + 2).choose i : ℕ) : ℚ) ^ 2 * (((n + i).choose i : ℕ) : ℚ) * (i : ℚ) ^ 3 * (((i : ℚ)) ^ 2 + (6 * (n : ℚ) + 7) * ((i : ℚ)) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2)) / (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2) with hG
  have hz : ∀ k, ((n : ℚ) + 2) ^ 2 * a (n + 2) k - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * a (n + 1) k - ((n : ℚ) + 1) ^ 2 * a n k = G (k + 1) - G k := by
    intro k
    have h := zeil_q n k
    have hne : ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 ≠ 0 := by positivity
    simp only [a, hG]
    push_cast
    field_simp
    linear_combination h
  have habel : ∑ k ∈ 𝒜            (n + 3), c (n + 2) k * (G (k + 1) - G k) = -∑ k ∈ 𝒜            (n + 3), G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k) := by
    have t : ∑ k ∈ 𝒜            (n + 3), (c (n + 2) k * (G (k + 1) - G k) + G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k)) = 0 := by
      rw [𝒦                rfl (fun k _ => show c (n + 2) k * (G (k + 1) - G k) + G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k) = c (n + 2) (k + 1) * G (k + 1) - c (n + 2) k * G k by ring)]
      have tt := 𝓘                    (fun k => c (n + 2) k * G k) (n + 3)
      rw [tt]
      simp only [hG, 𝒢                        (show n + 2 < n + 3 by omega), 𝓀            ]
      ring
    rw [𝓆                     ] at t
    linear_combination t
  rw [ext (n + 2) le_rfl, ext (n + 1) (by omega), ext n (by omega), 𝒩             , 𝒩             , 𝒩             ,
    ← 𝒶                     , ← 𝒶                     ]
  have split : ∑ k ∈ 𝒜            (n + 3), (((n : ℚ) + 2) ^ 2 * (a (n + 2) k * c (n + 2) k) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (a (n + 1) k * c (n + 1) k) - ((n : ℚ) + 1) ^ 2 * (a n k * c n k)) =
      ∑ k ∈ 𝒜            (n + 3), c (n + 2) k * (G (k + 1) - G k) + ∑ k ∈ 𝒜            (n + 3), ((11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * a (n + 1) k * (c (n + 2) k - c (n + 1) k) + ((n : ℚ) + 1) ^ 2 * a n k * (c (n + 2) k - c n k)) := by
    rw [← 𝓆                     ]
    apply 𝒦                rfl
    intro k _
    linear_combination c (n + 2) k * hz k
  have hc : ∀ i k, k ≤ i → c (i + 1) k - c i k = 2 * (-1 : ℚ) ^ (i + k) * (((k).factorial : ℕ) : ℚ) ^ 2 * (((i - k).factorial : ℕ) : ℚ) / ((((i : ℕ) : ℚ) + 1) * (((i + 1 + k).factorial : ℕ) : ℚ)) := by
    intro i k hk
    have h := cdiff i k hk
    simp only [c, A, show ∀ m, i + 1 - m - 1 = i - m from fun m => by omega]
    exact h
  rw [split, habel, ← 𝓁                     , ← 𝓆                     ]
  apply 𝒦                rfl
  intro k hk
  simp only [𝒬               ] at hk
  have he2 : c (n + 2) (k + 1) - c (n + 2) k = (-1 : ℚ) ^ (n + 2 + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((n + 2 - k - 1).factorial : ℕ) : ℚ) / (((n + 2 + k + 1).factorial : ℕ) : ℚ) := by
    simp only [c, 𝒥                    ]
    ring
  have hD : (n : ℚ) + 1 ≠ 0 := by positivity
  have hD2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hD3 : (n : ℚ) + 2 + (k : ℚ) ≠ 0 := by positivity
  have hD4 : (n : ℚ) + 3 + (k : ℚ) ≠ 0 := by positivity
  have hD5 : (n : ℚ) + 1 + (k : ℚ) ≠ 0 := by positivity
  have TG : k ≤ n + 1 → G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k) = (-1 : ℚ) ^ (n + k) * ((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2)) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ)))) := by
    intro hk1
    have h := col2 n k (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2)) hk1
    rw [he2, hG]
    dsimp only
    push_cast
    rw [div_mul_eq_mul_div, h]
    field_simp
  have T1 : k ≤ n + 1 → a (n + 1) k * (c (n + 2) k - c (n + 1) k) = 2 * (-1 : ℚ) ^ (n + 1 + k) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) := by
    intro hk1
    have h := acol (n + 1) k hk1
    rw [hc (n + 1) k hk1]
    simp only [a]
    linear_combination (norm := skip) (2 * (-1 : ℚ) ^ (n + 1 + k) / ((((n + 1 : ℕ) : ℚ) + 1) * (((n + 1 + 1 + k).factorial : ℕ) : ℚ))) * h
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by ring, 𝒪                  (n + 1 + k)]
    have hf : (((n + 1 + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have T0b : k ≤ n → a n k * (c (n + 1) k - c n k) = 2 * (-1 : ℚ) ^ (n + k) * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) := by
    intro hk1
    have h := acol n k hk1
    rw [hc n k hk1]
    simp only [a]
    linear_combination (norm := skip) (2 * (-1 : ℚ) ^ (n + k) / ((((n : ℕ) : ℚ) + 1) * (((n + 1 + k).factorial : ℕ) : ℚ))) * h
    rw [show n + 1 + k = (n + k) + 1 by ring, 𝒪                  (n + k)]
    have hf : (((n + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have T0a : k ≤ n → a n k * (c (n + 2) k - c (n + 1) k) = 2 * (-1 : ℚ) ^ (n + 1 + k) * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))) := by
    intro hk1
    have h := acol n k hk1
    rw [hc (n + 1) k (by omega)]
    simp only [a]
    rw [show n + 1 - k = (n - k) + 1 by omega, 𝒪                  (n - k)]
    linear_combination (norm := skip) (2 * (-1 : ℚ) ^ (n + 1 + k) * ((((n - k : ℕ) : ℚ)) + 1) / ((((n + 1 : ℕ) : ℚ) + 1) * (((n + 1 + 1 + k).factorial : ℕ) : ℚ))) * h
    rw [show n + 1 + 1 + k = (n + k) + 1 + 1 by ring, 𝒪                  (n + k + 1), 𝒪                  (n + k)]
    have hf : (((n + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast [𝒳            hk1]
    field_simp
    ring
  rcases (show k ≤ n ∨ k = n + 1 ∨ k = n + 2 by omega) with h | rfl | rfl
  · linear_combination -(TG (by omega)) + (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * T1 (by omega) + ((n : ℚ) + 1) ^ 2 * (T0a h + T0b h)
  · have a0 : a n (n + 1) = 0 := by simp only [a, 𝒢                        (show n < n + 1 by omega)]; ring
    rw [𝒢                        (show n < n + 1 by omega)]
    linear_combination -(TG (by omega)) + (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * T1 (by omega) + ((n : ℚ) + 1) ^ 2 * (c (n + 2) (n + 1) - c n (n + 1)) * a0
  · have a0 : a n (n + 2) = 0 := by simp only [a, 𝒢                        (show n < n + 2 by omega)]; ring
    have a1 : a (n + 1) (n + 2) = 0 := by simp only [a, 𝒢                        (show n + 1 < n + 2 by omega)]; ring
    have g0 : G (n + 2 + 1) = 0 := by simp [hG]
    rw [𝒢                        (show n < n + 2 by omega), 𝒢                        (show n + 1 < n + 2 by omega),
      𝒢                        (show n + 2 < n + 2 + 1 by omega), a0, a1, g0]
    push_cast
    ring

theorem pr1 (i m k : ℕ) (h : m + 1 ≤ k) :
    (∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) + j + 1)) * (((i + m + 1).factorial : ℕ) : ℚ) = (((i + k).factorial : ℕ) : ℚ) := by
  induction k, h using 𝓋                with
  | base => rw [𝓌              , 𝓇                , one_mul, show i + m + 1 = i + (m + 1) by ring]
  | succ k hk ih =>
    rw [𝒿                        hk, show i + (k + 1) = (i + k) + 1 by ring, 𝒪                  (i + k)]
    push_cast
    rw [← ih]
    ring

theorem pr2 (i m k : ℕ) (h : m + 1 ≤ k) (hk : k ≤ i) :
    (∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) - j)) * (((i - k).factorial : ℕ) : ℚ) = (((i - m - 1).factorial : ℕ) : ℚ) := by
  induction k, h using 𝓋                with
  | base => rw [𝓌              , 𝓇                , one_mul, show i - (m + 1) = i - m - 1 by omega]
  | succ k hk0 ih =>
    rw [𝒿                        hk0, ← ih (by omega), show i - k = (i - (k + 1)) + 1 by omega, 𝒪                  (i - (k + 1)),
      show i - (k + 1) + 1 = i - k by omega]
    push_cast [𝒳            (show k ≤ i by omega)]
    ring

theorem pr3 (k N : ℕ) (h : k ≤ N) :
    (∏ t ∈ 𝒞          k N, ((t : ℚ) + 1)) * ((k.factorial : ℕ) : ℚ) = ((N.factorial : ℕ) : ℚ) := by
  induction N, h using 𝓋                with
  | base => rw [𝓌              , 𝓇                , one_mul]
  | succ N hN ih =>
    rw [𝒿                        hN, 𝒪                  N]
    push_cast
    rw [← ih]
    ring

theorem bterm (N i k m : ℕ) (hm : m + 1 ≤ k) (hk : k ≤ i) (hi : i ≤ N) :
    ((N.factorial : ℕ) : ℚ) ^ 2 * ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * ((((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)) =
      ((i.choose k : ℕ) : ℚ) * (∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) + j + 1)) * (∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) - j)) * (∏ t ∈ 𝒞          k N, ((t : ℚ) + 1)) ^ 2 := by
  have hY : (((i + m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_div_assoc', div_eq_iff hY]
  have h1 := pr1 i m k hm
  have h2 := pr2 i m k hm hk
  have h3 := pr3 k N (by omega)
  have ha : ((i.choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * (((i - k).factorial : ℕ) : ℚ) = ((i.factorial : ℕ) : ℚ) := by
    exact_mod_cast 𝒸                                      hk
  have hb0 := 𝒸                                      (show k ≤ i + k by omega)
  rw [show i + k - k = i by omega] at hb0
  have hb : (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * ((i.factorial : ℕ) : ℚ) = (((i + k).factorial : ℕ) : ℚ) := by
    exact_mod_cast hb0
  set R := ∏ t ∈ 𝒞          k N, ((t : ℚ) + 1)
  set P1 := ∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) + j + 1)
  set P2 := ∏ j ∈ 𝒞          (m + 1) k, ((i : ℚ) - j)
  set C := ((i.choose k : ℕ) : ℚ)
  set C' := (((i + k).choose k : ℕ) : ℚ)
  set Fk := ((k.factorial : ℕ) : ℚ)
  set Nf := ((N.factorial : ℕ) : ℚ)
  set X := (((i - m - 1).factorial : ℕ) : ℚ)
  linear_combination (-(R * Fk + Nf) * C ^ 2 * C' * X) * h3 - R ^ 2 * Fk ^ 2 * C ^ 2 * C' * h2 + R ^ 2 * C * C' * Fk * P2 * ha +
    R ^ 2 * C * P2 * hb - R ^ 2 * C * P2 * h1

theorem h2int (n : ℕ) :
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let E : ℕ → ℤ := fun i => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ 𝒞          k (n + 2), ((t : ℤ) + 1)) ^ 2
    ((n : ℤ) + 2) ^ 2 * E (n + 2) - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * E (n + 1) - ((n : ℤ) + 1) ^ 2 * E n =
      2 * (-1) ^ n * (((n + 2).factorial : ℕ) : ℤ) ^ 2 * (B (n + 2) - B n) := by
  intro B E
  apply Int.cast_injective (α := ℚ)
  obtain ⟨Dq, hDq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ 𝒜            (i + 1), (((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ)) * ∑ m ∈ 𝒜            k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨Aq, hAq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ m ∈ 𝒜            i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨Fq, hFq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * (2 * (∑ m ∈ 𝒜            i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2) + ∑ m ∈ 𝒜            k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)) := ⟨_, rfl⟩
  have hasm : ((n : ℚ) + 2) ^ 2 * Fq (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * Fq (n + 1) - ((n : ℚ) + 1) ^ 2 * Fq n = 0 := by
    rw [hFq, ← stele n]
    exact assembly n
  have hF : ∀ i, Fq i = 2 * Aq i * Bq i + Dq i := by
    intro i
    rw [hFq, hAq, hBq, hDq, 𝒩             , ← 𝓆                     ]
    apply 𝒦                rfl
    intro k _
    ring
  have hLB : ((n : ℚ) + 2) ^ 2 * Bq (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * Bq (n + 1) - ((n : ℚ) + 1) ^ 2 * Bq n = 0 := by
    have h := congrArg (𝓱        : ℤ → ℚ) (brec n)
    push_cast at h
    rw [hBq]
    dsimp only
    linear_combination h
  have hA2 : ((n : ℚ) + 2) ^ 2 * (Aq (n + 2) - Aq (n + 1)) = (-1 : ℚ) ^ (n + 1) := by
    rw [hAq]
    simp only [𝒥                     _ (n + 1), add_sub_cancel_left]
    push_cast
    field_simp
    ring
  have hA1 : ((n : ℚ) + 1) ^ 2 * (Aq (n + 1) - Aq n) = (-1 : ℚ) ^ n := by
    rw [hAq]
    simp only [𝒥                     _ n, add_sub_cancel_left]
    field_simp
  have Nf : ∀ i, i ≤ n + 2 → ((E i : ℤ) : ℚ) = ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * Dq i := by
    intro i hi
    rw [hDq]
    simp only [E]
    push_cast
    rw [𝒩             ]
    apply 𝒦                rfl
    intro k hk
    rw [𝒬               ] at hk
    rw [𝒩             , 𝒩             , 𝒩             ]
    apply 𝒦                rfl
    intro m hm
    rw [𝒬               ] at hm
    rw [𝓴                      ]
    have h := bterm (n + 2) i k m (by omega) (by omega) hi
    linear_combination (-((-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2)) * h
  have hB : ∀ i, ((B i : ℤ) : ℚ) = Bq i := by
    intro i
    rw [hBq]
    simp only [B]
    push_cast
    rfl
  push_cast
  rw [Nf (n + 2) le_rfl, Nf (n + 1) (by omega), Nf n (by omega), hB, hB]
  rw [hF, hF, hF] at hasm
  linear_combination ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * hasm - 2 * ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * Bq (n + 2) * hA2 -
    2 * ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * Bq n * hA1 - 2 * ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * Aq (n + 1) * hLB

end OMA.P726Zeil

namespace OMA.P726T2R

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (p : ZMod (p ^ 3)) * g1 (p - 1) = 0

def H2 : Prop :=
  ∀ n : ℕ,
    let B : ℕ → ℤ := fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let E : ℕ → ℤ := fun i => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ 𝒞          k (n + 2), ((t : ℤ) + 1)) ^ 2
    ((n : ℤ) + 2) ^ 2 * E (n + 2) - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * E (n + 1) - ((n : ℤ) + 1) ^ 2 * E n =
      2 * (-1) ^ n * (((n + 2).factorial : ℕ) : ℤ) ^ 2 * (B (n + 2) - B n)

theorem fact_split (m k : ℕ) (h : m + 1 ≤ k) :
    k.factorial = m.factorial * (m + 1) * ∏ j ∈ 𝒞          (m + 1) k, (j + 1) := by
  induction k, h using 𝓋                with
  | base => rw [𝓌              , 𝓇                , 𝒪                 ]; ring
  | succ k hk ih =>
    rw [𝒿                        hk, 𝒪                 , ih]; ring

theorem fact_split2 (k N : ℕ) (h : k ≤ N) :
    N.factorial = k.factorial * ∏ t ∈ 𝒞          k N, (t + 1) := by
  induction N, h using 𝓋                with
  | base => rw [𝓌              , 𝓇                , mul_one]
  | succ N hN ih =>
    rw [𝒿                        hN, 𝒪                 , ih]; ring

theorem tri_sum2 {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ 𝒜            n, a k * ∑ j ∈ 𝒜            (k + 1), a j =
      (∑ k ∈ 𝒜            n, a k) ^ 2 + ∑ k ∈ 𝒜            n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝒥                     (fun k => a k * ∑ j ∈ 𝒜            (k + 1), a j), 𝒥                     a n,
      𝒥                     (fun k => a k ^ 2) n]
    linear_combination ih

section
variable (p : ℕ) [Fact p.Prime]

theorem nz (j : ℕ) (h0 : 0 < j) (h1 : j < p) : (j : ZMod p) ≠ 0 := by
  intro h
  rw [𝒹                       ] at h
  have := 𝒲             h0 h
  omega

theorem chs (k : ℕ) (hk : k < p) : (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := 𝓃                        (p - 1) k
    have e2 : ((((p - 1).choose (k + 1) * (k + 1) : ℕ)) : ZMod p) = (((p - 1).choose k * (p - 1 - k) : ℕ) : ZMod p) := by
      rw [e]
    push_cast [𝒳            (show k ≤ p - 1 by omega), 𝒳            (show 1 ≤ p by omega)] at e2
    rw [ih (by omega), 𝒴                ] at e2
    have h := nz p (k + 1) (by omega) hk
    push_cast at h
    apply mul_right_cancel₀ h
    linear_combination e2

theorem prodm (m k : ℕ) (hmk : m + 1 ≤ k) (hk : k < p) :
    (-1 : ZMod p) ^ k * (∏ j ∈ 𝒞          (m + 1) k, (((-1 : ZMod p) + j + 1) * ((-1 : ZMod p) - j))) *
      (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2 = (-1) ^ (m + 1) * ((m : ZMod p) + 1) * (k : ZMod p)⁻¹ := by
  induction k, hmk using 𝓋                with
  | base =>
    have h := nz p (m + 1) (by omega) hk
    push_cast at h
    simp only [𝓌              , 𝓇                ]
    push_cast
    linear_combination (-(-1 : ZMod p) ^ (m + 1)) * mul_inv_cancel₀ h
  | succ k hk0 ih =>
    rw [𝒿                        hk0, 𝒿                        hk0]
    have hkk := mul_inv_cancel₀ (nz p k (by omega) (by omega))
    have hk1 := nz p (k + 1) (by omega) hk
    push_cast at hk1 ⊢
    have hkk1 := mul_inv_cancel₀ hk1
    have I := ih (by omega)
    linear_combination ((k : ZMod p) * ((k : ZMod p) + 1) * (((k : ZMod p) + 1)⁻¹) ^ 2) * I +
      (-1) ^ (m + 1) * ((m : ZMod p) + 1) * ((k : ZMod p) + 1) * (((k : ZMod p) + 1)⁻¹) ^ 2 * hkk +
      (-1) ^ (m + 1) * ((m : ZMod p) + 1) * ((k : ZMod p) + 1)⁻¹ * hkk1

theorem altsum (h7 : 7 ≤ p) : ∑ m ∈ 𝒜            (p - 1), (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ho2 : Odd (p - 2) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r - 1, by omega⟩
  have hr := 𝓒                        (fun m => (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2) (p - 1)
  have hflip : ∀ j ∈ 𝒜            (p - 1), (-1 : ZMod p) ^ (p - 1 - 1 - j) * ((((p - 1 - 1 - j : ℕ) : ZMod p) + 1)⁻¹) ^ 2 =
      -((-1 : ZMod p) ^ j * (((j : ZMod p) + 1)⁻¹) ^ 2) := by
    intro j hj
    rw [𝒬               ] at hj
    have e1 : (((p - 1 - 1 - j : ℕ) : ZMod p) + 1) = -((j : ZMod p) + 1) := by
      rw [show p - 1 - 1 - j = p - (j + 2) by omega, 𝒳            (by omega), 𝒴                ]
      push_cast; ring
    have e2 : (-1 : ZMod p) ^ (p - 1 - 1 - j) * (-1) ^ j = -1 := by
      rw [← pow_add, show p - 1 - 1 - j + j = p - 2 by omega, ho2.neg_one_pow]
    have e3 : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e1, inv_neg, neg_sq]
    linear_combination ((((j : ZMod p) + 1)⁻¹) ^ 2 * (-1) ^ j) * e2 - ((-1 : ZMod p) ^ (p - 1 - 1 - j) * (((j : ZMod p) + 1)⁻¹) ^ 2) * e3
  rw [𝒦                rfl hflip, 𝓁                     ] at hr
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := nz p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have : (2 : ZMod p) * ∑ m ∈ 𝒜            (p - 1), (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
    linear_combination -hr
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact h


theorem scaleD (N i : ℕ) (hi : i ≤ N) (hN : N < p) :
    ((N.factorial : ℕ) : ZMod p) ^ 2 * (∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2) = (((∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ 𝒞          k N, ((t : ℤ) + 1)) ^ 2 : ℤ)) : ZMod p) := by
  push_cast
  rw [𝒩             ]
  refine 𝒦                rfl (fun k hk => ?_)
  rw [𝒬               ] at hk
  rw [mul_left_comm]
  congr 1
  rw [𝒩             ]
  refine 𝒦                rfl (fun m hm => ?_)
  rw [𝒬               ] at hm
  have f1 : ((N.factorial : ℕ) : ZMod p) = ((m.factorial : ℕ) : ZMod p) * ((m : ZMod p) + 1) *
      (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)) * ∏ t ∈ 𝒞          k N, ((t : ZMod p) + 1) := by
    rw [fact_split2 k N (by omega), fact_split m k (by omega)]
    push_cast; ring
  have u1 : ((m : ZMod p) + 1) * ((m : ZMod p) + 1)⁻¹ = 1 := by
    have := nz p (m + 1) (by omega) (by omega)
    push_cast at this
    exact mul_inv_cancel₀ this
  have u2 : (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1))⁻¹ = 1 := by
    refine mul_inv_cancel₀ (𝓠.2                       (fun j hj => ?_))
    rw [𝓊             ] at hj
    have := nz p (j + 1) (by omega) (by omega)
    push_cast at this
    exact this
  rw [f1, 𝓢                      ]
  linear_combination (-1 : ZMod p) ^ (i + m) * ((m.factorial : ℕ) : ZMod p) ^ 2 *
      (∏ j ∈ 𝒞          (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) *
      (∏ t ∈ 𝒞          k N, ((t : ZMod p) + 1)) ^ 2 *
      ((((m : ZMod p) + 1) * ((m : ZMod p) + 1)⁻¹ + 1) *
        ((∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1))⁻¹) ^ 2 * u1 +
        ((∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1))⁻¹ + 1) * u2)

theorem dz (n : ℕ) (hn : n + 2 ≤ p - 1) (Dz bz : ℕ → ZMod p) (Ei Bi : ℕ → ℤ)
    (hb : ∀ t, bz t = ((Bi t : ℤ) : ZMod p))
    (hs : ∀ i, i ≤ n + 2 → ((((n + 2).factorial : ℕ) : ZMod p)) ^ 2 * Dz i = ((Ei i : ℤ) : ZMod p))
    (hE : ((n : ℤ) + 2) ^ 2 * Ei (n + 2) - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * Ei (n + 1) - ((n : ℤ) + 1) ^ 2 * Ei n =
      2 * (-1) ^ n * (((n + 2).factorial : ℕ) : ℤ) ^ 2 * (Bi (n + 2) - Bi n)) :
    ((n : ZMod p) + 2) ^ 2 * Dz (n + 2) - (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * Dz (n + 1) - ((n : ZMod p) + 1) ^ 2 * Dz n =
        2 * (-1) ^ n * (bz (n + 2) - bz n) := by
  have hu : ((((n + 2).factorial : ℕ) : ZMod p)) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    rw [Ne, 𝒹                       , (Fact.out : p.Prime).dvd_factorial]
    omega
  apply mul_left_cancel₀ hu
  have e := congrArg (𝓱        : ℤ → ZMod p) hE
  push_cast at e
  rw [hb, hb]
  linear_combination e + ((n : ZMod p) + 2) ^ 2 * hs (n + 2) le_rfl -
    (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * hs (n + 1) (by omega) -
    ((n : ZMod p) + 1) ^ 2 * hs n (by omega)

theorem Dpm1 (h7 : 7 ≤ p) (D : ℕ → ZMod p) (hD : ∀ n, D n = ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
    (hS : ∑ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ = 0)
    (hS2 : ∑ m ∈ 𝒜            (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0) : D (p - 1) = 0 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hev : Even (p - 1) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hN : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [𝒳            (by omega), 𝒴                ]; simp
  have term : ∀ k ∈ 𝒜            (p - 1 + 1), (((p - 1).choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (p - 1 + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, ((((p - 1 : ℕ) : ZMod p) + j + 1) * (((p - 1 : ℕ) : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2 =
      ∑ m ∈ 𝒜            k, -(((m : ZMod p) + 1)⁻¹ * (k : ZMod p)⁻¹) := by
    intro k hk
    rw [𝒬               ] at hk
    rw [chs p k (by omega), 𝒩             ]
    refine 𝒦                rfl (fun m hm => ?_)
    rw [𝒬               ] at hm
    have P := prodm p m k (by omega) (by omega)
    have hm1 := mul_inv_cancel₀ (show ((m : ZMod p) + 1) ≠ 0 by
      have := nz p (m + 1) (by omega) (by omega); push_cast at this; exact this)
    have s1 : (-1 : ZMod p) ^ (p - 1 + m) = (-1) ^ m := by rw [pow_add, hev.neg_one_pow, one_mul]
    have s2 : (-1 : ZMod p) ^ m * (-1) ^ (m + 1) = -1 := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
    rw [hN, s1]
    linear_combination (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 * P +
      (((m : ZMod p) + 1)⁻¹) ^ 2 * ((m : ZMod p) + 1) * (k : ZMod p)⁻¹ * s2 -
      ((m : ZMod p) + 1)⁻¹ * (k : ZMod p)⁻¹ * hm1
  rw [hD, 𝒦                rfl term, 𝓅                     , 𝓙                , 𝓫               , add_zero]
  have T := tri_sum2 (fun j => ((j : ZMod p) + 1)⁻¹) (p - 1)
  simp only at T
  rw [hS, hS2] at T
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := nz p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have T2 : ∑ k ∈ 𝒜            (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ZMod p) + 1)⁻¹ = 0 := by
    have : (2 : ZMod p) * ∑ k ∈ 𝒜            (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ZMod p) + 1)⁻¹ = 0 := by
      rw [T]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  have E : ∑ k ∈ 𝒜            (p - 1), ∑ m ∈ 𝒜            (k + 1), -(((m : ZMod p) + 1)⁻¹ * (((k + 1 : ℕ) : ZMod p))⁻¹) =
      -(∑ k ∈ 𝒜            (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ 𝒜            (k + 1), ((j : ZMod p) + 1)⁻¹) := by
    rw [← 𝓁                     ]
    refine 𝒦                rfl (fun k _ => ?_)
    rw [𝒩             , ← 𝓁                     ]
    refine 𝒦                rfl (fun m _ => ?_)
    push_cast; ring
  rw [E, T2, neg_zero]

theorem a_impD (h7 : 7 ≤ p) (b D : ℕ → ZMod p) (_hb0 : b 0 = 1) (hb1 : b 1 = 3)
    (hbr : ∀ n : ℕ, ((n : ZMod p) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * b (n + 1) + ((n : ZMod p) + 1) ^ 2 * b n)
    (hD : ∀ n, D n = ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
    (hDr : ∀ n : ℕ, n + 2 ≤ p - 1 →
      ((n : ZMod p) + 2) ^ 2 * D (n + 2) - (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * D (n + 1) - ((n : ZMod p) + 1) ^ 2 * D n =
        2 * (-1) ^ n * (b (n + 2) - b n))
    (hS : ∑ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ = 0)
    (hS2 : ∑ m ∈ 𝒜            (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0)
    (Y : ℕ → ZMod p) (hY0 : Y 0 = 0) (hY1 : Y 1 = 1)
    (hYr : ∀ n : ℕ, n + 2 ≤ p - 1 → ((n : ZMod p) + 2) ^ 2 * Y (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * Y (n + 1) + ((n : ZMod p) + 1) ^ 2 * Y n) :
    Y (p - 1) = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ZMod p, ∀ n, A n = ∑ m ∈ 𝒜            n, (-1) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 := ⟨_, fun n => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p, ∀ n, F n = 2 * b n * A n + D n := ⟨_, fun n => rfl⟩
  have F0 : F 0 = 0 := by rw [hF, hA, hD]; simp
  have F1 : F 1 = 5 := by
    rw [hF, hA, hD, hb1]
    simp [𝒥                    ]
    norm_num
  have Frec : ∀ n, n + 2 ≤ p - 1 → ((n : ZMod p) + 2) ^ 2 * F (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * F (n + 1) + ((n : ZMod p) + 1) ^ 2 * F n := by
    intro n hn
    have a2 : A (n + 2) = A (n + 1) + (-1) ^ (n + 1) * (((n : ZMod p) + 2)⁻¹) ^ 2 := by
      rw [hA, hA, 𝒥                    ]; push_cast; ring_nf
    have a1 : A (n + 1) = A n + (-1) ^ n * (((n : ZMod p) + 1)⁻¹) ^ 2 := by
      rw [hA, hA, 𝒥                    ]
    have u2 : ((n : ZMod p) + 2) * ((n : ZMod p) + 2)⁻¹ = 1 := by
      have := nz p (n + 2) (by omega) (by omega); push_cast at this; exact mul_inv_cancel₀ this
    have u1 : ((n : ZMod p) + 1) * ((n : ZMod p) + 1)⁻¹ = 1 := by
      have := nz p (n + 1) (by omega) (by omega); push_cast at this; exact mul_inv_cancel₀ this
    rw [hF, hF, hF, a2, a1]
    linear_combination hDr n hn + (2 * (A n + (-1) ^ n * (((n : ZMod p) + 1)⁻¹) ^ 2)) * hbr n +
      (2 * (-1) ^ (n + 1) * b (n + 2) * (((n : ZMod p) + 2) * ((n : ZMod p) + 2)⁻¹ + 1)) * u2 +
      (2 * (-1) ^ n * b n * (((n : ZMod p) + 1) * ((n : ZMod p) + 1)⁻¹ + 1)) * u1
  have ind : ∀ n, n + 1 ≤ p - 1 → F n = 5 * Y n ∧ F (n + 1) = 5 * Y (n + 1) := by
    intro n
    induction n with
    | zero => intro _; rw [F0, F1, hY0, hY1]; constructor <;> ring
    | succ n ih =>
      intro h
      obtain ⟨i0, i1⟩ := ih (by omega)
      refine ⟨i1, ?_⟩
      have hz : ((n : ZMod p) + 2) ^ 2 ≠ 0 := by
        have := nz p (n + 2) (by omega) (by omega)
        push_cast at this
        exact pow_ne_zero 2 this
      apply mul_left_cancel₀ hz
      rw [Frec n (by omega), i0, i1]
      linear_combination (-5 : ZMod p) * hYr n (by omega)
  have e := (ind (p - 2) (by omega)).2
  rw [show p - 2 + 1 = p - 1 by omega, hF, Dpm1 p h7 D hD hS hS2, hA, altsum p h7] at e
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := nz p 5 (by norm_num) (by omega)
    exact_mod_cast this
  have e' : (5 : ZMod p) * Y (p - 1) = 0 := by linear_combination -e
  rcases mul_eq_zero.1 e' with h | h
  · exact absurd h h5
  · exact h

end

theorem kill_up (p : ℕ) (hd : p ∣ p ^ 3) (z : ZMod (p ^ 3)) [NeZero (p ^ 3)]
    (h : 𝒯            hd (ZMod p) z = 0) : (p : ZMod (p ^ 3)) ^ 2 * z = 0 := by
  rw [← 𝓎                     z] at h ⊢
  rw [map_natCast, 𝒹                       ] at h
  obtain ⟨m, hm⟩ := h
  rw [hm]
  push_cast
  rw [show (p : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) = (p : ZMod (p ^ 3)) ^ 3 * m by ring,
    OMA.P726L3.pcube p, zero_mul]

theorem cast_inv (p : ℕ) [Fact p.Prime] (hd : p ∣ p ^ 3) (k : ℕ)
    (hu : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    𝒯            hd (ZMod p) ((k : ZMod (p ^ 3))⁻¹) = (k : ZMod p)⁻¹ := by
  have := congrArg (𝒯            hd (ZMod p)) hu
  rw [map_mul, map_one, map_natCast] at this
  exact eq_inv_of_mul_eq_one_right this

theorem main : H1 → H2 → OMA.P726T2P.H2 := by
  intro hH1 hH2
  unfold H1 at hH1
  unfold OMA.P726T2P.H2
  intro p hp h7
  dsimp only
  intro g1 g2 hg10 hg11 hg20 hg21 hg1r hg2r
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := OMA.P726L3.bpm1 p hp h7
  have hbb : ∀ t, ((∑ k ∈ 𝒜            (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hb0 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 0 = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  have hb1' : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    norm_num
  have e1 : ∀ s, g1 s = Classical.choose OMA.SisterS2Lemmas.G1_ex p s ∧ g1 (s + 1) = Classical.choose OMA.SisterS2Lemmas.G1_ex p (s + 1) := by
    intro s
    induction s with
    | zero => exact ⟨by rw [hg10, OMA.SisterS2Lemmas.G1_z], by rw [show (0 : ℕ) + 1 = 1 from rfl, hg11, OMA.SisterS2Lemmas.G1_o]⟩
    | succ s ih =>
      refine ⟨ih.2, ?_⟩
      rw [show s + 1 + 1 = s + 2 from rfl, hg1r s, OMA.SisterS2Lemmas.G1_ss, ih.1, ih.2]
      simp only [hbb]
  have e2 : ∀ s, g2 s = Classical.choose OMA.SisterS2Lemmas.G2_ex p s ∧ g2 (s + 1) = Classical.choose OMA.SisterS2Lemmas.G2_ex p (s + 1) := by
    intro s
    induction s with
    | zero => exact ⟨by rw [hg20, OMA.SisterS2Lemmas.G2_z], by rw [show (0 : ℕ) + 1 = 1 from rfl, hg21, OMA.SisterS2Lemmas.G2_o]⟩
    | succ s ih =>
      refine ⟨ih.2, ?_⟩
      rw [show s + 1 + 1 = s + 2 from rfl, hg2r s, OMA.SisterS2Lemmas.G2_ss, ih.1, ih.2, (e1 s).1, (e1 s).2, (e1 (s + 2)).1]
      simp only [hbb]
  have hA1 : (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p (p - 1) = 0 := by
    rw [← (e1 (p - 1)).1]
    exact hH1 p hp h7 g1 hg10 hg11 hg1r
  set φ : ZMod (p ^ 3) →+* ZMod p := 𝒯            hd (ZMod p) with hφ
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := 𝒲             h0 hdv; omega)
  have hci : ∀ k ∈ 𝒞          1 p, 𝒯            hd (ZMod p) (((k : ℕ) : ZMod (p ^ 3))⁻¹) = ((k : ℕ) : ZMod p)⁻¹ := by
    intro k hk
    rw [𝓊             ] at hk
    exact cast_inv p hd k (hu k (by omega) hk.2)
  have hS : ∑ m ∈ 𝒜            (p - 1), ((m : ZMod p) + 1)⁻¹ = 0 := by
    have w := OMA.P726L3.w1 p hp h7
    have w' : (p : ZMod (p ^ 3)) ^ (3 - 1) * ∑ k ∈ 𝒞          1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, sq, mul_assoc, w, mul_zero]
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w'
    rw [map_sum, 𝒦                rfl hci, 𝒾                          ] at z
    rw [← z]
    refine 𝒦                rfl (fun m _ => ?_)
    push_cast; ring_nf
  have hS2 : ∑ m ∈ 𝒜            (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
    have w := OMA.P726L3.w2 p hp h7
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w
    rw [map_sum] at z
    rw [𝒦                rfl (fun k hk => by rw [map_pow, hci k hk])] at z
    rw [𝒾                          ] at z
    rw [← z]
    refine 𝒦                rfl (fun m _ => ?_)
    push_cast; ring_nf
  have hbφ : ∀ t, φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p t) = (((∑ k ∈ 𝒜            (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ)) : ZMod p) := by
    intro t
    rw [← hbb, map_intCast]
  have hbrF : ∀ n : ℕ, ((n : ZMod p) + 2) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 2)) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) + ((n : ZMod p) + 1) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p n) := by
    intro n
    have e := congrArg φ (OMA.SisterS2Lemmas.bq_rec p n)
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
    exact e
  have hYrF : ∀ s, s + 2 ≤ p - 1 → ((s : ZMod p) + 2) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (s + 2)) =
      (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (s + 1)) + ((s : ZMod p) + 1) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p s) := by
    intro s hs
    have e := congrArg φ (OMA.SisterS2Lemmas.Y_rec p s hp (by omega))
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
    exact e
  have hY : φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1)) = 0 := by
    refine a_impD p h7 (fun n => φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p n)) (fun n => ∑ k ∈ 𝒜            (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
      (by simp only [hb0, map_one]) (by simp only [hb1', map_ofNat]) hbrF (fun n => rfl) ?_ hS hS2
      (fun n => φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p n)) (by simp [OMA.SisterS2Lemmas.Y_z]) (by simp [OMA.SisterS2Lemmas.Y_o]) hYrF
    intro n hn
    have hE := hH2 n
    dsimp only at hE
    exact dz p n hn (fun i => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ZMod p) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) * (∏ j ∈ 𝒞          (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2) (fun t => φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p t))
      (fun i => ∑ k ∈ 𝒜            (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ 𝒜            k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ 𝒞          (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ 𝒞          k (n + 2), ((t : ℤ) + 1)) ^ 2) (fun t => ∑ k ∈ 𝒜            (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ)) hbφ
      (fun i hi => scaleD p (n + 2) i hi (by omega)) hE
  have hα := kill_up p hd _ hY
  have hR := OMA.P726L3.refl3 p hp h7 hb1 (p - 1) (by omega)
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  rw [show p - 1 - (p - 1) = 0 by omega, hb0, show p - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at hR
  rw [show p - 1 = 2 * m by omega] at hb1 hA1 hα ⊢
  rw [(e2 (2 * m)).1]
  linear_combination hR - hb1 + hA1 + 3 * hα

end OMA.P726T2R

theorem OMA.P726E.T_proof : OMA.P726L3.H2 :=
  OMA.P726T2P.main OMA.P726T1.h1_full (OMA.P726T2R.main OMA.P726T1.h1_full (fun n => OMA.P726Zeil.h2int n))


/-!
726e (9 Dec 2026): step oeis-a362726 ...H2.R1.H1.R1.H1 (E: 10 U_2 + H_2 = 0 mod p^3)

E is proved here from two inputs:
* T, the sister hypothesis H2 of the same reduction (proved in P726T.lean), and
* L1+, the congruence 2 (c(p) - 1) = p^2 H_2 mod p^5 (proved further down in this file).

Route: the exact Green identity of the residue step (finite_identity, credit: yizhizhangxiu PR 228159,
jiyongparkphysics PR 196794, copied here through 726c's Core file) read in ZMod p^7. To first order in
t = p^2 the mirror sequence is b - 5 p^2 Y with Y the second Apery solution (Y 0 = 0, Y 1 = 1), because
the adjoint defect is t^2. T is exactly the statement that the Y-part of the sum vanishes mod p.
-/


open Finset

namespace A726Res

def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k)^2 * (n + k).choose k

theorem apery_match (n : ℕ) :
    (aperyZetaTwo n : ℤ) = Classical.choose OMA.SisterRank1.bb_ex n := by
  simp only [aperyZetaTwo, OMA.SisterRank1.bb_def, 𝓗           , 𝒽           , 𝓏           ]

end A726Res

open A726Res

/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [𝒱           ,𝒰           ,𝓀            , sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [𝒱           ,𝒰           ,𝓀            ,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [𝓀            ,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      𝓀            ,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [𝒱           ,𝒰           ] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,𝒱           ,𝒰           ]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,𝒱           ,𝒰           ]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← 𝒰            (R:=R),← 𝒱           ,← 𝒱           ,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

end A362728.Deform

end

/- finitefield.MidRec -/
section


open Finset

namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec

private def FilePrivate_finitefield_MidRec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem FilePrivate_finitefield_MidRec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,𝒢                        h]

private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (𝒷                      n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (𝒷                      (n+k) k)
    rw [𝒽           ,𝒽           ,𝒳            h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (𝒻                         n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (𝒻                         (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (𝒷                      (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def FilePrivate_finitefield_MidRec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [𝒱           , 𝒰           ,𝒽           ,𝓑             ,𝒴                ] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

end A362728.MidRec

end


/- heighttwo.structural.Terminating -/
section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [𝒵                 ,𝒱           ,𝒰           ]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [𝒵                 ,𝒱           ,𝒰           ] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, 𝒵                 ,𝒱           ,𝒰           ,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,𝓨                  (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [𝒳            (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [𝒳            (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, 𝒱           ,𝒰           ,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,𝒱           ,𝒰           ] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,𝒵                 ,𝒱           ,𝒰           ,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [𝓀            ,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [𝒰           ,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [𝒳            (by omega : 1 ≤ N),𝒰           ]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,𝒰           ,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [𝓀            ,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using 𝓖                       with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [𝒵                 ,𝒱           ,𝒰           ] at hrec hb
      rw [show j+2=j+1+1 by omega,𝒱           ,𝒱           ,𝒰           ] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [𝒵                 ]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating

end

open Finset

namespace A726Res

open OMA.S_oeis_a362726

/-- The contiguous relation 5 c(n+1) = b(n+1) + 2 b(n), read in any ZMod q. -/
theorem five_coeff (q n : ℕ) :
    5 * (A208675 (n + 1) : ZMod q) =
      (aperyZetaTwo (n + 1) : ZMod q) + 2 * (aperyZetaTwo n : ZMod q) := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (OMA.SisterRank1.five_c n)
  rw [← apery_match, ← apery_match, OMA.SisterRank1.cc_def] at h
  simp only [𝓮           , Int.cast_add, Int.cast_ofNat, 𝓔               ] at h
  exact h

theorem choose_wrap (p n k : ℕ) (hp : p.Prime)
    (hn : n < p) (hk : k < p) (hwrap : p ≤ n + k) :
    ((n + k).choose k : ZMod p) = 0 := by
  rw [𝒹                       ]
  have h := Nat.Prime.dvd_choose_add hp hk hn (by omega)
  rwa [add_comm k n] at h

theorem bend0 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 1) : ZMod p) = 1 := by
  unfold aperyZetaTwo
  rw [𝓗           , sum_range_succ']
  rw [sum_eq_zero, zero_add]
  · simp
  · intro k hk
    have hk' := mem_range.mp hk
    rw [𝒽           , choose_wrap p (p - 1) (k + 1) hp (by omega) (by omega) (by omega), mul_zero]

theorem bend1 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 2) : ZMod p) = -3 := by
  unfold aperyZetaTwo
  rw [𝓗           , show p - 2 + 1 = (p - 3) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
  rw [sum_eq_zero, zero_add]
  · have h2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [𝒳            (by omega : 2 ≤ p), 𝒴                ]; ring
    have h1 : ((p - 2 + 1 : ℕ) : ZMod p) = -1 := by
      rw [show p - 2 + 1 = p - 1 by omega, 𝒳            (by omega : 1 ≤ p), 𝒴                ]; ring
    simp only [𝓧                    , 𝓪                   , zero_add, Nat.add_zero, 𝒽           ,
      𝓏           , 𝒰           , one_pow, mul_one]
    rw [h1, h2]
    ring
  · intro k hk
    have hk' := mem_range.mp hk
    rw [𝒽           , choose_wrap p (p - 2) (k + 1 + 1) hp (by omega) (by omega) (by omega), mul_zero]

theorem b_rec (p n : ℕ) :
    ((n : ZMod p) + 2) ^ 2 * (aperyZetaTwo (n + 2) : ZMod p) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * (aperyZetaTwo (n + 1) : ZMod p) +
        ((n : ZMod p) + 1) ^ 2 * (aperyZetaTwo n : ZMod p) := by
  have h := congrArg (fun t : ℕ => (t : ZMod p)) (A362728.MidRec.apery_recurrence n)
  push_cast at h
  linear_combination h

/-- Reversal of the Apery numbers modulo a prime: b(p-1-n) = (-1)^n b(n). -/
theorem apery_reflect (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (n : ℕ) (hn : n < p) :
    (aperyZetaTwo (p - 1 - n) : ZMod p) = (-1 : ZMod p) ^ n * (aperyZetaTwo n : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction n using 𝓖                       with
  | h n ih =>
    rcases n with _ | (_ | k)
    · rw [𝓛           , bend0 p hp hp7]; simp [aperyZetaTwo]
    · rw [show p - 1 - 1 = p - 2 by omega, bend1 p hp hp7]
      simp [aperyZetaTwo, sum_range_succ] <;> norm_num
    · have hk := ih k (by omega) (by omega)
      have hks := ih (k + 1) (by omega) (by omega)
      let m := p - 3 - k
      have hm : m + (k + 3) = p := by dsimp [m]; omega
      have hmcast : (m : ZMod p) = -((k : ZMod p) + 3) := by
        have h := congrArg (fun n : ℕ => (n : ZMod p)) hm
        push_cast at h
        rw [𝒴                ] at h
        linear_combination h
      have h0 := b_rec p m
      have h1 := b_rec p k
      rw [hmcast, show m + 2 = p - 1 - k by dsimp [m]; omega,
        show m + 1 = p - 1 - (k + 1) by dsimp [m]; omega, hk, hks] at h0
      have hsign : ((-1 : ZMod p) ^ k) * ((k : ZMod p) + 1) ^ 2 * (aperyZetaTwo k : ZMod p) -
          (-1 : ZMod p) ^ k *
            (11 * ((k : ZMod p) + 1) ^ 2 + 11 * ((k : ZMod p) + 1) + 3) *
            (-(aperyZetaTwo (k + 1) : ZMod p)) =
          ((k : ZMod p) + 2) ^ 2 * (aperyZetaTwo m : ZMod p) := by
        rw [pow_succ] at h0
        linear_combination h0
      have hne : ((k : ZMod p) + 2) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        intro h
        have hd := (𝒹                        (k + 2) p).mp (by push_cast; exact h)
        exact 𝓥                        (by omega) (by omega) hd
      apply mul_left_cancel₀ hne
      rw [show p - 1 - (k + 2) = m by dsimp [m]; omega, ← hsign, pow_add]
      norm_num
      linear_combination -((-1 : ZMod p) ^ k) * h1

end A726Res


namespace OMA.P726E

open Finset A726Res A362728.HeightTwo.Terminating OMA.S_oeis_a362726

/-- Green identity in a ring where N^7 = 0: the mirror is b - 5 N^2 Y to first order. -/
theorem green_seven {R : Type*} [CommRing R] (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d Y : ℕ → R)
    (hu0 : u 0 = 1) (hnil : (N:R)^7 = 0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2) = u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k = 1)
    (hY0 : Y 0 = 0) (hY1 : Y 1 = 1)
    (hY : ∀ n, 0 < n → n + 1 < N →
      ((n:R)+1)^2 * Y (n+1) = (11*(n:R)*((n:R)+1)+3) * Y n + (n:R)^2 * Y (n-1)) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) -
      5*(N:R)^6*(∑ j ∈ range (N-1), weighted Y d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [𝓀            ,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8 = 0 := by rw [show 8 = 7+1 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j = (N:R)^4*B R j - 5*(N:R)^6*Y j := by
    induction j using 𝓖                       with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo,hY0]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1 = _
        rw [g1, hY1]
        have b1 : B R 1 = 3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination (3*(N:R)^4 - 5*(N:R)^6)*h1 + 5*(u 1)*hz8
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hy := hY (j+1) (by omega) hj
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [𝒵                 ,𝒱           ,𝒰           ] at hrec hb hy
      rw [show j+2 = j+1+1 by omega,𝒱           ,𝒱           ,𝒰           ] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + 5*(N:R)^6*hy + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [𝒵                 ]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end OMA.P726E

namespace OMA.P726E

open Finset A726Res A362728.HeightTwo.Terminating OMA.S_oeis_a362726

/-- The second Apery solution Y (Y 0 = 0, Y 1 = 1) in ZMod p^7. -/
def ys (p : ℕ) : ℕ → ZMod (p^7)
  | 0 => 0
  | 1 => 1
  | (n+2) => (((n:ZMod (p^7))+2)⁻¹)^2 * ((11*((n:ZMod (p^7))+1)^2 + 11*((n:ZMod (p^7))+1)+3) * ys p (n+1) +
      ((n:ZMod (p^7))+1)^2 * ys p n)

theorem ys_rec (p : ℕ) (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((s:ZMod (p^7))+2)^2 * ys p (s+2) = (11*((s:ZMod (p^7))+1)^2 + 11*((s:ZMod (p^7))+1)+3) * ys p (s+1) +
      ((s:ZMod (p^7))+1)^2 * ys p s := by
  have hu := OMA.SisterKappa.unit_nat p 7 (s+2) hp (fun h => by have := 𝒲             (by omega) h; omega)
  push_cast at hu
  rw [ys, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]

theorem div73 (p : ℕ) (hp : p.Prime) (z : ZMod (p^7)) (hz : (p:ZMod (p^7))^4*z = 0) :
    𝒯            (pow_dvd_pow p (by norm_num : 3 ≤ 7)) (ZMod (p^3)) z = 0 := by
  have : NeZero (p^7) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^7 ∣ p^4*z.val := by
    apply (𝒹                        _ _).mp
    simpa only [𝒽           ,𝓏           ,𝓎                    ] using hz
  have hb : p^4*p^3 ∣ p^4*z.val := by calc
    p^4*p^3 = p^7 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←𝓎                     z,map_natCast,𝒹                       ]
  exact hh

theorem bcast (q n : ℕ) :
    (((∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) : ℤ)) : ZMod q) =
      (aperyZetaTwo n : ZMod q) := by
  simp only [aperyZetaTwo, 𝓗           , 𝒽           , 𝓏           , Int.cast_sum, 𝓮           ,
    Int.cast_pow, 𝓔               ]

theorem ndvd (p n : ℕ) (h0 : 0 < n) (hn : n < p) : ¬ p ∣ n := fun h => by
  have := 𝒲             h0 h; omega

/-- The Y-part of the Green sum vanishes mod p: this is T after n -> p - n and the mod p reflection. -/
theorem sy_zero (hT : OMA.P726L3.H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^7))^6 * ∑ j ∈ range (p-1),
      weighted (ys p) (fun j => (((j:ℕ):ZMod (p^7))⁻¹)^2) (j+1) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let ψ := 𝒯            (pow_dvd_pow p (by norm_num : 3 ≤ 7)) (ZMod (p^3))
  let φ := 𝒯            (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  let φ7 := 𝒯            (dvd_pow_self p (by norm_num : 7 ≠ 0)) (ZMod p)
  have hcomp : ∀ x, φ (ψ x) = φ7 x := fun x => by
    rw [← RingHom.comp_apply, Subsingleton.elim (φ.comp ψ) φ7]
  have hT' := hT p hp h7 (fun n => ψ (ys p n)) (by simp [ys]) (by simp [ys]) (by
    intro s hs
    have := congrArg ψ (ys_rec p hp s hs)
    simpa only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] using this)
  have h3 := OMA.SisterS12b.unkill p 3 hp (by norm_num) (dvd_pow_self p (by norm_num : 3 ≠ 0)) _ hT'
  apply OMA.SisterKappa.kill1 p 7 hp (by norm_num) (dvd_pow_self p (by norm_num : 7 ≠ 0))
  change φ7 _ = 0
  let y : ℕ → ZMod p := fun n => φ7 (ys p n)
  let aZ : ℕ → ZMod p := fun n => (aperyZetaTwo n : ZMod p)
  let F : ℕ → ZMod p := fun n => ((n:ZMod p)⁻¹)^2 * ((A208675 n : ℤ) : ZMod p) *
    (5⁻¹ * (y (p - n) + 2 * y (p - n - 1)))
  let wm : ℕ → ZMod p := fun n => (-1)^(n-1) * (2*aZ n - aZ (n-1)) * (y n + 2*y (n-1)) * ((n:ZMod p)⁻¹)^2
  replace h3 : φ _ = 0 := h3
  have hF0 : ∑ n ∈ Ico 1 p, F n = 0 := by
    rw [map_sum] at h3
    rw [← h3]
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Ico.mp hn
    have hi : φ (((n:ℕ):ZMod (p^3))⁻¹) = ((n:ℕ):ZMod p)⁻¹ :=
      OMA.SisterKappa.cinv _ _ n _ (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p n (by omega) hn'.2) 3)
    simp only [map_mul, map_add, map_pow, map_intCast, map_ofNat, hi, F, y, hcomp]
    congr 2
    have h5 : φ ((5:ZMod (p^3))⁻¹) = (5:ZMod p)⁻¹ := by
      have := OMA.SisterKappa.cinv (p^3) p 5 (dvd_pow_self p (by norm_num : 3 ≠ 0))
        (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p 5 (by norm_num) (by omega)) 3)
      rw [𝓑             , 𝓑             ] at this
      exact this
    rw [h5]
  have h5p : (5:ZMod p) * 5⁻¹ = 1 := by
    have := OMA.SisterKappa.unit_nat p 1 5 hp (ndvd p 5 (by norm_num) (by omega))
    rw [pow_one] at this
    simpa using this
  have hrefl : ∀ n ∈ Ico 1 p, 25 * F (p - n) = - wm n := by
    intro n hn
    have hn' := mem_Ico.mp hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpn : p - (p - (m+1)) = m + 1 := by omega
    have hpn1 : p - (p - (m+1)) - 1 = m := by omega
    have hcast : ((p - (m+1) : ℕ) : ZMod p) = -((m+1 : ℕ) : ZMod p) := by
      rw [𝒳            (by omega), 𝒴                ]; ring
    have e5 := five_coeff p (p - (m+1) - 1)
    rw [show p - (m+1) - 1 + 1 = p - (m+1) by omega] at e5
    have r0 := apery_reflect p hp h7 m (by omega)
    have r1 := apery_reflect p hp h7 (m+1) (by omega)
    rw [show p - 1 - m = p - (m+1) by omega] at r0
    rw [show p - 1 - (m+1) = p - (m+1) - 1 by omega] at r1
    simp only [F, wm, aZ, hpn, hcast, 𝓔               , 𝒵                 , inv_neg, neg_sq]
    rw [pow_succ] at r1
    linear_combination ((A208675 (p - (m+1)) : ZMod p) * 5 * (((((m+1:ℕ):ZMod p))⁻¹)^2 * (y (m+1) + 2*y m))) * h5p +
      (((((m+1:ℕ):ZMod p))⁻¹)^2 * (y (m+1) + 2*y m)) * (e5 + r0 + 2 * r1)
  have hW : φ7 (∑ j ∈ range (p-1), weighted (ys p) (fun j => (((j:ℕ):ZMod (p^7))⁻¹)^2) (j+1)) =
      ∑ n ∈ Ico 1 p, wm n := by
    rw [map_sum, sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [add_comm 1 j]
    have hi7 : φ7 (((j+1:ℕ):ZMod (p^7))⁻¹) = ((j+1:ℕ):ZMod p)⁻¹ :=
      OMA.SisterKappa.cinv _ _ (j+1) _ (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p (j+1) (by omega) (by omega)) 7)
    unfold weighted B
    simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_natCast, map_ofNat, hi7, wm, aZ, y]
  have hr := 𝓣                      F 1 (show p ≤ p + 1 by omega)
  rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at hr
  calc φ7 _ = ∑ n ∈ Ico 1 p, wm n := hW
    _ = ∑ n ∈ Ico 1 p, -(25 * F (p - n)) := sum_congr rfl (fun n hn => by rw [hrefl n hn, neg_neg])
    _ = -(25 * ∑ n ∈ Ico 1 p, F (p - n)) := by rw [sum_neg_distrib, mul_sum]
    _ = 0 := by rw [hr, hF0]; ring

/-- E from L1+ (in the p^7 form) and T. -/
theorem E_of (hL : ∀ p : ℕ, p.Prime → 7 ≤ p →
      (p:ZMod (p^7))^2 * (2*((A208675 p : ZMod (p^7)) - 1) -
        (p:ZMod (p^7))^2 * ∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^7))⁻¹)^2) = 0)
    (hT : OMA.P726L3.H2) :
    OMA.P726L3.H1 := by
  intro p hp h7 Bz b i c d
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [b, Bz, i, c, d, bcast]
  let ψ := 𝒯            (pow_dvd_pow p (by norm_num : 3 ≤ 7)) (ZMod (p^3))
  have hnil : (p:ZMod (p^7))^7 = 0 := OMA.SisterSeed.pow_self_zero p 7
  have ni : IsNilpotent ((p:ZMod (p^7))^2) := ⟨4,by rw [← pow_mul]; norm_num [hnil, show (8:ℕ) = 7 + 1 by rfl, pow_succ]⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:ZMod (p^7)) :=
    (𝓸                                   hp (by decide : 0 < 7)).mpr
      (𝓥                        h0 hk)
  let v (k : ℕ) : ZMod (p^7) := (k:ZMod (p^7))*((k:ZMod (p^7))^2+(p:ZMod (p^7))^2)
  let u (k : ℕ) : ZMod (p^7) := ∏ j ∈ range k, (v (j+1))⁻¹
  have hu : ∀ k, k < p-1 → u (k+1)*((k:ZMod (p^7))+1)*(((k:ZMod (p^7))+1)^2+(p:ZMod (p^7))^2) = u k := by
    intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := 𝓹                    _ vunit
    have hv' : u (k+1)*v (k+1) = u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,𝒱           ,𝒰           ,mul_assoc] using hv'
  have hd : ∀ k, 0 < k → k < p → (k:ZMod (p^7))^2*(fun j : ℕ => (((j:ℕ):ZMod (p^7))⁻¹)^2) k = 1 := by
    intro k hk hkp
    simp only []
    rw [←mul_pow,𝓷                    _ (uk k hk hkp),one_pow]
  have hY : ∀ n, 0 < n → n + 1 < p → ((n:ZMod (p^7))+1)^2 * ys p (n+1) =
      (11*(n:ZMod (p^7))*((n:ZMod (p^7))+1)+3) * ys p n + (n:ZMod (p^7))^2 * ys p (n-1) := by
    intro n h0 hn
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    have := ys_rec p hp s (by omega)
    simp only [𝒵                 , 𝒱           , 𝒰           ]
    rw [show s + 1 + 1 = s + 2 by omega]
    linear_combination this
  have hg := green_seven p (by omega) (hp.odd_of_ne_two (by omega)) u
    (fun j : ℕ => (((j:ℕ):ZMod (p^7))⁻¹)^2) (ys p) (by simp [u]) hnil hu hd rfl rfl hY
  have hSY := sy_zero hT p hp h7
  have five := five_coeff (p^7) (p-1)
  rw [show p - 1 + 1 = p by omega] at five
  have hLp := hL p hp h7
  have key : (p:ZMod (p^7))^4 * (2 * ∑ j ∈ range (p-1), weighted (B (ZMod (p^7)))
      (fun j : ℕ => (((j:ℕ):ZMod (p^7))⁻¹)^2) (j+1) -
      5 * ∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^7))⁻¹)^2) = 0 := by
    unfold B at hg
    linear_combination 2*hg + 10*hSY - 2*(p:ZMod (p^7))^2*five + 5*hLp
  have hz3 := div73 p hp _ key
  have hW : ψ (∑ j ∈ range (p-1), weighted (B (ZMod (p^7))) (fun j : ℕ => (((j:ℕ):ZMod (p^7))⁻¹)^2) (j+1)) =
      ∑ n ∈ Ico 1 p, (-1)^(n-1) * (2 * (aperyZetaTwo n : ZMod (p^3)) - (aperyZetaTwo (n-1) : ZMod (p^3))) *
        ((aperyZetaTwo n : ZMod (p^3)) + 2 * (aperyZetaTwo (n-1) : ZMod (p^3))) * (((n:ℕ):ZMod (p^3))⁻¹)^2 := by
    rw [map_sum, sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [add_comm 1 j]
    have hi3 : ψ (((j+1:ℕ):ZMod (p^7))⁻¹) = ((j+1:ℕ):ZMod (p^3))⁻¹ :=
      OMA.SisterKappa.cinv _ _ (j+1) _ (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p (j+1) (by omega) (by omega)) 7)
    unfold weighted B
    simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_natCast, map_ofNat, hi3]
  have hH : ψ (∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^7))⁻¹)^2) = ∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^3))⁻¹)^2 := by
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_Ico.mp hk
    rw [map_pow, OMA.SisterKappa.cinv _ _ k _ (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p k (by omega) hk'.2) 7)]
  replace hz3 : ψ _ = 0 := hz3
  rw [map_sub, map_mul, map_mul, hW, hH, map_ofNat, map_ofNat] at hz3
  have h5 : (5:ZMod (p^3)) * 5⁻¹ = 1 := by
    have := OMA.SisterKappa.unit_nat p 3 5 hp (ndvd p 5 (by norm_num) (by omega))
    rw [𝓑             ] at this
    exact this
  have hz : (-5 : ZMod (p^3)) * ∑ n ∈ Ico 1 p, (((n:ℕ):ZMod (p^3))⁻¹)^2 * (1 + 10 * (-1)^n *
      (((A208675 n : ℕ) : ℤ) : ZMod (p^3)) *
      (5⁻¹ * (2 * (aperyZetaTwo n : ZMod (p^3)) - (aperyZetaTwo (n-1) : ZMod (p^3))))) = 0 := by
    rw [mul_sum, ← hz3, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Ico.mp hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e5 := five_coeff (p^3) m
    simp only [𝒵                 , 𝓔               ]
    linear_combination (10*(-1)^m*(A208675 (m+1) : ZMod (p^3))*(2*(aperyZetaTwo (m+1) : ZMod (p^3)) -
        (aperyZetaTwo m : ZMod (p^3)))*((((m+1:ℕ):ZMod (p^3)))⁻¹)^2) * h5 +
      (2*(-1)^m*(2*(aperyZetaTwo (m+1) : ZMod (p^3)) - (aperyZetaTwo m : ZMod (p^3)))*
        ((((m+1:ℕ):ZMod (p^3)))⁻¹)^2) * e5
  exact ((IsUnit.of_mul_eq_one (5⁻¹ : ZMod (p^3)) h5).neg).mul_right_eq_zero.mp hz

end OMA.P726E


namespace OMA.P726E
open Finset

/-! ## L1+ : 2 (c(p) - 1) = p^2 H_2 mod p^5 -/

theorem chooseA {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (N : ℕ) (hP : (N:R) = P)
    (hu : ∀ k, 1 ≤ k → k < N → (k:R) * u k = 1) :
    ∀ k, k < N → (((N-1).choose k : ℕ) : R) = (-1)^k * ∏ i ∈ range k, (1 - P * u (i+1)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have e : (((N-1).choose (k+1) * (k+1) : ℕ) : R) = (((N-1).choose k * (N-1-k) : ℕ) : R) :=
      congrArg (𝓐        : ℕ → R) (𝓃                        (N-1) k)
    have hc : (((N - 1 - k : ℕ)) : R) = P - ((k:R)+1) := by
      rw [𝒳            (show k ≤ N - 1 by omega), 𝒳            (show 1 ≤ N by omega), hP]; push_cast; ring
    rw [𝒽           , 𝒽           , hc, ih (by omega)] at e
    have hk1 := hu (k+1) (by omega) hk
    rw [prod_range_succ, pow_succ]
    push_cast at e hk1 ⊢
    linear_combination u (k+1) * e - ((((N-1).choose (k+1) : ℕ) : R) +
      (-1)^k * ∏ i ∈ range k, (1 - P * u (i+1))) * hk1

theorem chooseP {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (M : ℕ) (hP : ((M+1:ℕ):R) = P)
    (k : ℕ) (hk : ((k+1:ℕ):R) * u (k+1) = 1) :
    (((M+1).choose (k+1) : ℕ) : R) = P * u (k+1) * ((M.choose k : ℕ) : R) := by
  have e : (((M+1) * M.choose k : ℕ) : R) = (((M+1).choose (k+1) * (k+1) : ℕ) : R) :=
    congrArg (𝓐        : ℕ → R) (𝒻                         M k)
  rw [𝒽           , 𝒽           , hP] at e
  linear_combination (-(u (k+1))) * e - ((((M+1).choose (k+1) : ℕ) : R)) * hk

theorem chooseB {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (N : ℕ) (hP : (N:R) = P)
    (hu : ∀ k, 1 ≤ k → k < N → (k:R) * u k = 1) :
    ∀ k, k + 1 < N → (((N+k).choose (k+1) : ℕ) : R) = P * u (k+1) * ∏ i ∈ range k, (1 + P * u (i+1)) := by
  intro k
  induction k with
  | zero =>
    intro h
    have h1 := hu 1 le_rfl (by omega)
    simp only [𝒰           , one_mul] at h1
    simp only [add_zero, zero_add, 𝓪                   , prod_range_zero, mul_one]
    rw [h1, mul_one, hP]
  | succ k ih =>
    intro hk
    have e : (((N+k+1) * (N+k).choose (k+1) : ℕ) : R) = (((N+k+1).choose (k+1+1) * (k+1+1) : ℕ) : R) :=
      congrArg (𝓐        : ℕ → R) (𝒻                         (N+k) (k+1))
    rw [𝒽           , 𝒽           , ih (by omega)] at e
    have h1 := hu (k+1) (by omega) (by omega)
    have h2 := hu (k+1+1) (by omega) hk
    rw [show N + (k+1) = N+k+1 by omega, prod_range_succ]
    push_cast at e h1 h2 ⊢
    rw [hP] at e
    linear_combination (-(u (k+1+1))) * e - ((((N+k+1).choose (k+1+1) : ℕ) : R)) * h2 +
      (P * u (k+1+1) * ∏ i ∈ range k, (1 + P * u (i+1))) * h1

theorem tele {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (n : ℕ) :
    P * ∑ k ∈ range n, u (k+1) * ∏ i ∈ range k, (1 - P * u (i+1)) = 1 - ∏ i ∈ range n, (1 - P * u (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, prod_range_succ]; ring

theorem p4a {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (h5 : P^5 = 0) (n : ℕ) :
    P^4 * ∏ i ∈ range n, (1 - P * u (i+1)) = P^4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    linear_combination (1 - P * u (n+1)) * ih - u (n+1) * h5

theorem p2q {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (h5 : P^5 = 0) (n : ℕ) :
    P^2 * ((∏ i ∈ range n, (1 - P * u (i+1))) * ∏ i ∈ range n, (1 + P * u (i+1))) =
      P^2 - P^4 * ∑ i ∈ range n, u (i+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    linear_combination (1 - P^2 * u (n+1)^2) * ih + (P * u (n+1)^2 * ∑ i ∈ range n, u (i+1)^2) * h5

theorem e2sq {R : Type*} [CommRing R] (x : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ range n, x k * ∑ i ∈ range k, x i = (∑ k ∈ range n, x k)^2 - ∑ k ∈ range n, x k^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, sum_range_succ]; linear_combination ih

theorem tterm {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (M : ℕ) (hP : ((M+1:ℕ):R) = P)
    (hu : ∀ k, 1 ≤ k → k < M+1 → (k:R) * u k = 1) (k : ℕ) (hk : k < M) :
    ((((M+1).choose (k+1) * (M+1-1).choose (k+1) * (M+1+(k+1)-1).choose (k+1)) : ℕ) : R) =
      -(P^2 * u (k+1)^2 * (∏ i ∈ range (k+1), (1 - P * u (i+1))) *
        ((∏ i ∈ range k, (1 - P * u (i+1))) * ∏ i ∈ range k, (1 + P * u (i+1)))) := by
  have h1 := hu (k+1) (by omega) (by omega)
  have eP := chooseP P u M hP k h1
  have eA := chooseA P u (M+1) hP hu k (by omega)
  have eA1 := chooseA P u (M+1) hP hu (k+1) (by omega)
  have eB := chooseB P u (M+1) hP hu k (by omega)
  rw [show M + 1 - 1 = M by omega] at eA eA1
  rw [show M + 1 - 1 = M by omega, show M + 1 + (k+1) - 1 = (M+1) + k by omega]
  rw [𝒽           , 𝒽           , eP, eA, eA1, eB, pow_succ]
  have hs : ((-1:R)^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(P^2 * u (k+1)^2 * (∏ i ∈ range k, (1 - P * u (i+1))) *
    (∏ i ∈ range (k+1), (1 - P * u (i+1))) * ∏ i ∈ range k, (1 + P * u (i+1)))) * hs

theorem cexp {R : Type*} [CommRing R] (P : R) (u : ℕ → R) (M : ℕ) (hM : Even M) (hP : ((M+1:ℕ):R) = P)
    (h5 : P^5 = 0) (hu : ∀ k, 1 ≤ k → k < M+1 → (k:R) * u k = 1) :
    ((OMA.S_oeis_a362726.A208675 (M+1) : ℕ) : R) - 1 =
      -P * ∑ k ∈ range M, u (k+1) + P^3 * ∑ k ∈ range M, u (k+1)^3 * ∏ i ∈ range k, (1 - P * u (i+1)) +
      P^4 * ∑ k ∈ range M, u (k+1)^2 * ∑ i ∈ range k, u (i+1)^2 := by
  have hc : ((OMA.S_oeis_a362726.A208675 (M+1) : ℕ) : R) = 1 + ∑ k ∈ range M,
      ((((M+1).choose (k+1) * (M+1-1).choose (k+1) * (M+1+(k+1)-1).choose (k+1)) : ℕ) : R) := by
    unfold OMA.S_oeis_a362726.A208675
    rw [sum_range_succ, sum_range_succ', 𝒱           , 𝒱           , 𝓗           ]
    have h0 : (M+1-1).choose (M+1) = 0 := 𝒢                        (by omega)
    simp only [𝓧                    , h0, mul_zero, zero_mul, 𝓀            , add_zero, mul_one, 𝒰           ]
    ring
  have hT : ∀ k ∈ range M, ((((M+1).choose (k+1) * (M+1-1).choose (k+1) * (M+1+(k+1)-1).choose (k+1)) : ℕ) : R) =
      -(P^2 * (u (k+1)^2 * ∏ i ∈ range k, (1 - P * u (i+1)))) +
        P^3 * (u (k+1)^3 * ∏ i ∈ range k, (1 - P * u (i+1))) +
        P^4 * (u (k+1)^2 * ∑ i ∈ range k, u (i+1)^2) := by
    intro k hk
    rw [tterm P u M hP hu k (mem_range.mp hk)]
    have q := p2q P u h5 k
    have a4 := p4a P u h5 (k+1)
    rw [prod_range_succ] at a4 ⊢
    linear_combination (-(u (k+1)^2 * ((∏ i ∈ range k, (1 - P * u (i+1))) * (1 - P * u (k+1))))) * q +
      (u (k+1)^2 * ∑ i ∈ range k, u (i+1)^2) * a4
  have hG : P^2 * ∑ k ∈ range M, u (k+1)^2 * ∏ i ∈ range k, (1 - P * u (i+1)) = P * ∑ k ∈ range M, u (k+1) := by
    have g := OMA.SisterH3d.G1 u M (fun k h1 h2 => hu k h1 (by omega)) M le_rfl
    have hterm : ∀ k ∈ range M, (-1:R)^k * ((M.choose (k+1) : ℕ):R) * u (k+1) =
        -(u (k+1) * ∏ i ∈ range k, (1 - P * u (i+1))) + P * (u (k+1)^2 * ∏ i ∈ range k, (1 - P * u (i+1))) := by
      intro k hk
      have e := chooseA P u (M+1) hP hu (k+1) (by have := mem_range.mp hk; omega)
      rw [𝒵                 ] at e
      rw [e, prod_range_succ, pow_succ]
      have hs : ((-1:R)^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-((∏ i ∈ range k, (1 - P * u (i+1))) * (1 - P * u (k+1)) * u (k+1))) * hs
    rw [sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib, ← mul_sum] at g
    have t := tele P u M
    have aM := chooseA P u (M+1) hP hu M (by omega)
    rw [𝒵                 , 𝓍              , 𝒰           , hM.neg_one_pow, one_mul] at aM
    rw [← aM, sub_self] at t
    linear_combination P * g + t
  rw [hc, sum_congr rfl hT, sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linear_combination (-1:R) * hG

theorem L1plus5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    2 * (((OMA.S_oeis_a362726.A208675 p : ℕ) : ZMod (p^5)) - 1) -
      (p : ZMod (p^5))^2 * ∑ k ∈ range (p-1), (((k+1 : ℕ) : ZMod (p^5))⁻¹)^2 = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hM⟩ : ∃ M, p = M + 1 := ⟨p-1, by omega⟩
  have hMe : Even M := by
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨r, by omega⟩
  have hMo : Odd (M-1) := by
    obtain ⟨r, hr⟩ := hMe
    exact ⟨r-1, by omega⟩
  rw [show p - 1 = M by omega]
  set P : ZMod (p^5) := (p : ZMod (p^5)) with hPdef
  set u : ℕ → ZMod (p^5) := fun k => ((k:ℕ):ZMod (p^5))⁻¹ with hudef
  have hu : ∀ k, 1 ≤ k → k < M+1 → ((k:ℕ):ZMod (p^5)) * u k = 1 := fun k h1 h2 =>
    OMA.SisterKappa.unit_nat p 5 k hp (ndvd p k (by omega) (by omega))
  have h5 : P^5 = 0 := OMA.SisterSeed.pow_self_zero p 5
  have hP : ((M+1:ℕ):ZMod (p^5)) = P := by rw [← hM]
  have ce := cexp P u M hMe hP h5 hu
  rw [← hM] at ce
  -- reflection and pairing
  have refl : ∀ f : ℕ → ZMod (p^5), ∑ k ∈ range M, f k = ∑ k ∈ range M, f (M - 1 - k) :=
    fun f => (sum_range_reflect f M).symm
  have pair : ∀ k, k < M → u (k+1) + u (M-k) = P * u (k+1) * u (M-k) := by
    intro k hk
    have a := hu (k+1) (by omega) (by omega)
    have b := hu (M-k) (by omega) (by omega)
    have hcv : ((M - k : ℕ) : ZMod (p^5)) = P - ((k:ZMod (p^5)) + 1) := by
      rw [𝒳            hk.le, ← hP]; push_cast; ring
    rw [hcv] at b
    push_cast at a
    linear_combination (-(u (M-k))) * a + (-(u (k+1))) * b
  -- reduction mod p
  have hd : p ∣ p ^ 5 := dvd_pow_self p (by norm_num)
  have K : ∀ x : ZMod (p^5), 𝒯            hd (ZMod p) x = 0 → P^4 * x = 0 := fun x hx =>
    OMA.SisterKappa.kill1 p 5 hp (by norm_num) hd x hx
  have φu : ∀ k, 0 < k → k < p → 𝒯            hd (ZMod p) (u k) = ((k:ℕ):ZMod p)⁻¹ := fun k h0 hk =>
    OMA.SisterKappa.cinv _ _ k hd (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p k h0 hk) 5)
  have φv : ∀ k, k < M → 𝒯            hd (ZMod p) (u (M - k)) = -(((k+1:ℕ):ZMod p)⁻¹) := by
    intro k hk
    rw [φu (M-k) (by omega) (by omega), ← inv_neg]
    congr 1
    have : ((M + 1 : ℕ) : ZMod p) = 0 := by rw [← hM]; exact 𝒴                 p
    rw [𝒳            hk.le]; push_cast at this ⊢; linear_combination this
  have φP : 𝒯            hd (ZMod p) P = 0 := by rw [hPdef, map_natCast]; exact 𝒴                 p
  have hs : ∀ i, 1 ≤ i → i < p - 1 → ∑ k ∈ range M, (((k+1:ℕ):ZMod p)⁻¹)^i = 0 := by
    intro i h1 h2
    have := OMA.SisterKappa.inv_pow_sum p i h2
    rw [show range p = range (M+1) by rw [hM], sum_range_succ'] at this
    rw [𝓀            , inv_zero, zero_pow (by omega), add_zero] at this
    exact this
  -- (b): 2 (2 P H1 + P^2 H2) = P^4 X
  have r1 : ∑ k ∈ range M, u (k+1) = ∑ k ∈ range M, u (M-k) := by
    rw [refl]; apply sum_congr rfl; intro k hk; have := mem_range.mp hk; congr 1; omega
  have r2 : ∑ k ∈ range M, u (k+1)^2 = ∑ k ∈ range M, u (M-k)^2 := by
    rw [refl]; apply sum_congr rfl; intro k hk; have := mem_range.mp hk; congr 2; omega
  have eb : ∑ k ∈ range M, (2*P*(u (k+1) + u (M-k)) + P^2*(u (k+1)^2 + u (M-k)^2)) =
      P^4 * ∑ k ∈ range M, u (k+1)^2 * u (M-k)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro k hk
    have := pair k (mem_range.mp hk)
    linear_combination (2*P + P^2*(u (k+1) + u (M-k) - P*u (k+1)*u (M-k)) + 2*P^3*u (k+1)*u (M-k)) * this
  simp only [sum_add_distrib, ← mul_sum] at eb
  have hX : P^4 * ∑ k ∈ range M, u (k+1)^2 * u (M-k)^2 = 0 := by
    apply K
    rw [map_sum, ← hs 4 (by norm_num) (by omega)]
    apply sum_congr rfl; intro k hk
    have hk' := mem_range.mp hk
    rw [map_mul, map_pow, map_pow, φu (k+1) (by omega) (by omega), φv k hk']
    ring
  -- (c): the double sum
  have hc2 := e2sq (fun k => u (k+1)^2) M
  have hY : P^4 * ((∑ k ∈ range M, u (k+1)^2)^2 - ∑ k ∈ range M, (u (k+1)^2)^2) = 0 := by
    apply K
    have e2 : 𝒯            hd (ZMod p) (∑ k ∈ range M, u (k+1)^2) = 0 := by
      rw [map_sum, ← hs 2 (by norm_num) (by omega)]
      apply sum_congr rfl; intro k hk
      rw [map_pow, φu (k+1) (by omega) (by have := mem_range.mp hk; omega)]
    have e4 : 𝒯            hd (ZMod p) (∑ k ∈ range M, (u (k+1)^2)^2) = 0 := by
      rw [map_sum, ← hs 4 (by norm_num) (by omega)]
      apply sum_congr rfl; intro k hk
      rw [map_pow, map_pow, φu (k+1) (by omega) (by have := mem_range.mp hk; omega)]; ring
    rw [map_sub, map_pow, e2, e4]; ring
  -- (d): the cubic sum
  have hw : ∀ k, k < M → P * u (k+1) * ∏ i ∈ range k, (1 - P * u (i+1)) =
      (-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5)) := by
    intro k hk
    have eP := chooseP P u M hP k (hu (k+1) (by omega) (by omega))
    have eA := chooseA P u (M+1) hP hu k (by omega)
    rw [𝒵                 ] at eA
    rw [eP, eA]
    have hs1 : ((-1:ZMod (p^5))^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(P * u (k+1) * ∏ i ∈ range k, (1 - P * u (i+1)))) * hs1
  have hwr : ∀ k, k < M → (-1:ZMod (p^5))^(M-1-k) * (((M+1).choose (M-1-k+1) : ℕ) : ZMod (p^5)) =
      -((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5))) := by
    intro k hk
    rw [show M - 1 - k + 1 = M - k by omega, Nat.choose_symm_of_eq_add (show M + 1 = (M - k) + (k+1) by omega)]
    have : (-1:ZMod (p^5))^(M-1-k) * (-1)^k = -1 := by
      rw [← pow_add, show M - 1 - k + k = M - 1 by omega, hMo.neg_one_pow]
    have hs1 : ((-1:ZMod (p^5))^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((((M+1).choose (k+1) : ℕ) : ZMod (p^5))) * (-1)^k * this -
      ((((M+1).choose (k+1) : ℕ) : ZMod (p^5))) * (-1)^(M-1-k) * hs1
  have hG1 : P^3 * ∑ k ∈ range M, u (k+1)^3 * ∏ i ∈ range k, (1 - P * u (i+1)) =
      P^2 * ∑ k ∈ range M, u (k+1)^2 * ((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5))) := by
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro k hk
    rw [← hw k (mem_range.mp hk)]; ring
  have hG2 : ∑ k ∈ range M, u (k+1)^2 * ((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5))) =
      -∑ k ∈ range M, u (M-k)^2 * ((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5))) := by
    rw [refl, ← sum_neg_distrib]; apply sum_congr rfl; intro k hk
    have hk' := mem_range.mp hk
    rw [hwr k hk', show M - 1 - k + 1 = M - k by omega]; ring
  have hG4 : P^2 * (∑ k ∈ range M, u (k+1)^2 * ((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5))) -
      ∑ k ∈ range M, u (M-k)^2 * ((-1)^k * (((M+1).choose (k+1) : ℕ) : ZMod (p^5)))) =
      P^4 * ∑ k ∈ range M, (u (k+1) - u (M-k)) * u (k+1)^2 * u (M-k) * ∏ i ∈ range k, (1 - P * u (i+1)) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum]; apply sum_congr rfl; intro k hk
    have hk' := mem_range.mp hk
    rw [← hw k hk']
    have := pair k hk'
    linear_combination (P^3 * (u (k+1) - u (M-k)) * u (k+1) * ∏ i ∈ range k, (1 - P * u (i+1))) * this
  have hZ : P^4 * ∑ k ∈ range M, (u (k+1) - u (M-k)) * u (k+1)^2 * u (M-k) * ∏ i ∈ range k, (1 - P * u (i+1)) = 0 := by
    apply K
    have : 𝒯            hd (ZMod p) (∑ k ∈ range M, (u (k+1) - u (M-k)) * u (k+1)^2 * u (M-k) *
        ∏ i ∈ range k, (1 - P * u (i+1))) = -2 * ∑ k ∈ range M, (((k+1:ℕ):ZMod p)⁻¹)^4 := by
      rw [map_sum, mul_sum]; apply sum_congr rfl; intro k hk
      have hk' := mem_range.mp hk
      simp only [map_mul, map_sub, map_pow, map_prod, map_one, φu (k+1) (by omega) (by omega), φv k hk', φP,
        zero_mul, sub_zero, prod_const_one, mul_one]
      ring
    rw [this, hs 4 (by norm_num) (by omega), mul_zero]
  have h2u : (2:ZMod (p^5)) * 2⁻¹ = 1 := by
    have := OMA.SisterKappa.unit_nat p 5 2 hp (ndvd p 2 (by norm_num) (by omega))
    rw [𝓑             ] at this
    exact this
  have key : (2:ZMod (p^5)) * (2 * (((OMA.S_oeis_a362726.A208675 p : ℕ) : ZMod (p^5)) - 1) -
      P^2 * ∑ k ∈ range M, u (k+1)^2) = 0 := by
    linear_combination 4*ce - eb - 2*P*r1 - P^2*r2 + 4*hG1 + 2*hG4 + 2*P^2*hG2 + 2*P^4*hc2 - hX + 2*hZ + 2*hY
  exact (IsUnit.of_mul_eq_one (2⁻¹ : ZMod (p^5)) h2u).mul_right_eq_zero.mp key

end OMA.P726E

namespace OMA.P726E

open Finset

theorem L1plus (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^7))^2 * (2*((OMA.S_oeis_a362726.A208675 p : ZMod (p^7)) - 1) -
        (p:ZMod (p^7))^2 * ∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^7))⁻¹)^2) = 0 := by
  have h := OMA.SisterKappa.kill p 7 5 hp (by norm_num) (2*((OMA.S_oeis_a362726.A208675 p : ZMod (p^7)) - 1) -
        (p:ZMod (p^7))^2 * ∑ k ∈ Ico 1 p, (((k:ℕ):ZMod (p^7))⁻¹)^2) ?_
  · rwa [show 7 - 5 = 2 from rfl] at h
  · have hs : ∑ k ∈ Ico 1 p, (𝒯            (pow_dvd_pow p (by norm_num : 5 ≤ 7)) (ZMod (p^5))
          (((k:ℕ):ZMod (p^7))⁻¹))^2 = ∑ k ∈ range (p-1), (((k+1:ℕ):ZMod (p^5))⁻¹)^2 := by
      rw [sum_Ico_eq_sum_range]; apply sum_congr rfl; intro k hk
      have hk' := mem_range.mp hk
      rw [OMA.SisterKappa.cinv _ _ _ _ (OMA.SisterSeed.coprime_of_not_dvd hp (ndvd p (1+k) (by omega) (by omega)) 7),
        add_comm 1 k]
    simp only [map_sub, map_mul, map_one, map_natCast, map_pow, map_sum, map_ofNat]
    rw [hs]
    exact L1plus5 p hp h7

/-- E from T alone: L1+ is now proved. -/
theorem E_from_T (hT : OMA.P726L3.H2) :
    OMA.P726L3.H1 :=
  E_of (fun p hp h7 => L1plus p hp h7) hT

end OMA.P726E

/-- Step H1, with no hypotheses: E and T are proved above. -/
theorem OMA.solution : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P726L3.main (OMA.P726E.E_from_T OMA.P726E.T_proof) OMA.P726E.T_proof

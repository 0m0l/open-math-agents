import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Step H2 of the reduction oeis-a362726.R1.H3.R1.H3.R1.H2.R1, as one self-contained file.
It carries the reduction oeis-a362726.R1.H3.R1.H3.R1.H2.R1.H2.R1 (H1 and H2 imply this step, lemma main) and
proofs of both of its hypotheses. Assembled from the local files R726H2R1, P726Zeil, P726U3Alt, P726U3Top, P726LF, P726U3Fp, P726U3C, P726U3CP, P726LeafCM, P726N1, P726N2, P726A2Y, P726HbA2, P726HbV2, P726A2Top, P726A2Fp, P726A2Fin
(work/Proofs/SisterLevels), each pasted with only its import lines removed, inside its own anonymous section, in dependency order.
-/

-- ===== from R726H2R1.lean =====
section

namespace OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1
open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let e : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (2 * g s - g (s - 1))
    (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * e g1 s + 2 * h g2 s * e b s - 3 * i s ^ 2 * c s * e b s) = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let e : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (2 * g s - g (s - 1))
    (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * e b s - 3 * h g1 s * e b s - c s * e g1 s) = 0

theorem pcube (p : ℕ) : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem ushift (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    IsUnit (-(p : ZMod (p ^ 3)) + (s : ZMod (p ^ 3)) + 2) := by
  have hnd : ¬ p ∣ s + 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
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
  have hc : ((p - 2 : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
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
  · rw [OMA.SisterS2Lemmas.G1_z, OMA.SisterS2Lemmas.G2_z, OMA.SisterS2Lemmas.Y_z, Nat.sub_zero, hb,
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
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) hn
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
    2 * ∑ k ∈ Finset.range n, a k * ∑ j ∈ Finset.range (k + 1), a j =
      (∑ k ∈ Finset.range n, a k) ^ 2 + ∑ k ∈ Finset.range n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * ∑ j ∈ Finset.range (k + 1), a j), Finset.sum_range_succ a n,
      Finset.sum_range_succ (fun k => a k ^ 2) n]
    linear_combination ih

theorem chA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * ((-1) ^ k * (1 - (p : ZMod (p ^ 3)) * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹)) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.inv_zero]
  | succ k ih =>
    intro hk
    have e := Nat.choose_succ_right_eq (p - 1) k
    have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    rw [Nat.cast_sub (by omega : k ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    push_cast at hu
    rw [Finset.sum_range_succ _ (k + 1), pow_succ (-1 : ZMod (p ^ 3)) k]
    have := algA (p : ZMod (p ^ 3)) _ _ ((-1 : ZMod (p ^ 3)) ^ k) _ _ _ (pcube p) hu
      (by rw [c]; ring) (ih (by omega))
    push_cast
    linear_combination this

theorem chD (p : ℕ) (hp : p.Prime) (_h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p + k).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (1 + (p : ZMod (p ^ 3)) * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.inv_zero]
  | succ k ih =>
    intro hk
    have e := Nat.add_one_mul_choose_eq (p + k) k
    have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    push_cast at hu
    rw [Finset.sum_range_succ _ (k + 1), show p + (k + 1) = p + k + 1 by ring]
    have := algD (p : ZMod (p ^ 3)) (((p + k).choose k : ℕ) : ZMod (p ^ 3)) (((p + k + 1).choose (k + 1) : ℕ) : ZMod (p ^ 3)) (∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) ((k : ZMod (p ^ 3)) + 1)⁻¹ ((k : ZMod (p ^ 3)) + 1) (pcube p) hu (by linear_combination c) (ih (by omega))
    push_cast
    linear_combination this

theorem hb_term (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 3)) =
      (p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ := by
  have e := Nat.choose_mul_succ_eq (p - 1 + k) k
  rw [show p - 1 + k + 1 = p + k by omega, show p + k - k = p by omega] at e
  have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
  push_cast at c
  have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hs : ((-1 : ZMod (p ^ 3)) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact algT (p : ZMod (p ^ 3)) _ _ _ _ _ _ _ (pcube p) hu (by rw [mul_assoc, c]; ring) (chA p hp h7 k hk) (chD p hp h7 k hk) hs

theorem hF (p : ℕ) (_hp : p.Prime) : (Finset.range p).filter (fun l => ¬ p ∣ l) = Finset.Ico 1 p := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases Nat.eq_zero_or_pos l with rfl | h
    · exact absurd (dvd_zero p) h2
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩

theorem w2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 = 0 := by
  have := OMA.SisterKappa.p_kills p 3 1 2 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, hF p hp] at this
  exact this

theorem w1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
  have hr := Finset.sum_Ico_reflect (fun j => (((j : ℕ) : ZMod (p ^ 3)))⁻¹) 1 (by omega : p ≤ p + 1)
  rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at hr
  have key : ∀ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) * ((((p - k) : ℕ) : ZMod (p ^ 3)))⁻¹ = -(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have hz := OMA.SisterS2Lemmas.unit_inv p (p - k) hp (fun hd => by
      have := (Nat.dvd_sub_iff_right (by omega : k ≤ p) (dvd_refl p)).mp hd
      have := Nat.le_of_dvd (by omega) this; omega)
    rw [Nat.cast_sub hk.2.le] at hz ⊢
    exact algR (p : ZMod (p ^ 3)) _ _ _ (pcube p) hu hz
  have h2 : (2 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) = 0 := by
    have e1 : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = ∑ k ∈ Finset.Ico 1 p, (-(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2) := by
      rw [← Finset.sum_congr rfl key, ← Finset.mul_sum, hr]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w2 p hp h7] at e1
    linear_combination e1
  have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
  push_cast at h2u
  linear_combination (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h2u

theorem rng (p : ℕ) (hp : p.Prime) (f : ℕ → ZMod (p ^ 3)) (h0 : f 0 = 0) :
    ∑ k ∈ Finset.range p, f k = ∑ k ∈ Finset.Ico 1 p, f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos, h0, zero_add]

theorem bpm1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := by
  rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  push_cast
  rw [Nat.sub_add_cancel hp.one_lt.le, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  rw [Finset.sum_congr rfl (fun k hk => hb_term p k hp h7 (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)]
  have hT := tri_sum (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) p
  rw [rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) (by simp [ZMod.inv_zero]), rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) (by simp [ZMod.inv_zero]),
    rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2) (by simp [ZMod.inv_zero])] at hT
  have h1 := w1 p hp h7
  have h2 := w2 p hp h7
  have hT2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = 0 := by
    have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    push_cast at h2u
    linear_combination (2 : ZMod (p ^ 3))⁻¹ * (p : ZMod (p ^ 3)) ^ 2 * hT + (2 : ZMod (p ^ 3))⁻¹ * ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h1 +
      (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) * h2u
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 from (Finset.mul_sum _ _ _).symm,
    show ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)]
  norm_num
  linear_combination h1 - h2 - hT2

theorem main : H1 → H2 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hH1 hH2
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H2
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
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hp3 := pcube p
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hsq : ∀ n, ((-1 : ZMod (p ^ 3)) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpar : ∀ n, n < p → (-1 : ZMod (p ^ 3)) ^ (p - 1 - n) = (-1) ^ n := by
    intro n hn
    have e := pow_add (-1 : ZMod (p ^ 3)) (p - 1 - n) n
    rw [show p - 1 - n + n = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at e
    linear_combination (-((-1 : ZMod (p ^ 3)) ^ n)) * e + (-((-1 : ZMod (p ^ 3)) ^ (p - 1 - n))) * hsq n
  have hg1r : ∀ n, n < p → (p : ZMod (p ^ 3)) ^ 2 * (g1 n + (-1) ^ n * g1 (p - 1 - n)) = 0 := by
    intro n hn
    have e1 := hR n hn
    have e2 := hR (p - 1 - n) (by omega)
    rw [show p - 1 - (p - 1 - n) = n by omega, hpar n hn] at e2
    linear_combination (-(p : ZMod (p ^ 3))) * e1 + (-(p : ZMod (p ^ 3)) * (-1) ^ n) * e2 + (-(p : ZMod (p ^ 3)) * b n) * hsq n +
      (g2 n - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p n + (-1) ^ n * (g2 (p - 1 - n) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1 - n))) * hp3
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  set φ : ZMod (p ^ 3) →+* ZMod p := ZMod.castHom hd (ZMod p) with hφ
  have hsp : ∀ n, ((-1 : ZMod p) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hβ : ∀ n, n < p → φ (b (p - 1 - n)) = (-1) ^ n * φ (b n) := by
    intro n hn
    have e := congrArg φ (hR n hn)
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_natCast, ZMod.natCast_self, map_ofNat] at e
    linear_combination (-((-1 : ZMod p) ^ n)) * e + (-φ (b (p - 1 - n))) * hsp n
  have hγ : ∀ n, n < p → φ (g1 (p - 1 - n)) = -((-1) ^ n * φ (g1 n)) := by
    intro n hn
    have e := OMA.SisterS2Lemmas.unkill p hp hd _ (hg1r n hn)
    simp only [map_add, map_mul, map_pow, map_neg, map_one] at e
    linear_combination ((-1 : ZMod p) ^ n) * e + (-φ (g1 (p - 1 - n))) * hsp n
  have hinv : ∀ n, 1 ≤ n → n < p → φ (i n) = ((n : ℕ) : ZMod p)⁻¹ := by
    intro n h1 h2
    have e := congrArg φ (hiq n h1 h2)
    rw [map_mul, map_one] at e
    have e2 : φ (q n) = ((n : ℕ) : ZMod p) := map_natCast φ n
    rw [e2] at e
    exact eq_inv_of_mul_eq_one_right e
  have h5p : (5 : ZMod p) * φ 5⁻¹ = 1 := by
    have e := congrArg φ h5
    rwa [map_mul, map_ofNat, map_one] at e
  have h5φ : φ 5⁻¹ = (5 : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right h5p
  rw [h5φ] at h5p
  have hcφ : ∀ t, t < p - 1 → φ (c (p - 1 - t)) = (5 : ZMod p)⁻¹ * ((-1) ^ t * (φ (b t) - 2 * φ (b (t + 1)))) := by
    intro t ht
    have e := congrArg φ (hc5 (p - 2 - t))
    simp only [map_add, map_mul, map_ofNat] at e
    rw [show p - 2 - t + 1 = p - 1 - t by omega, hβ t (by omega), show p - 2 - t = p - 1 - (t + 1) by omega,
      hβ (t + 1) (by omega), pow_succ (-1 : ZMod p) t] at e
    linear_combination (5 : ZMod p)⁻¹ * e - φ (c (p - 1 - t)) * h5p
  have T : ∀ t, t < p - 1 → φ (v (t + 1)) * φ (v (p - 1 - t)) - 2 * (φ (w (t + 1)) * φ (u (p - 1 - t))) =
      φ ((-1) ^ (1 + t) * i (1 + t) ^ 2 * (h g1 (1 + t) * (5⁻¹ * (2 * g1 (1 + t) - g1 (1 + t - 1))) + 2 * h g2 (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) -
          3 * i (1 + t) ^ 2 * c (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))))) +
      φ ((-1) ^ (1 + t) * i (1 + t) ^ 3 * (6 * i (1 + t) * c (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) -
          3 * h g1 (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) - c (1 + t) * (5⁻¹ * (2 * g1 (1 + t) - g1 (1 + t - 1))))) := by
    intro t ht
    rw [show 1 + t = t + 1 by ring]
    simp only [u, v, w, h, map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, Nat.add_sub_cancel]
    have hX : ((p - 1 - t : ℕ) : ZMod p) = -((t + 1 : ℕ) : ZMod p) := by
      rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hinv (t + 1) (by omega) (by omega), hinv (p - 1 - t) (by omega) (by omega), hX, ← neg_inv, h5φ,
      hγ t (by omega), show p - 1 - t - 1 = p - 1 - (t + 1) by omega, hγ (t + 1) (by omega), hcφ t ht, pow_succ (-1 : ZMod p) t]
    rcases neg_one_pow_eq_or (ZMod p) t with hh | hh <;> rw [hh] <;> ring
  have hS1 : φ (S v v) = ∑ t ∈ Finset.range (p - 1), φ (v (t + 1)) * φ (v (p - 1 - t)) := by
    simp only [S, map_sum, map_mul]
  have hS2 : φ (S w u) = ∑ t ∈ Finset.range (p - 1), φ (w (t + 1)) * φ (u (p - 1 - t)) := by
    simp only [S, map_sum, map_mul]
  have k1 : (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * (5⁻¹ * (2 * g1 s - g1 (s - 1))) + 2 * h g2 s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * i s ^ 2 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) = 0 :=
    hH1 p hp h7 g1 g2 hg1z hg1o hg2z hg2o hg1 hg2
  have k2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * h g1 s * (5⁻¹ * (2 * b s - b (s - 1))) - c s * (5⁻¹ * (2 * g1 s - g1 (s - 1)))) = 0 :=
    hH2 p hp h7 g1 hg1z hg1o hg1
  have hT := Finset.sum_congr rfl (fun t ht => T t (Finset.mem_range.mp ht))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hT
  have hk : φ (S v v - 2 * S w u - (∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * (5⁻¹ * (2 * g1 s - g1 (s - 1))) + 2 * h g2 s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * i s ^ 2 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) + ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * h g1 s * (5⁻¹ * (2 * b s - b (s - 1))) - c s * (5⁻¹ * (2 * g1 s - g1 (s - 1)))))) = 0 := by
    rw [map_sub, map_sub, map_mul, map_ofNat, map_add, hS1, hS2, map_sum, map_sum, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range, hT]
    ring
  have hk2 := OMA.SisterKappa.kill1 p 3 hp (by norm_num) hd _ hk
  rw [show (3 : ℕ) - 1 = 2 from rfl] at hk2
  linear_combination hk2 + k1 + k2

end OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1

end

-- ===== from P726Zeil.lean =====
section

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
  have h1 := Nat.choose_mul_succ_eq (j + k) k
  have h2 := Nat.choose_mul_succ_eq (j + k + 1) k
  have h3 := Nat.choose_succ_right_eq (j + k + 2) k
  have h4 := Nat.choose_mul_succ_eq (j + 2 * k) k
  have h5 := Nat.choose_mul_succ_eq (j + 2 * k + 1) k
  have h6 := Nat.add_one_mul_choose_eq (j + 2 * k) k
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
  have s1 := Nat.choose_succ_right_eq (2 * n + 2) (n + 1)
  have s2 := Nat.choose_mul_succ_eq (2 * n + 2) (n + 1)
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
    have s0 := Nat.add_one_mul_choose_eq (2 * n + 1) n
    have q0 : (2 * (n : ℚ) + 1 + 1) * (((2 * n + 1).choose n : ℕ) : ℚ) = V * ((n : ℚ) + 1) := by
      rw [hV]; exact_mod_cast s0
    have eW : (((2 * n + 1).choose n : ℕ) : ℚ) = V / 2 := by
      rw [eq_div_iff (by norm_num)]
      apply mul_left_cancel₀ pn1
      linear_combination q0
    have c1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
    have c2 : (n + 2).choose (n + 1 + 1) = 1 := Nat.choose_self _
    rw [show n + 2 + (n + 1) = 2 * n + 3 by ring, show n + 1 + (n + 1) = 2 * n + 2 by ring,
      show n + (n + 1 + 1) = 2 * n + 2 by ring, show n + (n + 1) = 2 * n + 1 by ring,
      Nat.choose_succ_self, Nat.choose_self, c1, c2, Nat.choose_symm_half,
      show n + 1 + 1 = n + 2 by ring, eU, eT, eW]
    push_cast
    field_simp
    ring
  · subst h
    have s3 := Nat.add_one_mul_choose_eq (2 * n + 3) (n + 1)
    have q3 : (2 * (n : ℚ) + 3 + 1) * (((2 * n + 3).choose (n + 1) : ℕ) : ℚ) = (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      exact_mod_cast s3
    have eR : (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) = (2 * (n : ℚ) + 4) * (V * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) / ((n : ℚ) + 2) := by
      rw [eq_div_iff pn2, ← eT]; linear_combination -q3
    rw [Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega), Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), Nat.choose_self,
      show n + 2 + (n + 2) = 2 * n + 4 by ring, show n + (n + 2) = 2 * n + 2 by ring, eR, eU]
    push_cast
    field_simp
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n + 2 < k by omega), Nat.choose_eq_zero_of_lt (show n + 1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega), Nat.choose_eq_zero_of_lt (show n + 2 < k + 1 by omega)]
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
    (2 * ∑ m ∈ Finset.range (n + 1), (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 +
        ∑ m ∈ Finset.range k, (-1 : ℚ) ^ (n + 1 + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((n - m).factorial : ℕ) : ℚ) / (((n + 1 + m + 1).factorial : ℕ) : ℚ)) -
      (2 * ∑ m ∈ Finset.range n, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 +
        ∑ m ∈ Finset.range k, (-1 : ℚ) ^ (n + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((n - m - 1).factorial : ℕ) : ℚ) / (((n + m + 1).factorial : ℕ) : ℚ)) =
    2 * (-1 : ℚ) ^ (n + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((n - k).factorial : ℕ) : ℚ) / (((n : ℚ) + 1) * (((n + 1 + k).factorial : ℕ) : ℚ)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one]
    rw [show n + 1 = n + 0 + 1 by ring, Nat.factorial_succ]
    push_cast
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - k - 1, by omega⟩
    have key : (-1 : ℚ) ^ (k + 1 + j + 1 + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k).factorial : ℕ) : ℚ) / (((k + 1 + j + 1 + k + 1).factorial : ℕ) : ℚ) -
        (-1 : ℚ) ^ (k + 1 + j + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k - 1).factorial : ℕ) : ℚ) / (((k + 1 + j + k + 1).factorial : ℕ) : ℚ) =
        2 * (-1 : ℚ) ^ (k + 1 + j + (k + 1)) * (((k + 1).factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - (k + 1)).factorial : ℕ) : ℚ) / (((((k + 1 + j : ℕ)) : ℚ) + 1) * (((k + 1 + j + 1 + (k + 1)).factorial : ℕ) : ℚ)) -
        2 * (-1 : ℚ) ^ (k + 1 + j + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((k + 1 + j - k).factorial : ℕ) : ℚ) / (((((k + 1 + j : ℕ)) : ℚ) + 1) * (((k + 1 + j + 1 + k).factorial : ℕ) : ℚ)) := by
      rw [show k + 1 + j - k - 1 = j by omega, show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega,
        show k + 1 + j + 1 + k + 1 = (2 * k + j + 2) + 1 by ring, show k + 1 + j + 1 + (k + 1) = (2 * k + j + 2) + 1 by ring,
        show k + 1 + j + k + 1 = 2 * k + j + 2 by ring, show k + 1 + j + 1 + k = 2 * k + j + 2 by ring,
        Nat.factorial_succ (2 * k + j + 2), Nat.factorial_succ j, Nat.factorial_succ k,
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
    have h1 := Nat.choose_mul_succ_eq (j + k) k
    have h2 := Nat.choose_mul_succ_eq (j + k + 1) k
    have h3 := Nat.choose_succ_right_eq (j + k + 2) k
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
    have c1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
    simp only [Nat.choose_succ_self, Nat.choose_self, c1]
    push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    field_simp
    ring
  · subst h
    simp only [Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega), Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), Nat.choose_self]
    push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    field_simp
    ring

theorem stele (n : ℕ) :
    ∑ k ∈ Finset.range (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) = 0 := by
  set H : ℕ → ℚ := fun i : ℕ => (-1 : ℚ) ^ (n + i) * (((n + 2).choose i : ℕ) : ℚ) * (i : ℚ) * (216 + 228 * ((i : ℚ)) - 32 * ((i : ℚ)) ^ 2 - 52 * ((i : ℚ)) ^ 3 - 8 * ((i : ℚ)) ^ 4 + (n : ℚ) * (636 + 534 * ((i : ℚ)) - 71 * ((i : ℚ)) ^ 2 - 70 * ((i : ℚ)) ^ 3 - 5 * ((i : ℚ)) ^ 4) + (n : ℚ) ^ 2 * (722 + 462 * ((i : ℚ)) - 42 * ((i : ℚ)) ^ 2 - 24 * ((i : ℚ)) ^ 3) + (n : ℚ) ^ 3 * (397 + 174 * ((i : ℚ)) - 6 * ((i : ℚ)) ^ 2) + (n : ℚ) ^ 4 * (106 + 24 * ((i : ℚ))) + 11 * (n : ℚ) ^ 5) / (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1 + ((i : ℚ))) * ((n : ℚ) + 2 + ((i : ℚ))) * ((n : ℚ) + 3 + ((i : ℚ)))) with hHdef
  have hH : ∀ k ∈ Finset.range (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) = H (k + 1) - H k := by
    intro k hk
    rw [hcert n k (by simp only [Finset.mem_range] at hk; omega), hHdef]
    push_cast
    rw [show n + (k + 1) = n + k + 1 by ring, pow_succ]
    ring
  rw [Finset.sum_congr rfl hH, Finset.sum_range_sub, hHdef]
  simp only [Nat.choose_eq_zero_of_lt (show n + 2 < n + 3 by omega), Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]

theorem brec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * ∑ k ∈ Finset.range (n + 2 + 1), ((((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℤ)) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ k ∈ Finset.range (n + 1 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) -
      ((n : ℤ) + 1) ^ 2 * ∑ k ∈ Finset.range (n + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) = 0 := by
  have e1 : ∑ k ∈ Finset.range (n + 1 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) = ∑ k ∈ Finset.range (n + 2 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ _ (n + 2), Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega)]
    simp
  have e0 : ∑ k ∈ Finset.range (n + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) = ∑ k ∈ Finset.range (n + 2 + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) := by
    rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
    simp
  set G : ℕ → ℤ := fun i : ℕ => (((n + 2).choose i : ℕ) : ℤ) ^ 2 * (((n + i).choose i : ℕ) : ℤ) * (i : ℤ) ^ 3 * ((i : ℤ) ^ 2 + (6 * (n : ℤ) + 7) * (i : ℤ) - (11 * (n : ℤ) + 15) * ((n : ℤ) + 2)) with hG
  have key : ((n : ℤ) + 1) * ((n : ℤ) + 2) ^ 2 * (((n : ℤ) + 2) ^ 2 * ∑ k ∈ Finset.range (n + 2 + 1), ((((n + 2).choose k : ℕ) : ℤ) ^ 2 * (((n + 2 + k).choose k : ℕ) : ℤ)) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ k ∈ Finset.range (n + 2 + 1), ((((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) -
      ((n : ℤ) + 1) ^ 2 * ∑ k ∈ Finset.range (n + 2 + 1), (((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ))) = ∑ k ∈ Finset.range (n + 2 + 1), (G (k + 1) - G k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hG]
    push_cast
    linear_combination zeil n k
  rw [Finset.sum_range_sub, hG] at key
  simp only [Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), Nat.cast_zero] at key
  rw [e1, e0]
  have hne : ((n : ℤ) + 1) * ((n : ℤ) + 2) ^ 2 ≠ 0 := by positivity
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [key]
  ring

theorem acol (i k : ℕ) (hk : k ≤ i) :
    ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((i - k).factorial : ℕ) : ℚ) =
      ((i.choose k : ℕ) : ℚ) * (((i + k).factorial : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ i + k by omega)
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
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 2 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + (k + 1) by omega)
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
    show n + 2 + k + 1 = (n + (k + 1)) + 1 + 1 by ring, Nat.factorial_succ (n + (k + 1) + 1), Nat.factorial_succ (n + (k + 1)),
    show n + 2 = n + 1 + 1 by ring, Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.factorial_succ k,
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
    let A : ℕ → ℚ := fun i => ∑ m ∈ Finset.range i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2
    let c : ℕ → ℕ → ℚ := fun i k => 2 * A i + ∑ m ∈ Finset.range k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)
    let F : ℕ → ℚ := fun i => ∑ k ∈ Finset.range (i + 1), a i k * c i k
    ((n : ℚ) + 2) ^ 2 * F (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * F (n + 1) - ((n : ℚ) + 1) ^ 2 * F n =
      ∑ k ∈ Finset.range (n + 3), (-1 : ℚ) ^ (n + k) * (-((((n + 2).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 2 + (6 * (n : ℚ) + 7) * ((k : ℚ) + 1) - (11 * (n : ℚ) + 15) * ((n : ℚ) + 2))) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 3 + (k : ℚ))) -
      2 * (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1).choose k : ℕ) : ℚ) / (((n : ℚ) + 2) * ((n : ℚ) + 2 + (k : ℚ))) +
      ((n : ℚ) + 1) ^ 2 * (2 * ((n.choose k : ℕ) : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 + (k : ℚ))) -
        2 * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))))) := by
  intro a A c F
  have ext : ∀ i, i ≤ n + 2 → F i = ∑ k ∈ Finset.range (n + 3), a i k * c i k := by
    intro i hi
    apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    simp only [a, Nat.choose_eq_zero_of_lt (show i < k by omega), Nat.cast_zero]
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
  have habel : ∑ k ∈ Finset.range (n + 3), c (n + 2) k * (G (k + 1) - G k) = -∑ k ∈ Finset.range (n + 3), G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k) := by
    have t : ∑ k ∈ Finset.range (n + 3), (c (n + 2) k * (G (k + 1) - G k) + G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k)) = 0 := by
      rw [Finset.sum_congr rfl (fun k _ => show c (n + 2) k * (G (k + 1) - G k) + G (k + 1) * (c (n + 2) (k + 1) - c (n + 2) k) = c (n + 2) (k + 1) * G (k + 1) - c (n + 2) k * G k by ring)]
      have tt := Finset.sum_range_sub (fun k => c (n + 2) k * G k) (n + 3)
      rw [tt]
      simp only [hG, Nat.choose_eq_zero_of_lt (show n + 2 < n + 3 by omega), Nat.cast_zero]
      ring
    rw [Finset.sum_add_distrib] at t
    linear_combination t
  rw [ext (n + 2) le_rfl, ext (n + 1) (by omega), ext n (by omega), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have split : ∑ k ∈ Finset.range (n + 3), (((n : ℚ) + 2) ^ 2 * (a (n + 2) k * c (n + 2) k) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (a (n + 1) k * c (n + 1) k) - ((n : ℚ) + 1) ^ 2 * (a n k * c n k)) =
      ∑ k ∈ Finset.range (n + 3), c (n + 2) k * (G (k + 1) - G k) + ∑ k ∈ Finset.range (n + 3), ((11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * a (n + 1) k * (c (n + 2) k - c (n + 1) k) + ((n : ℚ) + 1) ^ 2 * a n k * (c (n + 2) k - c n k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination c (n + 2) k * hz k
  have hc : ∀ i k, k ≤ i → c (i + 1) k - c i k = 2 * (-1 : ℚ) ^ (i + k) * (((k).factorial : ℕ) : ℚ) ^ 2 * (((i - k).factorial : ℕ) : ℚ) / ((((i : ℕ) : ℚ) + 1) * (((i + 1 + k).factorial : ℕ) : ℚ)) := by
    intro i k hk
    have h := cdiff i k hk
    simp only [c, A, show ∀ m, i + 1 - m - 1 = i - m from fun m => by omega]
    exact h
  rw [split, habel, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have he2 : c (n + 2) (k + 1) - c (n + 2) k = (-1 : ℚ) ^ (n + 2 + k) * ((k.factorial : ℕ) : ℚ) ^ 2 * (((n + 2 - k - 1).factorial : ℕ) : ℚ) / (((n + 2 + k + 1).factorial : ℕ) : ℚ) := by
    simp only [c, Finset.sum_range_succ]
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
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by ring, Nat.factorial_succ (n + 1 + k)]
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
    rw [show n + 1 + k = (n + k) + 1 by ring, Nat.factorial_succ (n + k)]
    have hf : (((n + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have T0a : k ≤ n → a n k * (c (n + 2) k - c (n + 1) k) = 2 * (-1 : ℚ) ^ (n + 1 + k) * ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) / (((n : ℚ) + 2) * ((n : ℚ) + 1 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ))) := by
    intro hk1
    have h := acol n k hk1
    rw [hc (n + 1) k (by omega)]
    simp only [a]
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ (n - k)]
    linear_combination (norm := skip) (2 * (-1 : ℚ) ^ (n + 1 + k) * ((((n - k : ℕ) : ℚ)) + 1) / ((((n + 1 : ℕ) : ℚ) + 1) * (((n + 1 + 1 + k).factorial : ℕ) : ℚ))) * h
    rw [show n + 1 + 1 + k = (n + k) + 1 + 1 by ring, Nat.factorial_succ (n + k + 1), Nat.factorial_succ (n + k)]
    have hf : (((n + k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast [Nat.cast_sub hk1]
    field_simp
    ring
  rcases (show k ≤ n ∨ k = n + 1 ∨ k = n + 2 by omega) with h | rfl | rfl
  · linear_combination -(TG (by omega)) + (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * T1 (by omega) + ((n : ℚ) + 1) ^ 2 * (T0a h + T0b h)
  · have a0 : a n (n + 1) = 0 := by simp only [a, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]; ring
    rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
    linear_combination -(TG (by omega)) + (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * T1 (by omega) + ((n : ℚ) + 1) ^ 2 * (c (n + 2) (n + 1) - c n (n + 1)) * a0
  · have a0 : a n (n + 2) = 0 := by simp only [a, Nat.choose_eq_zero_of_lt (show n < n + 2 by omega)]; ring
    have a1 : a (n + 1) (n + 2) = 0 := by simp only [a, Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega)]; ring
    have g0 : G (n + 2 + 1) = 0 := by simp [hG]
    rw [Nat.choose_eq_zero_of_lt (show n < n + 2 by omega), Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), a0, a1, g0]
    push_cast
    ring

theorem pr1 (i m k : ℕ) (h : m + 1 ≤ k) :
    (∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) + j + 1)) * (((i + m + 1).factorial : ℕ) : ℚ) = (((i + k).factorial : ℕ) : ℚ) := by
  induction k, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.prod_empty, one_mul, show i + m + 1 = i + (m + 1) by ring]
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, show i + (k + 1) = (i + k) + 1 by ring, Nat.factorial_succ (i + k)]
    push_cast
    rw [← ih]
    ring

theorem pr2 (i m k : ℕ) (h : m + 1 ≤ k) (hk : k ≤ i) :
    (∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) - j)) * (((i - k).factorial : ℕ) : ℚ) = (((i - m - 1).factorial : ℕ) : ℚ) := by
  induction k, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.prod_empty, one_mul, show i - (m + 1) = i - m - 1 by omega]
  | succ k hk0 ih =>
    rw [Finset.prod_Ico_succ_top hk0, ← ih (by omega), show i - k = (i - (k + 1)) + 1 by omega, Nat.factorial_succ (i - (k + 1)),
      show i - (k + 1) + 1 = i - k by omega]
    push_cast [Nat.cast_sub (show k ≤ i by omega)]
    ring

theorem pr3 (k N : ℕ) (h : k ≤ N) :
    (∏ t ∈ Finset.Ico k N, ((t : ℚ) + 1)) * ((k.factorial : ℕ) : ℚ) = ((N.factorial : ℕ) : ℚ) := by
  induction N, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.prod_empty, one_mul]
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, Nat.factorial_succ N]
    push_cast
    rw [← ih]
    ring

theorem bterm (N i k m : ℕ) (hm : m + 1 ≤ k) (hk : k ≤ i) (hi : i ≤ N) :
    ((N.factorial : ℕ) : ℚ) ^ 2 * ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * ((((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)) =
      ((i.choose k : ℕ) : ℚ) * (∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) + j + 1)) * (∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) - j)) * (∏ t ∈ Finset.Ico k N, ((t : ℚ) + 1)) ^ 2 := by
  have hY : (((i + m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_div_assoc', div_eq_iff hY]
  have h1 := pr1 i m k hm
  have h2 := pr2 i m k hm hk
  have h3 := pr3 k N (by omega)
  have ha : ((i.choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * (((i - k).factorial : ℕ) : ℚ) = ((i.factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hb0 := Nat.choose_mul_factorial_mul_factorial (show k ≤ i + k by omega)
  rw [show i + k - k = i by omega] at hb0
  have hb : (((i + k).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * ((i.factorial : ℕ) : ℚ) = (((i + k).factorial : ℕ) : ℚ) := by
    exact_mod_cast hb0
  set R := ∏ t ∈ Finset.Ico k N, ((t : ℚ) + 1)
  set P1 := ∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) + j + 1)
  set P2 := ∏ j ∈ Finset.Ico (m + 1) k, ((i : ℚ) - j)
  set C := ((i.choose k : ℕ) : ℚ)
  set C' := (((i + k).choose k : ℕ) : ℚ)
  set Fk := ((k.factorial : ℕ) : ℚ)
  set Nf := ((N.factorial : ℕ) : ℚ)
  set X := (((i - m - 1).factorial : ℕ) : ℚ)
  linear_combination (-(R * Fk + Nf) * C ^ 2 * C' * X) * h3 - R ^ 2 * Fk ^ 2 * C ^ 2 * C' * h2 + R ^ 2 * C * C' * Fk * P2 * ha +
    R ^ 2 * C * P2 * hb - R ^ 2 * C * P2 * h1

theorem h2int (n : ℕ) :
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let E : ℕ → ℤ := fun i => ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ Finset.range k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ Finset.Ico k (n + 2), ((t : ℤ) + 1)) ^ 2
    ((n : ℤ) + 2) ^ 2 * E (n + 2) - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * E (n + 1) - ((n : ℤ) + 1) ^ 2 * E n =
      2 * (-1) ^ n * (((n + 2).factorial : ℕ) : ℤ) ^ 2 * (B (n + 2) - B n) := by
  intro B E
  apply Int.cast_injective (α := ℚ)
  obtain ⟨Dq, hDq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ Finset.range (i + 1), (((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ)) * ∑ m ∈ Finset.range k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨Aq, hAq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ m ∈ Finset.range i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨Fq, hFq⟩ : ∃ f : ℕ → ℚ, f = fun i : ℕ => ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℚ) ^ 2 * (((i + k).choose k : ℕ) : ℚ) * (2 * (∑ m ∈ Finset.range i, (-1 : ℚ) ^ m / ((m : ℚ) + 1) ^ 2) + ∑ m ∈ Finset.range k, (-1 : ℚ) ^ (i + m) * ((m.factorial : ℕ) : ℚ) ^ 2 * (((i - m - 1).factorial : ℕ) : ℚ) / (((i + m + 1).factorial : ℕ) : ℚ)) := ⟨_, rfl⟩
  have hasm : ((n : ℚ) + 2) ^ 2 * Fq (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * Fq (n + 1) - ((n : ℚ) + 1) ^ 2 * Fq n = 0 := by
    rw [hFq, ← stele n]
    exact assembly n
  have hF : ∀ i, Fq i = 2 * Aq i * Bq i + Dq i := by
    intro i
    rw [hFq, hAq, hBq, hDq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hLB : ((n : ℚ) + 2) ^ 2 * Bq (n + 2) - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * Bq (n + 1) - ((n : ℚ) + 1) ^ 2 * Bq n = 0 := by
    have h := congrArg (Int.cast : ℤ → ℚ) (brec n)
    push_cast at h
    rw [hBq]
    dsimp only
    linear_combination h
  have hA2 : ((n : ℚ) + 2) ^ 2 * (Aq (n + 2) - Aq (n + 1)) = (-1 : ℚ) ^ (n + 1) := by
    rw [hAq]
    simp only [Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]
    push_cast
    field_simp
    ring
  have hA1 : ((n : ℚ) + 1) ^ 2 * (Aq (n + 1) - Aq n) = (-1 : ℚ) ^ n := by
    rw [hAq]
    simp only [Finset.sum_range_succ _ n, add_sub_cancel_left]
    field_simp
  have Nf : ∀ i, i ≤ n + 2 → ((E i : ℤ) : ℚ) = ((((n + 2).factorial : ℕ) : ℚ)) ^ 2 * Dq i := by
    intro i hi
    rw [hDq]
    simp only [E]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.prod_mul_distrib]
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

end

-- ===== from P726U3Alt.lean =====
section

/-! U3 support: the alternating form of the Apery numbers,
sum over l of (-1)^l C(n+l,l)^2 C(n,l) = (-1)^n b(n), via a Zeilberger certificate. -/

namespace OMA.P726U3

theorem az_le (j l : ℕ) :
    ((((j + l : ℕ) : ℚ) + 2) ^ 2 * (((j + l + 2 + l).choose l : ℕ) : ℚ) ^ 2 * (((j + l + 2).choose l : ℕ) : ℚ) +
      (11 * (((j + l : ℕ) : ℚ) + 1) ^ 2 + 11 * (((j + l : ℕ) : ℚ) + 1) + 3) * (((j + l + 1 + l).choose l : ℕ) : ℚ) ^ 2 * (((j + l + 1).choose l : ℕ) : ℚ) -
      (((j + l : ℕ) : ℚ) + 1) ^ 2 * (((j + l + l).choose l : ℕ) : ℚ) ^ 2 * (((j + l).choose l : ℕ) : ℚ)) *
      ((((j + l : ℕ) : ℚ) + 1) ^ 2 * (((j + l : ℕ) : ℚ) + 2)) =
    -(((l : ℚ) + 1) ^ 3 * (((l : ℚ) + 1) ^ 2 - 6 * ((l : ℚ) + 1) * ((j + l : ℕ) : ℚ) - 11 * ((l : ℚ) + 1) - 11 * ((j + l : ℕ) : ℚ) ^ 2 - 29 * ((j + l : ℕ) : ℚ) - 18) *
        (((j + l + (l + 1)).choose (l + 1) : ℕ) : ℚ) ^ 2 * (((j + l + 2).choose (l + 1) : ℕ) : ℚ)) -
      (l : ℚ) ^ 3 * ((l : ℚ) ^ 2 - 6 * (l : ℚ) * ((j + l : ℕ) : ℚ) - 11 * (l : ℚ) - 11 * ((j + l : ℕ) : ℚ) ^ 2 - 29 * ((j + l : ℕ) : ℚ) - 18) *
        (((j + l + l).choose l : ℕ) : ℚ) ^ 2 * (((j + l + 2).choose l : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_succ_eq (j + l) l
  have h2 := Nat.choose_mul_succ_eq (j + l + 1) l
  have h3 := Nat.choose_succ_right_eq (j + l + 2) l
  have h4 := Nat.choose_mul_succ_eq (j + 2 * l) l
  have h5 := Nat.choose_mul_succ_eq (j + 2 * l + 1) l
  have h6 := Nat.add_one_mul_choose_eq (j + 2 * l) l
  rw [show j + l + 1 - l = j + 1 by omega] at h1
  rw [show j + l + 1 + 1 - l = j + 2 by omega, show j + l + 1 + 1 = j + l + 2 by omega] at h2
  rw [show j + l + 2 - l = j + 2 by omega] at h3
  rw [show j + 2 * l + 1 - l = j + l + 1 by omega] at h4
  rw [show j + 2 * l + 1 + 1 - l = j + l + 2 by omega, show j + 2 * l + 1 + 1 = j + 2 * l + 2 by omega] at h5
  have q1 : (((j + l).choose l : ℕ) : ℚ) * ((j : ℚ) + l + 1) = (((j + l + 1).choose l : ℕ) : ℚ) * ((j : ℚ) + 1) := by exact_mod_cast h1
  have q2 : (((j + l + 1).choose l : ℕ) : ℚ) * ((j : ℚ) + l + 2) = (((j + l + 2).choose l : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h2
  have q3 : (((j + l + 2).choose (l + 1) : ℕ) : ℚ) * ((l : ℚ) + 1) = (((j + l + 2).choose l : ℕ) : ℚ) * ((j : ℚ) + 2) := by exact_mod_cast h3
  have q4 : (((j + 2 * l).choose l : ℕ) : ℚ) * ((j : ℚ) + 2 * l + 1) = (((j + 2 * l + 1).choose l : ℕ) : ℚ) * ((j : ℚ) + l + 1) := by exact_mod_cast h4
  have q5 : (((j + 2 * l + 1).choose l : ℕ) : ℚ) * ((j : ℚ) + 2 * l + 2) = (((j + 2 * l + 2).choose l : ℕ) : ℚ) * ((j : ℚ) + l + 2) := by exact_mod_cast h5
  have q6 : ((j : ℚ) + 2 * l + 1) * (((j + 2 * l).choose l : ℕ) : ℚ) = (((j + 2 * l + 1).choose (l + 1) : ℕ) : ℚ) * ((l : ℚ) + 1) := by exact_mod_cast h6
  have pj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have pj2 : (j : ℚ) + 2 ≠ 0 := by positivity
  have pl1 : (l : ℚ) + 1 ≠ 0 := by positivity
  have pjl1 : (j : ℚ) + l + 1 ≠ 0 := by positivity
  have pjl2 : (j : ℚ) + l + 2 ≠ 0 := by positivity
  rw [show j + l + 2 + l = j + 2 * l + 2 by ring, show j + l + 1 + l = j + 2 * l + 1 by ring,
    show j + l + l = j + 2 * l by ring, show j + l + (l + 1) = j + 2 * l + 1 by ring]
  set X := (((j + l).choose l : ℕ) : ℚ)
  set Y := (((j + 2 * l).choose l : ℕ) : ℚ)
  have e1 : (((j + l + 1).choose l : ℕ) : ℚ) = X * ((j : ℚ) + l + 1) / ((j : ℚ) + 1) := by
    rw [eq_div_iff pj1]; linarith
  have e2 : (((j + l + 2).choose l : ℕ) : ℚ) = X * ((j : ℚ) + l + 1) / ((j : ℚ) + 1) * ((j : ℚ) + l + 2) / ((j : ℚ) + 2) := by
    rw [eq_div_iff pj2, ← e1]; linarith
  have e3 : (((j + l + 2).choose (l + 1) : ℕ) : ℚ) = X * ((j : ℚ) + l + 1) / ((j : ℚ) + 1) * ((j : ℚ) + l + 2) / ((j : ℚ) + 2) * ((j : ℚ) + 2) / ((l : ℚ) + 1) := by
    rw [eq_div_iff pl1, ← e2]; linarith
  have e4 : (((j + 2 * l + 1).choose l : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * l + 1) / ((j : ℚ) + l + 1) := by
    rw [eq_div_iff pjl1]; linarith
  have e5 : (((j + 2 * l + 2).choose l : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * l + 1) / ((j : ℚ) + l + 1) * ((j : ℚ) + 2 * l + 2) / ((j : ℚ) + l + 2) := by
    rw [eq_div_iff pjl2, ← e4]; linarith
  have e6 : (((j + 2 * l + 1).choose (l + 1) : ℕ) : ℚ) = Y * ((j : ℚ) + 2 * l + 1) / ((l : ℚ) + 1) := by
    rw [eq_div_iff pl1]; linarith
  rw [e3, e2, e1, e5, e4, e6]
  push_cast
  field_simp
  ring

theorem alt_q (n l : ℕ) :
    ((((n : ℚ) + 2) ^ 2 * (((n + 2 + l).choose l : ℕ) : ℚ) ^ 2 * (((n + 2).choose l : ℕ) : ℚ) +
      (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((n + 1 + l).choose l : ℕ) : ℚ) ^ 2 * (((n + 1).choose l : ℕ) : ℚ) -
      ((n : ℚ) + 1) ^ 2 * (((n + l).choose l : ℕ) : ℚ) ^ 2 * ((n.choose l : ℕ) : ℚ)) * (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 2))) =
    -(((l : ℚ) + 1) ^ 3 * (((l : ℚ) + 1) ^ 2 - 6 * ((l : ℚ) + 1) * (n : ℚ) - 11 * ((l : ℚ) + 1) - 11 * (n : ℚ) ^ 2 - 29 * (n : ℚ) - 18) *
        (((n + (l + 1)).choose (l + 1) : ℕ) : ℚ) ^ 2 * (((n + 2).choose (l + 1) : ℕ) : ℚ)) -
      (l : ℚ) ^ 3 * ((l : ℚ) ^ 2 - 6 * (l : ℚ) * (n : ℚ) - 11 * (l : ℚ) - 11 * (n : ℚ) ^ 2 - 29 * (n : ℚ) - 18) *
        (((n + l).choose l : ℕ) : ℚ) ^ 2 * (((n + 2).choose l : ℕ) : ℚ) := by
  by_cases hk : l ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + l := ⟨n - l, by omega⟩
    exact az_le j l
  have pn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have pn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have s1 := Nat.choose_succ_right_eq (2 * n + 2) (n + 1)
  have s2 := Nat.choose_mul_succ_eq (2 * n + 2) (n + 1)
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
  rcases (show l = n + 1 ∨ l = n + 2 ∨ n + 3 ≤ l by omega) with h | h | h
  · subst h
    have s0 := Nat.add_one_mul_choose_eq (2 * n + 1) n
    have q0 : (2 * (n : ℚ) + 1 + 1) * (((2 * n + 1).choose n : ℕ) : ℚ) = V * ((n : ℚ) + 1) := by
      rw [hV]; exact_mod_cast s0
    have eW : (((2 * n + 1).choose n : ℕ) : ℚ) = V / 2 := by
      rw [eq_div_iff (by norm_num)]
      apply mul_left_cancel₀ pn1
      linear_combination q0
    have c1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
    have c2 : (n + 2).choose (n + 1 + 1) = 1 := Nat.choose_self _
    rw [show n + 2 + (n + 1) = 2 * n + 3 by ring, show n + 1 + (n + 1) = 2 * n + 2 by ring,
      show n + (n + 1 + 1) = 2 * n + 2 by ring, show n + (n + 1) = 2 * n + 1 by ring,
      Nat.choose_succ_self, Nat.choose_self, c1, c2, Nat.choose_symm_half,
      show n + 1 + 1 = n + 2 by ring, eU, eT, eW]
    push_cast
    field_simp
    ring
  · subst h
    have s3 := Nat.add_one_mul_choose_eq (2 * n + 3) (n + 1)
    have q3 : (2 * (n : ℚ) + 3 + 1) * (((2 * n + 3).choose (n + 1) : ℕ) : ℚ) = (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      exact_mod_cast s3
    have eR : (((2 * n + 4).choose (n + 2) : ℕ) : ℚ) = (2 * (n : ℚ) + 4) * (V * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2)) / ((n : ℚ) + 2) := by
      rw [eq_div_iff pn2, ← eT]; linear_combination -q3
    rw [Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega), Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), Nat.choose_self,
      show n + 2 + (n + 2) = 2 * n + 4 by ring, show n + (n + 2) = 2 * n + 2 by ring, eR, eU]
    push_cast
    field_simp
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n + 2 < l by omega), Nat.choose_eq_zero_of_lt (show n + 1 < l by omega),
      Nat.choose_eq_zero_of_lt (show n < l by omega), Nat.choose_eq_zero_of_lt (show n + 2 < l + 1 by omega)]
    push_cast
    ring

theorem alt_z (n l : ℕ) :
    ((((n : ℤ) + 2) ^ 2 * (((n + 2 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 2).choose l : ℕ) : ℤ) +
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) -
      ((n : ℤ) + 1) ^ 2 * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ)) * (((n : ℤ) + 1) ^ 2 * ((n : ℤ) + 2))) =
    -(((l : ℤ) + 1) ^ 3 * (((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) * (n : ℤ) - 11 * ((l : ℤ) + 1) - 11 * (n : ℤ) ^ 2 - 29 * (n : ℤ) - 18) *
        (((n + (l + 1)).choose (l + 1) : ℕ) : ℤ) ^ 2 * (((n + 2).choose (l + 1) : ℕ) : ℤ)) -
      (l : ℤ) ^ 3 * ((l : ℤ) ^ 2 - 6 * (l : ℤ) * (n : ℤ) - 11 * (l : ℤ) - 11 * (n : ℤ) ^ 2 - 29 * (n : ℤ) - 18) *
        (((n + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 2).choose l : ℕ) : ℤ) := by
  have h := alt_q n l
  exact_mod_cast h

theorem arec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + 2 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 2).choose l : ℕ) : ℤ) +
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ l ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ l * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) -
      ((n : ℤ) + 1) ^ 2 * ∑ l ∈ Finset.range (n + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ) = 0 := by
  have e1 : ∑ l ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ l * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) =
      ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ _ (n + 2), Nat.choose_eq_zero_of_lt (show n + 1 < n + 2 by omega)]
    simp
  have e0 : ∑ l ∈ Finset.range (n + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ) =
      ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
    simp
  set G : ℕ → ℤ := fun i : ℕ => (-1 : ℤ) ^ i * ((i : ℤ) ^ 3 * ((i : ℤ) ^ 2 - 6 * (i : ℤ) * (n : ℤ) - 11 * (i : ℤ) - 11 * (n : ℤ) ^ 2 - 29 * (n : ℤ) - 18) *
        (((n + i).choose i : ℕ) : ℤ) ^ 2 * (((n + 2).choose i : ℕ) : ℤ)) with hG
  have key : (((n : ℤ) + 1) ^ 2 * ((n : ℤ) + 2)) * (((n : ℤ) + 2) ^ 2 * ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + 2 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 2).choose l : ℕ) : ℤ) +
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) -
      ((n : ℤ) + 1) ^ 2 * ∑ l ∈ Finset.range (n + 2 + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ)) =
      ∑ l ∈ Finset.range (n + 2 + 1), (G (l + 1) - G l) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hG]
    push_cast
    linear_combination (-1 : ℤ) ^ l * alt_z n l
  rw [Finset.sum_range_sub, hG] at key
  simp only [Nat.choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega), CharP.cast_eq_zero,
    mul_zero, zero_mul, zero_pow (show 3 ≠ 0 by norm_num), sub_zero] at key
  rw [e1, e0]
  have hne : ((n : ℤ) + 1) ^ 2 * ((n : ℤ) + 2) ≠ 0 := by positivity
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [key]

theorem alt_pair (n : ℕ) :
    (∑ l ∈ Finset.range (n + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ) =
      (-1 : ℤ) ^ n * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) ∧
    (∑ l ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ l * (((n + 1 + l).choose l : ℕ) : ℤ) ^ 2 * (((n + 1).choose l : ℕ) : ℤ) =
      (-1 : ℤ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1 + 1), (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hne : ((n : ℤ) + 2) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have a := arec n
    have b := OMA.P726Zeil.brec n
    rw [show n + 1 + 1 = n + 2 by ring]
    rw [show n + 1 + 1 = n + 2 by ring] at ih
    linear_combination a - (-1 : ℤ) ^ n * b - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * ih.2 + ((n : ℤ) + 1) ^ 2 * ih.1

/-- The alternating form of the Apery numbers. -/
theorem alt (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℤ) ^ l * (((n + l).choose l : ℕ) : ℤ) ^ 2 * ((n.choose l : ℕ) : ℤ) =
      (-1 : ℤ) ^ n * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  (alt_pair n).1

end OMA.P726U3

end

-- ===== from P726U3Top.lean =====
section

/-! U3 support: the top-level reduction. U3 follows from two vanishing statements over ZMod p
(the critical sums of the polynomials Pbar and Mbar), through the alternating identity and the
Taylor step at p (Step 1 of the paper proof). -/

namespace OMA.P726U3
open Polynomial Finset OMA.S_oeis_a362726

def U3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) = 0

section gen
variable (R : Type*) [CommRing R]

noncomputable def Dp (k : ℕ) : R[X] := ∏ i ∈ range k, (X - C (i : R))
noncomputable def Ap (k : ℕ) : R[X] := ∏ i ∈ range k, (X + C ((i : R) + 1))
noncomputable def Bc (w : R) (k : ℕ) : R[X] := C w * Dp R k ^ 2 * Ap R k
noncomputable def As (w : ℕ → R) (K : ℕ) : R[X] := ∑ k ∈ range K, Bc R (w k) k

end gen

theorem eval_Dp {R : Type*} [CommRing R] (k : ℕ) (x : R) : (Dp R k).eval x = ∏ i ∈ range k, (x - i) := by
  simp [Dp, eval_prod]

theorem eval_Ap {R : Type*} [CommRing R] (k : ℕ) (x : R) : (Ap R k).eval x = ∏ i ∈ range k, (x + ((i : R) + 1)) := by
  simp [Ap, eval_prod]

theorem prod_desc {R : Type*} [CommRing R] (s k : ℕ) :
    ∏ i ∈ range k, ((s : R) - i) = ((k.factorial * s.choose k : ℕ) : R) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge s k with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring

theorem prod_asc {R : Type*} [CommRing R] (s k : ℕ) :
    ∏ i ∈ range k, ((s : R) + ((i : R) + 1)) = ((k.factorial * (s + k).choose k : ℕ) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h := Nat.add_one_mul_choose_eq (s + k) k
    have h' := congrArg (Nat.cast : ℕ → R) h
    push_cast at h'
    rw [show s + (k + 1) = s + k + 1 by ring, Nat.factorial_succ]
    push_cast at h' ⊢
    linear_combination ((k.factorial : ℕ) : R) * h'

theorem eval_B_nat {R : Type*} [CommRing R] (w : R) (k s : ℕ) (hw : ((k.factorial : ℕ) : R) ^ 3 * w = 1) :
    (Bc R w k).eval (s : R) = ((s.choose k : ℕ) : R) ^ 2 * (((s + k).choose k : ℕ) : R) := by
  rw [Bc, eval_mul, eval_mul, eval_pow, eval_C, eval_Dp, eval_Ap, prod_desc, prod_asc]
  push_cast
  linear_combination (((s.choose k : ℕ) : R) ^ 2 * (((s + k).choose k : ℕ) : R)) * hw

theorem eval_B_neg {R : Type*} [CommRing R] (w : R) (k s : ℕ) (hw : ((k.factorial : ℕ) : R) ^ 3 * w = 1) :
    (Bc R w k).eval (-1 - (s : R)) = (-1) ^ k * ((((s + k).choose k : ℕ) : R) ^ 2 * ((s.choose k : ℕ) : R)) := by
  have hm : ((-1 : R) ^ k) = ∏ _i ∈ range k, (-1 : R) := by simp
  have h1 : ∏ i ∈ range k, ((-1 - (s : R)) - i) = (-1) ^ k * ∏ i ∈ range k, ((s : R) + ((i : R) + 1)) := by
    rw [hm, ← prod_mul_distrib]; exact prod_congr rfl (fun i _ => by ring)
  have h2 : ∏ i ∈ range k, ((-1 - (s : R)) + ((i : R) + 1)) = (-1) ^ k * ∏ i ∈ range k, ((s : R) - i) := by
    rw [hm, ← prod_mul_distrib]; exact prod_congr rfl (fun i _ => by ring)
  have hs : ((-1 : R) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [Bc, eval_mul, eval_mul, eval_pow, eval_C, eval_Dp, eval_Ap, h1, h2, prod_desc, prod_asc]
  push_cast
  linear_combination ((-1 : R) ^ k) ^ 3 * (((s + k).choose k : ℕ) : R) ^ 2 * ((s.choose k : ℕ) : R) * hw +
    (-1 : R) ^ k * (((s + k).choose k : ℕ) : R) ^ 2 * ((s.choose k : ℕ) : R) * hs

theorem As_nat {R : Type*} [CommRing R] (w : ℕ → R) (K s : ℕ) (hs : s < K)
    (hw : ∀ k, k < K → ((k.factorial : ℕ) : R) ^ 3 * w k = 1) :
    (As R w K).eval (s : R) = ((∑ k ∈ range (s + 1), ((s.choose k : ℕ) : ℤ) ^ 2 * (((s + k).choose k : ℕ) : ℤ) : ℤ) : R) := by
  have hsub : range (s + 1) ⊆ range K := fun x hx => by simp only [mem_range] at hx ⊢; omega
  have key : ∑ k ∈ range (s + 1), (Bc R (w k) k).eval (s : R) = ∑ k ∈ range K, (Bc R (w k) k).eval (s : R) := by
    apply Finset.sum_subset hsub
    intro k hk hk'
    rw [mem_range] at hk hk'
    rw [eval_B_nat _ _ _ (hw k hk), Nat.choose_eq_zero_of_lt (show s < k by omega)]
    simp
  rw [As, eval_finsetSum, ← key]
  push_cast
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [eval_B_nat _ _ _ (hw k (by omega))]

theorem As_neg {R : Type*} [CommRing R] (w : ℕ → R) (K s : ℕ) (hs : s < K)
    (hw : ∀ k, k < K → ((k.factorial : ℕ) : R) ^ 3 * w k = 1) :
    (As R w K).eval (-1 - (s : R)) =
      (((-1) ^ s * ∑ k ∈ range (s + 1), ((s.choose k : ℕ) : ℤ) ^ 2 * (((s + k).choose k : ℕ) : ℤ) : ℤ) : R) := by
  have hsub : range (s + 1) ⊆ range K := fun x hx => by simp only [mem_range] at hx ⊢; omega
  have key : ∑ k ∈ range (s + 1), (Bc R (w k) k).eval (-1 - (s : R)) = ∑ k ∈ range K, (Bc R (w k) k).eval (-1 - (s : R)) := by
    apply Finset.sum_subset hsub
    intro k hk hk'
    rw [mem_range] at hk hk'
    rw [eval_B_neg _ _ _ (hw k hk), Nat.choose_eq_zero_of_lt (show s < k by omega)]
    simp
  rw [As, eval_finsetSum, ← key, ← alt s]
  push_cast
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [eval_B_neg _ _ _ (hw k (by omega))]
  ring

/-- Step 1: the Taylor step at p. -/
theorem step1 {R : Type*} [CommRing R] (P : R) (hP3 : P ^ 3 = 0) (n : ℕ) (hn : (n : R) = P) (i : ℕ → R)
    (hi : ∀ s, 1 ≤ s → s < n → (s : R) * i s = 1) (F : R[X]) :
    P * ∑ s ∈ Ico 1 n, (F.eval (s : R) + F.eval (-(s : R))) * i s ^ 3 =
      P ^ 2 * ∑ s ∈ Ico 1 n, (F.derivative.eval (s : R) * i s ^ 3 - 3 * F.eval (s : R) * i s ^ 4) := by
  have hr : ∑ s ∈ Ico 1 n, F.eval (-(s : R)) * i s ^ 3 = ∑ t ∈ Ico 1 n, F.eval (-((n - t : ℕ) : R)) * i (n - t) ^ 3 := by
    have := Finset.sum_Ico_reflect (fun s => F.eval (-(s : R)) * i s ^ 3) 1 (show n ≤ n + 1 by omega)
    rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at this
    exact this.symm
  have hj : ∀ t ∈ Ico 1 n, F.eval (-((n - t : ℕ) : R)) * i (n - t) ^ 3 =
      F.eval ((t : R) + -P) * (-(i t + P * i t ^ 2 + P ^ 2 * i t ^ 3)) ^ 3 := by
    intro t ht
    simp only [mem_Ico] at ht
    have e1 : ((n - t : ℕ) : R) = P - t := by rw [Nat.cast_sub (by omega), hn]
    have u1 := hi (n - t) (by omega) (by omega)
    have u2 := hi t ht.1 ht.2
    rw [e1] at u1
    have e2 : i (n - t) = -(i t + P * i t ^ 2 + P ^ 2 * i t ^ 3) := by
      linear_combination (-(i t + P * i t ^ 2 + P ^ 2 * i t ^ 3)) * u1 - i (n - t) * (1 + P * i t + P ^ 2 * i t ^ 2) * u2 +
        i (n - t) * i t ^ 3 * hP3
    rw [e1, e2, show -(P - (t : R)) = (t : R) + -P by ring]
  rw [Finset.sum_congr rfl hj] at hr
  rw [show ∑ s ∈ Ico 1 n, (F.eval (s : R) + F.eval (-(s : R))) * i s ^ 3 =
      ∑ s ∈ Ico 1 n, F.eval (s : R) * i s ^ 3 + ∑ s ∈ Ico 1 n, F.eval (-(s : R)) * i s ^ 3 by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring), hr, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨k, hk⟩ := F.binomExpansion (t : R) (-P)
  rw [hk]
  linear_combination (-6 * F.eval (t : R) * i t ^ 5 + 3 * F.derivative.eval (t : R) * i t ^ 4 - P ^ 6 * i t ^ 9 * k +
    P ^ 5 * (F.derivative.eval (t : R) * i t ^ 9 - 3 * i t ^ 8 * k) + P ^ 4 * (-F.eval (t : R) * i t ^ 9 + 3 * F.derivative.eval (t : R) * i t ^ 8 - 6 * i t ^ 7 * k) +
    P ^ 3 * (-3 * F.eval (t : R) * i t ^ 8 + 6 * F.derivative.eval (t : R) * i t ^ 7 - 7 * i t ^ 6 * k) +
    P ^ 2 * (-6 * F.eval (t : R) * i t ^ 7 + 7 * F.derivative.eval (t : R) * i t ^ 6 - 6 * i t ^ 5 * k) +
    P * (-7 * F.eval (t : R) * i t ^ 6 + 6 * F.derivative.eval (t : R) * i t ^ 5 - 3 * i t ^ 4 * k) - i t ^ 3 * k) * hP3

theorem kill_up (p : ℕ) (hd : p ∣ p ^ 3) (z : ZMod (p ^ 3)) [NeZero (p ^ 3)]
    (h : ZMod.castHom hd (ZMod p) z = 0) : (p : ZMod (p ^ 3)) ^ 2 * z = 0 := by
  rw [← ZMod.natCast_zmod_val z] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hm]
  push_cast
  rw [show (p : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) = (p : ZMod (p ^ 3)) ^ 3 * m by ring,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem As_congr {R : Type*} [CommRing R] (w w' : ℕ → R) (K : ℕ) (h : ∀ k, k < K → w k = w' k) :
    As R w K = As R w' K := by
  unfold As
  exact Finset.sum_congr rfl (fun k hk => by rw [h k (mem_range.mp hk)])

theorem map_As {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : ℕ → R) (K : ℕ) :
    (As R w K).map φ = As S (fun k => φ (w k)) K := by
  simp [As, Bc, Dp, Ap, Polynomial.map_sum, Polynomial.map_prod]

noncomputable def wb (p k : ℕ) : ZMod p := (((k.factorial : ℕ) : ZMod p)⁻¹) ^ 3
noncomputable def Ab (p : ℕ) : (ZMod p)[X] := As (ZMod p) (wb p) p
noncomputable def Pbar (p : ℕ) : (ZMod p)[X] := Ab p * (Ab p).comp (-1 - X)
noncomputable def Mbar (p : ℕ) : (ZMod p)[X] := Ab p * (Ab p).comp (-X)
noncomputable def Crit (p : ℕ) (G : (ZMod p)[X]) : ZMod p :=
  ∑ s ∈ range p, ((s : ZMod p)⁻¹) ^ 4 * ((s : ZMod p) * G.derivative.eval (s : ZMod p) - 3 * G.eval (s : ZMod p))

theorem crit_lin (p : ℕ) (G H : (ZMod p)[X]) : Crit p (C 4 * G - C 3 * H) = 4 * Crit p G - 3 * Crit p H := by
  unfold Crit
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
  ring

theorem crit_Ico (p : ℕ) [Fact p.Prime] (G : (ZMod p)[X]) :
    Crit p G = ∑ s ∈ Ico 1 p, (G.derivative.eval (s : ZMod p) * ((s : ZMod p)⁻¹) ^ 3 - 3 * G.eval (s : ZMod p) * ((s : ZMod p)⁻¹) ^ 4) := by
  have hp := (Fact.out : p.Prime)
  unfold Crit
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [Nat.cast_zero, inv_zero, zero_pow (show 4 ≠ 0 by norm_num), zero_mul, zero_add, zero_add]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mem_Ico] at hs
  have hs0 : (s : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  linear_combination (G.derivative.eval (s : ZMod p) * ((s : ZMod p)⁻¹) ^ 3) * inv_mul_cancel₀ hs0

theorem u3_of_crit (h : ∀ p, p.Prime → 7 ≤ p → Crit p (Pbar p) = 0 ∧ Crit p (Mbar p) = 0) : U3 := by
  intro p hp h7 q B b i c
  have hNZ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hP3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu : ∀ k, ¬ p ∣ k → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k hk =>
    OMA.SisterS2Lemmas.unit_inv p k hp hk
  have hcast : ∀ k, ¬ p ∣ k → ZMod.castHom hd (ZMod p) ((k : ZMod (p ^ 3))⁻¹) = (k : ZMod p)⁻¹ := by
    intro k hk
    have := congrArg (ZMod.castHom hd (ZMod p)) (hu k hk)
    rw [map_mul, map_one, map_natCast] at this
    exact eq_inv_of_mul_eq_one_right this
  set w : ℕ → ZMod (p ^ 3) := fun k => (((k.factorial : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 with hwdef
  have hfac : ∀ k, k < p → ¬ p ∣ k.factorial := fun k hk => by rw [hp.dvd_factorial]; omega
  have hw : ∀ k, k < p → ((k.factorial : ℕ) : ZMod (p ^ 3)) ^ 3 * w k = 1 := by
    intro k hk
    simp only [hwdef]
    rw [← mul_pow, hu _ (hfac k hk), one_pow]
  set A := As (ZMod (p ^ 3)) w p with hA
  have hAn : ∀ s, s < p → A.eval (s : ZMod (p ^ 3)) = b s := fun s hs => As_nat w p s hs hw
  have hAm : ∀ s, s < p → A.eval (-1 - (s : ZMod (p ^ 3))) = (-1) ^ s * b s := by
    intro s hs
    rw [hA, As_neg w p s hs hw, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  set F : (ZMod (p ^ 3))[X] := C 4 * (A * A.comp (-1 - X)) - C 3 * (A * A.comp (-X)) with hF
  have hbb : ∀ t, b t = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := hu 5 (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  have hiq : ∀ k, 1 ≤ k → k < p → (k : ZMod (p ^ 3)) * i k = 1 := fun k hk1 hk2 =>
    hu k (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hterm : ∀ s ∈ Ico 1 p, 50 * ((-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) =
      (F.eval (s : ZMod (p ^ 3)) + F.eval (-(s : ZMod (p ^ 3)))) * i s ^ 3 := by
    intro s hs
    simp only [mem_Ico] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have e1 := hAn (t + 1) hs.2
    have e2 := hAm (t + 1) hs.2
    have e3 := hAn t (by omega)
    have e4 := hAm t (by omega)
    have x1 : (-((t + 1 : ℕ) : ZMod (p ^ 3))) = -1 - (t : ZMod (p ^ 3)) := by push_cast; ring
    have x2 : (-1 - (-((t + 1 : ℕ) : ZMod (p ^ 3)))) = (t : ZMod (p ^ 3)) := by push_cast; ring
    simp only [hF, eval_sub, eval_mul, eval_C, eval_comp, eval_neg, eval_X, eval_one, neg_neg]
    rw [x1]
    simp only [sub_sub_cancel]
    rw [e1, e2, e3, e4, show t + 1 - 1 = t by omega]
    linear_combination 2 * (-1 : ZMod (p ^ 3)) ^ (t + 1) * i (t + 1) ^ 3 * (2 * b (t + 1) - b t) * 5⁻¹ * 5 * hc5 t +
      2 * (-1 : ZMod (p ^ 3)) ^ (t + 1) * i (t + 1) ^ 3 * (2 * b (t + 1) - b t) * (b (t + 1) + 2 * b t) * h5
  have hsum : 50 * ∑ s ∈ Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) =
      ∑ s ∈ Ico 1 p, (F.eval (s : ZMod (p ^ 3)) + F.eval (-(s : ZMod (p ^ 3)))) * i s ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
  have hst := step1 (p : ZMod (p ^ 3)) hP3 p rfl i hiq F
  have hFm : F.map (ZMod.castHom hd (ZMod p)) = C 4 * Pbar p - C 3 * Mbar p := by
    have hAb : A.map (ZMod.castHom hd (ZMod p)) = Ab p := by
      rw [hA, map_As, Ab]
      apply As_congr
      intro k hk
      simp only [hwdef, wb, map_pow, hcast _ (hfac k hk)]
    simp only [hF, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_comp, hAb, Pbar, Mbar,
      Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X, map_ofNat, Polynomial.map_ofNat]
  have hY : ZMod.castHom hd (ZMod p) (∑ s ∈ Ico 1 p, (F.derivative.eval (s : ZMod (p ^ 3)) * i s ^ 3 -
      3 * F.eval (s : ZMod (p ^ 3)) * i s ^ 4)) = 0 := by
    have hc := crit_lin p (Pbar p) (Mbar p)
    obtain ⟨hP, hM⟩ := h p hp h7
    rw [hP, hM, ← hFm, crit_Ico] at hc
    rw [map_sum]
    rw [show (4 : ZMod p) * 0 - 3 * 0 = 0 by ring] at hc
    rw [← hc]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [mem_Ico] at hs
    have hi : ZMod.castHom hd (ZMod p) (i s) = (s : ZMod p)⁻¹ :=
      hcast s (fun hd' => by have := Nat.le_of_dvd (by omega) hd'; omega)
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hi, ← eval_natCast_map, ← eval_natCast_map,
      derivative_map, map_ofNat]
  have hz := OMA.P726U3.kill_up p hd _ hY
  rw [← hst, ← hsum] at hz
  have h50 := hu 50 (fun hd' => by
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 25 from hd') with h2 | h25
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 5 * 5 from h25) with h5' | h5'
      all_goals (have := Nat.le_of_dvd (by norm_num) h5'; omega))
  push_cast at h50
  linear_combination 50⁻¹ * hz - (p : ZMod (p ^ 3)) * (∑ s ∈ Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) * h50

end OMA.P726U3

end

-- ===== from P726LF.lean =====
section

namespace OMA.P726LF

/-! Worker 726l, 8 Dec 2026: checked leaves of the paper proof of U3 (NOTES.md, 726l entries).
The w4 library (prefix_pair .. w4_C) is copied verbatim from P726H3R1H2.lean.
New: cellP, cellM (Step 2), pre_refl, gen_sq, gen_lin4, gen_mulc, z112, zZ, zX, triP, triM (Step 5). -/

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa OMA.S_oeis_a362726

theorem prefix_pair {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    ∑ l ∈ range n, (b l * ∑ i ∈ range l, a i + a l * ∑ i ∈ range l, b i) =
      (∑ l ∈ range n, a l) * (∑ l ∈ range n, b l) - ∑ l ∈ range n, a l * b l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ a, sum_range_succ b, sum_range_succ (fun l => a l * b l)]
    ring

theorem tri_sum {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ l ∈ range n, ∑ i ∈ range l, f i l =
      ∑ x ∈ (range n ×ˢ range n).filter (fun x => x.1 < x.2), f x.1 x.2 := by
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl (fun l hl => ?_)
  have hr : range l = (range n).filter (fun i => i < l) := by
    ext i; simp only [mem_range, mem_filter] at hl ⊢; omega
  rw [hr, sum_filter]

theorem tri_reflect {M : Type*} [AddCommMonoid M] (p : ℕ) (g : ℕ → ℕ → M) :
    ∑ x ∈ (range p ×ˢ range p).filter (fun x => 0 < x.1 ∧ x.1 < x.2), g x.1 x.2 =
      ∑ x ∈ (range p ×ˢ range p).filter (fun x => 0 < x.1 ∧ x.1 < x.2), g (p - x.2) (p - x.1) := by
  apply sum_nbij' (fun x => (p - x.2, p - x.1)) (fun x => (p - x.2, p - x.1))
  · intro x hx; simp only [mem_filter, mem_product, mem_range] at hx ⊢; omega
  · intro x hx; simp only [mem_filter, mem_product, mem_range] at hx ⊢; omega
  · intro x hx; simp only [mem_filter, mem_product, mem_range] at hx
    ext <;> simp <;> omega
  · intro x hx; simp only [mem_filter, mem_product, mem_range] at hx
    ext <;> simp <;> omega
  · intro x hx; simp only [mem_filter, mem_product, mem_range] at hx
    simp only
    rw [show p - (p - x.1) = x.1 by omega, show p - (p - x.2) = x.2 by omega]

theorem tri_pos {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) (h0 : ∀ l, f 0 l = 0) :
    ∑ x ∈ (range n ×ˢ range n).filter (fun x => x.1 < x.2), f x.1 x.2 =
      ∑ x ∈ (range n ×ˢ range n).filter (fun x => 0 < x.1 ∧ x.1 < x.2), f x.1 x.2 := by
  symm
  apply sum_subset
  · intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  · intro x hx hn
    simp only [mem_filter, not_and] at hx hn
    have : x.1 = 0 := by by_contra h; exact hn hx.1 (Nat.pos_of_ne_zero h) hx.2
    rw [this, h0]

theorem cast_refl (p x : ℕ) (hx : x ≤ p) : (((p - x : ℕ) : ℕ) : ZMod p) = -(x : ZMod p) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub]

theorem two_ne (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

theorem w4_A (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ = 0 := by
  have := Fact.mk hp
  have hpp := prefix_pair (fun i => ((i : ZMod p)⁻¹)) (fun i => ((i : ZMod p)⁻¹) ^ 3) p
  simp only at hpp
  have S1 := inv_pow_sum p 1 (by omega)
  have S3 := inv_pow_sum p 3 (by omega)
  have S4 := inv_pow_sum p 4 (by omega)
  simp only [pow_one] at S1
  rw [show ∑ l ∈ range p, (l : ZMod p)⁻¹ * (l : ZMod p)⁻¹ ^ 3 = ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 4 from
    sum_congr rfl (fun l _ => by ring), S1, S3, S4, sum_add_distrib] at hpp
  set A := ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ with hA
  have hA' : ∑ l ∈ range p, (l : ZMod p)⁻¹ * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 3 = A := by
    simp only [hA, mul_sum]
    rw [tri_sum (fun i l => (l : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 3),
      tri_sum (fun i l => ((l : ZMod p)⁻¹) ^ 3 * (i : ZMod p)⁻¹),
      tri_pos p (fun i l => (l : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 3) (fun l => by simp),
      tri_pos p (fun i l => ((l : ZMod p)⁻¹) ^ 3 * (i : ZMod p)⁻¹) (fun l => by simp),
      tri_reflect p (fun i l => (l : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 3)]
    refine sum_congr rfl (fun x hx => ?_)
    simp only [mem_filter, mem_product, mem_range] at hx
    rw [cast_refl p x.1 (by omega), cast_refl p x.2 (by omega), inv_neg, inv_neg]
    ring
  rw [hA'] at hpp
  have h2A : 2 * A = 0 := by linear_combination hpp
  rcases mul_eq_zero.mp h2A with h | h
  · exact absurd h (two_ne p hp h7)
  · exact h

theorem w4_B (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hpp := prefix_pair (fun i => ((i : ZMod p)⁻¹) ^ 2) (fun i => ((i : ZMod p)⁻¹) ^ 2) p
  simp only at hpp
  have S2 := inv_pow_sum p 2 (by omega)
  have S4 := inv_pow_sum p 4 (by omega)
  rw [show ∑ l ∈ range p, (l : ZMod p)⁻¹ ^ 2 * (l : ZMod p)⁻¹ ^ 2 = ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 4 from
    sum_congr rfl (fun l _ => by ring), S2, S4, sum_add_distrib] at hpp
  set B := ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2
  have h2B : 2 * B = 0 := by linear_combination hpp
  rcases mul_eq_zero.mp h2B with h | h
  · exact absurd h (two_ne p hp h7)
  · exact h



/-- alternating binomial transform -/
def Fop (p : ℕ) (b : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  ∑ j ∈ range n, (-1) ^ j * ((n.choose (j + 1) : ℕ) : ZMod p) * b (j + 1)

/-- H_k = sum_(1<=i<=k) 1/i -/
def Hh (p : ℕ) (k : ℕ) : ZMod p := ∑ i ∈ range k, ((i + 1 : ℕ) : ZMod p)⁻¹

/-- T_k = sum_(1<=i<=k) H_i / i -/
def Tt (p : ℕ) (k : ℕ) : ZMod p := ∑ i ∈ range k, Hh p (i + 1) * ((i + 1 : ℕ) : ZMod p)⁻¹

theorem F_diff (p : ℕ) (b : ℕ → ZMod p) (n : ℕ) :
    Fop p b (n + 1) = Fop p b n +
      ∑ j ∈ range (n + 1), (-1) ^ j * ((n.choose j : ℕ) : ZMod p) * b (j + 1) := by
  unfold Fop
  have hc : ∀ j ∈ range (n + 1), (-1 : ZMod p) ^ j * (((n + 1).choose (j + 1) : ℕ) : ZMod p) * b (j + 1) =
      (-1) ^ j * ((n.choose j : ℕ) : ZMod p) * b (j + 1) +
        (-1) ^ j * ((n.choose (j + 1) : ℕ) : ZMod p) * b (j + 1) := by
    intro j _; rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  rw [sum_congr rfl hc, sum_add_distrib,
    sum_range_succ (fun j => (-1 : ZMod p) ^ j * ((n.choose (j + 1) : ℕ) : ZMod p) * b (j + 1)) n,
    Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  ring

theorem F_one (p n : ℕ) : Fop p (fun _ => 1) (n + 1) = 1 := by
  have h := Int.alternating_sum_range_choose (n := n + 1)
  rw [if_neg (Nat.succ_ne_zero n), sum_range_succ'] at h
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h'
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h'
  have hn : ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ (j + 1) * (((n + 1).choose (j + 1) : ℕ) : ZMod p) =
      -∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * (((n + 1).choose (j + 1) : ℕ) : ZMod p) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun j _ => by ring)
  rw [hn] at h'
  unfold Fop
  simp only [mul_one]
  linear_combination -h'

theorem unit_lt (p : ℕ) [Fact p.Prime] (k : ℕ) (h0 : 0 < k) (hk : k < p) : ((k : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem absorb_sum (p : ℕ) [Fact p.Prime] (g : ℕ → ZMod p) (n : ℕ) (hn : n + 1 < p) :
    ∑ j ∈ range (n + 1), (-1) ^ j * ((n.choose j : ℕ) : ZMod p) * (g (j + 1) * ((j + 1 : ℕ) : ZMod p)⁻¹) =
      ((n + 1 : ℕ) : ZMod p)⁻¹ * Fop p g (n + 1) := by
  unfold Fop
  rw [mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_mul] at hc
  have e1 := mul_inv_cancel₀ (unit_lt p (n + 1) (by omega) hn)
  have e2 := mul_inv_cancel₀ (unit_lt p (j + 1) (by omega) (by omega))
  linear_combination (-1 : ZMod p) ^ j * g (j + 1) *
    ((((n + 1 : ℕ) : ZMod p))⁻¹ * (((j + 1 : ℕ) : ZMod p))⁻¹ * hc -
      ((n.choose j : ℕ) : ZMod p) * (((j + 1 : ℕ) : ZMod p))⁻¹ * e1 +
      (((n + 1 : ℕ) : ZMod p))⁻¹ * (((n + 1).choose (j + 1) : ℕ) : ZMod p) * e2)

theorem F_R2 (p : ℕ) (c : ℕ → ZMod p) (n : ℕ) :
    Fop p (fun k => ∑ i ∈ range k, c (i + 1)) (n + 1) =
      ∑ j ∈ range (n + 1), (-1) ^ j * ((n.choose j : ℕ) : ZMod p) * c (j + 1) := by
  rw [F_diff]
  have hsplit : ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * ((n.choose j : ℕ) : ZMod p) *
        ∑ i ∈ range (j + 1), c (i + 1) =
      ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * ((n.choose j : ℕ) : ZMod p) * ∑ i ∈ range j, c (i + 1) +
      ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * ((n.choose j : ℕ) : ZMod p) * c (j + 1) := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => by rw [sum_range_succ]; ring)
  have hshift : ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * ((n.choose j : ℕ) : ZMod p) *
        ∑ i ∈ range j, c (i + 1) = -Fop p (fun k => ∑ i ∈ range k, c (i + 1)) n := by
    rw [sum_range_succ', sum_range_zero, mul_zero, add_zero]
    unfold Fop
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun j _ => by ring)
  rw [hsplit, hshift]; ring

theorem F_R1 (p : ℕ) [Fact p.Prime] (b : ℕ → ZMod p) : ∀ n, n < p →
    Fop p (fun k => b k * ((k : ℕ) : ZMod p)⁻¹) n =
      ∑ m ∈ range n, ((m + 1 : ℕ) : ZMod p)⁻¹ * Fop p b (m + 1) := by
  intro n
  induction n with
  | zero => intro _; simp [Fop]
  | succ n ih =>
    intro hn
    rw [F_diff, ih (by omega), sum_range_succ (fun m => ((m + 1 : ℕ) : ZMod p)⁻¹ * Fop p b (m + 1)) n]
    congr 1
    exact absorb_sum p b n hn

theorem F_H (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r + 1 < p) :
    Fop p (Hh p) (r + 1) = ((r + 1 : ℕ) : ZMod p)⁻¹ := by
  refine (F_R2 p (fun k => ((k : ℕ) : ZMod p)⁻¹) r).trans ?_
  have h := absorb_sum p (fun _ => 1) r hr
  rw [F_one, mul_one] at h
  simp only [one_mul] at h
  exact h

theorem F_T (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r + 1 < p) :
    Fop p (Tt p) (r + 1) = (((r + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
  refine (F_R2 p (fun k => Hh p k * ((k : ℕ) : ZMod p)⁻¹) r).trans ?_
  have h := absorb_sum p (Hh p) r hr
  rw [F_H p r hr] at h
  rw [sq]; exact h

theorem F_Tinv (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m + 1 < p) :
    Fop p (fun k => Tt p k * ((k : ℕ) : ZMod p)⁻¹) (m + 1) =
      ∑ r ∈ range (m + 1), (((r + 1 : ℕ) : ZMod p)⁻¹) ^ 3 := by
  refine (F_R1 p (Tt p) (m + 1) (by omega)).trans ?_
  refine sum_congr rfl (fun r hr => ?_)
  rw [F_T p r (by have := mem_range.mp hr; omega)]; ring

theorem F_main (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    Fop p (fun k => Tt p k * ((k : ℕ) : ZMod p)⁻¹ * ((k : ℕ) : ZMod p)⁻¹) n =
      ∑ m ∈ range n, ((m + 1 : ℕ) : ZMod p)⁻¹ * ∑ r ∈ range (m + 1), (((r + 1 : ℕ) : ZMod p)⁻¹) ^ 3 := by
  refine (F_R1 p (fun k => Tt p k * ((k : ℕ) : ZMod p)⁻¹) n hn).trans ?_
  refine sum_congr rfl (fun m hm => ?_)
  rw [F_Tinv p m (by have := mem_range.mp hm; omega)]

theorem choose_pm1 (p : ℕ) [hp : Fact p.Prime] : ∀ k, k < p →
    (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) = 1 := by
  have hp1 := hp.out.pos
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p - 1) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ p - 1 by omega),
      Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self] at hc
    have u := unit_lt p (k + 1) (by omega) hk
    push_cast at u hc
    have key : ((-1 : ZMod p) ^ (k + 1) * (((p - 1).choose (k + 1) : ℕ) : ZMod p) - 1) * ((k : ZMod p) + 1) = 0 := by
      linear_combination (-1 : ZMod p) ^ (k + 1) * hc + ((k : ZMod p) + 1) * ihk
    rcases mul_eq_zero.mp key with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h u

theorem F_pm1 (p : ℕ) [hp : Fact p.Prime] (g : ℕ → ZMod p) (h0 : g 0 = 0) :
    Fop p g (p - 1) = -∑ l ∈ range p, g l := by
  have hpos := hp.out.pos
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hpos], sum_range_succ', h0, add_zero,
    ← sum_neg_distrib]
  unfold Fop
  refine sum_congr rfl (fun j hj => ?_)
  have hch := choose_pm1 p (j + 1) (by have := mem_range.mp hj; omega)
  linear_combination (-g (j + 1)) * hch

theorem shift_sum {R : Type*} [CommRing R] (f : ℕ → R) (h0 : f 0 = 0) (n : ℕ) :
    ∑ r ∈ range n, f (r + 1) = ∑ i ∈ range n, f i + f n := by
  have h1 := sum_range_succ' f n
  have h2 := sum_range_succ f n
  rw [h0, add_zero] at h1
  rw [← h1, h2]

theorem w4_A' (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ l ∈ range p, (l : ZMod p)⁻¹ * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 3 = 0 := by
  have := Fact.mk hp
  have hpp := prefix_pair (fun i => ((i : ZMod p)⁻¹)) (fun i => ((i : ZMod p)⁻¹) ^ 3) p
  simp only at hpp
  have S1 := inv_pow_sum p 1 (by omega)
  have S3 := inv_pow_sum p 3 (by omega)
  have S4 := inv_pow_sum p 4 (by omega)
  simp only [pow_one] at S1
  rw [show ∑ l ∈ range p, (l : ZMod p)⁻¹ * (l : ZMod p)⁻¹ ^ 3 = ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 4 from
    sum_congr rfl (fun l _ => by ring), S1, S3, S4, sum_add_distrib, w4_A p hp h7] at hpp
  linear_combination hpp

theorem rhs_conv (p : ℕ) [hp : Fact p.Prime] :
    ∑ m ∈ range (p - 1), ((m + 1 : ℕ) : ZMod p)⁻¹ * ∑ r ∈ range (m + 1), (((r + 1 : ℕ) : ZMod p)⁻¹) ^ 3 =
      ∑ l ∈ range p, (l : ZMod p)⁻¹ * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 3 +
        ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 4 := by
  have hpos := hp.out.pos
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hpos], sum_range_succ',
    sum_range_succ' (fun l => ((l : ZMod p)⁻¹) ^ 4)]
  simp only [Nat.cast_zero, inv_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  rw [shift_sum (fun i => ((i : ZMod p)⁻¹) ^ 3) (by simp) (m + 1)]
  ring

theorem T_closed (p : ℕ) (k : ℕ) :
    2 * Tt p k = Hh p k ^ 2 + ∑ i ∈ range k, (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
  induction k with
  | zero => simp [Tt, Hh]
  | succ k ih =>
    have hT : Tt p (k + 1) = Tt p k + Hh p (k + 1) * ((k + 1 : ℕ) : ZMod p)⁻¹ := sum_range_succ _ k
    have hH : Hh p (k + 1) = Hh p k + ((k + 1 : ℕ) : ZMod p)⁻¹ := sum_range_succ _ k
    rw [hT, hH, sum_range_succ (fun i => (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2) k]
    linear_combination ih

theorem w4_C (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hA := w4_A p hp h7
  have hB := w4_B p hp h7
  have hA' := w4_A' p hp h7
  have S4 := inv_pow_sum p 4 (by omega)
  have hS : ∑ l ∈ range p, Tt p l * (l : ZMod p)⁻¹ * (l : ZMod p)⁻¹ = 0 := by
    have E := (F_pm1 p (fun k => Tt p k * ((k : ℕ) : ZMod p)⁻¹ * ((k : ℕ) : ZMod p)⁻¹) (by simp)).symm.trans
      (F_main p (p - 1) (by omega))
    rw [rhs_conv, hA', S4] at E
    linear_combination -E
  have h2S : 2 * ∑ l ∈ range p, Tt p l * (l : ZMod p)⁻¹ * (l : ZMod p)⁻¹ =
      ∑ l ∈ range p, (((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 +
        2 * (((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹) +
        ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 + 2 * ((l : ZMod p)⁻¹) ^ 4) := by
    rw [mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    have hT := T_closed p l
    have hH : Hh p l = ∑ i ∈ range l, (i : ZMod p)⁻¹ + (l : ZMod p)⁻¹ :=
      shift_sum (fun i => ((i : ℕ) : ZMod p)⁻¹) (by simp) l
    have hQ : ∑ i ∈ range l, (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 = ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 + ((l : ZMod p)⁻¹) ^ 2 :=
      shift_sum (fun i => (((i : ℕ) : ZMod p)⁻¹) ^ 2) (by simp) l
    set x := (l : ZMod p)⁻¹
    set h := ∑ i ∈ range l, (i : ZMod p)⁻¹
    linear_combination x ^ 2 * hT + x ^ 2 * (Hh p l + h + x) * hH + x ^ 2 * hQ
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hA, hB, S4, hS] at h2S
  linear_combination -h2S




/-! ## 726l additions: leaves of the paper proof of U3 (see NOTES.md, 726l 18:53Z) -/

/-- Step 2, P cells: for k + l at least p + 1 the cell vanishes to second order at every s below p. -/
theorem cellP (p k l s : ℕ) (hp : p.Prime) (hl : l < p) (hkl : p + 1 ≤ k + l) (hs : s < p) :
    p ^ 2 ∣ s.choose k ^ 2 * (s + k).choose k * ((s + l).choose l ^ 2 * s.choose l) := by
  by_cases h : s < k
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · have hd : p ∣ (s + l).choose l := by
      rw [← Nat.choose_symm_add]; exact hp.dvd_choose_add hs hl (by omega)
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) _) _

/-- Step 2, M cells (second factor B_l(-x) = (-1)^l C(x+l-1,l)^2 C(x-1,l)). -/
theorem cellM (p k l s : ℕ) (hp : p.Prime) (hl : l < p) (hkl : p + 1 ≤ k + l) (hs : s < p) :
    p ^ 2 ∣ s.choose k ^ 2 * (s + k).choose k * ((s - 1 + l).choose l ^ 2 * (s - 1).choose l) := by
  by_cases h : s < k
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · have hd : p ∣ (s - 1 + l).choose l := by
      rw [← Nat.choose_symm_add]; exact hp.dvd_choose_add (by omega) hl (by omega)
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) _) _

/-- reflection of inverse power prefix sums: sum_(i<p-c) i^(-e) = -(-1)^e sum_(i<=c) i^(-e). -/
theorem pre_refl (p : ℕ) [Fact p.Prime] (e : ℕ) (he0 : 0 < e) (he : e < p - 1) :
    ∀ c, c + 1 ≤ p → ∑ i ∈ range (p - c), ((i : ZMod p)⁻¹) ^ e =
      -(-1) ^ e * ∑ i ∈ range (c + 1), ((i : ZMod p)⁻¹) ^ e := by
  intro c
  induction c with
  | zero =>
    intro _
    rw [Nat.sub_zero, inv_pow_sum p e he, sum_range_one]
    simp [zero_pow (Nat.pos_iff_ne_zero.mp he0)]
  | succ c ih =>
    intro hc
    have h1 := ih (by omega)
    rw [show p - c = p - (c + 1) + 1 by omega, sum_range_succ, cast_refl p (c + 1) (by omega)] at h1
    rw [sum_range_succ]
    rw [inv_neg, neg_pow] at h1
    push_cast at h1 ⊢
    linear_combination h1

theorem gen_sq {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) :
    (∑ i ∈ range m, a i) ^ 2 = 2 * ∑ b ∈ range m, a b * ∑ i ∈ range b, a i + ∑ i ∈ range m, a i ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun b => a b * ∑ i ∈ range b, a i), sum_range_succ (fun i => a i ^ 2)]
    linear_combination ih

theorem gen_lin4 {R : Type*} [CommRing R] (a h : ℕ → R) (m : ℕ) (u v w : R) :
    ∑ k ∈ range m, a k ^ 2 * u * (a k - h k + v - w) =
      u * ∑ k ∈ range m, a k ^ 3 - u * ∑ k ∈ range m, a k ^ 2 * h k + u * v * ∑ k ∈ range m, a k ^ 2 -
        u * w * ∑ k ∈ range m, a k ^ 2 := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by ring)

theorem gen_mulc {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) (u : R) :
    ∑ k ∈ range m, a k * u = u * ∑ k ∈ range m, a k := by
  rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)

/-- depth-3 sum (1,1,2): sum_(a<b<c) 1/(a b c^2) = 0 mod p (from w4_C and w4_B). -/
theorem z112 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ c ∈ range p, ((c : ZMod p)⁻¹) ^ 2 * ∑ b ∈ range c, (b : ZMod p)⁻¹ * ∑ i ∈ range b, (i : ZMod p)⁻¹ = 0 := by
  have := Fact.mk hp
  have hC := w4_C p hp h7
  have hB := w4_B p hp h7
  have e : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 =
      2 * ∑ c ∈ range p, ((c : ZMod p)⁻¹) ^ 2 * ∑ b ∈ range c, (b : ZMod p)⁻¹ * ∑ i ∈ range b, (i : ZMod p)⁻¹ +
        ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun l _ => ?_)
    rw [gen_sq (fun i => ((i : ℕ) : ZMod p)⁻¹) l]
    ring
  rw [hC, hB] at e
  have h2 : 2 * ∑ c ∈ range p, ((c : ZMod p)⁻¹) ^ 2 * ∑ b ∈ range c, (b : ZMod p)⁻¹ * ∑ i ∈ range b, (i : ZMod p)⁻¹ = 0 := by
    linear_combination -e
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (two_ne p hp h7)
  · exact h

/-- Z = sum_m H_(m-1) H2_(m-1) / m = 0 mod p, by reflecting z112. -/
theorem zZ (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ c ∈ range p, (c : ZMod p)⁻¹ * (∑ i ∈ range c, (i : ZMod p)⁻¹) * ∑ i ∈ range c, ((i : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hz := z112 p hp h7
  have hB := w4_B p hp h7
  set f : ℕ → ℕ → ZMod p := fun b c => ((c : ZMod p)⁻¹) ^ 2 * ((b : ZMod p)⁻¹ * ∑ i ∈ range b, (i : ZMod p)⁻¹) with hf
  set g : ℕ → ℕ → ZMod p := fun b c => -(((b : ZMod p)⁻¹) ^ 2 * ((c : ZMod p)⁻¹ * ∑ i ∈ range c, (i : ZMod p)⁻¹)) -
    ((c : ZMod p)⁻¹) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 with hg
  have hzf : ∑ c ∈ range p, ((c : ZMod p)⁻¹) ^ 2 * ∑ b ∈ range c, (b : ZMod p)⁻¹ * ∑ i ∈ range b, (i : ZMod p)⁻¹ =
      ∑ c ∈ range p, ∑ b ∈ range c, f b c := by
    refine sum_congr rfl (fun c _ => ?_); rw [mul_sum]
  have hgg : ∑ c ∈ range p, ∑ b ∈ range c, g b c =
      -∑ c ∈ range p, (c : ZMod p)⁻¹ * (∑ i ∈ range c, (i : ZMod p)⁻¹) * ∑ i ∈ range c, ((i : ZMod p)⁻¹) ^ 2 -
        ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun c _ => ?_)
    simp only [hg, sum_sub_distrib, sum_neg_distrib]
    rw [gen_mulc (fun b => ((b : ℕ) : ZMod p)⁻¹ ^ 2) c, ← mul_sum]
  have hfg : ∑ c ∈ range p, ∑ b ∈ range c, f b c = ∑ c ∈ range p, ∑ b ∈ range c, g b c := by
    rw [tri_sum f, tri_sum g, tri_pos p f (fun l => by simp [hf]), tri_pos p g (fun l => by simp [hg]),
      tri_reflect p f]
    refine sum_congr rfl (fun x hx => ?_)
    simp only [mem_filter, mem_product, mem_range] at hx
    have hr := pre_refl p 1 (by norm_num) (by omega) x.2 (by omega)
    simp only [pow_one] at hr
    simp only [hf, hg]
    rw [hr, cast_refl p x.1 (by omega), cast_refl p x.2 (by omega), inv_neg, inv_neg, sum_range_succ]
    ring
  rw [hzf, hfg, hgg, hB] at hz
  linear_combination -hz

/-- X = sum_(k<j<m) 1/(k^2 j m) = 0 mod p, by reflection to Z and w4_A. -/
theorem zX (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ m ∈ range p, (m : ZMod p)⁻¹ * ∑ j ∈ range m, (j : ZMod p)⁻¹ * ∑ i ∈ range j, ((i : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hZ := zZ p hp h7
  have hA := w4_A p hp h7
  set f : ℕ → ℕ → ZMod p := fun j m => (m : ZMod p)⁻¹ * ((j : ZMod p)⁻¹ * ∑ i ∈ range j, ((i : ZMod p)⁻¹) ^ 2) with hf
  set g : ℕ → ℕ → ZMod p := fun j m => -((j : ZMod p)⁻¹ * ((m : ZMod p)⁻¹ * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 2)) -
    (j : ZMod p)⁻¹ * ((m : ZMod p)⁻¹) ^ 3 with hg
  have hxf : ∑ m ∈ range p, (m : ZMod p)⁻¹ * ∑ j ∈ range m, (j : ZMod p)⁻¹ * ∑ i ∈ range j, ((i : ZMod p)⁻¹) ^ 2 =
      ∑ m ∈ range p, ∑ j ∈ range m, f j m := by
    refine sum_congr rfl (fun m _ => ?_); rw [mul_sum]
  have hgg : ∑ m ∈ range p, ∑ j ∈ range m, g j m =
      -∑ c ∈ range p, (c : ZMod p)⁻¹ * (∑ i ∈ range c, (i : ZMod p)⁻¹) * ∑ i ∈ range c, ((i : ZMod p)⁻¹) ^ 2 -
        ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    simp only [hg, sum_sub_distrib, sum_neg_distrib]
    rw [gen_mulc (fun j => ((j : ℕ) : ZMod p)⁻¹) m, gen_mulc (fun j => ((j : ℕ) : ZMod p)⁻¹) m]
    ring
  have hfg : ∑ m ∈ range p, ∑ j ∈ range m, f j m = ∑ m ∈ range p, ∑ j ∈ range m, g j m := by
    rw [tri_sum f, tri_sum g, tri_pos p f (fun l => by simp [hf]), tri_pos p g (fun l => by simp [hg]),
      tri_reflect p f]
    refine sum_congr rfl (fun x hx => ?_)
    simp only [mem_filter, mem_product, mem_range] at hx
    have hr := pre_refl p 2 (by norm_num) (by omega) x.2 (by omega)
    simp only [hf, hg]
    rw [hr, cast_refl p x.1 (by omega), cast_refl p x.2 (by omega), inv_neg, inv_neg, sum_range_succ]
    ring
  rw [hxf, hfg, hgg, hZ, hA]
  ring

/-- Step 5, P triangle: sum_(1<=k<=m<=p-1) (1/(k^2 m)) (1/k - H_(k-1) + H_(m-1) - 1/m) = 0 mod p. -/
theorem triP (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ m ∈ range p, ∑ k ∈ range (m + 1), ((k : ZMod p)⁻¹) ^ 2 * (m : ZMod p)⁻¹ *
      ((k : ZMod p)⁻¹ - ∑ i ∈ range k, (i : ZMod p)⁻¹ + ∑ i ∈ range m, (i : ZMod p)⁻¹ - (m : ZMod p)⁻¹) = 0 := by
  have hX := zX p hp h7
  have hA' := w4_A' p hp h7
  have hB := w4_B p hp h7
  have e : ∀ m ∈ range p, ∑ k ∈ range (m + 1), ((k : ZMod p)⁻¹) ^ 2 * (m : ZMod p)⁻¹ *
      ((k : ZMod p)⁻¹ - ∑ i ∈ range k, (i : ZMod p)⁻¹ + ∑ i ∈ range m, (i : ZMod p)⁻¹ - (m : ZMod p)⁻¹) =
      2 * ((m : ZMod p)⁻¹ * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 3) +
        (m : ZMod p)⁻¹ * ∑ j ∈ range m, (j : ZMod p)⁻¹ * ∑ i ∈ range j, ((i : ZMod p)⁻¹) ^ 2 -
        ((m : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 2 := by
    intro m _
    rw [sum_range_succ]
    have h4 := gen_lin4 (fun k => ((k : ℕ) : ZMod p)⁻¹) (fun k => ∑ i ∈ range k, ((i : ℕ) : ZMod p)⁻¹) m
      ((m : ZMod p)⁻¹) (∑ i ∈ range m, (i : ZMod p)⁻¹) ((m : ZMod p)⁻¹)
    have hpp := prefix_pair (fun i => ((i : ℕ) : ZMod p)⁻¹) (fun i => ((i : ℕ) : ZMod p)⁻¹ ^ 2) m
    simp only at h4 hpp
    rw [h4]
    rw [sum_add_distrib] at hpp
    have h3 : ∑ l ∈ range m, ((l : ZMod p)⁻¹) * ((l : ZMod p)⁻¹) ^ 2 = ∑ l ∈ range m, ((l : ZMod p)⁻¹) ^ 3 :=
      sum_congr rfl (fun l _ => by ring)
    have h2 : ∑ l ∈ range m, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, (i : ZMod p)⁻¹ =
        ∑ l ∈ range m, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, (i : ZMod p)⁻¹ := rfl
    rw [h3] at hpp
    linear_combination (-(m : ZMod p)⁻¹) * hpp
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hA', hX, hB]
  ring

/-- Step 5, M triangle: sum_(1<=k<=m<=p-1) 1/(k^2 m^2) = 0 mod p. -/
theorem triM (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ m ∈ range p, ∑ k ∈ range (m + 1), ((k : ZMod p)⁻¹) ^ 2 * ((m : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hB := w4_B p hp h7
  have S4 := inv_pow_sum p 4 (by omega)
  have e : ∀ m ∈ range p, ∑ k ∈ range (m + 1), ((k : ZMod p)⁻¹) ^ 2 * ((m : ZMod p)⁻¹) ^ 2 =
      ((m : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 2 + ((m : ZMod p)⁻¹) ^ 4 := by
    intro m _
    rw [sum_range_succ, gen_mulc (fun k => ((k : ℕ) : ZMod p)⁻¹ ^ 2) m]
    ring
  rw [sum_congr rfl e, sum_add_distrib, hB, S4, add_zero]


/-- H(1,2,1) = sum_(i<k<m) 1/(i k^2 m) = 0 mod p (from Z = Y + X + w4_A'). -/
theorem zY (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ m ∈ range p, (m : ZMod p)⁻¹ * ∑ k ∈ range m, ((k : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range k, (i : ZMod p)⁻¹ = 0 := by
  have hZ := zZ p hp h7
  have hX := zX p hp h7
  have hA' := w4_A' p hp h7
  have e : ∀ m ∈ range p, (m : ZMod p)⁻¹ * (∑ i ∈ range m, (i : ZMod p)⁻¹) * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 2 =
      (m : ZMod p)⁻¹ * ∑ k ∈ range m, ((k : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range k, (i : ZMod p)⁻¹ +
      (m : ZMod p)⁻¹ * ∑ j ∈ range m, (j : ZMod p)⁻¹ * ∑ i ∈ range j, ((i : ZMod p)⁻¹) ^ 2 +
      (m : ZMod p)⁻¹ * ∑ i ∈ range m, ((i : ZMod p)⁻¹) ^ 3 := by
    intro m _
    have hpp := prefix_pair (fun i => ((i : ℕ) : ZMod p)⁻¹) (fun i => ((i : ℕ) : ZMod p)⁻¹ ^ 2) m
    simp only at hpp
    rw [sum_add_distrib] at hpp
    have h3 : ∑ l ∈ range m, ((l : ZMod p)⁻¹) * ((l : ZMod p)⁻¹) ^ 2 = ∑ l ∈ range m, ((l : ZMod p)⁻¹) ^ 3 :=
      sum_congr rfl (fun l _ => by ring)
    rw [h3] at hpp
    linear_combination (-(m : ZMod p)⁻¹) * hpp
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, hX, hA'] at hZ
  linear_combination hZ

/-- sum over F_p of x^i for i >= 1. -/
theorem sum_pow_pos (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : 0 < i) :
    ∑ x : ZMod p, x ^ i = if p - 1 ∣ i then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  have hc := FiniteField.sum_pow_units (ZMod p) i
  rw [ZMod.card] at hc
  calc
    ∑ x : ZMod p, x ^ i = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ i := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow (Nat.pos_iff_ne_zero.mp hi), add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ i : ZMod p) := by simp [φ, ← this, univ.sum_map φ]
    _ = _ := hc

/-- inverse-power monomial sums: sum_(s<p) s^(-4) s^n = -1 if n >= 4 and (p-1) | (n-4), else 0. -/
theorem mono_sum (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (n : ℕ) :
    ∑ s ∈ range p, ((s : ZMod p)⁻¹) ^ 4 * (s : ZMod p) ^ n = if 4 ≤ n ∧ p - 1 ∣ n - 4 then -1 else 0 := by
  have hpt : ∀ x : ZMod p, (x⁻¹) ^ 4 * x ^ n = x ^ (n + 4 * (p - 2)) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, inv_zero, zero_pow (by norm_num), zero_mul, zero_pow (by omega)]
    · have h1 : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      have hinv : x⁻¹ = x ^ (p - 2) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, h1]
      rw [hinv, ← pow_mul, ← pow_add, add_comm, mul_comm]
  rw [sum_range_zmod p (fun x => (x⁻¹) ^ 4 * x ^ n)]
  simp only [hpt]
  rw [sum_pow_pos p _ (by omega)]
  have hiff : (p - 1 ∣ n + 4 * (p - 2)) ↔ (4 ≤ n ∧ p - 1 ∣ n - 4) := by
    by_cases hn : 4 ≤ n
    · rw [show n + 4 * (p - 2) = (n - 4) + (p - 1) * 4 by omega, Nat.dvd_add_left (dvd_mul_right _ _)]
      exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
    · rw [show n + 4 * (p - 2) = (p - 5 + n) + (p - 1) * 3 by omega, Nat.dvd_add_left (dvd_mul_right _ _)]
      constructor
      · intro h; have := Nat.le_of_dvd (by omega) h; omega
      · intro h; exact absurd h.1 hn
  simp only [hiff]

/-- Step 3 (power sums): for any polynomial F over F_p,
sum_(s in F_p^*) (F/x^3)'(s) = -sum over n >= 4 with (p-1) | (n-4) of (n-3) [x^n]F. -/
theorem crit_coeff (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (F : Polynomial (ZMod p)) :
    ∑ s ∈ range p, ((s : ZMod p)⁻¹) ^ 4 * ((s : ZMod p) * F.derivative.eval (s : ZMod p) - 3 * F.eval (s : ZMod p)) =
      -∑ n ∈ range (F.natDegree + 1), if 4 ≤ n ∧ p - 1 ∣ n - 4 then ((n : ZMod p) - 3) * F.coeff n else 0 := by
  have hpt : ∀ x : ZMod p, x * F.derivative.eval x - 3 * F.eval x =
      ∑ n ∈ range (F.natDegree + 1), F.coeff n * ((n : ZMod p) - 3) * x ^ n := by
    intro x
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range _ (fun n => by simp), Polynomial.eval_eq_sum_range,
      mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun n _ => ?_)
    cases n with
    | zero => simp; ring
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
  simp only [hpt, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  have hm := mono_sum p h7 n
  have e : ∑ s ∈ range p, ((s : ZMod p)⁻¹) ^ 4 * (F.coeff n * ((n : ZMod p) - 3) * (s : ZMod p) ^ n) =
      F.coeff n * ((n : ZMod p) - 3) * ∑ s ∈ range p, ((s : ZMod p)⁻¹) ^ 4 * (s : ZMod p) ^ n := by
    rw [mul_sum]; exact sum_congr rfl (fun s _ => by ring)
  rw [e, hm]
  split_ifs <;> ring

end OMA.P726LF

end

-- ===== from P726U3Fp.lean =====
section

/-! U3 support, the ZMod p side: cells of Pbar and Mbar, high cells (double zeros) and
the low-cell coefficient formula. -/

namespace OMA.P726U3
open Polynomial Finset

noncomputable def cP (p k l : ℕ) : (ZMod p)[X] :=
  Bc (ZMod p) (wb p k) k * (Bc (ZMod p) (wb p l) l).comp (-1 - X)
noncomputable def cM (p k l : ℕ) : (ZMod p)[X] :=
  Bc (ZMod p) (wb p k) k * (Bc (ZMod p) (wb p l) l).comp (-X)

theorem Pbar_eq (p : ℕ) : Pbar p = ∑ k ∈ range p, ∑ l ∈ range p, cP p k l := by
  rw [Pbar, Ab, As, Polynomial.sum_comp, Finset.sum_mul_sum]
  rfl

theorem Mbar_eq (p : ℕ) : Mbar p = ∑ k ∈ range p, ∑ l ∈ range p, cM p k l := by
  rw [Mbar, Ab, As, Polynomial.sum_comp, Finset.sum_mul_sum]
  rfl

theorem crit_sum (p : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X]) :
    Crit p (∑ i ∈ s, f i) = ∑ i ∈ s, Crit p (f i) := by
  unfold Crit
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [derivative_sum, eval_finsetSum, eval_finsetSum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem crit_of_dz (p : ℕ) (G : (ZMod p)[X])
    (h : ∀ s, 0 < s → s < p → (X - C (s : ZMod p)) ^ 2 ∣ G) : Crit p G = 0 := by
  unfold Crit
  apply Finset.sum_eq_zero
  intro s hs
  rw [mem_range] at hs
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0; simp [ZMod.inv_zero]
  obtain ⟨H, hH⟩ := h s hpos hs
  rw [hH]
  simp [derivative_mul, derivative_pow]

theorem Dp_dvd (R : Type*) [CommRing R] (k s : ℕ) (hs : s < k) : X - C (s : R) ∣ Dp R k :=
  Finset.dvd_prod_of_mem _ (mem_range.mpr hs)

theorem Bc_dvd (R : Type*) [CommRing R] (w : R) (k : ℕ) (a : R) (h : X - C a ∣ Dp R k) :
    (X - C a) ^ 2 ∣ Bc R w k := by
  unfold Bc
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h 2) _) _

theorem dvd_comp_of_root {R : Type*} [CommRing R] (f q : R[X]) (a : R) (h : (f.comp q).eval a = 0) :
    X - C a ∣ f.comp q := by
  rw [dvd_iff_isRoot]; exact h

theorem Bc_comp_dvd (R : Type*) [CommRing R] (w : R) (l : ℕ) (q : R[X]) (a : R)
    (h : X - C a ∣ (Dp R l).comp q) : (X - C a) ^ 2 ∣ (Bc R w l).comp q := by
  unfold Bc
  rw [mul_comp, mul_comp, pow_comp]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h 2) _) _

theorem high_P (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p ≤ k + l) : Crit p (cP p k l) = 0 := by
  apply crit_of_dz
  intro s hs0 hs
  rcases Nat.lt_or_ge s k with hk | hk
  · exact Dvd.dvd.mul_right (Bc_dvd _ _ _ _ (Dp_dvd _ _ _ hk)) _
  · apply Dvd.dvd.mul_left
    apply Bc_comp_dvd
    apply dvd_comp_of_root
    rw [eval_comp, eval_Dp]
    apply Finset.prod_eq_zero (i := p - 1 - s) (mem_range.mpr (by omega))
    simp only [eval_sub, eval_neg, eval_one, eval_X]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
    ring

theorem high_M (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p + 1 ≤ k + l) : Crit p (cM p k l) = 0 := by
  apply crit_of_dz
  intro s hs0 hs
  rcases Nat.lt_or_ge s k with hk | hk
  · exact Dvd.dvd.mul_right (Bc_dvd _ _ _ _ (Dp_dvd _ _ _ hk)) _
  · apply Dvd.dvd.mul_left
    apply Bc_comp_dvd
    apply dvd_comp_of_root
    rw [eval_comp, eval_Dp]
    apply Finset.prod_eq_zero (i := p - s) (mem_range.mpr (by omega))
    simp only [eval_neg, eval_X]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    ring

theorem crit_low (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (F : (ZMod p)[X]) (hF : F.natDegree ≤ 3 * p) :
    Crit p F = -F.coeff 4 + F.coeff (2 * p + 2) := by
  unfold Crit
  rw [OMA.P726LF.crit_coeff p h7 F]
  have e1 : ∑ n ∈ range (F.natDegree + 1), (if 4 ≤ n ∧ p - 1 ∣ n - 4 then ((n : ZMod p) - 3) * F.coeff n else 0) =
      ∑ n ∈ range (3 * p + 1), (if 4 ≤ n ∧ p - 1 ∣ n - 4 then ((n : ZMod p) - 3) * F.coeff n else 0) := by
    apply Finset.sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have e2 : ∑ n ∈ ({4, p + 3, 2 * p + 2} : Finset ℕ), (if 4 ≤ n ∧ p - 1 ∣ n - 4 then ((n : ZMod p) - 3) * F.coeff n else 0) =
      ∑ n ∈ range (3 * p + 1), (if 4 ≤ n ∧ p - 1 ∣ n - 4 then ((n : ZMod p) - 3) * F.coeff n else 0) := by
    apply Finset.sum_subset
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_range]
      omega
    · intro x hx hx'
      simp only [mem_range] at hx
      simp only [mem_insert, mem_singleton, not_or] at hx'
      rw [if_neg]
      rintro ⟨h4, t, ht⟩
      have ht3 : t < 3 := by
        by_contra hc
        have : (p - 1) * 3 ≤ (p - 1) * t := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases t <;> omega
  rw [e1, ← e2, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton,
    if_pos ⟨le_refl 4, by simp⟩, if_pos ⟨by omega, by rw [show p + 3 - 4 = p - 1 by omega]⟩,
    if_pos ⟨by omega, ⟨2, by omega⟩⟩]
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem natDeg_Dp (R : Type*) [CommRing R] (k : ℕ) : (Dp R k).natDegree ≤ k := by
  induction k with
  | zero => simp [Dp]
  | succ n ih =>
    rw [Dp, prod_range_succ]
    rw [Dp] at ih
    have := natDegree_X_sub_C_le (n : R)
    exact natDegree_mul_le.trans (by omega)

theorem natDeg_Ap (R : Type*) [CommRing R] (k : ℕ) : (Ap R k).natDegree ≤ k := by
  induction k with
  | zero => simp [Ap]
  | succ n ih =>
    rw [Ap, prod_range_succ]
    rw [Ap] at ih
    have : (X + C ((n : R) + 1)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le ((natDegree_C _).le.trans (Nat.zero_le 1)))
    exact natDegree_mul_le.trans (by omega)

theorem natDeg_Bc (R : Type*) [CommRing R] (w : R) (k : ℕ) : (Bc R w k).natDegree ≤ 3 * k := by
  unfold Bc
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_C_mul_le w (Dp R k ^ 2)
  have h2 : (Dp R k ^ 2).natDegree ≤ 2 * k := (natDegree_pow_le).trans (by have := natDeg_Dp R k; nlinarith)
  have h3 := natDeg_Ap R k
  omega

theorem natDeg_comp1 (R : Type*) [CommRing R] (f q : R[X]) (n : ℕ) (hf : f.natDegree ≤ n) (hq : q.natDegree ≤ 1) :
    (f.comp q).natDegree ≤ n :=
  (natDegree_comp_le).trans (by nlinarith)

theorem natDeg_cP (p k l : ℕ) : (cP p k l).natDegree ≤ 3 * (k + l) := by
  unfold cP
  refine (natDegree_mul_le).trans ?_
  have h1 := natDeg_Bc (ZMod p) (wb p k) k
  have h2 := natDeg_comp1 (ZMod p) _ (-1 - X) _ (natDeg_Bc (ZMod p) (wb p l) l)
    ((natDegree_sub_le _ _).trans (by simp [natDegree_X_le]))
  omega

theorem natDeg_cM (p k l : ℕ) : (cM p k l).natDegree ≤ 3 * (k + l) := by
  unfold cM
  refine (natDegree_mul_le).trans ?_
  have h1 := natDeg_Bc (ZMod p) (wb p k) k
  have h2 := natDeg_comp1 (ZMod p) _ (-X) _ (natDeg_Bc (ZMod p) (wb p l) l) (by simp [natDegree_X_le])
  omega

theorem crit_P_of (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p)
    (hc : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0)
    (hd : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff 4 else 0) = 0) :
    Crit p (Pbar p) = 0 := by
  rw [Pbar_eq, crit_sum]
  have : ∀ k ∈ range p, Crit p (∑ l ∈ range p, cP p k l) =
      ∑ l ∈ range p, (-(if k + l < p then (cP p k l).coeff 4 else 0) + (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0)) := by
    intro k _
    rw [crit_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l < p
    · rw [if_pos hkl, if_pos hkl, crit_low p h7 _ ((natDeg_cP p k l).trans (by omega))]
    · rw [if_neg hkl, if_neg hkl, high_P p k l (by omega)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hc, hd]; ring

theorem crit_M_of (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p)
    (hc : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0)
    (hd : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff 4 else 0) = 0) :
    Crit p (Mbar p) = 0 := by
  rw [Mbar_eq, crit_sum]
  have : ∀ k ∈ range p, Crit p (∑ l ∈ range p, cM p k l) =
      ∑ l ∈ range p, (-(if k + l ≤ p then (cM p k l).coeff 4 else 0) + (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0)) := by
    intro k _
    rw [crit_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l ≤ p
    · rw [if_pos hkl, if_pos hkl, crit_low p h7 _ ((natDeg_cM p k l).trans (by omega))]
    · rw [if_neg hkl, if_neg hkl, high_M p k l (by omega)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hc, hd]; ring

section ps
variable {F : Type*} [Field F]

def PSd (G : F[X]) (P s1 s2 s3 : F) : Prop :=
  G.coeff 0 = P ∧ G.coeff 1 = P * s1 ∧ 2 * G.coeff 2 = P * (s1 ^ 2 - s2) ∧
    6 * G.coeff 3 = P * (s1 ^ 3 - 3 * s1 * s2 + 2 * s3)

theorem coeff_mul_0 (G H : F[X]) : (G * H).coeff 0 = G.coeff 0 * H.coeff 0 := by
  simp [coeff_mul]

theorem coeff_mul_1 (G H : F[X]) : (G * H).coeff 1 = G.coeff 0 * H.coeff 1 + G.coeff 1 * H.coeff 0 := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ]

theorem coeff_mul_2 (G H : F[X]) :
    (G * H).coeff 2 = G.coeff 0 * H.coeff 2 + G.coeff 1 * H.coeff 1 + G.coeff 2 * H.coeff 0 := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  ring

theorem coeff_mul_3 (G H : F[X]) :
    (G * H).coeff 3 = G.coeff 0 * H.coeff 3 + G.coeff 1 * H.coeff 2 + G.coeff 2 * H.coeff 1 +
      G.coeff 3 * H.coeff 0 := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  ring

theorem PSd_mul {G H : F[X]} {P s1 s2 s3 Q t1 t2 t3 : F} (hG : PSd G P s1 s2 s3) (hH : PSd H Q t1 t2 t3) :
    PSd (G * H) (P * Q) (s1 + t1) (s2 + t2) (s3 + t3) := by
  obtain ⟨g0, g1, g2, g3⟩ := hG
  obtain ⟨h0, h1, h2, h3⟩ := hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_mul_0, g0, h0]
  · rw [coeff_mul_1, g0, g1, h0, h1]; ring
  · rw [coeff_mul_2, g0, g1, h0, h1]
    linear_combination P * h2 + Q * g2
  · rw [coeff_mul_3, g0, g1, h0, h1]
    linear_combination P * h3 + 3 * P * s1 * h2 + 3 * Q * t1 * g2 + Q * g3

theorem PSd_one : PSd (1 : F[X]) 1 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_one]

theorem PSd_lin (a : F) (ha : a ≠ 0) : PSd (X + C a) a a⁻¹ (a⁻¹ ^ 2) (a⁻¹ ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [coeff_X, ha]
  · rw [show (X + C a : F[X]).coeff 2 = 0 by simp [coeff_X]]; ring
  · rw [show (X + C a : F[X]).coeff 3 = 0 by simp [coeff_X]]; ring

theorem PSd_C_mul {G : F[X]} {P s1 s2 s3 : F} (c : F) (hG : PSd G P s1 s2 s3) :
    PSd (C c * G) (c * P) s1 s2 s3 := by
  obtain ⟨g0, g1, g2, g3⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_C_mul, g0]
  · rw [coeff_C_mul, g1]; ring
  · rw [coeff_C_mul]; linear_combination c * g2
  · rw [coeff_C_mul]; linear_combination c * g3

theorem PSd_prod (f : ℕ → F) (n : ℕ) (hf : ∀ i, i < n → f i ≠ 0) :
    PSd (∏ i ∈ range n, (X + C (f i))) (∏ i ∈ range n, f i) (∑ i ∈ range n, (f i)⁻¹)
      (∑ i ∈ range n, ((f i)⁻¹) ^ 2) (∑ i ∈ range n, ((f i)⁻¹) ^ 3) := by
  induction n with
  | zero => simpa using PSd_one
  | succ n ih =>
    simp only [prod_range_succ, sum_range_succ]
    exact PSd_mul (ih (fun i hi => hf i (by omega))) (PSd_lin _ (hf n (by omega)))

theorem PSd_pow2 {G : F[X]} {P s1 s2 s3 : F} (hG : PSd G P s1 s2 s3) :
    PSd (G ^ 2) (P ^ 2) (2 * s1) (2 * s2) (2 * s3) := by
  have := PSd_mul hG hG
  rw [pow_two, pow_two]
  convert this using 1 <;> ring

end ps

section rep
variable (R : Type*) [CommRing R]

noncomputable def Pr (f : ℕ → R) (n : ℕ) : R[X] := ∏ i ∈ range n, (X + C (f i))

theorem Dp_Pr (n : ℕ) : Dp R n = Pr R (fun i => -(i : R)) n := by
  unfold Dp Pr
  apply Finset.prod_congr rfl
  intro i _
  rw [C_neg, sub_eq_add_neg]

theorem Ap_Pr (n : ℕ) : Ap R n = Pr R (fun i => (i : R) + 1) n := rfl

theorem Pr_succ0 (f : ℕ → R) (h0 : f 0 = 0) (n : ℕ) : Pr R f (n + 1) = X * Pr R (fun i => f (i + 1)) n := by
  unfold Pr
  rw [prod_range_succ', h0, C_0, add_zero, mul_comm]

theorem Pr_comp (f g : ℕ → R) (q : R[X]) (n : ℕ) (h : ∀ i, (X + C (f i)).comp q = -(X + C (g i))) :
    (Pr R f n).comp q = (-1) ^ n * Pr R g n := by
  induction n with
  | zero => simp [Pr]
  | succ n ih =>
    unfold Pr at ih ⊢
    rw [prod_range_succ, prod_range_succ, mul_comp, ih, h, pow_succ]
    ring

theorem Dp_comp1 (n : ℕ) : (Dp R n).comp (-1 - X) = (-1) ^ n * Ap R n := by
  rw [Dp_Pr, Ap_Pr]
  apply Pr_comp
  intro i
  rw [add_comp, X_comp, C_comp]
  simp only [C_add, C_1, C_neg]
  ring

theorem Ap_comp1 (n : ℕ) : (Ap R n).comp (-1 - X) = (-1) ^ n * Dp R n := by
  rw [Dp_Pr, Ap_Pr]
  apply Pr_comp
  intro i
  rw [add_comp, X_comp, C_comp]
  simp only [C_add, C_1, C_neg]
  ring

theorem Dp_comp2 (n : ℕ) : (Dp R n).comp (-X) = (-1) ^ n * Pr R (fun i => (i : R)) n := by
  rw [Dp_Pr]
  apply Pr_comp
  intro i
  rw [add_comp, X_comp, C_comp]
  simp only [C_neg]
  ring

theorem Ap_comp2 (n : ℕ) : (Ap R n).comp (-X) = (-1) ^ n * Pr R (fun i => -((i : R) + 1)) n := by
  rw [Ap_Pr]
  apply Pr_comp
  intro i
  rw [add_comp, X_comp, C_comp]
  simp only [C_add, C_1, C_neg]
  ring

theorem sq_neg_one_pow (n : ℕ) : ((-1 : R[X]) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- B_k = X^2 * G_B. -/
theorem B_rep (w : R) (n : ℕ) :
    Bc R w (n + 1) = X ^ 2 * (C w * Pr R (fun i => -((i : R) + 1)) n ^ 2 * Pr R (fun i => (i : R) + 1) (n + 1)) := by
  unfold Bc
  rw [Dp_Pr, Pr_succ0 R _ (by simp), Ap_Pr]
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev]
  ring_nf

theorem Bt_rep (w : R) (n : ℕ) :
    (Bc R w (n + 1)).comp (-1 - X) =
      X * (C (w * (-1) ^ (n + 1)) * Pr R (fun i => (i : R) + 1) (n + 1) ^ 2 * Pr R (fun i => -((i : R) + 1)) n) := by
  unfold Bc
  rw [mul_comp, mul_comp, pow_comp, C_comp, Dp_comp1, Ap_comp1, Dp_Pr, Pr_succ0 R _ (by simp), Ap_Pr]
  have h := sq_neg_one_pow R (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, C_mul, C_pow, C_neg, C_1]
  linear_combination (X * C w * Pr R (fun i => (i : R) + 1) (n + 1) ^ 2 * Pr R (fun i => -1 + -(i : R)) n *
    (-1) ^ (n + 1)) * h

theorem Bm_rep (w : R) (n : ℕ) :
    (Bc R w (n + 1)).comp (-X) =
      X ^ 2 * (C (w * (-1) ^ (n + 1)) * Pr R (fun i => (i : R) + 1) n ^ 2 * Pr R (fun i => -((i : R) + 1)) (n + 1)) := by
  unfold Bc
  rw [mul_comp, mul_comp, pow_comp, C_comp, Dp_comp2, Ap_comp2, Pr_succ0 R _ (by simp)]
  have h := sq_neg_one_pow R (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, C_mul, C_pow, C_neg, C_1]
  linear_combination (X ^ 2 * C w * Pr R (fun i => (i : R) + 1) n ^ 2 * Pr R (fun i => -1 + -(i : R)) (n + 1) *
    (-1) ^ (n + 1)) * h

end rep

section cf
variable (p : ℕ) [Fact p.Prime]

noncomputable def hs (r n : ℕ) : ZMod p := ∑ i ∈ range n, ((i : ZMod p)⁻¹) ^ r

theorem hs_succ (r n : ℕ) : hs p r (n + 1) = hs p r n + ((n : ZMod p)⁻¹) ^ r := by
  unfold hs; rw [sum_range_succ]

theorem hs_shift (r n : ℕ) (hr : 0 < r) :
    ∑ i ∈ range n, (((i : ZMod p) + 1)⁻¹) ^ r = hs p r (n + 1) := by
  unfold hs
  rw [sum_range_succ']
  simp [zero_pow hr.ne']

theorem ne0 (i : ℕ) (hi : i + 1 < p) : ((i : ZMod p) + 1) ≠ 0 := by
  have := OMA.P726LF.unit_lt p (i + 1) (by omega) (by omega)
  push_cast at this; exact this

theorem fact_ne0 (n : ℕ) (hn : n < p) : ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Nat.Prime.dvd_factorial (Fact.out)).mp h) (by omega)

theorem prod_pos (n : ℕ) : ∏ i ∈ range n, ((i : ZMod p) + 1) = ((n.factorial : ℕ) : ZMod p) := by
  rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl

theorem PSd_pos (n : ℕ) (hn : n < p) :
    PSd (Pr (ZMod p) (fun i => (i : ZMod p) + 1) n) ((n.factorial : ℕ) : ZMod p)
      (hs p 1 (n + 1)) (hs p 2 (n + 1)) (hs p 3 (n + 1)) := by
  have h := PSd_prod (fun i => (i : ZMod p) + 1) n (fun i hi => ne0 p i (by omega))
  rw [prod_pos, show ∑ i ∈ range n, ((i : ZMod p) + 1)⁻¹ = ∑ i ∈ range n, (((i : ZMod p) + 1)⁻¹) ^ 1 by simp,
    hs_shift p 1 n (by norm_num), hs_shift p 2 n (by norm_num), hs_shift p 3 n (by norm_num)] at h
  exact h

theorem PSd_neg (n : ℕ) (hn : n < p) :
    PSd (Pr (ZMod p) (fun i => -((i : ZMod p) + 1)) n) ((-1) ^ n * ((n.factorial : ℕ) : ZMod p))
      (-hs p 1 (n + 1)) (hs p 2 (n + 1)) (-hs p 3 (n + 1)) := by
  have h := PSd_prod (fun i => -((i : ZMod p) + 1)) n (fun i hi => neg_ne_zero.mpr (ne0 p i (by omega)))
  have e0 : ∏ i ∈ range n, -((i : ZMod p) + 1) = (-1) ^ n * ((n.factorial : ℕ) : ZMod p) := by
    rw [← prod_pos, show ∏ i ∈ range n, -((i : ZMod p) + 1) = ∏ i ∈ range n, ((-1) * ((i : ZMod p) + 1)) from
      Finset.prod_congr rfl (fun i _ => by ring), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have e1 : ∑ i ∈ range n, (-((i : ZMod p) + 1))⁻¹ = -hs p 1 (n + 1) := by
    rw [← hs_shift p 1 n (by norm_num), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [inv_neg]; ring
  have e2 : ∑ i ∈ range n, ((-((i : ZMod p) + 1))⁻¹) ^ 2 = hs p 2 (n + 1) := by
    rw [← hs_shift p 2 n (by norm_num)]
    apply Finset.sum_congr rfl; intro i _; rw [inv_neg]; ring
  have e3 : ∑ i ∈ range n, ((-((i : ZMod p) + 1))⁻¹) ^ 3 = -hs p 3 (n + 1) := by
    rw [← hs_shift p 3 n (by norm_num), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [inv_neg]; ring
  rw [e0, e1, e2, e3] at h
  exact h

end cf

section vals
variable (p : ℕ) [Fact p.Prime]

theorem six_ne (h7 : 7 ≤ p) : (6 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)

theorem wb0 : wb p 0 = 1 := by simp [wb]

theorem Bc0 (R : Type*) [CommRing R] (w : R) : Bc R w 0 = C w := by simp [Bc, Dp, Ap]

theorem negsq (n : ℕ) : ((-1 : ZMod p) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem PB (n : ℕ) (hn : n + 1 < p) :
    wb p (n + 1) * (((-1) ^ n * ((n.factorial : ℕ) : ZMod p)) ^ 2 * (((n + 1).factorial : ℕ) : ZMod p)) =
      ((((n + 1 : ℕ) : ZMod p))⁻¹) ^ 2 := by
  have hf := fact_ne0 p n (by omega)
  have h1 := ne0 p n hn
  unfold wb
  rw [mul_pow, negsq, one_mul, Nat.factorial_succ]
  push_cast
  field_simp

theorem PT (n : ℕ) (hn : n + 1 < p) :
    wb p (n + 1) * (-1) ^ (n + 1) * ((((n + 1).factorial : ℕ) : ZMod p) ^ 2 * ((-1) ^ n * ((n.factorial : ℕ) : ZMod p))) =
      -(((n + 1 : ℕ) : ZMod p))⁻¹ := by
  have hf := fact_ne0 p n (by omega)
  have h1 := ne0 p n hn
  unfold wb
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  rcases neg_one_pow_eq_or (ZMod p) n with h | h <;> simp only [h] <;> field_simp <;> ring_nf <;> simp [h]

theorem PM (n : ℕ) (hn : n + 1 < p) :
    wb p (n + 1) * (-1) ^ (n + 1) * (((n.factorial : ℕ) : ZMod p) ^ 2 * ((-1) ^ (n + 1) * (((n + 1).factorial : ℕ) : ZMod p))) =
      ((((n + 1 : ℕ) : ZMod p))⁻¹) ^ 2 := by
  have hf := fact_ne0 p n (by omega)
  have h1 := ne0 p n hn
  unfold wb
  rw [Nat.factorial_succ]
  push_cast
  rcases neg_one_pow_eq_or (ZMod p) (n + 1) with h | h <;> rw [h] <;> field_simp

end vals

section co
variable (p : ℕ) [Fact p.Prime]

theorem PSd_congr {G : (ZMod p)[X]} {P s1 s2 s3 P' s1' s2' s3' : ZMod p} (h : PSd G P s1 s2 s3)
    (e0 : P = P') (e1 : s1 = s1') (e2 : s2 = s2') (e3 : s3 = s3') : PSd G P' s1' s2' s3' := by
  subst e0 e1 e2 e3; exact h

theorem dB (n : ℕ) (hn : n + 1 < p) :
    PSd (C (wb p (n + 1)) * Pr (ZMod p) (fun i => -((i : ZMod p) + 1)) n ^ 2 * Pr (ZMod p) (fun i => (i : ZMod p) + 1) (n + 1))
      ((((n + 1 : ℕ) : ZMod p))⁻¹ ^ 2) ((((n + 1 : ℕ) : ZMod p))⁻¹ - hs p 1 (n + 1))
      (3 * hs p 2 (n + 1) + (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 2) (-hs p 3 (n + 1) + (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 3) := by
  rw [mul_assoc]
  refine PSd_congr p (PSd_C_mul _ (PSd_mul (PSd_pow2 (PSd_neg p n (by omega))) (PSd_pos p (n + 1) hn))) ?_ ?_ ?_ ?_
  · exact PB p n hn
  all_goals rw [hs_succ p _ (n + 1)]; ring

theorem dT (n : ℕ) (hn : n + 1 < p) :
    PSd (C (wb p (n + 1) * (-1) ^ (n + 1)) * Pr (ZMod p) (fun i => (i : ZMod p) + 1) (n + 1) ^ 2 *
        Pr (ZMod p) (fun i => -((i : ZMod p) + 1)) n)
      (-(((n + 1 : ℕ) : ZMod p))⁻¹) (hs p 1 (n + 1) + 2 * (((n + 1 : ℕ) : ZMod p))⁻¹)
      (3 * hs p 2 (n + 1) + 2 * (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 2) (hs p 3 (n + 1) + 2 * (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 3) := by
  rw [mul_assoc]
  refine PSd_congr p (PSd_C_mul _ (PSd_mul (PSd_pow2 (PSd_pos p (n + 1) hn)) (PSd_neg p n (by omega)))) ?_ ?_ ?_ ?_
  · rw [← PT p n hn]
  all_goals rw [hs_succ p _ (n + 1)]; ring

theorem dM (n : ℕ) (hn : n + 1 < p) :
    PSd (C (wb p (n + 1) * (-1) ^ (n + 1)) * Pr (ZMod p) (fun i => (i : ZMod p) + 1) n ^ 2 *
        Pr (ZMod p) (fun i => -((i : ZMod p) + 1)) (n + 1))
      ((((n + 1 : ℕ) : ZMod p))⁻¹ ^ 2) (hs p 1 (n + 1) - (((n + 1 : ℕ) : ZMod p))⁻¹)
      (3 * hs p 2 (n + 1) + (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 2) (hs p 3 (n + 1) - (((n + 1 : ℕ) : ZMod p))⁻¹ ^ 3) := by
  rw [mul_assoc]
  refine PSd_congr p (PSd_C_mul _ (PSd_mul (PSd_pow2 (PSd_pos p n (by omega))) (PSd_neg p (n + 1) hn))) ?_ ?_ ?_ ?_
  · rw [← PM p n hn]
  all_goals rw [hs_succ p _ (n + 1)]; ring

noncomputable def bP (k : ℕ) : ZMod p :=
  2⁻¹ * ((k : ZMod p)⁻¹) ^ 2 * (((k : ZMod p)⁻¹ - hs p 1 k) ^ 2 - (3 * hs p 2 k + ((k : ZMod p)⁻¹) ^ 2))
noncomputable def bT (l : ℕ) : ZMod p :=
  6⁻¹ * (-(l : ZMod p)⁻¹) * ((hs p 1 l + 2 * (l : ZMod p)⁻¹) ^ 3 -
    3 * (hs p 1 l + 2 * (l : ZMod p)⁻¹) * (3 * hs p 2 l + 2 * ((l : ZMod p)⁻¹) ^ 2) +
    2 * (hs p 3 l + 2 * ((l : ZMod p)⁻¹) ^ 3))
noncomputable def bM (l : ℕ) : ZMod p :=
  2⁻¹ * ((l : ZMod p)⁻¹) ^ 2 * ((hs p 1 l - (l : ZMod p)⁻¹) ^ 2 - (3 * hs p 2 l + ((l : ZMod p)⁻¹) ^ 2))
noncomputable def aP (k l : ℕ) : ZMod p :=
  ((k : ZMod p)⁻¹) ^ 2 * (-(l : ZMod p)⁻¹) * (((k : ZMod p)⁻¹ - hs p 1 k) + (hs p 1 l + 2 * (l : ZMod p)⁻¹))
noncomputable def aM (k l : ℕ) : ZMod p := ((k : ZMod p)⁻¹) ^ 2 * ((l : ZMod p)⁻¹) ^ 2
noncomputable def vP (k l : ℕ) : ZMod p :=
  aP p k l + (if l = 0 then bP p k else 0) + (if k = 0 then bT p l else 0)
noncomputable def vM (k l : ℕ) : ZMod p :=
  aM p k l + (if l = 0 then bP p k else 0) + (if k = 0 then bM p l else 0)

theorem inv_two_mul {a b : ZMod p} (h2 : (2 : ZMod p) ≠ 0) (h : 2 * a = b) : a = 2⁻¹ * b := by
  rw [← h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

theorem inv_six_mul {a b : ZMod p} (h6 : (6 : ZMod p) ≠ 0) (h : 6 * a = b) : a = 6⁻¹ * b := by
  rw [← h, ← mul_assoc, inv_mul_cancel₀ h6, one_mul]

theorem reassoc3 (A B : (ZMod p)[X]) : X ^ 2 * A * (X * B) = X ^ 3 * (A * B) := by ring
theorem reassoc4 (A B : (ZMod p)[X]) : X ^ 2 * A * (X ^ 2 * B) = X ^ 4 * (A * B) := by ring

theorem cP4 (h7 : 7 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p) : (cP p k l).coeff 4 = vP p k l := by
  have h2 := OMA.P726LF.two_ne p Fact.out h7
  have h6 := six_ne p h7
  unfold cP
  rcases k with _ | a <;> rcases l with _ | b
  · simp [Bc0, wb0, vP, aP, bP, bT, coeff_one]
  · rw [Bc0, wb0, Bt_rep, C_1, one_mul, show (4 : ℕ) = 3 + 1 from rfl, coeff_X_mul]
    obtain ⟨_, _, _, e3⟩ := dT p b hl
    rw [inv_six_mul p h6 e3]
    simp [vP, aP, bT]; ring
  · rw [Bc0, wb0, C_comp, C_1, mul_one, B_rep, show (4 : ℕ) = 2 + 2 from rfl, coeff_X_pow_mul]
    obtain ⟨_, _, e2, _⟩ := dB p a hk
    rw [inv_two_mul p h2 e2]
    simp [vP, aP, bP]; ring
  · rw [B_rep, Bt_rep, reassoc3, show (4 : ℕ) = 1 + 3 from rfl, coeff_X_pow_mul, coeff_mul_1]
    obtain ⟨g0, g1, _, _⟩ := dB p a hk
    obtain ⟨t0, t1, _, _⟩ := dT p b hl
    rw [g0, g1, t0, t1]
    simp only [vP, aP, if_neg (Nat.succ_ne_zero _), add_zero]
    ring

theorem cM4 (h7 : 7 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p) : (cM p k l).coeff 4 = vM p k l := by
  have h2 := OMA.P726LF.two_ne p Fact.out h7
  unfold cM
  rcases k with _ | a <;> rcases l with _ | b
  · simp [Bc0, wb0, vM, aM, bP, bM, coeff_one]
  · rw [Bc0, wb0, Bm_rep, C_1, one_mul, show (4 : ℕ) = 2 + 2 from rfl, coeff_X_pow_mul]
    obtain ⟨_, _, e2, _⟩ := dM p b hl
    rw [inv_two_mul p h2 e2]
    simp [vM, aM, bM]; ring
  · rw [Bc0, wb0, C_comp, C_1, mul_one, B_rep, show (4 : ℕ) = 2 + 2 from rfl, coeff_X_pow_mul]
    obtain ⟨_, _, e2, _⟩ := dB p a hk
    rw [inv_two_mul p h2 e2]
    simp [vM, aM, bP]; ring
  · rw [B_rep, Bm_rep, reassoc4, show (4 : ℕ) = 0 + 4 from rfl, coeff_X_pow_mul, coeff_mul_0]
    obtain ⟨g0, _, _, _⟩ := dB p a hk
    obtain ⟨m0, _, _, _⟩ := dM p b hl
    rw [g0, m0]
    simp only [vM, aM, if_neg (Nat.succ_ne_zero _), add_zero]

end co

section sm
variable (p : ℕ) [Fact p.Prime]
open OMA.P726LF

theorem hs1_eq (k : ℕ) : hs p 1 k = ∑ i ∈ range k, (i : ZMod p)⁻¹ := by simp [hs]

theorem hs_full (h7 : 7 ≤ p) : hs p 1 p = 0 := by
  have h := pre_refl p 1 (by norm_num) (by omega) 0 (by omega)
  simp only [Nat.sub_zero, zero_add, range_one, sum_singleton, Nat.cast_zero, inv_zero, zero_pow one_ne_zero,
    mul_zero] at h
  exact h

theorem inv4_sum (h7 : 7 ≤ p) : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 4 = 0 := by
  have h := mono_sum p h7 0
  simpa using h

theorem cube_sum (h7 : 7 ≤ p) : ∑ l ∈ range p, (l : ZMod p)⁻¹ * hs p 1 l ^ 3 = 0 := by
  have hp : p.Prime := Fact.out
  have hA := w4_A p hp h7
  have hC := w4_C p hp h7
  have h4 := inv4_sum p h7
  have h2 := two_ne p hp h7
  have ht := Finset.sum_range_sub (fun l => hs p 1 l ^ 4) p
  rw [hs_full p h7] at ht
  simp only [hs_succ, pow_one] at ht
  have e : ∀ l ∈ range p, (hs p 1 l + (l : ZMod p)⁻¹) ^ 4 - hs p 1 l ^ 4 =
      4 * ((l : ZMod p)⁻¹ * hs p 1 l ^ 3) + 6 * (((l : ZMod p)⁻¹) ^ 2 * hs p 1 l ^ 2) +
        4 * (((l : ZMod p)⁻¹) ^ 3 * hs p 1 l) + ((l : ZMod p)⁻¹) ^ 4 := fun l _ => by ring
  rw [Finset.sum_congr rfl e] at ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  simp only [hs1_eq] at ht ⊢
  rw [hA, hC, h4] at ht
  have h4' : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  simp at ht
  rcases ht with h | h
  · exact absurd h h4'
  · simpa [hs1_eq] using h

theorem sum_bP (h7 : 7 ≤ p) : ∑ k ∈ range p, bP p k = 0 := by
  have hp : p.Prime := Fact.out
  have hA := w4_A p hp h7
  have hB := w4_B p hp h7
  have hC := w4_C p hp h7
  have e : ∀ k ∈ range p, bP p k = 2⁻¹ * (-2 * (((k : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range k, (i : ZMod p)⁻¹) +
      ((k : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range k, (i : ZMod p)⁻¹) ^ 2 -
      3 * (((k : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range k, ((i : ZMod p)⁻¹) ^ 2)) := fun k _ => by
    unfold bP; rw [hs1_eq]; unfold hs; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hA, hB, hC]
  ring

theorem sum_bM (h7 : 7 ≤ p) : ∑ l ∈ range p, bM p l = 0 := by
  have hp : p.Prime := Fact.out
  have hA := w4_A p hp h7
  have hB := w4_B p hp h7
  have hC := w4_C p hp h7
  have e : ∀ k ∈ range p, bM p k = 2⁻¹ * (-2 * (((k : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range k, (i : ZMod p)⁻¹) +
      ((k : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range k, (i : ZMod p)⁻¹) ^ 2 -
      3 * (((k : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range k, ((i : ZMod p)⁻¹) ^ 2)) := fun k _ => by
    unfold bM; rw [hs1_eq]; unfold hs; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hA, hB, hC]
  ring

theorem sum_bT (h7 : 7 ≤ p) : ∑ l ∈ range p, bT p l = 0 := by
  have hp : p.Prime := Fact.out
  have hA := w4_A p hp h7
  have hA' := w4_A' p hp h7
  have hB := w4_B p hp h7
  have hC := w4_C p hp h7
  have hZ := zZ p hp h7
  have hc := cube_sum p h7
  simp only [hs1_eq] at hc
  have e : ∀ l ∈ range p, bT p l = -6⁻¹ * (((l : ZMod p)⁻¹ * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 3) +
      6 * (((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2) +
      6 * (((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹) -
      9 * ((l : ZMod p)⁻¹ * (∑ i ∈ range l, (i : ZMod p)⁻¹) * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2) -
      18 * (((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2) +
      2 * ((l : ZMod p)⁻¹ * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 3)) := fun l _ => by
    unfold bT; rw [hs1_eq]; unfold hs; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hA, hA', hB, hC, hZ, hc]
  ring

theorem refl_sum (F : ℕ → ZMod p) (hF0 : F 0 = 0) (hFp : F p = 0) :
    ∑ l ∈ range p, F l = ∑ m ∈ range p, F (p - m) := by
  have h1 := Finset.sum_range_reflect F (p + 1)
  simp only [Nat.add_sub_cancel] at h1
  rw [sum_range_succ, sum_range_succ, Nat.sub_self, hF0, hFp, add_zero, add_zero] at h1
  exact h1.symm

theorem sum_lt_ite (m n : ℕ) (hm : m ≤ n) (f : ℕ → ZMod p) :
    ∑ k ∈ range n, (if k < m then f k else 0) = ∑ k ∈ range m, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp only [mem_filter, mem_range]; omega

theorem aP_refl (h7 : 7 ≤ p) (k m : ℕ) (hm : m < p) :
    aP p k (p - m) = ((k : ZMod p)⁻¹) ^ 2 * (m : ZMod p)⁻¹ *
      ((k : ZMod p)⁻¹ - ∑ i ∈ range k, (i : ZMod p)⁻¹ + ∑ i ∈ range m, (i : ZMod p)⁻¹ - (m : ZMod p)⁻¹) := by
  have hr := pre_refl p 1 (by norm_num) (by omega) m (by omega)
  unfold aP
  rw [cast_refl p m hm.le, inv_neg, hs1_eq, hs1_eq]
  simp only [pow_one] at hr
  rw [hr, sum_range_succ]
  ring

theorem inner_P (h7 : 7 ≤ p) : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then aP p k l else 0) = 0 := by
  have hp : p.Prime := Fact.out
  rw [Finset.sum_comm]
  rw [refl_sum p (fun l => ∑ k ∈ range p, (if k + l < p then aP p k l else 0))
    (by simp [aP]) (by apply Finset.sum_eq_zero; intro k _; rw [if_neg (by omega)])]
  refine Eq.trans ?_ (triP p hp h7)
  apply Finset.sum_congr rfl
  intro m hm
  rw [mem_range] at hm
  rw [sum_range_succ, show (∑ k ∈ range p, if k + (p - m) < p then aP p k (p - m) else 0) =
      ∑ k ∈ range p, (if k < m then aP p k (p - m) else 0) from
      Finset.sum_congr rfl (fun k _ => by congr 1; apply propext; omega),
    sum_lt_ite p m p hm.le]
  simp only [aP_refl p h7 _ m hm]
  ring

theorem inner_M (h7 : 7 ≤ p) : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then aM p k l else 0) = 0 := by
  have hp : p.Prime := Fact.out
  rw [Finset.sum_comm]
  rw [refl_sum p (fun l => ∑ k ∈ range p, (if k + l ≤ p then aM p k l else 0))
    (by simp [aM]) (by apply Finset.sum_eq_zero; intro k _; simp [aM])]
  refine Eq.trans ?_ (triM p hp h7)
  apply Finset.sum_congr rfl
  intro m hm
  rw [mem_range] at hm
  rw [show (∑ k ∈ range p, if k + (p - m) ≤ p then aM p k (p - m) else 0) =
      ∑ k ∈ range p, (if k < m + 1 then aM p k (p - m) else 0) from
      Finset.sum_congr rfl (fun k _ => by congr 1; apply propext; omega),
    sum_lt_ite p (m + 1) p (by omega)]
  apply Finset.sum_congr rfl
  intro k _
  unfold aM
  rw [cast_refl p m hm.le, inv_neg, neg_sq]

theorem ite3 (c : Prop) [Decidable c] (x y z : ZMod p) :
    (if c then x + y + z else 0) = (if c then x else 0) + (if c then y else 0) + (if c then z else 0) := by
  split_ifs <;> simp

theorem leafD_P (h7 : 7 ≤ p) :
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff 4 else 0) = 0 := by
  have e : ∀ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff 4 else 0) =
      ∑ l ∈ range p, (if k + l < p then aP p k l else 0) + bP p k + (if k = 0 then ∑ l ∈ range p, bT p l else 0) := by
    intro k hk
    rw [mem_range] at hk
    rw [Finset.sum_congr rfl (fun l hl => by rw [cP4 p h7 k l hk (mem_range.mp hl), vP, ite3])]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_eq_single 0 (fun l _ hl => by simp [hl]) (fun h => absurd (mem_range.mpr (by omega)) h)]
      simp [hk]
    · split_ifs with h0
      · subst h0; apply Finset.sum_congr rfl; intro l hl; simp [mem_range.mp hl]
      · simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, inner_P p h7, sum_bP p h7,
    Finset.sum_ite_eq' (range p) 0, if_pos (mem_range.mpr (by omega)), sum_bT p h7]
  simp

theorem leafD_M (h7 : 7 ≤ p) :
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff 4 else 0) = 0 := by
  have e : ∀ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff 4 else 0) =
      ∑ l ∈ range p, (if k + l ≤ p then aM p k l else 0) + bP p k + (if k = 0 then ∑ l ∈ range p, bM p l else 0) := by
    intro k hk
    rw [mem_range] at hk
    rw [Finset.sum_congr rfl (fun l hl => by rw [cM4 p h7 k l hk (mem_range.mp hl), vM, ite3])]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_eq_single 0 (fun l _ hl => by simp [hl]) (fun h => absurd (mem_range.mpr (by omega)) h)]
      simp [hk.le]
    · split_ifs with h0
      · subst h0; apply Finset.sum_congr rfl; intro l hl; simp [(mem_range.mp hl).le]
      · simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, inner_M p h7, sum_bP p h7,
    Finset.sum_ite_eq' (range p) 0, if_pos (mem_range.mpr (by omega)), sum_bM p h7]
  simp

end sm

theorem u3_of_leafC
    (hP : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0)
    (hM : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) : U3 :=
  u3_of_crit (fun p hp h7 => by
    haveI := Fact.mk hp
    exact ⟨crit_P_of p h7 (hP p hp h7) (leafD_P p h7), crit_M_of p h7 (hM p hp h7) (leafD_M p h7)⟩)

end OMA.P726U3

end

-- ===== from P726U3C.lean =====
section

/-! U3 support, leaf (c): the coefficient (2p+2) sums over low cells. -/

namespace OMA.P726U3
open Polynomial Finset


section win
variable (p : ℕ) [Fact p.Prime]

noncomputable def W (a n : ℕ) : (ZMod p)[X] := ∏ t ∈ range n, (X - C (((a + t : ℕ) : ZMod p)))

theorem W_add (a n n' : ℕ) : W p a n * W p (a + n) n' = W p a (n + n') := by
  unfold W
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro t _
  rw [Nat.add_assoc]

theorem W_shift (a n : ℕ) : W p (a + p) n = W p a n := by
  unfold W
  apply prod_congr rfl
  intro t _
  congr 2
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (g : ZMod p → M) :
    ∑ k ∈ range p, g (k : ZMod p) = ∑ x : ZMod p, g x := by
  have hp := (Fact.out : p.Prime).pos
  apply Finset.sum_nbij' (i := fun k : ℕ => (k : ZMod p)) (j := fun x : ZMod p => x.val)
  · intro k _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro k hk; simp [ZMod.val_cast_of_lt (mem_range.mp hk)]
  · intro x _; simp
  · intro k _; rfl

theorem prod_range_zmod {M : Type*} [CommMonoid M] (g : ZMod p → M) :
    ∏ k ∈ range p, g (k : ZMod p) = ∏ x : ZMod p, g x := by
  have hp := (Fact.out : p.Prime).pos
  apply Finset.prod_nbij' (i := fun k : ℕ => (k : ZMod p)) (j := fun x : ZMod p => x.val)
  · intro k _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro k hk; simp [ZMod.val_cast_of_lt (mem_range.mp hk)]
  · intro x _; simp
  · intro k _; rfl

theorem W_zero_full : W p 0 p = X ^ p - X := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have hm : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp1
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hr
  have hc : Multiset.card (X ^ p - X : (ZMod p)[X]).roots = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hr, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1]
    simp
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc
  rw [hr] at h
  rw [← h]
  unfold W
  simp only [zero_add]
  rw [prod_range_zmod p (fun x => X - C x)]
  rfl

theorem W_full (a : ℕ) : W p a p = X ^ p - X := by
  induction a with
  | zero => exact W_zero_full p
  | succ a ih =>
    have h1 := W_add p a 1 p
    have h2 := W_add p a p 1
    rw [ih, W_shift p a 1] at h2
    rw [add_comm 1 p, ← h2] at h1
    have hne : W p a 1 ≠ 0 := by
      unfold W; simp only [range_one, prod_singleton]; exact X_sub_C_ne_zero _
    have := mul_left_cancel₀ hne (h1.trans (mul_comm _ _))
    exact this

end win

section vr
variable {R : Type*} [CommRing R] (p : ℕ)

noncomputable def Vr (r : R) : R[X] := ∑ i ∈ range p, X ^ i * C r ^ (p - 1 - i)

theorem Vr_coeff (r : R) (j : ℕ) : (Vr p r).coeff j = if j < p then r ^ (p - 1 - j) else 0 := by
  unfold Vr
  rw [finsetSum_coeff]
  have h : ∀ i, (X ^ i * C r ^ (p - 1 - i) : R[X]) = C (r ^ (p - 1 - i)) * X ^ i := fun i => by
    rw [C_pow, mul_comm]
  simp_rw [h, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_range]

theorem Vr_map {S : Type*} [CommRing S] (φ : R →+* S) (r : R) : (Vr p r).map φ = Vr p (φ r) := by
  simp [Vr, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

theorem Vr_natDeg (r : R) : (Vr p r).natDegree ≤ p - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => by
    rw [Vr_coeff]
    split_ifs with h
    · omega
    · rfl)

end vr

section ext
variable (p : ℕ) [Fact p.Prime]

theorem Vr_mul (r : ZMod p) : (X - C r) * Vr p r = X ^ p - C r := by
  unfold Vr
  rw [mul_comm, geom_sum₂_mul, ← C_pow, ZMod.pow_card]

noncomputable def Qw (a n : ℕ) : (ZMod p)[X] := ∏ t ∈ range n, (X ^ p - C (((a + t : ℕ) : ZMod p)))
noncomputable def Vw (a n : ℕ) : (ZMod p)[X] := ∏ t ∈ range n, Vr p (((a + t : ℕ) : ZMod p))

theorem W_Vw (a n : ℕ) : W p a n * Vw p a n = Qw p a n := by
  unfold W Vw Qw
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun t _ => Vr_mul p _)

theorem Qw_natDeg (a n : ℕ) : (Qw p a n).natDegree ≤ n * p := by
  unfold Qw
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ t ∈ range n, (X ^ p - C (((a + t : ℕ) : ZMod p)) : (ZMod p)[X]).natDegree ≤ p := fun t _ =>
    (natDegree_sub_le _ _).trans (by rw [natDegree_X_pow, natDegree_C]; omega)
  refine (sum_le_sum this).trans ?_
  simp

theorem Vw_natDeg (a n : ℕ) : (Vw p a n).natDegree ≤ n * (p - 1) := by
  unfold Vw
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum (fun t _ => Vr_natDeg p _)).trans ?_
  simp

theorem ext_step (F : (ZMod p)[X]) (D s : ℕ) (r : ZMod p) (hF : F.natDegree ≤ D) (hs : D < s + p) :
    (F * (X ^ p - C r)).coeff (s + p) = F.coeff s := by
  rw [mul_sub, coeff_sub, coeff_mul_X_pow, coeff_mul_C, coeff_eq_zero_of_natDegree_lt (n := s + p) (by omega), zero_mul,
    sub_zero]

theorem ext_Q (a n : ℕ) : ∀ (F : (ZMod p)[X]) (D s : ℕ), F.natDegree ≤ D → D < s + p →
    (F * Qw p a n).coeff (s + n * p) = F.coeff s := by
  induction n with
  | zero => intro F D s _ _; simp [Qw]
  | succ n ih =>
    intro F D s hF hD
    have hQ : Qw p a (n + 1) = Qw p a n * (X ^ p - C (((a + n : ℕ) : ZMod p))) := by
      unfold Qw; rw [prod_range_succ]
    have hq := Qw_natDeg p a n
    have hdeg : (F * Qw p a n).natDegree ≤ D + n * p :=
      natDegree_mul_le.trans (by linarith)
    rw [hQ, ← mul_assoc, show s + (n + 1) * p = (s + n * p) + p by ring,
      ext_step p _ (D + n * p) _ _ hdeg (by linarith), ih F D s hF hD]

theorem extract (F H : (ZMod p)[X]) (a1 n1 a2 n2 D s : ℕ) (hF : F.natDegree ≤ D) (hD : D < s + p)
    (hid : F * (W p a1 n1 ^ 2 * W p a2 n2) = H) :
    F.coeff s = (H * (Vw p a1 n1 ^ 2 * Vw p a2 n2)).coeff (s + n1 * p + n1 * p + n2 * p) := by
  have e : H * (Vw p a1 n1 ^ 2 * Vw p a2 n2) = F * Qw p a1 n1 * Qw p a1 n1 * Qw p a2 n2 := by
    rw [← hid, ← W_Vw, ← W_Vw]; ring
  rw [e]
  have hq := Qw_natDeg p a1 n1
  have h1 : (F * Qw p a1 n1).natDegree ≤ D + n1 * p := natDegree_mul_le.trans (by linarith)
  have h2 : (F * Qw p a1 n1 * Qw p a1 n1).natDegree ≤ D + n1 * p + n1 * p :=
    natDegree_mul_le.trans (by linarith)
  rw [ext_Q p a2 n2 _ (D + n1 * p + n1 * p) _ h2 (by linarith), ext_Q p a1 n1 _ (D + n1 * p) _ h1 (by linarith),
    ext_Q p a1 n1 _ D _ hF hD]

theorem top_P (c : ZMod p) (V : (ZMod p)[X]) (j : ℕ) (hV : V.natDegree + 2 * p + 1 < j + 3 * p) :
    (C c * (X ^ p - X) ^ 3 * V).coeff (j + 3 * p) = c * V.coeff j := by
  have hE : (X ^ p - X : (ZMod p)[X]) ^ 3 =
      X ^ (3 * p) - (C 3 * X ^ (2 * p + 1) - C 3 * X ^ (p + 2) + X ^ 3) := by
    simp only [C_ofNat]; ring
  have hp1 := (Fact.out : p.Prime).one_lt
  have hd : (C 3 * X ^ (2 * p + 1) - C 3 * X ^ (p + 2) + X ^ 3 : (ZMod p)[X]).natDegree ≤ 2 * p + 1 := by
    apply natDegree_add_le_of_degree_le
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_X_pow_le _ _)
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [natDegree_X_pow]; omega
  have hz : ((C 3 * X ^ (2 * p + 1) - C 3 * X ^ (p + 2) + X ^ 3 : (ZMod p)[X]) * V).coeff (j + 3 * p) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  rw [hE, mul_sub, sub_mul, coeff_sub, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, hz,
    show X ^ (3 * p) * V = V * X ^ (3 * p) by ring, coeff_mul_X_pow, mul_zero, sub_zero]

theorem top_M (c : ZMod p) (V : (ZMod p)[X]) (j : ℕ) (hV : V.natDegree + 2 * p + 2 < j + (3 * p + 1)) :
    (C c * (X * (X ^ p - X) ^ 3) * V).coeff (j + (3 * p + 1)) = c * V.coeff j := by
  have hE : (X * (X ^ p - X) ^ 3 : (ZMod p)[X]) =
      X ^ (3 * p + 1) - (C 3 * X ^ (2 * p + 2) - C 3 * X ^ (p + 3) + X ^ 4) := by
    simp only [C_ofNat]; ring
  have hp1 := (Fact.out : p.Prime).one_lt
  have hd : (C 3 * X ^ (2 * p + 2) - C 3 * X ^ (p + 3) + X ^ 4 : (ZMod p)[X]).natDegree ≤ 2 * p + 2 := by
    apply natDegree_add_le_of_degree_le
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_X_pow_le _ _)
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [natDegree_X_pow]; omega
  have hz : ((C 3 * X ^ (2 * p + 2) - C 3 * X ^ (p + 3) + X ^ 4 : (ZMod p)[X]) * V).coeff (j + (3 * p + 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  rw [hE, mul_sub, sub_mul, coeff_sub, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, hz,
    show X ^ (3 * p + 1) * V = V * X ^ (3 * p + 1) by ring, coeff_mul_X_pow, mul_zero, sub_zero]

end ext

section filt
variable {R : Type*} [CommRing R]

def Filt (A : ℕ) (F : R[X][X]) : Prop := ∀ e s, A < e + s → (F.coeff e).coeff s = 0

theorem Filt_one : Filt 0 (1 : R[X][X]) := by
  intro e s h
  by_cases he : e = 0
  · subst he
    rw [coeff_one_zero, coeff_one]
    split_ifs with hs
    · omega
    · rfl
  · rw [coeff_one, if_neg he, coeff_zero]

theorem Filt_mul {A B : ℕ} {F G : R[X][X]} (hF : Filt A F) (hG : Filt B G) : Filt (A + B) (F * G) := by
  intro e s h
  rw [coeff_mul, finsetSum_coeff]
  apply sum_eq_zero
  intro x hx
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_mul]
  apply sum_eq_zero
  intro y hy
  rw [HasAntidiagonal.mem_antidiagonal] at hy
  by_cases h1 : A < x.1 + y.1
  · rw [hF _ _ h1, zero_mul]
  · rw [hG _ _ (by omega), mul_zero]

theorem Filt_prod (n A : ℕ) (f : ℕ → R[X][X]) (hf : ∀ t, Filt A (f t)) :
    Filt (n * A) (∏ t ∈ range n, f t) := by
  induction n with
  | zero => simpa using (Filt_one (R := R))
  | succ n ih => rw [prod_range_succ, Nat.succ_mul]; exact Filt_mul ih (hf n)

theorem Filt_Vr (p : ℕ) (ρ : R[X]) (hρ : ρ.natDegree ≤ 1) : Filt (p - 1) (Vr p ρ) := by
  intro e s h
  rw [Vr_coeff]
  split_ifs with he
  · apply coeff_eq_zero_of_natDegree_lt
    have h1 := natDegree_pow_le (p := ρ) (n := p - 1 - e)
    have h2 : (p - 1 - e) * ρ.natDegree ≤ p - 1 - e := mul_le_of_le_one_right (Nat.zero_le _) hρ
    omega
  · rfl

end filt

section vv
variable (p : ℕ) [Fact p.Prime]

noncomputable def VV (n1 n2 : ℕ) (d : ZMod p) : (ZMod p)[X][X] :=
  (∏ t ∈ range n1, Vr p (X + C (t : ZMod p) : (ZMod p)[X])) ^ 2 *
    ∏ t ∈ range n2, Vr p (-X + C ((t : ZMod p) - d) : (ZMod p)[X])

theorem VV_filt (n1 n2 : ℕ) (d : ZMod p) : Filt ((2 * n1 + n2) * (p - 1)) (VV p n1 n2 d) := by
  unfold VV
  have h1 := Filt_prod n1 (p - 1) _ (fun t => Filt_Vr p (X + C (t : ZMod p) : (ZMod p)[X])
    (by rw [natDegree_X_add_C]))
  have h2 := Filt_prod n2 (p - 1) _ (fun t => Filt_Vr p (-X + C ((t : ZMod p) - d) : (ZMod p)[X])
    ((natDegree_add_le _ _).trans (by simp)))
  have h3 := Filt_mul (Filt_mul h1 h1) h2
  rw [sq]
  convert h3 using 1
  ring

theorem VV_map (n1 n2 : ℕ) (d : ZMod p) (k a : ℕ) (ha : (a : ZMod p) = -(k : ZMod p) - d) :
    (VV p n1 n2 d).map (evalRingHom (k : ZMod p)) = Vw p k n1 ^ 2 * Vw p a n2 := by
  unfold VV Vw
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, Vr_map]
  congr 2
  · apply prod_congr rfl; intro t _; congr 1; simp
  · funext t; congr 1; simp [ha]; ring

theorem VV_coeff (n1 n2 : ℕ) (d : ZMod p) (k a : ℕ) (ha : (a : ZMod p) = -(k : ZMod p) - d) (j : ℕ) :
    (Vw p k n1 ^ 2 * Vw p a n2).coeff j = ((VV p n1 n2 d).coeff j).eval (k : ZMod p) := by
  rw [← VV_map p n1 n2 d k a ha, coeff_map, coe_evalRingHom]

theorem sum_eval_zero (f : (ZMod p)[X]) (hf : f.natDegree < p - 1) : ∑ x : ZMod p, f.eval x = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; rw [mem_range] at hi; omega),
    mul_zero]

theorem row_zero (n1 n2 m' idx : ℕ) (d : ZMod p) (f : ℕ → ZMod p)
    (hdeg : 3 * m' + (2 * n1 + n2) * (p - 1) < idx + (p - 1))
    (hf : ∀ k ∈ range p, f k = -(∏ t ∈ range m', ((k : ZMod p) + t + 1)) ^ 3 *
      ((VV p n1 n2 d).coeff idx).eval (k : ZMod p)) :
    ∑ k ∈ range p, f k = 0 := by
  have hfilt := VV_filt p n1 n2 d
  generalize (2 * n1 + n2) * (p - 1) = A at hfilt hdeg
  rw [sum_congr rfl hf]
  by_cases hi : A < idx
  · have h0 : (VV p n1 n2 d).coeff idx = 0 := by
      ext s; rw [coeff_zero]; exact hfilt idx s (by omega)
    simp [h0]
  · have hvd : ((VV p n1 n2 d).coeff idx).natDegree ≤ A - idx :=
      natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => hfilt idx N (by omega))
    set cp : (ZMod p)[X] := -(∏ t ∈ range m', (X + C ((t : ZMod p) + 1))) ^ 3 with hcp
    have hpd : (∏ t ∈ range m', (X + C ((t : ZMod p) + 1))).natDegree ≤ m' :=
      (natDegree_prod_le _ _).trans ((sum_le_sum (fun t _ => (natDegree_X_add_C _).le)).trans (by simp))
    have hcpd : cp.natDegree ≤ 3 * m' := by
      rw [hcp, natDegree_neg]
      exact natDegree_pow_le.trans (by omega)
    have e : ∀ k ∈ range p, -(∏ t ∈ range m', ((k : ZMod p) + t + 1)) ^ 3 *
        ((VV p n1 n2 d).coeff idx).eval (k : ZMod p) = (cp * (VV p n1 n2 d).coeff idx).eval (k : ZMod p) := by
      intro k _
      rw [eval_mul, hcp]
      simp [eval_prod, add_assoc]
    rw [sum_congr rfl e, sum_range_zmod p (fun x => (cp * (VV p n1 n2 d).coeff idx).eval x)]
    apply sum_eval_zero
    exact natDegree_mul_le.trans_lt (by omega)

end vv

section ids
variable (p : ℕ) [Fact p.Prime]

theorem cast_comp (a b : ℕ) (h : a + b = p) : ((a : ℕ) : ZMod p) = -(b : ZMod p) := by
  have e : ((a + b : ℕ) : ZMod p) = 0 := by rw [h, ZMod.natCast_self]
  push_cast at e
  linear_combination e

theorem Dp_W (k : ℕ) : Dp (ZMod p) k = W p 0 k := by
  unfold Dp W; simp

theorem Ap_W (k : ℕ) (hk : k ≤ p) : Ap (ZMod p) k = W p (p - k) k := by
  unfold Ap W
  rw [← prod_range_reflect]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [cast_comp p (p - k + i) (k - 1 - i + 1) (by omega)]
  push_cast
  rw [C_neg, sub_neg_eq_add]

theorem Pr1_W (l : ℕ) (hl : l ≤ p + 1) : Pr (ZMod p) (fun i => (i : ZMod p)) l = W p (p + 1 - l) l := by
  unfold Pr W
  rw [← prod_range_reflect]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  beta_reduce
  rw [cast_comp p (p + 1 - l + i) (l - 1 - i) (by omega)]
  rw [C_neg, sub_neg_eq_add]

theorem Pr2_W (l : ℕ) : Pr (ZMod p) (fun i => -((i : ZMod p) + 1)) l = W p 1 l := by
  unfold Pr W
  apply prod_congr rfl
  intro i _
  push_cast
  rw [C_neg, ← sub_eq_add_neg, add_comm (1 : ZMod p)]

theorem W01 : W p 0 1 = X := by unfold W; simp

theorem Wp1 : W p p 1 = X := by unfold W; simp

theorem W00 (a : ℕ) : W p a 0 = 1 := by unfold W; simp

theorem W_cat (a n n' : ℕ) (b : ℕ) (hb : b = a + n) : W p a n * W p b n' = W p a (n + n') := by
  subst hb; exact W_add p a n n'

theorem sq_m1 (l : ℕ) : ((-1 : ZMod p) ^ l) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem cP_id (k l m : ℕ) (h : k + l + m = p) :
    cP p k l * (W p k m ^ 2 * W p l m) = C (wb p k * wb p l * (-1) ^ l) * (X ^ p - X) ^ 3 := by
  have hA : W p 0 k * W p k m * W p (p - l) l = X ^ p - X := by
    rw [W_cat p 0 k m k (by omega), W_cat p 0 (k + m) l (p - l) (by omega), show k + m + l = p by omega, W_full]
  have hB : W p 0 l * W p l m * W p (p - k) k = X ^ p - X := by
    rw [W_cat p 0 l m l (by omega), W_cat p 0 (l + m) k (p - k) (by omega), show l + m + k = p by omega, W_full]
  have hs : ((-1 : (ZMod p)[X]) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  unfold cP Bc
  rw [mul_comp, mul_comp, pow_comp, C_comp, Dp_comp1, Ap_comp1, Dp_W p k, Dp_W p l, Ap_W p k (by omega),
    Ap_W p l (by omega)]
  simp only [C_mul, C_pow, C_neg, C_1]
  linear_combination (C (wb p k) * C (wb p l) * ((-1) ^ l) ^ 3 *
      (W p 0 k * W p k m * W p (p - l) l + (X ^ p - X)) * (W p 0 l * W p l m * W p (p - k) k)) * hA +
    (C (wb p k) * C (wb p l) * ((-1) ^ l) ^ 3 * (X ^ p - X) ^ 2) * hB +
    (C (wb p k) * C (wb p l) * (-1) ^ l * (X ^ p - X) ^ 3) * hs

theorem cM_id (k l m' : ℕ) (h : k + m' + 1 + l = p) :
    cM p k l * (W p k (m' + 2) ^ 2 * W p (l + 1) m') =
      C (wb p k * wb p l * (-1) ^ l) * (X * (X ^ p - X) ^ 3) := by
  have hA : W p 0 k * W p k (m' + 2) * W p (p + 1 - l) l = (X ^ p - X) * X := by
    rw [W_cat p 0 k (m' + 2) k (by omega), W_cat p 0 (k + (m' + 2)) l (p + 1 - l) (by omega),
      show k + (m' + 2) + l = p + 1 by omega, ← W_cat p 0 p 1 p (by omega), W_full, Wp1]
  have hB : X * (W p 1 l * W p (l + 1) m' * W p (p - k) k) = X ^ p - X := by
    have e := W_cat p 0 1 (l + m' + k) 1 (by omega)
    rw [W01, show 1 + (l + m' + k) = p by omega, W_full] at e
    rw [W_cat p 1 l m' (l + 1) (by omega), W_cat p 1 (l + m') k (p - k) (by omega), e]
  have hs : ((-1 : (ZMod p)[X]) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  unfold cM Bc
  rw [mul_comp, mul_comp, pow_comp, C_comp, Dp_comp2, Ap_comp2, Dp_W p k, Ap_W p k (by omega),
    Pr1_W p l (by omega), Pr2_W p l]
  simp only [C_mul, C_pow, C_neg, C_1]
  linear_combination (C (wb p k) * C (wb p l) * ((-1) ^ l) ^ 3 *
      (W p 0 k * W p k (m' + 2) * W p (p + 1 - l) l + (X ^ p - X) * X) *
      (W p 1 l * W p (l + 1) m' * W p (p - k) k)) * hA +
    (C (wb p k) * C (wb p l) * ((-1) ^ l) ^ 3 * (X ^ p - X) ^ 2 * X) * hB +
    (C (wb p k) * C (wb p l) * (-1) ^ l * (X ^ p - X) ^ 3 * X) * hs

theorem cM0_id (k' l : ℕ) (h : k' + 1 + l = p) :
    cM p (k' + 1) l * (W p (k' + 1) 1 ^ 2 * W p 0 0) =
      C (wb p (k' + 1) * wb p l * (-1) ^ l) * (X * (X ^ p - X) ^ 3) * (X + C (((k' + 1 : ℕ) : ZMod p))) := by
  have hA : W p 0 (k' + 1) * W p (k' + 1) 1 * W p (p + 1 - l) l = (X ^ p - X) * X := by
    rw [W_cat p 0 (k' + 1) 1 (k' + 1) (by omega), W_cat p 0 (k' + 1 + 1) l (p + 1 - l) (by omega),
      show k' + 1 + 1 + l = p + 1 by omega, ← W_cat p 0 p 1 p (by omega), W_full, Wp1]
  have hB : X * (W p 1 l * W p (l + 1) k') = X ^ p - X := by
    have e := W_cat p 0 1 (l + k') 1 (by omega)
    rw [W01, show 1 + (l + k') = p by omega, W_full] at e
    rw [W_cat p 1 l k' (l + 1) (by omega), e]
  have hC : W p (p - (k' + 1)) (k' + 1) = (X + C (((k' + 1 : ℕ) : ZMod p))) * W p (l + 1) k' := by
    rw [show p - (k' + 1) = l by omega, add_comm k' 1, ← W_cat p l 1 k' (l + 1) rfl]
    congr 1
    unfold W
    simp only [range_one, prod_singleton, add_zero]
    rw [cast_comp p l (k' + 1) (by omega), C_neg, sub_neg_eq_add, add_comm 1 k']
  have hs : ((-1 : (ZMod p)[X]) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  unfold cM Bc
  rw [mul_comp, mul_comp, pow_comp, C_comp, Dp_comp2, Ap_comp2, Dp_W p (k' + 1), Ap_W p (k' + 1) (by omega),
    Pr1_W p l (by omega), Pr2_W p l, W00, hC]
  simp only [C_mul, C_pow, C_neg, C_1]
  linear_combination (C (wb p (k' + 1)) * C (wb p l) * ((-1) ^ l) ^ 3 *
      (W p 0 (k' + 1) * W p (k' + 1) 1 * W p (p + 1 - l) l + (X ^ p - X) * X) *
      (W p 1 l * ((X + C (((k' + 1 : ℕ) : ZMod p))) * W p (l + 1) k'))) * hA +
    (C (wb p (k' + 1)) * C (wb p l) * ((-1) ^ l) ^ 3 * (X ^ p - X) ^ 2 * X * (X + C (((k' + 1 : ℕ) : ZMod p)))) * hB +
    (C (wb p (k' + 1)) * C (wb p l) * (-1) ^ l * (X ^ p - X) ^ 3 * X * (X + C (((k' + 1 : ℕ) : ZMod p)))) * hs

end ids

end OMA.P726U3

end

-- ===== from P726U3CP.lean =====
section

/-! U3 support, leaf (c) for Pbar: the coefficient (2p+2) sum over low cells is zero. -/

namespace OMA.P726U3
open Polynomial Finset

section wil
variable (p : ℕ) [Fact p.Prime]

theorem fac_asc (k m' : ℕ) :
    (((k + m').factorial : ℕ) : ZMod p) = ((k.factorial : ℕ) : ZMod p) * ∏ t ∈ range m', ((k : ZMod p) + t + 1) := by
  induction m' with
  | zero => simp
  | succ m' ih =>
    rw [show k + (m' + 1) = (k + m') + 1 by ring, Nat.factorial_succ, Nat.cast_mul, ih, prod_range_succ]
    push_cast; ring

theorem wil (k l m' : ℕ) (h : k + m' + 1 + l = p) :
    wb p k * wb p l * (-1) ^ l = -(∏ t ∈ range m', ((k : ZMod p) + t + 1)) ^ 3 := by
  have hl : l < p := by omega
  have h1 := OMA.P726LF.choose_pm1 p l hl
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := p - 1) (k := l) (by omega)
  rw [show p - 1 - l = k + m' by omega] at h2
  have h3 : ((((p - 1).choose l * l.factorial * (k + m').factorial : ℕ) : ℕ) : ZMod p) = -1 := by
    rw [h2, ZMod.wilsons_lemma]
  push_cast at h3
  rw [fac_asc p k m'] at h3
  set a := ((k.factorial : ℕ) : ZMod p)
  set b := ((l.factorial : ℕ) : ZMod p)
  set P := ∏ t ∈ range m', ((k : ZMod p) + t + 1)
  set s := (-1 : ZMod p) ^ l
  set C' := (((p - 1).choose l : ℕ) : ZMod p)
  have ha : a ≠ 0 := fact_ne0 p k (by omega)
  have hb : b ≠ 0 := fact_ne0 p l hl
  have hw : a * P * b = -s := by linear_combination (-(a * P * b)) * h1 + s * h3
  have hP : P = -s * a⁻¹ * b⁻¹ := by
    calc P = (a * P * b) * a⁻¹ * b⁻¹ := by field_simp
      _ = _ := by rw [hw]
  have hs : s ^ 2 = 1 := sq_m1 p l
  unfold wb
  rw [hP]
  linear_combination (-(a⁻¹ ^ 3 * b⁻¹ ^ 3 * s)) * hs

end wil

section cellp
variable (p : ℕ) [Fact p.Prime]

theorem arithP (m' q N : ℕ) (hN : N ≤ (2 * (m' + 1) + (m' + 1)) * q) :
    N + 2 * (q + 1) + 1 < (3 * m' * (q + 1) + 2 * (q + 1) + 2) + 3 * (q + 1) := by nlinarith

theorem degP (m' q : ℕ) :
    3 * m' + (2 * (m' + 1) + (m' + 1)) * q < (3 * m' * (q + 1) + 2 * (q + 1) + 2) + q := by nlinarith

theorem cellP (k l m' : ℕ) (h : k + m' + 1 + l = p) :
    (cP p k l).coeff (2 * p + 2) = -(∏ t ∈ range m', ((k : ZMod p) + t + 1)) ^ 3 *
      ((VV p (m' + 1) (m' + 1) ((m' : ZMod p) + 1)).coeff (3 * m' * p + 2 * p + 2)).eval (k : ZMod p) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have hid := cP_id p k l (m' + 1) (by omega)
  have hdeg : (cP p k l).natDegree ≤ 3 * p := (natDeg_cP p k l).trans (by omega)
  have hx := extract p (cP p k l) _ k (m' + 1) l (m' + 1) (3 * p) (2 * p + 2) hdeg (by omega) hid
  rw [hx, show 2 * p + 2 + (m' + 1) * p + (m' + 1) * p + (m' + 1) * p = (3 * m' * p + 2 * p + 2) + 3 * p by ring]
  have hV : (Vw p k (m' + 1) ^ 2 * Vw p l (m' + 1)).natDegree ≤ (2 * (m' + 1) + (m' + 1)) * (p - 1) := by
    refine natDegree_mul_le.trans ?_
    have e1 := Vw_natDeg p k (m' + 1)
    have e2 := Vw_natDeg p l (m' + 1)
    have e3 : (Vw p k (m' + 1) ^ 2).natDegree ≤ 2 * ((m' + 1) * (p - 1)) := natDegree_pow_le.trans (by nlinarith)
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [show p - 1 = q by omega] at hV
  have harith := arithP m' q _ hV
  rw [← hq] at harith
  rw [top_P p _ _ _ harith, wil p k l m' h]
  rw [VV_coeff p (m' + 1) (m' + 1) ((m' : ZMod p) + 1) k l (by
    have := cast_comp p l (k + m' + 1) (by omega); push_cast at this; rw [this]; ring)]

theorem rowP (m' : ℕ) (_hm : m' < p) :
    ∑ k ∈ range p, (if k + m' < p then (cP p k (p - 1 - m' - k)).coeff (2 * p + 2) else 0) = 0 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  apply row_zero p (m' + 1) (m' + 1) m' (3 * m' * p + 2 * p + 2) ((m' : ZMod p) + 1)
  · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have := degP m' q
    rw [hq, Nat.add_sub_cancel]; exact this
  · intro k hk
    rw [mem_range] at hk
    split_ifs with hkm
    · exact cellP p k (p - 1 - m' - k) m' (by omega)
    · have h0 : ∏ t ∈ range m', ((k : ZMod p) + t + 1) = 0 := by
        apply prod_eq_zero (i := p - 1 - k) (by rw [mem_range]; omega)
        have := cast_comp p (k + (p - 1 - k) + 1) 0 (by omega)
        push_cast at this; rw [this]; simp
      rw [h0]; ring

theorem regP (g : ℕ → ℕ → ZMod p) :
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then g k l else 0) =
      ∑ m' ∈ range p, ∑ k ∈ range p, (if k + m' < p then g k (p - 1 - m' - k) else 0) := by
  rw [Finset.sum_comm (s := range p) (t := range p) (f := fun m' k => if k + m' < p then g k (p - 1 - m' - k) else 0)]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have e1 : ∑ l ∈ range p, (if k + l < p then g k l else 0) = ∑ l ∈ range p, (if l < p - k then g k l else 0) :=
    sum_congr rfl (fun l _ => if_congr (by omega) rfl rfl)
  have e2 : ∑ m' ∈ range p, (if k + m' < p then g k (p - 1 - m' - k) else 0) =
      ∑ m' ∈ range p, (if m' < p - k then g k (p - k - 1 - m') else 0) :=
    sum_congr rfl (fun m' _ => if_congr (by omega) (by congr 1; omega) rfl)
  rw [e1, e2, sum_lt_ite p _ _ (by omega), sum_lt_ite p _ _ (by omega)]
  exact (sum_range_reflect (fun l => g k l) (p - k)).symm

theorem leafC_P :
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0 := by
  rw [regP p (fun k l => (cP p k l).coeff (2 * p + 2))]
  apply sum_eq_zero
  intro m' hm
  exact rowP p m' (mem_range.mp hm)

end cellp

/-- U3 now needs only the M half of leaf (c). -/
theorem u3_of_leafC_M
    (hM : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) : U3 :=
  u3_of_leafC (fun p hp _ => by
    have := Fact.mk hp
    exact leafC_P p) hM

end OMA.P726U3

end

-- ===== from P726LeafCM.lean =====
section

/-! Leaf c for M: the coefficient (2p+2) sum over the low cells of Mbar (k + l <= p) vanishes.
Uses worker 726m's window machinery and cell identities (P726U3C: cM_id, cM0_id, extract, top_M,
VV_coeff, row_zero) and the Wilson step wil and the regrouping regP (P726U3CP). -/

namespace OMA.P726LCM
open Polynomial Finset OMA.P726U3


section rows
variable (p : ℕ) [Fact p.Prime]

theorem arithMn (m' q N : ℕ) (hN : N ≤ (2 * (m' + 2) + m') * q) :
    N + 2 * (q + 1) + 2 < (3 * (m' + 1) * (q + 1) + 1) + (3 * (q + 1) + 1) := by nlinarith

theorem degMn (m' q : ℕ) :
    3 * m' + (2 * (m' + 2) + m') * q < (3 * (m' + 1) * (q + 1) + 1) + q := by nlinarith

theorem cellMn (k l m' : ℕ) (h : k + m' + 1 + l = p) :
    (cM p k l).coeff (2 * p + 2) = -(∏ t ∈ range m', ((k : ZMod p) + t + 1)) ^ 3 *
      ((VV p (m' + 2) m' (m' : ZMod p)).coeff (3 * (m' + 1) * p + 1)).eval (k : ZMod p) := by
  have hid := cM_id p k l m' h
  have hdeg : (cM p k l).natDegree ≤ 3 * p := (natDeg_cM p k l).trans (by omega)
  have hx := extract p (cM p k l) _ k (m' + 2) (l + 1) m' (3 * p) (2 * p + 2) hdeg (by omega) hid
  rw [hx, show 2 * p + 2 + (m' + 2) * p + (m' + 2) * p + m' * p = (3 * (m' + 1) * p + 1) + (3 * p + 1) by ring]
  have hV : (Vw p k (m' + 2) ^ 2 * Vw p (l + 1) m').natDegree ≤ (2 * (m' + 2) + m') * (p - 1) := by
    refine natDegree_mul_le.trans ?_
    have e1 := Vw_natDeg p k (m' + 2)
    have e2 := Vw_natDeg p (l + 1) m'
    have e3 : (Vw p k (m' + 2) ^ 2).natDegree ≤ 2 * ((m' + 2) * (p - 1)) := natDegree_pow_le.trans (by nlinarith)
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [show p - 1 = q by omega] at hV
  have harith := arithMn m' q _ hV
  rw [← hq] at harith
  rw [top_M p _ _ _ harith, wil p k l m' h]
  rw [VV_coeff p (m' + 2) m' (m' : ZMod p) k (l + 1) (by
    have := cast_comp p (l + 1) (k + m') (by omega); push_cast at this ⊢; linear_combination this)]

theorem rowMn (m' : ℕ) (_hm : m' < p) :
    ∑ k ∈ range p, (if k + m' < p then (cM p k (p - 1 - m' - k)).coeff (2 * p + 2) else 0) = 0 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  apply row_zero p (m' + 2) m' m' (3 * (m' + 1) * p + 1) (m' : ZMod p)
  · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have := degMn m' q
    rw [hq, Nat.add_sub_cancel]; exact this
  · intro k hk
    rw [mem_range] at hk
    split_ifs with hkm
    · exact cellMn p k (p - 1 - m' - k) m' (by omega)
    · have h0 : ∏ t ∈ range m', ((k : ZMod p) + t + 1) = 0 := by
        apply prod_eq_zero (i := p - 1 - k) (by rw [mem_range]; omega)
        have := cast_comp p (k + (p - 1 - k) + 1) 0 (by omega)
        push_cast at this; rw [this]; simp
      rw [h0]; ring

end rows

section top
variable (p : ℕ) [Fact p.Prime]

theorem Vr_deriv (r : ZMod p) : Vr p r = -((X - C r) * derivative (Vr p r)) := by
  have h := congrArg derivative (Vr_mul p r)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_sub,
    derivative_X_pow, derivative_C, sub_zero, ZMod.natCast_self, C_0, zero_mul] at h
  linear_combination h

theorem Vr_top (r : ZMod p) (h3 : 3 ≤ p) :
    ((X + C r) * Vr p r ^ 2).coeff (p + 1) = -3 * r ^ (p - 2) := by
  have hsq : (X + C r) * Vr p r ^ 2 = -(((X + C r) * derivative (Vr p r)) * (X ^ p - C r)) := by
    have hd := Vr_deriv p r
    have hm := Vr_mul p r
    calc (X + C r) * Vr p r ^ 2 = (X + C r) * Vr p r * Vr p r := by ring
      _ = (X + C r) * (-((X - C r) * derivative (Vr p r))) * Vr p r := by rw [← hd]
      _ = -(((X + C r) * derivative (Vr p r)) * ((X - C r) * Vr p r)) := by ring
      _ = _ := by rw [hm]
  set G := (X + C r) * derivative (Vr p r) with hG
  have hGd : G.natDegree ≤ p - 1 := by
    refine natDegree_mul_le.trans ?_
    have e1 : (X + C r : (ZMod p)[X]).natDegree ≤ 1 := by rw [natDegree_X_add_C]
    have e2 := natDegree_derivative_le (Vr p r)
    have e3 := Vr_natDeg p r
    omega
  have hG1 : G.coeff (p + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hsq, coeff_neg, mul_sub, coeff_sub, coeff_mul_C, hG1, zero_mul, sub_zero,
    show p + 1 = 1 + p by ring, coeff_mul_X_pow, hG, add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
    coeff_derivative, coeff_derivative, Vr_coeff, Vr_coeff, if_pos (by omega), if_pos (by omega)]
  have e : r * r ^ (p - 1 - 2) = r ^ (p - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [show p - 1 - 1 = p - 2 by omega] at e ⊢
  push_cast
  linear_combination (-2) * e

theorem wb_succ (k : ℕ) :
    wb p (k + 1) = wb p k * ((((k + 1 : ℕ) : ZMod p))⁻¹) ^ 3 := by
  unfold wb
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_pow, mul_comm]

theorem cell0Mn (h7 : 7 ≤ p) (k' l : ℕ) (h : k' + 1 + l = p) (hl : 0 < l) :
    (cM p (k' + 1) l).coeff (2 * p + 2) = 3 * ((((k' + 1 : ℕ) : ZMod p))⁻¹) ^ 4 := by
  set K := (((k' + 1 : ℕ) : ZMod p)) with hKdef
  have hK : K ≠ 0 := by
    intro h0
    rw [hKdef, ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hid := cM0_id p k' l h
  have hdeg : (cM p (k' + 1) l).natDegree ≤ 3 * p := (natDeg_cM p (k' + 1) l).trans (by omega)
  have hx := extract p (cM p (k' + 1) l) _ (k' + 1) 1 0 0 (3 * p) (2 * p + 2) hdeg (by omega) hid
  have hVw : Vw p (k' + 1) 1 ^ 2 * Vw p 0 0 = Vr p K ^ 2 := by
    unfold Vw; rw [prod_range_one, prod_range_zero, add_zero, mul_one]
  rw [hx, hVw, show 2 * p + 2 + 1 * p + 1 * p + 0 * p = (p + 1) + (3 * p + 1) by ring,
    show C (wb p (k' + 1) * wb p l * (-1) ^ l) * (X * (X ^ p - X) ^ 3) * (X + C K) * Vr p K ^ 2 =
      C (wb p (k' + 1) * wb p l * (-1) ^ l) * (X * (X ^ p - X) ^ 3) * ((X + C K) * Vr p K ^ 2) by ring]
  have hdV : ((X + C K) * Vr p K ^ 2).natDegree ≤ 1 + 2 * (p - 1) := by
    refine natDegree_mul_le.trans ?_
    have e1 : (X + C K : (ZMod p)[X]).natDegree ≤ 1 := by rw [natDegree_X_add_C]
    have e2 : (Vr p K ^ 2).natDegree ≤ 2 * (p - 1) :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (Vr_natDeg p K))
    omega
  rw [top_M p _ _ _ (by omega), Vr_top p K (by omega), wb_succ]
  have hw := wil p k' l 0 (by omega)
  simp only [prod_range_zero, one_pow] at hw
  have hF : K ^ (p - 2) * K = 1 := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hK
  have hKi : K * K⁻¹ = 1 := mul_inv_cancel₀ hK
  have hinv : K ^ (p - 2) = K⁻¹ := eq_inv_of_mul_eq_one_left hF
  rw [hinv]
  linear_combination (-3 * K⁻¹ ^ 3 * K⁻¹) * hw

end top

section asm

theorem diagMn (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) :
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l = p then (cM p k l).coeff (2 * p + 2) else 0) = 0 := by
  have inner : ∀ k ∈ range p, ∑ l ∈ range p, (if k + l = p then (cM p k l).coeff (2 * p + 2) else 0) =
      3 * (((k : ZMod p))⁻¹) ^ 4 := by
    intro k hk
    rw [mem_range] at hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [sum_eq_zero (fun l hl => if_neg (by rw [mem_range] at hl; omega))]
      simp
    · rw [Finset.sum_eq_single (p - k)]
      · rw [if_pos (by omega)]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact cell0Mn p h7 k' (p - (k' + 1)) (by omega) (by omega)
      · intro l _ hl; rw [if_neg (by omega)]
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  rw [sum_congr rfl inner, ← mul_sum, inv4_sum p h7, mul_zero]

theorem leafC_M : ∀ p, p.Prime → 7 ≤ p →
    ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0 := by
  intro p hp h7
  have := Fact.mk hp
  have split : ∀ k l : ℕ, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) =
      (if k + l < p then (cM p k l).coeff (2 * p + 2) else 0) +
        (if k + l = p then (cM p k l).coeff (2 * p + 2) else 0) := by
    intro k l
    by_cases h1 : k + l < p
    · rw [if_pos h1.le, if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : k + l = p
      · rw [if_pos h2.le, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  simp only [split, sum_add_distrib]
  rw [diagMn p h7, add_zero, regP p (fun k l => (cM p k l).coeff (2 * p + 2))]
  apply sum_eq_zero
  intro m' hm
  exact rowMn p m' (mem_range.mp hm)

/-- U3, with no open hypothesis: 726m's leaf c for P plus leaf c for M. -/
theorem u3 : U3 := u3_of_leafC_M leafC_M

end asm

end OMA.P726LCM

end

-- ===== from P726N1.lean =====
section

open Polynomial

namespace OMA.P726N1

/-! Worker 726k, 8 Dec 2026: reflected jets of the truncated Apery polynomial (NOTES.md, 726k 19:29Z, Steps 1 and 3).
With A(x) = Sm (ww p) x (p - 1) and rs p m the Taylor shift A(-m + X), for every t < p, in ZMod (p ^ 3):
  A(-1 - t) = (-1) ^ t * b t   (exact), and
  p * (A'(-1 - t) + (-1) ^ t * g1 t - 5 * (p : ZMod (p ^ 3)) * (-1) ^ t * Y t) = 0.
The section gen and uu, ww, ww_ok are copied verbatim from P726TH1.lean. Local leaf library, not a step file. -/

section gen
variable {R : Type*} [CommRing R]

def Dp (x : R) (k : ℕ) : R := ∏ j ∈ Finset.range k, (x - (j : R))
def Ap (x : R) (k : ℕ) : R := ∏ j ∈ Finset.range k, (x + ((j : R) + 1))
def Bt (w : ℕ → R) (x : R) (k : ℕ) : R := Dp x k ^ 2 * Ap x k * w k
def Sm (w : ℕ → R) (x : R) (K : ℕ) : R := ∑ k ∈ Finset.range (K + 1), Bt w x k

theorem Dp_succ (x : R) (k : ℕ) : Dp x (k + 1) = Dp x k * (x - k) := Finset.prod_range_succ _ _
theorem Ap_succ (x : R) (k : ℕ) : Ap x (k + 1) = Ap x k * (x + ((k : R) + 1)) := Finset.prod_range_succ _ _

theorem Dp_up (x : R) (m : ℕ) : Dp (x + 1) (m + 1) = (x + 1) * Dp x m := by
  unfold Dp
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)

theorem Dp_dn (x : R) (m : ℕ) : x * Dp (x - 1) (m + 1) = Dp x m * (x - m) * (x - m - 1) := by
  have h1 : Dp x (m + 2) = Dp (x - 1) (m + 1) * x := by
    unfold Dp
    rw [Finset.prod_range_succ' _ (m + 1)]
    congr 1
    · exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    · simp
  have h2 : Dp x (m + 2) = Dp x m * (x - m) * (x - m - 1) := by
    rw [Dp_succ, Dp_succ]; push_cast; ring
  linear_combination h2 - h1

theorem Ap_dn (x : R) (m : ℕ) : Ap (x - 1) (m + 1) = x * Ap x m := by
  unfold Ap
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)

theorem Ap_up (x : R) (m : ℕ) : (x + 1) * Ap (x + 1) (m + 1) = Ap x m * (x + m + 1) * (x + m + 2) := by
  have h1 : Ap x (m + 2) = Ap (x + 1) (m + 1) * (x + 1) := by
    unfold Ap
    rw [Finset.prod_range_succ' _ (m + 1)]
    congr 1
    · exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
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
    rw [Finset.sum_range_succ _ (K + 1), Finset.sum_range_succ _ (K + 1), Finset.sum_range_succ _ (K + 1)]
    push_cast
    linear_combination ih' + e

end gen

section poly
variable {S : Type*} [CommRing S]

theorem c1_ev (f : S[X]) : f.coeff 1 = eval 0 (derivative f) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp

theorem rec_ext2 (a : S) (f0 f1 f2 r : S[X])
    (E : (C a + X + 1) ^ 2 * f2 - (11 * (C a + X) ^ 2 + 11 * (C a + X) + 3) * f1 - (C a + X) ^ 2 * f0 = r) :
    (a + 1) ^ 2 * f2.coeff 0 = (11 * a ^ 2 + 11 * a + 3) * f1.coeff 0 + a ^ 2 * f0.coeff 0 + r.coeff 0 ∧
    (a + 1) ^ 2 * f2.coeff 1 + 2 * (a + 1) * f2.coeff 0 =
      (11 * a ^ 2 + 11 * a + 3) * f1.coeff 1 + (22 * a + 11) * f1.coeff 0 + a ^ 2 * f0.coeff 1 + 2 * a * f0.coeff 0 + r.coeff 1 := by
  have e0 := congrArg (fun f => eval 0 f) E
  have e1 := congrArg (fun f => eval 0 (derivative f)) E
  simp only [c1_ev, coeff_zero_eq_eval_zero]
  simp [sq, derivative_mul] at e0 e1
  constructor
  · linear_combination e0
  · linear_combination e1

theorem defect (D A' V κ A : S[X]) (hA : A = X * A') :
    (D ^ 2 * A * V * κ).coeff 0 = 0 ∧
    (D ^ 2 * A * V * κ).coeff 1 = eval 0 D ^ 2 * eval 0 A' * V.coeff 0 * κ.coeff 0 := by
  subst hA
  rw [show D ^ 2 * (X * A') * V * κ = X * (D ^ 2 * A' * V * κ) by ring]
  refine ⟨coeff_X_mul_zero _, ?_⟩
  show (X * (D ^ 2 * A' * V * κ)).coeff (0 + 1) = _
  rw [coeff_X_mul]
  simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow]

theorem Ap_X (m K : ℕ) (h1 : 1 ≤ m) (hK : m ≤ K) : X ∣ Ap (C (-(m : S)) + X) K := by
  have h : C (-(m : S)) + X + (((m - 1 : ℕ) : S[X]) + 1) ∣ Ap (C (-(m : S)) + X) K :=
    Finset.dvd_prod_of_mem (fun j : ℕ => C (-(m : S)) + X + ((j : S[X]) + 1)) (Finset.mem_range.2 (by omega))
  have e : C (-(m : S)) + X + (((m - 1 : ℕ) : S[X]) + 1) = X := by
    rw [Nat.cast_sub h1, map_neg, map_natCast, Nat.cast_one]; ring
  rw [e] at h
  exact h

theorem Dp_m1 (k : ℕ) : eval 0 (Dp (X - 1 : S[X]) k) ^ 2 = ((k.factorial : ℕ) : S) ^ 2 := by
  induction k with
  | zero => simp [Dp]
  | succ k ih =>
    rw [Dp_succ, eval_mul, mul_pow, ih, Nat.factorial_succ]
    simp only [eval_sub, eval_X, eval_one, eval_natCast]
    push_cast; ring

theorem Ap_0 (k : ℕ) : eval 0 (Ap (X : S[X]) k) = ((k.factorial : ℕ) : S) := by
  induction k with
  | zero => simp [Ap]
  | succ k ih =>
    rw [Ap_succ, eval_mul, ih, Nat.factorial_succ]
    simp only [eval_add, eval_X, eval_one, eval_natCast]
    push_cast; ring
end poly

section spec
variable (p : ℕ)

def uu (k : ℕ) : ZMod (p ^ 3) := ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹
noncomputable def ww (k : ℕ) : (ZMod (p ^ 3))[X] := C (uu p k ^ 3)

noncomputable def rs (m : ℕ) : (ZMod (p ^ 3))[X] := Sm (ww p) (C (-(m : ZMod (p ^ 3))) + X) (p - 1)
noncomputable def kp (x : (ZMod (p ^ 3))[X]) : (ZMod (p ^ 3))[X] :=
  (((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) ^ 2 + 6 * x * (((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) + (((p - 1 : ℕ) : (ZMod (p ^ 3))[X]) + 1) - 11 * x ^ 2 - 15 * x - 4

theorem ww_ok (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    ∀ m, m < p - 1 → ww p m = ((m : (ZMod (p ^ 3))[X]) + 1) ^ 3 * ww p (m + 1) := by
  intro m hm
  have h := hu (m + 1) (by omega) (by omega)
  unfold ww uu
  rw [Finset.prod_range_succ, show ((m : (ZMod (p ^ 3))[X]) + 1) = C ((m + 1 : ℕ) : ZMod (p ^ 3)) by simp, ← C_pow, ← C_mul]
  congr 1
  linear_combination (-(∏ j ∈ Finset.range m, (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 *
    (1 + ((m + 1 : ℕ) : ZMod (p ^ 3)) * ((m + 1 : ℕ) : ZMod (p ^ 3))⁻¹ + (((m + 1 : ℕ) : ZMod (p ^ 3)) * ((m + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2)) * h


theorem pcube : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]

theorem fu (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    ∀ k, k < p → ((k.factorial : ℕ) : ZMod (p ^ 3)) * uu p k = 1 := by
  intro k
  induction k with
  | zero => intro _; simp [uu]
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have hi := hu (k + 1) (by omega) hk
    have hus : uu p (k + 1) = uu p k * (((k + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := Finset.prod_range_succ _ _
    rw [hus, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (((k + 1 : ℕ) : ZMod (p ^ 3)) * (((k + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) * h + hi

theorem bt1 (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) (k : ℕ) (h1 : 1 ≤ k) (hk : k < p) (κ : (ZMod (p ^ 3))[X]) :
    (Bt (ww p) (X - 1) k * κ).coeff 0 = 0 ∧
    (Bt (ww p) (X - 1) k * κ).coeff 1 = (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * κ.coeff 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d0, d1⟩ := defect (Dp (X - 1 : (ZMod (p ^ 3))[X]) (j + 1)) (Ap X j) (ww p (j + 1)) κ _ (Ap_dn X j)
  have f1 := fu p hu (j + 1) hk
  have f0 := fu p hu j (by omega)
  have hus : uu p (j + 1) = uu p j * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := Finset.prod_range_succ _ _
  have hw : (ww p (j + 1)).coeff 0 = uu p (j + 1) ^ 3 := by unfold ww; rw [coeff_C_zero]
  refine ⟨d0, ?_⟩
  unfold Bt
  rw [d1, Dp_m1, Ap_0, hw]
  linear_combination (κ.coeff 0 * ((j.factorial : ℕ) : ZMod (p ^ 3)) * uu p (j + 1) * ((((j + 1).factorial : ℕ) : ZMod (p ^ 3)) * uu p (j + 1) + 1)) * f1 +
    (κ.coeff 0 * ((j.factorial : ℕ) : ZMod (p ^ 3))) * hus + (κ.coeff 0 * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) * f0

theorem kp0 (hp1 : 1 ≤ p) : (kp p (X - 1)).coeff 0 = (p : ZMod (p ^ 3)) ^ 2 - 5 * (p : ZMod (p ^ 3)) := by
  rw [coeff_zero_eq_eval_zero]
  unfold kp
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_natCast, eval_one, eval_X, eval_ofNat]
  rw [Nat.cast_sub hp1, Nat.cast_one]; ring

theorem Dp_p (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ p) :
    ∃ c, eval 0 (Dp (C (-(m : ZMod (p ^ 3))) + X) (p - 1)) = (p : ZMod (p ^ 3)) * c := by
  have h : (C (-(m : ZMod (p ^ 3))) + X - (((p - m : ℕ) : (ZMod (p ^ 3))[X]))) ∣ Dp (C (-(m : ZMod (p ^ 3))) + X) (p - 1) :=
    Finset.dvd_prod_of_mem (fun j : ℕ => C (-(m : ZMod (p ^ 3))) + X - ((j : (ZMod (p ^ 3))[X]))) (Finset.mem_range.2 (by omega))
  obtain ⟨g, hg⟩ := h
  refine ⟨-(eval 0 g), ?_⟩
  rw [hg, eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_natCast, Nat.cast_sub hm]; ring

theorem def_p (m : ℕ) (h2 : 2 ≤ m) (hm : m + 1 ≤ p) :
    (p : ZMod (p ^ 3)) * (Bt (ww p) (C (-(m : ZMod (p ^ 3))) + X) (p - 1) * kp p (C (-(m : ZMod (p ^ 3))) + X)).coeff 1 = 0 := by
  obtain ⟨A', hA⟩ := Ap_X (S := ZMod (p ^ 3)) m (p - 1) (by omega) (by omega)
  obtain ⟨c, hc⟩ := Dp_p p m h2 (by omega)
  have hd := (defect (Dp (C (-(m : ZMod (p ^ 3))) + X) (p - 1)) A' (ww p (p - 1)) (kp p (C (-(m : ZMod (p ^ 3))) + X)) _ hA).2
  have hp3 := pcube p
  unfold Bt
  rw [hd, hc]
  linear_combination (c ^ 2 * eval 0 A' * (ww p (p - 1)).coeff 0 * (kp p (C (-(m : ZMod (p ^ 3))) + X)).coeff 0) * hp3

theorem def_0 (hp : p.Prime) (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    (p : ZMod (p ^ 3)) * ((Bt (ww p) (C (-((0 + 1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1) * kp p (C (-((0 + 1 : ℕ) : ZMod (p ^ 3))) + X)).coeff 1 - 5 * (p : ZMod (p ^ 3))) = 0 := by
  have h2 := hp.two_le
  have e : C (-((0 + 1 : ℕ) : ZMod (p ^ 3))) + X = (X - 1 : (ZMod (p ^ 3))[X]) := by
    rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, map_neg, map_one]; ring
  have hi := hu (p - 1) (by omega) (by omega)
  have hp3 := pcube p
  have hc : ((p - 1 : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [e, (bt1 p hu (p - 1) (by omega) (by omega) _).2, kp0 p (by omega)]
  rw [hc] at hi ⊢
  linear_combination (-4 * ((p : ZMod (p ^ 3)) - 1)⁻¹) * hp3 + (5 * (p : ZMod (p ^ 3)) ^ 2) * hi

theorem rs_rec (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) (m m1 m2 : ℕ) (e1 : m1 = m + 1) (e2 : m2 = m + 2) (hm : m + 2 ≤ p) :
    (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (rs p m).coeff 0 =
      (11 * (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 + 11 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 3) * (rs p m1).coeff 0 + (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 * (rs p m2).coeff 0 ∧
    (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (rs p m).coeff 1 + 2 * (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) * (rs p m).coeff 0 =
      (11 * (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 + 11 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 3) * (rs p m1).coeff 1 + (22 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 11) * (rs p m1).coeff 0 +
        (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 * (rs p m2).coeff 1 + 2 * (-((m1 : ℕ) : ZMod (p ^ 3))) * (rs p m2).coeff 0 +
        (Bt (ww p) (C (-((m1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1) * kp p (C (-((m1 : ℕ) : ZMod (p ^ 3))) + X)).coeff 1 := by
  subst e1 e2
  have W := wz_sum (ww p) (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1) (ww_ok p hu)
  obtain ⟨A', hA⟩ := Ap_X (S := ZMod (p ^ 3)) (m + 1) (p - 1) (by omega) (by omega)
  have hz : (Bt (ww p) (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1) * kp p (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X)).coeff 0 = 0 :=
    (defect (Dp (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1)) A' (ww p (p - 1)) (kp p (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X)) _ hA).1
  have R := rec_ext2 (-((m + 1 : ℕ) : ZMod (p ^ 3))) (rs p (m + 2)) (rs p (m + 1)) (rs p m)
    (Bt (ww p) (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X) (p - 1) * kp p (C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X)) ?_
  · obtain ⟨R0, R1⟩ := R
    rw [hz, add_zero] at R0
    exact ⟨R0, R1⟩
  · unfold rs kp
    rw [show C (-((m : ℕ) : ZMod (p ^ 3))) + X = C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X + 1 by
        rw [show -((m : ℕ) : ZMod (p ^ 3)) = -((m + 1 : ℕ) : ZMod (p ^ 3)) + 1 by push_cast; ring, map_add, map_one]; ring,
      show C (-((m + 2 : ℕ) : ZMod (p ^ 3))) + X = C (-((m + 1 : ℕ) : ZMod (p ^ 3))) + X - 1 by
        rw [show -((m + 2 : ℕ) : ZMod (p ^ 3)) = -((m + 1 : ℕ) : ZMod (p ^ 3)) - 1 by push_cast; ring, map_sub, map_one]; ring]
    exact W

theorem rs_step (hp : p.Prime) (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) (m m1 m2 : ℕ) (e1 : m1 = m + 1) (e2 : m2 = m + 2) (hm : m + 2 ≤ p) :
    ∃ r1 : ZMod (p ^ 3), ((2 ≤ m1 → (p : ZMod (p ^ 3)) * r1 = 0) ∧ (m1 = 1 → (p : ZMod (p ^ 3)) * (r1 - 5 * (p : ZMod (p ^ 3))) = 0)) ∧
    (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (rs p m).coeff 0 =
      (11 * (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 + 11 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 3) * (rs p m1).coeff 0 + (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 * (rs p m2).coeff 0 ∧
    (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) ^ 2 * (rs p m).coeff 1 + 2 * (-((m1 : ℕ) : ZMod (p ^ 3)) + 1) * (rs p m).coeff 0 =
      (11 * (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 + 11 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 3) * (rs p m1).coeff 1 + (22 * (-((m1 : ℕ) : ZMod (p ^ 3))) + 11) * (rs p m1).coeff 0 +
        (-((m1 : ℕ) : ZMod (p ^ 3))) ^ 2 * (rs p m2).coeff 1 + 2 * (-((m1 : ℕ) : ZMod (p ^ 3))) * (rs p m2).coeff 0 + r1 := by
  refine ⟨_, ⟨fun h => def_p p m1 h (by omega), fun h => ?_⟩, rs_rec p hu m m1 m2 e1 e2 hm⟩
  subst h
  exact def_0 p hp hu

theorem rs1 (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1)
    (hW : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0) :
    (rs p 1).coeff 0 = 1 ∧ (p : ZMod (p ^ 3)) * (rs p 1).coeff 1 = 0 := by
  have e : C (-((1 : ℕ) : ZMod (p ^ 3))) + X = (X - 1 : (ZMod (p ^ 3))[X]) := by
    rw [Nat.cast_one, map_neg, map_one]; ring
  have hz : ∀ k ∈ Finset.range (p - 1), (Bt (ww p) (X - 1) (k + 1)).coeff 0 = 0 := by
    intro k hk
    have h := (bt1 p hu (k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega) 1).1
    rwa [mul_one] at h
  have ho : ∀ k ∈ Finset.range (p - 1), (Bt (ww p) (X - 1) (k + 1)).coeff 1 = (((k + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := by
    intro k hk
    have h := (bt1 p hu (k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega) 1).2
    rwa [mul_one, coeff_one_zero, mul_one] at h
  unfold rs
  rw [e]
  unfold Sm
  constructor
  · rw [finsetSum_coeff, Finset.sum_range_succ', Finset.sum_eq_zero hz]
    simp [Bt, Dp, Ap, ww, uu]
  · rw [finsetSum_coeff, Finset.sum_range_succ', Finset.sum_congr rfl ho]
    have h0 : (Bt (ww p) (X - 1) 0).coeff 1 = 0 := by simp [Bt, Dp, Ap, ww, uu, coeff_one]
    rw [h0, add_zero]
    rw [Finset.sum_Ico_eq_sum_range] at hW
    rw [← hW]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])
end spec

theorem rjet (p : ℕ) (hp : p.Prime) (hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1)
    (hsq : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1)
    (hW : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0)
    (b g1 Y : ℕ → ZMod (p ^ 3)) (hb0 : b 0 = 1) (hb1 : b 1 = 3)
    (hbr : ∀ n : ℕ, ((n : ZMod (p ^ 3)) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * b (n + 1) + ((n : ZMod (p ^ 3)) + 1) ^ 2 * b n)
    (hg0 : g1 0 = 0) (hg1 : g1 1 = 5)
    (hgr : ∀ s : ℕ, g1 (s + 2) = (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * g1 (s + 1) + (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * b (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * g1 s + 2 * ((s : ZMod (p ^ 3)) + 1) * b s - 2 * ((s : ZMod (p ^ 3)) + 2) * b (s + 2)))
    (hy0 : Y 0 = 0) (hy1 : Y 1 = 1)
    (hyr : ∀ s : ℕ, Y (s + 2) = (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Y (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * Y s)) :
    ∀ t, t + 1 < p →
      ((rs p (t + 1)).coeff 0 = (-1) ^ t * b t ∧
        (p : ZMod (p ^ 3)) * ((rs p (t + 1)).coeff 1 + (-1) ^ t * g1 t - 5 * (p : ZMod (p ^ 3)) * (-1) ^ t * Y t) = 0) ∧
      ((rs p (t + 2)).coeff 0 = (-1) ^ (t + 1) * b (t + 1) ∧
        (p : ZMod (p ^ 3)) * ((rs p (t + 2)).coeff 1 + (-1) ^ (t + 1) * g1 (t + 1) - 5 * (p : ZMod (p ^ 3)) * (-1) ^ (t + 1) * Y (t + 1)) = 0) := by
  intro t
  induction t with
  | zero =>
    intro h
    obtain ⟨z0, z1⟩ := rs1 p hu hW
    obtain ⟨r1, ⟨_, hr⟩, e0, e1⟩ := rs_step p hp hu 0 1 2 rfl rfl (by omega)
    have hr := hr rfl
    simp only [Nat.cast_one] at e0 e1
    have dd : (rs p 2).coeff 0 = (-1) ^ 1 * b 1 := by
      rw [hb1]
      linear_combination (-1 : ZMod (p ^ 3)) * e0 - 3 * z0
    refine ⟨⟨?_, ?_⟩, ⟨dd, ?_⟩⟩
    · show (rs p 1).coeff 0 = (-1) ^ 0 * b 0
      rw [hb0]
      linear_combination z0
    · show (p : ZMod (p ^ 3)) * ((rs p 1).coeff 1 + (-1) ^ 0 * g1 0 - 5 * (p : ZMod (p ^ 3)) * (-1) ^ 0 * Y 0) = 0
      rw [hg0, hy0]
      linear_combination z1
    · show (p : ZMod (p ^ 3)) * ((rs p 2).coeff 1 + (-1) ^ 1 * g1 1 - 5 * (p : ZMod (p ^ 3)) * (-1) ^ 1 * Y 1) = 0
      rw [hb1] at dd
      rw [hg1, hy1]
      linear_combination (-(p : ZMod (p ^ 3))) * e1 + (2 * (p : ZMod (p ^ 3))) * dd + (11 * (p : ZMod (p ^ 3))) * z0 - 3 * z1 - hr
  | succ t ih =>
    intro hs
    obtain ⟨⟨a0, a1⟩, ⟨c0, c1⟩⟩ := ih (by omega)
    refine ⟨⟨c0, c1⟩, ?_⟩
    show (rs p (t + 3)).coeff 0 = (-1) ^ (t + 2) * b (t + 2) ∧
      (p : ZMod (p ^ 3)) * ((rs p (t + 3)).coeff 1 + (-1) ^ (t + 2) * g1 (t + 2) - 5 * (p : ZMod (p ^ 3)) * (-1) ^ (t + 2) * Y (t + 2)) = 0
    obtain ⟨r1, ⟨hr, _⟩, e0, e1⟩ := rs_step p hp hu (t + 1) (t + 2) (t + 3) rfl rfl (by omega)
    have hr := hr (by omega)
    have hi := hsq t (by omega)
    have hb := hbr t
    have hg := hgr t
    have hy := hyr t
    rw [a0, c0] at e0 e1
    push_cast at e0 e1
    have d0 : (rs p (t + 3)).coeff 0 = (-1) ^ (t + 2) * b (t + 2) := by
      linear_combination (-((((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹)) * e0 - ((((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * (-1) ^ t) * hb -
        ((rs p (t + 3)).coeff 0 - (-1) ^ t * b (t + 2)) * hi
    refine ⟨d0, ?_⟩
    rw [d0] at e1
    linear_combination (-((p : ZMod (p ^ 3)) * (rs p (t + 3)).coeff 1)) * hi - ((((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * (p : ZMod (p ^ 3))) * e1 +
      ((((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * ((t : ZMod (p ^ 3)) + 1) ^ 2) * a1 -
      ((((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * (11 * ((t : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((t : ZMod (p ^ 3)) + 1) + 3)) * c1 -
      (((t : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ * hr + ((p : ZMod (p ^ 3)) * (-1) ^ t) * hg - (5 * (p : ZMod (p ^ 3)) ^ 2 * (-1) ^ t) * hy

theorem refl_jet (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ t, t < p →
    (rs p (t + 1)).coeff 0 = (-1) ^ t * Classical.choose OMA.SisterS2Lemmas.bq_ex p t ∧
    (p : ZMod (p ^ 3)) * ((rs p (t + 1)).coeff 1 + (-1) ^ t * Classical.choose OMA.SisterS2Lemmas.G1_ex p t -
      5 * p * (-1) ^ t * Classical.choose OMA.SisterS2Lemmas.Y_ex p t) = 0 := by
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := Nat.le_of_dvd h0 hdv; omega)
  have hsq : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1 :=
    fun s hs => OMA.SisterS2Lemmas.sq_inv p s hp hs
  have hb0 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 0 = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]; simp
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]; norm_num
  have J := rjet p hp hu hsq (OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.w1 p hp h7)
    (Classical.choose OMA.SisterS2Lemmas.bq_ex p) (Classical.choose OMA.SisterS2Lemmas.G1_ex p)
    (Classical.choose OMA.SisterS2Lemmas.Y_ex p) hb0 hb1 (OMA.SisterS2Lemmas.bq_rec p)
    (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) (OMA.SisterS2Lemmas.G1_ss p)
    (OMA.SisterS2Lemmas.Y_z p) (OMA.SisterS2Lemmas.Y_o p) (OMA.SisterS2Lemmas.Y_ss p)
  intro t ht
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    exact (J 0 (by omega)).1
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact (J k ht).2

end OMA.P726N1

end

-- ===== from P726N2.lean =====
section

/-! Local leaf library (not a step file), second part of P726N1.
The jets at the nonnegative integers (copied from P726TH1: rec_ext, divis, ph, ph_rec, ph0, ph1, phi_eq),
the identification of the polynomial Sm (ww p) with the polynomial As of P726U3Top, and the four jet facts
for AA p = As (ZMod (p^3)) (fun k => uu p k ^ 3) p used by the A2 link:
  AA(s) = b s,  AA'(s) = g1 s,  AA(-1-s) = (-1)^s b s,
  p * (AA'(-1-s) + (-1)^s g1 s - 5 p (-1)^s Y s) = 0     for all s < p. -/

open Polynomial

namespace OMA.P726N1

section poly2
variable {S : Type*} [CommRing S]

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

theorem divis {S : Type*} [CommRing S] (w : ℕ → S[X]) (n k : ℕ) (h : n < k) : X ^ 2 ∣ Bt w (C (n : S) + X) k := by
  have h1 := Finset.dvd_prod_of_mem (fun j : ℕ => C (n : S) + X - (j : S[X])) (Finset.mem_range.2 h)
  have e : C (n : S) + X - ((n : ℕ) : S[X]) = X := by rw [← map_natCast (C : S →+* S[X]) n]; ring
  simp only [e] at h1
  unfold Bt
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _) _


theorem comp_c0 (f : S[X]) (a : S) : (f.comp (C a + X)).coeff 0 = f.eval a := by
  rw [coeff_zero_eq_eval_zero, eval_comp]; simp

theorem comp_c1 (f : S[X]) (a : S) : (f.comp (C a + X)).coeff 1 = f.derivative.eval a := by
  rw [c1_ev, derivative_comp, eval_mul, eval_comp]; simp

end poly2

section spec2
variable (p : ℕ)

noncomputable def ph (s : ℕ) : (ZMod (p ^ 3))[X] := Sm (ww p) (C (s : ZMod (p ^ 3)) + X) (p - 1)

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
  rw [Finset.sum_range_succ']
  obtain ⟨g, hg⟩ : X ^ 2 ∣ ∑ k ∈ Finset.range (p - 1), Bt (ww p) (C ((0 : ℕ) : ZMod (p ^ 3)) + X) (k + 1) :=
    Finset.dvd_sum (fun k _ => divis (ww p) 0 (k + 1) (by omega))
  rw [hg]
  simp [Bt, Dp, Ap, ww, uu, coeff_X_pow_mul', coeff_one]

theorem ph1 (_h7 : 7 ≤ p) : (ph p 1).coeff 0 = 3 ∧ (ph p 1).coeff 1 = 5 := by
  unfold ph Sm
  rw [show p - 1 + 1 = p - 2 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  obtain ⟨g, hg⟩ : X ^ 2 ∣ ∑ k ∈ Finset.range (p - 2), Bt (ww p) (C ((1 : ℕ) : ZMod (p ^ 3)) + X) (k + 1 + 1) :=
    Finset.dvd_sum (fun k _ => divis (ww p) 1 (k + 1 + 1) (by omega))
  rw [hg]
  simp only [c1_ev, coeff_zero_eq_eval_zero]
  simp [Bt, Dp, Ap, ww, uu, sq, derivative_mul]
  constructor <;> norm_num


noncomputable def AA : (ZMod (p ^ 3))[X] := OMA.P726U3.As (ZMod (p ^ 3)) (fun k => uu p k ^ 3) p

theorem Sm_AA (hp : 1 ≤ p) (q : (ZMod (p ^ 3))[X]) : Sm (ww p) q (p - 1) = (AA p).comp q := by
  unfold Sm AA OMA.P726U3.As
  rw [show p - 1 + 1 = p by omega, ← coe_compRingHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coe_compRingHom_apply]
  simp only [Bt, Dp, Ap, ww, OMA.P726U3.Bc, OMA.P726U3.Dp, OMA.P726U3.Ap, mul_comp, pow_comp, prod_comp, sub_comp,
    add_comp, X_comp, C_comp, C_eq_natCast, C_add, C_1, natCast_comp, one_comp]
  ring

end spec2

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


theorem jets (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ s, s < p →
    (AA p).eval (s : ZMod (p ^ 3)) = Classical.choose OMA.SisterS2Lemmas.bq_ex p s ∧
    (derivative (AA p)).eval (s : ZMod (p ^ 3)) = Classical.choose OMA.SisterS2Lemmas.G1_ex p s ∧
    (AA p).eval (-1 - (s : ZMod (p ^ 3))) = (-1) ^ s * Classical.choose OMA.SisterS2Lemmas.bq_ex p s ∧
    (p : ZMod (p ^ 3)) * ((derivative (AA p)).eval (-1 - (s : ZMod (p ^ 3))) +
      (-1) ^ s * Classical.choose OMA.SisterS2Lemmas.G1_ex p s -
      5 * (p : ZMod (p ^ 3)) * (-1) ^ s * Classical.choose OMA.SisterS2Lemmas.Y_ex p s) = 0 := by
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := Nat.le_of_dvd h0 hdv; omega)
  have hsq : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1 :=
    fun s hs => OMA.SisterS2Lemmas.sq_inv p s hp hs
  have hb0 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 0 = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]; simp
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]; norm_num
  have J := phi_eq p h7 hu hsq (Classical.choose OMA.SisterS2Lemmas.bq_ex p)
    (Classical.choose OMA.SisterS2Lemmas.G1_ex p) hb0 hb1 (OMA.SisterS2Lemmas.bq_rec p)
    (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) (OMA.SisterS2Lemmas.G1_ss p)
  have hp1 : 1 ≤ p := by omega
  intro s hs
  have Jp : (ph p s).coeff 0 = Classical.choose OMA.SisterS2Lemmas.bq_ex p s ∧
      (ph p s).coeff 1 = Classical.choose OMA.SisterS2Lemmas.G1_ex p s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      exact (J 0 (by omega)).1
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      exact (J k hs).2
  have Jr := refl_jet p hp h7 s hs
  have e : (-((s + 1 : ℕ) : ZMod (p ^ 3))) = -1 - (s : ZMod (p ^ 3)) := by push_cast; ring
  unfold ph at Jp
  unfold rs at Jr
  rw [Sm_AA p hp1, comp_c0, comp_c1] at Jp
  rw [Sm_AA p hp1, comp_c0, comp_c1, e] at Jr
  exact ⟨Jp.1, Jp.2, Jr.1, Jr.2⟩

end OMA.P726N1

end

-- ===== from P726A2Y.lean =====
section

/-! Local leaf library (not a step file) for the A2 link: the Y-correction sum vanishes mod p.
Over ZMod p, for two solutions b, y of the Apery recurrence (b 0 = 1, b 1 = 3, y 0 = 0, y 1 = 1) with
b (p-1-t) = (-1)^t b t and y (p-1) = 0:
  caso  : (s+1)^2 (b s y (s+1) - b (s+1) y s) = (-1)^s,
  yrefl : y (p-1-t) = -(-1)^t y t,
  ysum  : sum_{s=1}^{p-1} (-1)^s s^(-2) (4 b s y s + 6 b s y (s-1) - 4 b (s-1) y (s-1)) = 0.
Also kill_dn: p^2 z = 0 in ZMod (p^3) implies z = 0 in ZMod p. -/

namespace OMA.P726A2Y
open Finset

theorem kill_dn (p : ℕ) (hp : p.Prime) (hd : p ∣ p ^ 3) (z : ZMod (p ^ 3)) [NeZero (p ^ 3)]
    (h : (p : ZMod (p ^ 3)) ^ 2 * z = 0) : ZMod.castHom hd (ZMod p) z = 0 := by
  rw [← ZMod.natCast_zmod_val z] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  have h' : ((p ^ 2 * z.val : ℕ) : ZMod (p ^ 3)) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h2 : p ^ 2 * p ∣ p ^ 2 * z.val := (dvd_of_eq (by ring)).trans h'
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp h2

theorem caso (p : ℕ) (b y : ℕ → ZMod p) (hb0 : b 0 = 1) (hb1 : b 1 = 3) (hy0 : y 0 = 0) (hy1 : y 1 = 1)
    (hbr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * b (n + 1) + ((n : ZMod p) + 1) ^ 2 * b n)
    (hyr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * y (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * y (n + 1) + ((n : ZMod p) + 1) ^ 2 * y n) :
    ∀ s, s + 1 < p → ((s : ZMod p) + 1) ^ 2 * (b s * y (s + 1) - b (s + 1) * y s) = (-1) ^ s := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [show (0 : ℕ) + 1 = 1 from rfl, hb0, hb1, hy0, hy1]
    simp
  | succ s ih =>
    intro hs
    have h := ih (by omega)
    have e1 := hbr s (by omega)
    have e2 := hyr s (by omega)
    show (((s + 1 : ℕ) : ZMod p) + 1) ^ 2 * (b (s + 1) * y (s + 2) - b (s + 2) * y (s + 1)) = (-1) ^ (s + 1)
    push_cast
    linear_combination b (s + 1) * e2 - y (s + 1) * e1 - h

theorem yrefl (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (b y : ℕ → ZMod p) (hb0 : b 0 = 1) (hb1 : b 1 = 3) (hy0 : y 0 = 0) (hy1 : y 1 = 1)
    (hbr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * b (n + 1) + ((n : ZMod p) + 1) ^ 2 * b n)
    (hyr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * y (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * y (n + 1) + ((n : ZMod p) + 1) ^ 2 * y n)
    (hbf : ∀ t, t < p → b (p - 1 - t) = (-1) ^ t * b t) (ha : y (p - 1) = 0) :
    ∀ t, t + 1 < p → y (p - 1 - t) = -(-1) ^ t * y t ∧ y (p - 1 - (t + 1)) = -(-1) ^ (t + 1) * y (t + 1) := by
  have hp := (Fact.out : p.Prime)
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨by simp [ha, hy0], ?_⟩
    have hodd : Odd (p - 2) := by
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · obtain ⟨k, hk⟩ := h
        exact ⟨k - 1, by omega⟩
    have c := caso p b y hb0 hb1 hy0 hy1 hbr hyr (p - 2) (by omega)
    have hb1' := hbf 0 (by omega)
    simp only [Nat.sub_zero, pow_zero, one_mul, hb0] at hb1'
    have ec : ((p - 2 : ℕ) : ZMod p) = -2 := by
      have h1 : p - 2 + 2 = p := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
      rw [ZMod.natCast_self] at h2
      push_cast at h2
      linear_combination h2
    rw [show p - 2 + 1 = p - 1 by omega, ha, hodd.neg_one_pow, ec, hb1'] at c
    show y (p - 1 - 1) = -(-1) ^ 1 * y 1
    rw [show p - 1 - 1 = p - 2 by omega, hy1]
    linear_combination (-1 : ZMod p) * c
  | succ t ih =>
    intro ht
    obtain ⟨hA, hB⟩ := ih (by omega)
    refine ⟨hB, ?_⟩
    have r := hyr (p - 3 - t) (by omega)
    have r2 := hyr t (by omega)
    have ec : ((p - 3 - t : ℕ) : ZMod p) = -3 - (t : ZMod p) := by
      have h1 : p - 3 - t + (3 + t) = p := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
      rw [ZMod.natCast_self] at h2
      push_cast at h2
      linear_combination h2
    rw [show p - 3 - t + 2 = p - 1 - t by omega, show p - 3 - t + 1 = p - 1 - (t + 1) by omega, ec] at r
    show y (p - 1 - (t + 2)) = -(-1) ^ (t + 2) * y (t + 2)
    rw [show p - 1 - (t + 2) = p - 3 - t by omega]
    have hne : ((t : ZMod p) + 2) ^ 2 ≠ 0 := by
      have := OMA.P726LF.unit_lt p (t + 2) (by omega) (by omega)
      push_cast at this
      exact pow_ne_zero 2 this
    apply mul_left_cancel₀ hne
    linear_combination ((t : ZMod p) + 1) ^ 2 * hA - (11 * ((t : ZMod p) + 1) ^ 2 + 11 * ((t : ZMod p) + 1) + 3) * hB - r +
      (-1) ^ t * r2

theorem inv4 (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) : ∑ s ∈ Ico 1 p, ((s : ZMod p)⁻¹) ^ 4 = 0 := by
  have hp := (Fact.out : p.Prime)
  have h := OMA.P726LF.mono_sum p h7 0
  simp only [pow_zero, mul_one] at h
  rw [if_neg (by omega), Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h
  simpa using h

theorem ysum (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (b y : ℕ → ZMod p) (hb0 : b 0 = 1) (hb1 : b 1 = 3) (hy0 : y 0 = 0) (hy1 : y 1 = 1)
    (hbr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * b (n + 1) + ((n : ZMod p) + 1) ^ 2 * b n)
    (hyr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * y (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * y (n + 1) + ((n : ZMod p) + 1) ^ 2 * y n)
    (hbf : ∀ t, t < p → b (p - 1 - t) = (-1) ^ t * b t) (ha : y (p - 1) = 0) :
    ∑ s ∈ Ico 1 p, (-1 : ZMod p) ^ s * ((s : ZMod p)⁻¹) ^ 2 *
      (4 * b s * y s + 6 * b s * y (s - 1) - 4 * b (s - 1) * y (s - 1)) = 0 := by
  have hp := (Fact.out : p.Prime)
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · exact h
  set T : ℕ → ZMod p := fun s => (-1 : ZMod p) ^ s * ((s : ZMod p)⁻¹) ^ 2 *
      (4 * b s * y s + 6 * b s * y (s - 1) - 4 * b (s - 1) * y (s - 1)) with hT
  have hr : ∑ s ∈ Ico 1 p, T (p - s) = ∑ s ∈ Ico 1 p, T s := by
    have := Finset.sum_Ico_reflect T 1 (show p ≤ p + 1 by omega)
    rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at this
    exact this
  have hpt : ∀ s ∈ Ico 1 p, T s + T (p - s) = 6 * ((s : ZMod p)⁻¹) ^ 4 := by
    intro s hs
    simp only [mem_Ico] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hYR := yrefl p h7 b y hb0 hb1 hy0 hy1 hbr hyr hbf ha t hs.2
    have hba : b (p - (t + 1)) = (-1) ^ t * b t := by
      have := hbf t (by omega)
      rwa [show p - 1 - t = p - (t + 1) by omega] at this
    have hbb : b (p - (t + 1) - 1) = (-1) ^ (t + 1) * b (t + 1) := by
      have := hbf (t + 1) hs.2
      rwa [show p - 1 - (t + 1) = p - (t + 1) - 1 by omega] at this
    have hya : y (p - (t + 1)) = -(-1) ^ t * y t := by
      have := hYR.1
      rwa [show p - 1 - t = p - (t + 1) by omega] at this
    have hyb : y (p - (t + 1) - 1) = -(-1) ^ (t + 1) * y (t + 1) := by
      have := hYR.2
      rwa [show p - 1 - (t + 1) = p - (t + 1) - 1 by omega] at this
    have hc := caso p b y hb0 hb1 hy0 hy1 hbr hyr t hs.2
    have hE : (-1 : ZMod p) ^ (p - (t + 1)) * (-1) ^ t = 1 := by
      have h1 : (-1 : ZMod p) ^ (p - (t + 1)) * (-1) ^ (t + 1) = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact hpodd.neg_one_pow
      linear_combination -h1
    have he2 : ((-1 : ZMod p) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have hi : ((t + 1 : ℕ) : ZMod p) * ((t + 1 : ℕ) : ZMod p)⁻¹ = 1 :=
      mul_inv_cancel₀ (OMA.P726LF.unit_lt p (t + 1) (by omega) hs.2)
    simp only [hT]
    rw [hba, hbb, hya, hyb, OMA.P726LF.cast_refl p (t + 1) (by omega), inv_neg, show t + 1 - 1 = t by omega]
    push_cast at hi ⊢
    linear_combination ((-1 : ZMod p) ^ t * (((t : ZMod p) + 1)⁻¹) ^ 2 * (-4 * b t * y t + 6 * b t * y (t + 1) + 4 * b (t + 1) * y (t + 1))) * hE +
      (6 * (-1 : ZMod p) ^ t * (((t : ZMod p) + 1)⁻¹) ^ 4) * hc -
      (6 * (-1 : ZMod p) ^ t * (((t : ZMod p) + 1)⁻¹) ^ 2 * (b t * y (t + 1) - b (t + 1) * y t) * (((t : ZMod p) + 1) * ((t : ZMod p) + 1)⁻¹ + 1)) * hi +
      (6 * (((t : ZMod p) + 1)⁻¹) ^ 4) * he2
  have h2 : (2 : ZMod p) * ∑ s ∈ Ico 1 p, T s = 0 := by
    have : (2 : ZMod p) * ∑ s ∈ Ico 1 p, T s = ∑ s ∈ Ico 1 p, (T s + T (p - s)) := by
      rw [Finset.sum_add_distrib, hr]; ring
    rw [this, Finset.sum_congr rfl hpt, ← Finset.mul_sum, inv4 p h7, mul_zero]
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (OMA.P726LF.two_ne p hp h7)
  · exact h

end OMA.P726A2Y

end

-- ===== from P726HbA2.lean =====
section

/-! Local bridge (not a step file): H1 of the hbV split follows from H2, the level-p congruence A2,
and the fact that p^2 Y(p-1) = 0 (YA, a consequence of step T). -/

namespace OMA.P726HbA2
open OMA.S_oeis_a362726

def A2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let e : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (2 * g s - g (s - 1))
    (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (2 * i s * c s * e b s - (h g1 s * e b s + c s * e g1 s)) = 0

def YA : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1) = 0

theorem algZ {R : Type*} [CommRing R] (P k a z : R) (hp3 : P ^ 3 = 0) (hu : k * a = 1) (hz : (P - k) * z = 1) :
    z = -a - P * a ^ 2 - P ^ 2 * a ^ 3 := by
  linear_combination (-z * (1 + P * a + P ^ 2 * a ^ 2)) * hu + (-a - P * a ^ 2 - P ^ 2 * a ^ 3) * hz + z * a ^ 3 * hp3

theorem ex1 {R : Type*} [CommRing R] (P T f a z B0 B1 u0 u1 v0 v1 y0 y1 x0 x1 cs cr : R)
    (ht : T ^ 2 = 1) (hp3 : P ^ 3 = 0) (hz : z = -a - P * a ^ 2 - P ^ 2 * a ^ 3)
    (hcs : cs = f * (B1 + 2 * B0)) (hx1 : x1 = T * (B0 - P * u0 + P ^ 2 * (v0 - 3 * y0)))
    (hx0 : x0 = -T * (B1 - P * u1 + P ^ 2 * (v1 - 3 * y1))) (hcr : cr = f * (x1 + 2 * x0)) :
    T * cr * (f * (2 * x1 - x0)) * z ^ 2 - T * (-1) * cs * (f * (2 * B1 - B0)) * a ^ 2 =
      P * (T * (-1) * a ^ 2 * (2 * a * cs * (f * (2 * B1 - B0)) - (f * (u1 + 2 * u0) * (f * (2 * B1 - B0)) + cs * (f * (2 * u1 - u0))))) + P ^ 2 * (T * (-1) * (3 * cs * (f * (2 * B1 - B0)) * a ^ 4 - 2 * (cs * (f * (2 * u1 - u0)) + f * (u1 + 2 * u0) * (f * (2 * B1 - B0))) * a ^ 3 + (f * (u1 + 2 * u0) * (f * (2 * u1 - u0)) + cs * (f * (2 * (v1 - 3 * y1) - (v0 - 3 * y0))) + f * ((v1 - 3 * y1) + 2 * (v0 - 3 * y0)) * (f * (2 * B1 - B0))) * a ^ 2)) := by
  subst hcr hx0 hx1 hcs hz
  linear_combination (- 6 * B0 * B1 * P * T * a ^ 3 * f ^ 2 - 9 * B0 * B1 * P ^ 2 * T * a ^ 4 * f ^ 2 - 3 * B0 * B1 * T * a ^ 2 * f ^ 2 - 4 * B0 * P * T * a ^ 2 * f ^ 2 * u0 + 3 * B0 * P * T * a ^ 2 * f ^ 2 * u1 + 4 * B0 * P ^ 2 * T * a ^ 2 * f ^ 2 * v0 - 3 * B0 * P ^ 2 * T * a ^ 2 * f ^ 2 * v1 - 12 * B0 * P ^ 2 * T * a ^ 2 * f ^ 2 * y0 + 9 * B0 * P ^ 2 * T * a ^ 2 * f ^ 2 * y1 - 8 * B0 * P ^ 2 * T * a ^ 3 * f ^ 2 * u0 + 6 * B0 * P ^ 2 * T * a ^ 3 * f ^ 2 * u1 + 4 * B0 ^ 2 * P * T * a ^ 3 * f ^ 2 + 6 * B0 ^ 2 * P ^ 2 * T * a ^ 4 * f ^ 2 + 2 * B0 ^ 2 * T * a ^ 2 * f ^ 2 + 3 * B1 * P * T * a ^ 2 * f ^ 2 * u0 + 4 * B1 * P * T * a ^ 2 * f ^ 2 * u1 - 3 * B1 * P ^ 2 * T * a ^ 2 * f ^ 2 * v0 - 4 * B1 * P ^ 2 * T * a ^ 2 * f ^ 2 * v1 + 9 * B1 * P ^ 2 * T * a ^ 2 * f ^ 2 * y0 + 12 * B1 * P ^ 2 * T * a ^ 2 * f ^ 2 * y1 + 6 * B1 * P ^ 2 * T * a ^ 3 * f ^ 2 * u0 + 8 * B1 * P ^ 2 * T * a ^ 3 * f ^ 2 * u1 - 4 * B1 ^ 2 * P * T * a ^ 3 * f ^ 2 - 6 * B1 ^ 2 * P ^ 2 * T * a ^ 4 * f ^ 2 - 2 * B1 ^ 2 * T * a ^ 2 * f ^ 2 - 3 * P ^ 2 * T * a ^ 2 * f ^ 2 * u0 * u1 + 2 * P ^ 2 * T * a ^ 2 * f ^ 2 * u0 ^ 2 - 2 * P ^ 2 * T * a ^ 2 * f ^ 2 * u1 ^ 2) * ht + (- 3 * B0 * B1 * P * T ^ 3 * a ^ 6 * f ^ 2 - 6 * B0 * B1 * T ^ 3 * a ^ 5 * f ^ 2 + 12 * B0 * P * T ^ 3 * a ^ 4 * f ^ 2 * v0 - 9 * B0 * P * T ^ 3 * a ^ 4 * f ^ 2 * v1 - 36 * B0 * P * T ^ 3 * a ^ 4 * f ^ 2 * y0 + 27 * B0 * P * T ^ 3 * a ^ 4 * f ^ 2 * y1 - 8 * B0 * P * T ^ 3 * a ^ 5 * f ^ 2 * u0 + 6 * B0 * P * T ^ 3 * a ^ 5 * f ^ 2 * u1 + 8 * B0 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * v0 - 6 * B0 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * v1 - 24 * B0 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * y0 + 18 * B0 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * y1 - 4 * B0 * P ^ 2 * T ^ 3 * a ^ 6 * f ^ 2 * u0 + 3 * B0 * P ^ 2 * T ^ 3 * a ^ 6 * f ^ 2 * u1 + 4 * B0 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * v0 - 3 * B0 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * v1 - 12 * B0 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * y0 + 9 * B0 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * y1 + 8 * B0 * T ^ 3 * a ^ 3 * f ^ 2 * v0 - 6 * B0 * T ^ 3 * a ^ 3 * f ^ 2 * v1 - 24 * B0 * T ^ 3 * a ^ 3 * f ^ 2 * y0 + 18 * B0 * T ^ 3 * a ^ 3 * f ^ 2 * y1 - 12 * B0 * T ^ 3 * a ^ 4 * f ^ 2 * u0 + 9 * B0 * T ^ 3 * a ^ 4 * f ^ 2 * u1 + 2 * B0 ^ 2 * P * T ^ 3 * a ^ 6 * f ^ 2 + 4 * B0 ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 - 9 * B1 * P * T ^ 3 * a ^ 4 * f ^ 2 * v0 - 12 * B1 * P * T ^ 3 * a ^ 4 * f ^ 2 * v1 + 27 * B1 * P * T ^ 3 * a ^ 4 * f ^ 2 * y0 + 36 * B1 * P * T ^ 3 * a ^ 4 * f ^ 2 * y1 + 6 * B1 * P * T ^ 3 * a ^ 5 * f ^ 2 * u0 + 8 * B1 * P * T ^ 3 * a ^ 5 * f ^ 2 * u1 - 6 * B1 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * v0 - 8 * B1 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * v1 + 18 * B1 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * y0 + 24 * B1 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * y1 + 3 * B1 * P ^ 2 * T ^ 3 * a ^ 6 * f ^ 2 * u0 + 4 * B1 * P ^ 2 * T ^ 3 * a ^ 6 * f ^ 2 * u1 - 3 * B1 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * v0 - 4 * B1 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * v1 + 9 * B1 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * y0 + 12 * B1 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * y1 - 6 * B1 * T ^ 3 * a ^ 3 * f ^ 2 * v0 - 8 * B1 * T ^ 3 * a ^ 3 * f ^ 2 * v1 + 18 * B1 * T ^ 3 * a ^ 3 * f ^ 2 * y0 + 24 * B1 * T ^ 3 * a ^ 3 * f ^ 2 * y1 + 9 * B1 * T ^ 3 * a ^ 4 * f ^ 2 * u0 + 12 * B1 * T ^ 3 * a ^ 4 * f ^ 2 * u1 - 2 * B1 ^ 2 * P * T ^ 3 * a ^ 6 * f ^ 2 - 4 * B1 ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 - 3 * P * T ^ 3 * a ^ 2 * f ^ 2 * v0 * v1 - 12 * P * T ^ 3 * a ^ 2 * f ^ 2 * v0 * y0 + 9 * P * T ^ 3 * a ^ 2 * f ^ 2 * v0 * y1 + 2 * P * T ^ 3 * a ^ 2 * f ^ 2 * v0 ^ 2 + 9 * P * T ^ 3 * a ^ 2 * f ^ 2 * v1 * y0 + 12 * P * T ^ 3 * a ^ 2 * f ^ 2 * v1 * y1 - 2 * P * T ^ 3 * a ^ 2 * f ^ 2 * v1 ^ 2 - 27 * P * T ^ 3 * a ^ 2 * f ^ 2 * y0 * y1 + 18 * P * T ^ 3 * a ^ 2 * f ^ 2 * y0 ^ 2 - 18 * P * T ^ 3 * a ^ 2 * f ^ 2 * y1 ^ 2 - 8 * P * T ^ 3 * a ^ 3 * f ^ 2 * u0 * v0 + 6 * P * T ^ 3 * a ^ 3 * f ^ 2 * u0 * v1 + 24 * P * T ^ 3 * a ^ 3 * f ^ 2 * u0 * y0 - 18 * P * T ^ 3 * a ^ 3 * f ^ 2 * u0 * y1 + 6 * P * T ^ 3 * a ^ 3 * f ^ 2 * u1 * v0 + 8 * P * T ^ 3 * a ^ 3 * f ^ 2 * u1 * v1 - 18 * P * T ^ 3 * a ^ 3 * f ^ 2 * u1 * y0 - 24 * P * T ^ 3 * a ^ 3 * f ^ 2 * u1 * y1 - 9 * P * T ^ 3 * a ^ 4 * f ^ 2 * u0 * u1 + 6 * P * T ^ 3 * a ^ 4 * f ^ 2 * u0 ^ 2 - 6 * P * T ^ 3 * a ^ 4 * f ^ 2 * u1 ^ 2 - 6 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v0 * v1 - 24 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v0 * y0 + 18 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v0 * y1 + 4 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v0 ^ 2 + 18 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v1 * y0 + 24 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v1 * y1 - 4 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * v1 ^ 2 - 54 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * y0 * y1 + 36 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * y0 ^ 2 - 36 * P ^ 2 * T ^ 3 * a ^ 3 * f ^ 2 * y1 ^ 2 - 12 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u0 * v0 + 9 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u0 * v1 + 36 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u0 * y0 - 27 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u0 * y1 + 9 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u1 * v0 + 12 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u1 * v1 - 27 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u1 * y0 - 36 * P ^ 2 * T ^ 3 * a ^ 4 * f ^ 2 * u1 * y1 - 6 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * u0 * u1 + 4 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * u0 ^ 2 - 4 * P ^ 2 * T ^ 3 * a ^ 5 * f ^ 2 * u1 ^ 2 - 9 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v0 * v1 - 36 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v0 * y0 + 27 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v0 * y1 + 6 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v0 ^ 2 + 27 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v1 * y0 + 36 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v1 * y1 - 6 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * v1 ^ 2 - 81 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * y0 * y1 + 54 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * y0 ^ 2 - 54 * P ^ 3 * T ^ 3 * a ^ 4 * f ^ 2 * y1 ^ 2 - 8 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u0 * v0 + 6 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u0 * v1 + 24 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u0 * y0 - 18 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u0 * y1 + 6 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u1 * v0 + 8 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u1 * v1 - 18 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u1 * y0 - 24 * P ^ 3 * T ^ 3 * a ^ 5 * f ^ 2 * u1 * y1 - 3 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * u0 * u1 + 2 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * u0 ^ 2 - 2 * P ^ 3 * T ^ 3 * a ^ 6 * f ^ 2 * u1 ^ 2 - 6 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v0 * v1 - 24 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v0 * y0 + 18 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v0 * y1 + 4 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v0 ^ 2 + 18 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v1 * y0 + 24 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v1 * y1 - 4 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * v1 ^ 2 - 54 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * y0 * y1 + 36 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * y0 ^ 2 - 36 * P ^ 4 * T ^ 3 * a ^ 5 * f ^ 2 * y1 ^ 2 - 4 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u0 * v0 + 3 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u0 * v1 + 12 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u0 * y0 - 9 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u0 * y1 + 3 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u1 * v0 + 4 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u1 * v1 - 9 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u1 * y0 - 12 * P ^ 4 * T ^ 3 * a ^ 6 * f ^ 2 * u1 * y1 - 3 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v0 * v1 - 12 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v0 * y0 + 9 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v0 * y1 + 2 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v0 ^ 2 + 9 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v1 * y0 + 12 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v1 * y1 - 2 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * v1 ^ 2 - 27 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * y0 * y1 + 18 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * y0 ^ 2 - 18 * P ^ 5 * T ^ 3 * a ^ 6 * f ^ 2 * y1 ^ 2 - 4 * T ^ 3 * a ^ 2 * f ^ 2 * u0 * v0 + 3 * T ^ 3 * a ^ 2 * f ^ 2 * u0 * v1 + 12 * T ^ 3 * a ^ 2 * f ^ 2 * u0 * y0 - 9 * T ^ 3 * a ^ 2 * f ^ 2 * u0 * y1 + 3 * T ^ 3 * a ^ 2 * f ^ 2 * u1 * v0 + 4 * T ^ 3 * a ^ 2 * f ^ 2 * u1 * v1 - 9 * T ^ 3 * a ^ 2 * f ^ 2 * u1 * y0 - 12 * T ^ 3 * a ^ 2 * f ^ 2 * u1 * y1 - 6 * T ^ 3 * a ^ 3 * f ^ 2 * u0 * u1 + 4 * T ^ 3 * a ^ 3 * f ^ 2 * u0 ^ 2 - 4 * T ^ 3 * a ^ 3 * f ^ 2 * u1 ^ 2) * hp3

theorem pairM {R : Type*} [CommRing R] (T J f k x0 x1 u0 u1 y0 y1 v0 v1 W0 W1 bh0 bh1 gh0 gh1 yh0 yh1 vh0 vh1 c1 ch Jr : R)
    (ht : T ^ 2 = 1) (hbh0 : bh0 = T * x0) (hbh1 : bh1 = -T * x1) (hgh0 : gh0 = -T * u0) (hgh1 : gh1 = T * u1)
    (hyh0 : yh0 = -T * y0) (hyh1 : yh1 = T * y1) (hvh0 : vh0 = T * (v0 + W0)) (hvh1 : vh1 = -T * (v1 + W1))
    (hc1 : c1 = f * (x1 + 2 * x0)) (hch : ch = f * (bh0 + 2 * bh1)) (hJr : Jr = -J)
    (hcas : W0 * x1 - W1 * x0 = -T * k * J ^ 2) :
    ((T * (-1)) * J ^ 3 * (f * (u1 + 2 * u0) * (f * (2 * x1 - x0)) - c1 * (f * (2 * u1 - u0))) + (T * (-1)) * J ^ 2 * (c1 * (f * (2 * v1 - v0)) - f * (v1 + 2 * v0) * (f * (2 * x1 - x0))) - 3 * ((T * (-1)) * J ^ 2 * (c1 * (f * (2 * y1 - y0)) + f * (y1 + 2 * y0) * (f * (2 * x1 - x0))))) + (T * Jr ^ 3 * (f * (gh0 + 2 * gh1) * (f * (2 * bh0 - bh1)) - ch * (f * (2 * gh0 - gh1))) + T * Jr ^ 2 * (ch * (f * (2 * vh0 - vh1)) - f * (vh0 + 2 * vh1) * (f * (2 * bh0 - bh1))) - 3 * (T * Jr ^ 2 * (ch * (f * (2 * yh0 - yh1)) + f * (yh0 + 2 * yh1) * (f * (2 * bh0 - bh1))))) = 5 * f ^ 2 * k * J ^ 4 := by
  subst hch hbh0 hbh1 hgh0 hgh1 hyh0 hyh1 hvh0 hvh1 hc1 hJr
  linear_combination (-5 * J ^ 2 * T * f ^ 2) * hcas + (- 5 * J ^ 2 * T * W0 * f ^ 2 * x1 + 5 * J ^ 2 * T * W1 * f ^ 2 * x0 - 5 * J ^ 2 * T * f ^ 2 * v0 * x1 + 5 * J ^ 2 * T * f ^ 2 * v1 * x0 + 12 * J ^ 2 * T * f ^ 2 * x0 * y0 - 9 * J ^ 2 * T * f ^ 2 * x0 * y1 - 9 * J ^ 2 * T * f ^ 2 * x1 * y0 - 12 * J ^ 2 * T * f ^ 2 * x1 * y1 + 5 * J ^ 3 * T * f ^ 2 * u0 * x1 - 5 * J ^ 3 * T * f ^ 2 * u1 * x0 + 5 * J ^ 4 * f ^ 2 * k) * ht

theorem wrec {R : Type*} [CommRing R] (T N K v0 v1 v2 vh0 vh1 vh2 u0 u1 u2 gh0 gh1 gh2 x0 x1 x2 bh0 bh1 bh2 : R)
    (ht : T ^ 2 = 1) (hK : K = -N - 3) (hgh0 : gh0 = -T * u0) (hgh1 : gh1 = T * u1) (hgh2 : gh2 = -T * u2)
    (hbh0 : bh0 = T * x0) (hbh1 : bh1 = -T * x1) (hbh2 : bh2 = T * x2)
    (eA : (N + 2) ^ 2 * v2 + 2 * (N + 2) * u2 + x2 = (11 * (N + 1) ^ 2 + 11 * (N + 1) + 3) * v1 + (22 * (N + 1) + 11) * u1 + 11 * x1 + (N + 1) ^ 2 * v0 + 2 * (N + 1) * u0 + x0)
    (eB : (K + 2) ^ 2 * vh0 + 2 * (K + 2) * gh0 + bh0 = (11 * (K + 1) ^ 2 + 11 * (K + 1) + 3) * vh1 + (22 * (K + 1) + 11) * gh1 + 11 * bh1 + (K + 1) ^ 2 * vh2 + 2 * (K + 1) * gh2 + bh2) :
    (N + 2) ^ 2 * (T * vh2 - v2) = (11 * (N + 1) ^ 2 + 11 * (N + 1) + 3) * (-T * vh1 - v1) + (N + 1) ^ 2 * (T * vh0 - v0) := by
  subst hK hgh0 hgh1 hgh2 hbh0 hbh1 hbh2
  linear_combination (-1 : R) * eA + (-T) * eB + (2 * N * u0 + 22 * N * u1 - 2 * N * u2 + 2 * u0 + 33 * u1 - 4 * u2 + x0 + 11 * x1 - x2) * ht

set_option maxHeartbeats 1600000 in
theorem h1_of : YA → A2 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hYA hA hH2
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  intro p hp h7 q B b g1 g2 hg1z hg1o hg2z hg2o hg1 hg2 i c hh ee
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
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
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → ZMod (p ^ 3), Y = Classical.choose OMA.SisterS2Lemmas.Y_ex p := ⟨_, rfl⟩
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.bpm1 p hp h7
  have hbp1 : b (p - 1) = 1 := by rw [hbb]; exact hb1
  have hR : ∀ s, s < p → b s - (p : ZMod (p ^ 3)) * g1 s + (p : ZMod (p ^ 3)) ^ 2 * (g2 s - 3 * Y s) = (-1) ^ s * b (p - 1 - s) := by
    intro s hs
    rw [hbb, hbb, hG1, hG2, hYd]
    linear_combination OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.refl3 p hp h7 hb1 s hs
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have h2 : (2 : ZMod (p ^ 3)) * 2⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hp3 := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.pcube p
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hsq : ∀ n, ((-1 : ZMod (p ^ 3)) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpar : ∀ n, n < p → (-1 : ZMod (p ^ 3)) ^ (p - 1 - n) = (-1) ^ n := by
    intro n hn
    have e := pow_add (-1 : ZMod (p ^ 3)) (p - 1 - n) n
    rw [show p - 1 - n + n = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at e
    linear_combination (-((-1 : ZMod (p ^ 3)) ^ n)) * e + (-((-1 : ZMod (p ^ 3)) ^ (p - 1 - n))) * hsq n
  -- the summands
  obtain ⟨fq, hfq⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * c n * ee b n * i n ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨FA, hFA⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * i n ^ 2 * (2 * i n * c n * ee b n - (hh g1 n * ee b n + c n * ee g1 n)) := ⟨_, fun _ => rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * (3 * c n * ee b n * i n ^ 4 - 2 * (c n * ee g1 n + hh g1 n * ee b n) * i n ^ 3 +
      (hh g1 n * ee g1 n + c n * ee (fun r => g2 r - 3 * Y r) n + hh (fun r => g2 r - 3 * Y r) n * ee b n) * i n ^ 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨FP, hFP⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * i n ^ 2 * (hh g1 n * ee g1 n + 2 * hh g2 n * ee b n - 3 * i n ^ 2 * c n * ee b n) := ⟨_, fun _ => rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * i n ^ 3 * (6 * i n * c n * ee b n - 3 * hh g1 n * ee b n - c n * ee g1 n) := ⟨_, fun _ => rfl⟩
  obtain ⟨FM, hFM⟩ : ∃ F : ℕ → ZMod (p ^ 3), ∀ n, F n = (-1) ^ n * i n ^ 3 * (hh g1 n * ee b n - c n * ee g1 n) + (-1) ^ n * i n ^ 2 * (c n * ee g2 n - hh g2 n * ee b n) -
      3 * ((-1) ^ n * i n ^ 2 * (c n * ee Y n + hh Y n * ee b n)) := ⟨_, fun _ => rfl⟩
  -- stage 1: exact reflection of the U2 sum
  have st1 : ∀ t, t < p - 1 → fq (p - 1 - t) - fq (t + 1) = (p : ZMod (p ^ 3)) * FA (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * FB (t + 1) := by
    intro t ht
    rw [hfq, hfq, hFA, hFB]
    simp only [hh, ee, Nat.add_sub_cancel]
    rw [show p - 1 - t - 1 = p - 1 - (t + 1) by omega, hpar t (by omega)]
    have hq : q (p - 1 - t) = (p : ZMod (p ^ 3)) - q (t + 1) := by
      simp only [q]
      rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega : t + 1 ≤ p)]
    have hz := algZ (p : ZMod (p ^ 3)) (q (t + 1)) (i (t + 1)) (i (p - 1 - t)) hp3
      (hiq (t + 1) (by omega) (by omega)) (by rw [← hq]; exact hiq (p - 1 - t) (by omega) (by omega))
    have r1 := hR (t + 1) (by omega)
    have r0 := hR t (by omega)
    have hc' := hc5 (p - 2 - t)
    rw [show p - 2 - t + 1 = p - 1 - t by omega, show p - 2 - t = p - 1 - (t + 1) by omega] at hc'
    have key := ex1 (p : ZMod (p ^ 3)) ((-1) ^ t) 5⁻¹ (i (t + 1)) (i (p - 1 - t)) (b t) (b (t + 1)) (g1 t) (g1 (t + 1)) (g2 t) (g2 (t + 1))
      (Y t) (Y (t + 1)) (b (p - 1 - (t + 1))) (b (p - 1 - t)) (c (t + 1)) (c (p - 1 - t)) (hsq t) hp3 hz
      (by linear_combination (5 : ZMod (p ^ 3))⁻¹ * hc5 t - c (t + 1) * h5)
      (by linear_combination (-((-1 : ZMod (p ^ 3)) ^ t)) * r0 - b (p - 1 - t) * hsq t)
      (by linear_combination ((-1 : ZMod (p ^ 3)) ^ t) * r1 - b (p - 1 - (t + 1)) * hsq t)
      (by linear_combination (5 : ZMod (p ^ 3))⁻¹ * hc' - c (p - 1 - t) * h5)
    linear_combination key
  have hrefl : ∑ t ∈ Finset.range (p - 1), fq (p - 1 - t) = ∑ t ∈ Finset.range (p - 1), fq (t + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    omega
  have E1 : (p : ZMod (p ^ 3)) * ∑ t ∈ Finset.range (p - 1), FA (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * ∑ t ∈ Finset.range (p - 1), FB (t + 1) = 0 := by
    have hs := Finset.sum_congr rfl (fun t ht => st1 t (Finset.mem_range.mp ht))
    have hs2 : ∑ t ∈ Finset.range (p - 1), (fq (p - 1 - t) - fq (t + 1)) = 0 := by
      rw [Finset.sum_sub_distrib, hrefl, sub_self]
    have hsplit : ∑ t ∈ Finset.range (p - 1), ((p : ZMod (p ^ 3)) * FA (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * FB (t + 1)) =
        (p : ZMod (p ^ 3)) * ∑ t ∈ Finset.range (p - 1), FA (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * ∑ t ∈ Finset.range (p - 1), FB (t + 1) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    linear_combination hs2 - hs - hsplit
  have hAr : (p : ZMod (p ^ 3)) * ∑ t ∈ Finset.range (p - 1), FA (t + 1) = 0 := by
    have hu0 : (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (2 * i s * c s * ee b s - (hh g1 s * ee b s + c s * ee g1 s)) = 0 :=
      hA p hp h7 g1 hg1z hg1o hg1
    rw [Finset.sum_Ico_eq_sum_range] at hu0
    rw [← hu0]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [hFA, add_comm 1 t]
  have k2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ t ∈ Finset.range (p - 1), F3 (t + 1) = 0 := by
    have hu0 : (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * ee b s - 3 * hh g1 s * ee b s - c s * ee g1 s) = 0 :=
      hH2 p hp h7 g1 hg1z hg1o hg1
    rw [Finset.sum_Ico_eq_sum_range] at hu0
    rw [← hu0]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [hF3, add_comm 1 t]
  have hdec : ∑ t ∈ Finset.range (p - 1), FB (t + 1) = ∑ t ∈ Finset.range (p - 1), FP (t + 1) + ∑ t ∈ Finset.range (p - 1), F3 (t + 1) +
      ∑ t ∈ Finset.range (p - 1), FM (t + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [hFB, hFP, hF3, hFM]
    simp only [hh, ee]
    ring
  -- stage 2: the remaining sum vanishes mod p
  have hP2M : (p : ZMod (p ^ 3)) ^ 2 * ∑ t ∈ Finset.range (p - 1), FM (t + 1) = 0 := by
    have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
    set φ : ZMod (p ^ 3) →+* ZMod p := ZMod.castHom hd (ZMod p) with hφ
    have hφP : φ (p : ZMod (p ^ 3)) = 0 := by rw [map_natCast, ZMod.natCast_self]
    have hsp : ∀ n, ((-1 : ZMod p) ^ n) ^ 2 = 1 := fun n => by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hpk : ∀ X Z : ZMod (p ^ 3), (p : ZMod (p ^ 3)) * X = (p : ZMod (p ^ 3)) ^ 2 * Z → φ X = 0 := by
      intro X Z hXZ
      have e : (p : ZMod (p ^ 3)) ^ 2 * (X - (p : ZMod (p ^ 3)) * Z) = 0 := by linear_combination (p : ZMod (p ^ 3)) * hXZ
      have e2 := OMA.SisterS2Lemmas.unkill p hp hd _ e
      rw [map_sub, map_mul, hφP, zero_mul, sub_zero] at e2
      exact e2
    have hβ : ∀ n, n < p → φ (b (p - 1 - n)) = (-1) ^ n * φ (b n) := by
      intro n hn
      have e := congrArg φ (hR n hn)
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, hφP] at e
      linear_combination (-((-1 : ZMod p) ^ n)) * e + (-φ (b (p - 1 - n))) * hsp n
    have hg1a : ∀ n, n < p → φ (g1 (p - 1 - n)) = -((-1 : ZMod p) ^ n * φ (g1 n)) := by
      intro n hn
      have e1 := hR n hn
      have e2 := hR (p - 1 - n) (by omega)
      rw [show p - 1 - (p - 1 - n) = n by omega, hpar n hn] at e2
      have hX : (p : ZMod (p ^ 3)) * (g1 n + (-1) ^ n * g1 (p - 1 - n)) =
          (p : ZMod (p ^ 3)) ^ 2 * ((g2 n - 3 * Y n) + (-1) ^ n * (g2 (p - 1 - n) - 3 * Y (p - 1 - n))) := by
        linear_combination -e1 - ((-1 : ZMod (p ^ 3)) ^ n) * e2 - b n * hsq n
      have e := hpk _ _ hX
      simp only [map_add, map_mul, map_pow, map_neg, map_one] at e
      linear_combination ((-1 : ZMod p) ^ n) * e - φ (g1 (p - 1 - n)) * hsp n
    -- Y antireflection mod p
    have hY0 : Y 0 = 0 := by rw [hYd]; exact OMA.SisterS2Lemmas.Y_z p
    have hY1 : Y 1 = 1 := by rw [hYd]; exact OMA.SisterS2Lemmas.Y_o p
    have hb0 : b 0 = 1 := by
      rw [hbb, OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
      simp
    have hYr : ∀ s, s + 2 < p → ((s : ZMod (p ^ 3)) + 2) ^ 2 * Y (s + 2) =
        (11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Y (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * Y s := by
      intro s hs
      rw [hYd]
      exact OMA.SisterS2Lemmas.Y_rec p s hp hs
    have hbr : ∀ n : ℕ, ((n : ZMod (p ^ 3)) + 2) ^ 2 * b (n + 2) =
        (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * b (n + 1) + ((n : ZMod (p ^ 3)) + 1) ^ 2 * b n := by
      intro n
      rw [hbb, hbb, hbb]
      exact OMA.SisterS2Lemmas.bq_rec p n
    have hcas : ∀ n, n + 1 < p → ((n : ZMod (p ^ 3)) + 1) ^ 2 * (b n * Y (n + 1) - b (n + 1) * Y n) = (-1) ^ n := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [show (0 : ℕ) + 1 = 1 from rfl, hY0, hY1, hb0]
        simp
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have e1 := hYr n (by omega)
        have e2 := hbr n
        rw [show n + 1 + 1 = n + 2 from rfl]
        push_cast
        linear_combination (b (n + 1)) * e1 - (Y (n + 1)) * e2 - ih'
    have hαF : φ (Y (p - 1)) = 0 := by
      have e := hYA p hp h7
      rw [← hYd] at e
      exact OMA.SisterS2Lemmas.unkill p hp hd _ e
    have hcasF : ∀ n, n + 1 < p → ((n : ZMod p) + 1) ^ 2 * (φ (b n) * φ (Y (n + 1)) - φ (b (n + 1)) * φ (Y n)) = (-1) ^ n := by
      intro n hn
      have e := congrArg φ (hcas n hn)
      simp only [map_mul, map_sub, map_pow, map_add, map_natCast, map_one, map_neg] at e
      linear_combination e
    have hYrF : ∀ s, s + 2 < p → ((s : ZMod p) + 2) ^ 2 * φ (Y (s + 2)) =
        (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * φ (Y (s + 1)) + ((s : ZMod p) + 1) ^ 2 * φ (Y s) := by
      intro s hs
      have e := congrArg φ (hYr s hs)
      simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
      linear_combination e
    have hy2 : φ (Y (p - 2)) = 1 := by
      have e := hcasF (p - 2) (by omega)
      have hc : ((p - 2 : ℕ) : ZMod p) = -2 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]
        norm_num
      have hpow : (-1 : ZMod p) ^ (p - 2) = -1 := by
        rw [show p - 2 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
      rw [show p - 2 + 1 = p - 1 by omega, hαF, hbp1, map_one, hc, hpow] at e
      linear_combination (-1 : ZMod p) * e
    have hWY : ∀ k, k + 1 < p → ((-1 : ZMod p) ^ k * φ (Y (p - 1 - k)) + φ (Y k) = 0) ∧
        ((-1 : ZMod p) ^ (k + 1) * φ (Y (p - 1 - (k + 1))) + φ (Y (k + 1)) = 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · rw [pow_zero, one_mul, Nat.sub_zero, hαF, hY0, map_zero, add_zero]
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
          have := congrArg (Nat.cast : ℕ → ZMod p) hn
          push_cast at this
          rw [ZMod.natCast_self] at this
          linear_combination (-1 : ZMod p) * this
        rw [hnF] at eN
        have h2' : ((k : ZMod p) + 2) ^ 2 * ((-1 : ZMod p) ^ (k + 2) * φ (Y n) + φ (Y (k + 2))) = 0 := by
          linear_combination (-((-1 : ZMod p) ^ k)) * eN + eK + ((k : ZMod p) + 1) ^ 2 * w0 +
            (11 * ((k : ZMod p) + 1) ^ 2 + 11 * ((k : ZMod p) + 1) + 3) * w1
        have hu := OMA.SisterS2Lemmas.unit_inv p (k + 2) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
        obtain ⟨u, hu2⟩ : ∃ u : ZMod p, ((k : ZMod p) + 2) * u = 1 := ⟨φ ((((k + 2 : ℕ)) : ZMod (p ^ 3)))⁻¹, by
          have := congrArg φ hu
          rw [map_mul, map_one, map_natCast] at this
          push_cast at this ⊢
          exact this⟩
        linear_combination u ^ 2 * h2' - ((-1 : ZMod p) ^ (k + 2) * φ (Y n) + φ (Y (k + 2))) * (((k : ZMod p) + 2) * u + 1) * hu2
    have hyr : ∀ s, s < p → φ (Y (p - 1 - s)) = -((-1 : ZMod p) ^ s * φ (Y s)) := by
      intro s hs
      have w : (-1 : ZMod p) ^ s * φ (Y (p - 1 - s)) + φ (Y s) = 0 := by
        rcases s with _ | k
        · exact (hWY 0 (by omega)).1
        · exact (hWY k (by omega)).2
      linear_combination ((-1 : ZMod p) ^ s) * w - φ (Y (p - 1 - s)) * hsp s
    -- the g2 defect W and its recurrence
    obtain ⟨Wg, hWg⟩ : ∃ Wg : ℕ → ZMod p, ∀ n, Wg n = (-1) ^ n * φ (g2 (p - 1 - n)) - φ (g2 n) := ⟨_, fun _ => rfl⟩
    have hg2rec : ∀ s, s + 2 < p → ((s : ZMod p) + 2) ^ 2 * φ (g2 (s + 2)) + 2 * ((s : ZMod p) + 2) * φ (g1 (s + 2)) + φ (b (s + 2)) =
        (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * φ (g2 (s + 1)) + (22 * ((s : ZMod p) + 1) + 11) * φ (g1 (s + 1)) +
          11 * φ (b (s + 1)) + ((s : ZMod p) + 1) ^ 2 * φ (g2 s) + 2 * ((s : ZMod p) + 1) * φ (g1 s) + φ (b s) := by
      intro s hs
      have e := OMA.SisterS2Lemmas.G2_rec p s hp hs
      simp only [← hbb, ← hG1, ← hG2] at e
      have e2 := congrArg φ e
      simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e2
      linear_combination e2
    have hWrec : ∀ N, N + 2 < p → ((N : ZMod p) + 2) ^ 2 * Wg (N + 2) =
        (11 * ((N : ZMod p) + 1) ^ 2 + 11 * ((N : ZMod p) + 1) + 3) * Wg (N + 1) + ((N : ZMod p) + 1) ^ 2 * Wg N := by
      intro N hN
      obtain ⟨K, hK⟩ : ∃ K, p = K + N + 3 := ⟨p - N - 3, by omega⟩
      have eA := hg2rec N hN
      have eB := hg2rec K (by omega)
      rw [show K + 2 = p - 1 - N by omega, show K + 1 = p - 1 - (N + 1) by omega] at eB
      have hKF : (K : ZMod p) = -(N : ZMod p) - 3 := by
        have := congrArg (Nat.cast : ℕ → ZMod p) hK
        push_cast at this
        rw [ZMod.natCast_self] at this
        linear_combination (-1 : ZMod p) * this
      have a2 := hg1a (N + 2) (by omega)
      rw [show p - 1 - (N + 2) = K by omega] at a2
      have b2 := hβ (N + 2) (by omega)
      rw [show p - 1 - (N + 2) = K by omega] at b2
      have key := wrec ((-1 : ZMod p) ^ N) (N : ZMod p) (K : ZMod p) (φ (g2 N)) (φ (g2 (N + 1))) (φ (g2 (N + 2)))
        (φ (g2 (p - 1 - N))) (φ (g2 (p - 1 - (N + 1)))) (φ (g2 K)) (φ (g1 N)) (φ (g1 (N + 1))) (φ (g1 (N + 2)))
        (φ (g1 (p - 1 - N))) (φ (g1 (p - 1 - (N + 1)))) (φ (g1 K)) (φ (b N)) (φ (b (N + 1))) (φ (b (N + 2)))
        (φ (b (p - 1 - N))) (φ (b (p - 1 - (N + 1)))) (φ (b K)) (hsp N) hKF
        (by rw [hg1a N (by omega)]; ring) (by rw [hg1a (N + 1) (by omega)]; ring) (by rw [a2]; ring)
        (by rw [hβ N (by omega)]) (by rw [hβ (N + 1) (by omega)]; ring) (by rw [b2]; ring)
        (by linear_combination eA) (by linear_combination eB)
      rw [hWg, hWg, hWg, show p - 1 - (N + 2) = K by omega]
      linear_combination key
    obtain ⟨κ, hκ⟩ : ∃ κ : ZMod p, κ = φ (b 0) * Wg 1 - φ (b 1) * Wg 0 := ⟨_, rfl⟩
    have hbrF : ∀ n : ℕ, ((n : ZMod p) + 2) ^ 2 * φ (b (n + 2)) =
        (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * φ (b (n + 1)) + ((n : ZMod p) + 1) ^ 2 * φ (b n) := by
      intro n
      have e := congrArg φ (hbr n)
      simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
      linear_combination e
    have hC : ∀ n, n + 1 < p → ((n : ZMod p) + 1) ^ 2 * (φ (b n) * Wg (n + 1) - φ (b (n + 1)) * Wg n) = (-1) ^ n * κ := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [hκ]
        simp
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have e1 := hWrec n (by omega)
        have e2 := hbrF n
        rw [show n + 1 + 1 = n + 2 from rfl]
        push_cast
        linear_combination (φ (b (n + 1))) * e1 - (Wg (n + 1)) * e2 - ih'
    have h5p : 5 * φ 5⁻¹ = 1 := by
      have e := congrArg φ h5
      rwa [map_mul, map_ofNat, map_one] at e
    have h2F : 2 * φ 2⁻¹ = 1 := by
      have e := congrArg φ h2
      rwa [map_mul, map_ofNat, map_one] at e
    have hpair : ∀ t, t < p - 1 → φ (FM (t + 1)) + φ (FM (p - 1 - t)) = 5 * φ 5⁻¹ ^ 2 * κ * φ (i (t + 1)) ^ 4 := by
      intro t ht
      have hq : q (p - 1 - t) = (p : ZMod (p ^ 3)) - q (t + 1) := by
        simp only [q]
        rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega : t + 1 ≤ p)]
      have hz := algZ (p : ZMod (p ^ 3)) (q (t + 1)) (i (t + 1)) (i (p - 1 - t)) hp3
        (hiq (t + 1) (by omega) (by omega)) (by rw [← hq]; exact hiq (p - 1 - t) (by omega) (by omega))
      have hJr : φ (i (p - 1 - t)) = -φ (i (t + 1)) := by
        have e := congrArg φ hz
        simp only [map_sub, map_neg, map_mul, map_pow, hφP] at e
        linear_combination e
      have hiJe : ((t : ZMod p) + 1) * φ (i (t + 1)) = 1 := by
        have e := congrArg φ (hiq (t + 1) (by omega) (by omega))
        simp only [q, map_mul, map_one, map_natCast] at e
        push_cast at e
        linear_combination e
      have hc1 : φ (c (t + 1)) = φ 5⁻¹ * (φ (b (t + 1)) + 2 * φ (b t)) := by
        have e := congrArg φ (hc5 t)
        simp only [map_add, map_mul, map_ofNat] at e
        linear_combination φ 5⁻¹ * e - φ (c (t + 1)) * h5p
      have hc' := hc5 (p - 2 - t)
      rw [show p - 2 - t + 1 = p - 1 - t by omega, show p - 2 - t = p - 1 - (t + 1) by omega] at hc'
      have hch : φ (c (p - 1 - t)) = φ 5⁻¹ * (φ (b (p - 1 - t)) + 2 * φ (b (p - 1 - (t + 1)))) := by
        have e := congrArg φ hc'
        simp only [map_add, map_mul, map_ofNat] at e
        linear_combination φ 5⁻¹ * e - φ (c (p - 1 - t)) * h5p
      have hcs : Wg t * φ (b (t + 1)) - Wg (t + 1) * φ (b t) = -(-1 : ZMod p) ^ t * κ * φ (i (t + 1)) ^ 2 := by
        linear_combination (-(φ (i (t + 1)) ^ 2)) * hC t (by omega) -
          (Wg t * φ (b (t + 1)) - Wg (t + 1) * φ (b t)) * (((t : ZMod p) + 1) * φ (i (t + 1)) + 1) * hiJe
      have key := pairM ((-1 : ZMod p) ^ t) (φ (i (t + 1))) (φ 5⁻¹) κ (φ (b t)) (φ (b (t + 1))) (φ (g1 t)) (φ (g1 (t + 1)))
        (φ (Y t)) (φ (Y (t + 1))) (φ (g2 t)) (φ (g2 (t + 1))) (Wg t) (Wg (t + 1))
        (φ (b (p - 1 - t))) (φ (b (p - 1 - (t + 1)))) (φ (g1 (p - 1 - t))) (φ (g1 (p - 1 - (t + 1))))
        (φ (Y (p - 1 - t))) (φ (Y (p - 1 - (t + 1)))) (φ (g2 (p - 1 - t))) (φ (g2 (p - 1 - (t + 1))))
        (φ (c (t + 1))) (φ (c (p - 1 - t))) (φ (i (p - 1 - t))) (hsp t)
        (hβ t (by omega)) (by rw [hβ (t + 1) (by omega)]; ring)
        (by rw [hg1a t (by omega)]; ring) (by rw [hg1a (t + 1) (by omega)]; ring)
        (by rw [hyr t (by omega)]; ring) (by rw [hyr (t + 1) (by omega)]; ring)
        (by rw [hWg]; linear_combination (-φ (g2 (p - 1 - t))) * hsp t)
        (by rw [hWg]; linear_combination (-φ (g2 (p - 1 - (t + 1)))) * hsp t)
        hc1 hch hJr (by linear_combination hcs)
      rw [hFM, hFM]
      simp only [hh, ee, Nat.add_sub_cancel]
      rw [show p - 1 - t - 1 = p - 1 - (t + 1) by omega, hpar t (by omega)]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
      linear_combination key
    have hJ4 : ∑ t ∈ Finset.range (p - 1), φ (i (t + 1)) ^ 4 = 0 := by
      have hk := OMA.SisterKappa.p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
      rw [mul_one, OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.hF p hp] at hk
      have e := OMA.SisterS2Lemmas.unkill p hp hd _ hk
      rw [map_sum, Finset.sum_Ico_eq_sum_range] at e
      refine Eq.trans (Finset.sum_congr rfl (fun t ht => ?_)) e
      rw [map_pow, add_comm 1 t]
    have hrefM : ∑ t ∈ Finset.range (p - 1), FM (p - 1 - t) = ∑ t ∈ Finset.range (p - 1), FM (t + 1) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      congr 1
      omega
    have hmA : φ (∑ t ∈ Finset.range (p - 1), FM (t + 1)) = ∑ t ∈ Finset.range (p - 1), φ (FM (t + 1)) := map_sum φ _ _
    have hmB : φ (∑ t ∈ Finset.range (p - 1), FM (p - 1 - t)) = ∑ t ∈ Finset.range (p - 1), φ (FM (p - 1 - t)) := map_sum φ _ _
    have hs := Finset.sum_congr rfl (fun t ht => hpair t (Finset.mem_range.mp ht))
    rw [Finset.sum_add_distrib, ← hmA, ← hmB, hrefM, ← Finset.mul_sum, hJ4, mul_zero] at hs
    have hX : φ (∑ t ∈ Finset.range (p - 1), FM (t + 1)) = 0 := by
      linear_combination φ 2⁻¹ * hs - φ (∑ t ∈ Finset.range (p - 1), FM (t + 1)) * h2F
    exact OMA.SisterKappa.kill1 p 3 hp (by norm_num) hd _ hX
  have hgoal : ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (hh g1 s * ee g1 s + 2 * hh g2 s * ee b s - 3 * i s ^ 2 * c s * ee b s) =
      ∑ t ∈ Finset.range (p - 1), FP (t + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro t _
    rw [hFP, add_comm 1 t]
  rw [hgoal]
  linear_combination E1 - hAr - (p : ZMod (p ^ 3)) ^ 2 * hdec - k2 - hP2M

end OMA.P726HbA2

end

-- ===== from P726HbV2.lean =====
section

/-! Local bridge (not a step file): H2 of the hbV split follows from the pure-b congruence U3,
the sum over s in 1..p-1 of (-1)^s c(s) d(s) / s^3 being 0 mod p^2. -/

namespace OMA.P726HbV2
open OMA.S_oeis_a362726

def U3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) = 0

def Fx (p : ℕ) (b g1 c i : ℕ → ZMod (p ^ 3)) (n : ℕ) : ZMod (p ^ 3) :=
  (-1) ^ n * i n ^ 3 * (6 * i n * c n * (5⁻¹ * (2 * b n - b (n - 1))) - 3 * (5⁻¹ * (g1 n + 2 * g1 (n - 1))) * (5⁻¹ * (2 * b n - b (n - 1))) - c n * (5⁻¹ * (2 * g1 n - g1 (n - 1))))

def fx (p : ℕ) (b c i : ℕ → ZMod (p ^ 3)) (n : ℕ) : ZMod (p ^ 3) :=
  (-1) ^ n * i n ^ 3 * c n * (5⁻¹ * (2 * b n - b (n - 1)))

theorem lvl {R : Type*} [CommRing R] (P τ B0 B1 G0 G1 β0 β1 γ0 γ1 cs c' f5 : R)
    (ht : τ ^ 2 = 1) (h5 : 5 * f5 = 1)
    (r1 : P * (B1 - P * G1) = P * (τ * (-1) * β0)) (r0 : P * (B0 - P * G0) = P * (τ * β1))
    (hcs : 5 * cs = B1 + 2 * B0) (hc' : 5 * c' = β1 + 2 * β0)
    (g0r : P ^ 2 * (G0 + τ * γ1) = 0) (g1r : P ^ 2 * (G1 + τ * (-1) * γ0) = 0) :
    P * c' = P * (τ * (-1) * (f5 * (2 * B1 - B0) - P * (f5 * (2 * G1 - G0)))) ∧
    P * (f5 * (2 * β1 - β0)) = P * (-(τ * (-1)) * (cs - P * (f5 * (G1 + 2 * G0)))) ∧
    P ^ 2 * (f5 * (γ1 + 2 * γ0)) = P ^ 2 * (-(τ * (-1)) * (f5 * (2 * G1 - G0))) ∧
    P ^ 2 * (f5 * (2 * γ1 - γ0)) = P ^ 2 * (τ * (-1) * (f5 * (G1 + 2 * G0))) := by
  have hb0 : P * β0 = -τ * (P * (B1 - P * G1)) := by linear_combination τ * r1 - P * β0 * ht
  have hb1 : P * β1 = τ * (P * (B0 - P * G0)) := by linear_combination -τ * r0 - P * β1 * ht
  have hg1 : P ^ 2 * γ1 = -τ * (P ^ 2 * G0) := by linear_combination τ * g0r - P ^ 2 * γ1 * ht
  have hg0 : P ^ 2 * γ0 = τ * (P ^ 2 * G1) := by linear_combination -τ * g1r - P ^ 2 * γ0 * ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination P * f5 * hc' - P * c' * h5 + f5 * hb1 + 2 * f5 * hb0
  · linear_combination 2 * f5 * hb1 - f5 * hb0 + τ * P * cs * h5 - τ * P * f5 * hcs
  · linear_combination f5 * hg1 + 2 * f5 * hg0
  · linear_combination 2 * f5 * hg1 - f5 * hg0

theorem asm {R : Type*} [CommRing R] (P τ a z cp dp c1p d1p cs d c1 d1 : R) (ht : τ ^ 2 = 1) (hp3 : P ^ 3 = 0)
    (hz : P * z = -P * a - P ^ 2 * a ^ 2)
    (Pc : P * cp = P * (τ * (-1) * (d - P * d1)))
    (Pd : P * dp = P * (-(τ * (-1)) * (cs - P * c1)))
    (Pc1 : P ^ 2 * c1p = P ^ 2 * (-(τ * (-1)) * d1))
    (Pd1 : P ^ 2 * d1p = P ^ 2 * (τ * (-1) * c1)) :
    P ^ 2 * (τ * (-1) * a ^ 3 * (6 * a * cs * d - 3 * c1 * d - cs * d1) + τ * z ^ 3 * (6 * z * cp * dp - 3 * c1p * dp - cp * d1p)) +
      4 * P * (τ * (-1) * a ^ 3 * cs * d + τ * z ^ 3 * cp * dp) = 0 := by
  linear_combination (6 * P * cp * dp * τ * z ^ 3 - 3 * P * c1p * dp * τ * z ^ 2 - P * cp * d1p * τ * z ^ 2 + 4 * cp * dp * τ * z ^ 2 - 6 * P * a * cp * dp * τ * z ^ 2 - 6 * P ^ 2 * a ^ 2 * cp * dp * τ * z ^ 2 + 3 * P * a * c1p * dp * τ * z + 3 * P ^ 2 * a ^ 2 * c1p * dp * τ * z + P * a * cp * d1p * τ * z + P ^ 2 * a ^ 2 * cp * d1p * τ * z - 4 * a * cp * dp * τ * z + 2 * P * a ^ 2 * cp * dp * τ * z + 12 * P ^ 2 * a ^ 3 * cp * dp * τ * z + 6 * P ^ 3 * a ^ 4 * cp * dp * τ * z - 3 * P * a ^ 2 * c1p * dp * τ - 6 * P ^ 2 * a ^ 3 * c1p * dp * τ - 3 * P ^ 3 * a ^ 4 * c1p * dp * τ - P * a ^ 2 * cp * d1p * τ - 2 * P ^ 2 * a ^ 3 * cp * d1p * τ - P ^ 3 * a ^ 4 * cp * d1p * τ + 4 * a ^ 2 * cp * dp * τ + 2 * P * a ^ 3 * cp * dp * τ - 14 * P ^ 2 * a ^ 4 * cp * dp * τ - 18 * P ^ 3 * a ^ 5 * cp * dp * τ - 6 * P ^ 4 * a ^ 6 * cp * dp * τ) * hz + (P * a ^ 3 * d1p * τ + 3 * P ^ 2 * a ^ 4 * d1p * τ + 3 * P ^ 3 * a ^ 5 * d1p * τ + P ^ 4 * a ^ 6 * d1p * τ - 4 * a ^ 3 * dp * τ - 6 * P * a ^ 4 * dp * τ + 12 * P ^ 2 * a ^ 5 * dp * τ + 32 * P ^ 3 * a ^ 6 * dp * τ + 24 * P ^ 4 * a ^ 7 * dp * τ + 6 * P ^ 5 * a ^ 8 * dp * τ) * Pc + (3 * P * a ^ 3 * c1p * τ + 9 * P ^ 2 * a ^ 4 * c1p * τ + 9 * P ^ 3 * a ^ 5 * c1p * τ + 3 * P ^ 4 * a ^ 6 * c1p * τ + 4 * a ^ 3 * d * τ ^ 2 - 4 * P * a ^ 3 * d1 * τ ^ 2 + 6 * P * a ^ 4 * d * τ ^ 2 - 6 * P ^ 2 * a ^ 4 * d1 * τ ^ 2 - 12 * P ^ 2 * a ^ 5 * d * τ ^ 2 + 12 * P ^ 3 * a ^ 5 * d1 * τ ^ 2 - 32 * P ^ 3 * a ^ 6 * d * τ ^ 2 + 32 * P ^ 4 * a ^ 6 * d1 * τ ^ 2 - 24 * P ^ 4 * a ^ 7 * d * τ ^ 2 + 24 * P ^ 5 * a ^ 7 * d1 * τ ^ 2 - 6 * P ^ 5 * a ^ 8 * d * τ ^ 2 + 6 * P ^ 6 * a ^ 8 * d1 * τ ^ 2) * Pd + (3 * a ^ 3 * cs * τ ^ 2 - 3 * P * a ^ 3 * c1 * τ ^ 2 + 9 * P * a ^ 4 * cs * τ ^ 2 - 9 * P ^ 2 * a ^ 4 * c1 * τ ^ 2 + 9 * P ^ 2 * a ^ 5 * cs * τ ^ 2 - 9 * P ^ 3 * a ^ 5 * c1 * τ ^ 2 + 3 * P ^ 3 * a ^ 6 * cs * τ ^ 2 - 3 * P ^ 4 * a ^ 6 * c1 * τ ^ 2) * Pc1 + (- a ^ 3 * d * τ ^ 2 + P * a ^ 3 * d1 * τ ^ 2 - 3 * P * a ^ 4 * d * τ ^ 2 + 3 * P ^ 2 * a ^ 4 * d1 * τ ^ 2 - 3 * P ^ 2 * a ^ 5 * d * τ ^ 2 + 3 * P ^ 3 * a ^ 5 * d1 * τ ^ 2 - P ^ 3 * a ^ 6 * d * τ ^ 2 + P ^ 4 * a ^ 6 * d1 * τ ^ 2) * Pd1 + (3 * a ^ 4 * cs * d1 * τ ^ 3 - 6 * P * a ^ 4 * c1 * d1 * τ ^ 3 + 21 * P * a ^ 5 * cs * d1 * τ ^ 3 - 24 * P ^ 2 * a ^ 5 * c1 * d1 * τ ^ 3 + 35 * P ^ 2 * a ^ 6 * cs * d1 * τ ^ 3 - 36 * P ^ 3 * a ^ 6 * c1 * d1 * τ ^ 3 - 3 * a ^ 4 * c1 * d * τ ^ 3 + 15 * P * a ^ 5 * c1 * d * τ ^ 3 + 33 * P ^ 2 * a ^ 6 * c1 * d * τ ^ 3 - 12 * a ^ 5 * cs * d * τ ^ 3 - 32 * P * a ^ 6 * cs * d * τ ^ 3 - 24 * P ^ 2 * a ^ 7 * cs * d * τ ^ 3 + 24 * P ^ 3 * a ^ 7 * c1 * d * τ ^ 3 + 24 * P ^ 3 * a ^ 7 * cs * d1 * τ ^ 3 - 24 * P ^ 4 * a ^ 7 * c1 * d1 * τ ^ 3 - 6 * P ^ 3 * a ^ 8 * cs * d * τ ^ 3 + 6 * P ^ 4 * a ^ 8 * c1 * d * τ ^ 3 + 6 * P ^ 4 * a ^ 8 * cs * d1 * τ ^ 3 - 6 * P ^ 5 * a ^ 8 * c1 * d1 * τ ^ 3) * hp3 + (- P ^ 2 * a ^ 3 * cs * d1 * τ - 3 * P ^ 2 * a ^ 3 * c1 * d * τ + 4 * P * a ^ 3 * cs * d * τ + 6 * P ^ 2 * a ^ 4 * cs * d * τ) * ht

theorem h2_of_u3 : U3 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hU
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2
  intro p hp h7 q B b g1 hg1z hg1o hg1 i c h e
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
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.bpm1 p hp h7
  obtain ⟨G2c, Yc, hR⟩ : ∃ G2c Yc : ℕ → ZMod (p ^ 3), ∀ s, s < p →
      b s - (p : ZMod (p ^ 3)) * g1 s + (p : ZMod (p ^ 3)) ^ 2 * G2c s - 3 * (p : ZMod (p ^ 3)) ^ 2 * Yc s = (-1) ^ s * b (p - 1 - s) :=
    ⟨Classical.choose OMA.SisterS2Lemmas.G2_ex p, Classical.choose OMA.SisterS2Lemmas.Y_ex p, fun s hs => by
      rw [hbb, hbb, hG1]
      exact OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.refl3 p hp h7 hb1 s hs⟩
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have h2 : (2 : ZMod (p ^ 3)) * 2⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hp3 := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.pcube p
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hsq : ∀ n, ((-1 : ZMod (p ^ 3)) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpar : ∀ n, n < p → (-1 : ZMod (p ^ 3)) ^ (p - 1 - n) = (-1) ^ n := by
    intro n hn
    have e := pow_add (-1 : ZMod (p ^ 3)) (p - 1 - n) n
    rw [show p - 1 - n + n = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at e
    linear_combination (-((-1 : ZMod (p ^ 3)) ^ n)) * e + (-((-1 : ZMod (p ^ 3)) ^ (p - 1 - n))) * hsq n
  have hR1 : ∀ s, s < p → (p : ZMod (p ^ 3)) * (b s - (p : ZMod (p ^ 3)) * g1 s) = (p : ZMod (p ^ 3)) * ((-1) ^ s * b (p - 1 - s)) := by
    intro s hs
    linear_combination (p : ZMod (p ^ 3)) * hR s hs - (G2c s - 3 * Yc s) * hp3
  have hg1r : ∀ n, n < p → (p : ZMod (p ^ 3)) ^ 2 * (g1 n + (-1) ^ n * g1 (p - 1 - n)) = 0 := by
    intro n hn
    have e1 := hR n hn
    have e2 := hR (p - 1 - n) (by omega)
    rw [show p - 1 - (p - 1 - n) = n by omega, hpar n hn] at e2
    linear_combination (-(p : ZMod (p ^ 3))) * e1 + (-(p : ZMod (p ^ 3)) * (-1) ^ n) * e2 + (-(p : ZMod (p ^ 3)) * b n) * hsq n +
      (G2c n - 3 * Yc n + (-1) ^ n * (G2c (p - 1 - n) - 3 * Yc (p - 1 - n))) * hp3
  have tw : ∀ t, t < p - 1 → (p : ZMod (p ^ 3)) ^ 2 * (Fx p b g1 c i (t + 1) + Fx p b g1 c i (p - 1 - t)) +
      4 * (p : ZMod (p ^ 3)) * (fx p b c i (t + 1) + fx p b c i (p - 1 - t)) = 0 := by
    intro t ht
    have e1 : p - 1 - t - 1 = p - 1 - (t + 1) := by omega
    simp only [Fx, fx, Nat.add_sub_cancel, e1]
    rw [hpar t (by omega), pow_succ (-1 : ZMod (p ^ 3)) t]
    have hq : q (p - 1 - t) = (p : ZMod (p ^ 3)) - q (t + 1) := by
      simp only [q]
      rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega : t + 1 ≤ p)]
    have hz := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.algR (p : ZMod (p ^ 3)) (q (t + 1)) (i (p - 1 - t)) (i (t + 1)) hp3
      (hiq (t + 1) (by omega) (by omega)) (by rw [← hq]; exact hiq (p - 1 - t) (by omega) (by omega))
    have r1 := hR1 (t + 1) (by omega)
    have r0 := hR1 t (by omega)
    rw [pow_succ (-1 : ZMod (p ^ 3)) t] at r1
    have hc' := hc5 (p - 2 - t)
    rw [show p - 2 - t + 1 = p - 1 - t by omega, show p - 2 - t = p - 1 - (t + 1) by omega] at hc'
    have g0r := hg1r t (by omega)
    have g1r := hg1r (t + 1) (by omega)
    rw [pow_succ (-1 : ZMod (p ^ 3)) t] at g1r
    obtain ⟨Pc, Pd, Pc1, Pd1⟩ := lvl (p : ZMod (p ^ 3)) ((-1) ^ t) (b t) (b (t + 1)) (g1 t) (g1 (t + 1))
      (b (p - 1 - (t + 1))) (b (p - 1 - t)) (g1 (p - 1 - (t + 1))) (g1 (p - 1 - t)) (c (t + 1)) (c (p - 1 - t)) 5⁻¹
      (hsq t) h5 r1 r0 (hc5 t) hc' g0r g1r
    exact asm _ _ _ _ _ _ _ _ _ _ _ _ (hsq t) hp3 hz Pc Pd Pc1 Pd1
  have hsum := Finset.sum_eq_zero (s := Finset.range (p - 1)) (fun t ht => tw t (Finset.mem_range.mp ht))
  have hrefF : ∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (p - 1 - t) = ∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (t + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    omega
  have hreff : ∑ t ∈ Finset.range (p - 1), fx p b c i (p - 1 - t) = ∑ t ∈ Finset.range (p - 1), fx p b c i (t + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    congr 1
    omega
  have hsplit : ∑ t ∈ Finset.range (p - 1), ((p : ZMod (p ^ 3)) ^ 2 * (Fx p b g1 c i (t + 1) + Fx p b g1 c i (p - 1 - t)) +
      4 * (p : ZMod (p ^ 3)) * (fx p b c i (t + 1) + fx p b c i (p - 1 - t))) =
      (p : ZMod (p ^ 3)) ^ 2 * (∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (t + 1) + ∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (p - 1 - t)) +
      4 * (p : ZMod (p ^ 3)) * (∑ t ∈ Finset.range (p - 1), fx p b c i (t + 1) + ∑ t ∈ Finset.range (p - 1), fx p b c i (p - 1 - t)) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit, hrefF, hreff] at hsum
  have hu0 : (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) = 0 := hU p hp h7
  have hu : (p : ZMod (p ^ 3)) * ∑ t ∈ Finset.range (p - 1), fx p b c i (t + 1) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range] at hu0
    rw [← hu0]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [add_comm 1 t]
    rfl
  have hgoal : ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * e b s - 3 * h g1 s * e b s - c s * e g1 s) =
      ∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (t + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro t _
    rw [add_comm 1 t]
    rfl
  rw [hgoal]
  linear_combination (2⁻¹ : ZMod (p ^ 3)) * hsum - 8 * 2⁻¹ * hu - (p : ZMod (p ^ 3)) ^ 2 * (∑ t ∈ Finset.range (p - 1), Fx p b g1 c i (t + 1)) * h2

end OMA.P726HbV2

end

-- ===== from P726A2Top.lean =====
section

/-! Local bridge (not a step file): A2 of P726HbA2 from YA and one statement over F_p.

With A = Ab p (the Apery polynomial mod p of P726U3Top), Fb p = 4 Pbar p - 3 Mbar p and Kd G = 2 G - X G':
  a2_of_crit : YA -> (for all primes p >= 7, Crit p (Kd (Fb p)) = 0) -> A2
  crit_of_u3 : U3 -> for all primes p >= 7, Crit p (Fb p) = 0
  a2_of_u3   : YA -> U3 -> (for all primes p >= 7, Rho p (Fb p) = 0) -> A2,   Rho p G = Crit p (4 G - X G')
  h1_of_u3   : YA -> U3 -> (for all primes p >= 7, Rho p (Fb p) = 0) -> H1 of R726H2R1.
The proof: jets of the lifted polynomial AA p at s and -1-s (P726N2), the Taylor step step1 of P726U3Top
applied to Kd (Fp (AA p)), and the vanishing of the Y-correction sum mod p (P726A2Y.ysum, which uses YA). -/

open Polynomial Finset

namespace OMA.P726A2Top
open OMA.S_oeis_a362726 OMA.P726U3

section gen
variable {R : Type*} [CommRing R]

noncomputable def Fp (A : R[X]) : R[X] := C 4 * (A * A.comp (-1 - X)) - C 3 * (A * A.comp (-X))
noncomputable def Kd (G : R[X]) : R[X] := C 2 * G - X * derivative G

theorem ev_Fp (A : R[X]) (x : R) :
    (Fp A).eval x = 4 * (A.eval x * A.eval (-1 - x)) - 3 * (A.eval x * A.eval (-x)) := by
  simp only [Fp, eval_sub, eval_mul, eval_C, eval_comp, eval_neg, eval_X, eval_one]

theorem ev_dFp (A : R[X]) (x : R) : (derivative (Fp A)).eval x =
    4 * ((derivative A).eval x * A.eval (-1 - x) - A.eval x * (derivative A).eval (-1 - x)) -
    3 * ((derivative A).eval x * A.eval (-x) - A.eval x * (derivative A).eval (-x)) := by
  simp only [Fp, derivative_sub, derivative_mul, derivative_C, derivative_comp, derivative_neg, derivative_X,
    derivative_one, eval_sub, eval_mul, eval_add, eval_C, eval_comp, eval_neg, eval_X, eval_one, eval_zero]
  ring

theorem ev_Kd (G : R[X]) (x : R) : (Kd G).eval x = 2 * G.eval x - x * (derivative G).eval x := by
  simp only [Kd, eval_sub, eval_mul, eval_C, eval_X]

theorem map_Fp {S : Type*} [CommRing S] (φ : R →+* S) (A : R[X]) : (Fp A).map φ = Fp (A.map φ) := by
  simp only [Fp, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_X, map_ofNat, Polynomial.map_ofNat]

theorem map_Kd {S : Type*} [CommRing S] (φ : R →+* S) (G : R[X]) : (Kd G).map φ = Kd (G.map φ) := by
  simp only [Kd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, map_ofNat, Polynomial.map_ofNat, derivative_map]

theorem u3pt (ε i bs bt c f Fs Fm : R) (hf : 5 * f = 1) (hc : 5 * c = bs + 2 * bt)
    (hFs : Fs = 4 * (bs * (ε * bs)) - 3 * (bs * (-ε * bt))) (hFm : Fm = 4 * ((-ε * bt) * bt) - 3 * ((-ε * bt) * bs)) :
    (Fs + Fm) * i ^ 3 = 50 * (ε * i ^ 3 * c * (f * (2 * bs - bt))) := by
  have hc' : c = f * (bs + 2 * bt) := by linear_combination f * hc - c * hf
  subst hc' hFs hFm
  linear_combination (-(2 * (5 * f + 1) * ε * i ^ 3 * (bs + 2 * bt) * (2 * bs - bt))) * hf

theorem a2pt (P ε i s bs bt gs gt Ys Yt c f D1 D0 Ks Km : R)
    (hs : s * i = 1) (hf : 5 * f = 1) (hc : 5 * c = bs + 2 * bt)
    (Ja : P * (D1 + ε * gs - 5 * P * ε * Ys) = 0) (Jb : P * (D0 - ε * gt + 5 * P * ε * Yt) = 0)
    (hKs : Ks = 2 * (4 * (bs * (ε * bs)) - 3 * (bs * (-ε * bt))) -
      s * (4 * (gs * (ε * bs) - bs * D1) - 3 * (gs * (-ε * bt) - bs * D0)))
    (hKm : Km = 2 * (4 * ((-ε * bt) * bt) - 3 * ((-ε * bt) * bs)) -
      (-s) * (4 * (D0 * bt - (-ε * bt) * gt) - 3 * (D0 * bs - (-ε * bt) * gs))) :
    P * ((Ks + Km) * i ^ 3) =
      50 * (P * (ε * i ^ 2 * (2 * i * c * (f * (2 * bs - bt)) -
        (f * (gs + 2 * gt) * (f * (2 * bs - bt)) + c * (f * (2 * gs - gt)))))) +
      5 * (P ^ 2 * (ε * i ^ 2 * (4 * bs * Ys + 6 * bs * Yt - 4 * bt * Yt))) := by
  have hc' : c = f * (bs + 2 * bt) := by linear_combination f * hc - c * hf
  subst hc' hKs hKm
  linear_combination (-(i ^ 2 * P * (4 * ε * gs * bs + 6 * ε * gs * bt - 4 * ε * bt * gt - 4 * bs * D1 + (6 * bs - 4 * bt) * D0))) * hs +
    (4 * bs * i ^ 2) * Ja - ((6 * bs - 4 * bt) * i ^ 2) * Jb -
    (2 * (5 * f + 1) * P * ε * i ^ 2 * (2 * i * (bs + 2 * bt) * (2 * bs - bt) -
      ((gs + 2 * gt) * (2 * bs - bt) + (bs + 2 * bt) * (2 * gs - gt)))) * hf

theorem fin50 (x y u : R) (h : 0 = 50 * x + 5 * y) (hy : y = 0) (hu : 50 * u = 1) : x = 0 := by
  linear_combination (-u) * h - 5 * u * hy - x * hu

end gen

noncomputable def Fb (p : ℕ) : (ZMod p)[X] := C 4 * Pbar p - C 3 * Mbar p
noncomputable def Rho (p : ℕ) (G : (ZMod p)[X]) : ZMod p := Crit p (C 4 * G - X * derivative G)

theorem crit_Kd (p : ℕ) (G : (ZMod p)[X]) : Crit p (Kd G) = Rho p G - 2 * Crit p G := by
  unfold Rho Crit
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Kd, derivative_sub, derivative_mul, derivative_C, derivative_X, eval_sub, eval_mul, eval_add, eval_C,
    eval_X, eval_zero, eval_one]
  ring

theorem map_AA (p : ℕ) (hp : p.Prime) (hd : p ∣ p ^ 3) :
    (OMA.P726N1.AA p).map (ZMod.castHom hd (ZMod p)) = OMA.P726U3.Ab p := by
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := Nat.le_of_dvd h0 hdv; omega)
  have : Fact p.Prime := ⟨hp⟩
  unfold OMA.P726N1.AA OMA.P726U3.Ab
  rw [map_As]
  apply As_congr
  intro k hk
  have h := congrArg (ZMod.castHom hd (ZMod p)) (OMA.P726N1.fu p hu k hk)
  rw [map_mul, map_one, map_natCast] at h
  simp only [wb, map_pow]
  have h2 := eq_inv_of_mul_eq_one_right h
  rw [h2]

theorem map_F (p : ℕ) (hp : p.Prime) (hd : p ∣ p ^ 3) :
    (Fp (OMA.P726N1.AA p)).map (ZMod.castHom hd (ZMod p)) = Fb p := by
  rw [map_Fp, map_AA p hp hd]
  rfl

theorem lift_crit (p : ℕ) (hp : p.Prime) (hd : p ∣ p ^ 3) [NeZero (p ^ 3)] (F : (ZMod (p ^ 3))[X]) :
    (p : ZMod (p ^ 3)) * ∑ s ∈ Ico 1 p, (F.eval (s : ZMod (p ^ 3)) + F.eval (-(s : ZMod (p ^ 3)))) *
      ((s : ZMod (p ^ 3))⁻¹) ^ 3 = 0 ↔ Crit p (F.map (ZMod.castHom hd (ZMod p))) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : ∀ k, 1 ≤ k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h1 h2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := Nat.le_of_dvd (by omega) hdv; omega)
  have hst := step1 (p : ZMod (p ^ 3)) (OMA.P726N1.pcube p) p rfl (fun s => (s : ZMod (p ^ 3))⁻¹) hu F
  have hcz : ZMod.castHom hd (ZMod p) (∑ s ∈ Ico 1 p, ((derivative F).eval (s : ZMod (p ^ 3)) *
      ((s : ZMod (p ^ 3))⁻¹) ^ 3 - 3 * F.eval (s : ZMod (p ^ 3)) * ((s : ZMod (p ^ 3))⁻¹) ^ 4)) =
      Crit p (F.map (ZMod.castHom hd (ZMod p))) := by
    rw [crit_Ico, map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [mem_Ico] at hs
    have hi : ZMod.castHom hd (ZMod p) ((s : ZMod (p ^ 3))⁻¹) = (s : ZMod p)⁻¹ := by
      have := congrArg (ZMod.castHom hd (ZMod p)) (hu s hs.1 hs.2)
      rw [map_mul, map_one, map_natCast] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hi, ← eval_natCast_map, ← eval_natCast_map,
      derivative_map, map_ofNat]
  rw [hst, ← hcz]
  exact ⟨fun h => OMA.P726A2Y.kill_dn p hp hd _ h, fun h => OMA.P726U3.kill_up p hd _ h⟩

theorem yterm (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hya : (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1) = 0) :
    (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Ico 1 p, (-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 2 *
      (4 * Classical.choose OMA.SisterS2Lemmas.bq_ex p s * Classical.choose OMA.SisterS2Lemmas.Y_ex p s + 6 * Classical.choose OMA.SisterS2Lemmas.bq_ex p s * Classical.choose OMA.SisterS2Lemmas.Y_ex p (s - 1) -
        4 * Classical.choose OMA.SisterS2Lemmas.bq_ex p (s - 1) * Classical.choose OMA.SisterS2Lemmas.Y_ex p (s - 1)) = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  apply OMA.P726U3.kill_up p hd
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod (p ^ 3) →+* ZMod p, φ = ZMod.castHom hd (ZMod p) := ⟨_, rfl⟩
  rw [← hφ]
  have hb0 : φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p 0) = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]; simp
  have hb1 : φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p 1) = 3 := by
    have h3 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
      rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]; norm_num
    rw [h3]; exact map_ofNat φ 3
  have hy0 : φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p 0) = 0 := by rw [OMA.SisterS2Lemmas.Y_z, map_zero]
  have hy1 : φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p 1) = 1 := by rw [OMA.SisterS2Lemmas.Y_o, map_one]
  have hbr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 2)) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) +
        ((n : ZMod p) + 1) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p n) := by
    intro n _
    have e := congrArg φ (OMA.SisterS2Lemmas.bq_rec p n)
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
    exact e
  have hyr : ∀ n : ℕ, n + 2 < p → ((n : ZMod p) + 2) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 2)) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 1)) +
        ((n : ZMod p) + 1) ^ 2 * φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p n) := by
    intro n hn
    have e2 : ((n : ZMod (p ^ 3)) + 2) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 2) =
        (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * Classical.choose OMA.SisterS2Lemmas.Y_ex p (n + 1) +
          ((n : ZMod (p ^ 3)) + 1) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p n := by
      rw [OMA.SisterS2Lemmas.Y_ss p n, ← mul_assoc, OMA.SisterS2Lemmas.sq_inv p n hp hn, one_mul]
    have e := congrArg φ e2
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at e
    exact e
  have hbf : ∀ t, t < p → φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - t)) = (-1) ^ t * φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p t) := by
    intro t ht
    have e := congrArg φ (OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.refl3 p hp h7
      (OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.bpm1 p hp h7) t ht)
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_neg, map_one, map_ofNat, ZMod.natCast_self] at e
    have hsq : ((-1 : ZMod p) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (-((-1 : ZMod p) ^ t)) * e - φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - t)) * hsq
  have ha : φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1)) = 0 := by
    rw [hφ]; exact OMA.P726A2Y.kill_dn p hp hd _ hya
  have hz := OMA.P726A2Y.ysum p h7 (fun s => φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p s)) (fun s => φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p s)) hb0 hb1 hy0 hy1 hbr hyr hbf ha
  refine Eq.trans ?_ hz
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mem_Ico] at hs
  have hi : φ ((s : ZMod (p ^ 3))⁻¹) = (s : ZMod p)⁻¹ := by
    have := congrArg φ (OMA.SisterS2Lemmas.unit_inv p s hp (fun hdv => by have := Nat.le_of_dvd (by omega) hdv; omega))
    rw [map_mul, map_one, map_natCast] at this
    exact eq_inv_of_mul_eq_one_right this
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, hi]

theorem core (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (b g Y c : ℕ → ZMod (p ^ 3))
    (hb : b = Classical.choose OMA.SisterS2Lemmas.bq_ex p) (hg : g = Classical.choose OMA.SisterS2Lemmas.G1_ex p) (hY : Y = Classical.choose OMA.SisterS2Lemmas.Y_ex p)
    (hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t) :
    (p : ZMod (p ^ 3)) * ∑ s ∈ Ico 1 p, ((Kd (Fp (OMA.P726N1.AA p))).eval (s : ZMod (p ^ 3)) +
        (Kd (Fp (OMA.P726N1.AA p))).eval (-(s : ZMod (p ^ 3)))) * ((s : ZMod (p ^ 3))⁻¹) ^ 3 =
      50 * ((p : ZMod (p ^ 3)) * ∑ s ∈ Ico 1 p, (-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 2 *
        (2 * (s : ZMod (p ^ 3))⁻¹ * c s * (5⁻¹ * (2 * b s - b (s - 1))) -
          (5⁻¹ * (g s + 2 * g (s - 1)) * (5⁻¹ * (2 * b s - b (s - 1))) + c s * (5⁻¹ * (2 * g s - g (s - 1)))))) +
      5 * ((p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Ico 1 p, (-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 2 *
        (4 * b s * Y s + 6 * b s * Y (s - 1) - 4 * b (s - 1) * Y (s - 1))) := by
  subst hb hg hY
  have hJ := OMA.P726N1.jets p hp h7
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mem_Ico] at hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨j1, j2, j3, j4⟩ := hJ (t + 1) hs.2
  obtain ⟨k1, k2, k3, k4⟩ := hJ t (by omega)
  have hi := OMA.SisterS2Lemmas.unit_inv p (t + 1) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have x1 : (-((t + 1 : ℕ) : ZMod (p ^ 3))) = -1 - (t : ZMod (p ^ 3)) := by push_cast; ring
  have x2 : (-1 - (-((t + 1 : ℕ) : ZMod (p ^ 3)))) = (t : ZMod (p ^ 3)) := by push_cast; ring
  have a3 : (OMA.P726N1.AA p).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) = -(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t := by
    rw [x1, k3]; ring
  have Jb : (p : ZMod (p ^ 3)) * ((derivative (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) -
      (-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.G1_ex p t + 5 * (p : ZMod (p ^ 3)) * (-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.Y_ex p t) = 0 := by
    rw [x1]; linear_combination k4
  have hKs : (Kd (Fp (OMA.P726N1.AA p))).eval ((t + 1 : ℕ) : ZMod (p ^ 3)) =
      2 * (4 * (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * ((-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1))) - 3 * (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * (-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t))) -
        ((t + 1 : ℕ) : ZMod (p ^ 3)) * (4 * (Classical.choose OMA.SisterS2Lemmas.G1_ex p (t + 1) * ((-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) - Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * (derivative (OMA.P726N1.AA p)).eval (-1 - ((t + 1 : ℕ) : ZMod (p ^ 3)))) - 3 * (Classical.choose OMA.SisterS2Lemmas.G1_ex p (t + 1) * (-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) - Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * (derivative (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))))) := by
    rw [ev_Kd, ev_Fp, ev_dFp, j1, j3, a3, j2]
  have hKm : (Kd (Fp (OMA.P726N1.AA p))).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) =
      2 * (4 * ((-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) - 3 * ((-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1))) -
        (-((t + 1 : ℕ) : ZMod (p ^ 3))) * (4 * ((derivative (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t - (-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.G1_ex p t) - 3 * ((derivative (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) - (-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.G1_ex p (t + 1))) := by
    rw [ev_Kd, ev_Fp, ev_dFp, x2, neg_neg, a3, k1, j1, k2, j2]
  have key := a2pt (p : ZMod (p ^ 3)) ((-1) ^ (t + 1)) (((t + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ ((t + 1 : ℕ) : ZMod (p ^ 3))
    (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p t) (Classical.choose OMA.SisterS2Lemmas.G1_ex p (t + 1)) (Classical.choose OMA.SisterS2Lemmas.G1_ex p t) (Classical.choose OMA.SisterS2Lemmas.Y_ex p (t + 1)) (Classical.choose OMA.SisterS2Lemmas.Y_ex p t) (c (t + 1)) 5⁻¹
    ((derivative (OMA.P726N1.AA p)).eval (-1 - ((t + 1 : ℕ) : ZMod (p ^ 3))))
    ((derivative (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3)))) _ _ hi h5 (hc5 t) j4 Jb hKs hKm
  simp only [Nat.add_sub_cancel]
  linear_combination key

theorem a2_of_crit (hYA : OMA.P726HbA2.YA) (h : ∀ p, p.Prime → 7 ≤ p → Crit p (Kd (Fb p)) = 0) :
    OMA.P726HbA2.A2 := by
  intro p hp h7 q B b g1 hg1z hg1o hg1 i c hh ee
  have hNZ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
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
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  have hcore := core p hp h7 b g1 (Classical.choose OMA.SisterS2Lemmas.Y_ex p) c (funext hbb) (funext hG1) rfl hc5
  have hy := yterm p hp h7 (hYA p hp h7)
  rw [← funext hbb] at hy
  have hl := (lift_crit p hp hd (Kd (Fp (OMA.P726N1.AA p)))).mpr (by rw [map_Kd, map_F p hp hd]; exact h p hp h7)
  rw [hl] at hcore
  have h50 := OMA.SisterS2Lemmas.unit_inv p 50 hp (fun hd' => by
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 25 from hd') with h2 | h25
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 5 * 5 from h25) with h5' | h5'
      all_goals (have := Nat.le_of_dvd (by norm_num) h5'; omega))
  push_cast at h50
  exact fin50 _ _ _ hcore hy h50

theorem u3_crit_at (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    (p : ZMod (p ^ 3)) * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) = 0 →
      Crit p (Fb p) = 0 := by
  intro q B b i c hU
  have hNZ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hbb : ∀ t, b t = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  have hJ := OMA.P726N1.jets p hp h7
  have hU2 : (p : ZMod (p ^ 3)) * ∑ s ∈ Ico 1 p, (-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) = 0 := hU
  have hpt : ∀ s ∈ Ico 1 p, ((Fp (OMA.P726N1.AA p)).eval (s : ZMod (p ^ 3)) + (Fp (OMA.P726N1.AA p)).eval (-(s : ZMod (p ^ 3)))) *
      ((s : ZMod (p ^ 3))⁻¹) ^ 3 = 50 * ((-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) := by
    intro s hs
    simp only [mem_Ico] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨j1, _, j3, _⟩ := hJ (t + 1) hs.2
    obtain ⟨k1, _, k3, _⟩ := hJ t (by omega)
    have x1 : (-((t + 1 : ℕ) : ZMod (p ^ 3))) = -1 - (t : ZMod (p ^ 3)) := by push_cast; ring
    have x2 : (-1 - (-((t + 1 : ℕ) : ZMod (p ^ 3)))) = (t : ZMod (p ^ 3)) := by push_cast; ring
    have a3 : (OMA.P726N1.AA p).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) = -(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t := by
      rw [x1, k3]; ring
    have hFs : (Fp (OMA.P726N1.AA p)).eval ((t + 1 : ℕ) : ZMod (p ^ 3)) =
        4 * (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * ((-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1))) - 3 * (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1) * (-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t)) := by
      rw [ev_Fp, j1, j3, a3]
    have hFm : (Fp (OMA.P726N1.AA p)).eval (-((t + 1 : ℕ) : ZMod (p ^ 3))) =
        4 * ((-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) - 3 * ((-(-1) ^ (t + 1) * Classical.choose OMA.SisterS2Lemmas.bq_ex p t) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) := by
      rw [ev_Fp, x2, neg_neg, a3, k1, j1]
    have key := u3pt ((-1) ^ (t + 1)) (((t + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ (Classical.choose OMA.SisterS2Lemmas.bq_ex p (t + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p t) (c (t + 1)) 5⁻¹ _ _
      h5 (by rw [hc5 t, hbb, hbb]) hFs hFm
    rw [show t + 1 - 1 = t by omega, hbb, hbb]
    linear_combination key
  have e : ∑ s ∈ Ico 1 p, ((Fp (OMA.P726N1.AA p)).eval (s : ZMod (p ^ 3)) + (Fp (OMA.P726N1.AA p)).eval (-(s : ZMod (p ^ 3)))) *
      ((s : ZMod (p ^ 3))⁻¹) ^ 3 = 50 * ∑ s ∈ Ico 1 p, (-1) ^ s * ((s : ZMod (p ^ 3))⁻¹) ^ 3 * c s * (5⁻¹ * (2 * b s - b (s - 1))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpt
  rw [← map_F p hp hd]
  apply (lift_crit p hp hd (Fp (OMA.P726N1.AA p))).mp
  rw [e]
  linear_combination 50 * hU2

theorem crit_of_u3 (hU : OMA.P726HbV2.U3) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Crit p (Fb p) = 0 :=
  u3_crit_at p hp h7 (hU p hp h7)

theorem a2_of_u3 (hYA : OMA.P726HbA2.YA) (hU : OMA.P726HbV2.U3)
    (hR : ∀ p, p.Prime → 7 ≤ p → Rho p (Fb p) = 0) : OMA.P726HbA2.A2 :=
  a2_of_crit hYA (fun p hp h7 => by rw [crit_Kd, hR p hp h7, crit_of_u3 hU p hp h7]; ring)

theorem h1_of_u3 (hYA : OMA.P726HbA2.YA) (hU : OMA.P726HbV2.U3)
    (hR : ∀ p, p.Prime → 7 ≤ p → Rho p (Fb p) = 0) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P726HbA2.h1_of hYA (a2_of_u3 hYA hU hR) (OMA.P726HbV2.h2_of_u3 hU)

theorem rho_lin (p : ℕ) (G H : (ZMod p)[X]) : Rho p (C 4 * G - C 3 * H) = 4 * Rho p G - 3 * Rho p H := by
  have e : C 4 * (C 4 * G - C 3 * H) - X * derivative (C 4 * G - C 3 * H) =
      C 4 * (C 4 * G - X * derivative G) - C 3 * (C 4 * H - X * derivative H) := by
    simp only [derivative_sub, derivative_C_mul]; ring
  unfold Rho
  rw [e]
  unfold Crit
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
  ring

/-- Everything of R726H2R1 from YA and three statements over F_p about the two products Pbar, Mbar. -/
theorem h12_of_crits (hYA : OMA.P726HbA2.YA)
    (hC : ∀ p, p.Prime → 7 ≤ p → Crit p (Pbar p) = 0 ∧ Crit p (Mbar p) = 0)
    (hR : ∀ p, p.Prime → 7 ≤ p → 4 * Rho p (Pbar p) - 3 * Rho p (Mbar p) = 0) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 ∧ OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  have hU : OMA.P726HbV2.U3 := u3_of_crit hC
  have hR' : ∀ p, p.Prime → 7 ≤ p → Rho p (Fb p) = 0 := fun p hp h7 => by
    unfold Fb; rw [rho_lin]; exact hR p hp h7
  exact ⟨h1_of_u3 hYA hU hR', OMA.P726HbV2.h2_of_u3 hU⟩

end OMA.P726A2Top

end

-- ===== from P726A2Fp.lean =====
section

/-!
Worker 726k. A2 follows from YA alone (a2_of_ya): the F_p statement Crit p (Kd (Fb p)) = 0 is proved here from
leaf d of P726U3Fp (leafD_P, leafD_M); the leaf-c terms cancel. So H1 of R726H2R1 needs only YA and U3 (h1_of_ya_u3).
Also kept: Rho p (Fb p) = 0 from leaf c (the reason for A2 + 2 U = 0 mod p^2), and h12_of_leafC.
-/

open Polynomial Finset

namespace OMA.P726A2Top
open OMA.P726U3

theorem rho_sum (p : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X]) :
    Rho p (∑ i ∈ s, f i) = ∑ i ∈ s, Rho p (f i) := by
  unfold Rho
  rw [← crit_sum]
  congr 1
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem td_dvd {R : Type*} [CommRing R] (a : R) (G : R[X]) (h : (X - C a) ^ 3 ∣ G) :
    (X - C a) ^ 2 ∣ C 4 * G - X * derivative G := by
  obtain ⟨Q, hQ⟩ := h
  have e : G = (X - C a) * ((X - C a) * ((X - C a) * Q)) := by rw [hQ]; ring
  refine ⟨C 4 * (X - C a) * Q - 3 * X * Q - X * (X - C a) * derivative Q, ?_⟩
  rw [e]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C]
  ring

theorem coeff_td {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) :
    (C 4 * G - X * derivative G).coeff n = (4 - (n : R)) * G.coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem rho_low (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (F : (ZMod p)[X]) (hF : F.natDegree ≤ 3 * p) :
    Rho p F = 2 * F.coeff (2 * p + 2) := by
  unfold Rho
  have hd : (C 4 * F - X * derivative F).natDegree ≤ 3 * p := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_td, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hN), mul_zero]
  rw [crit_low p h7 _ hd, coeff_td, coeff_td]
  push_cast
  rw [ZMod.natCast_self]
  ring

section roots
variable (p : ℕ) [Fact p.Prime]

theorem rA (k s : ℕ) (hs : s < p) (h : p ≤ s + k) : X - C (s : ZMod p) ∣ Ap (ZMod p) k := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_Ap]
  apply Finset.prod_eq_zero (i := p - 1 - s) (mem_range.mpr (by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
  push_cast
  ring

theorem rD1 (l s : ℕ) (hs : s < p) (h : p ≤ s + l) : X - C (s : ZMod p) ∣ (Dp (ZMod p) l).comp (-1 - X) := by
  apply dvd_comp_of_root
  rw [eval_comp, eval_Dp]
  apply Finset.prod_eq_zero (i := p - 1 - s) (mem_range.mpr (by omega))
  simp only [eval_sub, eval_neg, eval_one, eval_X]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
  push_cast
  ring

theorem rA1 (l s : ℕ) (h : s < l) : X - C (s : ZMod p) ∣ (Ap (ZMod p) l).comp (-1 - X) := by
  apply dvd_comp_of_root
  rw [eval_comp, eval_Ap]
  apply Finset.prod_eq_zero (i := s) (mem_range.mpr h)
  simp only [eval_sub, eval_neg, eval_one, eval_X]
  ring

theorem rD2 (l s : ℕ) (hs : s < p) (h : p + 1 ≤ s + l) : X - C (s : ZMod p) ∣ (Dp (ZMod p) l).comp (-X) := by
  apply dvd_comp_of_root
  rw [eval_comp, eval_Dp]
  apply Finset.prod_eq_zero (i := p - s) (mem_range.mpr (by omega))
  simp only [eval_neg, eval_X]
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]
  ring

theorem rA2 (l s : ℕ) (h0 : 0 < s) (h : s ≤ l) : X - C (s : ZMod p) ∣ (Ap (ZMod p) l).comp (-X) := by
  apply dvd_comp_of_root
  rw [eval_comp, eval_Ap]
  apply Finset.prod_eq_zero (i := s - 1) (mem_range.mpr (by omega))
  simp only [eval_neg, eval_X]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

end roots

section blocks
variable {R : Type*} [CommRing R]

theorem Bc_dvd3 (w : R) (k : ℕ) (a : R) (h : X - C a ∣ Dp R k) (h2 : X - C a ∣ Ap R k) :
    (X - C a) ^ 3 ∣ Bc R w k := by
  unfold Bc
  rw [pow_succ]
  exact mul_dvd_mul (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h 2) _) h2

theorem Bc_dvd1 (w : R) (k : ℕ) (a : R) (h2 : X - C a ∣ Ap R k) : X - C a ∣ Bc R w k := by
  unfold Bc
  exact Dvd.dvd.mul_left h2 _

theorem Bc_comp_dvd3 (w : R) (l : ℕ) (q : R[X]) (a : R) (h : X - C a ∣ (Dp R l).comp q)
    (h2 : X - C a ∣ (Ap R l).comp q) : (X - C a) ^ 3 ∣ (Bc R w l).comp q := by
  unfold Bc
  rw [mul_comp, mul_comp, pow_comp, pow_succ]
  exact mul_dvd_mul (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h 2) _) h2

theorem Bc_comp_dvd1 (w : R) (l : ℕ) (q : R[X]) (a : R) (h2 : X - C a ∣ (Ap R l).comp q) :
    X - C a ∣ (Bc R w l).comp q := by
  unfold Bc
  rw [mul_comp]
  exact Dvd.dvd.mul_left h2 _

theorem d21 (x A B : R[X]) (h1 : x ^ 2 ∣ A) (h2 : x ∣ B) : x ^ 3 ∣ A * B := by
  rw [pow_succ]; exact mul_dvd_mul h1 h2

theorem d12 (x A B : R[X]) (h1 : x ∣ A) (h2 : x ^ 2 ∣ B) : x ^ 3 ∣ A * B := by
  rw [pow_succ']; exact mul_dvd_mul h1 h2

end blocks

theorem tz_P (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p ≤ k + l) (s : ℕ) (hs : s < p) :
    (X - C (s : ZMod p)) ^ 3 ∣ cP p k l := by
  unfold cP
  rcases Nat.lt_or_ge s k with hk | hk
  · rcases Nat.lt_or_ge s l with hl | hl
    · exact d21 _ _ _ (Bc_dvd _ _ _ _ (Dp_dvd _ _ _ hk)) (Bc_comp_dvd1 _ _ _ _ (rA1 p l s hl))
    · exact Dvd.dvd.mul_right (Bc_dvd3 _ _ _ (Dp_dvd _ _ _ hk) (rA p k s hs (by omega))) _
  · rcases Nat.lt_or_ge s l with hl | hl
    · exact Dvd.dvd.mul_left (Bc_comp_dvd3 _ _ _ _ (rD1 p l s hs (by omega)) (rA1 p l s hl)) _
    · exact d12 _ _ _ (Bc_dvd1 _ _ _ (rA p k s hs (by omega))) (Bc_comp_dvd _ _ _ _ _ (rD1 p l s hs (by omega)))

theorem tz_M (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p + 1 ≤ k + l) (s : ℕ) (h0 : 0 < s) (hs : s < p) :
    (X - C (s : ZMod p)) ^ 3 ∣ cM p k l := by
  unfold cM
  rcases Nat.lt_or_ge s k with hk | hk
  · rcases Nat.lt_or_ge l s with hl | hl
    · exact Dvd.dvd.mul_right (Bc_dvd3 _ _ _ (Dp_dvd _ _ _ hk) (rA p k s hs (by omega))) _
    · exact d21 _ _ _ (Bc_dvd _ _ _ _ (Dp_dvd _ _ _ hk)) (Bc_comp_dvd1 _ _ _ _ (rA2 p l s h0 hl))
  · rcases Nat.lt_or_ge l s with hl | hl
    · exact d12 _ _ _ (Bc_dvd1 _ _ _ (rA p k s hs (by omega))) (Bc_comp_dvd _ _ _ _ _ (rD2 p l s hs (by omega)))
    · exact Dvd.dvd.mul_left (Bc_comp_dvd3 _ _ _ _ (rD2 p l s hs (by omega)) (rA2 p l s h0 hl)) _

theorem rho_high_P (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p ≤ k + l) : Rho p (cP p k l) = 0 :=
  crit_of_dz p _ (fun s _ hs => td_dvd _ _ (tz_P p k l hkl s hs))

theorem rho_high_M (p : ℕ) [Fact p.Prime] (k l : ℕ) (hkl : p + 1 ≤ k + l) : Rho p (cM p k l) = 0 :=
  crit_of_dz p _ (fun s h0 hs => td_dvd _ _ (tz_M p k l hkl s h0 hs))

theorem rho_P_of (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p)
    (hc : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0) :
    Rho p (Pbar p) = 0 := by
  rw [Pbar_eq, rho_sum]
  have : ∀ k ∈ range p, Rho p (∑ l ∈ range p, cP p k l) =
      ∑ l ∈ range p, 2 * (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) := by
    intro k _
    rw [rho_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l < p
    · rw [if_pos hkl, rho_low p h7 _ ((natDeg_cP p k l).trans (by omega))]
    · rw [if_neg hkl, rho_high_P p k l (by omega), mul_zero]
  rw [Finset.sum_congr rfl this]
  simp only [← Finset.mul_sum]
  rw [hc, mul_zero]

theorem rho_M_of (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p)
    (hc : ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) :
    Rho p (Mbar p) = 0 := by
  rw [Mbar_eq, rho_sum]
  have : ∀ k ∈ range p, Rho p (∑ l ∈ range p, cM p k l) =
      ∑ l ∈ range p, 2 * (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) := by
    intro k _
    rw [rho_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l ≤ p
    · rw [if_pos hkl, rho_low p h7 _ ((natDeg_cM p k l).trans (by omega))]
    · rw [if_neg hkl, rho_high_M p k l (by omega), mul_zero]
  rw [Finset.sum_congr rfl this]
  simp only [← Finset.mul_sum]
  rw [hc, mul_zero]

theorem rc_P (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) : Rho p (Pbar p) - 2 * Crit p (Pbar p) = 0 := by
  rw [Pbar_eq, rho_sum, crit_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have : ∀ k ∈ range p, Rho p (∑ l ∈ range p, cP p k l) - 2 * Crit p (∑ l ∈ range p, cP p k l) =
      ∑ l ∈ range p, 2 * (if k + l < p then (cP p k l).coeff 4 else 0) := by
    intro k _
    rw [rho_sum, crit_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l < p
    · rw [if_pos hkl, rho_low p h7 _ ((natDeg_cP p k l).trans (by omega)),
        crit_low p h7 _ ((natDeg_cP p k l).trans (by omega))]
      ring
    · rw [if_neg hkl, rho_high_P p k l (by omega), high_P p k l (by omega)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [← Finset.mul_sum]
  rw [leafD_P p h7, mul_zero]

theorem rc_M (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) : Rho p (Mbar p) - 2 * Crit p (Mbar p) = 0 := by
  rw [Mbar_eq, rho_sum, crit_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have : ∀ k ∈ range p, Rho p (∑ l ∈ range p, cM p k l) - 2 * Crit p (∑ l ∈ range p, cM p k l) =
      ∑ l ∈ range p, 2 * (if k + l ≤ p then (cM p k l).coeff 4 else 0) := by
    intro k _
    rw [rho_sum, crit_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k + l ≤ p
    · rw [if_pos hkl, rho_low p h7 _ ((natDeg_cM p k l).trans (by omega)),
        crit_low p h7 _ ((natDeg_cM p k l).trans (by omega))]
      ring
    · rw [if_neg hkl, rho_high_M p k l (by omega), high_M p k l (by omega)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [← Finset.mul_sum]
  rw [leafD_M p h7, mul_zero]

/-- The F_p statement behind A2, with no open hypothesis: the leaf-c terms cancel and leaf d (proved in P726U3Fp) kills the rest. -/
theorem critKd_Fb (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) : Crit p (Kd (Fb p)) = 0 := by
  rw [crit_Kd]
  unfold Fb
  rw [rho_lin, crit_lin]
  linear_combination 4 * rc_P p h7 - 3 * rc_M p h7

/-- A2 from YA alone. -/
theorem a2_of_ya (hYA : OMA.P726HbA2.YA) : OMA.P726HbA2.A2 :=
  a2_of_crit hYA (fun p hp h7 => by
    have : Fact p.Prime := ⟨hp⟩
    exact critKd_Fb p h7)

/-- H1 of R726H2R1 from YA and U3 only. -/
theorem h1_of_ya_u3 (hYA : OMA.P726HbA2.YA) (hU : OMA.P726HbV2.U3) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P726HbA2.h1_of hYA (a2_of_ya hYA) (OMA.P726HbV2.h2_of_u3 hU)

/-- H1 and H2 of R726H2R1 from YA and U3 only. -/
theorem h12_of_ya_u3 (hYA : OMA.P726HbA2.YA) (hU : OMA.P726HbV2.U3) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 ∧ OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  ⟨h1_of_ya_u3 hYA hU, OMA.P726HbV2.h2_of_u3 hU⟩

/-- A2 from YA and the two leaf-c coefficient sums of P726U3Fp (the same two sums that give U3). -/
theorem a2_of_leafC (hYA : OMA.P726HbA2.YA)
    (hP : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0)
    (hM : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) :
    OMA.P726HbA2.A2 :=
  a2_of_u3 hYA (u3_of_leafC hP hM) (fun p hp h7 => by
    have : Fact p.Prime := ⟨hp⟩
    unfold Fb
    rw [rho_lin, rho_P_of p h7 (hP p hp h7), rho_M_of p h7 (hM p hp h7)]
    ring)

/-- H1 and H2 of R726H2R1 from YA and the two leaf-c coefficient sums. -/
theorem h12_of_leafC (hYA : OMA.P726HbA2.YA)
    (hP : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0)
    (hM : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ range p, ∑ l ∈ range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 ∧ OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  have hU : OMA.P726HbV2.U3 := u3_of_leafC hP hM
  exact ⟨OMA.P726HbA2.h1_of hYA (a2_of_leafC hYA hP hM) (OMA.P726HbV2.h2_of_u3 hU), OMA.P726HbV2.h2_of_u3 hU⟩

end OMA.P726A2Top

end

-- ===== from P726A2Fin.lean =====
section

/-!
Worker 726k. Final local assembly (not a step file): A2 with no hypothesis, and H1 of R726H2R1 from U3 only.
The two namespaces OMA.P726T2R and OMA.P726YA below are copied unchanged from P726YA.lean (which cannot be imported
next to P726Zeil.lean because it carries its own copy of namespace OMA.P726Zeil); here P726Zeil comes in through the import.
-/

namespace OMA.P726T2R

theorem fact_split (m k : ℕ) (h : m + 1 ≤ k) :
    k.factorial = m.factorial * (m + 1) * ∏ j ∈ Finset.Ico (m + 1) k, (j + 1) := by
  induction k, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.prod_empty, Nat.factorial_succ]; ring
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, Nat.factorial_succ, ih]; ring

theorem fact_split2 (k N : ℕ) (h : k ≤ N) :
    N.factorial = k.factorial * ∏ t ∈ Finset.Ico k N, (t + 1) := by
  induction N, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.prod_empty, mul_one]
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, Nat.factorial_succ, ih]; ring

theorem tri_sum2 {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, a k * ∑ j ∈ Finset.range (k + 1), a j =
      (∑ k ∈ Finset.range n, a k) ^ 2 + ∑ k ∈ Finset.range n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * ∑ j ∈ Finset.range (k + 1), a j), Finset.sum_range_succ a n,
      Finset.sum_range_succ (fun k => a k ^ 2) n]
    linear_combination ih

section
variable (p : ℕ) [Fact p.Prime]

theorem nz (j : ℕ) (h0 : 0 < j) (h1 : j < p) : (j : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd h0 h
  omega

theorem chs (k : ℕ) (hk : k < p) : (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.choose_succ_right_eq (p - 1) k
    have e2 : ((((p - 1).choose (k + 1) * (k + 1) : ℕ)) : ZMod p) = (((p - 1).choose k * (p - 1 - k) : ℕ) : ZMod p) := by
      rw [e]
    push_cast [Nat.cast_sub (show k ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega)] at e2
    rw [ih (by omega), ZMod.natCast_self] at e2
    have h := nz p (k + 1) (by omega) hk
    push_cast at h
    apply mul_right_cancel₀ h
    linear_combination e2

theorem prodm (m k : ℕ) (hmk : m + 1 ≤ k) (hk : k < p) :
    (-1 : ZMod p) ^ k * (∏ j ∈ Finset.Ico (m + 1) k, (((-1 : ZMod p) + j + 1) * ((-1 : ZMod p) - j))) *
      (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2 = (-1) ^ (m + 1) * ((m : ZMod p) + 1) * (k : ZMod p)⁻¹ := by
  induction k, hmk using Nat.le_induction with
  | base =>
    have h := nz p (m + 1) (by omega) hk
    push_cast at h
    simp only [Finset.Ico_self, Finset.prod_empty]
    push_cast
    linear_combination (-(-1 : ZMod p) ^ (m + 1)) * mul_inv_cancel₀ h
  | succ k hk0 ih =>
    rw [Finset.prod_Ico_succ_top hk0, Finset.prod_Ico_succ_top hk0]
    have hkk := mul_inv_cancel₀ (nz p k (by omega) (by omega))
    have hk1 := nz p (k + 1) (by omega) hk
    push_cast at hk1 ⊢
    have hkk1 := mul_inv_cancel₀ hk1
    have I := ih (by omega)
    linear_combination ((k : ZMod p) * ((k : ZMod p) + 1) * (((k : ZMod p) + 1)⁻¹) ^ 2) * I +
      (-1) ^ (m + 1) * ((m : ZMod p) + 1) * ((k : ZMod p) + 1) * (((k : ZMod p) + 1)⁻¹) ^ 2 * hkk +
      (-1) ^ (m + 1) * ((m : ZMod p) + 1) * ((k : ZMod p) + 1)⁻¹ * hkk1

theorem altsum (h7 : 7 ≤ p) : ∑ m ∈ Finset.range (p - 1), (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ho2 : Odd (p - 2) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r - 1, by omega⟩
  have hr := Finset.sum_range_reflect (fun m => (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2) (p - 1)
  have hflip : ∀ j ∈ Finset.range (p - 1), (-1 : ZMod p) ^ (p - 1 - 1 - j) * ((((p - 1 - 1 - j : ℕ) : ZMod p) + 1)⁻¹) ^ 2 =
      -((-1 : ZMod p) ^ j * (((j : ZMod p) + 1)⁻¹) ^ 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : (((p - 1 - 1 - j : ℕ) : ZMod p) + 1) = -((j : ZMod p) + 1) := by
      rw [show p - 1 - 1 - j = p - (j + 2) by omega, Nat.cast_sub (by omega), ZMod.natCast_self]
      push_cast; ring
    have e2 : (-1 : ZMod p) ^ (p - 1 - 1 - j) * (-1) ^ j = -1 := by
      rw [← pow_add, show p - 1 - 1 - j + j = p - 2 by omega, ho2.neg_one_pow]
    have e3 : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e1, inv_neg, neg_sq]
    linear_combination ((((j : ZMod p) + 1)⁻¹) ^ 2 * (-1) ^ j) * e2 - ((-1 : ZMod p) ^ (p - 1 - 1 - j) * (((j : ZMod p) + 1)⁻¹) ^ 2) * e3
  rw [Finset.sum_congr rfl hflip, Finset.sum_neg_distrib] at hr
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := nz p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have : (2 : ZMod p) * ∑ m ∈ Finset.range (p - 1), (-1 : ZMod p) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
    linear_combination -hr
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact h


theorem scaleD (N i : ℕ) (hi : i ≤ N) (hN : N < p) :
    ((N.factorial : ℕ) : ZMod p) ^ 2 * (∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (i + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2) = (((∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ Finset.range k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ Finset.Ico k N, ((t : ℤ) + 1)) ^ 2 : ℤ)) : ZMod p) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  have f1 : ((N.factorial : ℕ) : ZMod p) = ((m.factorial : ℕ) : ZMod p) * ((m : ZMod p) + 1) *
      (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)) * ∏ t ∈ Finset.Ico k N, ((t : ZMod p) + 1) := by
    rw [fact_split2 k N (by omega), fact_split m k (by omega)]
    push_cast; ring
  have u1 : ((m : ZMod p) + 1) * ((m : ZMod p) + 1)⁻¹ = 1 := by
    have := nz p (m + 1) (by omega) (by omega)
    push_cast at this
    exact mul_inv_cancel₀ this
  have u2 : (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1))⁻¹ = 1 := by
    refine mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 (fun j hj => ?_))
    rw [Finset.mem_Ico] at hj
    have := nz p (j + 1) (by omega) (by omega)
    push_cast at this
    exact this
  rw [f1, Finset.prod_inv_distrib]
  linear_combination (-1 : ZMod p) ^ (i + m) * ((m.factorial : ℕ) : ZMod p) ^ 2 *
      (∏ j ∈ Finset.Ico (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) *
      (∏ t ∈ Finset.Ico k N, ((t : ZMod p) + 1)) ^ 2 *
      ((((m : ZMod p) + 1) * ((m : ZMod p) + 1)⁻¹ + 1) *
        ((∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1))⁻¹) ^ 2 * u1 +
        ((∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1))⁻¹ + 1) * u2)

theorem dz (n : ℕ) (hn : n + 2 ≤ p - 1) (Dz bz : ℕ → ZMod p) (Ei Bi : ℕ → ℤ)
    (hb : ∀ t, bz t = ((Bi t : ℤ) : ZMod p))
    (hs : ∀ i, i ≤ n + 2 → ((((n + 2).factorial : ℕ) : ZMod p)) ^ 2 * Dz i = ((Ei i : ℤ) : ZMod p))
    (hE : ((n : ℤ) + 2) ^ 2 * Ei (n + 2) - (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * Ei (n + 1) - ((n : ℤ) + 1) ^ 2 * Ei n =
      2 * (-1) ^ n * (((n + 2).factorial : ℕ) : ℤ) ^ 2 * (Bi (n + 2) - Bi n)) :
    ((n : ZMod p) + 2) ^ 2 * Dz (n + 2) - (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * Dz (n + 1) - ((n : ZMod p) + 1) ^ 2 * Dz n =
        2 * (-1) ^ n * (bz (n + 2) - bz n) := by
  have hu : ((((n + 2).factorial : ℕ) : ZMod p)) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    omega
  apply mul_left_cancel₀ hu
  have e := congrArg (Int.cast : ℤ → ZMod p) hE
  push_cast at e
  rw [hb, hb]
  linear_combination e + ((n : ZMod p) + 2) ^ 2 * hs (n + 2) le_rfl -
    (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * hs (n + 1) (by omega) -
    ((n : ZMod p) + 1) ^ 2 * hs n (by omega)

theorem Dpm1 (h7 : 7 ≤ p) (D : ℕ → ZMod p) (hD : ∀ n, D n = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
    (hS : ∑ m ∈ Finset.range (p - 1), ((m : ZMod p) + 1)⁻¹ = 0)
    (hS2 : ∑ m ∈ Finset.range (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0) : D (p - 1) = 0 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hev : Even (p - 1) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hN : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have term : ∀ k ∈ Finset.range (p - 1 + 1), (((p - 1).choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (p - 1 + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, ((((p - 1 : ℕ) : ZMod p) + j + 1) * (((p - 1 : ℕ) : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2 =
      ∑ m ∈ Finset.range k, -(((m : ZMod p) + 1)⁻¹ * (k : ZMod p)⁻¹) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [chs p k (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_range] at hm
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
  rw [hD, Finset.sum_congr rfl term, Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero]
  have T := tri_sum2 (fun j => ((j : ZMod p) + 1)⁻¹) (p - 1)
  simp only at T
  rw [hS, hS2] at T
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := nz p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have T2 : ∑ k ∈ Finset.range (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ZMod p) + 1)⁻¹ = 0 := by
    have : (2 : ZMod p) * ∑ k ∈ Finset.range (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ZMod p) + 1)⁻¹ = 0 := by
      rw [T]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  have E : ∑ k ∈ Finset.range (p - 1), ∑ m ∈ Finset.range (k + 1), -(((m : ZMod p) + 1)⁻¹ * (((k + 1 : ℕ) : ZMod p))⁻¹) =
      -(∑ k ∈ Finset.range (p - 1), ((k : ZMod p) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ZMod p) + 1)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    push_cast; ring
  rw [E, T2, neg_zero]

theorem a_impD (h7 : 7 ≤ p) (b D : ℕ → ZMod p) (_hb0 : b 0 = 1) (hb1 : b 1 = 3)
    (hbr : ∀ n : ℕ, ((n : ZMod p) + 2) ^ 2 * b (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * b (n + 1) + ((n : ZMod p) + 1) ^ 2 * b n)
    (hD : ∀ n, D n = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
    (hDr : ∀ n : ℕ, n + 2 ≤ p - 1 →
      ((n : ZMod p) + 2) ^ 2 * D (n + 2) - (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * D (n + 1) - ((n : ZMod p) + 1) ^ 2 * D n =
        2 * (-1) ^ n * (b (n + 2) - b n))
    (hS : ∑ m ∈ Finset.range (p - 1), ((m : ZMod p) + 1)⁻¹ = 0)
    (hS2 : ∑ m ∈ Finset.range (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0)
    (Y : ℕ → ZMod p) (hY0 : Y 0 = 0) (hY1 : Y 1 = 1)
    (hYr : ∀ n : ℕ, n + 2 ≤ p - 1 → ((n : ZMod p) + 2) ^ 2 * Y (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * Y (n + 1) + ((n : ZMod p) + 1) ^ 2 * Y n) :
    Y (p - 1) = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ZMod p, ∀ n, A n = ∑ m ∈ Finset.range n, (-1) ^ m * (((m : ZMod p) + 1)⁻¹) ^ 2 := ⟨_, fun n => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p, ∀ n, F n = 2 * b n * A n + D n := ⟨_, fun n => rfl⟩
  have F0 : F 0 = 0 := by rw [hF, hA, hD]; simp
  have F1 : F 1 = 5 := by
    rw [hF, hA, hD, hb1]
    simp [Finset.sum_range_succ]
    norm_num
  have Frec : ∀ n, n + 2 ≤ p - 1 → ((n : ZMod p) + 2) ^ 2 * F (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * F (n + 1) + ((n : ZMod p) + 1) ^ 2 * F n := by
    intro n hn
    have a2 : A (n + 2) = A (n + 1) + (-1) ^ (n + 1) * (((n : ZMod p) + 2)⁻¹) ^ 2 := by
      rw [hA, hA, Finset.sum_range_succ]; push_cast; ring_nf
    have a1 : A (n + 1) = A n + (-1) ^ n * (((n : ZMod p) + 1)⁻¹) ^ 2 := by
      rw [hA, hA, Finset.sum_range_succ]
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
    (h : ZMod.castHom hd (ZMod p) z = 0) : (p : ZMod (p ^ 3)) ^ 2 * z = 0 := by
  rw [← ZMod.natCast_zmod_val z] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hm]
  push_cast
  rw [show (p : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) = (p : ZMod (p ^ 3)) ^ 3 * m by ring,
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.pcube p, zero_mul]

theorem cast_inv (p : ℕ) [Fact p.Prime] (hd : p ∣ p ^ 3) (k : ℕ)
    (hu : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1) :
    ZMod.castHom hd (ZMod p) ((k : ZMod (p ^ 3))⁻¹) = (k : ZMod p)⁻¹ := by
  have := congrArg (ZMod.castHom hd (ZMod p)) hu
  rw [map_mul, map_one, map_natCast] at this
  exact eq_inv_of_mul_eq_one_right this

end OMA.P726T2R

namespace OMA.P726YA

open OMA.P726T2R

theorem ya : ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1) = 0 := by
  intro p hp h7
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hbb : ∀ t, ((∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ) : ZMod (p ^ 3)) = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hb0 : Classical.choose OMA.SisterS2Lemmas.bq_ex p 0 = 1 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  have hb1' : Classical.choose OMA.SisterS2Lemmas.bq_ex p 1 = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    norm_num
  set φ : ZMod (p ^ 3) →+* ZMod p := ZMod.castHom hd (ZMod p) with hφ
  have hu : ∀ k, 0 < k → k < p → (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := fun k h0 h1 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hdv => by have := Nat.le_of_dvd h0 hdv; omega)
  have hci : ∀ k ∈ Finset.Ico 1 p, ZMod.castHom hd (ZMod p) (((k : ℕ) : ZMod (p ^ 3))⁻¹) = ((k : ℕ) : ZMod p)⁻¹ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact cast_inv p hd k (hu k (by omega) hk.2)
  have hS : ∑ m ∈ Finset.range (p - 1), ((m : ZMod p) + 1)⁻¹ = 0 := by
    have w := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.w1 p hp h7
    have w' : (p : ZMod (p ^ 3)) ^ (3 - 1) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, sq, mul_assoc, w, mul_zero]
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w'
    rw [map_sum, Finset.sum_congr rfl hci, Finset.sum_Ico_eq_sum_range] at z
    rw [← z]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    push_cast; ring_nf
  have hS2 : ∑ m ∈ Finset.range (p - 1), (((m : ZMod p) + 1)⁻¹) ^ 2 = 0 := by
    have w := OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.w2 p hp h7
    have z := OMA.SisterS12b.unkill p 3 hp (by norm_num) hd _ w
    rw [map_sum] at z
    rw [Finset.sum_congr rfl (fun k hk => by rw [map_pow, hci k hk])] at z
    rw [Finset.sum_Ico_eq_sum_range] at z
    rw [← z]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    push_cast; ring_nf
  have hbφ : ∀ t, φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p t) = (((∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ) : ℤ)) : ZMod p) := by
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
    refine a_impD p h7 (fun n => φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p n)) (fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (n + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((n : ZMod p) + j + 1) * ((n : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2)
      (by simp only [hb0, map_one]) (by simp only [hb1', map_ofNat]) hbrF (fun n => rfl) ?_ hS hS2
      (fun n => φ (Classical.choose OMA.SisterS2Lemmas.Y_ex p n)) (by simp [OMA.SisterS2Lemmas.Y_z]) (by simp [OMA.SisterS2Lemmas.Y_o]) hYrF
    intro n hn
    have hE := OMA.P726Zeil.h2int n
    dsimp only at hE
    exact dz p n hn (fun i => ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ZMod p) * ∑ m ∈ Finset.range k, (-1) ^ (i + m) * (((m : ZMod p) + 1)⁻¹) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((i : ZMod p) + j + 1) * ((i : ZMod p) - j))) * (∏ j ∈ Finset.Ico (m + 1) k, ((j : ZMod p) + 1)⁻¹) ^ 2) (fun t => φ (Classical.choose OMA.SisterS2Lemmas.bq_ex p t))
      (fun i => ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℤ) * ∑ m ∈ Finset.range k, (-1) ^ (i + m) * ((m.factorial : ℕ) : ℤ) ^ 2 * (∏ j ∈ Finset.Ico (m + 1) k, (((i : ℤ) + j + 1) * ((i : ℤ) - j))) * (∏ t ∈ Finset.Ico k (n + 2), ((t : ℤ) + 1)) ^ 2) (fun t => ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℤ) ^ 2 * (((t + k).choose k : ℕ) : ℤ)) hbφ
      (fun i hi => scaleD p (n + 2) i hi (by omega)) hE
  exact OMA.P726T2R.kill_up p hd _ hY

end OMA.P726YA

namespace OMA.P726A2Top
open OMA.P726U3

/-- A2 with no hypothesis. -/
theorem a2 : OMA.P726HbA2.A2 := a2_of_ya OMA.P726YA.ya

/-- H1 of R726H2R1 from U3 only. -/
theorem h1_of_u3_only (hU : OMA.P726HbV2.U3) : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  h1_of_ya_u3 OMA.P726YA.ya hU

/-- H1 and H2 of R726H2R1 from U3 only. -/
theorem h12_of_u3_only (hU : OMA.P726HbV2.U3) : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 ∧ OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  h12_of_ya_u3 OMA.P726YA.ya hU

/-- H1 and H2 of R726H2R1 from the two leaf-c coefficient sums of P726U3Fp. -/
theorem h12_of_leafC_only
    (hP : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range p, (if k + l < p then (cP p k l).coeff (2 * p + 2) else 0) = 0)
    (hM : ∀ p, p.Prime → 7 ≤ p →
      ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range p, (if k + l ≤ p then (cM p k l).coeff (2 * p + 2) else 0) = 0) :
    OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 ∧ OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  h12_of_u3_only (u3_of_leafC hP hM)

end OMA.P726A2Top

end

theorem OMA.solution : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1.main (OMA.P726A2Top.h12_of_u3_only OMA.P726LCM.u3).1
    (OMA.P726A2Top.h12_of_u3_only OMA.P726LCM.u3).2

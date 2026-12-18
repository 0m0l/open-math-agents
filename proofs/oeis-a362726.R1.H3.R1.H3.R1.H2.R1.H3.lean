import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Step H3 of the reduction oeis-a362726.R1.H3.R1.H3.R1.H2.R1, as one self-contained file.
It carries the reduction oeis-a362726.R1.H3.R1.H3.R1.H2.R1.H3.R1 (H1, H2 and H3 imply this step, lemma main) and
proofs of all three of its hypotheses. Assembled from the local files R726H3R1, P726H3R1H1, P726H3R1H2, P726D
(work/Proofs/SisterLevels), each pasted with only its import lines (and its own final solution line) removed,
inside its own anonymous section.
-/

-- ===== from R726H3R1.lean =====
section

namespace OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1
open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    ∀ n : ℕ, 0 < n →
      2 * (((A208675 (p * n) : ℤ) : ZMod (p ^ 5)) - ((A208675 n : ℤ) : ZMod (p ^ 5))) =
        (p : ZMod (p ^ 5)) ^ 3 * (-ν * (∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - 1).choose k * (n + k - 1).choose k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (n : ZMod (p ^ 5)) * (3 * (n : ZMod (p ^ 5)) - k))) -
          2 * ν * (n : ZMod (p ^ 5)) ^ 2 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5))) +
          2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) *
            (n : ZMod (p ^ 5)) ^ 3 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5))))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    (p : ZMod (p ^ 5)) ^ 3 * (2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) - 3 * ν) = 0

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let u : ℕ → ZMod (p ^ 3) := fun s => i s * c s
    let v : ℕ → ZMod (p ^ 3) := fun s => i s * (h g1 s - i s * c s)
    let S : (ℕ → ZMod (p ^ 3)) → (ℕ → ZMod (p ^ 3)) → ZMod (p ^ 3) := fun f g => ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t)
    (p : ZMod (p ^ 3)) * (∑ t ∈ Finset.range p, b t * b (p - 1 - t) - p + 10 * S (fun s => q s ^ 2 * b (s - 1)) u -
      5 * p * (S (fun s => q s ^ 2 * b (s - 1)) v + S (fun s => q s * (2 * b (s - 1) + q s * g1 (s - 1))) u)) = 0

theorem two_inv (p E : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (2 : ZMod (p ^ E)) * 2⁻¹ = 1 := by
  have hc : Nat.Coprime 2 (p ^ E) :=
    Nat.Coprime.pow_right E ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  have := ZMod.coe_mul_inv_eq_one 2 hc
  exact_mod_cast this

theorem nu5 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ ν : ZMod (p ^ 5), ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν := by
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 5)) (ZMod (p ^ 1)) ((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) = 0 := by
    rw [OMA.SisterKappa.h2_map p hp 5 1 (by norm_num)]
    exact OMA.SisterKappa.h2_zero_gen p hp h5 (p ^ 1) (pow_one p)
  obtain ⟨ν, hν⟩ := OMA.SisterSeed.ker_mul p 5 1 hp (by norm_num) _ h0
  exact ⟨ν, by rw [← OMA.SisterKappa.hinvsq_def (p ^ 5) p, hν, pow_one]⟩

theorem down3 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (hx : (p : ZMod (p ^ 5)) ^ 3 * x = 0) :
    (p : ZMod (p ^ 3)) * ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := hx
  have hv : x.val = p ^ 2 * z := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
    rw [hz]; ring
  exact ⟨z, by rw [hv]; ring⟩

theorem kill53 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (hx : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = 0) :
    (p : ZMod (p ^ 5)) ^ 2 * x = 0 := by
  obtain ⟨y, hy⟩ := OMA.SisterSeed.ker_mul p 5 3 hp (by norm_num) x hx
  rw [hy]
  have h5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
  linear_combination y * h5

theorem lift_p2 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (z : ZMod (p ^ 3))
    (hx : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = (p : ZMod (p ^ 3)) ^ 2 * z) : (p : ZMod (p ^ 5)) ^ 3 * x = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) (x - (p : ZMod (p ^ 5)) ^ 2 * ((z.val : ℕ) : ZMod (p ^ 5))) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val, hx, sub_self]
  obtain ⟨y, hy⟩ := OMA.SisterSeed.ker_mul p 5 3 hp (by norm_num) _ h0
  have h5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
  linear_combination (p : ZMod (p ^ 5)) ^ 3 * hy + (((z.val : ℕ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * y) * h5

theorem blift (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (m t : ℕ) (ht : t < p) :
    (p : ZMod (p ^ 5)) ^ 3 * ((((Classical.choose OMA.SisterRank1.bb_ex) (p * m + t) : ℤ) : ZMod (p ^ 5)) - (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) *
      ((((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) * ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)))) = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply lift_p2 p hp _ ((m : ZMod (p ^ 3)) ^ 2 * ((Classical.choose OMA.SisterS2Lemmas.bq_ex) p m * (Classical.choose OMA.SisterS2Lemmas.G2_ex) p t +
    (Classical.choose OMA.SisterS2Lemmas.bq_ex) p (m - 1) * (Classical.choose OMA.SisterS2Lemmas.Y_ex) p t))
  have hb := OMA.SisterS2Lemmas.b_law3 p m t hp (by omega) ht
  simp only [OMA.SisterS2Lemmas.bq_def] at hb ⊢
  simp only [map_sub, map_mul, map_add, map_intCast, map_natCast, ZMod.natCast_zmod_val]
  linear_combination hb

theorem law5 (hH1 : H1) (hH2 : H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν) (n : ℕ) :
    2 * (((A208675 (p * (n + 1)) : ℤ) : ZMod (p ^ 5)) - ((A208675 (n + 1) : ℤ) : ZMod (p ^ 5))) =
      (p : ZMod (p ^ 5)) ^ 3 * (ν * ((n + 1 : ℕ) : ZMod (p ^ 5)) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 5))) := by
  have h1 := hH1 p hp h7 ν hν (n + 1) (Nat.succ_pos n)
  have h2 := hH2 p hp h7 ν hν
  have hw := OMA.SisterH3d.wz3 (p ^ 5) n
  simp only [OMA.SisterKappa.XA_def, OMA.SisterKappa.ee_def, OMA.SisterKappa.tt_def, OMA.SisterKappa.kap_def] at hw
  rw [h1]
  linear_combination ((p : ZMod (p ^ 5)) ^ 3 * ν) * hw +
    (((n + 1 : ℕ) : ZMod (p ^ 5)) ^ 3 * ∑ j ∈ Finset.range (n + 1), (((n + 1 - 1).choose j ^ 2 * (n + 1 + j).choose j : ℕ) : ZMod (p ^ 5))) * h2

theorem kap_step (hH1 : H1) (hH2 : H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν) (n : ℕ) (K : ℤ)
    (hK : (A208675 (p * (n + 1)) : ℤ) - A208675 (n + 1) = (p : ℤ) ^ 3 * K) :
    (p : ZMod (p ^ 3)) * (2 * (K : ZMod (p ^ 3)) - ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) ν * ((n + 1 : ℕ) : ZMod (p ^ 3)) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 3))) = 0 := by
  have hl := law5 hH1 hH2 p hp h7 ν hν n
  rw [← Int.cast_sub, hK] at hl
  push_cast at hl
  have h3 : (p : ZMod (p ^ 5)) ^ 3 * (2 * (K : ZMod (p ^ 5)) - ν * ((n : ZMod (p ^ 5)) + 1) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 5))) = 0 := by
    linear_combination hl
  have := down3 p hp _ h3
  simp only [map_mul, map_sub, map_intCast, map_natCast, map_pow, map_ofNat, map_add, map_one] at this
  push_cast
  exact this

theorem alg3 {R : Type*} [CommRing R] (P ν e0 H : R) (N M : ℕ) (q b g1 u v i κ μ : ℕ → R)
    (hκ : ∀ t, t < N → P * (2 * κ (t + 1) - ν * q (t + 1) ^ 3 * b (t + 1 - 1)) = 0)
    (hμ : ∀ t, t < N → P ^ 2 * (2 * μ (t + 1) - ν * q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1))) = 0)
    (hi : ∀ t, t < N → q (t + 1) * i (t + 1) = 1)
    (hH : H = P * ν)
    (hD : P * (e0 - P + 10 * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t) -
      5 * P * (∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t) +
        ∑ t ∈ Finset.range N, q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1)) * u (M - t))) = 0) :
    H * (e0 - P) + 20 * P * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * u (M - t) -
      10 * P ^ 2 * (∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * v (M - t) + ∑ t ∈ Finset.range N, μ (t + 1) * u (M - t)) = 0 := by
  have e1 : 20 * P * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * u (M - t) =
      ν * (10 * P * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := hκ t (Finset.mem_range.mp ht)
    have h2 := hi t (Finset.mem_range.mp ht)
    linear_combination (10 * i (t + 1) * u (M - t)) * h1 + (10 * P * ν * q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t)) * h2
  have e2 : 10 * P ^ 2 * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * v (M - t) =
      ν * (5 * P ^ 2 * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := hκ t (Finset.mem_range.mp ht)
    have h2 := hi t (Finset.mem_range.mp ht)
    linear_combination (5 * P * i (t + 1) * v (M - t)) * h1 + (5 * P ^ 2 * ν * q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t)) * h2
  have e3 : 10 * P ^ 2 * ∑ t ∈ Finset.range N, μ (t + 1) * u (M - t) =
      ν * (5 * P ^ 2 * ∑ t ∈ Finset.range N, q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1)) * u (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h3 := hμ t (Finset.mem_range.mp ht)
    linear_combination (5 * u (M - t)) * h3
  linear_combination (e0 - P) * hH + e1 - e2 - e3 + ν * hD

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro hH1 hH2 hH3
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H3
  intro p hp h7 q B b g1 g2 hg1z hg1o _ _ hg1 _ i c h u v w S
  have h5 : 5 ≤ p := by omega
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ν, hν⟩ := nu5 p hp h5
  obtain ⟨ν3, hν3⟩ : ∃ x : ZMod (p ^ 3), ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) ν = x := ⟨_, rfl⟩
  have hB : ∀ n, B n = (Classical.choose OMA.SisterRank1.bb_ex) n := fun n => (OMA.SisterRank1.bb_def n).symm
  have hbb : ∀ t, b t = (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) := fun t => by
    rw [OMA.SisterRank1.bb_def]
  have hbb' : ∀ t, b (t + 1 - 1) = (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) := fun t => by
    rw [Nat.add_sub_cancel]; exact hbb t
  have hG : ∀ n, g1 n = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) n := by
    have key : ∀ n, g1 n = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) n ∧ g1 (n + 1) = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg1z, OMA.SisterS2Lemmas.G1_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg1o, OMA.SisterS2Lemmas.G1_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg1 n, OMA.SisterS2Lemmas.G1_ss, ← ih.1, ← ih.2]
        simp only [OMA.SisterS2Lemmas.bq_def, hbb, q]
    exact fun n => (key n).1
  have cl1 : ∀ n : ℕ, (((A208675 (p * (n + 1)) : ℤ) - A208675 (n + 1) : ℤ) : ZMod (p ^ 3)) = 0 := by
    intro n
    have hm := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))) (law5 hH1 hH2 p hp h7 ν hν n)
    simp only [map_mul, map_sub, map_intCast, map_natCast, map_pow, map_ofNat] at hm
    have h3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
    rw [h3, zero_mul] at hm
    rw [Int.cast_sub]
    linear_combination (2 : ZMod (p ^ 3))⁻¹ * hm -
      (((A208675 (p * (n + 1)) : ℤ) : ZMod (p ^ 3)) - ((A208675 (n + 1) : ℤ) : ZMod (p ^ 3))) * two_inv p 3 hp h7
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℤ, ∀ k, ¬ p ∣ k → (A208675 (p * k) : ℤ) - A208675 k = (p : ℤ) ^ 3 * κ k := by
    refine ⟨fun k => ((A208675 (p * k) : ℤ) - A208675 k) / (p : ℤ) ^ 3, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp (cl1 n)
    push_cast at hd
    exact (Int.mul_ediv_cancel' hd).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℤ, ∀ s, μ s = ((ν3 * 2⁻¹ * (s : ZMod (p ^ 3)) *
      (2 * (((Classical.choose OMA.SisterRank1.bb_ex) (s - 1) : ℤ) : ZMod (p ^ 3)) + (s : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (s - 1))).val : ℤ) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨κ, μ, hκ, ?_, ?_⟩
  · intro s hs1 hsp m
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have L1 := law5 hH1 hH2 p hp h7 ν hν (p * m + t)
    have L2 := law5 hH1 hH2 p hp h7 ν hν t
    have BL := blift p hp h7 m t (by omega)
    have MU : (p : ZMod (p ^ 5)) ^ 2 * (2 * ((μ (t + 1) : ℤ) : ZMod (p ^ 5)) - ν * ((t + 1 : ℕ) : ZMod (p ^ 5)) *
        (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) + ((t + 1 : ℕ) : ZMod (p ^ 5)) * ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)))) = 0 := by
      apply kill53 p hp
      simp only [map_sub, map_mul, map_add, map_ofNat, map_intCast, map_natCast, ZMod.natCast_zmod_val, hν3]
      rw [hμ (t + 1)]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Nat.add_sub_cancel]
      linear_combination (ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) * (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) +
        ((t + 1 : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) t)) * two_inv p 3 hp h7
    have Z5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
    have h2u := two_inv p 5 hp h7
    rw [hB m, show (p : ℤ) ^ 5 = ((p ^ 5 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show p * m + (t + 1) = p * m + t + 1 from rfl]
    generalize ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)) = Γ at BL MU
    push_cast at L1 L2 BL MU ⊢
    apply (isUnit_iff_exists_inv.mpr ⟨_, h2u⟩ : IsUnit (2 : ZMod (p ^ 5))).mul_left_cancel
    rw [mul_zero]
    linear_combination ((t : ZMod (p ^ 5)) + 1) * L1 -
      ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * L2 +
      ((t : ZMod (p ^ 5)) + 1) * ν * ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) ^ 3 * BL -
      (p : ZMod (p ^ 5)) ^ 2 * (m : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1) *
        ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * MU +
      (ν * ((t : ZMod (p ^ 5)) + 1) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * (m : ZMod (p ^ 5)) ^ 2 +
        (m : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1) *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * ν * Γ *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) ^ 2 + 2 * (m : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1))) * Z5
  · have hF : (Finset.range p).filter (fun l => ¬ p ∣ l) = Finset.Ico 1 p := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.pos_of_ne_zero (by rintro rfl; exact h2 (dvd_zero p)), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Nat.not_dvd_of_pos_of_lt h1 h2⟩
    have hH : ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 = (p : ZMod (p ^ 3)) * ν3 := by
      rw [← hF, ← hν3]
      have hm := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))) hν
      rw [map_sum, map_mul, map_natCast] at hm
      rw [← hm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [map_pow, OMA.SisterSeed.cast_inv p 5 3 l hp (by norm_num) (Finset.mem_filter.mp hl).2]
    have hκ3 : ∀ t, t < p - 1 → (p : ZMod (p ^ 3)) * (2 * ((κ (t + 1) : ℤ) : ZMod (p ^ 3)) -
        ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) ^ 3 * b (t + 1 - 1)) = 0 := by
      intro t ht
      rw [hbb' t, ← hν3]
      exact kap_step hH1 hH2 p hp h7 ν hν t (κ (t + 1))
        (hκ (t + 1) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) (by omega)))
    have hμ3 : ∀ t, t < p - 1 → (p : ZMod (p ^ 3)) ^ 2 * (2 * ((μ (t + 1) : ℤ) : ZMod (p ^ 3)) -
        ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) * (2 * b (t + 1 - 1) + ((t + 1 : ℕ) : ZMod (p ^ 3)) * g1 (t + 1 - 1))) = 0 := by
      intro t _
      rw [hbb' t, hμ (t + 1), Nat.add_sub_cancel, hG]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      linear_combination ((p : ZMod (p ^ 3)) ^ 2 * ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) *
        (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) + ((t + 1 : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) t)) * two_inv p 3 hp h7
    have hi3 : ∀ t, t < p - 1 → ((t + 1 : ℕ) : ZMod (p ^ 3)) * ((t + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 := fun t ht =>
      OMA.SisterS2Lemmas.unit_inv p (t + 1) hp (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) (by omega))
    have hD := hH3 p hp h7 g1 hg1z hg1o hg1
    exact alg3 (p : ZMod (p ^ 3)) ν3 _ _ (p - 1) (p - 1) (fun s => ((s : ℕ) : ZMod (p ^ 3))) b g1 u v
      (fun s => ((s : ℕ) : ZMod (p ^ 3))⁻¹) (fun s => ((κ s : ℤ) : ZMod (p ^ 3))) (fun s => ((μ s : ℤ) : ZMod (p ^ 3)))
      hκ3 hμ3 hi3 hH hD

end OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1

end

-- ===== from P726H3R1H1.lean =====
section

namespace OMA.P726H1

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa OMA.S_oeis_a362726


theorem prod_add_cube {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 3 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    2 * ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) *
      (2 + 2 * t * ∑ i ∈ s, b i + t ^ 2 * ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2)) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert j s hj ih =>
    intro hab
    have ih' := ih (fun i hi => hab i (mem_insert_of_mem hi))
    have hj1 := hab j (mem_insert_self j s)
    rw [prod_insert hj, prod_insert hj, sum_insert hj, sum_insert hj]
    linear_combination (a j + t) * ih' -
      t * (∏ i ∈ s, a i) * (2 + 2 * t * ∑ i ∈ s, b i) * hj1 +
      (∏ i ∈ s, a i) * ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2) * ht

theorem inv_add_nil3 {n : ℕ} (u e : ZMod n) (hu : u * u⁻¹ = 1) (he : e ^ 3 = 0) :
    (u + e)⁻¹ = u⁻¹ - e * u⁻¹ ^ 2 + e ^ 2 * u⁻¹ ^ 3 := by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination (1 - e * u⁻¹ + e ^ 2 * u⁻¹ ^ 2) * hu + u⁻¹ ^ 3 * he

theorem two_unit (p E : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : IsUnit (2 : ZMod (p ^ E)) := by
  have hc : Nat.Coprime 2 (p ^ E) :=
    Nat.Coprime.pow_right E ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  have := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr hc
  simpa using this

theorem reflect_sum {M : Type*} [AddCommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∑ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∑ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have h := reflect_gen (M := Multiplicative M) p Y hpY (fun i => Multiplicative.ofAdd (f i))
  have := congrArg Multiplicative.toAdd h
  simpa only [toAdd_prod, toAdd_ofAdd] using this

/-- sum_(i < pk, p not| i) 1/i^3 = 0 mod p^2, p >= 7. -/
theorem s3_zero (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) :
    ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 = 0 := by
  set S := (range (p * k)).filter (fun l => ¬ p ∣ l) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hz2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have hrefl := reflect_sum p (p * k) hY (fun i => (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3)
  rw [← hS] at hrefl
  have hterm : ∀ i ∈ S, (((p * k - i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 =
      -(((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 - 3 * (k : ZMod (p ^ 2)) *
        ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 4) := by
    intro i hi
    have hi1 := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 2 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hi1.le, show ((p * k : ℕ) : ZMod (p ^ 2)) - i = -(i : ZMod (p ^ 2)) + p * k by
        push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz2, zero_mul]), inv_neg' _ hu0]
    linear_combination (-3 * (k : ZMod (p ^ 2)) ^ 2 * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 5 -
      (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 3 * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 6) * hz2
  have hp4 := p_kills p 2 k 4 hp (by norm_num) (by norm_num) (by omega)
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hS] at hp4
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, hp4] at hrefl
  apply (two_unit p 2 hp (by omega)).mul_right_eq_zero.mp
  linear_combination -hrefl

theorem p_s3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) :
    (p : ZMod (p ^ 3)) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 = 0 := by
  have := lift p 3 2 hp (by norm_num)
    (∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) 0 (by
      rw [map_sum, map_zero, ← s3_zero p hp h7 k]
      apply sum_congr rfl
      intro l hl
      rw [map_pow, cast_inv p 3 2 l hp (by norm_num) (mem_filter.mp hl).2])
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one, mul_zero] at this
  exact this

theorem blk_shift3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (a : ℕ) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have h3 := p_s3 p hp h7 1
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one] at h3 h4
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h4
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
        (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
          2 * (a : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) +
          3 * (a : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
    intro l hl
    have hu := unit_nat p 3 l hp (mem_filter.mp hl).2
    rw [show (((p * a + l : ℕ)) : ZMod (p ^ 3)) = (l : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * a by
        push_cast; ring,
      inv_add_nil3 _ _ hu (by rw [mul_pow, hz, zero_mul])]
    linear_combination (-2 * (a : ZMod (p ^ 3)) ^ 3 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 5 +
      (p : ZMod (p ^ 3)) * (a : ZMod (p ^ 3)) ^ 4 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 6) * hz
  rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h3, h4,
    mul_zero, mul_zero, sub_zero, add_zero]
  exact (OMA.SisterKappa.hinvsq_def _ _).symm

theorem blk2_3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ k : ℕ,
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (k : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p
  | 0 => by simp
  | k + 1 => by
    have IH := blk2_3 p hp h7 k
    have hb : ∑ l ∈ range p, (if ¬ p ∣ p * k + l then
        ((((p * k + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 else 0) = (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
      rw [← blk_shift3 p hp h7 k, sum_filter]
      apply sum_congr rfl; intro l _
      simp only [Nat.dvd_add_right (dvd_mul_right p k)]
    rw [sum_filter] at IH ⊢
    rw [mul_add, mul_one, sum_range_add, IH, hb]
    push_cast; ring

theorem sq_prod5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (k : ℕ) (x : ZMod (p ^ 5)) :
    (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ZMod (p ^ 5))) ^ 2 *
        (1 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * x * (x + (k : ZMod (p ^ 5)))) := by
  have := Fact.mk hp
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hmem : ∀ i ∈ S, i < p * k ∧ ¬ p ∣ i := fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hcomp : ∀ i ∈ S, ¬ p ∣ (p * k - i) := by
    intro i hi h
    obtain ⟨h1, h2'⟩ := hmem i hi
    apply h2'
    have := Nat.dvd_sub hY h
    rwa [Nat.sub_sub_self h1.le] at this
  have hcast : ∀ (n : ℕ), ∀ i ∈ S, ((p * k - i : ℕ) : ZMod n) = (p : ZMod n) * k - i := by
    intro n i hi
    rw [Nat.cast_sub (hmem i hi).1.le]; push_cast; ring
  have hz5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := pow_self_zero p 5
  have hz3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have hrefl := reflect_gen p (p * k) hY (fun i => (p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))
  have hreflF := reflect_gen p (p * k) hY (fun i => (i : ZMod (p ^ 5)))
  rw [← hS] at hrefl hreflF
  set b : ℕ → ZMod (p ^ 5) := fun i => ((i : ℕ) : ZMod (p ^ 5))⁻¹ * (((p * k - i : ℕ) : ZMod (p ^ 5)))⁻¹
    with hbdef
  -- the inverse sum, mod p^3
  have hb3 : (p : ZMod (p ^ 5)) ^ 2 * ∑ i ∈ S, b i =
      (p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) := by
    have := lift p 5 3 hp (by norm_num) (∑ i ∈ S, b i) (-(k : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) (by
      rw [map_sum, map_mul, map_neg, map_natCast, h2_map p hp 5 3 (by norm_num)]
      have e1 : ∀ i ∈ S, ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) (b i) =
          -(((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
            (k : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) -
            (k : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
        intro i hi
        rw [hbdef]
        simp only
        rw [map_mul, cast_inv p 5 3 i hp (by norm_num) (hmem i hi).2,
          cast_inv p 5 3 (p * k - i) hp (by norm_num) (hcomp i hi), hcast _ i hi]
        have hu0 := unit_nat p 3 i hp (hmem i hi).2
        have hu : (-(i : ZMod (p ^ 3))) * (-(i : ZMod (p ^ 3)))⁻¹ = 1 := by
          rw [inv_neg' _ hu0, neg_mul_neg, hu0]
        rw [show (p : ZMod (p ^ 3)) * k - i = -(i : ZMod (p ^ 3)) + p * k by ring,
          inv_add_nil3 _ _ hu (by rw [mul_pow, hz3, zero_mul]), inv_neg' _ hu0]
        ring
      have A := blk2_3 p hp h7 k
      have B := p_s3 p hp h7 k
      have C := p_kills p 3 k 4 hp (by norm_num) (by norm_num) (by omega)
      rw [show (3 : ℕ) - 1 = 2 from rfl] at C
      rw [sum_congr rfl e1, hS]
      simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
      rw [A, B, C]
      ring)
    rwa [show (5 : ℕ) - 3 = 2 from rfl] at this
  have hab : ∀ i ∈ S, ((i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i)) * b i = 1 := by
    intro i hi
    rw [hbdef]; simp only
    rw [← hcast _ i hi]
    have h1 := unit_nat p 5 i hp (hmem i hi).2
    have h2' := unit_nat p 5 (p * k - i) hp (hcomp i hi)
    linear_combination (((p * k - i : ℕ) : ZMod (p ^ 5)) * (((p * k - i : ℕ) : ZMod (p ^ 5)))⁻¹) * h1 + h2'
  have ht : ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ^ 3 = 0 := by
    linear_combination ((p : ZMod (p ^ 5)) * (x * (x + (k : ZMod (p ^ 5)))) ^ 3) * hz5
  have hpa := prod_add_cube (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i)) b
    ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ht S hab
  have hA : ∏ i ∈ S, (i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i) =
      (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 := by
    rw [prod_mul_distrib, sq]
    congr 1
    rw [← hreflF]
    apply prod_congr rfl
    intro i hi
    rw [hcast _ i hi]
  have hsb4 : (p : ZMod (p ^ 5)) ^ 4 * ∑ i ∈ S, b i = 0 := by
    linear_combination (p : ZMod (p ^ 5)) ^ 2 * hb3 -
      (p : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5)) * hν - (k : ZMod (p ^ 5)) * ν * hz5
  have h1 : p ∣ p ^ 5 := dvd_pow_self p (by norm_num)
  have hsb2 : (p : ZMod (p ^ 5)) ^ 4 * ∑ i ∈ S, b i ^ 2 = 0 := by
    have hk := kill1 p 5 hp (by norm_num) h1
      (∑ i ∈ S, b i ^ 2 - ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 5))⁻¹) ^ 4) (by
        rw [map_sub, map_sum, map_sum, sub_eq_zero]
        apply sum_congr rfl
        intro i hi
        rw [hbdef]; simp only
        rw [map_pow, map_pow, map_mul, cinv _ _ _ h1 (coprime_of_not_dvd hp (hmem i hi).2 5),
          cinv _ _ _ h1 (coprime_of_not_dvd hp (hcomp i hi) 5), hcast _ i hi, ZMod.natCast_self,
          zero_mul, zero_sub, inv_neg]
        ring)
    have C := p_kills p 5 k 4 hp (by norm_num) (by norm_num) (by omega)
    rw [show (5 : ℕ) - 1 = 4 from rfl] at C hk
    linear_combination hk + C
  have hmid : (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2 =
      ∏ i ∈ S, ((i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i) +
          (p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) := by
    calc (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2
        = (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) *
            ∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + ((p * k - i : ℕ) : ZMod (p ^ 5))) := by
          rw [hrefl, sq]
      _ = _ := by
          rw [← prod_mul_distrib]
          apply prod_congr rfl
          intro i hi
          rw [hcast _ i hi]; ring
  rw [hmid]
  apply (two_unit p 5 hp (by omega)).mul_left_cancel
  linear_combination hpa + (2 + 2 * ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) * ∑ i ∈ S, b i +
      ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ^ 2 *
        ((∑ i ∈ S, b i) ^ 2 - ∑ i ∈ S, b i ^ 2)) * hA +
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * 2 * x * (x + (k : ZMod (p ^ 5))) * hb3 -
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * 2 * x * (x + (k : ZMod (p ^ 5))) * (p : ZMod (p ^ 5)) ^ 2 *
      (k : ZMod (p ^ 5)) * hν +
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * x ^ 2 * (x + (k : ZMod (p ^ 5))) ^ 2 * (∑ i ∈ S, b i) * hsb4 -
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * x ^ 2 * (x + (k : ZMod (p ^ 5))) ^ 2 * hsb2

theorem a_term5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (M k : ℕ) (hM : 0 < M) (hk : k < M) :
    2 * ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 5)) =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) *
          (3 * (M : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) := by
  have tid := term_id p M k hp.pos hM hk
  rw [filter_succ] at tid
  have tid4 := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid4
  have hz5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := pow_self_zero p 5
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  set t1 : ZMod (p ^ 5) := ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 5)) with ht1
  set t0 : ZMod (p ^ 5) := (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) :
    ZMod (p ^ 5)) with ht0
  set F := ∏ i ∈ S, (i : ZMod (p ^ 5)) with hF
  set Q := ∏ i ∈ S, ((p : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) - (i : ZMod (p ^ 5))) with hQd
  set R := ∏ i ∈ S, ((p : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) + (i : ZMod (p ^ 5))) with hRd
  have hFu : IsUnit F := isUnit_F p 5 (p * k) hp
  have hQ : Q ^ 2 = F ^ 2 * (1 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (-(M : ZMod (p ^ 5))) * (-(M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) := by
    rw [← sq_prod5 p hp h7 ν hν k (-(M : ZMod (p ^ 5))), hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  have hR2 := sq_prod5 p hp h7 ν hν k (M : ZMod (p ^ 5))
  have hcg := core_gen p 3 2 1 k hp (by omega) ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M : ℤ) * (M + k), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  rw [← hS, ← hRd, ← hF] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (M : ZMod (p ^ 5)) * ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 5)) ^ 3 * (c : ZMod (p ^ 5))) * hRc -
      (p : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 2 * hz5
  apply (hFu.pow 3).mul_left_cancel
  linear_combination 2 * tid4 + t0 * Q ^ 2 * h2R +
    t0 * F * (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (M : ZMod (p ^ 5)) * ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) * hQ +
    t0 * F ^ 3 * (p : ZMod (p ^ 5)) * ν ^ 2 * (k : ZMod (p ^ 5)) ^ 2 * (-(M : ZMod (p ^ 5))) *
      (-(M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) * (M : ZMod (p ^ 5)) *
      ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) * hz5

theorem a_sum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (N : ℕ) (hN : 0 < N) :
    2 * ∑ k ∈ range (N + 1), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) (p * k) : ℕ) : ZMod (p ^ 5)) =
      ∑ k ∈ range (N + 1), (((Classical.choose OMA.SisterKappa.tt_ex) N k : ℕ) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) *
          (3 * (N : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with h | h
  · rw [OMA.SisterKappa.tt_def, OMA.SisterKappa.tt_def]; exact a_term5 p hp h7 ν hν N k hN h
  · subst h
    have h0 : 0 < p * k := Nat.mul_pos hp.pos hN
    simp [OMA.SisterKappa.tt_def, Nat.choose_eq_zero_of_lt (by omega : p * k - 1 < p * k),
      Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]


theorem phi_eq5_of_bsum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν)
    (hB : ∀ N : ℕ, 0 < N → ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 3 * (N : ZMod (p ^ 5)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5))) *
        (-ν + (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p))
    (n : ℕ) (hn : 0 < n) :
    2 * ((((Classical.choose OMA.SisterRank1.cc_ex) (p * n) : ℤ) : ZMod (p ^ 5)) - (((Classical.choose OMA.SisterRank1.cc_ex) n : ℤ) : ZMod (p ^ 5))) =
      (p : ZMod (p ^ 5)) ^ 3 * (Classical.choose OMA.SisterKappa.Phi_ex) (p ^ 5) p n ν := by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ 5)))
    (OMA.SisterSeed.split_sum p n hp.pos (fun j => (((Classical.choose OMA.SisterKappa.tt_ex) (p * n) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast] at hc
  rw [cc_cast, cc_cast, hc, hB n hn]
  have hA := a_sum5 p hp h7 ν hν n hn
  have hA' : ∑ k ∈ range (n + 1), (((Classical.choose OMA.SisterKappa.tt_ex) n k : ℕ) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (n : ZMod (p ^ 5)) *
          (3 * (n : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) =
      2 * ∑ k ∈ range (n + 1), (((Classical.choose OMA.SisterKappa.tt_ex) n k : ℕ) : ZMod (p ^ 5)) -
        (p : ZMod (p ^ 5)) ^ 3 * ν * (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 5) n := by
    simp only [OMA.SisterKappa.XA_def]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [OMA.SisterKappa.Phi_def, OMA.SisterKappa.ee_def]
  linear_combination hA.trans hA'



/-- sum_(i < L, p not| i) 1/i^2 in ZMod n. -/
def hs (n p L : ℕ) : ZMod n := ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod n)⁻¹) ^ 2

theorem k_cong3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) (hN : 0 < N) (x : ℕ) :
    2 * ((((p * N - 1).choose x) ^ 2 * (p * N + x).choose x : ℕ) : ZMod (p ^ 3)) =
      (((Classical.choose OMA.SisterKappa.kap_ex) N (x / p) : ℕ) : ZMod (p ^ 3)) *
        (2 - 2 * ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3))) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) +
          ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3))) ^ 2 *
            ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) ^ 2 - 3 * hs (p ^ 3) p (x + 1))) := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have A1 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_sub_id p N hN hp.pos x)
  have A2 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_add_id p N x)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_sub, Int.cast_add] at A1 A2
  set S := (range (x + 1)).filter (fun i => ¬ p ∣ i) with hS
  have hHdef : (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) = ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hS, OMA.SisterKappa.hh_def]
  have hSdef : hs (p ^ 3) p (x + 1) = ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 := by rw [hS]; rfl
  rw [hHdef, hSdef]
  set H := ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ with hH
  set Q2 := ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 with hQ2
  set F := ∏ i ∈ S, ((i : ℕ) : ZMod (p ^ 3)) with hF
  set PN := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) with hPNd
  set PP := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) with hPPd
  set Pm := ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3))) with hPm
  have hFu : IsUnit F := isUnit_F p 3 (x + 1) hp
  have h2u := two_unit p 3 hp h5
  set t := (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) with htd
  have ht : t ^ 3 = 0 := by rw [htd, mul_pow, hz, zero_mul]
  set Z := H ^ 2 - Q2 with hZ
  have hPN : 2 * PN = Pm * (2 - 2 * t * H + t ^ 2 * Z) := by
    have := prod_add_cube (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3))⁻¹) t ht S (by
        intro i hi
        rw [neg_mul_neg]; exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    simp only [sum_neg_distrib, neg_sq] at this
    rw [hPNd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3)) + t) from
        prod_congr rfl (fun i _ => by rw [htd]; ring), this]
    rw [hZ]; ring
  have hPP : 2 * PP = F * (2 + 2 * t * H + t ^ 2 * Z) := by
    have := prod_add_cube (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3))⁻¹) t ht S (by
        intro i hi
        exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    rw [hPPd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (((i : ℕ) : ZMod (p ^ 3)) + t) from
        prod_congr rfl (fun i _ => by rw [htd]; ring), this]
  have hPm2 : Pm ^ 2 = F ^ 2 := by
    rw [hPm, hF, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  simp only [OMA.SisterKappa.kap_def]
  push_cast
  apply ((h2u.pow 2).mul (hFu.pow 3)).mul_left_cancel
  set C1 := (((N - 1).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set C2 := (((N + x / p).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set Cs := (((p * N - 1).choose x : ℕ) : ZMod (p ^ 3))
  set Ca := (((p * N + x).choose x : ℕ) : ZMod (p ^ 3))
  set a := 2 - 2 * t * H + t ^ 2 * Z
  set b := 2 + 2 * t * H + t ^ 2 * Z
  linear_combination 8 * (Cs * F + C1 * PN) * (Ca * F) * A1 + 8 * C1 ^ 2 * PN ^ 2 * A2 +
    C1 ^ 2 * C2 * ((2 * PN + Pm * a) * (2 * PP) * hPN + (Pm * a) ^ 2 * hPP + a ^ 2 * F * b * hPm2) +
    C1 ^ 2 * C2 * F ^ 3 * (8 * H * Q2 + t * (2 * Z ^ 2 - 4 * Z * Q2) - 2 * t ^ 2 * H * Z ^ 2 + t ^ 3 * Z ^ 3) * ht

theorem hs_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) (L : ℕ) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (hs (p ^ E) p L) = hs (p ^ w) p L := by
  unfold hs
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_pow, cast_inv p E w l hp hwE (mem_filter.mp hl).2]

theorem hs_img (p E L : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) :
    ZMod.castHom h (ZMod p) (hs (p ^ E) p L) = ∑ l ∈ range L, ((l : ZMod p)⁻¹) ^ 2 := by
  unfold hs
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [map_pow, cinv (p ^ E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd, ZMod.inv_zero]; ring

/-- sum_(i < pk, p not| i) 1/i = 0 in ZMod p^2 (p >= 5). -/
theorem inv_block2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 2))⁻¹ = 0 := by
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have hrefl := reflect_sum p (p * k) hY (fun i => ((i : ℕ) : ZMod (p ^ 2))⁻¹)
  rw [← hS] at hrefl
  have e : ∀ i ∈ S, ((p * k - i : ℕ) : ZMod (p ^ 2))⁻¹ =
      -((i : ℕ) : ZMod (p ^ 2))⁻¹ - (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) := by
    intro i hi
    have hi1 := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 2 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hi1.le, show ((p * k : ℕ) : ZMod (p ^ 2)) - i = -(i : ZMod (p ^ 2)) + p * k by push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul]), inv_neg' _ hu0]
    ring
  rw [sum_congr rfl e] at hrefl
  have C := p_kills p 2 k 2 hp (by norm_num) (by norm_num) (by omega)
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hS] at C
  simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hrefl
  apply (two_unit p 2 hp h5).mul_left_cancel
  linear_combination -hrefl - (k : ZMod (p ^ 2)) * C

theorem hh_shift3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l) =
      (p : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l - (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) * hs (p ^ 3) p l := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have key : (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p (p * q + l) = (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p l - (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) * hs (p ^ 2) p l := by
    simp only [OMA.SisterKappa.hh_def]; unfold hs
    rw [sum_filter, sum_filter, sum_filter, sum_range_add, ← sum_filter, inv_block2 p hp h5 q, zero_add,
      mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Nat.dvd_add_right (dvd_mul_right p q)]
    split_ifs with hj
    · ring
    · have hu := unit_nat p 2 j hp hj
      rw [show ((p * q + j : ℕ) : ZMod (p ^ 2)) = (j : ZMod (p ^ 2)) + p * q by push_cast; ring,
        inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul])]
  have := lift p 3 2 hp (by norm_num) ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l))
    ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l - (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) * hs (p ^ 3) p l) (by
      rw [hh_map p hp 3 2 (by norm_num), map_sub, map_mul, map_mul, map_natCast, map_natCast,
        hh_map p hp 3 2 (by norm_num), hs_map p hp 3 2 (by norm_num), key])
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one] at this
  rw [this]; ring

theorem hs_shift3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 3)) ^ 2 * hs (p ^ 3) p (p * q + l) = (p : ZMod (p ^ 3)) ^ 2 * hs (p ^ 3) p l := by
  have := Fact.mk hp
  have h : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have := lift1 p 3 hp (by norm_num) h (hs (p ^ 3) p (p * q + l)) (hs (p ^ 3) p l) (by
    rw [hs_img p 3 _ hp h, hs_img p 3 _ hp h, sum_range_add]
    have h1 := blocks_p p (fun x => (x⁻¹) ^ 2) q
    rw [inv_pow_sum p 2 (by omega), smul_zero] at h1
    rw [h1, zero_add]
    apply sum_congr rfl
    intro j _
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add])
  rwa [show (3 : ℕ) - 1 = 2 from rfl] at this

theorem filt_p (p : ℕ) (g : ℕ → ZMod p) (hg : ∀ l : ℕ, (l : ZMod p) = 0 → g l = 0) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), g l = ∑ l ∈ range p, g l := by
  apply sum_filter_of_ne
  intro l _ hne hd
  exact hne (hg l ((ZMod.natCast_eq_zero_iff l p).mpr hd))

/-- The inner B-sum mod p^3, from the three weight-4 harmonic sums being 0 mod p. -/
theorem b_z3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (N : ℕ) (hN : 0 < N)
    (hA : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ = 0)
    (hB : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 = 0)
    (hC : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 = 0) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((p * N : ℕ) : ZMod (p ^ 3)) - ((j : ℕ) : ZMod (p ^ 3))) *
        ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 3)) *
        ((((j : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 =
      (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3))) *
        (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p) + (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 3) p) := by
  have := Fact.mk hp
  have h5 : 5 ≤ p := by omega
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have h : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have h3 := p_s3 p hp h7 1
  rw [mul_one] at h3
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, show (3 : ℕ) - 1 = 2 from rfl] at h4
  have hA3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) (by
      rw [map_sum, ← hA]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hh_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  have hB3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l) (by
      rw [map_sum, ← hB]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hs_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  have hC3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2 = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2) (by
      rw [map_sum, ← hC]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hh_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  rw [filter_succ, sum_filter, sum_mul_blocks _ p N, sum_mul, Nat.cast_mul p N]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      2 * (((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - ((p * q + l : ℕ) : ZMod (p ^ 3))) *
        ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 3)) *
        ((((p * q + l : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3) =
      (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3)) *
        ((-2) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 +
          2 * (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 +
          2 * (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) +
          4 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 +
          (-6 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + (q : ZMod (p ^ 3)))) *
            (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4 +
          (-2 * (p : ZMod (p ^ 3)) ^ 2 * (N : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + 2 * (q : ZMod (p ^ 3)))) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) +
          ((p : ZMod (p ^ 3)) ^ 2 * (3 * (N : ZMod (p ^ 3)) ^ 2 - 2 * (N : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)))) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l) +
          (-(p : ZMod (p ^ 3)) ^ 2 * (N : ZMod (p ^ 3)) ^ 2) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2)) := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp : l < p := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 3 l hp hnd
    have hd : (p * q + l - 1) / p = q := by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have hx : p * q + l - 1 + 1 = p * q + l := by omega
    have hc : ((p * q + l : ℕ) : ZMod (p ^ 3)) = ((l : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * q := by
      push_cast; ring
    have hk := k_cong3 p hp h5 N hN (p * q + l - 1)
    rw [hd, hx] at hk
    have hs1 := hh_shift3 p hp h5 q l
    have hs2 := hs_shift3 p hp h5 q l
    rw [hc, inv_add_nil3 _ _ hu (by rw [mul_pow, hz, zero_mul])]
    set H := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l)
    set S := hs (p ^ 3) p (p * q + l)
    set H0 := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l
    set S0 := hs (p ^ 3) p l
    set K := (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3))
    set Kc := ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 3))
    set v := (((l : ℕ) : ZMod (p ^ 3)))⁻¹
    set L := ((l : ℕ) : ZMod (p ^ 3))
    set P := (p : ZMod (p ^ 3))
    set n := (N : ZMod (p ^ 3))
    set Q := (q : ZMod (p ^ 3))
    linear_combination (P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3 * hk +
      K * ((P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3) *
        (-2 * n + n ^ 2 * (P * H + P * H0 - P ^ 2 * Q * S0)) * hs1 +
      K * ((P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3) * (-3 * n ^ 2) * hs2 -
      K * v ^ 2 * (1 - P * Q * v + P ^ 2 * Q ^ 2 * v ^ 2) ^ 3 *
        (2 - 2 * n * (P * H0 - P ^ 2 * Q * S0) + n ^ 2 * ((P * H0 - P ^ 2 * Q * S0) ^ 2 - 3 * P ^ 2 * S0)) * hu +
      K * (- 4 * n ^ 2 * Q * v ^ 3 * S0 + n ^ 3 * v ^ 3 * H0 ^ 2 - 2 * P * n ^ 3 * Q * v ^ 3 * H0 * S0 + P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 3 * S0 ^ 2 - 3 * n ^ 3 * v ^ 3 * S0 + 6 * n ^ 2 * Q * v ^ 4 * H0 + 3 * P * n ^ 2 * Q ^ 2 * v ^ 4 * S0 - 3 * P * n ^ 3 * Q * v ^ 4 * H0 ^ 2 + 6 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 4 * H0 * S0 - 3 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 4 * S0 ^ 2 + 9 * P * n ^ 3 * Q * v ^ 4 * S0 + 12 * n * Q ^ 2 * v ^ 5 - 12 * P * n ^ 2 * Q ^ 2 * v ^ 5 * H0 + 9 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 5 * S0 + 6 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 5 * H0 ^ 2 - 12 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 5 * H0 * S0 + 6 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 5 * S0 ^ 2 - 18 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 5 * S0 - 14 * P * n * Q ^ 3 * v ^ 6 + 14 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 6 * H0 - 17 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 6 * S0 - 7 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 6 * H0 ^ 2 + 14 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 6 * H0 * S0 - 7 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 6 * S0 ^ 2 + 21 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 6 * S0 + 12 * P ^ 2 * n * Q ^ 4 * v ^ 7 - 12 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 7 * H0 + 21 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 7 * S0 + 6 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 7 * H0 ^ 2 - 12 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 7 * H0 * S0 + 6 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 7 * S0 ^ 2 - 18 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 7 * S0 - 6 * P ^ 3 * n * Q ^ 5 * v ^ 8 + 6 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 8 * H0 - 12 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 8 * S0 - 3 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 8 * H0 ^ 2 + 6 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 8 * H0 * S0 - 3 * P ^ 7 * n ^ 3 * Q ^ 7 * v ^ 8 * S0 ^ 2 + 9 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 8 * S0 + 2 * P ^ 4 * n * Q ^ 6 * v ^ 9 - 2 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 9 * H0 + 5 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 9 * S0 + P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 9 * H0 ^ 2 - 2 * P ^ 7 * n ^ 3 * Q ^ 7 * v ^ 9 * H0 * S0 + P ^ 8 * n ^ 3 * Q ^ 8 * v ^ 9 * S0 ^ 2 - 3 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 9 * S0 + 4 * n * Q ^ 2 * v ^ 3 * S0 + 2 * n ^ 2 * Q * v ^ 3 * H0 ^ 2 - 4 * P * n ^ 2 * Q ^ 2 * v ^ 3 * H0 * S0 + 2 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 3 * S0 ^ 2 + 6 * n * Q ^ 2 * v ^ 4 * H0 - 6 * P * n * Q ^ 3 * v ^ 4 * S0 - 3 * P * n ^ 2 * Q ^ 2 * v ^ 4 * H0 ^ 2 + 6 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 4 * H0 * S0 - 3 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 4 * S0 ^ 2 + 2 * Q ^ 3 * v ^ 5 - 2 * P * n * Q ^ 3 * v ^ 5 * H0 + 2 * P ^ 2 * n * Q ^ 4 * v ^ 5 * S0 + P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 5 * H0 ^ 2 - 2 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 5 * H0 * S0 + P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 5 * S0 ^ 2 + 2 * P * Q ^ 4 * v ^ 6 - 2 * P ^ 2 * n * Q ^ 4 * v ^ 6 * H0 + 2 * P ^ 3 * n * Q ^ 5 * v ^ 6 * S0 + P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 6 * H0 ^ 2 - 2 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 6 * H0 * S0 + P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 6 * S0 ^ 2 - 6 * P ^ 2 * Q ^ 5 * v ^ 7 + 6 * P ^ 3 * n * Q ^ 5 * v ^ 7 * H0 - 6 * P ^ 4 * n * Q ^ 6 * v ^ 7 * S0 - 3 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 7 * H0 ^ 2 + 6 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 7 * H0 * S0 - 3 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 7 * S0 ^ 2 + 4 * P ^ 3 * Q ^ 6 * v ^ 8 - 4 * P ^ 4 * n * Q ^ 6 * v ^ 8 * H0 + 4 * P ^ 5 * n * Q ^ 7 * v ^ 8 * S0 + 2 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 8 * H0 ^ 2 - 4 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 8 * H0 * S0 + 2 * P ^ 7 * n ^ 2 * Q ^ 8 * v ^ 8 * S0 ^ 2 - 2 * P ^ 4 * Q ^ 7 * v ^ 9 + 2 * P ^ 5 * n * Q ^ 7 * v ^ 9 * H0 - 2 * P ^ 6 * n * Q ^ 8 * v ^ 9 * S0 - P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 9 * H0 ^ 2 + 2 * P ^ 7 * n ^ 2 * Q ^ 8 * v ^ 9 * H0 * S0 - P ^ 8 * n ^ 2 * Q ^ 9 * v ^ 9 * S0 ^ 2 + 2 * n ^ 2 * Q * v ^ 2 * H0 * S0 - P * n ^ 2 * Q ^ 2 * v ^ 2 * S0 ^ 2) * hz
  apply (two_unit p 3 hp h5).mul_left_cancel
  rw [mul_sum, sum_congr rfl key, ← mul_sum]
  simp only [sum_add_distrib, ← mul_sum]
  simp only [OMA.SisterKappa.hinvsq_def, OMA.SisterKappa.CC_def]
  rw [sum_add_distrib]
  linear_combination (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3)) * (4 * (q : ZMod (p ^ 3)) * h3 -
    6 * (q : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + (q : ZMod (p ^ 3))) * h4 -
    2 * (N : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + 2 * (q : ZMod (p ^ 3))) * hA3 +
    (3 * (N : ZMod (p ^ 3)) ^ 2 - 2 * (N : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) * hB3 -
    (N : ZMod (p ^ 3)) ^ 2 * hC3)

theorem b_sum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hA : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ = 0)
    (hB : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 = 0)
    (hC : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 = 0) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 3 * (N : ZMod (p ^ 5)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5))) *
        (-ν + (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p) := by
  have term : ∀ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) = ((p * N : ℕ) : ZMod (p ^ 5)) ^ 2 *
        ((((p * N : ℕ) : ZMod (p ^ 5)) - ((j : ℕ) : ZMod (p ^ 5))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 5)) *
          ((((j : ℕ) : ZMod (p ^ 5)))⁻¹) ^ 3) := by
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu := unit_nat p 5 j hp hnd
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) (t_id (p * N) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast] at h
    simp only [OMA.SisterKappa.tt_def]
    set T := ((((p * N).choose j * (p * N - 1).choose j * (p * N + j - 1).choose j : ℕ)) : ZMod (p ^ 5))
    set J := ((j : ℕ) : ZMod (p ^ 5))
    linear_combination (J⁻¹) ^ 3 * h - T * (J ^ 2 * (J⁻¹) ^ 2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term, ← mul_sum]
  set X := ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * N : ℕ) : ZMod (p ^ 5)) - ((j : ℕ) : ZMod (p ^ 5))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 5)) *
          ((((j : ℕ) : ZMod (p ^ 5)))⁻¹) ^ 3) with hX
  set e := ∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5)) with he
  have hmap : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))
        (e * (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) + (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p)) := by
    rw [hX, he, map_mul, map_add, map_neg, map_mul, map_mul, map_natCast, map_natCast,
      h2_map p hp 5 3 (by norm_num), CC_map p hp 5 3 (by norm_num), map_sum, map_sum]
    simp only [map_natCast]
    rw [← b_z3 p hp h7 N hN hA hB hC]
    apply sum_congr rfl
    intro j hj
    rw [map_mul, map_mul, map_sub, map_natCast, map_natCast, map_natCast, map_pow,
      cast_inv p 5 3 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl := lift p 5 3 hp (by norm_num) X _ hmap
  rw [show (5 : ℕ) - 3 = 2 from rfl] at hl
  have hpn : ((p * N : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) := by push_cast; ring
  linear_combination (((p * N : ℕ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5))) * X * hpn +
    (N : ZMod (p ^ 5)) ^ 2 * hl - (N : ZMod (p ^ 5)) ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * e * hν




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



theorem cA (n : ℕ) : (Classical.choose OMA.SisterRank1.cc_ex n : ℤ) = ((OMA.S_oeis_a362726.A208675 n : ℕ) : ℤ) := by
  rw [OMA.SisterRank1.cc_def]
  unfold OMA.S_oeis_a362726.A208675
  rfl

theorem h1_full : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    ∀ n : ℕ, 0 < n →
      2 * (((A208675 (p * n) : ℤ) : ZMod (p ^ 5)) - ((A208675 n : ℤ) : ZMod (p ^ 5))) =
        (p : ZMod (p ^ 5)) ^ 3 * (-ν * (∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - 1).choose k * (n + k - 1).choose k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (n : ZMod (p ^ 5)) * (3 * (n : ZMod (p ^ 5)) - k))) -
          2 * ν * (n : ZMod (p ^ 5)) ^ 2 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5))) +
          2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) *
            (n : ZMod (p ^ 5)) ^ 3 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5)))) := by
  intro p hp h7 ν hν n hn
  have hν' : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν := by
    rw [OMA.SisterKappa.hinvsq_def]; exact hν
  have key := phi_eq5_of_bsum5 p hp h7 ν hν'
    (fun N hN => b_sum5 p hp h7 (w4_A p hp h7) (w4_B p hp h7) (w4_C p hp h7) ν hν' N hN) n hn
  rw [cA, cA] at key
  simp only [OMA.SisterKappa.Phi_def, OMA.SisterKappa.XA_def, OMA.SisterKappa.ee_def, OMA.SisterKappa.CC_def,
    OMA.SisterKappa.hh_def, OMA.SisterKappa.tt_def, OMA.SisterKappa.kap_def] at key
  exact key

end OMA.P726H1

end

-- ===== from P726H3R1H2.lean =====
section

namespace OMA.P726H2

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa OMA.S_oeis_a362726


theorem prod_add_cube {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 3 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    2 * ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) *
      (2 + 2 * t * ∑ i ∈ s, b i + t ^ 2 * ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2)) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert j s hj ih =>
    intro hab
    have ih' := ih (fun i hi => hab i (mem_insert_of_mem hi))
    have hj1 := hab j (mem_insert_self j s)
    rw [prod_insert hj, prod_insert hj, sum_insert hj, sum_insert hj]
    linear_combination (a j + t) * ih' -
      t * (∏ i ∈ s, a i) * (2 + 2 * t * ∑ i ∈ s, b i) * hj1 +
      (∏ i ∈ s, a i) * ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2) * ht

theorem inv_add_nil3 {n : ℕ} (u e : ZMod n) (hu : u * u⁻¹ = 1) (he : e ^ 3 = 0) :
    (u + e)⁻¹ = u⁻¹ - e * u⁻¹ ^ 2 + e ^ 2 * u⁻¹ ^ 3 := by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination (1 - e * u⁻¹ + e ^ 2 * u⁻¹ ^ 2) * hu + u⁻¹ ^ 3 * he

theorem two_unit (p E : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : IsUnit (2 : ZMod (p ^ E)) := by
  have hc : Nat.Coprime 2 (p ^ E) :=
    Nat.Coprime.pow_right E ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  have := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr hc
  simpa using this

theorem reflect_sum {M : Type*} [AddCommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∑ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∑ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have h := reflect_gen (M := Multiplicative M) p Y hpY (fun i => Multiplicative.ofAdd (f i))
  have := congrArg Multiplicative.toAdd h
  simpa only [toAdd_prod, toAdd_ofAdd] using this

/-- sum_(i < pk, p not| i) 1/i^3 = 0 mod p^2, p >= 7. -/
theorem s3_zero (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) :
    ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 = 0 := by
  set S := (range (p * k)).filter (fun l => ¬ p ∣ l) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hz2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have hrefl := reflect_sum p (p * k) hY (fun i => (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3)
  rw [← hS] at hrefl
  have hterm : ∀ i ∈ S, (((p * k - i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 =
      -(((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 - 3 * (k : ZMod (p ^ 2)) *
        ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 4) := by
    intro i hi
    have hi1 := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 2 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hi1.le, show ((p * k : ℕ) : ZMod (p ^ 2)) - i = -(i : ZMod (p ^ 2)) + p * k by
        push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz2, zero_mul]), inv_neg' _ hu0]
    linear_combination (-3 * (k : ZMod (p ^ 2)) ^ 2 * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 5 -
      (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 3 * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 6) * hz2
  have hp4 := p_kills p 2 k 4 hp (by norm_num) (by norm_num) (by omega)
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hS] at hp4
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, hp4] at hrefl
  apply (two_unit p 2 hp (by omega)).mul_right_eq_zero.mp
  linear_combination -hrefl

theorem p_s3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) :
    (p : ZMod (p ^ 3)) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 = 0 := by
  have := lift p 3 2 hp (by norm_num)
    (∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) 0 (by
      rw [map_sum, map_zero, ← s3_zero p hp h7 k]
      apply sum_congr rfl
      intro l hl
      rw [map_pow, cast_inv p 3 2 l hp (by norm_num) (mem_filter.mp hl).2])
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one, mul_zero] at this
  exact this

theorem blk_shift3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (a : ℕ) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have h3 := p_s3 p hp h7 1
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one] at h3 h4
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h4
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
        (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
          2 * (a : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) +
          3 * (a : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
    intro l hl
    have hu := unit_nat p 3 l hp (mem_filter.mp hl).2
    rw [show (((p * a + l : ℕ)) : ZMod (p ^ 3)) = (l : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * a by
        push_cast; ring,
      inv_add_nil3 _ _ hu (by rw [mul_pow, hz, zero_mul])]
    linear_combination (-2 * (a : ZMod (p ^ 3)) ^ 3 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 5 +
      (p : ZMod (p ^ 3)) * (a : ZMod (p ^ 3)) ^ 4 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 6) * hz
  rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h3, h4,
    mul_zero, mul_zero, sub_zero, add_zero]
  exact (OMA.SisterKappa.hinvsq_def _ _).symm

theorem blk2_3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ k : ℕ,
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (k : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p
  | 0 => by simp
  | k + 1 => by
    have IH := blk2_3 p hp h7 k
    have hb : ∑ l ∈ range p, (if ¬ p ∣ p * k + l then
        ((((p * k + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 else 0) = (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
      rw [← blk_shift3 p hp h7 k, sum_filter]
      apply sum_congr rfl; intro l _
      simp only [Nat.dvd_add_right (dvd_mul_right p k)]
    rw [sum_filter] at IH ⊢
    rw [mul_add, mul_one, sum_range_add, IH, hb]
    push_cast; ring

theorem sq_prod5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (k : ℕ) (x : ZMod (p ^ 5)) :
    (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ZMod (p ^ 5))) ^ 2 *
        (1 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * x * (x + (k : ZMod (p ^ 5)))) := by
  have := Fact.mk hp
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hmem : ∀ i ∈ S, i < p * k ∧ ¬ p ∣ i := fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hcomp : ∀ i ∈ S, ¬ p ∣ (p * k - i) := by
    intro i hi h
    obtain ⟨h1, h2'⟩ := hmem i hi
    apply h2'
    have := Nat.dvd_sub hY h
    rwa [Nat.sub_sub_self h1.le] at this
  have hcast : ∀ (n : ℕ), ∀ i ∈ S, ((p * k - i : ℕ) : ZMod n) = (p : ZMod n) * k - i := by
    intro n i hi
    rw [Nat.cast_sub (hmem i hi).1.le]; push_cast; ring
  have hz5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := pow_self_zero p 5
  have hz3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have hrefl := reflect_gen p (p * k) hY (fun i => (p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))
  have hreflF := reflect_gen p (p * k) hY (fun i => (i : ZMod (p ^ 5)))
  rw [← hS] at hrefl hreflF
  set b : ℕ → ZMod (p ^ 5) := fun i => ((i : ℕ) : ZMod (p ^ 5))⁻¹ * (((p * k - i : ℕ) : ZMod (p ^ 5)))⁻¹
    with hbdef
  -- the inverse sum, mod p^3
  have hb3 : (p : ZMod (p ^ 5)) ^ 2 * ∑ i ∈ S, b i =
      (p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) := by
    have := lift p 5 3 hp (by norm_num) (∑ i ∈ S, b i) (-(k : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) (by
      rw [map_sum, map_mul, map_neg, map_natCast, h2_map p hp 5 3 (by norm_num)]
      have e1 : ∀ i ∈ S, ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) (b i) =
          -(((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
            (k : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) -
            (k : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
        intro i hi
        rw [hbdef]
        simp only
        rw [map_mul, cast_inv p 5 3 i hp (by norm_num) (hmem i hi).2,
          cast_inv p 5 3 (p * k - i) hp (by norm_num) (hcomp i hi), hcast _ i hi]
        have hu0 := unit_nat p 3 i hp (hmem i hi).2
        have hu : (-(i : ZMod (p ^ 3))) * (-(i : ZMod (p ^ 3)))⁻¹ = 1 := by
          rw [inv_neg' _ hu0, neg_mul_neg, hu0]
        rw [show (p : ZMod (p ^ 3)) * k - i = -(i : ZMod (p ^ 3)) + p * k by ring,
          inv_add_nil3 _ _ hu (by rw [mul_pow, hz3, zero_mul]), inv_neg' _ hu0]
        ring
      have A := blk2_3 p hp h7 k
      have B := p_s3 p hp h7 k
      have C := p_kills p 3 k 4 hp (by norm_num) (by norm_num) (by omega)
      rw [show (3 : ℕ) - 1 = 2 from rfl] at C
      rw [sum_congr rfl e1, hS]
      simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
      rw [A, B, C]
      ring)
    rwa [show (5 : ℕ) - 3 = 2 from rfl] at this
  have hab : ∀ i ∈ S, ((i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i)) * b i = 1 := by
    intro i hi
    rw [hbdef]; simp only
    rw [← hcast _ i hi]
    have h1 := unit_nat p 5 i hp (hmem i hi).2
    have h2' := unit_nat p 5 (p * k - i) hp (hcomp i hi)
    linear_combination (((p * k - i : ℕ) : ZMod (p ^ 5)) * (((p * k - i : ℕ) : ZMod (p ^ 5)))⁻¹) * h1 + h2'
  have ht : ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ^ 3 = 0 := by
    linear_combination ((p : ZMod (p ^ 5)) * (x * (x + (k : ZMod (p ^ 5)))) ^ 3) * hz5
  have hpa := prod_add_cube (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i)) b
    ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ht S hab
  have hA : ∏ i ∈ S, (i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i) =
      (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 := by
    rw [prod_mul_distrib, sq]
    congr 1
    rw [← hreflF]
    apply prod_congr rfl
    intro i hi
    rw [hcast _ i hi]
  have hsb4 : (p : ZMod (p ^ 5)) ^ 4 * ∑ i ∈ S, b i = 0 := by
    linear_combination (p : ZMod (p ^ 5)) ^ 2 * hb3 -
      (p : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5)) * hν - (k : ZMod (p ^ 5)) * ν * hz5
  have h1 : p ∣ p ^ 5 := dvd_pow_self p (by norm_num)
  have hsb2 : (p : ZMod (p ^ 5)) ^ 4 * ∑ i ∈ S, b i ^ 2 = 0 := by
    have hk := kill1 p 5 hp (by norm_num) h1
      (∑ i ∈ S, b i ^ 2 - ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 5))⁻¹) ^ 4) (by
        rw [map_sub, map_sum, map_sum, sub_eq_zero]
        apply sum_congr rfl
        intro i hi
        rw [hbdef]; simp only
        rw [map_pow, map_pow, map_mul, cinv _ _ _ h1 (coprime_of_not_dvd hp (hmem i hi).2 5),
          cinv _ _ _ h1 (coprime_of_not_dvd hp (hcomp i hi) 5), hcast _ i hi, ZMod.natCast_self,
          zero_mul, zero_sub, inv_neg]
        ring)
    have C := p_kills p 5 k 4 hp (by norm_num) (by norm_num) (by omega)
    rw [show (5 : ℕ) - 1 = 4 from rfl] at C hk
    linear_combination hk + C
  have hmid : (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2 =
      ∏ i ∈ S, ((i : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) * k - i) +
          (p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) := by
    calc (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) ^ 2
        = (∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + (i : ZMod (p ^ 5)))) *
            ∏ i ∈ S, ((p : ZMod (p ^ 5)) * x + ((p * k - i : ℕ) : ZMod (p ^ 5))) := by
          rw [hrefl, sq]
      _ = _ := by
          rw [← prod_mul_distrib]
          apply prod_congr rfl
          intro i hi
          rw [hcast _ i hi]; ring
  rw [hmid]
  apply (two_unit p 5 hp (by omega)).mul_left_cancel
  linear_combination hpa + (2 + 2 * ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) * ∑ i ∈ S, b i +
      ((p : ZMod (p ^ 5)) ^ 2 * (x * (x + (k : ZMod (p ^ 5))))) ^ 2 *
        ((∑ i ∈ S, b i) ^ 2 - ∑ i ∈ S, b i ^ 2)) * hA +
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * 2 * x * (x + (k : ZMod (p ^ 5))) * hb3 -
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * 2 * x * (x + (k : ZMod (p ^ 5))) * (p : ZMod (p ^ 5)) ^ 2 *
      (k : ZMod (p ^ 5)) * hν +
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * x ^ 2 * (x + (k : ZMod (p ^ 5))) ^ 2 * (∑ i ∈ S, b i) * hsb4 -
    (∏ i ∈ S, (i : ZMod (p ^ 5))) ^ 2 * x ^ 2 * (x + (k : ZMod (p ^ 5))) ^ 2 * hsb2

theorem a_term5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (M k : ℕ) (hM : 0 < M) (hk : k < M) :
    2 * ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 5)) =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) *
          (3 * (M : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) := by
  have tid := term_id p M k hp.pos hM hk
  rw [filter_succ] at tid
  have tid4 := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid4
  have hz5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := pow_self_zero p 5
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  set t1 : ZMod (p ^ 5) := ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 5)) with ht1
  set t0 : ZMod (p ^ 5) := (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) :
    ZMod (p ^ 5)) with ht0
  set F := ∏ i ∈ S, (i : ZMod (p ^ 5)) with hF
  set Q := ∏ i ∈ S, ((p : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) - (i : ZMod (p ^ 5))) with hQd
  set R := ∏ i ∈ S, ((p : ZMod (p ^ 5)) * (M : ZMod (p ^ 5)) + (i : ZMod (p ^ 5))) with hRd
  have hFu : IsUnit F := isUnit_F p 5 (p * k) hp
  have hQ : Q ^ 2 = F ^ 2 * (1 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (-(M : ZMod (p ^ 5))) * (-(M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) := by
    rw [← sq_prod5 p hp h7 ν hν k (-(M : ZMod (p ^ 5))), hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  have hR2 := sq_prod5 p hp h7 ν hν k (M : ZMod (p ^ 5))
  have hcg := core_gen p 3 2 1 k hp (by omega) ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M : ℤ) * (M + k), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  rw [← hS, ← hRd, ← hF] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (M : ZMod (p ^ 5)) * ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 5)) ^ 3 * (c : ZMod (p ^ 5))) * hRc -
      (p : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 2 * hz5
  apply (hFu.pow 3).mul_left_cancel
  linear_combination 2 * tid4 + t0 * Q ^ 2 * h2R +
    t0 * F * (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) *
      (M : ZMod (p ^ 5)) * ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) * hQ +
    t0 * F ^ 3 * (p : ZMod (p ^ 5)) * ν ^ 2 * (k : ZMod (p ^ 5)) ^ 2 * (-(M : ZMod (p ^ 5))) *
      (-(M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) * (M : ZMod (p ^ 5)) *
      ((M : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) * hz5

theorem a_sum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (N : ℕ) (hN : 0 < N) :
    2 * ∑ k ∈ range (N + 1), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) (p * k) : ℕ) : ZMod (p ^ 5)) =
      ∑ k ∈ range (N + 1), (((Classical.choose OMA.SisterKappa.tt_ex) N k : ℕ) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) *
          (3 * (N : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with h | h
  · rw [OMA.SisterKappa.tt_def, OMA.SisterKappa.tt_def]; exact a_term5 p hp h7 ν hν N k hN h
  · subst h
    have h0 : 0 < p * k := Nat.mul_pos hp.pos hN
    simp [OMA.SisterKappa.tt_def, Nat.choose_eq_zero_of_lt (by omega : p * k - 1 < p * k),
      Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]


theorem phi_eq5_of_bsum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν)
    (hB : ∀ N : ℕ, 0 < N → ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 3 * (N : ZMod (p ^ 5)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5))) *
        (-ν + (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p))
    (n : ℕ) (hn : 0 < n) :
    2 * ((((Classical.choose OMA.SisterRank1.cc_ex) (p * n) : ℤ) : ZMod (p ^ 5)) - (((Classical.choose OMA.SisterRank1.cc_ex) n : ℤ) : ZMod (p ^ 5))) =
      (p : ZMod (p ^ 5)) ^ 3 * (Classical.choose OMA.SisterKappa.Phi_ex) (p ^ 5) p n ν := by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ 5)))
    (OMA.SisterSeed.split_sum p n hp.pos (fun j => (((Classical.choose OMA.SisterKappa.tt_ex) (p * n) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast] at hc
  rw [cc_cast, cc_cast, hc, hB n hn]
  have hA := a_sum5 p hp h7 ν hν n hn
  have hA' : ∑ k ∈ range (n + 1), (((Classical.choose OMA.SisterKappa.tt_ex) n k : ℕ) : ZMod (p ^ 5)) *
        (2 - (p : ZMod (p ^ 5)) ^ 3 * ν * (k : ZMod (p ^ 5)) * (n : ZMod (p ^ 5)) *
          (3 * (n : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) =
      2 * ∑ k ∈ range (n + 1), (((Classical.choose OMA.SisterKappa.tt_ex) n k : ℕ) : ZMod (p ^ 5)) -
        (p : ZMod (p ^ 5)) ^ 3 * ν * (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 5) n := by
    simp only [OMA.SisterKappa.XA_def]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [OMA.SisterKappa.Phi_def, OMA.SisterKappa.ee_def]
  linear_combination hA.trans hA'



/-- sum_(i < L, p not| i) 1/i^2 in ZMod n. -/
def hs (n p L : ℕ) : ZMod n := ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod n)⁻¹) ^ 2

theorem k_cong3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) (hN : 0 < N) (x : ℕ) :
    2 * ((((p * N - 1).choose x) ^ 2 * (p * N + x).choose x : ℕ) : ZMod (p ^ 3)) =
      (((Classical.choose OMA.SisterKappa.kap_ex) N (x / p) : ℕ) : ZMod (p ^ 3)) *
        (2 - 2 * ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3))) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) +
          ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3))) ^ 2 *
            ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) ^ 2 - 3 * hs (p ^ 3) p (x + 1))) := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have A1 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_sub_id p N hN hp.pos x)
  have A2 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_add_id p N x)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_sub, Int.cast_add] at A1 A2
  set S := (range (x + 1)).filter (fun i => ¬ p ∣ i) with hS
  have hHdef : (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) = ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hS, OMA.SisterKappa.hh_def]
  have hSdef : hs (p ^ 3) p (x + 1) = ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 := by rw [hS]; rfl
  rw [hHdef, hSdef]
  set H := ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ with hH
  set Q2 := ∑ i ∈ S, (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 with hQ2
  set F := ∏ i ∈ S, ((i : ℕ) : ZMod (p ^ 3)) with hF
  set PN := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) with hPNd
  set PP := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) with hPPd
  set Pm := ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3))) with hPm
  have hFu : IsUnit F := isUnit_F p 3 (x + 1) hp
  have h2u := two_unit p 3 hp h5
  set t := (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) with htd
  have ht : t ^ 3 = 0 := by rw [htd, mul_pow, hz, zero_mul]
  set Z := H ^ 2 - Q2 with hZ
  have hPN : 2 * PN = Pm * (2 - 2 * t * H + t ^ 2 * Z) := by
    have := prod_add_cube (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3))⁻¹) t ht S (by
        intro i hi
        rw [neg_mul_neg]; exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    simp only [sum_neg_distrib, neg_sq] at this
    rw [hPNd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3)) + t) from
        prod_congr rfl (fun i _ => by rw [htd]; ring), this]
    rw [hZ]; ring
  have hPP : 2 * PP = F * (2 + 2 * t * H + t ^ 2 * Z) := by
    have := prod_add_cube (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3))⁻¹) t ht S (by
        intro i hi
        exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    rw [hPPd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (((i : ℕ) : ZMod (p ^ 3)) + t) from
        prod_congr rfl (fun i _ => by rw [htd]; ring), this]
  have hPm2 : Pm ^ 2 = F ^ 2 := by
    rw [hPm, hF, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  simp only [OMA.SisterKappa.kap_def]
  push_cast
  apply ((h2u.pow 2).mul (hFu.pow 3)).mul_left_cancel
  set C1 := (((N - 1).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set C2 := (((N + x / p).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set Cs := (((p * N - 1).choose x : ℕ) : ZMod (p ^ 3))
  set Ca := (((p * N + x).choose x : ℕ) : ZMod (p ^ 3))
  set a := 2 - 2 * t * H + t ^ 2 * Z
  set b := 2 + 2 * t * H + t ^ 2 * Z
  linear_combination 8 * (Cs * F + C1 * PN) * (Ca * F) * A1 + 8 * C1 ^ 2 * PN ^ 2 * A2 +
    C1 ^ 2 * C2 * ((2 * PN + Pm * a) * (2 * PP) * hPN + (Pm * a) ^ 2 * hPP + a ^ 2 * F * b * hPm2) +
    C1 ^ 2 * C2 * F ^ 3 * (8 * H * Q2 + t * (2 * Z ^ 2 - 4 * Z * Q2) - 2 * t ^ 2 * H * Z ^ 2 + t ^ 3 * Z ^ 3) * ht

theorem hs_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) (L : ℕ) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (hs (p ^ E) p L) = hs (p ^ w) p L := by
  unfold hs
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_pow, cast_inv p E w l hp hwE (mem_filter.mp hl).2]

theorem hs_img (p E L : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) :
    ZMod.castHom h (ZMod p) (hs (p ^ E) p L) = ∑ l ∈ range L, ((l : ZMod p)⁻¹) ^ 2 := by
  unfold hs
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [map_pow, cinv (p ^ E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd, ZMod.inv_zero]; ring

/-- sum_(i < pk, p not| i) 1/i = 0 in ZMod p^2 (p >= 5). -/
theorem inv_block2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 2))⁻¹ = 0 := by
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have hrefl := reflect_sum p (p * k) hY (fun i => ((i : ℕ) : ZMod (p ^ 2))⁻¹)
  rw [← hS] at hrefl
  have e : ∀ i ∈ S, ((p * k - i : ℕ) : ZMod (p ^ 2))⁻¹ =
      -((i : ℕ) : ZMod (p ^ 2))⁻¹ - (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) := by
    intro i hi
    have hi1 := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 2 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hi1.le, show ((p * k : ℕ) : ZMod (p ^ 2)) - i = -(i : ZMod (p ^ 2)) + p * k by push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul]), inv_neg' _ hu0]
    ring
  rw [sum_congr rfl e] at hrefl
  have C := p_kills p 2 k 2 hp (by norm_num) (by norm_num) (by omega)
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hS] at C
  simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hrefl
  apply (two_unit p 2 hp h5).mul_left_cancel
  linear_combination -hrefl - (k : ZMod (p ^ 2)) * C

theorem hh_shift3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l) =
      (p : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l - (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) * hs (p ^ 3) p l := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have key : (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p (p * q + l) = (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p l - (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) * hs (p ^ 2) p l := by
    simp only [OMA.SisterKappa.hh_def]; unfold hs
    rw [sum_filter, sum_filter, sum_filter, sum_range_add, ← sum_filter, inv_block2 p hp h5 q, zero_add,
      mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Nat.dvd_add_right (dvd_mul_right p q)]
    split_ifs with hj
    · ring
    · have hu := unit_nat p 2 j hp hj
      rw [show ((p * q + j : ℕ) : ZMod (p ^ 2)) = (j : ZMod (p ^ 2)) + p * q by push_cast; ring,
        inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul])]
  have := lift p 3 2 hp (by norm_num) ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l))
    ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l - (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) * hs (p ^ 3) p l) (by
      rw [hh_map p hp 3 2 (by norm_num), map_sub, map_mul, map_mul, map_natCast, map_natCast,
        hh_map p hp 3 2 (by norm_num), hs_map p hp 3 2 (by norm_num), key])
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one] at this
  rw [this]; ring

theorem hs_shift3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 3)) ^ 2 * hs (p ^ 3) p (p * q + l) = (p : ZMod (p ^ 3)) ^ 2 * hs (p ^ 3) p l := by
  have := Fact.mk hp
  have h : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have := lift1 p 3 hp (by norm_num) h (hs (p ^ 3) p (p * q + l)) (hs (p ^ 3) p l) (by
    rw [hs_img p 3 _ hp h, hs_img p 3 _ hp h, sum_range_add]
    have h1 := blocks_p p (fun x => (x⁻¹) ^ 2) q
    rw [inv_pow_sum p 2 (by omega), smul_zero] at h1
    rw [h1, zero_add]
    apply sum_congr rfl
    intro j _
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add])
  rwa [show (3 : ℕ) - 1 = 2 from rfl] at this

theorem filt_p (p : ℕ) (g : ℕ → ZMod p) (hg : ∀ l : ℕ, (l : ZMod p) = 0 → g l = 0) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), g l = ∑ l ∈ range p, g l := by
  apply sum_filter_of_ne
  intro l _ hne hd
  exact hne (hg l ((ZMod.natCast_eq_zero_iff l p).mpr hd))

/-- The inner B-sum mod p^3, from the three weight-4 harmonic sums being 0 mod p. -/
theorem b_z3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (N : ℕ) (hN : 0 < N)
    (hA : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ = 0)
    (hB : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 = 0)
    (hC : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 = 0) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((p * N : ℕ) : ZMod (p ^ 3)) - ((j : ℕ) : ZMod (p ^ 3))) *
        ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 3)) *
        ((((j : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 =
      (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3))) *
        (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p) + (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 3) p) := by
  have := Fact.mk hp
  have h5 : 5 ≤ p := by omega
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have h : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have h3 := p_s3 p hp h7 1
  rw [mul_one] at h3
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, show (3 : ℕ) - 1 = 2 from rfl] at h4
  have hA3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) (by
      rw [map_sum, ← hA]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hh_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  have hB3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l) (by
      rw [map_sum, ← hB]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hs_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  have hC3 : (p : ZMod (p ^ 3)) ^ 2 * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2 = 0 := by
    have := kill1 p 3 hp (by norm_num) h (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2) (by
      rw [map_sum, ← hC]
      refine (sum_congr rfl (fun l hl => ?_)).trans (filt_p p _ (fun l hl => ?_))
      · rw [map_mul, map_pow, map_pow, cinv _ _ _ h (coprime_of_not_dvd hp (mem_filter.mp hl).2 3), hh_img p 3 l hp h]
      · rw [hl, ZMod.inv_zero]; ring)
    rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
  rw [filter_succ, sum_filter, sum_mul_blocks _ p N, sum_mul, Nat.cast_mul p N]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      2 * (((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - ((p * q + l : ℕ) : ZMod (p ^ 3))) *
        ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 3)) *
        ((((p * q + l : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3) =
      (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3)) *
        ((-2) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 +
          2 * (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 +
          2 * (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) +
          4 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 +
          (-6 * (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + (q : ZMod (p ^ 3)))) *
            (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4 +
          (-2 * (p : ZMod (p ^ 3)) ^ 2 * (N : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + 2 * (q : ZMod (p ^ 3)))) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) +
          ((p : ZMod (p ^ 3)) ^ 2 * (3 * (N : ZMod (p ^ 3)) ^ 2 - 2 * (N : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)))) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * hs (p ^ 3) p l) +
          (-(p : ZMod (p ^ 3)) ^ 2 * (N : ZMod (p ^ 3)) ^ 2) *
            ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l ^ 2)) := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp : l < p := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 3 l hp hnd
    have hd : (p * q + l - 1) / p = q := by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have hx : p * q + l - 1 + 1 = p * q + l := by omega
    have hc : ((p * q + l : ℕ) : ZMod (p ^ 3)) = ((l : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * q := by
      push_cast; ring
    have hk := k_cong3 p hp h5 N hN (p * q + l - 1)
    rw [hd, hx] at hk
    have hs1 := hh_shift3 p hp h5 q l
    have hs2 := hs_shift3 p hp h5 q l
    rw [hc, inv_add_nil3 _ _ hu (by rw [mul_pow, hz, zero_mul])]
    set H := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l)
    set S := hs (p ^ 3) p (p * q + l)
    set H0 := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l
    set S0 := hs (p ^ 3) p l
    set K := (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3))
    set Kc := ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 3))
    set v := (((l : ℕ) : ZMod (p ^ 3)))⁻¹
    set L := ((l : ℕ) : ZMod (p ^ 3))
    set P := (p : ZMod (p ^ 3))
    set n := (N : ZMod (p ^ 3))
    set Q := (q : ZMod (p ^ 3))
    linear_combination (P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3 * hk +
      K * ((P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3) *
        (-2 * n + n ^ 2 * (P * H + P * H0 - P ^ 2 * Q * S0)) * hs1 +
      K * ((P * n - (L + P * Q)) * (v - P * Q * v ^ 2 + (P * Q) ^ 2 * v ^ 3) ^ 3) * (-3 * n ^ 2) * hs2 -
      K * v ^ 2 * (1 - P * Q * v + P ^ 2 * Q ^ 2 * v ^ 2) ^ 3 *
        (2 - 2 * n * (P * H0 - P ^ 2 * Q * S0) + n ^ 2 * ((P * H0 - P ^ 2 * Q * S0) ^ 2 - 3 * P ^ 2 * S0)) * hu +
      K * (- 4 * n ^ 2 * Q * v ^ 3 * S0 + n ^ 3 * v ^ 3 * H0 ^ 2 - 2 * P * n ^ 3 * Q * v ^ 3 * H0 * S0 + P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 3 * S0 ^ 2 - 3 * n ^ 3 * v ^ 3 * S0 + 6 * n ^ 2 * Q * v ^ 4 * H0 + 3 * P * n ^ 2 * Q ^ 2 * v ^ 4 * S0 - 3 * P * n ^ 3 * Q * v ^ 4 * H0 ^ 2 + 6 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 4 * H0 * S0 - 3 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 4 * S0 ^ 2 + 9 * P * n ^ 3 * Q * v ^ 4 * S0 + 12 * n * Q ^ 2 * v ^ 5 - 12 * P * n ^ 2 * Q ^ 2 * v ^ 5 * H0 + 9 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 5 * S0 + 6 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 5 * H0 ^ 2 - 12 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 5 * H0 * S0 + 6 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 5 * S0 ^ 2 - 18 * P ^ 2 * n ^ 3 * Q ^ 2 * v ^ 5 * S0 - 14 * P * n * Q ^ 3 * v ^ 6 + 14 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 6 * H0 - 17 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 6 * S0 - 7 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 6 * H0 ^ 2 + 14 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 6 * H0 * S0 - 7 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 6 * S0 ^ 2 + 21 * P ^ 3 * n ^ 3 * Q ^ 3 * v ^ 6 * S0 + 12 * P ^ 2 * n * Q ^ 4 * v ^ 7 - 12 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 7 * H0 + 21 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 7 * S0 + 6 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 7 * H0 ^ 2 - 12 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 7 * H0 * S0 + 6 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 7 * S0 ^ 2 - 18 * P ^ 4 * n ^ 3 * Q ^ 4 * v ^ 7 * S0 - 6 * P ^ 3 * n * Q ^ 5 * v ^ 8 + 6 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 8 * H0 - 12 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 8 * S0 - 3 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 8 * H0 ^ 2 + 6 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 8 * H0 * S0 - 3 * P ^ 7 * n ^ 3 * Q ^ 7 * v ^ 8 * S0 ^ 2 + 9 * P ^ 5 * n ^ 3 * Q ^ 5 * v ^ 8 * S0 + 2 * P ^ 4 * n * Q ^ 6 * v ^ 9 - 2 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 9 * H0 + 5 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 9 * S0 + P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 9 * H0 ^ 2 - 2 * P ^ 7 * n ^ 3 * Q ^ 7 * v ^ 9 * H0 * S0 + P ^ 8 * n ^ 3 * Q ^ 8 * v ^ 9 * S0 ^ 2 - 3 * P ^ 6 * n ^ 3 * Q ^ 6 * v ^ 9 * S0 + 4 * n * Q ^ 2 * v ^ 3 * S0 + 2 * n ^ 2 * Q * v ^ 3 * H0 ^ 2 - 4 * P * n ^ 2 * Q ^ 2 * v ^ 3 * H0 * S0 + 2 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 3 * S0 ^ 2 + 6 * n * Q ^ 2 * v ^ 4 * H0 - 6 * P * n * Q ^ 3 * v ^ 4 * S0 - 3 * P * n ^ 2 * Q ^ 2 * v ^ 4 * H0 ^ 2 + 6 * P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 4 * H0 * S0 - 3 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 4 * S0 ^ 2 + 2 * Q ^ 3 * v ^ 5 - 2 * P * n * Q ^ 3 * v ^ 5 * H0 + 2 * P ^ 2 * n * Q ^ 4 * v ^ 5 * S0 + P ^ 2 * n ^ 2 * Q ^ 3 * v ^ 5 * H0 ^ 2 - 2 * P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 5 * H0 * S0 + P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 5 * S0 ^ 2 + 2 * P * Q ^ 4 * v ^ 6 - 2 * P ^ 2 * n * Q ^ 4 * v ^ 6 * H0 + 2 * P ^ 3 * n * Q ^ 5 * v ^ 6 * S0 + P ^ 3 * n ^ 2 * Q ^ 4 * v ^ 6 * H0 ^ 2 - 2 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 6 * H0 * S0 + P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 6 * S0 ^ 2 - 6 * P ^ 2 * Q ^ 5 * v ^ 7 + 6 * P ^ 3 * n * Q ^ 5 * v ^ 7 * H0 - 6 * P ^ 4 * n * Q ^ 6 * v ^ 7 * S0 - 3 * P ^ 4 * n ^ 2 * Q ^ 5 * v ^ 7 * H0 ^ 2 + 6 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 7 * H0 * S0 - 3 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 7 * S0 ^ 2 + 4 * P ^ 3 * Q ^ 6 * v ^ 8 - 4 * P ^ 4 * n * Q ^ 6 * v ^ 8 * H0 + 4 * P ^ 5 * n * Q ^ 7 * v ^ 8 * S0 + 2 * P ^ 5 * n ^ 2 * Q ^ 6 * v ^ 8 * H0 ^ 2 - 4 * P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 8 * H0 * S0 + 2 * P ^ 7 * n ^ 2 * Q ^ 8 * v ^ 8 * S0 ^ 2 - 2 * P ^ 4 * Q ^ 7 * v ^ 9 + 2 * P ^ 5 * n * Q ^ 7 * v ^ 9 * H0 - 2 * P ^ 6 * n * Q ^ 8 * v ^ 9 * S0 - P ^ 6 * n ^ 2 * Q ^ 7 * v ^ 9 * H0 ^ 2 + 2 * P ^ 7 * n ^ 2 * Q ^ 8 * v ^ 9 * H0 * S0 - P ^ 8 * n ^ 2 * Q ^ 9 * v ^ 9 * S0 ^ 2 + 2 * n ^ 2 * Q * v ^ 2 * H0 * S0 - P * n ^ 2 * Q ^ 2 * v ^ 2 * S0 ^ 2) * hz
  apply (two_unit p 3 hp h5).mul_left_cancel
  rw [mul_sum, sum_congr rfl key, ← mul_sum]
  simp only [sum_add_distrib, ← mul_sum]
  simp only [OMA.SisterKappa.hinvsq_def, OMA.SisterKappa.CC_def]
  rw [sum_add_distrib]
  linear_combination (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 3)) * (4 * (q : ZMod (p ^ 3)) * h3 -
    6 * (q : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + (q : ZMod (p ^ 3))) * h4 -
    2 * (N : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) + 2 * (q : ZMod (p ^ 3))) * hA3 +
    (3 * (N : ZMod (p ^ 3)) ^ 2 - 2 * (N : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) * hB3 -
    (N : ZMod (p ^ 3)) ^ 2 * hC3)

theorem b_sum5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hA : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 3 * ∑ i ∈ range l, (i : ZMod p)⁻¹ = 0)
    (hB : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ZMod p)⁻¹) ^ 2 = 0)
    (hC : ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ 2 * (∑ i ∈ range l, (i : ZMod p)⁻¹) ^ 2 = 0) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 3 * (N : ZMod (p ^ 5)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5))) *
        (-ν + (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p) := by
  have term : ∀ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose OMA.SisterKappa.tt_ex) (p * N) j : ℕ) : ZMod (p ^ 5)) = ((p * N : ℕ) : ZMod (p ^ 5)) ^ 2 *
        ((((p * N : ℕ) : ZMod (p ^ 5)) - ((j : ℕ) : ZMod (p ^ 5))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 5)) *
          ((((j : ℕ) : ZMod (p ^ 5)))⁻¹) ^ 3) := by
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu := unit_nat p 5 j hp hnd
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) (t_id (p * N) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast] at h
    simp only [OMA.SisterKappa.tt_def]
    set T := ((((p * N).choose j * (p * N - 1).choose j * (p * N + j - 1).choose j : ℕ)) : ZMod (p ^ 5))
    set J := ((j : ℕ) : ZMod (p ^ 5))
    linear_combination (J⁻¹) ^ 3 * h - T * (J ^ 2 * (J⁻¹) ^ 2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term, ← mul_sum]
  set X := ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * N : ℕ) : ZMod (p ^ 5)) - ((j : ℕ) : ZMod (p ^ 5))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 5)) *
          ((((j : ℕ) : ZMod (p ^ 5)))⁻¹) ^ 3) with hX
  set e := ∑ q ∈ range N, (((Classical.choose OMA.SisterKappa.kap_ex) N q : ℕ) : ZMod (p ^ 5)) with he
  have hmap : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))
        (e * (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) + (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 5) p)) := by
    rw [hX, he, map_mul, map_add, map_neg, map_mul, map_mul, map_natCast, map_natCast,
      h2_map p hp 5 3 (by norm_num), CC_map p hp 5 3 (by norm_num), map_sum, map_sum]
    simp only [map_natCast]
    rw [← b_z3 p hp h7 N hN hA hB hC]
    apply sum_congr rfl
    intro j hj
    rw [map_mul, map_mul, map_sub, map_natCast, map_natCast, map_natCast, map_pow,
      cast_inv p 5 3 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl := lift p 5 3 hp (by norm_num) X _ hmap
  rw [show (5 : ℕ) - 3 = 2 from rfl] at hl
  have hpn : ((p * N : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5)) := by push_cast; ring
  linear_combination (((p * N : ℕ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * (N : ZMod (p ^ 5))) * X * hpn +
    (N : ZMod (p ^ 5)) ^ 2 * hl - (N : ZMod (p ^ 5)) ^ 2 * (p : ZMod (p ^ 5)) ^ 2 * e * hν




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



theorem tele {R : Type*} [CommRing R] (a : ℕ → R) (x : R) (m : ℕ) :
    ∑ k ∈ range m, x * (∏ j ∈ range k, (1 - x * a j)) * a k = 1 - ∏ j ∈ range m, (1 - x * a j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, prod_range_succ]; ring

theorem pascal {R : Type*} [CommRing R] (a : ℕ → R) (x : R) (k : ℕ)
    (hu : ∀ j, j < k + 1 → ((j + 1 : ℕ) : R) * a j = 1) :
    ∏ j ∈ range (k + 1), (1 - (x + 1) * a j) =
      ∏ j ∈ range (k + 1), (1 - x * a j) - ∏ j ∈ range k, (1 - x * a j) := by
  have h1 : ∀ j ∈ range (k + 1), 1 - (x + 1) * a j = ((j : R) - x) * a j := by
    intro j hj
    have := hu j (mem_range.mp hj)
    push_cast at this
    linear_combination (-1 : R) * this
  have h2 : ∀ j ∈ range k, 1 - x * a j = ((j : R) + 1 - x) * a j := by
    intro j hj
    have := hu j (by have := mem_range.mp hj; omega)
    push_cast at this
    linear_combination (-1 : R) * this
  rw [prod_congr rfl h1, prod_range_succ (fun j => 1 - x * a j), prod_congr rfl h2, prod_mul_distrib,
    prod_mul_distrib, prod_range_succ' (fun j => ((j : R) - x)), prod_range_succ a]
  push_cast
  ring

theorem idAB {R : Type*} [CommRing R] (a : ℕ → R) : ∀ n : ℕ, (∀ j, j < n → ((j + 1 : ℕ) : R) * a j = 1) →
    (∑ k ∈ range n, (∏ j ∈ range (k + 1), (1 - ((n : R) + 1) * a j)) * a k = -∑ j ∈ range n, a j) ∧
    (∑ k ∈ range n, (∏ j ∈ range (k + 1), (1 - ((n : R) + 1) * a j)) * a k ^ 2 =
      -∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * a m)
  | 0 => fun _ => by simp
  | n + 1 => fun hu => by
    obtain ⟨ihA, ihB⟩ := idAB a n (fun j hj => hu j (by omega))
    have hcast : ((n + 1 : ℕ) : R) + 1 = ((n : R) + 1) + 1 := by push_cast; ring
    rw [hcast]
    set x : R := (n : R) + 1 with hx
    have hpas : ∀ k ∈ range (n + 1), ∏ j ∈ range (k + 1), (1 - (x + 1) * a j) =
        ∏ j ∈ range (k + 1), (1 - x * a j) - ∏ j ∈ range k, (1 - x * a j) :=
      fun k hk => pascal a x k (fun j hj => hu j (by have := mem_range.mp hk; omega))
    have hun : x * a n = 1 := by
      have := hu n (by omega); push_cast at this; rw [hx]; linear_combination this
    have hzero : ∏ j ∈ range (n + 1), (1 - x * a j) = 0 := by
      rw [prod_range_succ, hun, sub_self, mul_zero]
    have ht := tele a x (n + 1)
    rw [hzero, sub_zero] at ht
    have hS0 : ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k = a n := by
      have h1 : x * ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k = 1 := by
        rw [mul_sum]; exact Eq.trans (sum_congr rfl (fun k _ => by ring)) ht
      calc _ = (x * a n) * ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k := by rw [hun, one_mul]
        _ = a n * (x * ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k) := by ring
        _ = a n := by rw [h1, mul_one]
    have hA1 : ∑ k ∈ range (n + 1), (∏ j ∈ range (k + 1), (1 - x * a j)) * a k = -∑ j ∈ range n, a j := by
      rw [sum_range_succ, ihA, hzero, zero_mul, add_zero]
    have e1 : ∀ e : ℕ, ∑ k ∈ range (n + 1), (∏ j ∈ range (k + 1), (1 - (x + 1) * a j)) * a k ^ e =
        ∑ k ∈ range (n + 1), (∏ j ∈ range (k + 1), (1 - x * a j)) * a k ^ e -
          ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k ^ e := by
      intro e; rw [← sum_sub_distrib]; exact sum_congr rfl (fun k hk => by rw [hpas k hk]; ring)
    have hS2 : ∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k ^ 2 =
        a n * (∑ k ∈ range (n + 1), (∏ j ∈ range k, (1 - x * a j)) * a k -
          ∑ k ∈ range (n + 1), (∏ j ∈ range (k + 1), (1 - x * a j)) * a k) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [prod_range_succ]
      linear_combination (-(∏ j ∈ range k, (1 - x * a j)) * a k ^ 2) * hun
    constructor
    · have h := e1 1
      simp only [pow_one] at h
      rw [h, hA1, hS0, sum_range_succ a]; ring
    · rw [e1 2, hS2, hS0, hA1, sum_range_succ (fun k => (∏ j ∈ range (k + 1), (1 - x * a j)) * a k ^ 2), ihB, hzero,
        sum_range_succ (fun m => (∑ j ∈ range (m + 1), a j) * a m), sum_range_succ a]
      ring

theorem expand3 {R : Type*} [CommRing R] (a : ℕ → R) (x : R) : ∀ k : ℕ, ∃ r : R,
    ∏ j ∈ range k, (1 - x * a j) = 1 - x * ∑ j ∈ range k, a j +
      x ^ 2 * ∑ m ∈ range k, (∑ j ∈ range m, a j) * a m + x ^ 3 * r
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := expand3 a x k
    refine ⟨r * (1 - x * a k) - (∑ m ∈ range k, (∑ j ∈ range m, a j) * a m) * a k, ?_⟩
    rw [prod_range_succ, hr, sum_range_succ a, sum_range_succ (fun m => (∑ j ∈ range m, a j) * a m)]
    ring

theorem sq_sum_id {R : Type*} [CommRing R] (a : ℕ → R) : ∀ n : ℕ,
    2 * ∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * a m = (∑ j ∈ range n, a j) ^ 2 + ∑ j ∈ range n, a j ^ 2
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ (fun m => (∑ j ∈ range (m + 1), a j) * a m), mul_add, sq_sum_id a n,
      sum_range_succ (fun j => a j ^ 2), sum_range_succ a]
    ring

theorem sq_sum_strict {R : Type*} [CommRing R] (a : ℕ → R) : ∀ n : ℕ,
    2 * ∑ m ∈ range n, (∑ j ∈ range m, a j) * a m = (∑ j ∈ range n, a j) ^ 2 - ∑ j ∈ range n, a j ^ 2
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ (fun m => (∑ j ∈ range m, a j) * a m), mul_add, sq_sum_strict a n,
      sum_range_succ (fun j => a j ^ 2), sum_range_succ a]
    ring

theorem key_gen {R : Type*} [CommRing R] (a : ℕ → R) (N : ℕ) (hu : ∀ j, j < N → ((j + 1 : ℕ) : R) * a j = 1)
    (x : R) (hx : (N : R) + 1 = x) : ∃ Z : R,
    2 * ∑ j ∈ range N, a j ^ 2 - 2 * x * ∑ k ∈ range N, (∑ j ∈ range (k + 1), a j) * a k ^ 2 +
      2 * x ^ 2 * ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, a j) * a m) * a k ^ 2 + x ^ 3 * Z =
      -((∑ j ∈ range N, a j) ^ 2 + ∑ j ∈ range N, a j ^ 2) := by
  have hB := (idAB a N hu).2
  rw [hx] at hB
  choose r hr using expand3 a x
  simp only [hr] at hB
  have hS := sq_sum_id a N
  refine ⟨2 * ∑ k ∈ range N, r (k + 1) * a k ^ 2, ?_⟩
  have hsplit : ∑ k ∈ range N, (1 - x * ∑ j ∈ range (k + 1), a j +
      x ^ 2 * ∑ m ∈ range (k + 1), (∑ j ∈ range m, a j) * a m + x ^ 3 * r (k + 1)) * a k ^ 2 =
      ∑ k ∈ range N, a k ^ 2 - x * ∑ k ∈ range N, (∑ j ∈ range (k + 1), a j) * a k ^ 2 +
      x ^ 2 * ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, a j) * a m) * a k ^ 2 +
      x ^ 3 * ∑ k ∈ range N, r (k + 1) * a k ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rw [hsplit] at hB
  linear_combination 2 * hB - hS

theorem Y_id {R : Type*} [CommRing R] (c : ℕ → R) (hc : c 0 = 0) (N : ℕ) :
    2 * ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, c (j + 1)) * c (m + 1)) * c (k + 1) ^ 2 =
      ∑ l ∈ range (N + 1), c l ^ 2 * (∑ i ∈ range l, c i) ^ 2 -
        ∑ l ∈ range (N + 1), c l ^ 2 * ∑ i ∈ range l, c i ^ 2 +
        2 * ∑ l ∈ range (N + 1), c l ^ 3 * ∑ i ∈ range l, c i := by
  rw [sum_range_succ' (fun l => c l ^ 2 * (∑ i ∈ range l, c i) ^ 2),
    sum_range_succ' (fun l => c l ^ 2 * ∑ i ∈ range l, c i ^ 2),
    sum_range_succ' (fun l => c l ^ 3 * ∑ i ∈ range l, c i), hc]
  simp only [sum_range_zero, zero_pow two_ne_zero, zero_pow three_ne_zero, zero_mul, add_zero]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  have e1 : ∑ i ∈ range (k + 1), c i = ∑ j ∈ range k, c (j + 1) := by rw [sum_range_succ', hc, add_zero]
  have e2 : ∑ i ∈ range (k + 1), c i ^ 2 = ∑ j ∈ range k, c (j + 1) ^ 2 := by
    rw [sum_range_succ' (fun i => c i ^ 2), hc, zero_pow two_ne_zero, add_zero]
  have e3 := sq_sum_strict (fun j => c (j + 1)) k
  rw [e1, e2, sum_range_succ (fun m => (∑ j ∈ range m, c (j + 1)) * c (m + 1))]
  linear_combination c (k + 1) ^ 2 * e3

theorem lift_m (m n : ℕ) [NeZero n] (h : m ∣ n) (x : ZMod n)
    (hx : ZMod.castHom h (ZMod m) x = 0) : ∃ w : ZMod n, x = (m : ZMod n) * w := by
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, by rw [hc]; push_cast; ring⟩

theorem cinv (m n j : ℕ) (h : m ∣ n) (hu : ((j : ℕ) : ZMod n) * ((j : ℕ) : ZMod n)⁻¹ = 1) :
    ZMod.castHom h (ZMod m) (((j : ℕ) : ZMod n)⁻¹) = ((j : ℕ) : ZMod m)⁻¹ := by
  have h1 := congrArg (ZMod.castHom h (ZMod m)) hu
  rw [map_mul, map_one, map_natCast] at h1
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h1).symm

theorem uE (p E j : ℕ) (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p) :
    ((j : ℕ) : ZMod (p ^ E)) * ((j : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one j (Nat.Coprime.pow_right E
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => absurd (Nat.le_of_dvd hj0 h) (by omega))).symm)

theorem hfilt (p L : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hL : L ≤ p) (h0 : f 0 = 0) :
    ∑ l ∈ (range L).filter (fun l => ¬ p ∣ l), f l = ∑ l ∈ range L, f l := by
  apply sum_filter_of_ne
  intro l hl hne hd
  have hl' := mem_range.mp hl
  rcases Nat.eq_zero_or_pos l with h | h
  · exact hne (by rw [h, h0])
  · exact absurd (Nat.le_of_dvd h hd) (by omega)

theorem Ycast {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℕ → R) (N : ℕ) :
    φ (∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, a j) * a m) * a k ^ 2) =
      ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, φ (a j)) * φ (a m)) * φ (a k) ^ 2 := by
  simp only [map_sum, map_mul, map_pow]

theorem Ycongr {R : Type*} [CommRing R] (a b : ℕ → R) (N : ℕ) (h : ∀ j, j < N → a j = b j) :
    ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, a j) * a m) * a k ^ 2 =
      ∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m, b j) * b m) * b k ^ 2 := by
  refine sum_congr rfl (fun k hk => ?_)
  have hk' := mem_range.mp hk
  rw [h k hk']
  congr 1
  refine sum_congr rfl (fun m hm => ?_)
  have hm' := mem_range.mp hm
  rw [h m (by omega)]
  congr 1
  exact sum_congr rfl (fun j hj => h j (by have := mem_range.mp hj; omega))

theorem shift0 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h0 : f 0 = 0) (N : ℕ) :
    ∑ l ∈ range (N + 1), f l = ∑ j ∈ range N, f (j + 1) := by
  rw [sum_range_succ', h0, add_zero]

theorem h2_full : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    (p : ZMod (p ^ 5)) ^ 3 * (2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) - 3 * ν) = 0 := by
  intro p hp h7 ν hν
  have hNZ : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hF : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, hpN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  have hrp : range p = range (N + 1) := by rw [hpN]
  have hz : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu5 : ∀ j, j < N → ((j + 1 : ℕ) : ZMod (p ^ 5)) * (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹) = 1 :=
    fun j hj => uE p 5 (j + 1) hp (by omega) (by omega)
  have hxp : ((N : ℕ) : ZMod (p ^ 5)) + 1 = (p : ZMod (p ^ 5)) := by
    have : ((N + 1 : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by rw [← hpN]
    push_cast at this; exact this
  obtain ⟨Z, hK⟩ := key_gen (fun j : ℕ => (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) N hu5 _ hxp
  have eQ : ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 =
      ∑ j ∈ range N, (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by
    rw [hfilt p p (fun l => (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) le_rfl (by simp [ZMod.inv_zero]), hrp,
      shift0 (fun l => (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) (by simp [ZMod.inv_zero])]
  have inner : ∀ l ∈ range p, (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
      ∑ i ∈ (range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹ =
      (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ℕ) : ZMod (p ^ 5))⁻¹ := by
    intro l hl
    rw [hfilt p l (fun i => ((i : ℕ) : ZMod (p ^ 5))⁻¹) (le_of_lt (mem_range.mp hl)) (by simp [ZMod.inv_zero])]
  have eC : ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
      ∑ i ∈ (range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹) =
      ∑ k ∈ range N, (∑ j ∈ range (k + 1), (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) * (((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by
    rw [hfilt p p _ le_rfl (by simp [ZMod.inv_zero]), sum_congr rfl inner, hrp,
      shift0 (fun l => (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ range l, ((i : ℕ) : ZMod (p ^ 5))⁻¹) (by simp [ZMod.inv_zero])]
    refine sum_congr rfl (fun k _ => ?_)
    rw [shift0 (fun i => ((i : ℕ) : ZMod (p ^ 5))⁻¹) (by simp [ZMod.inv_zero]) k, sum_range_succ (fun j => (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹))]
    ring
  rw [eQ] at hν
  rw [eC]
  -- Wolstenholme mod p^2
  have h25 : p ^ 2 ∣ p ^ 5 := pow_dvd_pow p (by norm_num)
  have hwc : ZMod.castHom h25 (ZMod (p ^ 2)) (∑ j ∈ range N, (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) = 0 := by
    rw [map_sum, sum_congr rfl (fun j hj => cinv (p ^ 2) (p ^ 5) (j + 1) h25 (hu5 j (mem_range.mp hj)))]
    have hw := inv_block2 p hp (by omega) 1
    rw [mul_one, hfilt p p (fun i => ((i : ℕ) : ZMod (p ^ 2))⁻¹) le_rfl (by simp [ZMod.inv_zero]), hrp,
      shift0 (fun i => ((i : ℕ) : ZMod (p ^ 2))⁻¹) (by simp [ZMod.inv_zero])] at hw
    exact hw
  obtain ⟨w, hw⟩ := lift_m (p ^ 2) (p ^ 5) h25 _ hwc
  rw [Nat.cast_pow] at hw
  -- the depth-3 sum vanishes mod p
  have h15 : p ∣ p ^ 5 := dvd_pow_self p (by norm_num)
  have hYc : ZMod.castHom h15 (ZMod p) (∑ k ∈ range N, (∑ m ∈ range (k + 1), (∑ j ∈ range m,
      (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) * (((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) * (((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) = 0 := by
    rw [Ycast, Ycongr _ (fun j => (((j + 1 : ℕ) : ZMod p)⁻¹)) N
      (fun j hj => cinv p (p ^ 5) (j + 1) h15 (hu5 j hj))]
    have hY := Y_id (fun l => ((l : ℕ) : ZMod p)⁻¹) (by simp) N
    rw [← hrp, w4_C p hp h7, w4_B p hp h7, w4_A p hp h7] at hY
    have h2 : (2 : ZMod p) ≠ 0 := two_ne p hp h7
    rw [sub_zero, mul_zero, add_zero] at hY
    exact (mul_eq_zero.mp hY).resolve_left h2
  obtain ⟨y, hy⟩ := lift_m p (p ^ 5) h15 _ hYc
  linear_combination (-(p : ZMod (p ^ 5)) ^ 2) * hK + 3 * (p : ZMod (p ^ 5)) ^ 2 * hν + 2 * (p : ZMod (p ^ 5)) ^ 4 * hy +
    (p : ZMod (p ^ 5)) ^ 2 * ((∑ j ∈ range N, (((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) + (p : ZMod (p ^ 5)) ^ 2 * w) * hw +
    (2 * y + Z + (p : ZMod (p ^ 5)) * w ^ 2) * hz

end OMA.P726H2

end

-- ===== from P726D.lean =====
section

namespace OMA.P726D

open OMA.S_oeis_a362726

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


theorem term {R : Type*} [CommRing R] (P s sg z w b b1 g g1 e e1 G0 Gm B0 Bm C : R) (hP3 : P ^ 3 = 0)
    (hz : (P - s) * z = 1) (hC : 5 * C = B0 + 2 * Bm) (hw : 5 * w = 1)
    (hB0 : B0 = sg * (b - P * g + P ^ 2 * e)) (hBm : Bm = -(sg * (b1 - P * g1 + P ^ 2 * e1)))
    (hG0 : P ^ 2 * G0 = -(sg * P ^ 2 * g)) (hGm : P ^ 2 * Gm = sg * P ^ 2 * g1) :
    P * (b * B0) + P * (10 * (s ^ 2 * b * (z * C)) - 5 * P * (s ^ 2 * b * (z * (w * (G0 + 2 * Gm) - z * C)) + s * (2 * b + s * g) * (z * C))) =
      P * (sg * (-(2 * s - 1) * b ^ 2 + P * (b ^ 2 + (2 * s - 1) * b * g))) +
      P * (sg * (4 * s * b * b1 - 2 * P * (b * b1 + s * b * g1 + s * g * b1))) := by
  have k2 : P ^ 2 * s * z = -P ^ 2 := by linear_combination (-P ^ 2) * hz + z * hP3
  have k4 : P ^ 2 * s ^ 2 * z = -(P ^ 2 * s) := by linear_combination s * k2
  have k1 : P * s ^ 2 * z = -(P * s) - P ^ 2 := by linear_combination (-P * s) * hz + k2
  have k3 : P ^ 2 * s ^ 2 * z ^ 2 = P ^ 2 := by linear_combination (s * z - 1) * k2
  linear_combination (P * s * z * (P * b * s * z - 2 * P * b - P * g * s + 2 * b * s)) * hC +
    (P * (P * b * s ^ 2 * z ^ 2 - 2 * P * b * s * z - P * g * s ^ 2 * z + 2 * b * s ^ 2 * z + b)) * hB0 +
    (2 * P * s * z * (P * b * s * z - 2 * P * b - P * g * s + 2 * b * s)) * hBm +
    (-P ^ 2 * b * s ^ 2 * z * (G0 + 2 * Gm)) * hw + (-b * s ^ 2 * z) * hG0 + (-2 * b * s ^ 2 * z) * hGm +
    (b * sg * (P ^ 2 * e - 2 * P ^ 2 * e1 - P * g + 2 * P * g1 + b - 2 * b1)) * k3 +
    (sg * (-P ^ 2 * e * g + 2 * P ^ 2 * e1 * g + 2 * P * b * e - 4 * P * b * e1 + P * g ^ 2 - 2 * P * g * g1 - 2 * b * g + 2 * b * g1 + 2 * b1 * g)) * k4 +
    (-2 * b * sg * (P ^ 2 * e - 2 * P ^ 2 * e1 - P * g + 2 * P * g1 + b - 2 * b1)) * k2 +
    (2 * b * sg * (b - 2 * b1)) * k1 +
    (-sg * (-3 * P * b * e + 6 * P * b * e1 - P * e * g * s + 2 * P * e1 * g * s + 2 * b * e * s - b * e - 4 * b * e1 * s + 3 * b * g - 6 * b * g1 + g ^ 2 * s - 2 * g * g1 * s)) * hP3

theorem pairP {R : Type*} [CommRing R] (P sg sgp s s2 b g e Bp Gp : R) (hP3 : P ^ 3 = 0) (hs : sg ^ 2 = 1)
    (hsp : sgp = sg) (hs2 : s2 + s = P + 1) (hB : Bp = sg * (b - P * g + P ^ 2 * e)) (hG : P ^ 2 * Gp = -(sg * P ^ 2 * g)) :
    P * (sg * (-(2 * s - 1) * b ^ 2 + P * (b ^ 2 + (2 * s - 1) * b * g)) +
      sgp * (-(2 * s2 - 1) * Bp ^ 2 + P * (Bp ^ 2 + (2 * s2 - 1) * Bp * Gp))) = 0 := by
  rw [hsp]
  linear_combination (-2 * Bp * P * sg * (Bp - Gp * P)) * hs2 +
    (P * sg * (-Bp * P + 2 * Bp * s - Bp + 2 * Gp * P ^ 2 - 2 * Gp * P * s + Gp * P - P ^ 3 * e * sg + 2 * P ^ 2 * e * s * sg - P ^ 2 * e * sg + P ^ 2 * g * sg - P * b * sg - 2 * P * g * s * sg + P * g * sg + 2 * b * s * sg - b * sg)) * hB +
    (-sg ^ 2 * (-2 * P + 2 * s - 1) * (P ^ 2 * e - P * g + b)) * hG +
    (sg ^ 3 * (-P ^ 3 * e ^ 2 + 2 * P ^ 2 * e ^ 2 * s - P ^ 2 * e ^ 2 - 2 * P * b * e - 2 * P * e * g * s + P * e * g + P * g ^ 2 + 4 * b * e * s - 2 * b * e)) * hP3 +
    (P * b * sg * (-P * b - 2 * P * g * s + P * g + 2 * b * s - b)) * hs

theorem pairM {R : Type*} [CommRing R] (P sg sgp s s2 b b1 g g1 e e1 B B1 G G1 : R) (hP3 : P ^ 3 = 0) (hs : sg ^ 2 = 1)
    (hsp : sgp = -sg) (hs2 : s2 + s = P) (hB : B = -(sg * (b1 - P * g1 + P ^ 2 * e1))) (hB1 : B1 = sg * (b - P * g + P ^ 2 * e))
    (hG : P ^ 2 * G = sg * P ^ 2 * g1) (hG1 : P ^ 2 * G1 = -(sg * P ^ 2 * g)) :
    P * (sg * (4 * s * b * b1 - 2 * P * (b * b1 + s * b * g1 + s * g * b1)) +
      sgp * (4 * s2 * B * B1 - 2 * P * (B * B1 + s2 * B * G1 + s2 * G * B1))) = 0 := by
  subst hsp
  linear_combination (-2 * P * sg * (2 * B * B1 - B * G1 * P - B1 * G * P)) * hs2 +
    (2 * P * sg * (-B1 * P + 2 * B1 * s + G1 * P ^ 2 - G1 * P * s)) * hB +
    (-2 * P * sg * (-G * P ^ 2 + G * P * s - P ^ 3 * e1 * sg + 2 * P ^ 2 * e1 * s * sg + P ^ 2 * g1 * sg - P * b1 * sg - 2 * P * g1 * s * sg + 2 * b1 * s * sg)) * hB1 +
    (-2 * sg ^ 2 * (-P + s) * (P ^ 2 * e - P * g + b)) * hG +
    (2 * sg ^ 2 * (-P + s) * (P ^ 2 * e1 - P * g1 + b1)) * hG1 +
    (-2 * sg ^ 3 * (-P ^ 3 * e * e1 + 2 * P ^ 2 * e * e1 * s - P * b * e1 - P * b1 * e - P * e * g1 * s - P * e1 * g * s + P * g * g1 + 2 * b * e1 * s + 2 * b1 * e * s)) * hP3 +
    (-2 * P * sg * (-P * b * b1 - P * b * g1 * s - P * b1 * g * s + 2 * b * b1 * s)) * hs

theorem hgref {R : Type*} [CommRing R] (P sg B G b g e E : R) (hP3 : P ^ 3 = 0) (hs : sg ^ 2 = 1)
    (hB : B = sg * (b - P * g + P ^ 2 * e)) (hbp : b = sg * (B - P * G + P ^ 2 * E)) :
    P ^ 2 * G = -(sg * P ^ 2 * g) := by
  linear_combination (sg * P) * hbp + (P * sg ^ 2) * hB + (sg ^ 2 * (E + e * sg)) * hP3 + (P * (-G * P - P * g * sg + b * sg)) * hs

theorem parity {R : Type*} [CommRing R] (N : ℕ) (hN : (-1 : R) ^ N = 1) :
    ∀ t, t ≤ N → (-1 : R) ^ (N - t) = (-1) ^ t := by
  intro t ht
  have hsq : ((-1 : R) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e0 := pow_add (-1 : R) (N - t) t
  rw [Nat.sub_add_cancel ht, hN] at e0
  linear_combination (-((-1 : R) ^ (N - t))) * hsq + (-((-1 : R) ^ t)) * e0

theorem reflg {R : Type*} [CommRing R] (P : R) (N : ℕ) (b g e : ℕ → R) (hP3 : P ^ 3 = 0) (hN : (-1 : R) ^ N = 1)
    (hb : ∀ t, t ≤ N → b (N - t) = (-1) ^ t * (b t - P * g t + P ^ 2 * e t)) :
    ∀ t, t ≤ N → P ^ 2 * g (N - t) = -((-1 : R) ^ t * P ^ 2 * g t) := by
  intro t ht
  have hsq : ((-1 : R) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h2 := hb (N - t) (Nat.sub_le N t)
  rw [Nat.sub_sub_self ht, parity N hN t ht] at h2
  exact hgref P ((-1 : R) ^ t) (b (N - t)) (g (N - t)) (b t) (g t) (e t) (e (N - t)) hP3 hsq (hb t ht) h2

theorem core {R : Type*} [CommRing R] (P w2 : R) (N : ℕ) (b g e : ℕ → R) (hP3 : P ^ 3 = 0) (hNP : (N : R) + 1 = P)
    (hN : (-1 : R) ^ N = 1) (hw2 : 2 * w2 = 1)
    (hb : ∀ t, t ≤ N → b (N - t) = (-1) ^ t * (b t - P * g t + P ^ 2 * e t)) :
    P * ∑ t ∈ Finset.range (N + 1), (-1 : R) ^ t * (-(2 * ((t : R) + 1) - 1) * b t ^ 2 + P * (b t ^ 2 + (2 * ((t : R) + 1) - 1) * b t * g t)) = 0 ∧
    P * ∑ t ∈ Finset.range N, (-1 : R) ^ t * (4 * ((t : R) + 1) * b t * b (t + 1) - 2 * P * (b t * b (t + 1) + ((t : R) + 1) * b t * g (t + 1) + ((t : R) + 1) * g t * b (t + 1))) = 0 := by
  have hsq : ∀ n, ((-1 : R) ^ n) ^ 2 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hgr := reflg P N b g e hP3 hN hb
  constructor
  · set F : ℕ → R := fun t => (-1 : R) ^ t * (-(2 * ((t : R) + 1) - 1) * b t ^ 2 + P * (b t ^ 2 + (2 * ((t : R) + 1) - 1) * b t * g t)) with hF
    have key : ∀ t ∈ Finset.range (N + 1), P * (F t + F (N + 1 - 1 - t)) = 0 := by
      intro t ht
      have ht' : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [show N + 1 - 1 - t = N - t by omega]
      simp only [hF]
      have hc : ((N - t : ℕ) : R) + 1 + ((t : R) + 1) = P + 1 := by
        rw [Nat.cast_sub ht']; linear_combination hNP
      exact pairP P ((-1 : R) ^ t) ((-1 : R) ^ (N - t)) ((t : R) + 1) (((N - t : ℕ) : R) + 1) (b t) (g t) (e t) (b (N - t)) (g (N - t))
        hP3 (hsq t) (parity N hN t ht') hc (hb t ht') (hgr t ht')
    have h2 : (2 : R) * (P * ∑ t ∈ Finset.range (N + 1), F t) = 0 := by
      have hr := Finset.sum_range_reflect F (N + 1)
      have e1 : (2 : R) * (P * ∑ t ∈ Finset.range (N + 1), F t) = ∑ t ∈ Finset.range (N + 1), P * (F t + F (N + 1 - 1 - t)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hr]; ring
      rw [e1]
      exact Finset.sum_eq_zero key
    linear_combination w2 * h2 - (P * ∑ t ∈ Finset.range (N + 1), F t) * hw2
  · set F : ℕ → R := fun t => (-1 : R) ^ t * (4 * ((t : R) + 1) * b t * b (t + 1) - 2 * P * (b t * b (t + 1) + ((t : R) + 1) * b t * g (t + 1) + ((t : R) + 1) * g t * b (t + 1))) with hF
    have key : ∀ t ∈ Finset.range N, P * (F t + F (N - 1 - t)) = 0 := by
      intro t ht
      have ht' : t < N := Finset.mem_range.mp ht
      simp only [hF]
      rw [show N - 1 - t + 1 = N - t by omega, show N - 1 - t = N - (t + 1) by omega]
      have hc : ((N - (t + 1) : ℕ) : R) + 1 + ((t : R) + 1) = P := by
        rw [Nat.cast_sub (by omega : t + 1 ≤ N)]; push_cast; linear_combination hNP
      have hsp : (-1 : R) ^ (N - (t + 1)) = -(-1 : R) ^ t := by
        rw [parity N hN (t + 1) (by omega), pow_succ]; ring
      have hB : b (N - (t + 1)) = -((-1 : R) ^ t * (b (t + 1) - P * g (t + 1) + P ^ 2 * e (t + 1))) := by
        rw [hb (t + 1) (by omega), pow_succ]; ring
      have hG : P ^ 2 * g (N - (t + 1)) = (-1 : R) ^ t * P ^ 2 * g (t + 1) := by
        rw [hgr (t + 1) (by omega), pow_succ]; ring
      exact pairM P ((-1 : R) ^ t) ((-1 : R) ^ (N - (t + 1))) ((t : R) + 1) (((N - (t + 1) : ℕ) : R) + 1) (b t) (b (t + 1)) (g t) (g (t + 1))
        (e t) (e (t + 1)) (b (N - (t + 1))) (b (N - t)) (g (N - (t + 1))) (g (N - t))
        hP3 (hsq t) hsp hc hB (hb t ht'.le) hG (hgr t ht'.le)
    have h2 : (2 : R) * (P * ∑ t ∈ Finset.range N, F t) = 0 := by
      have hr := Finset.sum_range_reflect F N
      have e1 : (2 : R) * (P * ∑ t ∈ Finset.range N, F t) = ∑ t ∈ Finset.range N, P * (F t + F (N - 1 - t)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hr]; ring
      rw [e1]
      exact Finset.sum_eq_zero key
    linear_combination w2 * h2 - (P * ∑ t ∈ Finset.range N, F t) * hw2

theorem assemble {R : Type*} [CommRing R] (P aN : R) (n : ℕ) (a x y z F G : ℕ → R)
    (hT : ∀ t ∈ Finset.range n, P * a t + P * (10 * x t - 5 * P * (y t + z t)) = P * F t + P * G t)
    (hF : P * ∑ t ∈ Finset.range n, F t + P * ∑ t ∈ Finset.range n, G t + (P * aN - P ^ 2) = 0) :
    P * (∑ t ∈ Finset.range n, a t + aN - P + 10 * ∑ t ∈ Finset.range n, x t -
      5 * P * (∑ t ∈ Finset.range n, y t + ∑ t ∈ Finset.range n, z t)) = 0 := by
  have e1 : ∑ t ∈ Finset.range n, (P * a t + P * (10 * x t - 5 * P * (y t + z t))) =
      P * ∑ t ∈ Finset.range n, a t + 10 * P * ∑ t ∈ Finset.range n, x t - 5 * P ^ 2 * ∑ t ∈ Finset.range n, y t -
        5 * P ^ 2 * ∑ t ∈ Finset.range n, z t := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have e2 : ∑ t ∈ Finset.range n, (P * F t + P * G t) = P * ∑ t ∈ Finset.range n, F t + P * ∑ t ∈ Finset.range n, G t := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hT, e2] at e1
  linear_combination hF - e1

theorem d_proof : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3
  intro p hp h7 q B b g1 hg1z hg1o hg1 i c h u v S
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
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := bpm1 p hp h7
  have hp3 := pcube p
  obtain ⟨e, he⟩ : ∃ e : ℕ → ZMod (p ^ 3), ∀ k, e k = Classical.choose OMA.SisterS2Lemmas.G2_ex p k - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p k :=
    ⟨_, fun _ => rfl⟩
  have hsq : ∀ n, ((-1 : ZMod (p ^ 3)) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hb : ∀ t, t ≤ p - 1 → b (p - 1 - t) = (-1) ^ t * (b t - (p : ZMod (p ^ 3)) * g1 t + (p : ZMod (p ^ 3)) ^ 2 * e t) := by
    intro t ht
    have r := refl3 p hp h7 hb1 t (by omega)
    rw [← hbb, ← hbb, ← hG1] at r
    linear_combination (-((-1 : ZMod (p ^ 3)) ^ t)) * r - b (p - 1 - t) * hsq t - ((-1 : ZMod (p ^ 3)) ^ t * (p : ZMod (p ^ 3)) ^ 2) * he t
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hNe : (-1 : ZMod (p ^ 3)) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
  have hNP : (((p - 1 : ℕ) : ZMod (p ^ 3))) + 1 = (p : ZMod (p ^ 3)) := by
    rw [Nat.cast_sub hp.one_lt.le]; ring
  have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
  push_cast at h2u
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  have hgr := reflg (p : ZMod (p ^ 3)) (p - 1) b g1 e hp3 hNe hb
  obtain ⟨h1c, h2c⟩ := core (p : ZMod (p ^ 3)) 2⁻¹ (p - 1) b g1 e hp3 hNP hNe h2u hb
  have hS : ∀ f g, S f g = ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t) := fun _ _ => rfl
  have hr : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
  simp only [S]
  rw [hr, Finset.sum_range_succ]
  refine assemble (p : ZMod (p ^ 3)) _ (p - 1) _ _ _ _
    (fun t => (-1 : ZMod (p ^ 3)) ^ t * (-(2 * ((t : ZMod (p ^ 3)) + 1) - 1) * b t ^ 2 + (p : ZMod (p ^ 3)) * (b t ^ 2 + (2 * ((t : ZMod (p ^ 3)) + 1) - 1) * b t * g1 t)))
    (fun t => (-1 : ZMod (p ^ 3)) ^ t * (4 * ((t : ZMod (p ^ 3)) + 1) * b t * b (t + 1) - 2 * (p : ZMod (p ^ 3)) * (b t * b (t + 1) + ((t : ZMod (p ^ 3)) + 1) * b t * g1 (t + 1) + ((t : ZMod (p ^ 3)) + 1) * g1 t * b (t + 1))))
    ?_ ?_
  · intro t ht
    have ht' : t < p - 1 := Finset.mem_range.mp ht
    simp only [u, v, h]
    have hq : q (t + 1) = (t : ZMod (p ^ 3)) + 1 := by simp only [q]; push_cast; ring
    have hqc : q (p - 1 - t) = (p : ZMod (p ^ 3)) - ((t : ZMod (p ^ 3)) + 1) := by
      simp only [q]
      rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have hz := hiq (p - 1 - t) (by omega) (by omega)
    rw [hqc] at hz
    have hC := hc5 (p - 2 - t)
    rw [show p - 2 - t + 1 = p - 1 - t by omega, show p - 2 - t = p - 1 - (t + 1) by omega] at hC
    have hBm : b (p - 1 - (t + 1)) = -((-1 : ZMod (p ^ 3)) ^ t * (b (t + 1) - (p : ZMod (p ^ 3)) * g1 (t + 1) + (p : ZMod (p ^ 3)) ^ 2 * e (t + 1))) := by
      rw [hb (t + 1) (by omega), pow_succ (-1 : ZMod (p ^ 3)) t]; ring
    have hGm : (p : ZMod (p ^ 3)) ^ 2 * g1 (p - 1 - (t + 1)) = (-1 : ZMod (p ^ 3)) ^ t * (p : ZMod (p ^ 3)) ^ 2 * g1 (t + 1) := by
      rw [hgr (t + 1) (by omega), pow_succ (-1 : ZMod (p ^ 3)) t]; ring
    rw [show t + 1 - 1 = t by omega, show p - 1 - t - 1 = p - 1 - (t + 1) by omega, hq]
    linear_combination term (p : ZMod (p ^ 3)) ((t : ZMod (p ^ 3)) + 1) ((-1 : ZMod (p ^ 3)) ^ t) (i (p - 1 - t)) 5⁻¹ (b t) (b (t + 1)) (g1 t) (g1 (t + 1))
      (e t) (e (t + 1)) (g1 (p - 1 - t)) (g1 (p - 1 - (t + 1))) (b (p - 1 - t)) (b (p - 1 - (t + 1))) (c (p - 1 - t))
      hp3 hz hC h5 (hb t ht'.le) hBm (hgr t ht'.le) hGm
  · have hbN : b (p - 1) = 1 := by rw [hbb]; exact hb1
    have hb0 : b (p - 1 - (p - 1)) = 1 := by rw [Nat.sub_self]; simp [b, B]
    have hPg : (p : ZMod (p ^ 3)) ^ 2 * g1 (p - 1) = 0 := by
      have r := hb (p - 1) le_rfl
      rw [hb0, hbN, hNe] at r
      linear_combination (p : ZMod (p ^ 3)) * r + e (p - 1) * hp3
    rw [Finset.sum_range_succ, mul_add] at h1c
    rw [hbN, hNe] at h1c
    rw [hbN, hb0]
    linear_combination h1c + h2c + (2 * (p : ZMod (p ^ 3)) - 2 * (p : ZMod (p ^ 3)) ^ 2 * g1 (p - 1)) * hNP + hPg - 2 * g1 (p - 1) * hp3

end OMA.P726D

end

theorem OMA.solution : OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1.main OMA.P726H1.h1_full OMA.P726H2.h2_full OMA.P726D.d_proof

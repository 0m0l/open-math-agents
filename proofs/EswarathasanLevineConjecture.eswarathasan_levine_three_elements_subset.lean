import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib.FieldTheory.Finite.Basic

open Finset

namespace OMA.EL

private def PDvd (p k : ℕ) (q : ℚ) : Prop :=
  ∃ N D : ℕ, ¬ p ∣ D ∧ p ^ k ∣ N ∧ q = (N : ℚ) / D

private lemma pdvd_add {p k : ℕ} (hp : p.Prime) {q1 q2 : ℚ} (h1 : PDvd p k q1) (h2 : PDvd p k q2) :
    PDvd p k (q1 + q2) := by
  rcases h1 with ⟨N1, D1, hD1, hN1, rfl⟩; rcases h2 with ⟨N2, D2, hD2, hN2, rfl⟩
  have d1 : (D1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hD1 (h ▸ dvd_zero p)
  have d2 : (D2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hD2 (h ▸ dvd_zero p)
  exact ⟨N1 * D2 + N2 * D1, D1 * D2, fun h => (hp.dvd_mul.1 h).elim hD1 hD2,
    dvd_add (dvd_mul_of_dvd_left hN1 _) (dvd_mul_of_dvd_left hN2 _), by push_cast; field_simp⟩

private lemma pdvd_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDvd p k (f i)) : PDvd p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, hp.not_dvd_one, dvd_zero _, by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact pdvd_add hp (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma pdvd_num {p : ℕ} (hp : p.Prime) {q : ℚ} (h : PDvd p 1 q) : (p : ℤ) ∣ q.num := by
  rcases h with ⟨N, D, hD, hN, hq⟩
  have hDn : D ≠ 0 := fun h0 => hD (h0 ▸ dvd_zero p)
  have hm : q.num * (D : ℤ) = (N : ℤ) * q.den := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.2 q.den_nz) (Nat.cast_ne_zero.2 hDn)).1
      (q.num_div_den.trans hq)
  have hpm : (p : ℤ) ∣ q.num * D := hm ▸ dvd_mul_of_dvd_left (Int.ofNat_dvd.2 (by simpa using hN)) _
  exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpm).resolve_right fun h2 => hD (Int.ofNat_dvd.1 h2)

private lemma inv_sum_div {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (b : ι → ℕ) (hb : ∀ i ∈ s, ¬ p ∣ b i) :
    ∃ N D : ℕ, ¬ p ∣ D ∧ (∑ i ∈ s, ((b i : ℕ) : ℚ)⁻¹) = (N : ℚ) / D ∧
      (N : ZMod p) = (D : ZMod p) * ∑ i ∈ s, ((b i : ℕ) : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨∑ i ∈ s, ∏ j ∈ s.erase i, b j, ∏ i ∈ s, b i,
    fun h => by rcases (hp.prime.dvd_finsetProd_iff _).1 h with ⟨i, hi, hbi⟩; exact hb i hi hbi, ?_, ?_⟩
  · have hD : (∏ i ∈ s, b i : ℕ) ≠ 0 := fun h0 => by
      rcases prod_eq_zero_iff.1 h0 with ⟨i, hi, hbi⟩; exact hb i hi (hbi ▸ dvd_zero p)
    rw [eq_div_iff (Nat.cast_ne_zero.2 hD), sum_mul]; push_cast
    refine sum_congr rfl fun i hi => ?_
    have hbi : (b i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hb i hi (h0 ▸ dvd_zero p)
    rw [← mul_prod_erase s (fun j => (b j : ℚ)) hi, inv_mul_cancel_left₀ hbi]
  · rw [mul_sum]; push_cast
    refine sum_congr rfl fun i hi => ?_
    have hbi : ((b i : ℕ) : ZMod p) ≠ 0 := fun h0 => hb i hi ((ZMod.natCast_eq_zero_iff _ p).1 h0)
    rw [← mul_prod_erase s (fun j => ((b j : ℕ) : ZMod p)) hi, mul_comm ((b i : ℕ) : ZMod p),
      mul_assoc, mul_inv_cancel₀ hbi, mul_one]

private lemma sum_Ico_zmod {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (hf0 : f 0 = 0) :
    ∑ r ∈ Ico 1 p, f (r : ZMod p) = ∑ x : ZMod p, f x := by
  have hr : ∑ r ∈ range p, f (r : ZMod p) = ∑ x : ZMod p, f x :=
    sum_nbij (fun r : ℕ => (r : ZMod p)) (fun _ _ => mem_univ _)
      (fun r1 h1 r2 h2 e => by
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt (mem_range.1 h1), ZMod.val_natCast_of_lt (mem_range.1 h2)] at this)
      (fun x _ => ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩) fun _ _ => rfl
  rw [← hr, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (Fact.out : p.Prime).pos]; simp [hf0]

private lemma zmod_inv_pow {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (k : ℕ) (hk : k < 3) :
    ∑ x : ZMod p, (x ^ k)⁻¹ = 0 := by
  simpa [Equiv.inv, inv_pow] using
    (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x ^ k)).trans
      (FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by simp only [ZMod.card]; omega))

private def blk (p j : ℕ) : ℚ := ∑ r ∈ Ico 1 p, ((j * p + r : ℕ) : ℚ)⁻¹

private lemma pdvd_blk {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) : PDvd p 1 (blk p j) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases inv_sum_div hp (Ico 1 p) (fun r => j * p + r) fun r hr h => by
    obtain ⟨h1, h2⟩ := mem_Ico.1 hr
    exact absurd (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p j)).1 h)) (by omega)
    with ⟨N, D, hD, hEq, hZ⟩
  have hsum : ∑ r ∈ Ico 1 p, ((j * p + r : ℕ) : ZMod p)⁻¹ = 0 := by
    rw [show ∑ r ∈ Ico 1 p, ((j * p + r : ℕ) : ZMod p)⁻¹ = ∑ r ∈ Ico 1 p, ((r : ℕ) : ZMod p)⁻¹ from
      sum_congr rfl fun r _ => by simp, sum_Ico_zmod (fun x : ZMod p => x⁻¹) inv_zero]
    simpa using zmod_inv_pow hp5 1 (by omega)
  rw [hsum, mul_zero] at hZ
  exact ⟨N, D, hD, by simpa using (ZMod.natCast_eq_zero_iff N p).1 hZ, hEq⟩

private lemma harm_add (a b : ℕ) :
    harmonic (a + b) = harmonic a + ∑ r ∈ Ico 1 (b + 1), ((a + r : ℕ) : ℚ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, harmonic_succ, ih, sum_Ico_succ_top (a := 1) (b := b + 1) (by omega)]
    push_cast; ring

private lemma wolstenholme {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : PDvd p 2 (harmonic (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrev : ∑ r ∈ Ico 1 p, ((p - r : ℕ) : ℚ)⁻¹ = ∑ r ∈ Ico 1 p, (r : ℚ)⁻¹ :=
    sum_nbij (p - ·) (fun r hr => by obtain ⟨h1, h2⟩ := mem_Ico.1 hr; exact mem_Ico.2 ⟨by omega, by omega⟩)
      (fun r1 h1 r2 h2 e => by dsimp at e; have := (mem_Ico.1 h1).2; have := (mem_Ico.1 h2).2; omega)
      (fun r hr => by obtain ⟨h1, h2⟩ := mem_Ico.1 hr; exact ⟨p - r, mem_Ico.2 ⟨by omega, by omega⟩, by dsimp; omega⟩)
      fun _ _ => rfl
  have hpair : (2 : ℚ) * harmonic (p - 1) = (p : ℚ) * ∑ r ∈ Ico 1 p, ((r * (p - r) : ℕ) : ℚ)⁻¹ := by
    have h0 : harmonic (p - 1) = ∑ r ∈ Ico 1 p, (r : ℚ)⁻¹ := by
      simpa [harmonic, Nat.sub_add_cancel hp.pos] using harm_add 0 (p - 1)
    rw [h0, show (2 : ℚ) * ∑ r ∈ Ico 1 p, (r : ℚ)⁻¹ = ∑ r ∈ Ico 1 p, ((r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹) by
      rw [sum_add_distrib, hrev]; ring, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hr
    have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have : ((p - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hadd : (r : ℚ) + ((p - r : ℕ) : ℚ) = p := by exact_mod_cast Nat.add_sub_of_le (by omega : r ≤ p)
    rw [Nat.cast_mul]; field_simp; linarith
  rcases inv_sum_div hp (Ico 1 p) (fun r => r * (p - r)) fun r hr h => by
    obtain ⟨h1, h2⟩ := mem_Ico.1 hr
    rcases hp.dvd_mul.1 h with h' | h' <;> exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
    with ⟨N, D, hD, hEq, hZ⟩
  have hsum : ∑ r ∈ Ico 1 p, ((r * (p - r) : ℕ) : ZMod p)⁻¹ = 0 := by
    have hs : ∑ r ∈ Ico 1 p, ((r * (p - r) : ℕ) : ZMod p)⁻¹ = -∑ r ∈ Ico 1 p, (((r : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun r hr => ?_
      have := (mem_Ico.1 hr).2
      rw [show ((r * (p - r) : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p) ^ 2) by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : r ≤ p), ZMod.natCast_self]; ring, inv_neg]
    rw [hs, sum_Ico_zmod (fun x : ZMod p => (x ^ 2)⁻¹) (by simp), zmod_inv_pow hp5 2 (by omega), neg_zero]
  rw [hsum, mul_zero] at hZ
  obtain ⟨M, rfl⟩ := (ZMod.natCast_eq_zero_iff N p).1 hZ
  refine ⟨p * (p * M), 2 * D, fun h => (hp.dvd_mul.1 h).elim (fun h2 => by have := Nat.le_of_dvd (by omega) h2; omega) hD,
    ⟨M, by ring⟩, ?_⟩
  rw [hEq] at hpair; push_cast at hpair ⊢; linarith [show ((p : ℚ) * (p * M)) / (2 * D) = ((p : ℚ) * ((p * M : ℚ) / D)) / 2 by ring]

private lemma harm_mul_p {p : ℕ} (hp : p.Prime) (m : ℕ) :
    harmonic (m * p) = harmonic m / p + ∑ j ∈ range m, blk p j := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [add_mul, one_mul, harm_add, ih, sum_Ico_succ_top hp.pos, sum_range_succ, harmonic_succ, add_div]
    change harmonic m / p + ∑ j ∈ range m, blk p j + (blk p m + ((m * p + p : ℕ) : ℚ)⁻¹) = _
    rw [show ((m * p + p : ℕ) : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ)⁻¹ / p by
      rw [show m * p + p = (m + 1) * p by ring, Nat.cast_mul, mul_inv, div_eq_mul_inv]]
    ring

end OMA.EL

open EswarathasanLevineConjecture OMA.EL in
theorem OMA.solution : type_of% @EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset := by
  intro p hp hp5 n hn
  have hwol := wolstenholme hp hp5
  have hp2 : p + 1 ≤ p ^ 2 := by nlinarith
  have hmul : (p - 1) * p = p ^ 2 - p := by zify [hp.pos, show p ≤ p ^ 2 by omega]; ring
  have hdiv : PDvd p 1 (harmonic (p - 1) / p) := by
    rcases hwol with ⟨N, D, hD, ⟨M, rfl⟩, hq⟩
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    exact ⟨p * M, D, hD, by simp [pow_one], by rw [hq]; push_cast; field_simp⟩
  have hp2p : PDvd p 1 (harmonic (p ^ 2 - p)) := by
    rw [← hmul, harm_mul_p hp (p - 1)]
    exact pdvd_add hp hdiv (pdvd_sum hp _ _ fun j _ => pdvd_blk hp hp5 j)
  rcases hn with rfl | rfl | rfl
  · rcases hwol with ⟨N, D, hD, hN, hq⟩
    exact ⟨by omega, pdvd_num hp ⟨N, D, hD, dvd_trans (by simp [pow_two]) hN, hq⟩⟩
  · exact ⟨by omega, pdvd_num hp hp2p⟩
  · refine ⟨by omega, ?_⟩
    have hharm : harmonic (p ^ 2 - 1) = harmonic (p ^ 2 - p) + blk p (p - 1) := by
      rw [show p ^ 2 - 1 = (p ^ 2 - p) + (p - 1) by omega, harm_add, Nat.sub_add_cancel hp.pos, ← hmul]; rfl
    exact hharm ▸ pdvd_num hp (pdvd_add hp hp2p (pdvd_blk hp hp5 (p - 1)))

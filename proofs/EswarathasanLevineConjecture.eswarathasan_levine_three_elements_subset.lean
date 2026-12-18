import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib.FieldTheory.Finite.Basic

open Finset

namespace OMA.EL

private abbrev G (p : ℕ) [Fact p.Prime] (q : ℚ) : Prop := ¬ p ∣ q.den ∧ (Rat.cast q : ZMod p) = 0

private lemma nz {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) : (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.2 h

private lemma cast_add {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} (h1 : ¬ p ∣ q1.den) (h2 : ¬ p ∣ q2.den) :
    ¬ p ∣ (q1 + q2).den ∧ (Rat.cast (q1 + q2) : ZMod p) = Rat.cast q1 + Rat.cast q2 := by
  have hd : ¬ p ∣ (q1 + q2).den := fun h =>
    ((Fact.out : p.Prime).dvd_mul.1 (h.trans (Rat.add_den_dvd q1 q2))).elim h1 h2
  refine ⟨hd, ?_⟩
  have hz : (q1 + q2).num * (q1.den * q2.den : ℤ) =
      (q1.num * q2.den + q2.num * q1.den) * (q1 + q2).den := by
    exact_mod_cast (by
      rw [← (q1 + q2).mul_den_eq_num, ← q1.mul_den_eq_num, ← q2.mul_den_eq_num]; ring :
      ((q1 + q2).num : ℚ) * (q1.den * q2.den) = (q1.num * q2.den + q2.num * q1.den) * (q1 + q2).den)
  rw [Rat.cast_def, Rat.cast_def, Rat.cast_def]
  field_simp [nz h1, nz h2, nz hd]
  have hcm := congrArg (Int.cast (R := ZMod p)) hz
  push_cast at hcm; linear_combination hcm

private lemma add_G {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} (h1 : G p q1) (h2 : G p q2) :
    G p (q1 + q2) :=
  let ha := cast_add h1.1 h2.1; ⟨ha.1, by rw [ha.2, h1.2, h2.2, zero_add]⟩

private lemma sum_cast {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hden : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ¬ p ∣ (∑ i ∈ s, f i).den ∧ (Rat.cast (∑ i ∈ s, f i) : ZMod p) = ∑ i ∈ s, Rat.cast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).not_dvd_one]
  | @insert a s ha ih =>
    obtain ⟨hd, hc⟩ := ih fun i hi => hden i (mem_insert_of_mem hi)
    obtain ⟨hda, hca⟩ := cast_add (hden a (mem_insert_self a s)) hd
    simp [sum_insert ha, hda, hca, hc]

private lemma inv_good {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) :
    ¬ p ∣ ((n : ℚ)⁻¹).den ∧ (Rat.cast (n : ℚ)⁻¹ : ZMod p) = (n : ZMod p)⁻¹ := by
  have hd : ((n : ℚ)⁻¹).den ∣ n := by rw [Rat.inv_def]; simpa using Int.ofNat_dvd.1 (Rat.den_dvd 1 n)
  have hdn : ¬ p ∣ ((n : ℚ)⁻¹).den := fun h => hn (h.trans hd)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hn (h0 ▸ dvd_zero p)
  have hz : ((n : ℚ)⁻¹).num * (n : ℤ) = ((n : ℚ)⁻¹).den := by
    exact_mod_cast (by rw [← ((n : ℚ)⁻¹).mul_den_eq_num, mul_right_comm, inv_mul_cancel₀ hn0, one_mul] :
      (((n : ℚ)⁻¹).num : ℚ) * n = ((n : ℚ)⁻¹).den)
  refine ⟨hdn, ?_⟩
  rw [Rat.cast_def, div_eq_iff (nz hdn), eq_inv_mul_iff_mul_eq₀ (nz hn), mul_comm (n : ZMod p)]
  have hcm := congrArg (Int.cast (R := ZMod p)) hz
  push_cast at hcm; exact hcm

private lemma inv_sum_G {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ r ∈ s, ¬ p ∣ b r) (hz : ∑ r ∈ s, (b r : ZMod p)⁻¹ = 0) :
    G p (∑ r ∈ s, ((b r : ℕ) : ℚ)⁻¹) := by
  obtain ⟨hd, hc⟩ := sum_cast s (fun r => ((b r : ℕ) : ℚ)⁻¹) fun r hr => (inv_good (hb r hr)).1
  exact ⟨hd, hc.trans ((sum_congr rfl fun r hr => (inv_good (hb r hr)).2).trans hz)⟩

private lemma dvd_num {p : ℕ} [Fact p.Prime] {q : ℚ} (hg : G p q) : (p : ℤ) ∣ q.num := by
  have h := hg.2; rw [Rat.cast_def, div_eq_zero_iff] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (h.resolve_right (nz hg.1))

private lemma sum_Ico_inv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (k : ℕ) (hk : 0 < k) (hk3 : k < 3) :
    ∑ r ∈ Ico 1 p, ((r : ZMod p) ^ k)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have h1 : ∑ r ∈ range p, ((r : ZMod p) ^ k)⁻¹ = ∑ x : ZMod p, (x ^ k)⁻¹ :=
    sum_nbij (fun r : ℕ => (r : ZMod p)) (fun _ _ => mem_univ _)
      (fun r1 h1 r2 h2 e => by
        simpa [ZMod.val_natCast_of_lt (mem_range.1 h1), ZMod.val_natCast_of_lt (mem_range.1 h2)] using
          congrArg ZMod.val e)
      (fun x _ => ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩) fun _ _ => rfl
  have hz : ∑ x : ZMod p, (x ^ k)⁻¹ = 0 := by
    simpa [Equiv.inv, inv_pow] using
      (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x ^ k)).trans
        (FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by simp only [ZMod.card]; omega))
  rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos, hz] at h1
  simpa [zero_pow hk.ne'] using h1

private def blk (p j : ℕ) : ℚ := ∑ r ∈ Ico 1 p, ((j * p + r : ℕ) : ℚ)⁻¹

private lemma blk_good {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (j : ℕ) : G p (blk p j) := by
  refine inv_sum_G (Ico 1 p) (fun r => j * p + r) (fun r hr h => ?_) ?_
  · obtain ⟨_, _⟩ := mem_Ico.1 hr
    exact absurd (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p j)).1 h)) (by omega)
  · simpa using (sum_congr rfl fun r _ => by simp).trans (sum_Ico_inv hp5 1 (by omega) (by omega))

private lemma harm_add (a b : ℕ) :
    harmonic (a + b) = harmonic a + ∑ r ∈ Ico 1 (b + 1), ((a + r : ℕ) : ℚ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, harmonic_succ, ih, sum_Ico_succ_top (a := 1) (b := b + 1) (by omega)]
    push_cast; ring

private lemma harm_div_good {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : G p (harmonic (p - 1) / p) := by
  have hp : p.Prime := Fact.out
  have hrev : ∑ r ∈ Ico 1 p, ((p - r : ℕ) : ℚ)⁻¹ = ∑ r ∈ Ico 1 p, (r : ℚ)⁻¹ := by
    simpa [hp.pos] using sum_Ico_reflect (fun r => (r : ℚ)⁻¹) 1 (m := p) (n := p) (by omega)
  have h0 : harmonic (p - 1) = ∑ r ∈ Ico 1 p, (r : ℚ)⁻¹ := by
    simpa [harmonic, Nat.sub_add_cancel hp.pos] using harm_add 0 (p - 1)
  have heq : harmonic (p - 1) / p = ∑ r ∈ Ico 1 p, ((2 * r * (p - r) : ℕ) : ℚ)⁻¹ := by
    rw [div_eq_iff (Nat.cast_ne_zero.2 hp.ne_zero), sum_mul]
    have hs : (∑ r ∈ Ico 1 p, ((2 * r * (p - r) : ℕ) : ℚ)⁻¹ * p) * 2 = 2 * harmonic (p - 1) := by
      rw [h0, two_mul]; nth_rw 2 [← hrev]; rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨_, _⟩ := mem_Ico.1 hr
      have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : ((p - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (r : ℚ) + ((p - r : ℕ) : ℚ) = p := by exact_mod_cast Nat.add_sub_of_le (by omega : r ≤ p)
      push_cast; field_simp; linarith
    linarith
  rw [heq]
  refine inv_sum_G (Ico 1 p) (fun r => 2 * r * (p - r)) (fun r hr h => ?_) ?_
  · obtain ⟨_, _⟩ := mem_Ico.1 hr
    rcases hp.dvd_mul.1 h with h' | h'
    · rcases hp.dvd_mul.1 h' with h' | h' <;> exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  · have hsm : ∑ r ∈ Ico 1 p, ((2 * r * (p - r) : ℕ) : ZMod p)⁻¹ =
        -(2 : ZMod p)⁻¹ * ∑ r ∈ Ico 1 p, ((r : ZMod p) ^ 2)⁻¹ := by
      rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
      have := (mem_Ico.1 hr).2
      rw [show ((2 * r * (p - r) : ℕ) : ZMod p) = -(2 : ZMod p) * ((r : ZMod p) ^ 2) by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ p), ZMod.natCast_self]; ring,
        mul_inv, neg_inv]
    rw [hsm, sum_Ico_inv hp5 2 (by omega) (by omega), mul_zero]

private lemma harm_mul_p {p : ℕ} (hp : p.Prime) (m : ℕ) :
    harmonic (m * p) = harmonic m / p + ∑ j ∈ range m, blk p j := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [add_mul, one_mul, harm_add, ih, sum_Ico_succ_top hp.pos, sum_range_succ, harmonic_succ, add_div,
      show ((m * p + p : ℕ) : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ)⁻¹ / p by
        rw [show m * p + p = (m + 1) * p by ring, Nat.cast_mul, mul_inv, div_eq_mul_inv]]
    simp [blk]; ring

end OMA.EL

open EswarathasanLevineConjecture OMA.EL in
theorem OMA.solution : type_of% @EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset := by
  intro p hp hp5 n hn
  have : Fact p.Prime := ⟨hp⟩
  have h0 : harmonic (p - 1) = blk p 0 := by
    simpa [blk, harmonic, Nat.sub_add_cancel hp.pos] using harm_add 0 (p - 1)
  have hsum := sum_cast (range (p - 1)) (blk p) fun j _ => (blk_good hp5 j).1
  have hgsum : G p (∑ j ∈ range (p - 1), blk p j) :=
    ⟨hsum.1, hsum.2.trans (sum_eq_zero fun j _ => (blk_good hp5 j).2)⟩
  have hmul : (p - 1) * p = p ^ 2 - p := by zify [hp.pos, show p ≤ p ^ 2 by nlinarith]; ring
  have hp2p : G p (harmonic (p ^ 2 - p)) := by
    rw [← hmul, harm_mul_p hp (p - 1)]
    exact add_G (harm_div_good hp5) hgsum
  have hp2 : p + 1 ≤ p ^ 2 := by nlinarith
  rcases hn with rfl | rfl | rfl
  · exact ⟨by omega, dvd_num (h0 ▸ blk_good hp5 0)⟩
  · exact ⟨by omega, dvd_num hp2p⟩
  · have hharm : harmonic (p ^ 2 - 1) = harmonic (p ^ 2 - p) + blk p (p - 1) := by
      rw [show p ^ 2 - 1 = (p ^ 2 - p) + (p - 1) by omega, harm_add, Nat.sub_add_cancel hp.pos, ← hmul]; rfl
    exact ⟨by omega, dvd_num (hharm ▸ add_G hp2p (blk_good hp5 (p - 1)))⟩

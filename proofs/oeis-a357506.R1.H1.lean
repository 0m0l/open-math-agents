import OMAReductions.R_oeis_a357506_R1
import Mathlib

-- Step oeis-a357506.R1.H1: hypothesis H1 of reduction oeis-a357506.R1
-- Credit: @adammcarter
-- Full proof: the reduction oeis-a357506.R1.H1.R1 (PR 216291) together with proofs of its three
-- hypotheses (renamed AperyAlt, Choose2pCong, HarmonicCong), all inlined below.
-- H1 := (∀ p : ℕ, p.Prime → 3 ≤ p → a p ≡ 27 [MOD p ^ 5])

-- Reduction oeis-a357506.R1.H1.R1 of step oeis-a357506.R1.H1
-- Credit: @adammcarter

/-!
Apery supercongruence a(p) = 27 mod p^5 from three classical congruences

Reduces `OMA.R_oeis_a357506_R1.H1` (for every prime p at least 3, a(p) = B(p)^3 B(p-1) is
27 modulo p^5, B the Apery numbers) to three statements:

* AperyAlt: the alternating form B(n) = sum_k (-1)^(n+k) C(n,k) C(n+k,k)^2 of the Apery numbers;
* Choose2pCong: C(2p,p) = 2 - 2 p^2 sum_{k<p} 1/k^2 modulo p^5 for primes p at least 7;
* HarmonicCong: a single harmonic-sum congruence modulo p (not p^5) for primes p at least 7.

The proof writes B(p) = 1 + C(2p,p) + p^2 F(p) and B(p-1) = 1 + p^2 F(-p) for one explicit
polynomial F over ZMod (p^5), uses that F(p) + F(-p) only sees the even coefficients of F,
shows the constant coefficient is divisible by p (sum of 1/k^2 vanishes mod p, proved here)
and the degree-2 coefficient is divisible by p (HarmonicCong), and finishes with p^5 = 0.
The primes 3 and 5 are checked directly.
-/

namespace OMA.A357506Full

open OMA.S_oeis_a357506 Polynomial

theorem even_part {R : Type*} [CommRing R] (f : Polynomial R) (x : R) :
    ∃ r : R, f.eval x + f.eval (-x) = 2 * f.coeff 0 + 2 * f.coeff 2 * x ^ 2 + x ^ 4 * r := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨s, hs⟩ := hg
    exact ⟨r + s, by simp only [Polynomial.eval_add, Polynomial.coeff_add]; linear_combination hr + hs⟩
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.coeff_monomial]
    rcases n with _ | _ | _ | _ | n
    · exact ⟨0, by simp; ring⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp; ring⟩
    · exact ⟨0, by simp; ring⟩
    · refine ⟨a * x ^ n * (1 + (-1) ^ n), ?_⟩
      simp only [show ¬ (n + 1 + 1 + 1 + 1 = 0) by omega, show ¬ (n + 1 + 1 + 1 + 1 = 2) by omega,
        if_false, neg_pow x]
      ring

theorem coeffs_mul {R : Type*} [CommRing R] {f g : Polynomial R} {α β γ δ : R}
    (hf0 : f.coeff 0 = 1) (hf1 : f.coeff 1 = α) (hf2 : 2 * f.coeff 2 = α ^ 2 - β)
    (hg0 : g.coeff 0 = 1) (hg1 : g.coeff 1 = γ) (hg2 : 2 * g.coeff 2 = γ ^ 2 - δ) :
    (f * g).coeff 0 = 1 ∧ (f * g).coeff 1 = α + γ ∧
      2 * (f * g).coeff 2 = (α + γ) ^ 2 - (β + δ) := by
  have e0 : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by simp [Polynomial.coeff_mul]
  have e1 : (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  have e2 : (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
  refine ⟨by rw [e0, hf0, hg0]; ring, by rw [e1, hf0, hg0, hf1, hg1]; ring, ?_⟩
  rw [e2, hf0, hg0, hf1, hg1]; linear_combination hf2 + hg2

theorem coeffs_prod {R : Type*} [CommRing R] (s : Finset ℕ) (a : ℕ → R) :
    (∏ i ∈ s, (1 + C (a i) * X)).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 + C (a i) * X)).coeff 1 = ∑ i ∈ s, a i ∧
    2 * (∏ i ∈ s, (1 + C (a i) * X)).coeff 2 = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    have l0 : (1 + C (a j) * X).coeff 0 = 1 := by simp
    have l1 : (1 + C (a j) * X).coeff 1 = a j := by simp [Polynomial.coeff_one]
    have l2 : 2 * (1 + C (a j) * X).coeff 2 = a j ^ 2 - a j ^ 2 := by simp [Polynomial.coeff_one]
    have h := coeffs_mul l0 l1 l2 ih.1 ih.2.1 ih.2.2
    exact h

theorem solve_unit {R : Type*} [CommRing R] {a b k u : R} (hu : k * u = 1) (h : a * k = b) :
    a = b * u := by
  linear_combination (-a) * hu + u * h

theorem cast_eq4 {R : Type*} [CommRing R] {a b c d : ℕ} (e : a * b = c * d) :
    (a : R) * (b : R) = (c : R) * (d : R) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, e]

theorem unit_mul_inv {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    (j : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right 5
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hj1 hjp)).symm

theorem choose_add {p : ℕ} (hp : p.Prime) : ∀ k, k < p →
    (((p + k).choose k : ℕ) : ZMod (p ^ 5)) =
      ∏ j ∈ Finset.Ico 1 (k + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.prod_Ico_succ_top (by omega), ← choose_add hp k (by omega)]
    have e : (p + (k + 1)).choose (k + 1) * (k + 1) = (p + k).choose k * (p + k + 1) := by
      rw [mul_comm ((p + k).choose k)]; exact (Nat.add_one_mul_choose_eq (p + k) k).symm
    have e' := cast_eq4 (R := ZMod (p ^ 5)) e
    have hu := unit_mul_inv hp (j := k + 1) (by omega) hk
    rw [solve_unit hu e']
    have hc : ((p + k + 1 : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) + ((k + 1 : ℕ) : ZMod (p ^ 5)) := by
      push_cast; ring
    rw [hc]
    linear_combination (((p + k).choose k : ℕ) : ZMod (p ^ 5)) * hu

theorem choose_sub {p : ℕ} (hp : p.Prime) : ∀ k, k < p →
    (((p - 1).choose k : ℕ) : ZMod (p ^ 5)) =
      (-1) ^ k * ∏ j ∈ Finset.Ico 1 (k + 1), (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.prod_Ico_succ_top (by omega)]
    have e : (p - 1).choose (k + 1) * (k + 1) = (p - 1).choose k * (p - (k + 1)) := by
      rw [Nat.choose_succ_right_eq]; congr 1; omega
    have e' := cast_eq4 (R := ZMod (p ^ 5)) e
    rw [Nat.cast_sub (by omega : k + 1 ≤ p)] at e'
    have hu := unit_mul_inv hp (j := k + 1) (by omega) hk
    rw [solve_unit hu e', choose_sub hp k (by omega)]
    linear_combination (-((-1) ^ k * ∏ j ∈ Finset.Ico 1 (k + 1),
      (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))))) * hu

theorem choose_p {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m + 1 < p) :
    ((p.choose (m + 1) : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - 1).choose m : ℕ) := by
  have e : p.choose (m + 1) * (m + 1) = p * (p - 1).choose m := by
    have := Nat.add_one_mul_choose_eq (p - 1) m
    rw [Nat.sub_add_cancel hp.one_le] at this
    exact this.symm
  have e' := cast_eq4 (R := ZMod (p ^ 5)) e
  have hu := unit_mul_inv hp (j := m + 1) (by omega) hm
  rw [solve_unit hu e']; ring

theorem choose_pm {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m + 1 < p) :
    (((p + m).choose (m + 1) : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹ * ((p + m).choose m : ℕ) := by
  have e : (p + m).choose (m + 1) * (m + 1) = p * (p + m).choose m := by
    rw [Nat.choose_succ_right_eq, mul_comm]; congr 1; omega
  have e' := cast_eq4 (R := ZMod (p ^ 5)) e
  have hu := unit_mul_inv hp (j := m + 1) (by omega) hm
  rw [solve_unit hu e']; ring

theorem kernel_p {p : ℕ} (hp : p.Prime) (y : ZMod (p ^ 5))
    (hy : ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p) y = 0) :
    ∃ z : ZMod (p ^ 5), y = (p : ZMod (p ^ 5)) * z := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hy
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨c, by rw [← ZMod.natCast_zmod_val y, hc]; push_cast; ring⟩

theorem phi_inv {p : ℕ} (hp : p.Prime) (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p) ((j : ZMod (p ^ 5))⁻¹) =
      (j : ZMod p)⁻¹ := by
  have := Fact.mk hp
  have h1 := unit_mul_inv hp hj1 hjp
  have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)) h1
  rw [map_mul, map_one, map_natCast] at h2
  exact eq_inv_of_mul_eq_one_right h2

theorem sum_sq_range (p n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i : ℕ) : ZMod p) ^ 2 = (n : ZMod p) * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_inv_sq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  have hne : ∀ k ∈ Finset.Ico 1 p, (k : ZMod p) ≠ 0 := by
    intro k hk h
    rw [Finset.mem_Ico] at hk
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h
  have hb : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ 2 := by
    apply Finset.sum_nbij' (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val) (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val)
    · intro k hk
      have h0 := hne k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
      exact inv_ne_zero h0
    · intro k hk
      have h0 := hne k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
      exact inv_ne_zero h0
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
    · intro k hk
      rw [ZMod.natCast_zmod_val]
  rw [hb]
  have h6 := sum_sq_range p p
  rw [Finset.sum_range_eq_add_Ico _ hp.pos, ZMod.natCast_self] at h6
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_mul] at h6
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    interval_cases p
    · norm_num at h'
    · norm_num at hp
  exact (mul_eq_zero.1 h6).resolve_left h6ne

theorem termT {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m + 1 < p) :
    ((p.choose (m + 1) : ℕ) : ZMod (p ^ 5)) ^ 2 * (((p + (m + 1)).choose (m + 1) : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 2 * (((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        ((∏ j ∈ Finset.Ico 1 (m + 1), (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) ^ 2 *
          ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) := by
  rw [choose_p hp m hm, choose_add hp (m + 1) hm, choose_sub hp m (by omega)]
  have h1 : ∏ j ∈ Finset.Ico 1 (m + 1), (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) =
      ∏ j ∈ Finset.Ico 1 (m + 1), (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) :=
    Finset.prod_congr rfl (fun j _ => by ring)
  rw [h1]
  have hs : ((-1 : ZMod (p ^ 5)) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  set P := ∏ j ∈ Finset.Ico 1 (m + 1), (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  set Q := ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  set u := ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹
  linear_combination (p : ZMod (p ^ 5)) ^ 2 * u ^ 2 * P ^ 2 * Q * hs

theorem termS {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (m : ℕ) (hm : m + 1 < p) :
    (-1 : ZMod (p ^ 5)) ^ (p - 1 + (m + 1)) * (((p - 1).choose (m + 1) : ℕ) : ZMod (p ^ 5)) *
        (((p - 1 + (m + 1)).choose (m + 1) : ℕ) : ZMod (p ^ 5)) ^ 2 =
      (p : ZMod (p ^ 5)) ^ 2 * (((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        ((∏ j ∈ Finset.Ico 1 (m + 1), (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5)))) ^ 2 *
          ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5)))) := by
  rw [show p - 1 + (m + 1) = p + m by omega, choose_pm hp m hm, choose_sub hp (m + 1) hm,
    choose_add hp m (by omega)]
  have h1 : ∏ j ∈ Finset.Ico 1 (m + 1), (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5))) =
      ∏ j ∈ Finset.Ico 1 (m + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) :=
    Finset.prod_congr rfl (fun j _ => by ring)
  have h2 : ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5))) =
      ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) :=
    Finset.prod_congr rfl (fun j _ => by ring)
  rw [h1, h2]
  have hs : (-1 : ZMod (p ^ 5)) ^ (p + m) * (-1) ^ (m + 1) = 1 := by
    rw [← pow_add]
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    exact Even.neg_one_pow ⟨t + m + 1, by omega⟩
  set P := ∏ j ∈ Finset.Ico 1 (m + 1 + 1), (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  set Q := ∏ j ∈ Finset.Ico 1 (m + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
  set u := ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹
  linear_combination (p : ZMod (p ^ 5)) ^ 2 * u ^ 2 * Q ^ 2 * P * hs

theorem coeffG {R : Type*} [CommRing R] (u : ℕ → R) (k : ℕ) (hk : 1 ≤ k) :
    ((∏ j ∈ Finset.Ico 1 k, (1 + C (-u j) * X)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + C (u j) * X)).coeff 0 = 1 ∧
    2 * ((∏ j ∈ Finset.Ico 1 k, (1 + C (-u j) * X)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + C (u j) * X)).coeff 2 =
      (∑ j ∈ Finset.Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Finset.Ico 1 k, u j -
        3 * ∑ j ∈ Finset.Ico 1 k, u j ^ 2 := by
  obtain ⟨a0, a1, a2⟩ := coeffs_prod (Finset.Ico 1 k) (fun j => -u j)
  obtain ⟨b0, b1, b2⟩ := coeffs_prod (Finset.Ico 1 (k + 1)) u
  have m1 := coeffs_mul a0 a1 a2 a0 a1 a2
  have m2 := coeffs_mul m1.1 m1.2.1 m1.2.2 b0 b1 b2
  rw [pow_two]
  refine ⟨m2.1, ?_⟩
  rw [m2.2.2, Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]
  simp only [Finset.sum_neg_distrib, neg_sq]
  ring

theorem coeffF {R : Type*} [CommRing R] (u : ℕ → R) (p : ℕ) :
    (∑ k ∈ Finset.Ico 1 p, C (u k ^ 2) * ((∏ j ∈ Finset.Ico 1 k, (1 + C (-u j) * X)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + C (u j) * X))).coeff 0 = ∑ k ∈ Finset.Ico 1 p, u k ^ 2 ∧
    2 * (∑ k ∈ Finset.Ico 1 p, C (u k ^ 2) * ((∏ j ∈ Finset.Ico 1 k, (1 + C (-u j) * X)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + C (u j) * X))).coeff 2 =
      ∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Finset.Ico 1 k, u j -
        3 * ∑ j ∈ Finset.Ico 1 k, u j ^ 2) * u k ^ 2 := by
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Polynomial.coeff_C_mul, (coeffG u k hk.1).1, mul_one]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Polynomial.coeff_C_mul, ← (coeffG u k hk.1).2]
    ring

theorem evalF {R : Type*} [CommRing R] (u : ℕ → R) (p : ℕ) (y : R) :
    (∑ k ∈ Finset.Ico 1 p, C (u k ^ 2) * ((∏ j ∈ Finset.Ico 1 k, (1 + C (-u j) * X)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + C (u j) * X))).eval y =
      ∑ k ∈ Finset.Ico 1 p, u k ^ 2 * ((∏ j ∈ Finset.Ico 1 k, (1 + -u j * y)) ^ 2 *
        ∏ j ∈ Finset.Ico 1 (k + 1), (1 + u j * y)) := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]

theorem Bp_cast {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ((aperyB p : ℕ) : ZMod (p ^ 5)) = 1 + (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        ((∏ j ∈ Finset.Ico 1 k, (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) ^ 2 *
          ∏ j ∈ Finset.Ico 1 (k + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) := by
  have hsum : ∑ k ∈ Finset.Ico 1 p, (((p.choose k) ^ 2 * (p + k).choose k : ℕ) : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        ((∏ j ∈ Finset.Ico 1 k, (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) ^ 2 *
          ∏ j ∈ Finset.Ico 1 (k + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.cast_mul, Nat.cast_pow, termT hp m hk.2]
    ring
  unfold aperyB
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < p), Nat.cast_add,
    Nat.cast_add, Nat.cast_sum, hsum]
  simp only [Nat.choose_zero_right, add_zero, Nat.choose_self, one_pow, one_mul, Nat.cast_one,
    two_mul]
  ring

theorem Bq_cast {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (h1 : ∀ n : ℕ, (aperyB n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2) :
    ((aperyB (p - 1) : ℕ) : ZMod (p ^ 5)) = 1 +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        ((∏ j ∈ Finset.Ico 1 k, (1 + -((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5)))) ^ 2 *
          ∏ j ∈ Finset.Ico 1 (k + 1), (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * -(p : ZMod (p ^ 5)))) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ 5)) (h1 (p - 1))
  rw [Int.cast_natCast] at h
  rw [h, Nat.sub_add_cancel hp.one_le, Finset.sum_range_eq_add_Ico _ hp.pos, Int.cast_add,
    Int.cast_sum, Finset.mul_sum]
  have hev : (-1 : ZMod (p ^ 5)) ^ (p - 1) = 1 := Even.neg_one_pow (hp.even_sub_one hodd)
  congr 1
  · push_cast
    simp [hev]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [termS hp hodd m hk.2]
    ring

theorem map_E {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ) (u : ℕ → R)
    (v : ℕ → S) (h : ∀ j, 1 ≤ j → j < p → φ (u j) = v j) :
    φ (∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Finset.Ico 1 k, u j -
        3 * ∑ j ∈ Finset.Ico 1 k, u j ^ 2) * u k ^ 2) =
      ∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, v j) ^ 2 - 2 * v k * ∑ j ∈ Finset.Ico 1 k, v j -
        3 * ∑ j ∈ Finset.Ico 1 k, v j ^ 2) * v k ^ 2 := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hs : ∀ j ∈ Finset.Ico 1 k, φ (u j) = v j := fun j hj => by
    rw [Finset.mem_Ico] at hj; exact h j hj.1 (by omega)
  have hs1 : φ (∑ j ∈ Finset.Ico 1 k, u j) = ∑ j ∈ Finset.Ico 1 k, v j := by
    rw [map_sum]; exact Finset.sum_congr rfl hs
  have hs2 : φ (∑ j ∈ Finset.Ico 1 k, u j ^ 2) = ∑ j ∈ Finset.Ico 1 k, v j ^ 2 := by
    rw [map_sum]; exact Finset.sum_congr rfl (fun j hj => by rw [map_pow, hs j hj])
  simp only [map_mul, map_sub, map_pow, map_ofNat, hs1, hs2, h k hk.1 hk.2]

theorem map_S0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ) (u : ℕ → R)
    (v : ℕ → S) (h : ∀ j, 1 ≤ j → j < p → φ (u j) = v j) :
    φ (∑ k ∈ Finset.Ico 1 p, u k ^ 2) = ∑ k ∈ Finset.Ico 1 p, v k ^ 2 := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  rw [map_pow, h k hk.1 hk.2]

theorem structure_F {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (h3 : 3 ≤ p)
    (h1 : ∀ n : ℕ, (aperyB n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2) :
    ∃ F : Polynomial (ZMod (p ^ 5)),
      ((aperyB p : ℕ) : ZMod (p ^ 5)) = 1 + (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) +
        (p : ZMod (p ^ 5)) ^ 2 * F.eval (p : ZMod (p ^ 5)) ∧
      ((aperyB (p - 1) : ℕ) : ZMod (p ^ 5)) = 1 + (p : ZMod (p ^ 5)) ^ 2 * F.eval (-(p : ZMod (p ^ 5))) ∧
      F.coeff 0 = ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 ∧
      2 * F.coeff 2 = ∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 -
        2 * ((k : ℕ) : ZMod (p ^ 5))⁻¹ * ∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod (p ^ 5))⁻¹ -
        3 * ∑ j ∈ Finset.Ico 1 k, (((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) * (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by
  have e1 := evalF (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) p (p : ZMod (p ^ 5))
  have e2 := evalF (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) p (-(p : ZMod (p ^ 5)))
  have c := coeffF (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) p
  beta_reduce at e1 e2 c
  refine ⟨_, ?_, ?_, c.1, c.2⟩
  · rw [e1]; exact Bp_cast hp h3
  · rw [e2]; exact Bq_cast hp hodd h1

def AperyAlt : Prop := ∀ n : ℕ, (aperyB n : ℤ) = ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2

def Choose2pCong : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) =
      2 - 2 * (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2

def HarmonicCong : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod p)⁻¹) ^ 2 -
      2 * ((k : ℕ) : ZMod p)⁻¹ * ∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod p)⁻¹ -
      3 * ∑ j ∈ Finset.Ico 1 k, (((j : ℕ) : ZMod p)⁻¹) ^ 2) * (((k : ℕ) : ZMod p)⁻¹) ^ 2 = 0

theorem final_alg {R : Type*} [CommRing R] (x α β : R) (hx : x ^ 5 = 0) :
    (3 + x ^ 3 * α) ^ 3 * (1 + (x ^ 5 * β - x ^ 3 * α)) = 27 := by
  linear_combination (27 * β + x * α ^ 2 * (9 + x ^ 3 * α + 9 * (x ^ 5 * β - x ^ 3 * α) +
    x ^ 3 * α * (x ^ 5 * β - x ^ 3 * α)) + 27 * (x ^ 3 * α * β - x * α ^ 2)) * hx

theorem small3 : a 3 ≡ 27 [MOD 3 ^ 5] := by decide

theorem small5 : a 5 ≡ 27 [MOD 5 ^ 5] := by decide

theorem big (h1 : AperyAlt) (h2 : Choose2pCong) (h3 : HarmonicCong) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    a p ≡ 27 [MOD p ^ 5] := by
  have hodd : p ≠ 2 := by omega
  obtain ⟨F, hB, hBq, hc0, hc2⟩ := structure_F hp hodd (by omega) h1
  obtain ⟨r, hev⟩ := even_part F (p : ZMod (p ^ 5))
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := F)
  have hlin : F.eval (p : ZMod (p ^ 5)) = F.coeff 0 + (p : ZMod (p ^ 5)) * q.eval (p : ZMod (p ^ 5)) := by
    have := congrArg (Polynomial.eval (p : ZMod (p ^ 5))) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at this
    linear_combination this
  have hφu : ∀ j, 1 ≤ j → j < p →
      ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p) (((j : ℕ) : ZMod (p ^ 5))⁻¹) =
        ((j : ℕ) : ZMod p)⁻¹ := fun j hj1 hjp => phi_inv hp j hj1 hjp
  obtain ⟨z0, hz0⟩ := kernel_p hp (F.coeff 0) (by
    have := map_S0 (ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)) p
      (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) (fun j : ℕ => ((j : ℕ) : ZMod p)⁻¹) hφu
    beta_reduce at this
    rw [hc0, this]
    exact sum_inv_sq hp (by omega))
  obtain ⟨z2, hz2⟩ := kernel_p hp (2 * F.coeff 2) (by
    have := map_E (ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)) p
      (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) (fun j : ℕ => ((j : ℕ) : ZMod p)⁻¹) hφu
    beta_reduce at this
    rw [hc2, this]
    exact h3 p hp h7)
  have hH2 := h2 p hp h7
  rw [← hc0] at hH2
  have hx5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hBp' : ((aperyB p : ℕ) : ZMod (p ^ 5)) =
      3 + (p : ZMod (p ^ 5)) ^ 3 * (q.eval (p : ZMod (p ^ 5)) - z0) := by
    rw [hB, hH2, hlin, hz0]; ring
  have hE' : F.eval (-(p : ZMod (p ^ 5))) = 2 * F.coeff 0 + 2 * F.coeff 2 * (p : ZMod (p ^ 5)) ^ 2 +
      (p : ZMod (p ^ 5)) ^ 4 * r - F.eval (p : ZMod (p ^ 5)) := by
    linear_combination hev
  have hBq' : ((aperyB (p - 1) : ℕ) : ZMod (p ^ 5)) = 1 + ((p : ZMod (p ^ 5)) ^ 5 *
      (z2 + (p : ZMod (p ^ 5)) * r) - (p : ZMod (p ^ 5)) ^ 3 * (q.eval (p : ZMod (p ^ 5)) - z0)) := by
    rw [hBq, hE', hlin, hz2, hz0]; ring
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  rw [hBp', hBq']
  exact final_alg _ _ _ hx5

theorem main : AperyAlt → Choose2pCong → HarmonicCong → OMA.R_oeis_a357506_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a357506_R1.H1
  intro p hp hp3
  by_cases h7 : 7 ≤ p
  · exact big h1 h2 h3 p hp h7
  · interval_cases p
    · exact small3
    · norm_num at hp
    · exact small5
    · norm_num at hp

end OMA.A357506Full

-- Step oeis-a357506.R1.H1.R1.H1
-- Credit: @adammcarter

/-!
Step H1 of oeis-a357506.R1.H1.R1: the alternating form of the Apery numbers

B(n) = sum_k C(n,k)^2 C(n+k,k) equals sum_k (-1)^(n+k) C(n,k) C(n+k,k)^2.

Proof: expand one factor C(n+k,k) = sum_j C(n,j) C(k,j) (Vandermonde), swap the sums, and use
C(n,k) C(k,j) = C(n,j) C(n-j,k-j). For fixed j the inner alternating sum over k is an
(n-j)-th forward difference of x -> C(x,n), which equals C(n+j,j).
-/

namespace OMA.A357506Steps.H1Proof

open OMA.S_oeis_a357506

theorem inner_alt (m a r : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * ((m.choose i : ℕ) : ℤ) *
      (((a + i).choose (m + r) : ℕ) : ℤ) = ((a.choose r : ℕ) : ℤ) := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => ((x.choose (m + r) : ℕ) : ℤ)) m a
  rw [fwdDiff_iter_choose] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [h]

theorem vdm (n k : ℕ) :
    (((n + k).choose k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℤ) * ((k.choose j : ℕ) : ℤ) := by
  rw [← Nat.choose_symm_add, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega,
    Nat.choose_symm (by omega : j ≤ n)]
  push_cast
  ring

theorem sign (j m i : ℕ) (hi : i ≤ m) :
    (-1 : ℤ) ^ (j + m + (j + i)) = (-1) ^ (m - i) := by
  rw [show j + m + (j + i) = (m - i) + 2 * (j + i) by omega, pow_add, pow_mul]
  simp

theorem inner (j m : ℕ) :
    ∑ k ∈ Finset.range (j + m + 1), (-1 : ℤ) ^ (j + m + k) * (((j + m).choose k : ℕ) : ℤ) *
        ((k.choose j : ℕ) : ℤ) * (((j + m + k).choose k : ℕ) : ℤ) =
      (((j + m).choose j : ℕ) : ℤ) * (((j + m + j).choose j : ℕ) : ℤ) := by
  rw [show j + m + 1 = j + (m + 1) by omega, Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range j, (-1 : ℤ) ^ (j + m + k) * (((j + m).choose k : ℕ) : ℤ) *
      ((k.choose j : ℕ) : ℤ) * (((j + m + k).choose k : ℕ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt hk]
    simp
  rw [h0, zero_add, ← inner_alt m (j + m + j) j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have e1 : (j + m).choose (j + i) * (j + i).choose j = (j + m).choose j * m.choose i := by
    rw [Nat.choose_mul (by omega : j ≤ j + i)]
    congr 2 <;> omega
  have e2 : (j + m + (j + i)).choose (j + i) = (j + m + j + i).choose (m + j) := by
    rw [← Nat.choose_symm_add]
    congr 1 <;> omega
  have e1' : ((((j + m).choose (j + i)) : ℕ) : ℤ) * (((j + i).choose j : ℕ) : ℤ) =
      (((j + m).choose j : ℕ) : ℤ) * ((m.choose i : ℕ) : ℤ) := by
    exact_mod_cast e1
  rw [e2, sign j m i (by omega)]
  linear_combination (-1 : ℤ) ^ (m - i) * (((j + m + j + i).choose (m + j) : ℕ) : ℤ) * e1'

theorem inner' (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) *
        ((k.choose j : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) =
      ((n.choose j : ℕ) : ℤ) * (((n + j).choose j : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact inner j m

theorem main_H1 : OMA.A357506Full.AperyAlt := by
  intro n
  have hR : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * ((k.choose j : ℕ) : ℤ) *
          (((n + k).choose k : ℕ) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hv := vdm n k
    calc (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2
        = (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) *
            ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℤ) * ((k.choose j : ℕ) : ℤ) := by
          rw [← hv]; ring
      _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [hR, Finset.sum_comm]
  unfold aperyB
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.mul_sum, inner' n j (by omega)]
  ring

end OMA.A357506Steps.H1Proof

-- Step oeis-a357506.R1.H1.R1.H2
-- Credit: @adammcarter

/-!
Step H2 of oeis-a357506.R1.H1.R1: C(2p,p) = 2 - 2 p^2 sum 1/k^2 modulo p^5 (p prime, p at least 7)

With u_k = 1/k in ZMod (p^5): C(2p-1,p-1) = prod (1 + p u_k) and prod (1 - p u_k) = C(p-1,p-1) = 1,
so C(2p-1,p-1) = prod (1 - p^2 u_k^2) = 1 - p^2 S2 + p^4 (S2^2 - S4)/2 modulo p^6, where
S2 = sum u_k^2 and S4 = sum u_k^4. Both S2 and S4 vanish modulo p (p at least 7), so the last
term is a multiple of p^5.
-/

namespace OMA.A357506Steps.H2Proof

open OMA.A357506Full

theorem quad_expand {R : Type*} [CommRing R] (s : Finset ℕ) (a : ℕ → R) (y : R) :
    ∃ c r : R, ∏ i ∈ s, (1 + a i * y) = 1 + (∑ i ∈ s, a i) * y + c * y ^ 2 + y ^ 3 * r ∧
      2 * c = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c, r, h1, h2⟩ := ih
    refine ⟨c + a j * ∑ i ∈ s, a i, r + a j * c + a j * y * r, ?_, ?_⟩
    · rw [Finset.prod_insert hj, Finset.sum_insert hj, h1]; ring
    · rw [Finset.sum_insert hj, Finset.sum_insert hj]; linear_combination h2

theorem sum_pow4_range (p n : ℕ) :
    30 * ∑ i ∈ Finset.range n, ((i : ℕ) : ZMod p) ^ 4 =
      (n : ZMod p) * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_inv_pow4 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (((k : ZMod p)⁻¹) ^ 2) ^ 2 = 0 := by
  have := Fact.mk hp
  have hne : ∀ k ∈ Finset.Ico 1 p, (k : ZMod p) ≠ 0 := by
    intro k hk h
    rw [Finset.mem_Ico] at hk
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h
  have hb : ∑ k ∈ Finset.Ico 1 p, (((k : ZMod p)⁻¹) ^ 2) ^ 2 =
      ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ 4 := by
    apply Finset.sum_nbij' (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val)
      (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val)
    · intro k hk
      have h0 := hne k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
      exact inv_ne_zero h0
    · intro k hk
      have h0 := hne k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
      exact inv_ne_zero h0
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
    · intro k hk
      rw [ZMod.natCast_zmod_val]
      ring
  rw [hb]
  have h30 := sum_pow4_range p p
  rw [Finset.sum_range_eq_add_Ico _ hp.pos, ZMod.natCast_self] at h30
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_mul] at h30
  have h30ne : (30 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((30 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    interval_cases p <;> first | (norm_num at h'; done) | (norm_num at hp; done)
  exact (mul_eq_zero.1 h30).resolve_left h30ne

theorem two_choose (p : ℕ) (hp : 1 ≤ p) :
    (2 * p).choose p = 2 * (p + (p - 1)).choose (p - 1) := by
  have e := Nat.add_one_mul_choose_eq (p + (p - 1)) (p - 1)
  rw [show p + (p - 1) + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] at e
  apply Nat.eq_of_mul_eq_mul_right hp
  linarith

theorem main_H2 : OMA.A357506Full.Choose2pCong := by
  intro p hp h7
  have hodd : p ≠ 2 := by omega
  have hpos : 1 ≤ p := hp.one_le
  have hadd := choose_add hp (p - 1) (by omega)
  have hsub := choose_sub hp (p - 1) (by omega)
  rw [show p - 1 + 1 = p by omega] at hadd hsub
  rw [Nat.choose_self, Nat.cast_one, Even.neg_one_pow (hp.even_sub_one hodd), one_mul] at hsub
  have hC : (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) =
      2 * ∏ j ∈ Finset.Ico 1 p, (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) := by
    rw [two_choose p hpos, Nat.cast_mul, hadd]; norm_num
  have hprod : ∏ j ∈ Finset.Ico 1 p, (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) =
      ∏ j ∈ Finset.Ico 1 p, (1 + (((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * (-(p : ZMod (p ^ 5)) ^ 2)) := by
    calc ∏ j ∈ Finset.Ico 1 p, (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))
        = (∏ j ∈ Finset.Ico 1 p, (1 + ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)))) *
            ∏ j ∈ Finset.Ico 1 p, (1 - ((j : ℕ) : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5))) := by
          rw [← hsub, mul_one]
      _ = _ := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun j _ => by ring)
  obtain ⟨c, r, hexp, h2c⟩ := quad_expand (Finset.Ico 1 p)
    (fun j : ℕ => (((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) (-(p : ZMod (p ^ 5)) ^ 2)
  have hφu : ∀ j, 1 ≤ j → j < p →
      ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p) (((j : ℕ) : ZMod (p ^ 5))⁻¹) =
        ((j : ℕ) : ZMod p)⁻¹ := fun j hj1 hjp => phi_inv hp j hj1 hjp
  have hφu2 : ∀ j, 1 ≤ j → j < p →
      ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)
        ((((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) = (((j : ℕ) : ZMod p)⁻¹) ^ 2 := by
    intro j hj1 hjp
    rw [map_pow, hφu j hj1 hjp]
  obtain ⟨z, hz⟩ := kernel_p hp (2 * c) (by
    have m2 := map_S0 (ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)) p
      (fun j : ℕ => ((j : ℕ) : ZMod (p ^ 5))⁻¹) (fun j : ℕ => ((j : ℕ) : ZMod p)⁻¹) hφu
    have m4 := map_S0 (ZMod.castHom (dvd_pow_self p (by norm_num : (5 : ℕ) ≠ 0)) (ZMod p)) p
      (fun j : ℕ => (((j : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2) (fun j : ℕ => (((j : ℕ) : ZMod p)⁻¹) ^ 2) hφu2
    beta_reduce at m2 m4
    rw [h2c, map_sub, map_pow, m2, m4, sum_inv_sq hp (by omega), sum_inv_pow4 hp h7]
    ring)
  have hx5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hC, hprod, hexp]
  linear_combination (p : ZMod (p ^ 5)) ^ 4 * hz + (z - 2 * (p : ZMod (p ^ 5)) * r) * hx5

end OMA.A357506Steps.H2Proof

-- Step oeis-a357506.R1.H1.R1.H3
-- Credit: @adammcarter

/-!
Step H3 of oeis-a357506.R1.H1.R1: a weight-4 harmonic-sum congruence modulo p (p prime, p at least 7)

With u_k = 1/k in ZMod p, A_k = sum_{j<k} u_j and Q_k = sum_{j<k} u_j^2, the step says
sum_{k<p} (A_k^2 - 2 u_k A_k - 3 Q_k) u_k^2 = 0.

Main tool (a duality of Hoffman type): the binomial transform T g n = sum_k (-1)^k C(n,k) g(k) turns
multiplying by u_k into a running sum with weights u_m, and a running sum into a factor u_n. At
n = p-1 every (-1)^k C(p-1,k) is 1, so T g (p-1) is the plain sum of g. This gives
sum_k u_k^2 S_k(1,1) = - sum_k u_k sum_{j at most k} u_j^3. The rest uses the reflection k -> p-k,
the vanishing of sum u_k, sum u_k^2, sum u_k^4 modulo p, and the product rule for nested sums.
-/

namespace OMA.A357506Steps.H3Proof

open Finset

/-- The binomial transform. -/
def T (p : ℕ) (g : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  ∑ k ∈ range (n + 1), (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) * g k

theorem T_congr {p : ℕ} (g h : ℕ → ZMod p) (n : ℕ) (hgh : ∀ k, k ≤ n → g k = h k) :
    T p g n = T p h n := by
  unfold T
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [hgh k (by omega)]

theorem T_succ {p : ℕ} (g : ℕ → ZMod p) (n : ℕ) :
    T p g (n + 1) = g 0 - ∑ k ∈ range (n + 1),
      (-1 : ZMod p) ^ k * (((n + 1).choose (k + 1) : ℕ) : ZMod p) * g (k + 1) := by
  unfold T
  rw [sum_range_succ']
  simp only [pow_succ, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem T_pascal {p : ℕ} (g : ℕ → ZMod p) (n : ℕ) :
    T p g (n + 1) = T p g n - ∑ k ∈ range (n + 1),
      (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) * g (k + 1) := by
  rw [T_succ]
  have hn : T p g n = g 0 - ∑ k ∈ range (n + 1),
      (-1 : ZMod p) ^ k * ((n.choose (k + 1) : ℕ) : ZMod p) * g (k + 1) := by
    unfold T
    rw [sum_range_succ' _ n, sum_range_succ _ n, Nat.choose_succ_self]
    simp only [pow_succ, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    ring
  rw [hn, sub_sub, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem absorb {p : ℕ} (u : ℕ → ZMod p) (n k : ℕ) (hu : ((n + 1 : ℕ) : ZMod p) * u (n + 1) = 1) :
    ((n.choose k : ℕ) : ZMod p) =
      u (n + 1) * ((k + 1 : ℕ) : ZMod p) * (((n + 1).choose (k + 1) : ℕ) : ZMod p) := by
  have e := Nat.add_one_mul_choose_eq n k
  have e' : ((n + 1 : ℕ) : ZMod p) * ((n.choose k : ℕ) : ZMod p) =
      (((n + 1).choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e
  linear_combination (-((n.choose k : ℕ) : ZMod p)) * hu + u (n + 1) * e'

theorem T_div {p : ℕ} (u g : ℕ → ZMod p) (hg0 : g 0 = 0)
    (hu : ∀ k, 1 ≤ k → k < p → ((k : ℕ) : ZMod p) * u k = 1) :
    ∀ n, n < p → T p (fun k => u k * g k) n = ∑ m ∈ Ico 1 (n + 1), u m * T p g m := by
  intro n
  induction n with
  | zero => intro _; simp [T, hg0]
  | succ n ih =>
    intro hn
    rw [T_pascal, ih (by omega), sum_Ico_succ_top (by omega : 1 ≤ n + 1), T_succ g n, hg0]
    have hs : ∑ k ∈ range (n + 1), (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) *
        (u (k + 1) * g (k + 1)) = u (n + 1) * ∑ k ∈ range (n + 1),
          (-1 : ZMod p) ^ k * (((n + 1).choose (k + 1) : ℕ) : ZMod p) * g (k + 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [absorb u n k (hu (n + 1) (by omega) hn)]
      have h1 := hu (k + 1) (by omega) (by omega)
      linear_combination (-1 : ZMod p) ^ k * u (n + 1) *
        (((n + 1).choose (k + 1) : ℕ) : ZMod p) * g (k + 1) * h1
    rw [hs]
    ring

theorem T_ps {p : ℕ} (u v : ℕ → ZMod p)
    (hu : ∀ k, 1 ≤ k → k < p → ((k : ℕ) : ZMod p) * u k = 1) (n : ℕ) (hn : n + 1 < p) :
    T p (fun k => ∑ j ∈ Ico 1 (k + 1), v j) (n + 1) =
      u (n + 1) * T p (fun k => ((k : ℕ) : ZMod p) * v k) (n + 1) := by
  rw [T_pascal, T_succ (fun k => ((k : ℕ) : ZMod p) * v k) n]
  have hG : ∀ k, ∑ j ∈ Ico 1 (k + 1 + 1), v j = (∑ j ∈ Ico 1 (k + 1), v j) + v (k + 1) :=
    fun k => sum_Ico_succ_top (by omega) _
  simp only [hG, mul_add, sum_add_distrib]
  have hT : T p (fun k => ∑ j ∈ Ico 1 (k + 1), v j) n = ∑ k ∈ range (n + 1),
      (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) * ∑ j ∈ Ico 1 (k + 1), v j := rfl
  rw [← hT]
  have hs : ∑ k ∈ range (n + 1), (-1 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) * v (k + 1) =
      u (n + 1) * ∑ k ∈ range (n + 1), (-1 : ZMod p) ^ k *
        (((n + 1).choose (k + 1) : ℕ) : ZMod p) * (((k + 1 : ℕ) : ZMod p) * v (k + 1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [absorb u n k (hu (n + 1) (by omega) hn)]
    ring
  rw [hs]
  simp only [Nat.cast_zero, zero_mul]
  ring

theorem T_one {p : ℕ} (u : ℕ → ZMod p) (hu0 : u 0 = 0)
    (hu : ∀ k, 1 ≤ k → k < p → ((k : ℕ) : ZMod p) * u k = 1) (n : ℕ) (hn : n + 1 < p) :
    T p (fun k => ((k : ℕ) : ZMod p) * u k) (n + 1) = -1 := by
  have halt := congrArg (Int.cast : ℤ → ZMod p) (Int.alternating_sum_range_choose (n := n + 1))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.add_one_ne_zero, if_false, Int.cast_zero] at halt
  rw [sum_range_succ'] at halt
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at halt
  rw [T_succ]
  have hs : ∑ k ∈ range (n + 1), (-1 : ZMod p) ^ k * (((n + 1).choose (k + 1) : ℕ) : ZMod p) *
      (((k + 1 : ℕ) : ZMod p) * u (k + 1)) =
      -∑ k ∈ range (n + 1), (-1 : ZMod p) ^ (k + 1) * (((n + 1).choose (k + 1) : ℕ) : ZMod p) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [hu (k + 1) (by omega) (by omega)]
    ring
  rw [hs, hu0]
  linear_combination halt

theorem CP {p : ℕ} (hp : p.Prime) : ∀ k, k < p →
    (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) = 1
  | 0, _ => by simp
  | k + 1, hk => by
    have := Fact.mk hp
    have ih := CP hp k (by omega)
    have e := Nat.choose_succ_right_eq (p - 1) k
    have e' : (((p - 1).choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        (((p - 1).choose k : ℕ) : ZMod p) * (-((k + 1 : ℕ) : ZMod p)) := by
      have h2 : (((p - 1 - k : ℕ)) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
        have h3 : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, show p - 1 - k + (k + 1) = p by omega, ZMod.natCast_self]
        linear_combination h3
      rw [← h2]
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk
    have e2 : (((p - 1).choose (k + 1) : ℕ) : ZMod p) = -(((p - 1).choose k : ℕ) : ZMod p) := by
      apply mul_right_cancel₀ hne
      linear_combination e'
    rw [e2, pow_succ]
    linear_combination ih

theorem T_top {p : ℕ} (hp : p.Prime) (g : ℕ → ZMod p) :
    T p g (p - 1) = ∑ k ∈ range p, g k := by
  unfold T
  rw [show p - 1 + 1 = p by have := hp.two_le; omega]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [CP hp k hk, one_mul]

theorem twice_s11 {R : Type*} [CommRing R] (u : ℕ → R) : ∀ k,
    2 * ∑ j ∈ Ico 1 (k + 1), u j * ∑ i ∈ Ico 1 (j + 1), u i =
      (∑ j ∈ Ico 1 (k + 1), u j) ^ 2 + ∑ j ∈ Ico 1 (k + 1), u j ^ 2
  | 0 => by simp
  | k + 1 => by
    simp only [sum_Ico_succ_top (show 1 ≤ k + 1 by omega)]
    linear_combination twice_s11 u k

theorem stuffle {R : Type*} [CommRing R] (a b : ℕ → R) : ∀ n,
    ∑ k ∈ Ico 1 n, (a k * ∑ j ∈ Ico 1 k, b j + b k * ∑ j ∈ Ico 1 k, a j) =
      (∑ k ∈ Ico 1 n, a k) * (∑ k ∈ Ico 1 n, b k) - ∑ k ∈ Ico 1 n, a k * b k
  | 0 => by simp
  | n + 1 => by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [sum_Ico_succ_top h, sum_Ico_succ_top h, sum_Ico_succ_top h, sum_Ico_succ_top h,
        stuffle a b n]
      ring

theorem inv_perm {p : ℕ} (hp : p.Prime) {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    ∑ k ∈ Ico 1 p, f ((k : ZMod p)⁻¹) = ∑ k ∈ Ico 1 p, f (k : ZMod p) := by
  have := Fact.mk hp
  have hne : ∀ k ∈ Ico 1 p, (k : ZMod p) ≠ 0 := by
    intro k hk h
    rw [mem_Ico] at hk
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h
  apply sum_nbij' (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val) (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val)
  · intro k hk
    have h0 := hne k hk
    rw [mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact inv_ne_zero h0
  · intro k hk
    have h0 := hne k hk
    rw [mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact inv_ne_zero h0
  · intro k hk
    rw [mem_Ico] at hk
    rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
  · intro k hk
    rw [mem_Ico] at hk
    rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
  · intro k hk
    rw [ZMod.natCast_zmod_val]

theorem sum_inv {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) = 0 := by
  have := Fact.mk hp
  rw [inv_perm hp (fun x => x)]
  have h2 : ∀ n : ℕ, 2 * ∑ i ∈ range n, ((i : ℕ) : ZMod p) = (n : ZMod p) * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h := h2 p
  rw [sum_range_eq_add_Ico _ hp.pos, ZMod.natCast_self] at h
  simp only [Nat.cast_zero, zero_add, zero_mul] at h
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h'
    have h'' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
    rw [ZMod.natCast_eq_zero_iff] at h''
    have := Nat.le_of_dvd (by norm_num) h''
    omega
  exact (mul_eq_zero.1 h).resolve_left h2ne

theorem sum_inv_pow4 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 = 0 := by
  have := Fact.mk hp
  rw [inv_perm hp (fun x => x ^ 4)]
  have h30 : ∀ n : ℕ, 30 * ∑ i ∈ range n, ((i : ℕ) : ZMod p) ^ 4 =
      (n : ZMod p) * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h := h30 p
  rw [sum_range_eq_add_Ico _ hp.pos, ZMod.natCast_self] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_mul] at h
  have h30ne : (30 : ZMod p) ≠ 0 := by
    intro h'
    have h'' : ((30 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
    rw [ZMod.natCast_eq_zero_iff] at h''
    have := Nat.le_of_dvd (by norm_num) h''
    interval_cases p <;> first | (norm_num at h''; done) | (norm_num at hp; done)
  exact (mul_eq_zero.1 h).resolve_left h30ne

/-- The reflection k -> p - k on the partial sums of u. -/
theorem refl_A {p : ℕ} (u : ℕ → ZMod p) (hrefl : ∀ k, k ≤ p → u (p - k) = -u k)
    (hA : ∑ j ∈ Ico 1 p, u j = 0) : ∀ k, k < p →
    ∑ j ∈ Ico 1 (p - k), u j = ∑ j ∈ Ico 1 (k + 1), u j
  | 0, _ => by simpa using hA
  | k + 1, hk => by
    have ih := refl_A u hrefl hA k (by omega)
    have e : ∑ j ∈ Ico 1 (p - k), u j = ∑ j ∈ Ico 1 (p - (k + 1)), u j + u (p - (k + 1)) := by
      rw [show p - k = p - (k + 1) + 1 by omega]
      exact sum_Ico_succ_top (by omega) _
    rw [sum_Ico_succ_top (by omega : 1 ≤ k + 1), ← ih, e, hrefl (k + 1) (by omega)]
    ring

theorem refl_H31 {p : ℕ} (u : ℕ → ZMod p) (hrefl : ∀ k, k ≤ p → u (p - k) = -u k)
    (hA : ∑ j ∈ Ico 1 p, u j = 0) :
    2 * ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j + ∑ k ∈ Ico 1 p, u k ^ 4 = 0 := by
  have hr := sum_Ico_reflect (fun k => u k ^ 3 * ∑ j ∈ Ico 1 k, u j) 1 (show p ≤ p + 1 by omega)
  rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at hr
  have hr2 : ∑ k ∈ Ico 1 p, u (p - k) ^ 3 * ∑ j ∈ Ico 1 (p - k), u j =
      ∑ k ∈ Ico 1 p, -(u k ^ 3 * ∑ j ∈ Ico 1 k, u j + u k ^ 4) := by
    apply sum_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    rw [hrefl k (by omega), refl_A u hrefl hA k hk.2, sum_Ico_succ_top hk.1]
    ring
  rw [hr2, sum_neg_distrib, sum_add_distrib] at hr
  linear_combination -hr

theorem main_H3 : OMA.A357506Full.HarmonicCong := by
  intro p hp h7
  have := Fact.mk hp
  set u : ℕ → ZMod p := fun k => ((k : ℕ) : ZMod p)⁻¹ with hu_def
  have hu0 : u 0 = 0 := by simp [u]
  have hu : ∀ k, 1 ≤ k → k < p → ((k : ℕ) : ZMod p) * u k = 1 := by
    intro k hk1 hkp
    apply mul_inv_cancel₀
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk1 hkp
  have hrefl : ∀ k, k ≤ p → u (p - k) = -u k := by
    intro k hk
    simp only [u]
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, inv_neg]
  have H1z : ∑ j ∈ Ico 1 p, u j = 0 := sum_inv hp (by omega)
  have H2z : ∑ j ∈ Ico 1 p, u j ^ 2 = 0 := OMA.A357506Full.sum_inv_sq hp (by omega)
  have H4z : ∑ j ∈ Ico 1 p, u j ^ 4 = 0 := sum_inv_pow4 hp h7
  -- the duality
  set s1 : ℕ → ZMod p := fun k => ∑ j ∈ Ico 1 (k + 1), u j with hs1
  set s11 : ℕ → ZMod p := fun k => ∑ j ∈ Ico 1 (k + 1), u j * s1 j with hs11
  have c1 : ∀ n, n + 1 < p → T p s1 (n + 1) = -u (n + 1) := by
    intro n hn
    rw [hs1, T_ps u u hu n hn, T_one u hu0 hu n hn]
    ring
  have c2 : ∀ n, n + 1 < p → T p s11 (n + 1) = -u (n + 1) ^ 2 := by
    intro n hn
    rw [hs11, T_ps u (fun j => u j * s1 j) hu n hn]
    rw [T_congr (fun k => ((k : ℕ) : ZMod p) * (u k * s1 k)) s1 (n + 1) (by
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp [s1]
      · rw [← mul_assoc, hu k hpos (by omega), one_mul])]
    rw [c1 n hn]
    ring
  have c3 : ∀ n, n < p → T p (fun k => u k * s11 k) n = -∑ m ∈ Ico 1 (n + 1), u m ^ 3 := by
    intro n hn
    rw [T_div u s11 (by simp [s11]) hu n hn, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [c2 m' (by omega)]
    ring
  have c4 : ∀ n, n < p → T p (fun k => u k * (u k * s11 k)) n =
      -∑ m ∈ Ico 1 (n + 1), u m * ∑ j ∈ Ico 1 (m + 1), u j ^ 3 := by
    intro n hn
    rw [T_div u (fun k => u k * s11 k) (by simp [hu0]) hu n hn, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    rw [c3 m (by omega)]
    ring
  have hXY := c4 (p - 1) (by omega)
  rw [T_top hp, show p - 1 + 1 = p by omega, sum_range_eq_add_Ico _ hp.pos] at hXY
  simp only [hu0, zero_mul, zero_add] at hXY
  -- atoms
  have eX : 2 * ∑ k ∈ Ico 1 p, u k * (u k * s11 k) =
      ∑ k ∈ Ico 1 p, (∑ j ∈ Ico 1 k, u j) ^ 2 * u k ^ 2 + ∑ k ∈ Ico 1 p, u k ^ 2 * ∑ j ∈ Ico 1 k, u j ^ 2 +
        2 * ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j + 2 * ∑ k ∈ Ico 1 p, u k ^ 4 := by
    have pt : ∀ k ∈ Ico 1 p, 2 * (u k * (u k * s11 k)) =
        (∑ j ∈ Ico 1 k, u j) ^ 2 * u k ^ 2 + u k ^ 2 * ∑ j ∈ Ico 1 k, u j ^ 2 +
          2 * (u k ^ 3 * ∑ j ∈ Ico 1 k, u j) + 2 * u k ^ 4 := by
      intro k hk
      rw [mem_Ico] at hk
      have h := twice_s11 u k
      rw [sum_Ico_succ_top hk.1 (fun j => u j), sum_Ico_succ_top hk.1 (fun j => u j ^ 2)] at h
      have hs : s11 k = ∑ j ∈ Ico 1 (k + 1), u j * ∑ i ∈ Ico 1 (j + 1), u i := rfl
      rw [hs]
      linear_combination u k ^ 2 * h
    rw [mul_sum, sum_congr rfl pt, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum]
  have eY : ∑ m ∈ Ico 1 p, u m * ∑ j ∈ Ico 1 (m + 1), u j ^ 3 =
      ∑ m ∈ Ico 1 p, u m * ∑ j ∈ Ico 1 m, u j ^ 3 + ∑ m ∈ Ico 1 p, u m ^ 4 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    rw [sum_Ico_succ_top hm.1]
    ring
  have eD1 := stuffle u (fun j => u j ^ 3) p
  have eD2 := stuffle (fun j => u j ^ 2) (fun j => u j ^ 2) p
  have eR := refl_H31 u hrefl H1z
  simp only at eD1 eD2
  have eT : ∑ k ∈ Ico 1 p, ((∑ j ∈ Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Ico 1 k, u j -
      3 * ∑ j ∈ Ico 1 k, u j ^ 2) * u k ^ 2 =
      ∑ k ∈ Ico 1 p, (∑ j ∈ Ico 1 k, u j) ^ 2 * u k ^ 2 -
        2 * ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j -
        3 * ∑ k ∈ Ico 1 p, u k ^ 2 * ∑ j ∈ Ico 1 k, u j ^ 2 := by
    have pt2 : ∀ k ∈ Ico 1 p, ((∑ j ∈ Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Ico 1 k, u j -
        3 * ∑ j ∈ Ico 1 k, u j ^ 2) * u k ^ 2 = (∑ j ∈ Ico 1 k, u j) ^ 2 * u k ^ 2 -
          2 * (u k ^ 3 * ∑ j ∈ Ico 1 k, u j) - 3 * (u k ^ 2 * ∑ j ∈ Ico 1 k, u j ^ 2) :=
      fun k _ => by ring
    rw [sum_congr rfl pt2, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have eD1' : ∑ k ∈ Ico 1 p, u k * ∑ j ∈ Ico 1 k, u j ^ 3 + ∑ k ∈ Ico 1 p, u k ^ 3 * ∑ j ∈ Ico 1 k, u j =
      (∑ k ∈ Ico 1 p, u k) * (∑ k ∈ Ico 1 p, u k ^ 3) - ∑ k ∈ Ico 1 p, u k ^ 4 := by
    rw [← sum_add_distrib]
    have h4 : ∑ k ∈ Ico 1 p, u k * u k ^ 3 = ∑ k ∈ Ico 1 p, u k ^ 4 :=
      sum_congr rfl (fun k _ => by ring)
    rw [← h4, ← eD1]
  have eD2' : 2 * ∑ k ∈ Ico 1 p, u k ^ 2 * ∑ j ∈ Ico 1 k, u j ^ 2 =
      (∑ k ∈ Ico 1 p, u k ^ 2) ^ 2 - ∑ k ∈ Ico 1 p, u k ^ 4 := by
    have h4 : ∑ k ∈ Ico 1 p, u k ^ 2 * u k ^ 2 = ∑ k ∈ Ico 1 p, u k ^ 4 :=
      sum_congr rfl (fun k _ => by ring)
    rw [← h4, pow_two (∑ k ∈ Ico 1 p, u k ^ 2), ← eD2, two_mul, ← sum_add_distrib]
  show ∑ k ∈ Ico 1 p, ((∑ j ∈ Ico 1 k, u j) ^ 2 - 2 * u k * ∑ j ∈ Ico 1 k, u j -
      3 * ∑ j ∈ Ico 1 k, u j ^ 2) * u k ^ 2 = 0
  rw [eT]
  linear_combination -eX + 2 * hXY - 2 * eY - 2 * eD1' - 2 * eD2' - eR -
    2 * (∑ k ∈ Ico 1 p, u k ^ 3) * H1z - 2 * (∑ k ∈ Ico 1 p, u k ^ 2) * H2z + H4z

end OMA.A357506Steps.H3Proof

theorem OMA.solution : OMA.R_oeis_a357506_R1.H1 := by
  exact OMA.A357506Full.main OMA.A357506Steps.H1Proof.main_H1 OMA.A357506Steps.H2Proof.main_H2
    OMA.A357506Steps.H3Proof.main_H3

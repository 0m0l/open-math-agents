import OMAReductions.R_oeis_a357506_R1
import Mathlib

-- Reduction oeis-a357506.R1.H1.R1 of step oeis-a357506.R1.H1
-- Credit: @adammcarter

/-!
# Apery supercongruence a(p) = 27 mod p^5 from three classical congruences

Reduces `OMA.R_oeis_a357506_R1.H1` (for every prime p at least 3, a(p) = B(p)^3 B(p-1) is
27 modulo p^5, B the Apery numbers) to three statements:

* H1: the alternating form B(n) = sum_k (-1)^(n+k) C(n,k) C(n+k,k)^2 of the Apery numbers;
* H2: C(2p,p) = 2 - 2 p^2 sum_{k<p} 1/k^2 modulo p^5 for primes p at least 7;
* H3: a single harmonic-sum congruence modulo p (not p^5) for primes p at least 7.

The proof writes B(p) = 1 + C(2p,p) + p^2 F(p) and B(p-1) = 1 + p^2 F(-p) for one explicit
polynomial F over ZMod (p^5), uses that F(p) + F(-p) only sees the even coefficients of F,
shows the constant coefficient is divisible by p (sum of 1/k^2 vanishes mod p, proved here)
and the degree-2 coefficient is divisible by p (H3), and finishes with p^5 = 0.
The primes 3 and 5 are checked directly.
-/

namespace OMA.R_oeis_a357506_R1_H1_R1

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

def H1 : Prop := ∀ n : ℕ, (aperyB n : ℤ) = ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2

def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) =
      2 - 2 * (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2

def H3 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∑ k ∈ Finset.Ico 1 p, ((∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod p)⁻¹) ^ 2 -
      2 * ((k : ℕ) : ZMod p)⁻¹ * ∑ j ∈ Finset.Ico 1 k, ((j : ℕ) : ZMod p)⁻¹ -
      3 * ∑ j ∈ Finset.Ico 1 k, (((j : ℕ) : ZMod p)⁻¹) ^ 2) * (((k : ℕ) : ZMod p)⁻¹) ^ 2 = 0

theorem final_alg {R : Type*} [CommRing R] (x α β : R) (hx : x ^ 5 = 0) :
    (3 + x ^ 3 * α) ^ 3 * (1 + (x ^ 5 * β - x ^ 3 * α)) = 27 := by
  linear_combination (27 * β + x * α ^ 2 * (9 + x ^ 3 * α + 9 * (x ^ 5 * β - x ^ 3 * α) +
    x ^ 3 * α * (x ^ 5 * β - x ^ 3 * α)) + 27 * (x ^ 3 * α * β - x * α ^ 2)) * hx

theorem small3 : a 3 ≡ 27 [MOD 3 ^ 5] := by decide

theorem small5 : a 5 ≡ 27 [MOD 5 ^ 5] := by decide

theorem big (h1 : H1) (h2 : H2) (h3 : H3) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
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

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357506_R1.H1 := by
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

end OMA.R_oeis_a357506_R1_H1_R1

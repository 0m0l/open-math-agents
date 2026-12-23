import OMAStatements.S_oeis_a357506
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

namespace OMA.R_oeis_a357506_R1

open OMA.S_oeis_a357506

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 3 ≤ p → a p ≡ 27 [MOD p ^ 5])

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → a (p ^ r) ≡ a (p ^ (r - 1)) [MOD p ^ (3 * r + 3)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357506.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a357506_R1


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

theorem oeis_a357506_case1Proof : OMA.R_oeis_a357506_R1.H1 := by
  exact OMA.A357506Full.main OMA.A357506Steps.H1Proof.main_H1 OMA.A357506Steps.H2Proof.main_H2
    OMA.A357506Steps.H3Proof.main_H3


-- Direct proof of step oeis-a357506.R1.H2 (Bala's supercongruence a(p^r) = a(p^(r-1)) mod p^(3r+3)).
-- Credit: @adammcarter
-- It assembles, as ordinary lemmas, our split of this step: the cancellation argument (reduction R1.H2.R1),
-- the sharp Coster-type congruences for B and P (and their sub-steps), the block lemma, the moment bound,
-- the mod p^3 facts, and Jacobsthal's congruence for central binomials. Each section below was checked
-- on its own first; the final theorem chains them together.

-- ===== R1H2R1 =====
-- Reduction oeis-a357506.R1.H2.R1 of step oeis-a357506.R1.H2
-- Credit: @adammcarter

/-!
# Bala's supercongruence a(p^r) = a(p^(r-1)) mod p^(3r+3) as a cancellation

Reduces OMA.R_oeis_a357506_R1.H2 (a = B^3 B(n-1), B the Apery numbers) to three statements
about single sequences, with K(s) the central binomial C(2 p^s, p^s):

* H1: 6 B(p^r) K(r-1) = B(p^(r-1)) (K(r-1) + 5 K(r)) mod p^(3r+3), for primes p at least 5 and
  r at least 2. In words: B(p^r)/B(p^(r-1)) = 1 + (5/6)(K(r)/K(r-1) - 1).
* H2: 2 B(p^r - 1) K(r-1) + 5 B(p^(r-1) - 1) K(r) = 7 B(p^(r-1) - 1) K(r-1) mod p^(3r+3), same
  range. In words: B(p^r - 1)/B(p^(r-1) - 1) = 1 - (5/2)(K(r)/K(r-1) - 1).
* H3: K(r) = K(r-1) mod p^(3r) for r at least 1 (the classical Jacobsthal congruence).

H1 and H2 are sharper forms of the Coster and Beukers congruences for B, found numerically.
The weights cancel: 3 (5/6) = 5/2. The proof checks this cancellation exactly: the error is a
multiple of (K(r) - K(r-1))^2, which is 0 mod p^(3r+3) by H3; and it cancels the unit
432 K(r-1)^4, using K(s) = 2 mod p (from H3 by induction).
-/

namespace OMA.R_oeis_a357506_R1_H2_R1

open OMA.S_oeis_a357506







theorem central_mod_p (h3 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)])) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ s : ℕ, (2 * p ^ s).choose (p ^ s) ≡ 2 [MOD p]
  | 0 => by simp [Nat.ModEq]
  | s + 1 => by
    have h := h3 p (s + 1) hp h5 (by omega)
    rw [Nat.add_sub_cancel] at h
    exact (Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) h).trans (central_mod_p h3 p hp h5 s)

theorem not_dvd_central (h3 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)])) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    ¬ p ∣ (2 * p ^ s).choose (p ^ s) := by
  intro hd
  have h2 : p ∣ 2 := (Nat.modEq_zero_iff_dvd).1
    ((central_mod_p h3 p hp h5 s).symm.trans ((Nat.modEq_zero_iff_dvd).2 hd))
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem unit_K (h3 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)])) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) :
    IsUnit (((432 * ((2 * p ^ (r - 1)).choose (p ^ (r - 1))) ^ 4 : ℕ) : ZMod (p ^ (3 * r + 3)))) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · have h' : p ∣ 2 ^ 4 * 3 ^ 3 := by norm_num; exact h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
    · have := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp h''); omega
    · have := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp h''); omega
  · exact not_dvd_central h3 p hp h5 _ (Nat.Prime.dvd_of_dvd_pow hp h)

theorem sq_zero (h3 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)])) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) (hr : 1 ≤ r) :
    ((((2 * p ^ r).choose (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3))) -
      (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))) ^ 2 = 0 := by
  have : NeZero (p ^ (3 * r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := (Nat.modEq_iff_dvd).1 (h3 p r hp h5 hr)
  have h2 : ((p ^ (3 * r + 3) : ℕ) : ℤ) ∣
      ((((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) - (((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ)) ^ 2 := by
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd h 2)
    push_cast
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2
  push_cast at h4
  linear_combination h4

theorem main : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 6 * OMA.S_oeis_a357506.aperyB (p ^ r) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 2 * OMA.S_oeis_a357506.aperyB (p ^ r - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ r).choose (p ^ r) ≡ 7 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)]) → OMA.R_oeis_a357506_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a357506_R1.H2
  intro p r hp h5 hr
  have e1 := h1 p r hp h5 hr
  have e2 := h2 p r hp h5 hr
  rw [← ZMod.natCast_eq_natCast_iff] at e1 e2
  have e3 := sq_zero h3 p hp h5 r (by omega)
  have hu := unit_K h3 p hp h5 r
  push_cast at e1 e2 hu
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  apply hu.mul_left_cancel
  set X := ((aperyB (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set Y := ((aperyB (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set S := ((aperyB (p ^ r - 1) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set T := ((aperyB (p ^ (r - 1) - 1) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set K := (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3)))
  set L := (((2 * p ^ r).choose (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3)))
  linear_combination ((6 * X * K) ^ 2 + 6 * X * K * (Y * (K + 5 * L)) + (Y * (K + 5 * L)) ^ 2) *
      (2 * S * K) * e1 + (Y * (K + 5 * L)) ^ 3 * e2 -
      Y ^ 3 * T * (1800 * K ^ 2 + 2000 * K * (L - K) + 625 * (L - K) ^ 2) * e3

end OMA.R_oeis_a357506_R1_H2_R1

-- ===== Jacobsthal =====
-- Step oeis-a357506.R1.H2.R1.H3
-- Credit: @adammcarter

/-!
# Step H3 of oeis-a357506.R1.H2.R1: Jacobsthal's congruence for central binomials

For primes p at least 5 and r at least 1: C(2 p^r, p^r) = C(2 p^(r-1), p^(r-1)) mod p^(3r).

Proof, with N = p^r and U the numbers in [1, N) prime to p:
* Splitting factorials into multiples of p and the rest gives the exact identity
  C(2N, N) * prod_U m = C(2N/p, N/p) * prod_U (N + m).
* Reflecting m to N - m, the squares of both products become prod_U (m (N - m) + 2 N^2) and
  prod_U m (N - m). Mod p^(3r) they differ by 2 N^2 times the sum over U of 1/m^2 (up to sign).
* That sum is 0 mod p^r: over the units mod p^r, doubling permutes them, so 4 S = S and 3 S = 0.
* So the two products have equal squares mod p^(3r); their sum is 2 prod_U m mod p, a unit, so
  they are equal mod p^(3r), and the identity gives the congruence.
-/

namespace OMA.A357506Steps.JacobsthalProof

open Finset Nat

theorem fact_split (p : ℕ) (hp : p.Prime) : ∀ n : ℕ,
    n ! = p ^ (n / p) * (n / p) ! * ∏ m ∈ range (n + 1), (if p ∣ m then 1 else m)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, fact_split p hp n, prod_range_succ _ (n + 1)]
    by_cases h : p ∣ n + 1
    · have h1 : (n + 1) / p = n / p + 1 := Nat.succ_div_of_dvd h
      have h2 : n + 1 = p * (n / p + 1) := by
        rw [← h1]; exact (Nat.mul_div_cancel' h).symm
      rw [if_pos h, h1, Nat.factorial_succ (n / p), pow_succ]
      generalize (∏ m ∈ range (n + 1), (if p ∣ m then 1 else m)) = P
      nth_rewrite 1 [h2]
      ring
    · have h1 : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd h
      rw [if_neg h, h1]
      ring

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem lift_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ((p : ZMod (p ^ (3 * r))) ^ r) ^ 2 *
      ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2
        = 0 := by
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ^ r ∣ p ^ (3 * r) := pow_dvd_pow p (by omega)
  set x := ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m),
    (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2 with hx
  have hφ : ZMod.castHom hdvd (ZMod (p ^ r)) x = 0 := by
    rw [hx, map_sum, ← filter_inv_sq_sum p r hp h5 hr]
    apply sum_congr rfl
    intro m hm
    rw [mem_filter] at hm
    rw [map_pow]
    congr 1
    have h1 := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp hm.2 (3 * r))
    have h2 := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp hm.2 r)
    have h3 := congrArg (ZMod.castHom hdvd (ZMod (p ^ r))) h1
    rw [map_mul, map_natCast, map_one] at h3
    linear_combination (((m : ℕ) : ZMod (p ^ r))⁻¹) * h3 -
      (ZMod.castHom hdvd (ZMod (p ^ r)) (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹)) * h2
  have hv : (x.val : ZMod (p ^ r)) = 0 := by
    have := map_natCast (ZMod.castHom hdvd (ZMod (p ^ r))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hφ
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  rw [← ZMod.natCast_zmod_val x, hy]
  have hz : ((p : ZMod (p ^ (3 * r)))) ^ (3 * r) = 0 := by exact_mod_cast ZMod.natCast_self (p ^ (3 * r))
  push_cast
  linear_combination ((y : ZMod (p ^ (3 * r)))) * hz

theorem reflect_prod {M : Type*} [CommMonoid M] (p r : ℕ) (hr : 1 ≤ r)
    (f : ℕ → M) :
    ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), f (p ^ r - m) =
      ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), f m := by
  have hN : p ∣ p ^ r := dvd_pow_self p (by omega)
  have key : ∀ a ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m),
      p ^ r - a ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hN hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun m => p ^ r - m) (fun m => p ^ r - m) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (p ^ r + m) ≡
      ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), m [MOD p ^ (3 * r)] := by
  have hN : p ∣ p ^ r := dvd_pow_self p (by omega)
  set U := (range (p ^ r)).filter (fun m => ¬ p ∣ m) with hU
  have memU : ∀ m ∈ U, m < p ^ r ∧ ¬ p ∣ m := by
    intro m hm; rw [hU, mem_filter, mem_range] at hm; exact hm
  have memU' : ∀ m ∈ U, ¬ p ∣ p ^ r - m := by
    intro m hm hd
    have h := memU m hm
    have := Nat.dvd_sub hN hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  set G := ∏ m ∈ U, (p ^ r + m) with hG
  set F := ∏ m ∈ U, m with hF
  -- squares as natural numbers
  have hG2 : G * G = ∏ m ∈ U, ((p ^ r + m) * (p ^ r + (p ^ r - m))) := by
    rw [prod_mul_distrib, hG]
    congr 1
    exact (reflect_prod p r hr (fun m => p ^ r + m)).symm
  have hF2 : F * F = ∏ m ∈ U, (m * (p ^ r - m)) := by
    rw [prod_mul_distrib, hF]
    congr 1
    exact (reflect_prod p r hr (fun m => m)).symm
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : ((p : ZMod (p ^ (3 * r)))) ^ (3 * r) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (3 * r))
  set n : ZMod (p ^ (3 * r)) := (p : ZMod (p ^ (3 * r))) ^ r with hn
  have hz3 : n ^ 3 = 0 := by rw [hn, ← pow_mul, Nat.mul_comm r 3]; exact hz
  -- the squares agree in ZMod (p ^ (3 r))
  have hsq : ((G : ℕ) : ZMod (p ^ (3 * r))) ^ 2 = ((F : ℕ) : ZMod (p ^ (3 * r))) ^ 2 := by
    have e1 : ((G : ℕ) : ZMod (p ^ (3 * r))) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ (3 * r))) * ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r))) + 2 * n ^ 2) := by
      rw [sq, ← Nat.cast_mul, hG2, Nat.cast_prod]
      apply prod_congr rfl
      intro m hm
      have hx : ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r))) = n - m := by
        rw [Nat.cast_sub (memU m hm).1.le, hn]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, hx]
      push_cast
      rw [← hn]
      ring
    have e2 : ((F : ℕ) : ZMod (p ^ (3 * r))) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ (3 * r))) * ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))) := by
      rw [sq, ← Nat.cast_mul, hF2, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      push_cast
      ring
    rw [e1, e2, prod_add_sq (fun m : ℕ => (m : ZMod (p ^ (3 * r))) * ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r))))
      (fun m : ℕ => ((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹ * ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))⁻¹)
      (2 * n ^ 2) (by linear_combination (4 * n) * hz3) U]
    · have hs : 2 * n ^ 2 * ∑ m ∈ U, ((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹ *
          ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))⁻¹ =
          -2 * (n ^ 2 * ∑ m ∈ U, (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2) := by
        rw [mul_sum, mul_sum, mul_sum]
        apply sum_congr rfl
        intro m hm
        have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 (3 * r))
        have hxj := ZMod.coe_mul_inv_eq_one (p ^ r - m) (coprime_of_not_dvd hp (memU' m hm) (3 * r))
        have hx : ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r))) = n - m := by
          rw [Nat.cast_sub (memU m hm).1.le, hn]; push_cast; ring
        set i := ((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹
        set j := ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))⁻¹
        set x := ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))
        linear_combination (2 * i ^ 2 * j) * hz3 - (2 * n ^ 2 * i * j) * hmi -
          (2 * n ^ 2 * i ^ 2) * hxj + (2 * n ^ 2 * i ^ 2 * j) * hx
      have hl := lift_inv_sq_sum p r hp h5 hr
      rw [← hn] at hl
      rw [hs, hl]
      ring
    · intro m hm
      have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 (3 * r))
      have hxj := ZMod.coe_mul_inv_eq_one (p ^ r - m) (coprime_of_not_dvd hp (memU' m hm) (3 * r))
      linear_combination (((p ^ r - m : ℕ) : ZMod (p ^ (3 * r))) *
        ((p ^ r - m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) * hmi + hxj
  -- G + F is a unit
  have hGF : ¬ p ∣ G + F := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (G + F) p).2 hd
    have hGp : ((G : ℕ) : ZMod p) = ((F : ℕ) : ZMod p) := by
      rw [hG, hF, Nat.cast_prod, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      have : ((p ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hN
      rw [Nat.cast_add, this, zero_add]
    have hF0 : ((F : ℕ) : ZMod p) ≠ 0 := by
      rw [hF, Nat.cast_prod, prod_ne_zero_iff]
      intro m hm h
      exact (memU m hm).2 ((ZMod.natCast_eq_zero_iff m p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    rw [Nat.cast_add, hGp] at h0
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hw := ZMod.coe_mul_inv_eq_one (G + F) (coprime_of_not_dvd hp hGF (3 * r))
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hw
  linear_combination (-(((G : ℕ) : ZMod (p ^ (3 * r))) - (F : ZMod (p ^ (3 * r))))) * hw +
    ((((G : ℕ) : ZMod (p ^ (3 * r))) + (F : ZMod (p ^ (3 * r))))⁻¹) * hsq

theorem central_identity (p M : ℕ) (hp : p.Prime) :
    (2 * (p * M)).choose (p * M) * ∏ m ∈ (range (p * M)).filter (fun m => ¬ p ∣ m), m =
      (2 * M).choose M * ∏ m ∈ (range (p * M)).filter (fun m => ¬ p ∣ m), (p * M + m) := by
  set N := p * M with hNdef
  have hN : p ∣ N := dvd_mul_right p M
  set F := ∏ m ∈ (range N).filter (fun m => ¬ p ∣ m), m with hF
  set G := ∏ m ∈ (range N).filter (fun m => ¬ p ∣ m), (N + m) with hG
  have hA : ∀ n, p ∣ n → ∏ m ∈ range (n + 1), (if p ∣ m then 1 else m) =
      ∏ m ∈ range n, (if p ∣ m then 1 else m) := by
    intro n hn; rw [prod_range_succ, if_pos hn, mul_one]
  have hFg : ∏ m ∈ range N, (if p ∣ m then 1 else m) = F := by
    rw [hF, prod_filter]
    apply prod_congr rfl
    intro m _
    by_cases h : p ∣ m <;> simp [h]
  have hGg : ∏ k ∈ range N, (if p ∣ N + k then 1 else N + k) = G := by
    rw [hG, prod_filter]
    apply prod_congr rfl
    intro k _
    have e : p ∣ N + k ↔ p ∣ k := Nat.dvd_add_right hN
    by_cases h : p ∣ k <;> simp [h, e]
  have h1 : N ! = p ^ M * M ! * F := by
    have := fact_split p hp N
    rwa [hNdef, Nat.mul_div_cancel_left M hp.pos, ← hNdef, hA N hN, hFg] at this
  have h2 : (N + N)! = p ^ (2 * M) * (M + M)! * (F * G) := by
    have := fact_split p hp (N + N)
    have e : (N + N) / p = M + M := by
      rw [hNdef, ← mul_add, Nat.mul_div_cancel_left _ hp.pos]
    rw [e, hA (N + N) (dvd_add hN hN), prod_range_add, hFg, hGg] at this
    rw [this]; ring
  have hK := Nat.add_choose_mul_factorial_mul_factorial N N
  have hL := Nat.add_choose_mul_factorial_mul_factorial M M
  have hFpos : 0 < F := by
    rw [hF]
    apply prod_pos
    intro m hm
    rw [mem_filter] at hm
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ dvd_zero p) hm.2
    · exact h
  have hpos : 0 < p ^ (2 * M) * M ! * M ! * F := by
    have := pow_pos hp.pos (2 * M)
    have := Nat.factorial_pos M
    positivity
  rw [two_mul, two_mul]
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (2 * M) * M ! * M ! * F * ((N + N).choose N * F)
      = (N + N).choose N * N ! * N ! := by rw [h1]; ring
    _ = (N + N)! := hK
    _ = p ^ (2 * M) * (M + M)! * (F * G) := h2
    _ = p ^ (2 * M) * ((M + M).choose M * M ! * M !) * (F * G) := by rw [hL]
    _ = p ^ (2 * M) * M ! * M ! * F * ((M + M).choose M * G) := by ring

theorem jacobsthal_central : ∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r →
    (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  intro p r hp h5 hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hNe : p ^ (s + 1) = p * p ^ s := pow_succ' p s
  have hid := central_identity p (p ^ s) hp
  rw [← hNe] at hid
  have hc := core p (s + 1) hp h5 (by omega)
  set F := ∏ m ∈ (range (p ^ (s + 1))).filter (fun m => ¬ p ∣ m), m with hF
  set G := ∏ m ∈ (range (p ^ (s + 1))).filter (fun m => ¬ p ∣ m), (p ^ (s + 1) + m) with hG
  have hFc : Nat.Coprime F (p ^ (3 * (s + 1))) := by
    rw [hF]
    apply Nat.Coprime.prod_left
    intro m hm
    rw [mem_filter] at hm
    exact coprime_of_not_dvd hp hm.2 _
  have hw := ZMod.coe_mul_inv_eq_one F hFc
  have hKF0 : (2 * p ^ (s + 1)).choose (p ^ (s + 1)) * F ≡ (2 * p ^ s).choose (p ^ s) * F
      [MOD p ^ (3 * (s + 1))] := by
    rw [hid]; exact Nat.ModEq.mul_left _ hc
  have hKF := (ZMod.natCast_eq_natCast_iff _ _ _).2 hKF0
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hKF
  linear_combination (((F : ℕ) : ZMod (p ^ (3 * (s + 1))))⁻¹) * hKF -
    (((2 * p ^ (s + 1)).choose (p ^ (s + 1)) : ℕ) - ((2 * p ^ s).choose (p ^ s) : ℕ) :
      ZMod (p ^ (3 * (s + 1)))) * hw

end OMA.A357506Steps.JacobsthalProof

theorem OMA.A357506Full.jacobsthal : (∀ p r : ℕ, p.Prime → 5 ≤ p → 1 ≤ r → (2 * p ^ r).choose (p ^ r) ≡ (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r)]) :=
  OMA.A357506Steps.JacobsthalProof.jacobsthal_central

-- ===== SharpH1 =====
-- Reduction oeis-a357506.R1.H2.R1.H1.R1 of step oeis-a357506.R1.H2.R1.H1
-- Credit: @adammcarter

/-!
# The sharp Coster congruence for the Apery numbers, split by the residue of k mod p

Reduces step H1 of oeis-a357506.R1.H2.R1: with B the Apery numbers, K(s) = C(2 p^s, p^s),
N = p^r and M = p^(r-1) (p prime at least 5, r at least 2),
6 B(N) K(r-1) = B(M) (K(r-1) + 5 K(r)) mod p^(3r+3).

Write B(N) = sum_k C(N,k)^2 C(N+k,k) as the part with p not dividing k plus the part k = p j.

* H1: the part with p not dividing k is 0 mod p^(3r+3).
* H2: the part k = p j is B(M) plus a Jacobsthal-size error: term by term,
  C(N,pj)^2 C(N+pj,pj) / (C(M,j)^2 C(M+j,j)) = 1 + (K(r)/K(r-1) - 1) j (3M - j) / (2 M^2) to first
  order, and the statement is that after summing over j the error is exactly
  (K(r) - K(r-1)) X / (2 K(r-1)) mod p^(3r+3), with
  X = sum_j C(M,j)^2 C(M+j,j) j (3M - j) / M^2 = 3 X1 - X2 written with integer sums.
* H3: 3 X = 5 B(M) mod p^3 for M = p^s, s at least 1 (both sides are 15 mod p^3).

Glue (proved here): 6 K(r-1) B(N) - B(M) (K(r-1) + 5 K(r)) equals
6 K(r-1) (H1 part) + 3 (H2 error) + (K(r) - K(r-1)) (3 X - 5 B(M)), and the last product is a
multiple of p^(3r) p^3 by Jacobsthal's congruence (proved here) and H3.
All three statements were checked numerically with exact integers (primes 5..101 at r = 2,
p = 5, 7, 11, 13 at r = 3, p = 5, 7 at r = 4; H3 for primes below 60 and p^s below 2500).
-/

namespace OMA.R_oeis_a357506_R1_H2_R1_H1_R1
open OMA.A357506Steps.JacobsthalProof (fact_split prod_add_sq units_inv_sq_sum coprime_of_not_dvd filter_inv_sq_sum lift_inv_sq_sum reflect_prod core central_identity jacobsthal_central)

open OMA.S_oeis_a357506







open Finset Nat


theorem split_sum (p M : ℕ) (hp : 0 < p) (g : ℕ → ℕ) :
    ∑ k ∈ range (p * M + 1), g k =
      ∑ k ∈ (range (p * M + 1)).filter (fun k => ¬ p ∣ k), g k + ∑ j ∈ range (M + 1), g (p * j) := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun k => ¬ p ∣ k), add_comm (∑ k ∈ _, _)]
  rw [add_comm]
  congr 1
  have himg : (range (p * M + 1)).filter (fun k => ¬ ¬ p ∣ k) = (range (M + 1)).image (fun j => p * j) := by
    ext k
    simp only [mem_filter, mem_range, mem_image, not_not]
    constructor
    · rintro ⟨hk, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * j := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, dvd_mul_right p j⟩
      have : p * j ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h)]

theorem main : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k).choose k) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ 2 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) * ((∑ j ∈ Finset.range (p ^ (r - 1) + 1), ((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) - (OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) : ℤ)) - ((((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ) - (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ)) * (3 * ∑ j ∈ Finset.range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j * (p ^ (r - 1)).choose (j + 1) * (p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ) - ∑ j ∈ Finset.range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j ^ 2 * (p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ))) → (∀ p s : ℕ, p.Prime → 5 ≤ p → 1 ≤ s → (p : ℤ) ^ 3 ∣ 3 * (3 * ∑ j ∈ Finset.range (p ^ s), (((p ^ s - 1).choose j * (p ^ s).choose (j + 1) * (p ^ s + j + 1).choose (j + 1) : ℕ) : ℤ) - ∑ j ∈ Finset.range (p ^ s), (((p ^ s - 1).choose j ^ 2 * (p ^ s + j + 1).choose (j + 1) : ℕ) : ℤ)) - 5 * (OMA.S_oeis_a357506.aperyB (p ^ s) : ℤ)) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 6 * OMA.S_oeis_a357506.aperyB (p ^ r) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) := by
  intro h1 h2 h3
  intro p r hp h5 hr
  have hpos : 0 < p := hp.pos
  have e1 := h1 p r hp h5 hr
  have e2 := h2 p r hp h5 hr
  have e3 := (Nat.modEq_iff_dvd.1 (jacobsthal_central p r hp h5 (by omega)))
  have e4 := h3 p (r - 1) hp h5 (by omega)
  have hN : p ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsplit := split_sum p (p ^ (r - 1)) hpos (fun k => (p ^ r).choose k ^ 2 * (p ^ r + k).choose k)
  rw [← hN] at hsplit
  have hB : (aperyB (p ^ r) : ℤ) =
      ((∑ k ∈ (range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k).choose k : ℕ) : ℤ) +
      ∑ j ∈ range (p ^ (r - 1) + 1), (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) := by
    unfold aperyB
    rw [hsplit]
    push_cast
    rfl
  rw [Nat.modEq_iff_dvd]
  have e1' : (p : ℤ) ^ (3 * r + 3) ∣
      ((∑ k ∈ (range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k).choose k : ℕ) : ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.2 e1
  obtain ⟨u1, hu1⟩ := e1'
  obtain ⟨u2, hu2⟩ := e2
  obtain ⟨u3, hu3⟩ := e3
  obtain ⟨u4, hu4⟩ := e4
  have hpow : ((p : ℤ) ^ (3 * r + 3)) = (p : ℤ) ^ (3 * r) * (p : ℤ) ^ 3 := by rw [pow_add]
  refine ⟨-(6 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) * u1) - 3 * u2 + u3 * u4, ?_⟩
  push_cast at hu1 hu2 hu3 hu4 hB ⊢
  rw [hpow] at hu1 hu2 ⊢
  linear_combination (-6 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ)) * hB
    - 6 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) * hu1 - 3 * hu2 + (3 * (3 * ∑ j ∈ range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j : ℕ) : ℤ) *
              (((p ^ (r - 1)).choose (j + 1) : ℕ) : ℤ) * (((p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ) -
            ∑ j ∈ range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j : ℕ) : ℤ) ^ 2 *
              (((p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ)) - 5 * ((aperyB (p ^ (r - 1)) : ℕ) : ℤ)) * hu3
    + (p : ℤ) ^ (3 * r) * u3 * hu4

end OMA.R_oeis_a357506_R1_H2_R1_H1_R1

-- ===== SAFull =====
-- Step oeis-a357506.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a357506.R1.H2.R1.H1.R1
-- Credit: @adammcarter

/-!
The part of the Apery number B(p^r) with p not dividing k: for p prime at least 5, r at least 2, N = p^r,
the sum of C(N,k)^2 C(N+k,k) over k with p not dividing k is 0 mod p^(3r+3).

For such k, k C(N,k) = N C(N-1,k-1), so the sum is N^2 times Y = sum over units k below N of
C(N-1,k-1)^2 C(N+k,k) / k^2, and it is enough that Y = 0 mod p^(r+3). Y is split as a main term
(the sum of A(k/p)/k^2 with the level-down weights A(q) = C(p^(r-1)-1,q)^2 C(p^(r-1)+q,q)) plus a correction.

* Main term (namespaces CosterSA2H1r2, CosterSA3): writing k = p q + t and expanding 1/(p q + t)^2 in
  powers of p q gives a combination of p^m Q_m S_(m+2), with Q_m the q-moments of A and S_j the block sums of
  1/t^j. A recurrence for the moments, the Apery identities for Q_0 and Q_1, and S_j = 0 mod p give 0 mod p^(r+3).
  The case r = 2 is handled separately.
* Correction (namespace CosterSA2H2): expanded in powers of p^r; the first order needs the weights summed
  against low powers (0 mod p^3), the second order only block sums of inverses mod p.
* Glue (namespace CosterSAFull): the target sum is N^2 (main + correction), lifted to p^(3r+3).
-/

namespace OMA.A357506Steps.CosterMod3a
open OMA.A357506Steps.JacobsthalProof (fact_split prod_add_sq units_inv_sq_sum coprime_of_not_dvd filter_inv_sq_sum lift_inv_sq_sum reflect_prod)
open OMA.R_oeis_a357506_R1_H2_R1_H1_R1 (split_sum)

open Finset Nat
open OMA.S_oeis_a357506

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


theorem block (p i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), (p * i + m) ≡
      ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m [MOD p ^ 3] := by
  set U := (range p).filter (fun m => ¬ p ∣ m) with hU
  have memU : ∀ m ∈ U, m < p ∧ ¬ p ∣ m := by
    intro m hm; rw [hU, mem_filter, mem_range] at hm; exact hm
  have memU' : ∀ m ∈ U, ¬ p ∣ p - m := by
    intro m hm hd
    have h := memU m hm
    have := Nat.dvd_sub (dvd_refl p) hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have refl : ∀ f : ℕ → ℕ, ∏ m ∈ U, f (p - m) = ∏ m ∈ U, f m := by
    intro f
    have := reflect_prod p 1 le_rfl f
    simpa only [pow_one] using this
  set G := ∏ m ∈ U, (p * i + m) with hG
  set F := ∏ m ∈ U, m with hF
  have hG2 : G * G = ∏ m ∈ U, ((p * i + m) * (p * i + (p - m))) := by
    rw [prod_mul_distrib, hG]
    congr 1
    exact (refl (fun m => p * i + m)).symm
  have hF2 : F * F = ∏ m ∈ U, (m * (p - m)) := by
    rw [prod_mul_distrib, hF]
    congr 1
    exact (refl (fun m => m)).symm
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ 3)
  have hsq : ((G : ℕ) : ZMod (p ^ 3)) ^ 2 = ((F : ℕ) : ZMod (p ^ 3)) ^ 2 := by
    have e1 : ((G : ℕ) : ZMod (p ^ 3)) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3)) +
          (p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) := by
      rw [sq, ← Nat.cast_mul, hG2, Nat.cast_prod]
      apply prod_congr rfl
      intro m hm
      have hx : ((p - m : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - m := by
        rw [Nat.cast_sub (memU m hm).1.le]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hx]
      ring
    have e2 : ((F : ℕ) : ZMod (p ^ 3)) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3))) := by
      rw [sq, ← Nat.cast_mul, hF2, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      push_cast
      ring
    have ht : ((p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) ^ 2 = 0 := by
      linear_combination ((p : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) ^ 2) * hz3
    rw [e1, e2, prod_add_sq (fun m : ℕ => (m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3)))
      (fun m : ℕ => ((m : ℕ) : ZMod (p ^ 3))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 3))⁻¹)
      ((p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) ht U]
    · have hs : (p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) *
          ∑ m ∈ U, ((m : ℕ) : ZMod (p ^ 3))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 3))⁻¹ =
          -((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) *
            ((p : ZMod (p ^ 3)) ^ 2 * ∑ m ∈ U, (((m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2) := by
        rw [mul_sum, mul_sum, mul_sum]
        apply sum_congr rfl
        intro m hm
        have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 3)
        have hxj := ZMod.coe_mul_inv_eq_one (p - m) (coprime_of_not_dvd hp (memU' m hm) 3)
        have hx : ((p - m : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - m := by
          rw [Nat.cast_sub (memU m hm).1.le]
        set a := ((m : ℕ) : ZMod (p ^ 3))⁻¹
        set b := ((p - m : ℕ) : ZMod (p ^ 3))⁻¹
        set x := ((p - m : ℕ) : ZMod (p ^ 3))
        set I := (i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)
        set q := (p : ZMod (p ^ 3))
        linear_combination (-(q ^ 2 * I * a ^ 2)) * hxj + (-(q ^ 2 * I * a * b)) * hmi +
          (q ^ 2 * I * a ^ 2 * b) * hx + (I * a ^ 2 * b) * hz3
      have hl : ((p : ZMod (p ^ 3)) ^ 1) ^ 2 * ∑ m ∈ (range (p ^ 1)).filter (fun m => ¬ p ∣ m),
          (((m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 = 0 := lift_inv_sq_sum p 1 hp h5 le_rfl
      simp only [pow_one] at hl
      rw [hs, hl]
      ring
    · intro m hm
      have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 3)
      have hxj := ZMod.coe_mul_inv_eq_one (p - m) (coprime_of_not_dvd hp (memU' m hm) 3)
      linear_combination (((p - m : ℕ) : ZMod (p ^ 3)) *
        ((p - m : ℕ) : ZMod (p ^ 3))⁻¹) * hmi + hxj
  have hGF : ¬ p ∣ G + F := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (G + F) p).2 hd
    have hGp : ((G : ℕ) : ZMod p) = ((F : ℕ) : ZMod p) := by
      rw [hG, hF, Nat.cast_prod, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      have : ((p * i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 (dvd_mul_right p i)
      rw [Nat.cast_add, this, zero_add]
    have hF0 : ((F : ℕ) : ZMod p) ≠ 0 := by
      rw [hF, Nat.cast_prod, prod_ne_zero_iff]
      intro m hm h
      exact (memU m hm).2 ((ZMod.natCast_eq_zero_iff m p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    rw [Nat.cast_add, hGp] at h0
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hw := ZMod.coe_mul_inv_eq_one (G + F) (coprime_of_not_dvd hp hGF 3)
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hw
  linear_combination (-(((G : ℕ) : ZMod (p ^ 3)) - (F : ZMod (p ^ 3)))) * hw +
    ((((G : ℕ) : ZMod (p ^ 3)) + (F : ZMod (p ^ 3)))⁻¹) * hsq

theorem blocks (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ∀ a : ℕ,
    ((∏ m ∈ range (p * a), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) =
      ((∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m : ℕ) : ZMod (p ^ 3)) ^ a
  | 0 => by simp
  | a + 1 => by
    rw [Nat.mul_succ, prod_range_add, Nat.cast_mul, blocks p hp h5 a]
    have hb : ((∏ x ∈ range p, (if p ∣ p * a + x then 1 else p * a + x) : ℕ) : ZMod (p ^ 3)) =
        ((∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m : ℕ) : ZMod (p ^ 3)) := by
      rw [← (ZMod.natCast_eq_natCast_iff _ _ _).2 (block p a hp h5), prod_filter]
      congr 1
      apply prod_congr rfl
      intro x _
      have e : p ∣ p * a + x ↔ p ∣ x := (Nat.dvd_add_right (dvd_mul_right p a))
      by_cases h : p ∣ x <;> simp [h, e]
    rw [hb]
    ring

theorem fac_mul (p a : ℕ) (hp : p.Prime) :
    (p * a)! = p ^ a * a ! * ∏ m ∈ range (p * a), (if p ∣ m then 1 else m) := by
  have h := fact_split p hp (p * a)
  rw [Nat.mul_div_cancel_left a hp.pos, prod_range_succ, if_pos (dvd_mul_right p a), mul_one] at h
  exact h

theorem fac_mul_sub (p c : ℕ) (hp : p.Prime) :
    (p * (c + 1) - 1)! = p ^ c * c ! * ∏ m ∈ range (p * (c + 1)), (if p ∣ m then 1 else m) := by
  have hp1 := hp.pos
  have h := fact_split p hp (p * (c + 1) - 1)
  have e0 : p * (c + 1) - 1 = (p - 1) + p * c := by rw [Nat.mul_succ]; omega
  have e1 : (p * (c + 1) - 1) / p = c := by
    rw [e0, Nat.add_mul_div_left _ _ hp1, Nat.div_eq_of_lt (by omega), zero_add]
  have e2 : p * (c + 1) - 1 + 1 = p * (c + 1) := by
    have : 1 ≤ p * (c + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  rw [e1, e2] at h
  exact h

theorem choose_id1 (p : ℕ) (hp : 0 < p) (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c)
    (b c : ℕ) : (p * (c + b)).choose (p * b) * F b * F c = (c + b).choose b * F (c + b) := by
  have hK := Nat.add_choose_mul_factorial_mul_factorial (p * c) (p * b)
  rw [← Nat.mul_add, hF, hF, hF] at hK
  have hL := Nat.add_choose_mul_factorial_mul_factorial c b
  rw [← hL] at hK
  have hpos : 0 < p ^ (c + b) * c ! * b ! := by
    have := pow_pos hp (c + b)
    have := Nat.factorial_pos c
    have := Nat.factorial_pos b
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (c + b) * c ! * b ! * ((p * (c + b)).choose (p * b) * F b * F c)
      = (p * (c + b)).choose (p * b) * (p ^ c * c ! * F c) * (p ^ b * b ! * F b) := by ring
    _ = p ^ (c + b) * ((c + b).choose b * c ! * b !) * F (c + b) := hK
    _ = p ^ (c + b) * c ! * b ! * ((c + b).choose b * F (c + b)) := by ring

theorem choose_id2 (p : ℕ) (hp : 0 < p) (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c)
    (hF' : ∀ c, (p * (c + 1) - 1)! = p ^ c * c ! * F (c + 1))
    (b c : ℕ) : (p * (c + 1 + b) - 1).choose (p * b) * F b * F (c + 1) =
      (c + b).choose b * F (c + 1 + b) := by
  have hK := Nat.add_choose_mul_factorial_mul_factorial (p * (c + 1) - 1) (p * b)
  have e : p * (c + 1) - 1 + p * b = p * (c + 1 + b) - 1 := by
    have : 1 ≤ p * (c + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.mul_add p (c + 1) b]; omega
  have e' : p * (c + 1 + b) - 1 = p * (c + b + 1) - 1 := by ring_nf
  rw [e, hF', hF, e', hF'] at hK
  have hL := Nat.add_choose_mul_factorial_mul_factorial c b
  rw [← hL, show c + b + 1 = c + 1 + b by ring] at hK
  rw [show p * (c + 1 + b) - 1 = p * (c + b + 1) - 1 by ring_nf] at hK ⊢
  have hpos : 0 < p ^ (c + b) * c ! * b ! := by
    have := pow_pos hp (c + b)
    have := Nat.factorial_pos c
    have := Nat.factorial_pos b
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (c + b) * c ! * b ! * ((p * (c + b + 1) - 1).choose (p * b) * F b * F (c + 1))
      = (p * (c + b + 1) - 1).choose (p * b) * (p ^ c * c ! * F (c + 1)) * (p ^ b * b ! * F b) := by ring
    _ = p ^ (c + b) * ((c + b).choose b * c ! * b !) * F (c + 1 + b) := hK
    _ = p ^ (c + b) * c ! * b ! * ((c + b).choose b * F (c + 1 + b)) := by ring

theorem cancel3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X Y b c : ℕ)
    (h : X * (∏ m ∈ range (p * b), (if p ∣ m then 1 else m)) *
      (∏ m ∈ range (p * c), (if p ∣ m then 1 else m)) =
      Y * ∏ m ∈ range (p * (b + c)), (if p ∣ m then 1 else m)) :
    (X : ZMod (p ^ 3)) = Y := by
  have h' : (X : ZMod (p ^ 3)) * ((∏ m ∈ range (p * b), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) *
      ((∏ m ∈ range (p * c), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) =
      (Y : ZMod (p ^ 3)) * ((∏ m ∈ range (p * (b + c)), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, h]
  rw [blocks p hp h5 b, blocks p hp h5 c, blocks p hp h5 (b + c)] at h'
  set W := ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m with hW
  have hWc : Nat.Coprime W (p ^ 3) := by
    rw [hW]
    apply Nat.Coprime.prod_left
    intro m hm
    rw [mem_filter] at hm
    exact coprime_of_not_dvd hp hm.2 _
  have hw := ZMod.coe_mul_inv_eq_one W hWc
  have hu : ((W : ZMod (p ^ 3))) ^ (b + c) * ((W : ZMod (p ^ 3))⁻¹) ^ (b + c) = 1 := by
    rw [← mul_pow, hw, one_pow]
  linear_combination (((W : ZMod (p ^ 3))⁻¹) ^ (b + c)) * h' + ((Y : ZMod (p ^ 3)) - X) * hu

theorem jac1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (hb : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ZMod (p ^ 3)) = ((a.choose b : ℕ) : ZMod (p ^ 3)) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  apply cancel3 p hp h5 _ _ b c
  have := choose_id1 p hp.pos (fun c => ∏ m ∈ range (p * c), (if p ∣ m then 1 else m))
    (fun c => fac_mul p c hp) b c
  rw [this, Nat.add_comm b c]

theorem jac2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (hb : b < a) :
    (((p * a - 1).choose (p * b) : ℕ) : ZMod (p ^ 3)) = (((a - 1).choose b : ℕ) : ZMod (p ^ 3)) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 + b := ⟨a - b - 1, by omega⟩
  rw [show c + 1 + b - 1 = c + b by omega]
  apply cancel3 p hp h5 _ _ b (c + 1)
  have := choose_id2 p hp.pos (fun c => ∏ m ∈ range (p * c), (if p ∣ m then 1 else m))
    (fun c => fac_mul p c hp) (fun c => fac_mul_sub p c hp) b c
  rw [this, show b + (c + 1) = c + 1 + b by ring]


theorem pow_dvd_choose (p s k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) : p ^ s ∣ (p ^ s).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    rcases k with _ | k
    · exact absurd (dvd_zero p) hk
    · omega⟩
  have h1 : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp.pos
  have e := Nat.add_one_mul_choose_eq (p ^ s - 1) j
  simp only [Nat.sub_add_cancel h1] at e
  have hd : p ^ s ∣ (p ^ s).choose (j + 1) * (j + 1) := ⟨_, e.symm⟩
  exact (coprime_of_not_dvd hp hk s).symm.dvd_of_dvd_mul_right hd

theorem pow_dvd_choose' (p s k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) :
    p ^ s ∣ (p ^ s + k - 1).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    rcases k with _ | k
    · exact absurd (dvd_zero p) hk
    · omega⟩
  rw [show p ^ s + (j + 1) - 1 = p ^ s + j by omega]
  have e := Nat.choose_succ_right_eq (p ^ s + j) j
  rw [Nat.add_sub_cancel] at e
  have hd : p ^ s ∣ (p ^ s + j).choose (j + 1) * (j + 1) := by
    rw [e]; exact dvd_mul_left _ _
  exact (coprime_of_not_dvd hp hk s).symm.dvd_of_dvd_mul_right hd

theorem offP_zero (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) :
    ((∑ k ∈ (range (p ^ s + 1)).filter (fun k => ¬ p ∣ k),
      (p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) : ZMod (p ^ 3)) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  apply Finset.dvd_sum
  intro k hk
  rw [mem_filter] at hk
  have h1 := pow_dvd_choose p s k hp hk.2
  have h2 := pow_dvd_choose' p s k hp hk.2
  have h3 : p ^ 3 ∣ p ^ s * p ^ s * p ^ s := by
    rw [← pow_add, ← pow_add]; exact pow_dvd_pow p (by omega)
  exact h3.trans (by rw [sq]; exact mul_dvd_mul (mul_dvd_mul h1 h1) h2)

theorem offB_zero (p s : ℕ) (hp : p.Prime) (hs : 2 ≤ s) :
    ((∑ k ∈ (range (p ^ s + 1)).filter (fun k => ¬ p ∣ k),
      (p ^ s).choose k ^ 2 * (p ^ s + k).choose k : ℕ) : ZMod (p ^ 3)) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  apply Finset.dvd_sum
  intro k hk
  rw [mem_filter] at hk
  have h1 := pow_dvd_choose p s k hp hk.2
  have h3 : p ^ 3 ∣ p ^ s * p ^ s := by
    rw [← pow_add]; exact pow_dvd_pow p (by omega)
  exact h3.trans (by rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h1) _)

theorem offB_one (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((∑ k ∈ (range (p + 1)).filter (fun k => ¬ p ∣ k),
      p.choose k ^ 2 * (p + k).choose k : ℕ) : ZMod (p ^ 3)) = 0 := by
  have hF : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [range_add_one, filter_insert, if_neg (by simp), Nat.cast_sum]
  have key : ∀ k ∈ (range p).filter (fun k => ¬ p ∣ k),
      ((p.choose k ^ 2 * (p + k).choose k : ℕ) : ZMod (p ^ 3)) =
        (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
      rcases k with _ | k
      · exact absurd (dvd_zero p) hk.2
      · omega⟩
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    have e := Nat.add_one_mul_choose_eq (p - 1) j
    simp only [hp1] at e
    have hc : (((p - 1).choose j : ℕ) : ZMod p) ^ 2 = 1 := by
      have h := CP hp j (by omega)
      have hs : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (-(((p - 1).choose j : ℕ) : ZMod p) ^ 2) * hs +
        ((-1 : ZMod p) ^ j * (((p - 1).choose j : ℕ) : ZMod p) + 1) * h
    have he : (((p + (j + 1)).choose (j + 1) : ℕ) : ZMod p) = 1 := by
      have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + (j + 1)) (k := j + 1) (p := p)
      rw [← ZMod.natCast_eq_natCast_iff] at this
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hk.1, Nat.add_div_left _ hp.pos,
        Nat.div_eq_of_lt hk.1]
      simp
    have hq : (p - 1).choose j ^ 2 * (p + (j + 1)).choose (j + 1) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hc, he]
      ring
    have hq3 : p ^ 2 * ((p - 1).choose j ^ 2 * (p + (j + 1)).choose (j + 1)) ≡ p ^ 2 * 1
        [MOD p ^ 3] := by
      have := Nat.ModEq.mul_left' (p ^ 2) hq
      rwa [← pow_succ] at this
    have hq3' := (ZMod.natCast_eq_natCast_iff _ _ _).2 hq3
    have hk3 := ZMod.coe_mul_inv_eq_one (j + 1) (coprime_of_not_dvd hp hk.2 3)
    have e' := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
    simp only [Nat.cast_mul, Nat.cast_pow, mul_one] at e' hq3' ⊢
    set A := ((p.choose (j + 1) : ℕ) : ZMod (p ^ 3))
    set c := (((p - 1).choose j : ℕ) : ZMod (p ^ 3))
    set E := (((p + (j + 1)).choose (j + 1) : ℕ) : ZMod (p ^ 3))
    set K := (((j + 1 : ℕ)) : ZMod (p ^ 3))
    set v := K⁻¹
    set q := (p : ZMod (p ^ 3))
    linear_combination (-(A ^ 2 * E) * (K * v + 1)) * hk3 - (v ^ 2 * E * (A * K + q * c)) * e' +
      v ^ 2 * hq3'
  rw [sum_congr rfl key, ← mul_sum]
  have hl : ((p : ZMod (p ^ 3)) ^ 1) ^ 2 * ∑ m ∈ (range (p ^ 1)).filter (fun m => ¬ p ∣ m),
      (((m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 = 0 := lift_inv_sq_sum p 1 hp h5 le_rfl
  simp only [pow_one] at hl
  exact hl

theorem descB (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((aperyB (p ^ (s + 1)) : ℕ) : ZMod (p ^ 3)) = ((aperyB (p ^ s) : ℕ) : ZMod (p ^ 3)) := by
  have hN : p * p ^ s = p ^ (s + 1) := (pow_succ' p s).symm
  have hoff : ((∑ k ∈ (range (p ^ (s + 1) + 1)).filter (fun k => ¬ p ∣ k),
      (p ^ (s + 1)).choose k ^ 2 * (p ^ (s + 1) + k).choose k : ℕ) : ZMod (p ^ 3)) = 0 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using offB_one p hp h5
    · exact offB_zero p (s + 1) hp (by omega)
  have hsplit := split_sum p (p ^ s) hp.pos
    (fun k => (p ^ (s + 1)).choose k ^ 2 * (p ^ (s + 1) + k).choose k)
  rw [hN] at hsplit
  unfold aperyB
  rw [hsplit, Nat.cast_add, hoff, zero_add, Nat.cast_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [← hN, show p * p ^ s + p * j = p * (p ^ s + j) by ring]
  push_cast
  rw [jac1 p hp h5 (p ^ s) j (by omega), jac1 p hp h5 (p ^ s + j) j (by omega)]

theorem descP (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((∑ k ∈ range (p ^ (s + 1) + 1), (p ^ (s + 1)).choose k ^ 2 * (p ^ (s + 1) + k - 1).choose k : ℕ) :
      ZMod (p ^ 3)) =
    ((∑ k ∈ range (p ^ s + 1), (p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) : ZMod (p ^ 3)) := by
  have hN : p * p ^ s = p ^ (s + 1) := (pow_succ' p s).symm
  have hoff := offP_zero p (s + 1) hp (by omega)
  have hsplit := split_sum p (p ^ s) hp.pos
    (fun k => (p ^ (s + 1)).choose k ^ 2 * (p ^ (s + 1) + k - 1).choose k)
  rw [hN] at hsplit
  rw [hsplit, Nat.cast_add, hoff, zero_add, Nat.cast_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have h1 : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp.pos
  rw [← hN, show p * p ^ s + p * j - 1 = p * (p ^ s + j) - 1 by rw [Nat.mul_add]]
  push_cast
  rw [jac1 p hp h5 (p ^ s) j (by omega), jac2 p hp h5 (p ^ s + j) j (by omega)]

theorem valB (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ s, ((aperyB (p ^ s) : ℕ) : ZMod (p ^ 3)) = 3
  | 0 => by
    simp [aperyB, sum_range_succ]
  | s + 1 => by rw [descB p s hp h5, valB p hp h5 s]

theorem valP (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ s, ((∑ k ∈ range (p ^ s + 1), (p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) :
      ZMod (p ^ 3)) = 2
  | 0 => by
    simp [sum_range_succ]
  | s + 1 => by rw [descP p s hp h5, valP p hp h5 s]

theorem main_b : ∀ p s : ℕ, p.Prime → 5 ≤ p → 1 ≤ s →
    3 * (∑ k ∈ Finset.range (p ^ s + 1), (p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k) ≡
      2 * aperyB (p ^ s) [MOD p ^ 3] := by
  intro p s hp h5 _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, valP p hp h5 s, valB p hp h5 s]
  norm_num


theorem term_X (m j : ℕ) :
    (m : ℤ) * (3 * ((m.choose j * (m + 1).choose (j + 1) * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) - ((m.choose j ^ 2 * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) - (4 * (m : ℤ) + 3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + ((m : ℤ) + 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) = (((((j + 1) : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)) - ((((j : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) := by
  rcases Nat.lt_or_ge m j with hlt | hle
  · have e1 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
    have e2 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e3 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [e1, e2, e3]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show j + a + 1 + (j + 1) - 1 = j + a + 1 + j by omega,
      show j + a + 1 + (j + 1) = j + a + 1 + j + 1 by omega]
    have r1 := Nat.choose_succ_right_eq (j + a) j
    have r2 := Nat.add_one_mul_choose_eq (j + a) j
    have r3 := Nat.choose_succ_right_eq (j + a + 1 + j) j
    have r4 := Nat.add_one_mul_choose_eq (j + a + 1 + j) j
    rw [show j + a - j = a by omega] at r1
    rw [show j + a + 1 + j - j = j + a + 1 by omega] at r3
    have q1 : (((j + a).choose (j + 1) : ℕ) : ℚ) = ((j + a).choose j : ℕ) * a / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r1
    have q2 : (((j + a + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + 1) * ((j + a).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r2.symm
    have q3 : (((j + a + 1 + j).choose (j + 1) : ℕ) : ℚ) =
        ((j + a + 1 + j).choose j : ℕ) * (j + a + 1) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r3
    have q4 : (((j + a + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) =
        (j + a + 1 + j + 1) * ((j + a + 1 + j).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r4.symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [q1, q2, q3, q4]
    field_simp
    ring

theorem idX (m : ℕ) :
    (m : ℤ) * (3 * ∑ j ∈ range (m + 1), ((m.choose j * (m + 1).choose (j + 1) * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) - ∑ j ∈ range (m + 1), ((m.choose j ^ 2 * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) =
      (4 * (m : ℤ) + 3) * ∑ k ∈ range (m + 1 + 1), (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) -
        ((m : ℤ) + 2) * (aperyB (m + 1) : ℤ) := by
  have tel : ∑ j ∈ range (m + 1), ((m : ℤ) * (3 * ((m.choose j * (m + 1).choose (j + 1) * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) - ((m.choose j ^ 2 * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) - (4 * (m : ℤ) + 3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + ((m : ℤ) + 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)) = (((((m + 1) : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose (m + 1) ^ 2 * (m + 1 + (m + 1)).choose (m + 1) : ℕ) : ℤ)) - ((((0 : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose 0 ^ 2 * (m + 1 + 0).choose 0 : ℕ) : ℤ)) := by
    rw [sum_congr rfl (fun j _ => term_X m j)]
    exact sum_range_sub (fun j => ((((j : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ))) (m + 1)
  have hf : (((((m + 1) : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose (m + 1) ^ 2 * (m + 1 + (m + 1)).choose (m + 1) : ℕ) : ℤ)) - ((((0 : ℕ) : ℤ) + 2 - 3 * ((m : ℤ) + 1)) * ((m.choose 0 ^ 2 * (m + 1 + 0).choose 0 : ℕ) : ℤ)) = 3 * (m : ℤ) + 1 := by
    simp [Nat.choose_succ_self]
    ring
  have E : ∑ j ∈ range (m + 1), ((m : ℤ) * (3 * ((m.choose j * (m + 1).choose (j + 1) * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) - ((m.choose j ^ 2 * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) - (4 * (m : ℤ) + 3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + ((m : ℤ) + 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)) =
      (m : ℤ) * (3 * ∑ j ∈ range (m + 1), ((m.choose j * (m + 1).choose (j + 1) * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) - ∑ j ∈ range (m + 1), ((m.choose j ^ 2 * (m + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) -
        (4 * (m : ℤ) + 3) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + ((m : ℤ) + 2) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hP : ∑ k ∈ range (m + 1 + 1), (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) =
      ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hB : (aperyB (m + 1) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [aperyB, Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  rw [hP, hB]
  linear_combination E.symm.trans (tel.trans hf)

theorem main_a : ∀ p s : ℕ, p.Prime → 5 ≤ p → 1 ≤ s →
    (p : ℤ) ^ 3 ∣
      3 * (3 * ∑ j ∈ Finset.range (p ^ s), (((p ^ s - 1).choose j * (p ^ s).choose (j + 1) *
              (p ^ s + j + 1).choose (j + 1) : ℕ) : ℤ) -
            ∑ j ∈ Finset.range (p ^ s), (((p ^ s - 1).choose j ^ 2 *
              (p ^ s + j + 1).choose (j + 1) : ℕ) : ℤ)) -
        5 * (aperyB (p ^ s) : ℤ) := by
  intro p s hp h5 hs
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hB := valB p hp h5 s
  have hP := valP p hp h5 s
  have hz : ((p ^ s : ℕ) : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul, mul_comm]
    exact pow_dvd_pow p (by omega)
  obtain ⟨m, hm⟩ : ∃ m, p ^ s = m + 1 := ⟨p ^ s - 1, by have := Nat.one_le_pow s p hp.pos; omega⟩
  rw [hm] at hB hP hz ⊢
  rw [Nat.add_sub_cancel]
  have hcast : ((p : ℤ)) ^ 3 = ((p ^ 3 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h' := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (idX m)
  push_cast at h' hP hB hz ⊢
  set X1 := ∑ j ∈ range (m + 1), ((m.choose j : ZMod (p ^ 3)) * ((m + 1).choose (j + 1) : ZMod (p ^ 3)) *
    ((m + 1 + j + 1).choose (j + 1) : ZMod (p ^ 3)))
  set X2 := ∑ j ∈ range (m + 1), ((m.choose j : ZMod (p ^ 3)) ^ 2 * ((m + 1 + j + 1).choose (j + 1) : ZMod (p ^ 3)))
  set u := (m : ZMod (p ^ 3))
  have hu : u * (-(1 + (u + 1) + (u + 1) ^ 2)) = 1 := by linear_combination -hz
  have huG : u * (3 * (3 * X1 - X2) - 5 * ((aperyB (m + 1) : ℕ) : ZMod (p ^ 3))) = 0 := by
    linear_combination 3 * h' + 3 * (4 * u + 3) * hP - (8 * u + 6) * hB
  linear_combination (-(1 + (u + 1) + (u + 1) ^ 2)) * huG -
    (3 * (3 * X1 - X2) - 5 * ((aperyB (m + 1) : ℕ) : ZMod (p ^ 3))) * hu

end OMA.A357506Steps.CosterMod3a


namespace OMA.A357506Steps.CosterSAQ

open Finset Nat

theorem term_Q0 (m j : ℕ) :
    (((m : ℤ) + 1) - 1) * ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) =
      (2 * ((m : ℤ) + 1) - ((j : ℤ) + 2)) * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - (2 * ((m : ℤ) + 1) - ((j : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge m j with hlt | hle
  · have e1 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
    have e2 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e3 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [e1, e2, e3]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show j + a + 1 + (j + 1) - 1 = j + a + 1 + j by omega,
      show j + a + 1 + (j + 1) = j + a + 1 + j + 1 by omega]
    have r1 := Nat.choose_succ_right_eq (j + a) j
    have r2 := Nat.add_one_mul_choose_eq (j + a) j
    have r3 := Nat.choose_succ_right_eq (j + a + 1 + j) j
    have r4 := Nat.add_one_mul_choose_eq (j + a + 1 + j) j
    rw [show j + a - j = a by omega] at r1
    rw [show j + a + 1 + j - j = j + a + 1 by omega] at r3
    have q1 : (((j + a).choose (j + 1) : ℕ) : ℚ) = ((j + a).choose j : ℕ) * a / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r1
    have q2 : (((j + a + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + 1) * ((j + a).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r2.symm
    have q3 : (((j + a + 1 + j).choose (j + 1) : ℕ) : ℚ) =
        ((j + a + 1 + j).choose j : ℕ) * (j + a + 1) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r3
    have q4 : (((j + a + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) =
        (j + a + 1 + j + 1) * ((j + a + 1 + j).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r4.symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [q1, q2, q3, q4]
    field_simp
    ring

theorem term_Q1 (m j : ℕ) :
    ((((m : ℤ) + 1) - 1) * (((m : ℤ) + 1) - 2)) * ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2 - ((m : ℤ) + 1) - 3 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3 + ((m : ℤ) + 1) + 5 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) =
      (2 * ((m : ℤ) + 1) - 2 * ((m : ℤ) + 1) ^ 2 - 2 * ((m : ℤ) + 1) ^ 3 - ((j : ℤ) + 2) + 2 * ((j : ℤ) + 2) * ((m : ℤ) + 1) ^ 2 + ((j : ℤ) + 2) ^ 2 - ((j : ℤ) + 2) ^ 2 * ((m : ℤ) + 1)) * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - (2 * ((m : ℤ) + 1) - 2 * ((m : ℤ) + 1) ^ 2 - 2 * ((m : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 + ((j : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge m j with hlt | hle
  · have e1 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
    have e2 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e3 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [e1, e2, e3]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show j + a + 1 + (j + 1) - 1 = j + a + 1 + j by omega,
      show j + a + 1 + (j + 1) = j + a + 1 + j + 1 by omega]
    have r1 := Nat.choose_succ_right_eq (j + a) j
    have r2 := Nat.add_one_mul_choose_eq (j + a) j
    have r3 := Nat.choose_succ_right_eq (j + a + 1 + j) j
    have r4 := Nat.add_one_mul_choose_eq (j + a + 1 + j) j
    rw [show j + a - j = a by omega] at r1
    rw [show j + a + 1 + j - j = j + a + 1 by omega] at r3
    have q1 : (((j + a).choose (j + 1) : ℕ) : ℚ) = ((j + a).choose j : ℕ) * a / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r1
    have q2 : (((j + a + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + 1) * ((j + a).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r2.symm
    have q3 : (((j + a + 1 + j).choose (j + 1) : ℕ) : ℚ) =
        ((j + a + 1 + j).choose j : ℕ) * (j + a + 1) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r3
    have q4 : (((j + a + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) =
        (j + a + 1 + j + 1) * ((j + a + 1 + j).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r4.symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [q1, q2, q3, q4]
    field_simp
    ring

theorem term_Q2 (m j : ℕ) :
    ((((m : ℤ) + 1) - 2) * (((m : ℤ) + 1) - 3)) * ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((-(2 + ((m : ℤ) + 1) - 6 * ((m : ℤ) + 1) ^ 2 - 5 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-(-3 - 3 * ((m : ℤ) + 1) + 10 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) =
      (-2 * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) ^ 2 + 6 * ((m : ℤ) + 1) ^ 3 + 3 * ((m : ℤ) + 1) ^ 4 + ((j : ℤ) + 2) + 2 * ((j : ℤ) + 2) * ((m : ℤ) + 1) - 6 * ((j : ℤ) + 2) * ((m : ℤ) + 1) ^ 2 - 2 * ((j : ℤ) + 2) * ((m : ℤ) + 1) ^ 3 - 3 * ((j : ℤ) + 2) ^ 2 + 2 * ((j : ℤ) + 2) ^ 2 * ((m : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 2) ^ 3 - ((j : ℤ) + 2) ^ 3 * ((m : ℤ) + 1)) * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - (-2 * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) ^ 2 + 6 * ((m : ℤ) + 1) ^ 3 + 3 * ((m : ℤ) + 1) ^ 4 + ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) - 6 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 - 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 3 - 3 * ((j : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) ^ 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge m j with hlt | hle
  · have e1 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
    have e2 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e3 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [e1, e2, e3]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show j + a + 1 + (j + 1) - 1 = j + a + 1 + j by omega,
      show j + a + 1 + (j + 1) = j + a + 1 + j + 1 by omega]
    have r1 := Nat.choose_succ_right_eq (j + a) j
    have r2 := Nat.add_one_mul_choose_eq (j + a) j
    have r3 := Nat.choose_succ_right_eq (j + a + 1 + j) j
    have r4 := Nat.add_one_mul_choose_eq (j + a + 1 + j) j
    rw [show j + a - j = a by omega] at r1
    rw [show j + a + 1 + j - j = j + a + 1 by omega] at r3
    have q1 : (((j + a).choose (j + 1) : ℕ) : ℚ) = ((j + a).choose j : ℕ) * a / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r1
    have q2 : (((j + a + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + 1) * ((j + a).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r2.symm
    have q3 : (((j + a + 1 + j).choose (j + 1) : ℕ) : ℚ) =
        ((j + a + 1 + j).choose j : ℕ) * (j + a + 1) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r3
    have q4 : (((j + a + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) =
        (j + a + 1 + j + 1) * ((j + a + 1 + j).choose j : ℕ) / (j + 1) := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast r4.symm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [q1, q2, q3, q4]
    field_simp
    ring

theorem idQ0 (m : ℕ) :
    (((m : ℤ) + 1) - 1) * ∑ k ∈ range (m + 1), (k : ℤ) ^ 0 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ((m : ℤ) + 1) * ((2) * (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) + (-3) * ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ)) := by
  have tel := Finset.sum_range_sub (fun j : ℕ => (2 * ((m : ℤ) + 1) - ((j : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (m + 1)
  have hterm : ∀ j ∈ range (m + 1), ((((m : ℤ) + 1) - 1) * ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      (fun j : ℕ => (2 * ((m : ℤ) + 1) - ((j : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (j + 1) -
        (fun j : ℕ => (2 * ((m : ℤ) + 1) - ((j : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) j := by
    intro j _
    rw [term_Q0 m j]
    push_cast
    ring
  rw [← sum_congr rfl hterm] at tel
  simp only [Nat.choose_succ_self, Nat.choose_zero_right] at tel
  have hB : (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [OMA.S_oeis_a357506.aperyB, Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hP : ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hQ : ∑ k ∈ range (m + 1), (k : ℤ) ^ 0 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (0 : ℤ) ^ 0 := by
    rw [sum_range_succ (fun j : ℕ => ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)),
      sum_range_succ' (fun k : ℕ => (k : ℤ) ^ 0 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ))]
    simp only [Nat.choose_succ_self, Nat.choose_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, one_pow, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_succ, mul_zero, add_zero]
  rw [hB, hP, hQ]
  have E : ∑ j ∈ range (m + 1), ((((m : ℤ) + 1) - 1) * ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      (((m : ℤ) + 1) - 1) * ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 0 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) -
        ((m : ℤ) + 1) * ((2) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) +
          (-3) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [E] at tel
  push_cast at tel ⊢
  linear_combination tel

theorem idQ1 (m : ℕ) :
    ((((m : ℤ) + 1) - 1) * (((m : ℤ) + 1) - 2)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ 1 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ((m : ℤ) + 1) * ((2 - ((m : ℤ) + 1) - 3 * ((m : ℤ) + 1) ^ 2) * (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) + (-3 + ((m : ℤ) + 1) + 5 * ((m : ℤ) + 1) ^ 2) * ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ)) := by
  have tel := Finset.sum_range_sub (fun j : ℕ => (2 * ((m : ℤ) + 1) - 2 * ((m : ℤ) + 1) ^ 2 - 2 * ((m : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 + ((j : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (m + 1)
  have hterm : ∀ j ∈ range (m + 1), (((((m : ℤ) + 1) - 1) * (((m : ℤ) + 1) - 2)) * ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2 - ((m : ℤ) + 1) - 3 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3 + ((m : ℤ) + 1) + 5 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      (fun j : ℕ => (2 * ((m : ℤ) + 1) - 2 * ((m : ℤ) + 1) ^ 2 - 2 * ((m : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 + ((j : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (j + 1) -
        (fun j : ℕ => (2 * ((m : ℤ) + 1) - 2 * ((m : ℤ) + 1) ^ 2 - 2 * ((m : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 + ((j : ℤ) + 1) ^ 2 - ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) j := by
    intro j _
    rw [term_Q1 m j]
    push_cast
    ring
  rw [← sum_congr rfl hterm] at tel
  simp only [Nat.choose_succ_self, Nat.choose_zero_right] at tel
  have hB : (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [OMA.S_oeis_a357506.aperyB, Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hP : ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hQ : ∑ k ∈ range (m + 1), (k : ℤ) ^ 1 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (0 : ℤ) ^ 1 := by
    rw [sum_range_succ (fun j : ℕ => ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)),
      sum_range_succ' (fun k : ℕ => (k : ℤ) ^ 1 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ))]
    simp only [Nat.choose_succ_self, Nat.choose_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, one_pow, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_succ, mul_zero, add_zero]
  rw [hB, hP, hQ]
  have E : ∑ j ∈ range (m + 1), (((((m : ℤ) + 1) - 1) * (((m : ℤ) + 1) - 2)) * ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((2 - ((m : ℤ) + 1) - 3 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-3 + ((m : ℤ) + 1) + 5 * ((m : ℤ) + 1) ^ 2) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      ((((m : ℤ) + 1) - 1) * (((m : ℤ) + 1) - 2)) * ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 1 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) -
        ((m : ℤ) + 1) * ((2 - ((m : ℤ) + 1) - 3 * ((m : ℤ) + 1) ^ 2) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) +
          (-3 + ((m : ℤ) + 1) + 5 * ((m : ℤ) + 1) ^ 2) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [E] at tel
  push_cast at tel ⊢
  linear_combination tel

theorem idQ2 (m : ℕ) :
    ((((m : ℤ) + 1) - 2) * (((m : ℤ) + 1) - 3)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ 2 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ((m : ℤ) + 1) * ((-(2 + ((m : ℤ) + 1) - 6 * ((m : ℤ) + 1) ^ 2 - 5 * ((m : ℤ) + 1) ^ 3)) * (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) + (-(-3 - 3 * ((m : ℤ) + 1) + 10 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) ^ 3)) * ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ)) := by
  have tel := Finset.sum_range_sub (fun j : ℕ => (-2 * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) ^ 2 + 6 * ((m : ℤ) + 1) ^ 3 + 3 * ((m : ℤ) + 1) ^ 4 + ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) - 6 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 - 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 3 - 3 * ((j : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) ^ 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (m + 1)
  have hterm : ∀ j ∈ range (m + 1), (((((m : ℤ) + 1) - 2) * (((m : ℤ) + 1) - 3)) * ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((-(2 + ((m : ℤ) + 1) - 6 * ((m : ℤ) + 1) ^ 2 - 5 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-(-3 - 3 * ((m : ℤ) + 1) + 10 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      (fun j : ℕ => (-2 * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) ^ 2 + 6 * ((m : ℤ) + 1) ^ 3 + 3 * ((m : ℤ) + 1) ^ 4 + ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) - 6 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 - 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 3 - 3 * ((j : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) ^ 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) (j + 1) -
        (fun j : ℕ => (-2 * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) ^ 2 + 6 * ((m : ℤ) + 1) ^ 3 + 3 * ((m : ℤ) + 1) ^ 4 + ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) - 6 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 2 - 2 * ((j : ℤ) + 1) * ((m : ℤ) + 1) ^ 3 - 3 * ((j : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 2 * ((m : ℤ) + 1) ^ 2 + 2 * ((j : ℤ) + 1) ^ 3 - ((j : ℤ) + 1) ^ 3 * ((m : ℤ) + 1)) * ((m.choose j ^ 2 * (m + 1 + j).choose j : ℕ) : ℤ)) j := by
    intro j _
    rw [term_Q2 m j]
    push_cast
    ring
  rw [← sum_congr rfl hterm] at tel
  simp only [Nat.choose_succ_self, Nat.choose_zero_right] at tel
  have hB : (OMA.S_oeis_a357506.aperyB (m + 1) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [OMA.S_oeis_a357506.aperyB, Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hP : ((∑ k ∈ range (m + 1 + 1), (m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_sum, sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one]
  have hQ : ∑ k ∈ range (m + 1), (k : ℤ) ^ 2 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) = ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (0 : ℤ) ^ 2 := by
    rw [sum_range_succ (fun j : ℕ => ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ)),
      sum_range_succ' (fun k : ℕ => (k : ℤ) ^ 2 * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ))]
    simp only [Nat.choose_succ_self, Nat.choose_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, one_pow, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_succ, mul_zero, add_zero]
  rw [hB, hP, hQ]
  have E : ∑ j ∈ range (m + 1), (((((m : ℤ) + 1) - 2) * (((m : ℤ) + 1) - 3)) * ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) - ((m : ℤ) + 1) * ((-(2 + ((m : ℤ) + 1) - 6 * ((m : ℤ) + 1) ^ 2 - 5 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) + (-(-3 - 3 * ((m : ℤ) + 1) + 10 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) ^ 3)) * (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ))) =
      ((((m : ℤ) + 1) - 2) * (((m : ℤ) + 1) - 3)) * ∑ j ∈ range (m + 1), ((j : ℤ) + 1) ^ 2 * ((m.choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) -
        ((m : ℤ) + 1) * ((-(2 + ((m : ℤ) + 1) - 6 * ((m : ℤ) + 1) ^ 2 - 5 * ((m : ℤ) + 1) ^ 3)) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1)).choose (j + 1) : ℕ) : ℤ) +
          (-(-3 - 3 * ((m : ℤ) + 1) + 10 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) ^ 3)) * ∑ j ∈ range (m + 1), (((m + 1).choose (j + 1) ^ 2 * (m + 1 + (j + 1) - 1).choose (j + 1) : ℕ) : ℤ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [E] at tel
  push_cast at tel ⊢
  linear_combination tel


theorem pz (p n : ℕ) (hn : 3 ≤ n) : (p : ZMod (p ^ 3)) ^ n = 0 := by
  have h : ((p ^ 3 : ℕ) : ZMod (p ^ 3)) = 0 := ZMod.natCast_self _
  push_cast at h
  rw [show n = 3 + (n - 3) by omega, pow_add, h, zero_mul]

theorem unit_sub (p s c : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hc0 : 0 < c) (hcp : c < p) :
    IsUnit ((p : ZMod (p ^ 3)) ^ s - c) := by
  have hle : c ≤ p ^ s := le_trans hcp.le (Nat.le_self_pow (by omega) p)
  have e : ((p : ZMod (p ^ 3)) ^ s - c) = ((p ^ s - c : ℕ) : ZMod (p ^ 3)) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [e, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h1 : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h2 : p ∣ p ^ s - (p ^ s - c) := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self hle] at h2
  exact absurd (Nat.le_of_dvd hc0 h2) (by omega)

theorem vQ (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) :
    ((∑ k ∈ range (p ^ s), ((p ^ s - 1).choose k ^ 2 * (p ^ s + k).choose k : ℕ) : ZMod (p ^ 3))) = 0 ∧
    (p : ZMod (p ^ 3)) * ((∑ k ∈ range (p ^ s), k * ((p ^ s - 1).choose k ^ 2 * (p ^ s + k).choose k) : ℕ) :
      ZMod (p ^ 3)) = 0 ∧
    (p : ZMod (p ^ 3)) ^ 2 * ((∑ k ∈ range (p ^ s), k ^ 2 * ((p ^ s - 1).choose k ^ 2 * (p ^ s + k).choose k) : ℕ) :
      ZMod (p ^ 3)) = 0 := by
  have hB := OMA.A357506Steps.CosterMod3a.valB p hp h5 s
  have hP := OMA.A357506Steps.CosterMod3a.valP p hp h5 s
  have u1 := unit_sub p s 1 hp hs (by norm_num) (by omega)
  have u2 := unit_sub p s 2 hp hs (by norm_num) (by omega)
  have u3 := unit_sub p s 3 hp hs (by norm_num) (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat] at u1 u2 u3
  have hpx : (p : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) ^ s) ^ 2 = 0 := by
    rw [show (p : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) ^ s) ^ 2 = (p : ZMod (p ^ 3)) ^ (2 * s + 1) by ring]
    exact pz p _ (by omega)
  have hp2x : (p : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ s = 0 := by
    rw [show (p : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ s = (p : ZMod (p ^ 3)) ^ (s + 2) by ring]
    exact pz p _ (by omega)
  obtain ⟨m, hm⟩ : ∃ m, p ^ s = m + 1 := ⟨p ^ s - 1, by have := Nat.one_le_pow s p hp.pos; omega⟩
  have hmx : (m : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) ^ s - 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) hm
    push_cast at this
    rw [this]; ring
  set x := (p : ZMod (p ^ 3)) ^ s with hx
  rw [hm] at hB hP
  push_cast at hB hP
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have I0 := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (idQ0 m)
  have I1 := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (idQ1 m)
  have I2 := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (idQ2 m)
  push_cast at I0 I1 I2 ⊢
  simp only [pow_zero, one_mul] at I0
  simp only [pow_one] at I1
  rw [hmx] at I0 I1 I2
  refine ⟨?_, ?_, ?_⟩
  · have key : (x - 1) * ∑ k ∈ range (m + 1), ((m.choose k : ZMod (p ^ 3)) ^ 2 * ((m + 1 + k).choose k : ℕ)) = 0 := by
      linear_combination I0 + 2 * x * hB - 3 * x * hP
    exact (u1.mul_right_eq_zero).1 key
  · have key : ((x - 1) * (x - 2)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ range (m + 1),
        (k : ZMod (p ^ 3)) * ((m.choose k : ZMod (p ^ 3)) ^ 2 * ((m + 1 + k).choose k : ℕ))) = 0 := by
      linear_combination (p : ZMod (p ^ 3)) * I1 + (p : ZMod (p ^ 3)) * x * (2 - x - 3 * x ^ 2) * hB +
        (p : ZMod (p ^ 3)) * x * (-3 + x + 5 * x ^ 2) * hP + (x - 1) * hpx
    exact ((u1.mul u2).mul_right_eq_zero).1 key
  · have key : ((x - 2) * (x - 3)) * ((p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ range (m + 1),
        (k : ZMod (p ^ 3)) ^ 2 * ((m.choose k : ZMod (p ^ 3)) ^ 2 * ((m + 1 + k).choose k : ℕ))) = 0 := by
      linear_combination (p : ZMod (p ^ 3)) ^ 2 * I2 +
        (p : ZMod (p ^ 3)) ^ 2 * x * (-(2 + x - 6 * x ^ 2 - 5 * x ^ 3)) * hB +
        (p : ZMod (p ^ 3)) ^ 2 * x * (-(-3 - 3 * x + 10 * x ^ 2 + 8 * x ^ 3)) * hP +
        (3 * (-(2 + x - 6 * x ^ 2 - 5 * x ^ 3)) + 2 * (-(-3 - 3 * x + 10 * x ^ 2 + 8 * x ^ 3))) * hp2x
    exact ((u2.mul u3).mul_right_eq_zero).1 key

end OMA.A357506Steps.CosterSAQ

namespace OMA.A357506Steps.CosterSPA
open OMA.A357506Steps.JacobsthalProof (coprime_of_not_dvd)

open Finset Nat

theorem cast_inv {a b : ℕ} (hab : a ∣ b) (k : ℕ) (hk : Nat.Coprime k b) :
    ZMod.castHom hab (ZMod a) ((k : ZMod b)⁻¹) = (k : ZMod a)⁻¹ := by
  have hk' : Nat.Coprime k a := Nat.Coprime.coprime_dvd_right hab hk
  have h1 := ZMod.coe_mul_inv_eq_one k hk
  have h2 := ZMod.coe_mul_inv_eq_one k hk'
  have h3 := congrArg (ZMod.castHom hab (ZMod a)) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination ((k : ZMod a)⁻¹) * h3 - (ZMod.castHom hab (ZMod a) ((k : ZMod b)⁻¹)) * h2

theorem not_dvd_blk (p q u : ℕ) (hu : u + 1 < p) : ¬ p ∣ p * q + u + 1 := by
  intro h
  rw [add_assoc] at h
  have h2 : p ∣ u + 1 := (Nat.dvd_add_right (dvd_mul_right p q)).1 h
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

theorem inv_one (p q u : ℕ) (hp : p.Prime) (hu : u + 1 < p) :
    ((p * q + u + 1 : ℕ) : ZMod (p ^ 3)) * ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ (coprime_of_not_dvd hp (not_dvd_blk p q u hu) 3)

theorem inv_one1 (p u : ℕ) (hp : p.Prime) (hu : u + 1 < p) :
    ((u + 1 : ℕ) : ZMod (p ^ 3)) * ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ (coprime_of_not_dvd hp (by simpa using not_dvd_blk p 0 u hu) 3)

theorem nu_inv (p q u : ℕ) (hp : p.Prime) (hu : u + 1 < p) (ν : ZMod (p ^ 3))
    (hν : ν * p = 0) :
    ν * ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = ν * ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹ := by
  have hx := inv_one p q u hp hu
  have hw := inv_one1 p u hp hu
  set x' := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  set w := ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  push_cast at hx hw
  linear_combination (-(ν * x')) * hw + (ν * w) * hx - (x' * w * q) * hν

/- C(pM-1, pq+u) = C(M-1,q) (-1)^u (1 - nu g(u)) mod p^3, g(u) = sum over i < u of 1/(i+1). -/
theorem lowerC (p M q : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hq : q < M) (ν : ZMod (p ^ 3))
    (hνN : ((p * M : ℕ) : ZMod (p ^ 3)) = ν) (hν : ν * p = 0) (hν2 : ν ^ 2 = 0) :
    ∀ u, u < p → (((p * M - 1).choose (p * q + u) : ℕ) : ZMod (p ^ 3)) =
      (((M - 1).choose q : ℕ) : ZMod (p ^ 3)) * (-1) ^ u *
        (1 - ν * ∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹)
  | 0, _ => by
    simp [OMA.A357506Steps.CosterMod3a.jac2 p hp h5 M q hq]
  | u + 1, hu => by
    have ih := lowerC p M q hp h5 hq ν hνN hν hν2 u (by omega)
    have hqM : p * q + p ≤ p * M := by
      have : p * (q + 1) ≤ p * M := Nat.mul_le_mul_left p (by omega)
      linarith [this]
    have rc := Nat.choose_succ_right_eq (p * M - 1) (p * q + u)
    have hsub : ((p * M - 1 - (p * q + u) : ℕ) : ZMod (p ^ 3)) = ν - ((p * q + u + 1 : ℕ) : ZMod (p ^ 3)) := by
      rw [← hνN, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have rc' : (((p * M - 1).choose (p * q + u + 1) : ℕ) : ZMod (p ^ 3)) * ((p * q + u + 1 : ℕ) : ZMod (p ^ 3)) =
        (((p * M - 1).choose (p * q + u) : ℕ) : ZMod (p ^ 3)) *
          (ν - ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))) := by
      rw [← hsub]; exact_mod_cast congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) rc
    have hx := inv_one p q u hp (by omega)
    have hνw := nu_inv p q u hp (by omega) ν hν
    rw [show p * q + (u + 1) = p * q + u + 1 by ring, sum_range_succ]
    set C' := (((p * M - 1).choose (p * q + u + 1) : ℕ) : ZMod (p ^ 3))
    set C := (((p * M - 1).choose (p * q + u) : ℕ) : ZMod (p ^ 3))
    set x := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))
    set x' := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    set w := ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    set K := (((M - 1).choose q : ℕ) : ZMod (p ^ 3))
    set g := ∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    have hC' : C' = C * (ν * w - 1) := by
      linear_combination (-C') * hx + x' * rc' + C * hνw - C * hx
    rw [hC', ih]
    linear_combination (-(K * (-1) ^ u * g * w)) * hν2

theorem upperC (p M q : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 3))
    (hνN : ((p * M : ℕ) : ZMod (p ^ 3)) = ν) (hν : ν * p = 0) (hν2 : ν ^ 2 = 0) :
    ∀ u, u < p → (((p * M + (p * q + u)).choose (p * q + u) : ℕ) : ZMod (p ^ 3)) =
      (((M + q).choose q : ℕ) : ZMod (p ^ 3)) *
        (1 + ν * ∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹)
  | 0, _ => by
    rw [show p * M + (p * q + 0) = p * (M + q) by ring, show p * q + 0 = p * q by ring,
      OMA.A357506Steps.CosterMod3a.jac1 p hp h5 (M + q) q (by omega)]
    simp
  | u + 1, hu => by
    have ih := upperC p M q hp h5 ν hνN hν hν2 u (by omega)
    have rc := Nat.add_one_mul_choose_eq (p * M + (p * q + u)) (p * q + u)
    have rc' : (ν + ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))) *
        (((p * M + (p * q + u)).choose (p * q + u) : ℕ) : ZMod (p ^ 3)) =
        (((p * M + (p * q + u + 1)).choose (p * q + u + 1) : ℕ) : ZMod (p ^ 3)) *
          ((p * q + u + 1 : ℕ) : ZMod (p ^ 3)) := by
      have e := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) rc
      rw [show p * M + (p * q + u) + 1 = p * M + (p * q + u + 1) by ring] at e
      rw [← hνN]
      push_cast at e ⊢
      linear_combination e
    have hx := inv_one p q u hp (by omega)
    have hνw := nu_inv p q u hp (by omega) ν hν
    rw [show p * q + (u + 1) = p * q + u + 1 by ring, sum_range_succ]
    set C' := (((p * M + (p * q + u + 1)).choose (p * q + u + 1) : ℕ) : ZMod (p ^ 3))
    set C := (((p * M + (p * q + u)).choose (p * q + u) : ℕ) : ZMod (p ^ 3))
    set x := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))
    set x' := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    set w := ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    set L := (((M + q).choose q : ℕ) : ZMod (p ^ 3))
    set g := ∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹
    have hC' : C' = C * (1 + ν * w) := by
      linear_combination (-C') * hx - x' * rc' + C * hνw + C * hx
    rw [hC', ih]
    linear_combination (L * g * w) * hν2

theorem inv_cube (p q u : ℕ) (hp : p.Prime) (hu : u + 1 < p) :
    (((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 =
      (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 -
        3 * ((p : ZMod (p ^ 3)) * q) * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4 +
        6 * ((p : ZMod (p ^ 3)) * q) ^ 2 * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 5 := by
  have hx := inv_one p q u hp hu
  have hy := inv_one1 p u hp hu
  have hp3 := OMA.A357506Steps.CosterSAQ.pz p 3 le_rfl
  set a' := ((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  set y := ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  push_cast at hx hy
  set P := (p : ZMod (p ^ 3))
  have ha : a' = y * (1 - P * q * y + (P * q * y) ^ 2) := by
    linear_combination (-(a' * (1 - P * q * y + (P * q * y) ^ 2))) * hy -
      (a' * (q : ZMod (p ^ 3)) ^ 3 * y ^ 3) * hp3 + (y * (1 - P * q * y + (P * q * y) ^ 2)) * hx
  rw [ha]
  linear_combination (y ^ 6 * (q : ZMod (p ^ 3)) ^ 3 *
    (-7 + 6 * (P * q * y) - 3 * (P * q * y) ^ 2 + (P * q * y) ^ 3)) * hp3

theorem termK (p M q u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hq : q < M) (hu : u + 1 < p) (ν : ZMod (p ^ 3))
    (hνN : ((p * M : ℕ) : ZMod (p ^ 3)) = ν) (hν : ν * p = 0) (hν2 : ν ^ 2 = 0) :
    ((((p * M - 1).choose (p * q + u + 1 - 1) ^ 2 *
        (p * M + (p * q + u + 1 - 1)).choose (p * q + u + 1 - 1) : ℕ) : ZMod (p ^ 3)) *
      (((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) =
    ((((M - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 * (((M + q).choose q : ℕ) : ZMod (p ^ 3))) *
        ((((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 -
          ν * (∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹) * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) +
      ((p : ZMod (p ^ 3)) * ((q : ZMod (p ^ 3)) * ((((M - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (((M + q).choose q : ℕ) : ZMod (p ^ 3))))) * (-3 * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) +
      ((p : ZMod (p ^ 3)) ^ 2 * ((q : ZMod (p ^ 3)) ^ 2 * ((((M - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (((M + q).choose q : ℕ) : ZMod (p ^ 3))))) * (6 * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 5) := by
  rw [show p * q + u + 1 - 1 = p * q + u by omega, Nat.cast_mul, Nat.cast_pow,
    lowerC p M q hp h5 hq ν hνN hν hν2 u (by omega), upperC p M q hp h5 ν hνN hν hν2 u (by omega),
    inv_cube p q u hp hu]
  have hsgn : ((-1 : ZMod (p ^ 3)) ^ u) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  set K := (((M - 1).choose q : ℕ) : ZMod (p ^ 3))
  set L := (((M + q).choose q : ℕ) : ZMod (p ^ 3))
  set y := ((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  set g := ∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹
  set P := (p : ZMod (p ^ 3))
  set Q := (q : ZMod (p ^ 3))
  set Z := y ^ 3 - 3 * (P * Q) * y ^ 4 + 6 * (P * Q) ^ 2 * y ^ 5
  linear_combination (K ^ 2 * L * (1 - ν * g) ^ 2 * (1 + ν * g) * Z) * hsgn +
    (K ^ 2 * L * g * (3 * Q * y ^ 4 - 6 * P * Q ^ 2 * y ^ 5)) * hν +
    (K ^ 2 * L * (-g ^ 2 + ν * g ^ 3) * Z) * hν2

theorem reindex {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) (f : ℕ → R) : ∀ M : ℕ,
    ∑ k ∈ (range (p * M)).filter (fun k => ¬ p ∣ k), f k =
      ∑ q ∈ range M, ∑ u ∈ range (p - 1), f (p * q + u + 1)
  | 0 => by simp
  | M + 1 => by
    rw [sum_filter, Nat.mul_succ, sum_range_add, ← sum_filter, reindex p hp f M, sum_range_succ]
    congr 1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ', Nat.add_sub_cancel]
    simp only [add_zero, dvd_mul_right, not_true_eq_false, if_false]
    apply sum_congr rfl
    intro u hu
    rw [mem_range] at hu
    have hnd := not_dvd_blk (p' + 1) M u (by omega)
    rw [if_pos (by rw [← add_assoc]; exact hnd), ← add_assoc]

theorem core (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) :
    ∑ k ∈ (range (p ^ (s + 1))).filter (fun k => ¬ p ∣ k),
      ((((p ^ (s + 1) - 1).choose (k - 1) ^ 2 * (p ^ (s + 1) + (k - 1)).choose (k - 1) : ℕ) :
        ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹) ^ 3) = 0 := by
  rw [show p ^ (s + 1) = p * p ^ s from pow_succ' p s]
  set ν := ((p * p ^ s : ℕ) : ZMod (p ^ 3)) with hνdef
  have hν : ν * p = 0 := by
    rw [hνdef]; push_cast
    rw [show (p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ s * p = (p : ZMod (p ^ 3)) ^ (s + 2) by ring]
    exact OMA.A357506Steps.CosterSAQ.pz p _ (by omega)
  have hν2 : ν ^ 2 = 0 := by
    rw [hνdef]; push_cast
    rw [show ((p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ s) ^ 2 = (p : ZMod (p ^ 3)) ^ (2 * s + 2) by ring]
    exact OMA.A357506Steps.CosterSAQ.pz p _ (by omega)
  rw [reindex p hp.pos _ (p ^ s)]
  have h1 : ∀ q ∈ range (p ^ s), ∑ u ∈ range (p - 1),
      ((((p * p ^ s - 1).choose (p * q + u + 1 - 1) ^ 2 *
        (p * p ^ s + (p * q + u + 1 - 1)).choose (p * q + u + 1 - 1) : ℕ) : ZMod (p ^ 3)) *
        (((p * q + u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) =
      ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3))) *
        ∑ u ∈ range (p - 1), ((((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 -
          ν * (∑ i ∈ range u, ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹) * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) +
      ((p : ZMod (p ^ 3)) * ((q : ZMod (p ^ 3)) * ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3))))) *
          ∑ u ∈ range (p - 1), (-3 * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) +
      ((p : ZMod (p ^ 3)) ^ 2 * ((q : ZMod (p ^ 3)) ^ 2 * ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3))))) *
          ∑ u ∈ range (p - 1), (6 * (((u + 1 : ℕ) : ZMod (p ^ 3))⁻¹) ^ 5) := by
    intro q hq
    rw [mem_range] at hq
    rw [sum_congr rfl (fun u hu => termK p (p ^ s) q u hp h5 hq (by rw [mem_range] at hu; omega) ν rfl hν hν2),
      sum_add_distrib, sum_add_distrib]
    simp only [mul_sum]
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
  obtain ⟨v0, v1, v2⟩ := OMA.A357506Steps.CosterSAQ.vQ p s hp h5 hs
  push_cast at v0 v1 v2
  rw [mul_sum] at v1 v2
  rw [v0, v1, v2]
  ring

theorem termP_eq (p r k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) (e : ℕ) :
    ((((p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k : ℕ)) : ZMod (p ^ e)) =
      ((p ^ r : ℕ) : ZMod (p ^ e)) ^ 3 *
        ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + (k - 1)).choose (k - 1) : ℕ) : ZMod (p ^ e)) *
          ((k : ZMod (p ^ e))⁻¹) ^ 3) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  have hN0 : p ^ r ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, p ^ r = n + 1 := ⟨p ^ r - 1, by omega⟩
  have key1 := Nat.add_one_mul_choose_eq n j
  have key2 := Nat.choose_succ_right_eq (n + 1 + j) j
  have hinv := ZMod.coe_mul_inv_eq_one (j + 1) (coprime_of_not_dvd hp hk e)
  rw [hn, show n + 1 - 1 = n by omega, show j + 1 - 1 = j by omega,
    show n + 1 + (j + 1) - 1 = n + 1 + j by omega]
  rw [show n + 1 + j - j = n + 1 by omega] at key2
  have k1 : ((n + 1 : ℕ) : ZMod (p ^ e)) * (n.choose j : ZMod (p ^ e)) =
      ((n + 1).choose (j + 1) : ZMod (p ^ e)) * ((j + 1 : ℕ) : ZMod (p ^ e)) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod (p ^ e))) key1
  have k2 : (((n + 1 + j).choose (j + 1) : ℕ) : ZMod (p ^ e)) * ((j + 1 : ℕ) : ZMod (p ^ e)) =
      (((n + 1 + j).choose j : ℕ) : ZMod (p ^ e)) * ((n + 1 : ℕ) : ZMod (p ^ e)) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod (p ^ e))) key2
  simp only [Nat.cast_mul, Nat.cast_pow]
  set i := ((j + 1 : ℕ) : ZMod (p ^ e))⁻¹
  set x := ((j + 1 : ℕ) : ZMod (p ^ e))
  set ν := ((n + 1 : ℕ) : ZMod (p ^ e))
  set c := (((n + 1).choose (j + 1) : ℕ) : ZMod (p ^ e))
  set d := ((n.choose j : ℕ) : ZMod (p ^ e))
  set G := (((n + 1 + j).choose (j + 1) : ℕ) : ZMod (p ^ e))
  set H := (((n + 1 + j).choose j : ℕ) : ZMod (p ^ e))
  have hc : c = ν * d * i := by linear_combination (-i) * k1 - c * hinv
  have hG : G = H * ν * i := by linear_combination i * k2 - G * hinv
  rw [hc, hG]
  ring

/- SPA: the part of P(p^r) with p not dividing k vanishes mod p^(3r+3), r >= 2. -/
theorem SPA (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 2 ≤ r) :
    p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k),
      (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k := by
  have hfil : (range (p ^ r + 1)).filter (fun k => ¬ p ∣ k) =
      (range (p ^ r)).filter (fun k => ¬ p ∣ k) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hpk⟩
      refine ⟨?_, hpk⟩
      rcases Nat.lt_or_ge k (p ^ r) with h | h
      · exact h
      · exfalso
        have : k = p ^ r := by omega
        exact hpk (this ▸ dvd_pow_self p (by omega))
    · rintro ⟨hk, hpk⟩
      exact ⟨by omega, hpk⟩
  rw [hfil]
  set U := (range (p ^ r)).filter (fun k => ¬ p ∣ k) with hU
  have : NeZero (p ^ (3 * r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ^ 3 ∣ p ^ (3 * r + 3) := pow_dvd_pow p (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  set Y := ∑ k ∈ U, ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + (k - 1)).choose (k - 1) : ℕ) :
    ZMod (p ^ (3 * r + 3))) * ((k : ZMod (p ^ (3 * r + 3)))⁻¹) ^ 3) with hY
  have hsum : ∑ k ∈ U, ((((p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k : ℕ)) : ZMod (p ^ (3 * r + 3))) =
      ((p ^ r : ℕ) : ZMod (p ^ (3 * r + 3))) ^ 3 * Y := by
    rw [hY, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hU, mem_filter] at hk
    exact termP_eq p r k hp hk.2 (3 * r + 3)
  rw [hsum]
  have hφ : ZMod.castHom hdvd (ZMod (p ^ 3)) Y = 0 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [← core p s hp h5 (by omega), hY, map_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_filter] at hk
    rw [map_mul, map_pow, map_natCast, cast_inv hdvd k (coprime_of_not_dvd hp hk.2 _)]
  have hv : (Y.val : ZMod (p ^ 3)) = 0 := by
    have := map_natCast (ZMod.castHom hdvd (ZMod (p ^ 3))) Y.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hφ
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  rw [← ZMod.natCast_zmod_val Y, hy]
  have hz : ((p : ZMod (p ^ (3 * r + 3)))) ^ (3 * r + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (3 * r + 3))
  have hpow : ((p : ZMod (p ^ (3 * r + 3))) ^ r) ^ 3 * (p : ZMod (p ^ (3 * r + 3))) ^ 3 =
      (p : ZMod (p ^ (3 * r + 3))) ^ (3 * r + 3) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  push_cast
  rw [← mul_assoc, hpow, hz, zero_mul]

end OMA.A357506Steps.CosterSPA

namespace OMA.A357506Steps.CosterSA2H2

open Finset Nat

theorem filt_zero (p : ℕ) : (range (0 + 1)).filter (fun i => ¬ p ∣ i) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro i hi
  rw [mem_range] at hi
  rw [show i = 0 by omega]
  exact fun h => h (dvd_zero p)

theorem div_blk (p d : ℕ) (hp : 0 < p) : (p * d + (p - 1)) / p = d := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]
  simp

/- exact block factorisation of C(pM-1, j). -/
theorem L1 (p M : ℕ) (hp : 0 < p) : ∀ j, j < p * M →
    (((p * M - 1).choose j : ℕ) : ℤ) * ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
    (((M - 1).choose (j / p) : ℕ) : ℤ) *
      ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : ℤ) - i)
  | 0, _ => by rw [filt_zero]; simp
  | j + 1, hj => by
    have ih := L1 p M hp j (by omega)
    rw [range_add_one, filter_insert]
    have rc := Nat.choose_succ_right_eq (p * M - 1) j
    have rc' : (((p * M - 1).choose (j + 1) : ℕ) : ℤ) * ((j : ℤ) + 1) =
        (((p * M - 1).choose j : ℕ) : ℤ) * (((p * M : ℕ) : ℤ) - 1 - j) := by
      have e := congrArg (fun n : ℕ => (n : ℤ)) rc
      simp only [Nat.cast_mul] at e
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
      push_cast at e ⊢
      linear_combination e
    by_cases hd : p ∣ j + 1
    · rw [if_neg (fun h => h hd)]
      obtain ⟨c, hc⟩ := hd
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
        rcases c with _ | c
        · simp at hc
        · omega⟩
      set m := p * d with hm
      have hj' : j = p * d + (p - 1) := by rw [Nat.mul_succ] at hc; omega
      have hq1 : (j + 1) / p = d + 1 := by rw [hc]; exact Nat.mul_div_cancel_left _ hp
      have hq0 : j / p = d := by rw [hj']; exact div_blk p d hp
      rw [hq0] at ih
      rw [hq1]
      have hdM : d + 1 < M := by
        have : p * (d + 1) < p * M := by rw [← hc]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      have rc2 := Nat.choose_succ_right_eq (M - 1) d
      have rc2' : (((M - 1).choose (d + 1) : ℕ) : ℤ) * ((d : ℤ) + 1) =
          (((M - 1).choose d : ℕ) : ℤ) * ((M : ℤ) - 1 - d) := by
        have e := congrArg (fun n : ℕ => (n : ℤ)) rc2
        simp only [Nat.cast_mul] at e
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
        push_cast at e ⊢
        linear_combination e
      have hjz : (j : ℤ) + 1 = (p : ℤ) * ((d : ℤ) + 1) := by exact_mod_cast hc
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have key : (((p * M - 1).choose (j + 1) : ℕ) : ℤ) * ((d : ℤ) + 1) =
          (((p * M - 1).choose j : ℕ) : ℤ) * ((M : ℤ) - 1 - d) := by
        apply mul_left_cancel₀ hp0
        push_cast at rc' ⊢
        linear_combination rc' - (((p * M - 1).choose (j + 1) : ℕ) : ℤ) * hjz -
          (((p * M - 1).choose j : ℕ) : ℤ) * hjz
      apply mul_right_cancel₀ (show ((d : ℤ) + 1) ≠ 0 by positivity)
      linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) * key +
        ((M : ℤ) - 1 - d) * ih - (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : ℤ) - i)) * rc2'
    · rw [if_pos hd, prod_insert (by simp), prod_insert (by simp)]
      have hq : (j + 1) / p = j / p := by
        rw [Nat.succ_div_of_not_dvd hd]
      rw [hq]
      push_cast at rc' ih ⊢
      linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) * rc' +
        ((p : ℤ) * M - 1 - j) * ih

/- exact block factorisation of C(pM+j, j). -/
theorem L2 (p M : ℕ) (hp : 0 < p) : ∀ j,
    (((p * M + j).choose j : ℕ) : ℤ) * ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
    (((M + j / p).choose (j / p) : ℕ) : ℤ) *
      ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : ℤ) + i)
  | 0 => by rw [filt_zero]; simp
  | j + 1 => by
    have ih := L2 p M hp j
    rw [range_add_one, filter_insert]
    have rc := Nat.add_one_mul_choose_eq (p * M + j) j
    have rc' : (((p * M + (j + 1)).choose (j + 1) : ℕ) : ℤ) * ((j : ℤ) + 1) =
        ((p * M : ℕ) + (j : ℤ) + 1) * (((p * M + j).choose j : ℕ) : ℤ) := by
      have e := congrArg (fun n : ℕ => (n : ℤ)) rc
      rw [show p * M + j + 1 = p * M + (j + 1) by ring] at e
      push_cast at e ⊢
      linear_combination -e
    by_cases hd : p ∣ j + 1
    · rw [if_neg (fun h => h hd)]
      obtain ⟨c, hc⟩ := hd
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
        rcases c with _ | c
        · simp at hc
        · omega⟩
      set m := p * d with hm
      have hj' : j = p * d + (p - 1) := by rw [Nat.mul_succ] at hc; omega
      have hq1 : (j + 1) / p = d + 1 := by rw [hc]; exact Nat.mul_div_cancel_left _ hp
      have hq0 : j / p = d := by rw [hj']; exact div_blk p d hp
      rw [hq0] at ih
      rw [hq1]
      have rc2 := Nat.add_one_mul_choose_eq (M + d) d
      have rc2' : (((M + (d + 1)).choose (d + 1) : ℕ) : ℤ) * ((d : ℤ) + 1) =
          ((M : ℤ) + d + 1) * (((M + d).choose d : ℕ) : ℤ) := by
        have e := congrArg (fun n : ℕ => (n : ℤ)) rc2
        rw [show M + d + 1 = M + (d + 1) by ring] at e
        push_cast at e ⊢
        linear_combination -e
      have hjz : (j : ℤ) + 1 = (p : ℤ) * ((d : ℤ) + 1) := by exact_mod_cast hc
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have key : (((p * M + (j + 1)).choose (j + 1) : ℕ) : ℤ) * ((d : ℤ) + 1) =
          ((M : ℤ) + d + 1) * (((p * M + j).choose j : ℕ) : ℤ) := by
        apply mul_left_cancel₀ hp0
        push_cast at rc' ⊢
        linear_combination rc' - (((p * M + (j + 1)).choose (j + 1) : ℕ) : ℤ) * hjz +
          (((p * M + j).choose j : ℕ) : ℤ) * hjz
      apply mul_right_cancel₀ (show ((d : ℤ) + 1) ≠ 0 by positivity)
      linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) * key +
        ((M : ℤ) + d + 1) * ih - (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : ℤ) + i)) * rc2'
    · rw [if_pos hd, prod_insert (by simp), prod_insert (by simp)]
      have hq : (j + 1) / p = j / p := by
        rw [Nat.succ_div_of_not_dvd hd]
      rw [hq]
      push_cast at rc' ih ⊢
      linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) * rc' +
        ((p : ℤ) * M + j + 1) * ih


/-! Generic ring lemmas, with an abstract inverse function ι on units -/

theorem prod_expand {R : Type*} [CommRing R] (ν i2 : R) (h3 : ν ^ 3 = 0) (h2 : 2 * i2 = 1)
    (a : ℕ → R) (S : Finset ℕ) :
    ∏ i ∈ S, ((ν * a i - 1) ^ 2 * (1 + ν * a i)) =
      1 - ν * (∑ i ∈ S, a i) + ν ^ 2 * (i2 * ((∑ i ∈ S, a i) ^ 2 - 3 * ∑ i ∈ S, a i ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [prod_insert hx, sum_insert hx, sum_insert hx, ih]
    set h := ∑ i ∈ S, a i
    set g := ∑ i ∈ S, a i ^ 2
    set b := a x
    linear_combination (-(ν ^ 2 * (b * h - b ^ 2))) * h2 +
      (-(b * i2 * (h ^ 2 - 3 * g)) + b ^ 2 * h - ν * b ^ 2 * i2 * (h ^ 2 - 3 * g) + b ^ 3 -
        ν * b ^ 3 * h + ν ^ 2 * b ^ 3 * i2 * (h ^ 2 - 3 * g)) * h3

theorem prod_unit {R : Type*} [CommRing R] (p : ℕ) (ι : ℕ → R)
    (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) (j : ℕ) :
    (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (i : R)) *
      ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), ι i = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one (fun i hi => hι i (mem_filter.1 hi).2)

theorem C1R {R : Type*} [CommRing R] (p M : ℕ) (hp : 0 < p) (ι : ℕ → R)
    (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) (j : ℕ) (hj : j < p * M) :
    (((p * M - 1).choose j : ℕ) : R) = (((M - 1).choose (j / p) : ℕ) : R) *
      ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : R) * ι i - 1) := by
  have h := congrArg (fun z : ℤ => (z : R)) (L1 p M hp j hj)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at h
  have hu := prod_unit p ι hι j
  have e : ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : R) * ι i - 1) =
      (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : R) - i)) *
        ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), ι i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl (fun i hi => ?_)
    have := hι i (mem_filter.1 hi).2
    linear_combination this
  rw [e]
  linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), ι i) * h -
    (((p * M - 1).choose j : ℕ) : R) * hu

theorem C2R {R : Type*} [CommRing R] (p M : ℕ) (hp : 0 < p) (ι : ℕ → R)
    (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) (j : ℕ) :
    (((p * M + j).choose j : ℕ) : R) = (((M + j / p).choose (j / p) : ℕ) : R) *
      ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (1 + ((p * M : ℕ) : R) * ι i) := by
  have h := congrArg (fun z : ℤ => (z : R)) (L2 p M hp j)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_add] at h
  have hu := prod_unit p ι hι j
  have e : ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (1 + ((p * M : ℕ) : R) * ι i) =
      (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), (((p * M : ℕ) : R) + i)) *
        ∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), ι i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl (fun i hi => ?_)
    have := hι i (mem_filter.1 hi).2
    linear_combination -this
  rw [e]
  linear_combination (∏ i ∈ (range (j + 1)).filter (fun i => ¬ p ∣ i), ι i) * h -
    (((p * M + j).choose j : ℕ) : R) * hu

/- The filtered range up to `p*q+u` splits into whole blocks and a partial block. -/
theorem split_F {A : Type*} [AddCommMonoid A] (p q u : ℕ) (hp : 0 < p) (hu : u + 1 < p)
    (f : ℕ → A) :
    ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), f i =
      (∑ j ∈ range q, ∑ w ∈ range (p - 1), f (p * j + w + 1)) +
        ∑ w ∈ range u, f (p * q + w + 1) := by
  rw [← OMA.A357506Steps.CosterSPA.reindex p hp f q, sum_filter, sum_filter,
    show p * q + u + 1 = p * q + (u + 1) by omega, sum_range_add, sum_range_succ']
  congr 1
  rw [if_neg (by simp), add_zero]
  refine sum_congr rfl (fun w hw => ?_)
  rw [mem_range] at hw
  rw [← add_assoc, if_pos (OMA.A357506Steps.CosterSPA.not_dvd_blk p q w (by omega))]

theorem div_q (p q u : ℕ) (hp : 0 < p) (hu : u < p) : (p * q + u) / p = q := by
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hu, add_zero]

/- Exact expansion of one term of the H2 sum, for any commutative ring where `ν^3 = 0`. -/
theorem term_id {R : Type*} [CommRing R] (p M q u : ℕ) (hp : 0 < p) (hu : u + 1 < p) (hq : q < M)
    (ι : ℕ → R) (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) (i2 : R) (h2 : 2 * i2 = 1)
    (h3 : ((p * M : ℕ) : R) ^ 3 = 0) :
    ((((p * M - 1).choose (p * q + u + 1 - 1) ^ 2 * (p * M + (p * q + u + 1)).choose (p * q + u + 1) : ℕ) : R) -
      (((M - 1).choose q ^ 2 * (M + q).choose q : ℕ) : R)) * ι (p * q + u + 1) ^ 2 =
    ((p * M : ℕ) : R) * ((((M - 1).choose q ^ 2 * (M + q).choose q : ℕ) : R) *
      ((ι (p * q + u + 1) - ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) *
        ι (p * q + u + 1) ^ 2)) +
    ((p * M : ℕ) : R) ^ 2 * ((((M - 1).choose q ^ 2 * (M + q).choose q : ℕ) : R) *
      ((i2 * ((∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) ^ 2 -
          3 * ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2) -
        (∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) * ι (p * q + u + 1)) *
        ι (p * q + u + 1) ^ 2)) := by
  have hlt : p * q + u < p * M := by
    have := Nat.mul_le_mul_left p (show q + 1 ≤ M by omega)
    rw [mul_add, mul_one] at this; omega
  have hC1 := C1R p M hp ι hι (p * q + u) hlt
  have hC2 := C2R p M hp ι hι (p * q + u + 1)
  rw [div_q p q u hp (by omega)] at hC1
  rw [show p * q + u + 1 = p * q + (u + 1) by omega, div_q p q (u + 1) hp hu,
    show p * q + (u + 1) = p * q + u + 1 by omega] at hC2
  have hF : (range (p * q + u + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (p * q + u + 1) ((range (p * q + u + 1)).filter (fun i => ¬ p ∣ i)) := by
    rw [range_add_one, filter_insert, if_pos (OMA.A357506Steps.CosterSPA.not_dvd_blk p q u hu)]
  have hnm : p * q + u + 1 ∉ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i) := by
    simp [mem_filter, mem_range]
  rw [hF, prod_insert hnm] at hC2
  rw [show p * q + u + 1 - 1 = p * q + u by omega]
  have hP := prod_expand (((p * M : ℕ) : R)) i2 h3 h2 ι ((range (p * q + u + 1)).filter (fun i => ¬ p ∣ i))
  rw [prod_mul_distrib, prod_pow] at hP
  generalize ((p * M : ℕ) : R) = ν at *
  push_cast
  rw [hC1, hC2]
  set X := ∏ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), (ν * ι i - 1)
  set Y := ∏ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), (1 + ν * ι i)
  set h := ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i
  set g := ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2
  set κ := ι (p * q + u + 1)
  set C1 := (((M - 1).choose q : ℕ) : R)
  set C2 := (((M + q).choose q : ℕ) : R)
  linear_combination (C1 ^ 2 * C2 * κ ^ 2 * (1 + ν * κ)) * hP +
    (C1 ^ 2 * C2 * κ ^ 3 * i2 * (h ^ 2 - 3 * g)) * h3

/-! The mod `p^3` part (first order in `ν`) -/

theorem inv_exp {R : Type*} [CommRing R] (x t a b : R) (ha : x * a = 1) (hb : (x + t) * b = 1)
    (ht : t ^ 3 = 0) : b = a - t * a ^ 2 + t ^ 2 * a ^ 3 := by
  linear_combination (a - t * a ^ 2 + t ^ 2 * a ^ 3) * hb - (b * a ^ 3) * ht -
    b * (1 - t * a + t ^ 2 * a ^ 2) * ha

theorem t3 (p q : ℕ) : ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 3 = 0 := by
  rw [mul_pow, OMA.A357506Steps.CosterSAQ.pz p 3 le_rfl, zero_mul]

theorem quad_const (p : ℕ) (c : ZMod (p ^ 3)) : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ,
    c = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 :=
  ⟨c, 0, 0, fun q => by ring⟩

theorem quad_add (p : ℕ) (f g : ℕ → ZMod (p ^ 3))
    (hf : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2)
    (hg : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q + g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  obtain ⟨a0, a1, a2, ha⟩ := hf
  obtain ⟨b0, b1, b2, hb⟩ := hg
  exact ⟨a0 + b0, a1 + b1, a2 + b2, fun q => by rw [ha q, hb q]; ring⟩

theorem quad_sub (p : ℕ) (f g : ℕ → ZMod (p ^ 3))
    (hf : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2)
    (hg : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q - g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  obtain ⟨a0, a1, a2, ha⟩ := hf
  obtain ⟨b0, b1, b2, hb⟩ := hg
  exact ⟨a0 - b0, a1 - b1, a2 - b2, fun q => by rw [ha q, hb q]; ring⟩

theorem quad_mul (p : ℕ) (f g : ℕ → ZMod (p ^ 3))
    (hf : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2)
    (hg : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q * g q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  obtain ⟨a0, a1, a2, ha⟩ := hf
  obtain ⟨b0, b1, b2, hb⟩ := hg
  refine ⟨a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, fun q => ?_⟩
  rw [ha q, hb q]
  linear_combination (a1 * b2 + a2 * b1 + a2 * b2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)))) * t3 p q

theorem quad_sum (p : ℕ) {α : Type*} (s : Finset α) (f : α → ℕ → ZMod (p ^ 3))
    (h : ∀ a ∈ s, ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ,
      f a q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ,
      ∑ a ∈ s, f a q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, fun q => by simp⟩
  | insert x s hx ih =>
    have hx' := h x (mem_insert_self x s)
    have ih' := ih (fun a ha => h a (mem_insert_of_mem ha))
    obtain ⟨c0, c1, c2, hc⟩ := quad_add p (f x) (fun q => ∑ a ∈ s, f a q) hx' ih'
    exact ⟨c0, c1, c2, fun q => by rw [sum_insert hx]; exact hc q⟩

theorem quad_inv (p w : ℕ) (hw : w + 1 < p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ,
      ι (p * q + w + 1) = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  refine ⟨ι (w + 1), -(ι (w + 1)) ^ 2, ι (w + 1) ^ 3, fun q => ?_⟩
  have ha := hι (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hb := hι (p * q + w + 1) (OMA.A357506Steps.CosterSPA.not_dvd_blk p q w hw)
  have e : ((p * q + w + 1 : ℕ) : ZMod (p ^ 3)) = ((w + 1 : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * q := by
    push_cast; ring
  rw [e] at hb
  rw [inv_exp _ _ _ _ ha hb (t3 p q)]
  ring

theorem quad_zero (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (f : ℕ → ZMod (p ^ 3))
    (hf : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ,
      f q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∑ q ∈ range (p ^ s), (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)) * f q = 0 := by
  obtain ⟨c0, c1, c2, hc⟩ := hf
  obtain ⟨v0, v1, v2⟩ := OMA.A357506Steps.CosterSAQ.vQ p s hp h5 hs
  push_cast at v0 v1 v2 ⊢
  have e : ∑ q ∈ range (p ^ s), ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
      (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3))) * f q =
      c0 * ∑ q ∈ range (p ^ s), ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3))) +
      c1 * ((p : ZMod (p ^ 3)) * ∑ q ∈ range (p ^ s), (q : ZMod (p ^ 3)) *
        ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)))) +
      c2 * ((p : ZMod (p ^ 3)) ^ 2 * ∑ q ∈ range (p ^ s), (q : ZMod (p ^ 3)) ^ 2 *
        ((((p ^ s - 1).choose q : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun q _ => ?_)
    rw [hc q]; ring
  rw [e, v0, v1, v2]; ring

theorem quad_pow2 (p : ℕ) (f : ℕ → ZMod (p ^ 3))
    (hf : ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2) :
    ∃ c0 c1 c2 : ZMod (p ^ 3), ∀ q : ℕ, f q ^ 2 = c0 + c1 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) + c2 * ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) ^ 2 := by
  obtain ⟨c0, c1, c2, h⟩ := quad_mul p f f hf hf
  exact ⟨c0, c1, c2, fun q => by rw [pow_two]; exact h q⟩

theorem exp_blk (p j w : ℕ) (hw : w + 1 < p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ι (p * j + w + 1) = ι (w + 1) - ((p : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))) * ι (w + 1) ^ 2 +
      ((p : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))) ^ 2 * ι (w + 1) ^ 3 := by
  have ha := hι (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hb := hι (p * j + w + 1) (OMA.A357506Steps.CosterSPA.not_dvd_blk p j w hw)
  have e : ((p * j + w + 1 : ℕ) : ZMod (p ^ 3)) = ((w + 1 : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * (j : ZMod (p ^ 3)) := by
    push_cast; ring
  rw [e] at hb
  exact inv_exp _ _ _ _ ha hb (t3 p j)

/- Pairing `w+1` with `p-(w+1)`. -/
theorem pair_sum {R : Type*} [CommRing R] (p : ℕ) (h5 : 5 ≤ p) (ι : ℕ → R)
    (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) :
    2 * ∑ w ∈ range (p - 1), ι (w + 1) =
      (p : R) * ∑ w ∈ range (p - 1), ι (w + 1) * ι (p - 1 - 1 - w + 1) := by
  have hr := sum_range_reflect (fun w => ι (w + 1)) (p - 1)
  rw [two_mul]
  nth_rewrite 2 [← hr]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl (fun w hw => ?_)
  rw [mem_range] at hw
  have ha := hι (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hb := hι (p - 1 - 1 - w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hxy : ((w + 1 : ℕ) : R) + ((p - 1 - 1 - w + 1 : ℕ) : R) = (p : R) := by
    rw [← Nat.cast_add, show (w + 1) + (p - 1 - 1 - w + 1) = p by omega]
  linear_combination (-(ι (p - 1 - 1 - w + 1))) * ha + (-(ι (w + 1))) * hb +
    (ι (w + 1) * ι (p - 1 - 1 - w + 1)) * hxy

theorem two_inv {R : Type*} [CommRing R] (p : ℕ) (h5 : 5 ≤ p) (ι : ℕ → R)
    (hι : ∀ i, ¬ p ∣ i → (i : R) * ι i = 1) : 2 * ι 2 = 1 := by
  have := hι 2 (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
  exact_mod_cast this

theorem H1p (p : ℕ) (h5 : 5 ≤ p) (ι : ℕ → ZMod p) (hι : ∀ i, ¬ p ∣ i → (i : ZMod p) * ι i = 1) :
    ∑ w ∈ range (p - 1), ι (w + 1) = 0 := by
  have h := pair_sum p h5 ι hι
  rw [ZMod.natCast_self, zero_mul] at h
  have h2 := two_inv p h5 ι hι
  linear_combination ι 2 * h - (∑ w ∈ range (p - 1), ι (w + 1)) * h2

theorem H2p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ι : ℕ → ZMod p)
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod p) * ι i = 1) :
    ∑ w ∈ range (p - 1), ι (w + 1) ^ 2 = 0 := by
  have h := OMA.A357506Steps.JacobsthalProof.filter_inv_sq_sum p 1 hp h5 le_rfl
  have hd : p ∣ p ^ 1 := by rw [pow_one]
  have h1 := congrArg (ZMod.castHom hd (ZMod p)) h
  rw [map_sum, map_zero] at h1
  rw [sum_congr rfl (fun x hx => by
    rw [map_pow, OMA.A357506Steps.CosterSPA.cast_inv hd x
      (OMA.A357506Steps.JacobsthalProof.coprime_of_not_dvd hp (mem_filter.1 hx).2 1)])] at h1
  rw [pow_one] at h1
  have hr := OMA.A357506Steps.CosterSPA.reindex p hp.pos (fun m => (((m : ℕ) : ZMod p))⁻¹ ^ 2) 1
  rw [mul_one] at hr
  rw [hr] at h1
  simp only [range_one, sum_singleton, mul_zero, zero_add] at h1
  rw [← h1]
  refine sum_congr rfl (fun w hw => ?_)
  rw [mem_range] at hw
  have hnd : ¬ p ∣ w + 1 := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have ha := hι (w + 1) hnd
  have hb := ZMod.coe_mul_inv_eq_one (w + 1) (Nat.Coprime.pow_right 1
    ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)))
  rw [pow_one] at hb
  congr 1
  linear_combination (((w + 1 : ℕ) : ZMod p))⁻¹ * ha - ι (w + 1) * hb

theorem castp (p : ℕ) (hp : p.Prime) (z : ZMod (p ^ 3))
    (hz : ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) z = 0) :
    ∃ c : ZMod (p ^ 3), z = (p : ZMod (p ^ 3)) * c := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hm]
  push_cast; ring

theorem iota_p (p : ℕ) (ι : ℕ → ZMod (p ^ 3)) (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ∀ i, ¬ p ∣ i → (i : ZMod p) * (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) (ι i)) = 1 := by
  intro i hi
  have := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) (hι i hi)
  rwa [map_mul, map_natCast, map_one] at this

theorem H2fact (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ∃ c : ZMod (p ^ 3), ∑ w ∈ range (p - 1), ι (w + 1) ^ 2 = (p : ZMod (p ^ 3)) * c := by
  apply castp p hp
  rw [map_sum]
  simp only [map_pow]
  exact H2p p hp h5 _ (iota_p p ι hι)

theorem H1fact (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ∃ c : ZMod (p ^ 3), ∑ w ∈ range (p - 1), ι (w + 1) = (p : ZMod (p ^ 3)) ^ 2 * c := by
  have h := pair_sum p h5 ι hι
  obtain ⟨c, hc⟩ := castp p hp (∑ w ∈ range (p - 1), ι (w + 1) * ι (p - 1 - 1 - w + 1)) (by
    set cH := ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)
    have hι' := iota_p p ι hι
    have hpr := pair_sum p h5 (fun i => cH (ι i)) hι'
    rw [map_sum]
    simp only [map_mul]
    have hH2 := H2p p hp h5 _ hι'
    rw [← neg_eq_zero, ← hH2, ← sum_neg_distrib]
    refine sum_congr rfl (fun w hw => ?_)
    rw [mem_range] at hw
    have ha := hι' (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    have hb := hι' (p - 1 - 1 - w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    have hxy : ((w + 1 : ℕ) : ZMod p) + ((p - 1 - 1 - w + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show (w + 1) + (p - 1 - 1 - w + 1) = p by omega, ZMod.natCast_self]
    linear_combination (-(cH (ι (w + 1)) * cH (ι (w + 1)) * cH (ι (p - 1 - 1 - w + 1)))) * hxy +
      (cH (ι (w + 1)) * cH (ι (p - 1 - 1 - w + 1))) * ha + (cH (ι (w + 1)) ^ 2) * hb)
  have h2 := two_inv p h5 ι hι
  refine ⟨ι 2 * c, ?_⟩
  rw [hc] at h
  linear_combination ι 2 * h - (∑ w ∈ range (p - 1), ι (w + 1)) * h2

theorem blk1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) (j : ℕ) :
    ∃ β : ZMod (p ^ 3), ∑ w ∈ range (p - 1), ι (p * j + w + 1) = (p : ZMod (p ^ 3)) ^ 2 * β := by
  obtain ⟨c1, h1⟩ := H1fact p hp h5 ι hι
  obtain ⟨c2, h2⟩ := H2fact p hp h5 ι hι
  have e : ∑ w ∈ range (p - 1), ι (p * j + w + 1) =
      ∑ w ∈ range (p - 1), ι (w + 1) - ((p : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))) * ∑ w ∈ range (p - 1), ι (w + 1) ^ 2 +
        ((p : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))) ^ 2 * ∑ w ∈ range (p - 1), ι (w + 1) ^ 3 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun w hw => ?_)
    rw [mem_range] at hw
    exact exp_blk p j w (by omega) ι hι
  refine ⟨c1 - (j : ZMod (p ^ 3)) * c2 + (j : ZMod (p ^ 3)) ^ 2 * ∑ w ∈ range (p - 1), ι (w + 1) ^ 3, ?_⟩
  rw [e, h1, h2]; ring

theorem blkG (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) (q : ℕ) :
    ∃ γ : ZMod (p ^ 3), ∑ u ∈ range (p - 1), ι (p * q + u + 1) ^ 2 = (p : ZMod (p ^ 3)) * γ := by
  obtain ⟨c2, h2⟩ := H2fact p hp h5 ι hι
  set P := (p : ZMod (p ^ 3))
  set Q := (q : ZMod (p ^ 3))
  have e : ∑ u ∈ range (p - 1), ι (p * q + u + 1) ^ 2 =
      ∑ u ∈ range (p - 1), ι (u + 1) ^ 2 + P * ∑ u ∈ range (p - 1),
        (2 * ι (u + 1) * (-(Q * ι (u + 1) ^ 2) + P * Q ^ 2 * ι (u + 1) ^ 3) +
          P * (-(Q * ι (u + 1) ^ 2) + P * Q ^ 2 * ι (u + 1) ^ 3) ^ 2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun u hu => ?_)
    rw [mem_range] at hu
    rw [exp_blk p q u (by omega) ι hι]
    ring
  rw [e, h2, ← mul_add]
  exact ⟨_, rfl⟩

/- First-order (in `ν`) part of the H2 sum, computed in `ZMod (p^3)`. -/
theorem core3 (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (ι : ℕ → ZMod (p ^ 3))
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ 3)) * ι i = 1) :
    ∑ q ∈ range (p ^ s), ∑ u ∈ range (p - 1),
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)) *
        ((ι (p * q + u + 1) - ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) *
          ι (p * q + u + 1) ^ 2) = 0 := by
  choose β hβ using blk1 p hp h5 ι hι
  choose γ hγ using blkG p hp h5 ι hι
  have step : ∀ q ∈ range (p ^ s), ∑ u ∈ range (p - 1),
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)) *
        ((ι (p * q + u + 1) - ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) *
          ι (p * q + u + 1) ^ 2) =
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod (p ^ 3)) *
        ∑ u ∈ range (p - 1), (ι (p * q + u + 1) - ∑ w ∈ range u, ι (p * q + w + 1)) *
          ι (p * q + u + 1) ^ 2 := by
    intro q _
    rw [← mul_sum]
    congr 1
    have hs' : ∀ u ∈ range (p - 1),
        (ι (p * q + u + 1) - ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) *
          ι (p * q + u + 1) ^ 2 =
        (ι (p * q + u + 1) - ∑ w ∈ range u, ι (p * q + w + 1)) * ι (p * q + u + 1) ^ 2 -
          ((p : ZMod (p ^ 3)) ^ 2 * ∑ j ∈ range q, β j) * ι (p * q + u + 1) ^ 2 := by
      intro u hu
      rw [mem_range] at hu
      rw [split_F p q u hp.pos (by omega)]
      simp only [hβ]
      rw [← mul_sum]
      ring
    rw [sum_congr rfl hs', sum_sub_distrib, ← mul_sum, hγ q]
    have hz : (p : ZMod (p ^ 3)) ^ 2 * (∑ j ∈ range q, β j) * ((p : ZMod (p ^ 3)) * γ q) = 0 := by
      rw [show (p : ZMod (p ^ 3)) ^ 2 * (∑ j ∈ range q, β j) * ((p : ZMod (p ^ 3)) * γ q) =
        (p : ZMod (p ^ 3)) ^ 3 * ((∑ j ∈ range q, β j) * γ q) by ring,
        OMA.A357506Steps.CosterSAQ.pz p 3 le_rfl, zero_mul]
    rw [hz, sub_zero]
  rw [sum_congr rfl step]
  apply quad_zero p s hp h5 hs
  apply quad_sum p (range (p - 1))
    (fun u q => (ι (p * q + u + 1) - ∑ w ∈ range u, ι (p * q + w + 1)) * ι (p * q + u + 1) ^ 2)
  intro u hu
  rw [mem_range] at hu
  apply quad_mul p (fun q => ι (p * q + u + 1) - ∑ w ∈ range u, ι (p * q + w + 1))
    (fun q => ι (p * q + u + 1) ^ 2)
  · apply quad_sub p (fun q => ι (p * q + u + 1)) (fun q => ∑ w ∈ range u, ι (p * q + w + 1))
    · exact quad_inv p u (by omega) ι hι
    · apply quad_sum p (range u) (fun w q => ι (p * q + w + 1))
      intro w hw
      rw [mem_range] at hw
      exact quad_inv p w (by omega) ι hι
  · exact quad_pow2 p (fun q => ι (p * q + u + 1)) (quad_inv p u (by omega) ι hι)

/-! The mod `p` part (second order in `ν`) -/

theorem shift_p (p j x : ℕ) (hx : ¬ p ∣ x) (ι : ℕ → ZMod p)
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod p) * ι i = 1) : ι (p * j + x) = ι x := by
  have ha := hι x hx
  have hb := hι (p * j + x) (fun h => hx ((Nat.dvd_add_right (dvd_mul_right p j)).1 h))
  have e : ((p * j + x : ℕ) : ZMod p) = (x : ZMod p) := by
    push_cast; rw [ZMod.natCast_self]; ring
  rw [e] at hb
  linear_combination ι x * hb - ι (p * j + x) * ha

theorem core1 (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (ι : ℕ → ZMod p)
    (hι : ∀ i, ¬ p ∣ i → (i : ZMod p) * ι i = 1) (c : ZMod p) :
    ∑ q ∈ range (p ^ s), ∑ u ∈ range (p - 1),
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod p) *
        ((c * ((∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) ^ 2 -
            3 * ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2) -
          (∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) * ι (p * q + u + 1)) *
          ι (p * q + u + 1) ^ 2) = 0 := by
  have hH1 := H1p p h5 ι hι
  have hH2 := H2p p hp h5 ι hι
  have hsh : ∀ j w, w < p - 1 → ι (p * j + w + 1) = ι (w + 1) := by
    intro j w hw
    rw [add_assoc]
    exact shift_p p j (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)) ι hι
  have e1 : ∀ q u, u < p - 1 →
      ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i = ∑ w ∈ range u, ι (w + 1) := by
    intro q u hu
    rw [split_F p q u hp.pos (by omega)]
    rw [sum_congr rfl (fun j _ => (sum_congr rfl (fun w hw => hsh j w (mem_range.1 hw))).trans hH1),
      sum_const_zero, zero_add]
    exact sum_congr rfl (fun w hw => hsh q w (by rw [mem_range] at hw; omega))
  have e2 : ∀ q u, u < p - 1 →
      ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2 = ∑ w ∈ range u, ι (w + 1) ^ 2 := by
    intro q u hu
    rw [split_F p q u hp.pos (by omega) (fun i => ι i ^ 2)]
    rw [sum_congr rfl (fun j _ => (sum_congr rfl (fun w hw => by
        rw [hsh j w (mem_range.1 hw)])).trans hH2),
      sum_const_zero, zero_add]
    exact sum_congr rfl (fun w hw => by rw [hsh q w (by rw [mem_range] at hw; omega)])
  have hQ0 : ∑ q ∈ range (p ^ s), (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod p) = 0 := by
    have v := (OMA.A357506Steps.CosterSAQ.vQ p s hp h5 hs).1
    have := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) v
    rw [map_sum, map_zero] at this
    simpa only [map_natCast] using this
  have step : ∀ q ∈ range (p ^ s), ∑ u ∈ range (p - 1),
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod p) *
        ((c * ((∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) ^ 2 -
            3 * ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2) -
          (∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) * ι (p * q + u + 1)) *
          ι (p * q + u + 1) ^ 2) =
      (((p ^ s - 1).choose q ^ 2 * (p ^ s + q).choose q : ℕ) : ZMod p) *
        ∑ u ∈ range (p - 1), ((c * ((∑ w ∈ range u, ι (w + 1)) ^ 2 - 3 * ∑ w ∈ range u, ι (w + 1) ^ 2) -
          (∑ w ∈ range u, ι (w + 1)) * ι (u + 1)) * ι (u + 1) ^ 2) := by
    intro q _
    rw [mul_sum]
    refine sum_congr rfl (fun u hu => ?_)
    rw [mem_range] at hu
    rw [e1 q u hu, e2 q u hu, hsh q u hu]
  rw [sum_congr rfl step, ← sum_mul, hQ0, zero_mul]

/-! Assembly -/

theorem lift1 (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (x : ZMod (p ^ (r + 3)))
    (hx : ZMod.castHom (pow_dvd_pow p (by omega : 3 ≤ r + 3)) (ZMod (p ^ 3)) x = 0) :
    ((p * p ^ (r - 1) : ℕ) : ZMod (p ^ (r + 3))) * x = 0 := by
  have : NeZero (p ^ (r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  rw [← ZMod.natCast_zmod_val x, hm, ← Nat.cast_mul,
    show p * p ^ (r - 1) * (p ^ 3 * m) = p ^ (r + 3) * m by
      rw [← _root_.pow_succ', show r - 1 + 1 = r by omega]; ring,
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem lift2 (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r) (x : ZMod (p ^ (r + 3)))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : r + 3 ≠ 0)) (ZMod p) x = 0) :
    ((p * p ^ (r - 1) : ℕ) : ZMod (p ^ (r + 3))) ^ 2 * x = 0 := by
  have : NeZero (p ^ (r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  rw [← ZMod.natCast_zmod_val x, hm, ← Nat.cast_pow, ← Nat.cast_mul,
    show (p * p ^ (r - 1)) ^ 2 * (p * m) = p ^ (r + 3) * (p ^ (r - 2) * m) by
      rw [← _root_.pow_succ', show r - 1 + 1 = r by omega, ← pow_mul, mul_left_comm, ← mul_assoc,
        ← _root_.pow_succ', ← mul_assoc, ← pow_add]
      congr 2; omega,
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

/- The H2 correction of reduction CosterSA_R1 holds for every prime `p ≥ 5` and `r ≥ 2`. -/
theorem H2_holds : ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + k).choose k : ℕ) : ZMod (p ^ (r + 3))) -
        (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
          ZMod (p ^ (r + 3)))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0 := by
  intro p r hp h5 hr
  obtain ⟨ι, hιdef⟩ : ∃ ι : ℕ → ZMod (p ^ (r + 3)), ι = fun i : ℕ => ((i : ZMod (p ^ (r + 3))))⁻¹ :=
    ⟨_, rfl⟩
  have hιe : ∀ k : ℕ, ((k : ZMod (p ^ (r + 3))))⁻¹ = ι k := fun k => by rw [hιdef]
  have hι : ∀ i, ¬ p ∣ i → (i : ZMod (p ^ (r + 3))) * ι i = 1 := fun i hi => by
    rw [← hιe]; exact ZMod.coe_mul_inv_eq_one i (OMA.A357506Steps.JacobsthalProof.coprime_of_not_dvd hp hi (r + 3))
  have hN : p ^ r = p * p ^ (r - 1) := by rw [← _root_.pow_succ']; congr 1; omega
  have h3 : ((p * p ^ (r - 1) : ℕ) : ZMod (p ^ (r + 3))) ^ 3 = 0 := by
    rw [← hN, ← Nat.cast_pow, ← pow_mul,
      show p ^ (r * 3) = p ^ (r + 3) * p ^ (2 * r - 3) by rw [← pow_add]; congr 1; omega,
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  simp only [hιe]
  rw [hN, OMA.A357506Steps.CosterSPA.reindex p hp.pos _ (p ^ (r - 1))]
  have key : ∀ q ∈ range (p ^ (r - 1)), ∀ u ∈ range (p - 1),
      ((((p * p ^ (r - 1) - 1).choose (p * q + u + 1 - 1) ^ 2 *
          (p * p ^ (r - 1) + (p * q + u + 1)).choose (p * q + u + 1) : ℕ) : ZMod (p ^ (r + 3))) -
        (((p ^ (r - 1) - 1).choose ((p * q + u + 1) / p) ^ 2 *
          (p ^ (r - 1) + (p * q + u + 1) / p).choose ((p * q + u + 1) / p) : ℕ) : ZMod (p ^ (r + 3)))) *
        ι (p * q + u + 1) ^ 2 =
      ((p * p ^ (r - 1) : ℕ) : ZMod (p ^ (r + 3))) *
        ((((p ^ (r - 1) - 1).choose q ^ 2 * (p ^ (r - 1) + q).choose q : ℕ) : ZMod (p ^ (r + 3))) *
          ((ι (p * q + u + 1) - ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) *
            ι (p * q + u + 1) ^ 2)) +
      ((p * p ^ (r - 1) : ℕ) : ZMod (p ^ (r + 3))) ^ 2 *
        ((((p ^ (r - 1) - 1).choose q ^ 2 * (p ^ (r - 1) + q).choose q : ℕ) : ZMod (p ^ (r + 3))) *
          ((ι 2 * ((∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) ^ 2 -
              3 * ∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i ^ 2) -
            (∑ i ∈ (range (p * q + u + 1)).filter (fun i => ¬ p ∣ i), ι i) * ι (p * q + u + 1)) *
            ι (p * q + u + 1) ^ 2)) := by
    intro q hq u hu
    rw [mem_range] at hq hu
    rw [show (p * q + u + 1) / p = q by rw [add_assoc]; exact div_q p q (u + 1) hp.pos (by omega)]
    exact term_id p (p ^ (r - 1)) q u hp.pos (by omega) hq ι hι (ι 2) (two_inv p h5 ι hι) h3
  rw [sum_congr rfl (fun q hq => sum_congr rfl (key q hq))]
  simp only [sum_add_distrib, ← mul_sum]
  rw [lift1 p r hp (by omega), lift2 p r hp hr, add_zero]
  · simp only [map_sum, map_mul, map_sub, map_pow, map_natCast, map_ofNat]
    have c1 := core1 p (r - 1) hp h5 (by omega) _ (fun i hi => by
      have := congrArg (ZMod.castHom (dvd_pow_self p (by omega : r + 3 ≠ 0)) (ZMod p)) (hι i hi)
      rwa [map_mul, map_natCast, map_one] at this)
      (ZMod.castHom (dvd_pow_self p (by omega : r + 3 ≠ 0)) (ZMod p) (ι 2))
    simp only [← mul_sum] at c1
    exact c1
  · simp only [map_sum, map_mul, map_sub, map_pow, map_natCast]
    have c3 := core3 p (r - 1) hp h5 (by omega) _ (fun i hi => by
      have := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : 3 ≤ r + 3)) (ZMod (p ^ 3))) (hι i hi)
      rwa [map_mul, map_natCast, map_one] at this)
    simp only [← mul_sum] at c3
    exact c3

end OMA.A357506Steps.CosterSA2H2

/-!
Step H1 of the SA reduction at r = 2 (all primes p at least 5).

Sum over units k below p^2 of A(k/p) / k^2 is 0 mod p^5, A(q) = C(p-1,q)^2 C(p+q,q).
Write k = p q + t; then 1/(pq+t)^2 = sum_{m<=4} (m+1) (-pq)^m / t^(m+2) mod p^5, so the sum is
Q0 S2 - 2p Q1 S3 + 3p^2 Q2 S4 - 4p^3 Q3 S5 + 5p^4 Q4 S6 with Q_m = sum_q q^m A(q), S_j = sum_t t^-j.
The m = 1, 2 terms are grouped as -p Q1 (2 S3 + 3p S4) + 3p^2 S4 (Q1 + Q2).
-/

namespace OMA.A357506Steps.CosterSA2H1r2

open Finset

/- the sum over a full residue system, as a sum over ZMod p. -/
theorem rsum {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p] (f : ZMod p → M) :
    ∑ n ∈ range p, f (n : ZMod p) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij' (fun n _ => (n : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hn)]
  · intro x _; exact ZMod.natCast_zmod_val x
  · intros; rfl

/- power sums over ZMod p vanish unless p - 1 divides the exponent. -/
theorem psum (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : j ≠ 0) (hd : ¬ (p - 1) ∣ j) :
    ∑ x : ZMod p, x ^ j = 0 := by
  classical
  have h := FiniteField.sum_pow_units (ZMod p) j
  rw [ZMod.card, if_neg hd] at h
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ j = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ j := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hj, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ j : ZMod p) := by simp [φ, ← hφ, univ.sum_map φ]
    _ = 0 := h

/- inverse power sums over the units below p vanish mod p. -/
theorem ipsum (p : ℕ) [hf : Fact p.Prime] (j : ℕ) (hj : j ≠ 0) (hd : ¬ (p - 1) ∣ j) :
    ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod p)⁻¹) ^ j = 0 := by
  have hr := Finset.sum_range_succ' (fun n : ℕ => (((n : ℕ) : ZMod p)⁻¹) ^ j) (p - 1)
  rw [Nat.sub_add_cancel hf.out.one_lt.le] at hr
  simp only [Nat.cast_zero, inv_zero, zero_pow hj, add_zero] at hr
  rw [← hr, rsum p (fun x => (x⁻¹) ^ j)]
  rw [show (∑ x : ZMod p, x⁻¹ ^ j) = ∑ x : ZMod p, (Equiv.inv (ZMod p) x) ^ j from rfl,
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ j)]
  exact psum p j hj hd

/- power sums over the residues below p vanish mod p. -/
theorem npsum (p : ℕ) [hf : Fact p.Prime] (j : ℕ) (hj : j ≠ 0) (hd : ¬ (p - 1) ∣ j) :
    ∑ q ∈ range p, ((q : ℕ) : ZMod p) ^ j = 0 := by
  rw [rsum p (fun x => x ^ j)]
  exact psum p j hj hd

theorem c1 (p : ℕ) (hp : p.Prime) : ∀ q, q < p → (((p - 1).choose q : ℕ) : ZMod p) = (-1) ^ q
  | 0, _ => by simp
  | q + 1, hq => by
    have h : (p - 1 + 1).choose (q + 1) = (p - 1).choose q + (p - 1).choose (q + 1) :=
      Nat.choose_succ_succ (p - 1) q
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    have hz : ((p.choose (q + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) hq)
    rw [h, Nat.cast_add, c1 p hp q (by omega)] at hz
    rw [pow_succ]
    linear_combination hz

theorem c2 (p : ℕ) [hf : Fact p.Prime] (q : ℕ) (hq : q < p) :
    (((p + q).choose q : ℕ) : ZMod p) = 1 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + q) (k := q) (p := p)
  have hp0 := hf.out.pos
  have e1 : (p + q) % p = q := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hq]
  have e2 : q % p = q := Nat.mod_eq_of_lt hq
  have e3 : (p + q) / p = 1 := by
    rw [Nat.add_div_left _ hp0, Nat.div_eq_of_lt hq]
  have e4 : q / p = 0 := Nat.div_eq_of_lt hq
  rw [e1, e2, e3, e4, Nat.choose_self, Nat.choose_zero_right] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h]
  simp

theorem Aone (p : ℕ) [hf : Fact p.Prime] (q : ℕ) (hq : q < p) :
    (((p - 1).choose q : ℕ) : ZMod p) ^ 2 * (((p + q).choose q : ℕ) : ZMod p) = 1 := by
  rw [c1 p hf.out q hq, c2 p q hq, ← pow_mul, mul_comm q 2, pow_mul]
  simp

/- z = 0 mod p lifts to z = p c. -/
theorem lift1 (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (z : ZMod (p ^ n))
    (hz : ZMod.castHom (dvd_pow_self p hn) (ZMod p) z = 0) :
    ∃ c : ZMod (p ^ n), z = (p : ZMod (p ^ n)) * c := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hm]
  push_cast; ring

/- z = 0 mod p^k lifts to z = p^k c. -/
theorem liftk (p k n : ℕ) (hp : p.Prime) (hkn : k ≤ n) (z : ZMod (p ^ n))
    (hz : ZMod.castHom (pow_dvd_pow p hkn) (ZMod (p ^ k)) z = 0) :
    ∃ c : ZMod (p ^ n), z = (p : ZMod (p ^ n)) ^ k * c := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hm]
  push_cast; ring

/- the exact expansion of 1/(a+t)^2 when a^5 = 0. -/
theorem expand {R : Type*} [CommRing R] (P Q t y ι : R) (hP : P ^ 5 = 0)
    (hy : (P * Q + t) * y = 1) (hι : t * ι = 1) :
    y ^ 2 = ι ^ 2 + (-2 * (P * Q)) * ι ^ 3 + (3 * (P * Q) ^ 2) * ι ^ 4 +
      (-4 * (P * Q) ^ 3) * ι ^ 5 + (5 * (P * Q) ^ 4) * ι ^ 6 := by
  set u := P * Q * ι with hu
  set poly := 1 - 2 * u + 3 * u ^ 2 - 4 * u ^ 3 + 5 * u ^ 4 with hpoly
  linear_combination (-y ^ 2 * (2 * u + t * ι + 1) * poly) * hι +
    (ι ^ 2 * poly * (y * (P * Q + t) + 1)) * hy + (-y ^ 2 * Q ^ 5 * ι ^ 5 * (6 + 5 * u)) * hP

/- reflection t -> p - t for cubes of inverses mod p^2. -/
theorem refl3 {R : Type*} [CommRing R] (p : R) (T U s v : R) (hp2 : p ^ 2 = 0)
    (ha : T * s = 1) (hb : U * v = 1) (hxy : T + U = p) :
    v ^ 3 = -s ^ 3 - 3 * p * s ^ 4 := by
  have hw : U * (-s - p * s ^ 2) = 1 := by
    linear_combination (-s - p * s ^ 2) * hxy + (1 + p * s) * ha - s ^ 2 * hp2
  have hvw : v = -s - p * s ^ 2 := by
    linear_combination (-v) * hw + (-s - p * s ^ 2) * hb
  rw [hvw]
  linear_combination (-3 * s ^ 5 - p * s ^ 6) * hp2

theorem pair3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 +
      3 * (p : ZMod (p ^ 2)) * ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 4 = 0 := by
  have hι : ∀ i, ¬ p ∣ i → ((i : ℕ) : ZMod (p ^ 2)) * ((i : ZMod (p ^ 2)))⁻¹ = 1 := fun i hi =>
    ZMod.coe_mul_inv_eq_one i (Nat.Coprime.pow_right 2
      ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hi)))
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hr := sum_range_reflect (fun w => (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3) (p - 1)
  have hs : ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 =
      ∑ w ∈ range (p - 1), (-(((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 -
        3 * (p : ZMod (p ^ 2)) * (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 4) := by
    rw [← hr]
    refine sum_congr rfl (fun w hw => ?_)
    rw [mem_range] at hw
    have ha := hι (w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    have hb := hι (p - 1 - 1 - w + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    have hxy : ((w + 1 : ℕ) : ZMod (p ^ 2)) + ((p - 1 - 1 - w + 1 : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, show (w + 1) + (p - 1 - 1 - w + 1) = p by omega]
    exact refl3 _ _ _ _ _ hp2 ha hb hxy
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hs
  linear_combination hs

theorem cop (p : ℕ) (hp : p.Prime) (j : ℤ) (hj0 : 0 < j) (hj : j < p) :
    IsCoprime (p : ℤ) ((p : ℤ) - j) := by
  rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)]
  intro h
  have h2 : (p : ℤ) ∣ j := by
    have := dvd_sub (dvd_refl (p : ℤ)) h
    rwa [sub_sub_cancel] at this
  exact absurd (Int.le_of_dvd hj0 h2) (by omega)

/- the level-p moments: p^4 | Q0, p^2 | Q1, p^3 | Q1 + Q2 (in ℤ). -/
theorem momZ (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ^ 4 ∣ ∑ k ∈ range p, (k : ℤ) ^ 0 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) ∧
    (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ 1 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) ∧
    (p : ℤ) ^ 3 ∣ (∑ k ∈ range p, (k : ℤ) ^ 1 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) +
      ∑ k ∈ range p, (k : ℤ) ^ 2 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ)) := by
  have hm : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hmz : ((p - 1 : ℕ) : ℤ) + 1 = p := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hm
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have i0 := OMA.A357506Steps.CosterSAQ.idQ0 (p - 1)
  have i1 := OMA.A357506Steps.CosterSAQ.idQ1 (p - 1)
  have i2 := OMA.A357506Steps.CosterSAQ.idQ2 (p - 1)
  rw [hmz] at i0 i1 i2
  simp only [hm] at i0 i1 i2
  have vB := OMA.A357506Steps.CosterMod3a.valB p hp h5 1
  have vP := OMA.A357506Steps.CosterMod3a.valP p hp h5 1
  simp only [pow_one] at vB vP
  obtain ⟨b, hb⟩ : (p : ℤ) ^ 3 ∣ ((OMA.S_oeis_a357506.aperyB p : ℕ) : ℤ) - 3 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((OMA.S_oeis_a357506.aperyB p : ℕ) : ℤ) - 3) (p ^ 3)).1
      (by push_cast; rw [vB]; ring)
    exact_mod_cast this
  obtain ⟨c, hc⟩ : (p : ℤ) ^ 3 ∣
      ((∑ k ∈ range (p + 1), p.choose k ^ 2 * (p + k - 1).choose k : ℕ) : ℤ) - 2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((∑ k ∈ range (p + 1), p.choose k ^ 2 * (p + k - 1).choose k : ℕ) : ℤ) - 2) (p ^ 3)).1
      (by rw [Int.cast_sub, Int.cast_natCast, vP]; norm_num)
    exact_mod_cast this
  have c1' := cop p hp 1 (by norm_num) (by omega)
  have c2' := cop p hp 2 (by norm_num) (by omega)
  have c3' := cop p hp 3 (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hd : (p : ℤ) ^ 4 ∣ ((p : ℤ) - 1) *
        ∑ k ∈ range p, (k : ℤ) ^ 0 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) :=
      ⟨2 * b - 3 * c, by linear_combination i0 + 2 * (p : ℤ) * hb - 3 * (p : ℤ) * hc⟩
    exact (c1'.pow_left).dvd_of_dvd_mul_left hd
  · have hd : (p : ℤ) ^ 2 ∣ (((p : ℤ) - 1) * ((p : ℤ) - 2)) *
        ∑ k ∈ range p, (k : ℤ) ^ 1 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) :=
      ⟨-1 + p - 3 * p ^ 2 * c + 2 * p ^ 2 * b + p ^ 3 * c - p ^ 3 * b + 5 * p ^ 4 * c - 3 * p ^ 4 * b,
        by linear_combination i1 + (p : ℤ) * (2 - p - 3 * p ^ 2) * hb +
          (p : ℤ) * (-3 + p + 5 * p ^ 2) * hc⟩
    exact ((c1'.mul_right c2').pow_left).dvd_of_dvd_mul_left hd
  · have hd : (p : ℤ) ^ 3 ∣ (((p : ℤ) - 1) * ((p : ℤ) - 2) * ((p : ℤ) - 3)) *
        (∑ k ∈ range p, (k : ℤ) ^ 1 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ) +
        ∑ k ∈ range p, (k : ℤ) ^ 2 * (((p - 1).choose k ^ 2 * (p + k).choose k : ℕ) : ℤ)) :=
      ⟨1 + 6 * p * c - 4 * p * b - p ^ 2 - 6 * p ^ 2 * c + 4 * p ^ 2 * b - p ^ 3 * c + p ^ 3 * b +
          3 * p ^ 4 * c - 2 * p ^ 4 * b - 8 * p ^ 5 * c + 5 * p ^ 5 * b,
        by linear_combination ((p : ℤ) - 3) * i1 + ((p : ℤ) - 1) * i2 +
          (((p : ℤ) - 3) * p * (2 - p - 3 * p ^ 2) + ((p : ℤ) - 1) * p * (-(2 + p - 6 * p ^ 2 - 5 * p ^ 3))) * hb +
          (((p : ℤ) - 3) * p * (-3 + p + 5 * p ^ 2) + ((p : ℤ) - 1) * p * (-(-3 - 3 * p + 10 * p ^ 2 + 8 * p ^ 3))) * hc⟩
    exact (((c1'.mul_right c2').mul_right c3').pow_left).dvd_of_dvd_mul_left hd

theorem not_dvd_tq (p q u : ℕ) (hu : u < p - 1) : ¬ p ∣ p * q + u + 1 := by
  intro h
  rw [add_assoc] at h
  have := (Nat.dvd_add_right (dvd_mul_right p q)).1 h
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

theorem core (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ q ∈ range p, ∑ u ∈ range (p - 1),
      (((p - 1).choose q : ℕ) : ZMod (p ^ (2 + 3))) ^ 2 * (((p + q).choose q : ℕ) : ZMod (p ^ (2 + 3))) *
        ((((p * q + u + 1 : ℕ) : ZMod (p ^ (2 + 3))))⁻¹) ^ 2 = 0 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hp5 : (p : ZMod (p ^ (2 + 3))) ^ 5 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ (2 + 3))
  have hinv : ∀ i, ¬ p ∣ i → ((i : ℕ) : ZMod (p ^ (2 + 3))) * ((i : ZMod (p ^ (2 + 3))))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (Nat.Coprime.pow_right _
      ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hi)))
  have hcop : ∀ w, w < p - 1 → Nat.Coprime (w + 1) (p ^ (2 + 3)) := fun w hw =>
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))))
  -- the per-term expansion
  have key : ∀ q u, u < p - 1 → ((((p * q + u + 1 : ℕ) : ZMod (p ^ (2 + 3))))⁻¹) ^ 2 =
      (((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ 2 +
      (-2 * ((p : ZMod (p ^ (2 + 3))) * (q : ZMod (p ^ (2 + 3))))) * (((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ 3 +
      (3 * ((p : ZMod (p ^ (2 + 3))) * (q : ZMod (p ^ (2 + 3)))) ^ 2) * (((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ 4 +
      (-4 * ((p : ZMod (p ^ (2 + 3))) * (q : ZMod (p ^ (2 + 3)))) ^ 3) * (((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ 5 +
      (5 * ((p : ZMod (p ^ (2 + 3))) * (q : ZMod (p ^ (2 + 3)))) ^ 4) * (((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ 6 := by
    intro q u hu
    have e : ((p * q + u + 1 : ℕ) : ZMod (p ^ (2 + 3))) =
        (p : ZMod (p ^ (2 + 3))) * (q : ZMod (p ^ (2 + 3))) + ((u + 1 : ℕ) : ZMod (p ^ (2 + 3))) := by
      push_cast; ring
    refine expand (p : ZMod (p ^ (2 + 3))) (q : ZMod (p ^ (2 + 3))) ((u + 1 : ℕ) : ZMod (p ^ (2 + 3)))
      _ _ hp5 ?_ ?_
    · rw [← e]; exact hinv (p * q + u + 1) (not_dvd_tq p q u hu)
    · exact hinv (u + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  set S : ℕ → ZMod (p ^ (2 + 3)) := fun j =>
    ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod (p ^ (2 + 3)))⁻¹) ^ j with hS
  set Q : ℕ → ZMod (p ^ (2 + 3)) := fun m => ∑ q ∈ range p, ((q : ℕ) : ZMod (p ^ (2 + 3))) ^ m *
    ((((p - 1).choose q : ℕ) : ZMod (p ^ (2 + 3))) ^ 2 * (((p + q).choose q : ℕ) : ZMod (p ^ (2 + 3))))
    with hQ
  have hstep : ∑ q ∈ range p, ∑ u ∈ range (p - 1),
      (((p - 1).choose q : ℕ) : ZMod (p ^ (2 + 3))) ^ 2 * (((p + q).choose q : ℕ) : ZMod (p ^ (2 + 3))) *
        ((((p * q + u + 1 : ℕ) : ZMod (p ^ (2 + 3))))⁻¹) ^ 2 =
      Q 0 * S 2 + Q 1 * (-2 * (p : ZMod (p ^ (2 + 3))) * S 3) +
        Q 2 * (3 * (p : ZMod (p ^ (2 + 3))) ^ 2 * S 4) + Q 3 * (-4 * (p : ZMod (p ^ (2 + 3))) ^ 3 * S 5) +
        Q 4 * (5 * (p : ZMod (p ^ (2 + 3))) ^ 4 * S 6) := by
    simp only [hQ, hS, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl (fun q _ => ?_)
    rw [← mul_sum, sum_congr rfl (fun u hu => key q u (mem_range.1 hu))]
    simp only [sum_add_distrib, ← mul_sum]
    ring
  rw [hstep]
  -- moments of A
  obtain ⟨hz0, hz1, hz12⟩ := momZ p hp h5
  obtain ⟨a, ha⟩ := hz0
  obtain ⟨c, hc⟩ := hz1
  obtain ⟨e, he⟩ := hz12
  have hQ0 : Q 0 = (p : ZMod (p ^ (2 + 3))) ^ 4 * (a : ZMod (p ^ (2 + 3))) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ (2 + 3))) ha
    push_cast at this
    simpa only [hQ] using this
  have hQ1 : Q 1 = (p : ZMod (p ^ (2 + 3))) ^ 2 * (c : ZMod (p ^ (2 + 3))) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ (2 + 3))) hc
    push_cast at this
    simpa only [hQ] using this
  have hQ12 : Q 1 + Q 2 = (p : ZMod (p ^ (2 + 3))) ^ 3 * (e : ZMod (p ^ (2 + 3))) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ (2 + 3))) he
    push_cast at this
    simpa only [hQ] using this
  -- reductions mod p and mod p^2
  have hd1 : p ∣ p ^ (2 + 3) := dvd_pow_self p (by norm_num)
  have hd2 : p ^ 2 ∣ p ^ (2 + 3) := pow_dvd_pow p (by norm_num)
  have mapS : ∀ j, ZMod.castHom hd1 (ZMod p) (S j) =
      ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod p)⁻¹) ^ j := by
    intro j
    simp only [hS, map_sum, map_pow]
    refine sum_congr rfl (fun w hw => ?_)
    rw [OMA.A357506Steps.CosterSPA.cast_inv hd1 (w + 1) (hcop w (mem_range.1 hw))]
  have mapS2 : ∀ j, ZMod.castHom hd2 (ZMod (p ^ 2)) (S j) =
      ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ j := by
    intro j
    simp only [hS, map_sum, map_pow]
    refine sum_congr rfl (fun w hw => ?_)
    rw [OMA.A357506Steps.CosterSPA.cast_inv hd2 (w + 1) (hcop w (mem_range.1 hw))]
  have mapQ : ∀ m, ZMod.castHom hd1 (ZMod p) (Q m) = ∑ q ∈ range p, ((q : ℕ) : ZMod p) ^ m := by
    intro m
    simp only [hQ, map_sum, map_mul, map_pow, map_natCast]
    refine sum_congr rfl (fun q hq => ?_)
    rw [Aone p q (mem_range.1 hq), mul_one]
  have nd : ∀ j, 0 < j → j < p - 1 → ¬ (p - 1) ∣ j := fun j hj0 hj h =>
    absurd (Nat.le_of_dvd hj0 h) (by omega)
  have nd5 : ¬ (p - 1) ∣ 5 := by
    intro h
    have h6 : p ≤ 6 := by have := Nat.le_of_dvd (by norm_num) h; omega
    interval_cases p
    · norm_num at h
    · norm_num at hp
  obtain ⟨b, hb⟩ := lift1 p (2 + 3) hp (by norm_num) (S 2)
    (by rw [mapS]; exact ipsum p 2 (by norm_num) (nd 2 (by norm_num) (by omega)))
  obtain ⟨g, hg⟩ := lift1 p (2 + 3) hp (by norm_num) (S 5)
    (by rw [mapS]; exact ipsum p 5 (by norm_num) nd5)
  obtain ⟨f, hf3⟩ := lift1 p (2 + 3) hp (by norm_num) (Q 3)
    (by rw [mapQ]; exact npsum p 3 (by norm_num) (nd 3 (by norm_num) (by omega)))
  obtain ⟨d, hdd⟩ := liftk p 2 (2 + 3) hp (by norm_num)
    (2 * S 3 + 3 * (p : ZMod (p ^ (2 + 3))) * S 4)
    (by
      rw [map_add, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, map_natCast, mapS2, mapS2]
      exact pair3 p hp h5)
  by_cases hp5' : p = 5
  · have h5c : (5 : ZMod (p ^ (2 + 3))) = (p : ZMod (p ^ (2 + 3))) := by
      subst hp5'; norm_num
    linear_combination S 2 * hQ0 + (p : ZMod (p ^ (2 + 3))) ^ 4 * (a : ZMod (p ^ (2 + 3))) * hb +
      (-(p : ZMod (p ^ (2 + 3))) * Q 1) * hdd + (-(p : ZMod (p ^ (2 + 3))) ^ 3 * d) * hQ1 +
      3 * (p : ZMod (p ^ (2 + 3))) ^ 2 * S 4 * hQ12 + (-4 * (p : ZMod (p ^ (2 + 3))) ^ 3 * S 5) * hf3 +
      (-4 * (p : ZMod (p ^ (2 + 3))) ^ 4 * f) * hg +
      (p : ZMod (p ^ (2 + 3))) ^ 4 * Q 4 * S 6 * h5c +
      ((a : ZMod (p ^ (2 + 3))) * b - c * d + 3 * S 4 * e - 4 * f * g + Q 4 * S 6) * hp5
  · obtain ⟨h, hh⟩ := lift1 p (2 + 3) hp (by norm_num) (Q 4)
      (by rw [mapQ]; exact npsum p 4 (by norm_num) (nd 4 (by norm_num) (by omega)))
    linear_combination S 2 * hQ0 + (p : ZMod (p ^ (2 + 3))) ^ 4 * (a : ZMod (p ^ (2 + 3))) * hb +
      (-(p : ZMod (p ^ (2 + 3))) * Q 1) * hdd + (-(p : ZMod (p ^ (2 + 3))) ^ 3 * d) * hQ1 +
      3 * (p : ZMod (p ^ (2 + 3))) ^ 2 * S 4 * hQ12 + (-4 * (p : ZMod (p ^ (2 + 3))) ^ 3 * S 5) * hf3 +
      (-4 * (p : ZMod (p ^ (2 + 3))) ^ 4 * f) * hg +
      5 * (p : ZMod (p ^ (2 + 3))) ^ 4 * S 6 * hh +
      ((a : ZMod (p ^ (2 + 3))) * b - c * d + 3 * S 4 * e - 4 * f * g + 5 * S 6 * h) * hp5

/- Step H1 of the SA reduction, at r = 2, for every prime p at least 5. -/
theorem H1_r2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ (Finset.range (p ^ 2)).filter (fun k => ¬ p ∣ k),
      (((p ^ (2 - 1) - 1).choose (k / p) ^ 2 * (p ^ (2 - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (2 + 3))) * ((k : ZMod (p ^ (2 + 3)))⁻¹) ^ 2 = 0 := by
  have hp0 := hp.pos
  rw [show p ^ (2 - 1) = p by norm_num, show p ^ 2 = p * p by ring,
    OMA.A357506Steps.CosterSPA.reindex p hp0 (fun k => (((p - 1).choose (k / p) ^ 2 *
      (p + k / p).choose (k / p) : ℕ) : ZMod (p ^ (2 + 3))) * ((k : ZMod (p ^ (2 + 3)))⁻¹) ^ 2) p,
    ← core p hp h5]
  refine sum_congr rfl (fun q hq => sum_congr rfl (fun u hu => ?_))
  rw [mem_range] at hq hu
  have hd : (p * q + u + 1) / p = q := by
    rw [add_assoc, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hd, Nat.cast_mul, Nat.cast_pow]

/- H1 of the SA reduction now only needs r at least 3. -/
theorem H1_of_r3 (h : ∀ p r : ℕ, p.Prime → 5 ≤ p → 3 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (r + 3))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0) :
    ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (r + 3))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0 := by
  intro p r hp h5 hr
  rcases Nat.eq_or_lt_of_le hr with rfl | h3
  · exact H1_r2 p hp h5
  · exact h p r hp h5 h3

end OMA.A357506Steps.CosterSA2H1r2

/-!
Step H1 of the SA reduction for r at least 3 (all primes p at least 5).

With s = r - 1, n = p^s and a(k) = C(n-1,k)^2 C(n+k,k), the moments Q_j = sum_{k<n} k^j a(k) satisfy a
recurrence from the telescoping (k+1)^3 a(k+1) = (n-1-k)^2 (n+k+1) a(k): for every d,
sum_{i<=d} C(d,i) (Q_{i+3} + (2-x) Q_{i+2} + c1 Q_{i+1} + c0 Q_i) = Q_{d+3}, x = n - 1.
So D_m Q_m is a combination of D_m Q_j (j < m) with D_m = prod_{i<=m} (x - i) = (m+1)! C(x, m+1).
Base: p^(s+3) | Q0 and p^(s+2) | Q1 (identities idQ0, idQ1 with B(p^s) = 3, P(p^s) = 2 mod p^3).
Hence p^(s+2) | (m+1)! Q_m, and Legendre ((p-1) v_p((m+1)!) <= m) gives p^(s+4) | p^m Q_m for m >= 2.
The H1 sum is sum_{i,j < s+4} (-p)^(i+j) Q_{i+j} S_{i+j+2} (S_j = sum of t^-j over 0 < t < p) mod p^(s+4).
-/

namespace OMA.A357506Steps.CosterSA3

open Finset

theorem term_rec (m k : ℕ) :
    ((k : ℤ) + 1) ^ 3 * ((m.choose (k + 1) ^ 2 * (m + 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) =
      ((m : ℤ) - k) ^ 2 * ((m : ℤ) + k + 2) * ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge m k with hlt | hle
  · have e1 : m.choose k = 0 := Nat.choose_eq_zero_of_lt hlt
    have e2 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [e1, e2]
  · have r1 := Nat.choose_succ_right_eq m k
    have r2 := Nat.add_one_mul_choose_eq (m + 1 + k) k
    rw [show m + 1 + k + 1 = m + 1 + (k + 1) by omega] at r2
    have z1 : ((m.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((m.choose k : ℕ) : ℤ) * ((m : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) r1
      push_cast [Nat.cast_sub hle] at this
      linear_combination this
    have z2 : (((m + 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        ((m : ℤ) + k + 2) * (((m + 1 + k).choose k : ℕ) : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) r2
      push_cast at this
      linear_combination -this
    push_cast
    linear_combination (((m.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1)) ^ 2 * z2 +
      (((m : ℤ) + k + 2) * (((m + 1 + k).choose k : ℕ) : ℤ)) *
        (((m.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) + ((m.choose k : ℕ) : ℤ) * ((m : ℤ) - k)) * z1

/- the moment recurrence, for any sequence with the Apery-type ratio that vanishes at m + 1. -/
theorem rel (m d : ℕ) (a : ℕ → ℤ)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 1) ^ 3 * a (k + 1) = ((m : ℤ) - k) ^ 2 * ((m : ℤ) + k + 2) * a k)
    (hend : a (m + 1) = 0) :
    ∑ i ∈ range (d + 1), (d.choose i : ℤ) *
      (∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 3) * a k +
        (2 - (m : ℤ)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 2) * a k +
        (-(m : ℤ) ^ 2 - 4 * m) * ∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 1) * a k +
        ((m : ℤ) ^ 2 * (m + 2)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ i * a k) =
      ∑ k ∈ range (m + 1), (k : ℤ) ^ (d + 3) * a k := by
  have tel := Finset.sum_range_sub (fun k : ℕ => (k : ℤ) ^ (d + 3) * a k) (m + 1)
  simp only [hend, mul_zero, Nat.cast_zero, zero_pow (show d + 3 ≠ 0 by omega), zero_mul,
    sub_zero] at tel
  have hstep : ∀ k ∈ range (m + 1), (((k + 1 : ℕ) : ℤ) ^ (d + 3) * a (k + 1) - (k : ℤ) ^ (d + 3) * a k) =
      (∑ i ∈ range (d + 1), (d.choose i : ℤ) * ((k : ℤ) ^ (i + 3) + (2 - (m : ℤ)) * (k : ℤ) ^ (i + 2) +
        (-(m : ℤ) ^ 2 - 4 * m) * (k : ℤ) ^ (i + 1) + ((m : ℤ) ^ 2 * (m + 2)) * (k : ℤ) ^ i)) * a k -
        (k : ℤ) ^ (d + 3) * a k := by
    intro k _
    have hb : ∑ i ∈ range (d + 1), (d.choose i : ℤ) * ((k : ℤ) ^ (i + 3) + (2 - (m : ℤ)) * (k : ℤ) ^ (i + 2) +
        (-(m : ℤ) ^ 2 - 4 * m) * (k : ℤ) ^ (i + 1) + ((m : ℤ) ^ 2 * (m + 2)) * (k : ℤ) ^ i) =
        ((k : ℤ) + 1) ^ d * (((m : ℤ) - k) ^ 2 * ((m : ℤ) + k + 2)) := by
      rw [add_pow, sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      ring
    rw [hb]
    push_cast
    linear_combination ((k : ℤ) + 1) ^ d * hrec k
  rw [sum_congr rfl hstep, sum_sub_distrib] at tel
  have hsw : ∑ k ∈ range (m + 1), (∑ i ∈ range (d + 1), (d.choose i : ℤ) * ((k : ℤ) ^ (i + 3) +
      (2 - (m : ℤ)) * (k : ℤ) ^ (i + 2) + (-(m : ℤ) ^ 2 - 4 * m) * (k : ℤ) ^ (i + 1) +
      ((m : ℤ) ^ 2 * (m + 2)) * (k : ℤ) ^ i)) * a k =
      ∑ i ∈ range (d + 1), (d.choose i : ℤ) *
      (∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 3) * a k +
        (2 - (m : ℤ)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 2) * a k +
        (-(m : ℤ) ^ 2 - 4 * m) * ∑ k ∈ range (m + 1), (k : ℤ) ^ (i + 1) * a k +
        ((m : ℤ) ^ 2 * (m + 2)) * ∑ k ∈ range (m + 1), (k : ℤ) ^ i * a k) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    ring
  rw [hsw] at tel
  linear_combination tel

/- the moment induction: D_m Q_j is divisible for every j <= m (m = d + 1), D_m = prod_{i<=m} (x - i). -/
theorem induct (P x c1 c0 : ℤ) (Q : ℕ → ℤ)
    (hrel : ∀ d : ℕ, ∑ i ∈ range (d + 1), (d.choose i : ℤ) *
      (Q (i + 3) + (2 - x) * Q (i + 2) + c1 * Q (i + 1) + c0 * Q i) = Q (d + 3))
    (h0 : P ∣ (x * (x - 1)) * Q 0) (h1 : P ∣ (x * (x - 1)) * Q 1) :
    ∀ d : ℕ, ∀ j ≤ d + 1, P ∣ (∏ i ∈ range (d + 2), (x - (i : ℤ))) * Q j
  | 0 => by
    intro j hj
    have e : ∏ i ∈ range (0 + 2), (x - (i : ℤ)) = x * (x - 1) := by
      simp [prod_range_succ]
    rw [e]
    interval_cases j
    · exact h0
    · exact h1
  | d + 1 => by
    intro j hj
    have ih := induct P x c1 c0 Q hrel h0 h1 d
    rw [show d + 1 + 2 = (d + 2) + 1 from rfl, prod_range_succ]
    set D := ∏ i ∈ range (d + 2), (x - (i : ℤ)) with hD
    rcases Nat.lt_or_ge j (d + 2) with hj' | hj'
    · have := ih j (by omega)
      rw [mul_comm D, mul_assoc]
      exact Dvd.dvd.mul_left this _
    · obtain rfl : j = d + 2 := by omega
      have r := hrel d
      rw [sum_range_succ, Nat.choose_self] at r
      rcases d with _ | e
      · simp only [range_zero, sum_empty, Nat.cast_one, one_mul, zero_add] at r
        have hg : P ∣ c1 * (D * Q 1) + c0 * (D * Q 0) :=
          dvd_add (Dvd.dvd.mul_left (ih 1 (by omega)) _) (Dvd.dvd.mul_left (ih 0 (by omega)) _)
        convert hg using 1
        push_cast
        linear_combination (-D) * r
      · rw [sum_range_succ, Nat.choose_succ_self_right] at r
        have hs : P ∣ D * ∑ i ∈ range e, ((e + 1).choose i : ℤ) *
            (Q (i + 3) + (2 - x) * Q (i + 2) + c1 * Q (i + 1) + c0 * Q i) := by
          rw [mul_sum]
          refine dvd_sum (fun i hi => ?_)
          rw [mem_range] at hi
          have e3 := ih (i + 3) (by omega)
          have e2 := ih (i + 2) (by omega)
          have e1 := ih (i + 1) (by omega)
          have e0 := ih i (by omega)
          have : D * (((e + 1).choose i : ℤ) * (Q (i + 3) + (2 - x) * Q (i + 2) + c1 * Q (i + 1) + c0 * Q i)) =
              ((e + 1).choose i : ℤ) * (D * Q (i + 3) + (2 - x) * (D * Q (i + 2)) + c1 * (D * Q (i + 1)) +
                c0 * (D * Q i)) := by ring
          rw [this]
          exact Dvd.dvd.mul_left (dvd_add (dvd_add (dvd_add e3 (Dvd.dvd.mul_left e2 _))
            (Dvd.dvd.mul_left e1 _)) (Dvd.dvd.mul_left e0 _)) _
        have hg : P ∣ D * ∑ i ∈ range e, ((e + 1).choose i : ℤ) *
              (Q (i + 3) + (2 - x) * Q (i + 2) + c1 * Q (i + 1) + c0 * Q i) +
            ((e : ℤ) + 1) * ((2 - x) * (D * Q (e + 2)) + c1 * (D * Q (e + 1)) + c0 * (D * Q e)) +
            c1 * (D * Q (e + 2)) + c0 * (D * Q (e + 1)) := by
          have f2 := ih (e + 2) (by omega)
          have f1 := ih (e + 1) (by omega)
          have f0 := ih e (by omega)
          exact dvd_add (dvd_add (dvd_add hs (Dvd.dvd.mul_left (dvd_add (dvd_add
            (Dvd.dvd.mul_left f2 _) (Dvd.dvd.mul_left f1 _)) (Dvd.dvd.mul_left f0 _)) _))
            (Dvd.dvd.mul_left f2 _)) (Dvd.dvd.mul_left f1 _)
        convert hg using 1
        simp only [show e + 1 + 3 = e + 4 from rfl, show e + 1 + 2 = e + 3 from rfl,
          show e + 1 + 1 = e + 2 from rfl] at r ⊢
        push_cast at r ⊢
        linear_combination (-D) * r

theorem c1g (p s : ℕ) (hp : p.Prime) : ∀ q, q < p ^ s →
    (((p ^ s - 1).choose q : ℕ) : ZMod p) = (-1) ^ q
  | 0, _ => by simp
  | q + 1, hq => by
    have h : (p ^ s - 1 + 1).choose (q + 1) = (p ^ s - 1).choose q + (p ^ s - 1).choose (q + 1) :=
      Nat.choose_succ_succ (p ^ s - 1) q
    rw [Nat.sub_add_cancel (Nat.one_le_pow s p hp.pos)] at h
    have hz : (((p ^ s).choose (q + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.Prime.dvd_choose_pow hp (by omega) (by omega))
    rw [h, Nat.cast_add, c1g p s hp q (by omega)] at hz
    rw [pow_succ]
    linear_combination hz

theorem choose_unit (p s q : ℕ) (hp : p.Prime) (hq : q < p ^ s) :
    IsCoprime (p : ℤ) (((p ^ s - 1).choose q : ℕ) : ℤ) := by
  have := Fact.mk hp
  rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)]
  intro h
  have h' : p ∣ (p ^ s - 1).choose q := by exact_mod_cast h
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h'
  rw [c1g p s hp q hq] at hz
  exact pow_ne_zero q (neg_ne_zero.2 one_ne_zero) hz

theorem prod_desc (x : ℕ) : ∀ k, k ≤ x → ∏ i ∈ range k, ((x : ℤ) - i) = (x.descFactorial k : ℤ)
  | 0, _ => by simp
  | k + 1, h => by
    rw [prod_range_succ, prod_desc x k (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega)]
    ring

theorem five_pow (p s : ℕ) (h5 : 5 ≤ p) (hs : 2 ≤ s) : s + 5 ≤ p ^ s := by
  have h2 : s + 5 ≤ 5 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have h1 : 5 ^ s ≤ p ^ s := Nat.pow_le_pow_left h5 s
  omega

/- from p^(s+2) | D_m X to p^(s+4) | p^m X, for m >= 2 (Legendre). -/
theorem big (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 2 ≤ s) (hm : 2 ≤ m) (X : ℤ)
    (x0 : ℕ) (hx : p ^ s = x0 + 1)
    (hD : (p : ℤ) ^ (s + 2) ∣ (∏ i ∈ range (m + 1), ((x0 : ℤ) - i)) * X) :
    (p : ℤ) ^ (s + 4) ∣ (p : ℤ) ^ m * X := by
  obtain rfl : x0 = p ^ s - 1 := by omega
  have := Fact.mk hp
  rcases Nat.lt_or_ge m (s + 4) with hlt | hge
  swap
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ hge) _
  have hb := five_pow p s h5 hs
  rw [prod_desc _ _ (by omega), Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hD
  have hc := (choose_unit p s (m + 1) hp (by omega)).pow_left (m := s + 2)
  have hD' : (p : ℤ) ^ (s + 2) ∣ ((m + 1).factorial : ℤ) * X := by
    rw [mul_comm ((m + 1).factorial : ℤ), mul_assoc] at hD
    exact hc.dvd_of_dvd_mul_left hD
  set v := padicValNat p (m + 1).factorial with hv
  have hle : (p - 1) * v < m + 1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hv2 : v + 2 ≤ m := by
    have : 4 * v ≤ (p - 1) * v := Nat.mul_le_mul_right v (by omega)
    omega
  obtain ⟨w, hw⟩ : p ^ v ∣ (m + 1).factorial := pow_padicValNat_dvd
  have hnw : ¬ p ∣ w := by
    intro h
    have := pow_succ_padicValNat_not_dvd (p := p) (n := (m + 1).factorial) (Nat.factorial_ne_zero _)
    apply this
    rw [← hv, hw, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have hwc : IsCoprime ((p : ℤ) ^ (s + 2)) (w : ℤ) := by
    apply IsCoprime.pow_left
    rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)]
    exact_mod_cast hnw
  rw [hw, Nat.cast_mul, Nat.cast_pow, mul_comm ((p : ℤ) ^ v), mul_assoc] at hD'
  obtain ⟨z, hz⟩ := hwc.dvd_of_dvd_mul_left hD'
  obtain ⟨e, he⟩ : ∃ e, m = v + 2 + e := ⟨m - (v + 2), by omega⟩
  refine ⟨(p : ℤ) ^ e * z, ?_⟩
  rw [he, show (p : ℤ) ^ (v + 2 + e) * X = (p : ℤ) ^ 2 * (p : ℤ) ^ e * ((p : ℤ) ^ v * X) by ring, hz]
  ring

/- the three moment facts at n = p^s, s >= 2 (in ℤ). -/
theorem moments (p s m0 : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 2 ≤ s) (hm0 : p ^ s = m0 + 1) :
    (p : ℤ) ^ (s + 3) ∣
      ∑ k ∈ range (m0 + 1), (k : ℤ) ^ 0 * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) ∧
    (p : ℤ) ^ (s + 2) ∣
      ∑ k ∈ range (m0 + 1), (k : ℤ) ^ 1 * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) ∧
    ∀ j, 2 ≤ j → (p : ℤ) ^ (s + 4) ∣ (p : ℤ) ^ j *
      ∑ k ∈ range (m0 + 1), (k : ℤ) ^ j * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) := by
  have i0 := OMA.A357506Steps.CosterSAQ.idQ0 m0
  have i1 := OMA.A357506Steps.CosterSAQ.idQ1 m0
  have vB := OMA.A357506Steps.CosterMod3a.valB p hp h5 s
  have vP := OMA.A357506Steps.CosterMod3a.valP p hp h5 s
  rw [hm0] at vB vP
  obtain ⟨b, hb⟩ : (p : ℤ) ^ 3 ∣ ((OMA.S_oeis_a357506.aperyB (m0 + 1) : ℕ) : ℤ) - 3 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((OMA.S_oeis_a357506.aperyB (m0 + 1) : ℕ) : ℤ) - 3) (p ^ 3)).1
      (by push_cast; rw [vB]; ring)
    exact_mod_cast this
  obtain ⟨c, hc⟩ : (p : ℤ) ^ 3 ∣
      ((∑ k ∈ range (m0 + 1 + 1), (m0 + 1).choose k ^ 2 * (m0 + 1 + k - 1).choose k : ℕ) : ℤ) - 2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((∑ k ∈ range (m0 + 1 + 1), (m0 + 1).choose k ^ 2 * (m0 + 1 + k - 1).choose k : ℕ) : ℤ) - 2)
      (p ^ 3)).1 (by rw [Int.cast_sub, Int.cast_natCast, vP]; norm_num)
    exact_mod_cast this
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have hn : ((m0 : ℕ) : ℤ) = (p : ℤ) ^ (t + 2) - 1 := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hm0
    push_cast at this
    linarith
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hcop1 : IsCoprime (p : ℤ) ((m0 : ℕ) : ℤ) := ⟨(p : ℤ) ^ (t + 1), -1, by rw [hn]; ring⟩
  have hcop2 : IsCoprime (p : ℤ) (((m0 : ℕ) : ℤ) - 1) := by
    rw [Prime.coprime_iff_not_dvd hpr]
    intro h
    have h2 : (p : ℤ) ∣ 2 := by
      have e : (2 : ℤ) = (p : ℤ) ^ (t + 1) * p - (((m0 : ℕ) : ℤ) - 1) := by rw [hn]; ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left (dvd_refl (p : ℤ)) ((p : ℤ) ^ (t + 1))) h
    have := Int.le_of_dvd (by norm_num) h2
    omega
  have hd0 : (p : ℤ) ^ (t + 2 + 3) ∣ ((m0 : ℕ) : ℤ) *
      ∑ k ∈ range (m0 + 1), (k : ℤ) ^ 0 * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) :=
    ⟨2 * b - 3 * c, by
      rw [hn] at i0 ⊢
      linear_combination i0 + 2 * (p : ℤ) ^ (t + 2) * hb - 3 * (p : ℤ) ^ (t + 2) * hc⟩
  have hQ0 := (hcop1.pow_left (m := t + 2 + 3)).dvd_of_dvd_mul_left hd0
  have hd1 : (p : ℤ) ^ (t + 2 + 2) ∣ (((m0 : ℕ) : ℤ) * (((m0 : ℕ) : ℤ) - 1)) *
      ∑ k ∈ range (m0 + 1), (k : ℤ) ^ 1 * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) :=
    ⟨(p : ℤ) ^ t * ((p : ℤ) ^ (t + 2) - 1) + (p : ℤ) * ((2 - (p : ℤ) ^ (t + 2) - 3 * ((p : ℤ) ^ (t + 2)) ^ 2) * b +
        (-3 + (p : ℤ) ^ (t + 2) + 5 * ((p : ℤ) ^ (t + 2)) ^ 2) * c), by
      rw [hn] at i1 ⊢
      linear_combination i1 + (p : ℤ) ^ (t + 2) * (2 - (p : ℤ) ^ (t + 2) - 3 * ((p : ℤ) ^ (t + 2)) ^ 2) * hb +
        (p : ℤ) ^ (t + 2) * (-3 + (p : ℤ) ^ (t + 2) + 5 * ((p : ℤ) ^ (t + 2)) ^ 2) * hc⟩
  have hQ1 := ((hcop1.mul_right hcop2).pow_left (m := t + 2 + 2)).dvd_of_dvd_mul_left hd1
  refine ⟨hQ0, hQ1, ?_⟩
  have hrel := fun d => rel m0 d (fun k => ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ))
    (fun k => term_rec m0 k) (by simp)
  have hind := induct ((p : ℤ) ^ (t + 2 + 2)) (m0 : ℤ) (-(m0 : ℤ) ^ 2 - 4 * m0) ((m0 : ℤ) ^ 2 * (m0 + 2))
    (fun j => ∑ k ∈ range (m0 + 1), (k : ℤ) ^ j * ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ))
    hrel (Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow _ (by omega)) hQ0) _) hd1
  intro j hj
  have h := hind (j - 1) j (by omega)
  rw [show j - 1 + 2 = j + 1 by omega] at h
  exact big p (t + 2) j hp h5 (by omega) hj _ m0 hm0 h

/- the exact expansion of 1/(P+t)^2 when P^L = 0. -/
theorem expandL {R : Type*} [CommRing R] (L : ℕ) (P t y ι : R) (hP : P ^ L = 0)
    (hy : (P + t) * y = 1) (hι : t * ι = 1) :
    y ^ 2 = ∑ i ∈ range L, ∑ j ∈ range L, (-P) ^ (i + j) * ι ^ (i + j + 2) := by
  set G := ∑ i ∈ range L, (-(P * ι)) ^ i with hG
  have hg : G * (-(P * ι) - 1) = (-(P * ι)) ^ L - 1 := geom_sum_mul _ _
  have hz : (-(P * ι)) ^ L = 0 := by rw [neg_pow, mul_pow, hP]; ring
  rw [hz] at hg
  have hyG : y = ι * G := by
    linear_combination (ι * G) * hy - (y * G) * hι + y * hg
  rw [hyG, show (ι * G) ^ 2 = ι ^ 2 * (G * G) by ring, hG, sum_mul_sum, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  ring

/- the double sum over blocks, regrouped by total power. -/
theorem assemble {R : Type*} [CommRing R] (L Nq Nu : ℕ) (π : R) (hπ : π ^ L = 0)
    (A tt ι : ℕ → R) (y : ℕ → ℕ → R)
    (hy : ∀ q u, u < Nu → (π * q + tt u) * y q u = 1) (hι : ∀ u, u < Nu → tt u * ι u = 1) :
    ∑ q ∈ range Nq, ∑ u ∈ range Nu, A q * y q u ^ 2 =
      ∑ i ∈ range L, ∑ j ∈ range L, (-π) ^ (i + j) * (∑ q ∈ range Nq, (q : R) ^ (i + j) * A q) *
        (∑ u ∈ range Nu, ι u ^ (i + j + 2)) := by
  have h1 : ∀ q u, u < Nu → A q * y q u ^ 2 =
      ∑ i ∈ range L, ∑ j ∈ range L, A q * ((-π) ^ (i + j) * (q : R) ^ (i + j) * ι u ^ (i + j + 2)) := by
    intro q u hu
    rw [expandL L (π * q) (tt u) (y q u) (ι u) (by rw [mul_pow, hπ, zero_mul]) (hy q u hu) (hι u hu),
      mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    ring
  rw [sum_congr rfl (fun q _ => sum_congr rfl (fun u hu => h1 q u (mem_range.1 hu)))]
  have h2 : ∀ i j, (-π) ^ (i + j) * (∑ q ∈ range Nq, (q : R) ^ (i + j) * A q) *
      (∑ u ∈ range Nu, ι u ^ (i + j + 2)) =
      ∑ q ∈ range Nq, ∑ u ∈ range Nu, A q * ((-π) ^ (i + j) * (q : R) ^ (i + j) * ι u ^ (i + j + 2)) := by
    intro i j
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    ring
  simp only [h2]
  conv_lhs => enter [2, q]; rw [sum_comm]
  conv_lhs => enter [2, q, 2, i]; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => enter [2, i]; rw [sum_comm]

theorem core3 (p s m0 : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 2 ≤ s) (hm0 : p ^ s = m0 + 1) :
    ∑ q ∈ range (m0 + 1), ∑ u ∈ range (p - 1),
      ((m0.choose q : ℕ) : ZMod (p ^ (s + 1 + 3))) ^ 2 * (((m0 + 1 + q).choose q : ℕ) : ZMod (p ^ (s + 1 + 3))) *
        ((((p * q + u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹) ^ 2 = 0 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hpN : (p : ZMod (p ^ (s + 1 + 3))) ^ (s + 1 + 3) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hinv : ∀ i, ¬ p ∣ i → ((i : ℕ) : ZMod (p ^ (s + 1 + 3))) * ((i : ZMod (p ^ (s + 1 + 3))))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (Nat.Coprime.pow_right _
      ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hi)))
  have hcop : ∀ w, w < p - 1 → Nat.Coprime (w + 1) (p ^ (s + 1 + 3)) := fun w hw =>
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))))
  have hA := assemble (s + 1 + 3) (m0 + 1) (p - 1) (p : ZMod (p ^ (s + 1 + 3))) hpN
    (fun q => ((m0.choose q : ℕ) : ZMod (p ^ (s + 1 + 3))) ^ 2 *
      (((m0 + 1 + q).choose q : ℕ) : ZMod (p ^ (s + 1 + 3))))
    (fun u => ((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))
    (fun u => (((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹)
    (fun q u => (((p * q + u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹)
    (fun q u hu => by
      have e : ((p * q + u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))) =
          (p : ZMod (p ^ (s + 1 + 3))) * (q : ZMod (p ^ (s + 1 + 3))) + ((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))) := by
        push_cast; ring
      show ((p : ZMod (p ^ (s + 1 + 3))) * (q : ZMod (p ^ (s + 1 + 3))) + ((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3)))) *
        (((p * q + u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹ = 1
      rw [← e]; exact hinv (p * q + u + 1) (OMA.A357506Steps.CosterSA2H1r2.not_dvd_tq p q u hu))
    (fun u hu => hinv (u + 1) (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)))
  refine hA.trans ?_
  obtain ⟨hz0, hz1, hzk⟩ := moments p s m0 hp h5 hs hm0
  have hcast : ∀ j, (((∑ k ∈ range (m0 + 1), (k : ℤ) ^ j *
      ((m0.choose k ^ 2 * (m0 + 1 + k).choose k : ℕ) : ℤ) : ℤ)) : ZMod (p ^ (s + 1 + 3))) =
      ∑ q ∈ range (m0 + 1), (q : ZMod (p ^ (s + 1 + 3))) ^ j *
        (((m0.choose q : ℕ) : ZMod (p ^ (s + 1 + 3))) ^ 2 *
          (((m0 + 1 + q).choose q : ℕ) : ZMod (p ^ (s + 1 + 3)))) := by
    intro j
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  have hd1 : p ∣ p ^ (s + 1 + 3) := dvd_pow_self p (by omega)
  have mapS : ∀ j, ZMod.castHom hd1 (ZMod p) (∑ u ∈ range (p - 1),
      ((((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹) ^ j) =
      ∑ w ∈ range (p - 1), (((w + 1 : ℕ) : ZMod p)⁻¹) ^ j := by
    intro j
    simp only [map_sum, map_pow]
    refine sum_congr rfl (fun w hw => ?_)
    rw [OMA.A357506Steps.CosterSPA.cast_inv hd1 (w + 1) (hcop w (mem_range.1 hw))]
  have nd : ∀ j, 0 < j → j < p - 1 → ¬ (p - 1) ∣ j := fun j hj0 hj h =>
    absurd (Nat.le_of_dvd hj0 h) (by omega)
  have hterm : ∀ k, (-(p : ZMod (p ^ (s + 1 + 3)))) ^ k *
      (∑ q ∈ range (m0 + 1), (q : ZMod (p ^ (s + 1 + 3))) ^ k *
        (((m0.choose q : ℕ) : ZMod (p ^ (s + 1 + 3))) ^ 2 *
          (((m0 + 1 + q).choose q : ℕ) : ZMod (p ^ (s + 1 + 3))))) *
      (∑ u ∈ range (p - 1), ((((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹) ^ (k + 2)) = 0 := by
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · obtain ⟨a, ha⟩ := hz0
        have h0 := congrArg (Int.cast : ℤ → ZMod (p ^ (s + 1 + 3))) ha
        rw [hcast] at h0
        push_cast at h0
        have hSj := OMA.A357506Steps.CosterSA2H1r2.ipsum p 2 (by norm_num) (nd 2 (by norm_num) (by omega))
        rw [← mapS] at hSj
        obtain ⟨b, hb⟩ := OMA.A357506Steps.CosterSA2H1r2.lift1 p (s + 1 + 3) hp (by omega) _ hSj
        rw [pow_zero, one_mul, h0, hb]
        linear_combination ((a : ZMod (p ^ (s + 1 + 3))) * b) * hpN
      · obtain ⟨a, ha⟩ := hz1
        have h0 := congrArg (Int.cast : ℤ → ZMod (p ^ (s + 1 + 3))) ha
        rw [hcast] at h0
        push_cast at h0
        have hSj := OMA.A357506Steps.CosterSA2H1r2.ipsum p 3 (by norm_num) (nd 3 (by norm_num) (by omega))
        rw [← mapS] at hSj
        obtain ⟨b, hb⟩ := OMA.A357506Steps.CosterSA2H1r2.lift1 p (s + 1 + 3) hp (by omega) _ hSj
        rw [h0, hb]
        linear_combination (-(a : ZMod (p ^ (s + 1 + 3))) * b) * hpN
    · obtain ⟨a, ha⟩ := hzk k hk
      have h0 := congrArg (Int.cast : ℤ → ZMod (p ^ (s + 1 + 3))) ha
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hcast] at h0
      push_cast at h0
      rw [neg_pow, mul_assoc ((-1) ^ k), h0]
      linear_combination ((-1) ^ k * (a : ZMod (p ^ (s + 1 + 3))) *
        (∑ u ∈ range (p - 1), ((((u + 1 : ℕ) : ZMod (p ^ (s + 1 + 3))))⁻¹) ^ (k + 2))) * hpN
  exact sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => hterm (i + j)))

/- Step H1 of the SA reduction for r at least 3. -/
theorem H1_r3 (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 3 ≤ r) :
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (r + 3))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hp0 := hp.pos
  have hps : 0 < p ^ s := pow_pos hp0 s
  obtain ⟨m0, hm0⟩ : ∃ m0, p ^ s = m0 + 1 := ⟨p ^ s - 1, by omega⟩
  rw [show s + 1 - 1 = s by omega, show p ^ s - 1 = m0 by omega,
    show p ^ (s + 1) = p * (m0 + 1) by rw [pow_succ', hm0], hm0,
    OMA.A357506Steps.CosterSPA.reindex p hp0 (fun k => ((m0.choose (k / p) ^ 2 *
      (m0 + 1 + k / p).choose (k / p) : ℕ) : ZMod (p ^ (s + 1 + 3))) * ((k : ZMod (p ^ (s + 1 + 3)))⁻¹) ^ 2)
      (m0 + 1),
    ← core3 p s m0 hp h5 (by omega) hm0]
  refine sum_congr rfl (fun q hq => sum_congr rfl (fun u hu => ?_))
  rw [mem_range] at hq hu
  have hd : (p * q + u + 1) / p = q := by
    rw [add_assoc, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hd, Nat.cast_mul, Nat.cast_pow]

/- Step H1 of the SA reduction, in full. -/
theorem H1_full : ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (r + 3))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0 :=
  OMA.A357506Steps.CosterSA2H1r2.H1_of_r3 (fun p r hp h5 hr => H1_r3 p r hp h5 hr)

end OMA.A357506Steps.CosterSA3

namespace OMA.A357506Steps.CosterSAFull

open Finset Nat

theorem term_eq (p r k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) (e : ℕ) :
    ((((p ^ r).choose k ^ 2 * (p ^ r + k).choose k : ℕ)) : ZMod (p ^ e)) =
      ((p ^ r : ℕ) : ZMod (p ^ e)) ^ 2 *
        ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + k).choose k : ℕ) : ZMod (p ^ e)) *
          ((k : ZMod (p ^ e))⁻¹) ^ 2) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  have hN0 : p ^ r ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, p ^ r = n + 1 := ⟨p ^ r - 1, by omega⟩
  have key := Nat.add_one_mul_choose_eq n j
  have hinv := ZMod.coe_mul_inv_eq_one (j + 1) (OMA.A357506Steps.JacobsthalProof.coprime_of_not_dvd hp hk e)
  rw [hn, show n + 1 - 1 = n by omega, show j + 1 - 1 = j by omega]
  have key' : ((n + 1 : ℕ) : ZMod (p ^ e)) * (n.choose j : ZMod (p ^ e)) =
      ((n + 1).choose (j + 1) : ZMod (p ^ e)) * ((j + 1 : ℕ) : ZMod (p ^ e)) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod (p ^ e))) key
  push_cast
  push_cast at key' hinv
  set i := ((j : ZMod (p ^ e)) + 1)⁻¹
  set c := ((n + 1).choose (j + 1) : ZMod (p ^ e))
  set d := (n.choose j : ZMod (p ^ e))
  set g := ((n + 1 + (j + 1)).choose (j + 1) : ZMod (p ^ e))
  set x := (j : ZMod (p ^ e)) + 1
  linear_combination (-(g * (c + ((n : ZMod (p ^ e)) + 1) * d * i) * c)) * hinv -
    (g * (c + ((n : ZMod (p ^ e)) + 1) * d * i) * i) * key'

theorem SA_of (h1 : ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
        ZMod (p ^ (r + 3))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0)
    (h2 : ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    ∑ k ∈ (Finset.range (p ^ r)).filter (fun k => ¬ p ∣ k),
      ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + k).choose k : ℕ) : ZMod (p ^ (r + 3))) -
        (((p ^ (r - 1) - 1).choose (k / p) ^ 2 * (p ^ (r - 1) + k / p).choose (k / p) : ℕ) :
          ZMod (p ^ (r + 3)))) * ((k : ZMod (p ^ (r + 3)))⁻¹) ^ 2 = 0) :
    (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k).choose k) := by
  intro p r hp h5 hr
  have hfil : (range (p ^ r + 1)).filter (fun k => ¬ p ∣ k) =
      (range (p ^ r)).filter (fun k => ¬ p ∣ k) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hpk⟩
      refine ⟨?_, hpk⟩
      rcases Nat.lt_or_ge k (p ^ r) with h | h
      · exact h
      · exfalso
        have : k = p ^ r := by omega
        exact hpk (this ▸ dvd_pow_self p (by omega))
    · rintro ⟨hk, hpk⟩
      exact ⟨by omega, hpk⟩
  rw [hfil]
  set U := (range (p ^ r)).filter (fun k => ¬ p ∣ k) with hU
  have : NeZero (p ^ (3 * r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (r + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ^ (r + 3) ∣ p ^ (3 * r + 3) := pow_dvd_pow p (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  set Y := ∑ k ∈ U, ((((p ^ r - 1).choose (k - 1) ^ 2 * (p ^ r + k).choose k : ℕ) :
    ZMod (p ^ (3 * r + 3))) * ((k : ZMod (p ^ (3 * r + 3)))⁻¹) ^ 2) with hY
  have hsum : ∑ k ∈ U, ((((p ^ r).choose k ^ 2 * (p ^ r + k).choose k : ℕ)) : ZMod (p ^ (3 * r + 3))) =
      ((p ^ r : ℕ) : ZMod (p ^ (3 * r + 3))) ^ 2 * Y := by
    rw [hY, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hU, mem_filter] at hk
    exact term_eq p r k hp hk.2 (3 * r + 3)
  rw [hsum]
  have hφ : ZMod.castHom hdvd (ZMod (p ^ (r + 3))) Y = 0 := by
    have e1 := h1 p r hp h5 hr
    have e2 := h2 p r hp h5 hr
    rw [← add_zero (0 : ZMod (p ^ (r + 3)))]
    nth_rewrite 1 [← e1]
    rw [← e2, ← sum_add_distrib, hY, map_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_filter] at hk
    rw [map_mul, map_pow, map_natCast, OMA.A357506Steps.CosterSPA.cast_inv hdvd k (OMA.A357506Steps.JacobsthalProof.coprime_of_not_dvd hp hk.2 _)]
    ring
  have hv : (Y.val : ZMod (p ^ (r + 3))) = 0 := by
    have := map_natCast (ZMod.castHom hdvd (ZMod (p ^ (r + 3)))) Y.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hφ
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  rw [← ZMod.natCast_zmod_val Y, hy]
  have hz : ((p : ZMod (p ^ (3 * r + 3)))) ^ (3 * r + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (3 * r + 3))
  have hpow : ((p : ZMod (p ^ (3 * r + 3))) ^ r) ^ 2 * (p : ZMod (p ^ (3 * r + 3))) ^ (r + 3) =
      (p : ZMod (p ^ (3 * r + 3))) ^ (3 * r + 3) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  push_cast
  rw [← mul_assoc, hpow, hz, zero_mul]

end OMA.A357506Steps.CosterSAFull

theorem OMA.A357506Full.stepSA : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k).choose k) :=
  OMA.A357506Steps.CosterSAFull.SA_of OMA.A357506Steps.CosterSA3.H1_full
    OMA.A357506Steps.CosterSA2H2.H2_holds

-- ===== SB =====
-- Reduction oeis-a357506.R1.H2.R1.H1.R1.H2.R1 of step oeis-a357506.R1.H2.R1.H1.R1.H2
-- Credit: @adammcarter

/-!
# The p | k part of B(p^r): a sharp block lemma plus one moment bound

Target (step H2 of oeis-a357506.R1.H2.R1.H1.R1): with N = p^r, M = p^(r-1), K(s) = C(2p^s, p^s),
2 K(r-1) (sum_j C(N,pj)^2 C(N+pj,pj) - B(M)) = (K(r) - K(r-1)) X(M) mod p^(3r+3).

Write F(c) for the product of the integers below p c that are prime to p. Then exactly
C(N,pj)^2 C(N+pj,pj) F(j)^3 F(M-j)^2 = C(M,j)^2 C(M+j,j) F(M) F(M+j) and K(r) F(M)^2 = K(r-1) F(2M).

* H1 (sharp fifth-order block lemma): for p at least 5 there are integers l, u with p^3 | l,
  p^4 | u and, whenever p^e divides A = a b (a+b),
  F(a+b) = F(a) F(b) (1 + l A + u A (a^2 + a b + b^2)) mod p^(e+6).
  (l, u are the p-adic constants from log Gamma_p being odd on p Z_p, truncated mod p^6.)
* H2 (moment bound): p^(2r) divides G = sum_j C(M,j)^2 C(M+j,j) (3M^3 j - 2M^2 j^2 + 6M j^3 - j^4).

Glue (proved here): H1 at (j, M-j) and (M, j) gives
C(N,pj)^2 C(N+pj,pj) = T(j) (1 + l M j (3M - j) + u M q(j)) mod p^(3r+3), with T(j) = C(M,j)^2 C(M+j,j)
(p^(r-1-t) | C(M,j) when p^t exactly divides j pays for the error), H1 at (M, M) gives
K(r) = K(r-1) (1 + 2 l M^3) mod p^(3r+3), M^2 X(M) = sum_j T(j) j (3M - j) exactly,
and the leftover 2 K(r-1) u M G is 0 mod p^(3r+3) by H2.
Both hypotheses were checked with exact integers: H1 for every a + b up to 120 (p = 5), 90 (p = 7),
50 (p = 11), 36 (p = 13); H2 for p = 5 (r = 2, 3, 4), 7 and 11 (r = 2, 3), 13 and 17 (r = 2).
-/

namespace OMA.R_oeis_a357506_R1_H2_R1_H1_R1_H2_R1
open OMA.A357506Steps.JacobsthalProof (fact_split)
open OMA.A357506Steps.CosterMod3a (fac_mul choose_id1)

open OMA.S_oeis_a357506





open Finset Nat

theorem F_cop (p n : ℕ) (hp : p.Prime) :
    Nat.Coprime (∏ m ∈ range n, (if p ∣ m then 1 else m)) p := by
  apply Nat.Coprime.prod_left
  intro m _
  split_ifs with h
  · exact Nat.coprime_one_left p
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm

theorem cancel_int (p Q U : ℕ) (x : ℤ) (hU : Nat.Coprime U p) (h : (p : ℤ) ^ Q ∣ (U : ℤ) * x) :
    (p : ℤ) ^ Q ∣ x := by
  have hc : IsCoprime ((p : ℤ) ^ Q) (U : ℤ) := by
    rw [← Nat.cast_pow]
    exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left Q hU.symm)
  exact hc.dvd_of_dvd_mul_left h

theorem alg (T T' a c f g w1 w2 : ℤ) (h : T' * (a ^ 3 * c ^ 2) = T * f * g) :
    (T' - T * (2 * w1 + w2 - 2)) * (a ^ 3 * c ^ 2) =
      T * (a ^ 3 * c ^ 2 * ((w1 - 1) * ((w1 - 1) + 2 * (w2 - 1) + (w1 - 1) * (w2 - 1))) +
        a * w2 * (f - a * c * w1) * (2 * a * c * w1 + (f - a * c * w1)) + f * (g - f * a * w2)) := by
  linear_combination h

theorem val_j (p r M j : ℕ) (hp : p.Prime) (hr : 2 ≤ r) (hM : M = p ^ (r - 1)) (hj : j ≤ M) :
    ∃ e, p ^ e ∣ j * (M - j) * M ∧ p ^ e ∣ M * j * (M + j) ∧
      p ^ (3 * r + 3) ∣ M.choose j ^ 2 * (M + j).choose j * p ^ (e + 6) := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    refine ⟨3 * r, by simp, by simp, ?_⟩
    exact Dvd.dvd.mul_left (pow_dvd_pow p (by omega)) _
  rcases eq_or_lt_of_le hj with hjM | hlt
  · subst hjM
    refine ⟨3 * (r - 1), by simp, ?_, ?_⟩
    · have e3 : p ^ (3 * (r - 1)) = j * j * j := by
        rw [hM, ← pow_add, ← pow_add]; congr 1; omega
      rw [e3]
      exact mul_dvd_mul_left _ (Dvd.intro_left 2 (by ring))
    · rw [show 3 * r + 3 = 3 * (r - 1) + 6 by omega]
      exact dvd_mul_left _ _
  · obtain ⟨t, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p hp.one_lt.ne'
    have hj'0 : 0 < j' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have ht : t < r - 1 := by
      have h1 : p ^ t ≤ p ^ t * j' := Nat.le_mul_of_pos_right _ hj'0
      have h2 : p ^ t < p ^ (r - 1) := by rw [← hM]; omega
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 h2
    obtain ⟨s, hs⟩ : ∃ s, s = r - 1 - t := ⟨_, rfl⟩
    have hMs : M = p ^ t * p ^ s := by rw [hM, ← pow_add]; congr 1; omega
    have hdt : p ^ t ∣ M := ⟨p ^ s, hMs⟩
    have hdj : p ^ t ∣ p ^ t * j' := dvd_mul_right _ _
    refine ⟨r - 1 + 2 * t, ?_, ?_, ?_⟩
    · have e3 : p ^ (r - 1 + 2 * t) = p ^ t * p ^ t * p ^ (r - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e3, ← hM]
      exact mul_dvd_mul (mul_dvd_mul hdj (Nat.dvd_sub hdt hdj)) dvd_rfl
    · have e3 : p ^ (r - 1 + 2 * t) = p ^ (r - 1) * p ^ t * p ^ t := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e3, ← hM]
      exact mul_dvd_mul (mul_dvd_mul dvd_rfl hdj) (dvd_add hdt hdj)
    · have hM1 : 1 ≤ M := by omega
      have hk : M * (M - 1).choose (p ^ t * j' - 1) = M.choose (p ^ t * j') * (p ^ t * j') := by
        have h := Nat.add_one_mul_choose_eq (M - 1) (p ^ t * j' - 1)
        have e1 : M - 1 + 1 = M := by omega
        have e2 : p ^ t * j' - 1 + 1 = p ^ t * j' := by omega
        rw [e1, e2] at h
        exact h
      have hc : p ^ s ∣ M.choose (p ^ t * j') := by
        have h1 : p ^ t * p ^ s ∣ p ^ t * (M.choose (p ^ t * j') * j') := by
          have e4 : p ^ t * (M.choose (p ^ t * j') * j') = M * (M - 1).choose (p ^ t * j' - 1) := by
            rw [hk]; ring
          rw [e4, ← hMs]
          exact dvd_mul_right _ _
        have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos t) h1
        exact (Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp).2 hj')).dvd_of_dvd_mul_right h2
      have e5 : p ^ (3 * r + 3) = (p ^ s) ^ 2 * p ^ (r - 1 + 2 * t + 6) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [e5]
      exact mul_dvd_mul (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hc 2) _) dvd_rfl

theorem term (p r M : ℕ) (hp : p.Prime) (hr : 2 ≤ r) (hM : M = p ^ (r - 1))
    (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c) (hcop : ∀ c, Nat.Coprime (F c) p)
    (l u : ℤ) (hl : (p : ℤ) ^ 3 ∣ l) (hu : (p : ℤ) ^ 4 ∣ u)
    (hK : ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) →
      (p : ℤ) ^ (e + 6) ∣ (F (a + b) : ℤ) - (F a : ℤ) * (F b : ℤ) *
        (1 + l * ((a * b * (a + b) : ℕ) : ℤ) +
          u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ)))
    (j : ℕ) (hj : j ≤ M) :
    (p : ℤ) ^ (3 * r + 3) ∣ (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4))) := by
  have hpr : p ^ r = p * M := by rw [hM, ← pow_succ']; congr 1; omega
  obtain ⟨e, he1, he2, he3⟩ := val_j p r M j hp hr hM hj
  have hFpos : ∀ c, 0 < F c := fun c => Nat.pos_of_ne_zero (fun h => by
    have := hcop c
    rw [h, Nat.coprime_zero_left] at this
    exact hp.one_lt.ne' this)
  have hT : (p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) * (F j ^ 3 * F (M - j) ^ 2) =
      M.choose j ^ 2 * (M + j).choose j * F M * F (M + j) := by
    have c1 := choose_id1 p hp.pos F hF j (M - j)
    rw [Nat.sub_add_cancel hj] at c1
    have c2 := choose_id1 p hp.pos F hF j M
    rw [hpr, ← Nat.mul_add]
    apply Nat.eq_of_mul_eq_mul_right (hFpos M)
    calc (p * M).choose (p * j) ^ 2 * (p * (M + j)).choose (p * j) * (F j ^ 3 * F (M - j) ^ 2) * F M
        = ((p * M).choose (p * j) * F j * F (M - j)) ^ 2 *
            ((p * (M + j)).choose (p * j) * F j * F M) := by ring
      _ = (M.choose j * F M) ^ 2 * ((M + j).choose j * F (M + j)) := by rw [c1, c2]
      _ = M.choose j ^ 2 * (M + j).choose j * F M * F (M + j) * F M := by ring
  have hTz : (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) *
      ((F j : ℤ) ^ 3 * (F (M - j) : ℤ) ^ 2) =
      ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) * (F M : ℤ) * (F (M + j) : ℤ) := by
    exact_mod_cast hT
  have k1 := hK j (M - j) e (by rw [Nat.add_sub_cancel' hj]; exact he1)
  rw [Nat.add_sub_cancel' hj] at k1
  have k2 := hK M j e he2
  obtain ⟨w1, hw1⟩ : ∃ w : ℤ, w = 1 + l * ((j * (M - j) * M : ℕ) : ℤ) +
      u * ((j * (M - j) * M : ℕ) : ℤ) * ((j ^ 2 + j * (M - j) + (M - j) ^ 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : ℤ, w = 1 + l * ((M * j * (M + j) : ℕ) : ℤ) +
      u * ((M * j * (M + j) : ℕ) : ℤ) * ((M ^ 2 + M * j + j ^ 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hw1] at k1
  rw [← hw2] at k2
  have hA : ∀ x : ℕ, p ^ e ∣ x → ∀ s : ℕ, (p : ℤ) ^ (e + 3) ∣ l * (x : ℤ) + u * (x : ℤ) * (s : ℤ) := by
    intro x hx s
    have hx' : (p : ℤ) ^ e ∣ (x : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 hx
    have hu3 : (p : ℤ) ^ 3 ∣ u := (pow_dvd_pow _ (by norm_num)).trans hu
    rw [pow_add, mul_comm]
    exact dvd_add (mul_dvd_mul hl hx') (Dvd.dvd.mul_right (mul_dvd_mul hu3 hx') _)
  have ha1 : (p : ℤ) ^ (e + 3) ∣ w1 - 1 := by
    have h := hA _ he1 (j ^ 2 + j * (M - j) + (M - j) ^ 2)
    have e1 : w1 - 1 = l * ((j * (M - j) * M : ℕ) : ℤ) +
        u * ((j * (M - j) * M : ℕ) : ℤ) * ((j ^ 2 + j * (M - j) + (M - j) ^ 2 : ℕ) : ℤ) := by
      rw [hw1]; ring
    rw [e1]; exact h
  have ha2 : (p : ℤ) ^ (e + 3) ∣ w2 - 1 := by
    have h := hA _ he2 (M ^ 2 + M * j + j ^ 2)
    have e1 : w2 - 1 = l * ((M * j * (M + j) : ℕ) : ℤ) +
        u * ((M * j * (M + j) : ℕ) : ℤ) * ((M ^ 2 + M * j + j ^ 2 : ℕ) : ℤ) := by
      rw [hw2]; ring
    rw [e1]; exact h
  have key := alg _ _ _ _ _ _ w1 w2 hTz
  apply cancel_int p _ (F j ^ 3 * F (M - j) ^ 2) _
    (Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 (hcop j)) (Nat.Coprime.pow_left 2 (hcop (M - j))))
  have eq2 : (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
      u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
        (j : ℤ) ^ 4))) = 2 * w1 + w2 - 2 := by
    rw [hw1, hw2]; push_cast [Nat.cast_sub hj]; ring
  have hU : ((F j ^ 3 * F (M - j) ^ 2 : ℕ) : ℤ) = (F j : ℤ) ^ 3 * (F (M - j) : ℤ) ^ 2 := by push_cast; ring
  rw [eq2, hU, mul_comm ((F j : ℤ) ^ 3 * (F (M - j) : ℤ) ^ 2), key]
  have h33 : (p : ℤ) ^ (e + 3) ∣ (w1 - 1) + 2 * (w2 - 1) + (w1 - 1) * (w2 - 1) :=
    dvd_add (dvd_add ha1 (Dvd.dvd.mul_left ha2 2)) (Dvd.dvd.mul_right ha1 _)
  have h66 : (p : ℤ) ^ (e + 6) ∣ (w1 - 1) * ((w1 - 1) + 2 * (w2 - 1) + (w1 - 1) * (w2 - 1)) := by
    have h := mul_dvd_mul ha1 h33
    rw [← pow_add] at h
    exact (pow_dvd_pow _ (by omega)).trans h
  have hY : (p : ℤ) ^ (e + 6) ∣ (F j : ℤ) ^ 3 * (F (M - j) : ℤ) ^ 2 *
      ((w1 - 1) * ((w1 - 1) + 2 * (w2 - 1) + (w1 - 1) * (w2 - 1))) +
      (F j : ℤ) * w2 * ((F M : ℤ) - (F j : ℤ) * (F (M - j) : ℤ) * w1) *
        (2 * (F j : ℤ) * (F (M - j) : ℤ) * w1 + ((F M : ℤ) - (F j : ℤ) * (F (M - j) : ℤ) * w1)) +
      (F M : ℤ) * ((F (M + j) : ℤ) - (F M : ℤ) * (F j : ℤ) * w2) :=
    dvd_add (dvd_add (Dvd.dvd.mul_left h66 _) (Dvd.dvd.mul_right (Dvd.dvd.mul_left k1 _) _))
      (Dvd.dvd.mul_left k2 _)
  have hT6 : (p : ℤ) ^ (3 * r + 3) ∣ ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) * (p : ℤ) ^ (e + 6) := by
    exact_mod_cast Int.natCast_dvd_natCast.2 he3
  exact hT6.trans (mul_dvd_mul_left _ hY)

theorem kr (p r M : ℕ) (hp : p.Prime) (hr : 2 ≤ r) (hM : M = p ^ (r - 1))
    (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c) (hcop : ∀ c, Nat.Coprime (F c) p)
    (l u : ℤ) (hu : (p : ℤ) ^ 4 ∣ u)
    (hK : ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) →
      (p : ℤ) ^ (e + 6) ∣ (F (a + b) : ℤ) - (F a : ℤ) * (F b : ℤ) *
        (1 + l * ((a * b * (a + b) : ℕ) : ℤ) +
          u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ))) :
    (p : ℤ) ^ (3 * r + 3) ∣ (((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ) - (((2 * M).choose M : ℕ) : ℤ) -
      2 * l * (M : ℤ) ^ 3 * (((2 * M).choose M : ℕ) : ℤ) := by
  have hpr : p ^ r = p * M := by rw [hM, ← pow_succ']; congr 1; omega
  rw [hpr, show 2 * (p * M) = p * (M + M) by ring, two_mul M]
  have c := choose_id1 p hp.pos F hF M M
  have hc : (((p * (M + M)).choose (p * M) : ℕ) : ℤ) * (F M : ℤ) * (F M : ℤ) =
      (((M + M).choose M : ℕ) : ℤ) * (F (M + M) : ℤ) := by exact_mod_cast c
  have hk := hK M M (3 * (r - 1)) (by
    have e3 : p ^ (3 * (r - 1)) = M * M * M := by
      rw [hM, ← pow_add, ← pow_add]; congr 1; omega
    rw [e3]; exact mul_dvd_mul_left _ (Dvd.intro_left 2 (by ring)))
  rw [show 3 * (r - 1) + 6 = 3 * r + 3 by omega] at hk
  have hu5 : (p : ℤ) ^ (3 * r + 3) ∣
      u * ((M * M * (M + M) : ℕ) : ℤ) * ((M ^ 2 + M * M + M ^ 2 : ℕ) : ℤ) := by
    have e6 : u * ((M * M * (M + M) : ℕ) : ℤ) * ((M ^ 2 + M * M + M ^ 2 : ℕ) : ℤ) =
        u * ((p : ℤ) ^ (r - 1)) ^ 5 * 6 := by rw [hM]; push_cast; ring
    rw [e6]
    apply Dvd.dvd.mul_right
    have e7 : (p : ℤ) ^ (3 * r + 3) ∣ (p : ℤ) ^ 4 * ((p : ℤ) ^ (r - 1)) ^ 5 := by
      rw [← pow_mul, ← pow_add]; exact pow_dvd_pow _ (by omega)
    exact e7.trans (mul_dvd_mul_right hu _)
  apply cancel_int p _ (F M * F M) _ (Nat.Coprime.mul_left (hcop M) (hcop M))
  have key : ((F M * F M : ℕ) : ℤ) * ((((p * (M + M)).choose (p * M) : ℕ) : ℤ) -
      (((M + M).choose M : ℕ) : ℤ) - 2 * l * (M : ℤ) ^ 3 * (((M + M).choose M : ℕ) : ℤ)) =
      (((M + M).choose M : ℕ) : ℤ) * ((F (M + M) : ℤ) - (F M : ℤ) * (F M : ℤ) *
        (1 + l * ((M * M * (M + M) : ℕ) : ℤ) +
          u * ((M * M * (M + M) : ℕ) : ℤ) * ((M ^ 2 + M * M + M ^ 2 : ℕ) : ℤ))) +
      (((M + M).choose M : ℕ) : ℤ) * (F M : ℤ) * (F M : ℤ) *
        (u * ((M * M * (M + M) : ℕ) : ℤ) * ((M ^ 2 + M * M + M ^ 2 : ℕ) : ℤ)) := by
    have eA : ((M * M * (M + M) : ℕ) : ℤ) = 2 * (M : ℤ) ^ 3 := by push_cast; ring
    have eF : ((F M * F M : ℕ) : ℤ) = (F M : ℤ) * (F M : ℤ) := by push_cast; ring
    rw [eA, eF]
    linear_combination hc
  rw [key]
  exact dvd_add (Dvd.dvd.mul_left hk _) (Dvd.dvd.mul_left hu5 _)

theorem X_id (M : ℕ) (hM : 1 ≤ M) :
    (M : ℤ) ^ 2 * (3 * ∑ j ∈ range M, (((M - 1).choose j * M.choose (j + 1) *
        (M + j + 1).choose (j + 1) : ℕ) : ℤ) -
      ∑ j ∈ range M, (((M - 1).choose j ^ 2 * (M + j + 1).choose (j + 1) : ℕ) : ℤ)) =
    ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) * ((j : ℤ) * (3 * M - j)) := by
  rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have h := Nat.add_one_mul_choose_eq (M - 1) j
  rw [Nat.sub_add_cancel hM] at h
  have hk : (M : ℤ) * (((M - 1).choose j : ℕ) : ℤ) = ((j : ℤ) + 1) * ((M.choose (j + 1) : ℕ) : ℤ) := by
    have h' : ((M * (M - 1).choose j : ℕ) : ℤ) = ((M.choose (j + 1) * (j + 1) : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linear_combination h'
  rw [show M + (j + 1) = M + j + 1 by ring]
  push_cast
  linear_combination (3 * (M : ℤ) * ((M.choose (j + 1) : ℕ) : ℤ) * (((M + j + 1).choose (j + 1) : ℕ) : ℤ) -
    (((M + j + 1).choose (j + 1) : ℕ) : ℤ) * ((M : ℤ) * (((M - 1).choose j : ℕ) : ℤ) +
      ((j : ℤ) + 1) * ((M.choose (j + 1) : ℕ) : ℤ))) * hk

theorem main : (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧ ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) → (p : ℤ) ^ (e + 6) ∣ ((∏ i ∈ Finset.range (p * (a + b)), (if p ∣ i then 1 else i) : ℕ) : ℤ) - ((∏ i ∈ Finset.range (p * a), (if p ∣ i then 1 else i) : ℕ) : ℤ) * ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (1 + l * ((a * b * (a + b) : ℕ) : ℤ) + u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ))) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (p : ℤ) ^ (2 * r) ∣ ∑ j ∈ Finset.range (p ^ (r - 1) + 1), (((p ^ (r - 1)).choose j ^ 2 * (p ^ (r - 1) + j).choose j : ℕ) : ℤ) * (3 * ((p ^ (r - 1) : ℕ) : ℤ) ^ 3 * j - 2 * ((p ^ (r - 1) : ℕ) : ℤ) ^ 2 * j ^ 2 + 6 * ((p ^ (r - 1) : ℕ) : ℤ) * j ^ 3 - (j : ℤ) ^ 4)) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ 2 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) * ((∑ j ∈ Finset.range (p ^ (r - 1) + 1), ((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) - (OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) : ℤ)) - ((((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ) - (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ)) * (3 * ∑ j ∈ Finset.range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j * (p ^ (r - 1)).choose (j + 1) * (p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ) - ∑ j ∈ Finset.range (p ^ (r - 1)), (((p ^ (r - 1) - 1).choose j ^ 2 * (p ^ (r - 1) + j + 1).choose (j + 1) : ℕ) : ℤ))) := by
  intro h1 h2 p r hp h5 hr
  obtain ⟨l, u, hl, hu, hK⟩ := h1 p hp h5
  have hG := h2 p r hp h5 hr
  obtain ⟨M, hM⟩ : ∃ M, M = p ^ (r - 1) := ⟨_, rfl⟩
  rw [← hM] at hG ⊢
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ hp.pos
  have hF : ∀ c, (p * c)! = p ^ c * c ! * ∏ m ∈ range (p * c), (if p ∣ m then 1 else m) :=
    fun c => fac_mul p c hp
  have hcop : ∀ c, Nat.Coprime (∏ m ∈ range (p * c), (if p ∣ m then 1 else m)) p :=
    fun c => F_cop p (p * c) hp
  have hsum : (p : ℤ) ^ (3 * r + 3) ∣ ∑ j ∈ range (M + 1),
      ((((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4)))) :=
    Finset.dvd_sum fun j hj => term p r M hp hr hM _ hF hcop l u hl hu hK j
      (by rw [mem_range] at hj; omega)
  have hsplit : ∑ j ∈ range (M + 1),
      ((((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4)))) =
      ∑ j ∈ range (M + 1), (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ) -
      ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) -
      l * M * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        ((j : ℤ) * (3 * M - j)) -
      u * M * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, ← X_id M hM1] at hsum
  have hkr := kr p r M hp hr hM _ hF hcop l u hu hK
  have hB : (aperyB M : ℤ) = ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) := by
    simp only [aperyB, Nat.cast_sum]
  rw [hB]
  have hUMG : (p : ℤ) ^ (3 * r + 3) ∣ u * M * ∑ j ∈ range (M + 1),
      ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
        (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4) := by
    have e : (p : ℤ) ^ (3 * r + 3) = (p : ℤ) ^ 4 * (p : ℤ) ^ (r - 1) * (p : ℤ) ^ (2 * r) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    exact mul_dvd_mul (mul_dvd_mul hu (by rw [hM]; push_cast; exact dvd_rfl)) hG
  set S1 := ∑ j ∈ range (M + 1), (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ)
  set B := ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ)
  set G := ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) *
    (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4)
  set X := 3 * ∑ j ∈ range M, (((M - 1).choose j * M.choose (j + 1) *
        (M + j + 1).choose (j + 1) : ℕ) : ℤ) -
      ∑ j ∈ range M, (((M - 1).choose j ^ 2 * (M + j + 1).choose (j + 1) : ℕ) : ℤ)
  set K1 := (((2 * M).choose M : ℕ) : ℤ)
  set Kr := (((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ)
  have e : 2 * K1 * (S1 - B) - (Kr - K1) * X =
      2 * K1 * (S1 - B - l * M * ((M : ℤ) ^ 2 * X) - u * M * G) + 2 * K1 * (u * M * G) -
        (Kr - K1 - 2 * l * (M : ℤ) ^ 3 * K1) * X := by ring
  rw [e]
  exact dvd_sub (dvd_add (Dvd.dvd.mul_left hsum _) (Dvd.dvd.mul_left hUMG _))
    (Dvd.dvd.mul_right hkr _)

end OMA.R_oeis_a357506_R1_H2_R1_H1_R1_H2_R1

-- ===== Block =====
-- Step oeis-a357506.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a357506.R1.H2.R1.H1.R1.H2.R1
-- Credit: @adammcarter

/-!
The fifth-order block lemma. For p prime at least 5 and F(c) = product of the i < p c prime to p, there are
l, u with p^3 | l and p^4 | u such that whenever p^e | A = a b (a+b),
F(a+b) = F(a) F(b) (1 + l A + u A (a^2 + a b + b^2)) mod p^(e+6).

Write S_k(b) for the sum of i^(-k) over the i < p b prime to p.
* Pairing i with p b - i gives F(a+b) = F(a) Psi_b(a (a+b)) with Psi_b(z) = product of (i (p b - i) + p^2 z)
  over units i < p b with 2 i < p b, so only the coefficients of Psi_b matter (theorem glue).
* Coefficients k >= 3 vanish mod p^(e+6) (all inverse power sums of the roots vanish mod p^e,
  so the derivative of the product does, which forces p^e | k psi_k; then 2k - v_p(k) >= 6) (H2_holds).
* Coefficients 1 and 2 are F(b) p^2 P_1 and F(b) p^4 (P_1^2 - P_2)/2 with P_j the power sums of 1/(i (p b - i));
  the pairing identities 2 P_1 = (p b)^2 P_2 - S_2(b) and S_4(b) = 2 P_2 - 4 (p b)^2 P_3 + (p b)^4 P_4 reduce them to
  S_4(b) = b S_4(1) mod p^(e+2) and S_2(b) = b S_2(1) + p^2 S_4(1) (b^3 - b) mod p^(e+4), with
  l = -p^2 (S_2(1) - p^2 S_4(1))/2 and u = -p^4 S_4(1)/4 (coef_of_AB).
* Those two congruences (HB_holds, HA_holds): by induction on e, splitting the range p b into p blocks of length b
  (or b blocks of length p when e = 0) and expanding 1/(j + N t)^k in powers of N t; the block sums of t, t^2, t^3
  and 5 t^4 over t < p are 0 mod p, S_5 = 0 mod p by the reflection i -> p b - i, and the same reflection gives
  2 S_3(b) = -3 p b^2 S_4(1) mod p^3.
-/

namespace OMA.A357506Steps.BlockLemmaFull
open OMA.A357506Steps.CosterSA2H1r2 (liftk lift1 rsum psum)

open Finset Polynomial

lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N T : ℕ) :
    ∑ i ∈ range (N * T), g i = ∑ t ∈ range T, ∑ j ∈ range N, g (N * t + j) := by
  induction T with
  | zero => simp
  | succ T ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

theorem psum_dvd (p : ℕ) (m : ℕ) : ∀ e b : ℕ, p ^ e ∣ b →
    (p : ℤ) ^ e ∣ ∑ i ∈ range (p * b), (if p ∣ i then 0 else (i : ℤ) ^ m) := by
  intro e
  induction e with
  | zero => intro b _; simp
  | succ e ih =>
    intro b hb
    obtain ⟨c, rfl⟩ := hb
    have hN : p * (p ^ (e+1) * c) = (p * (p ^ e * c)) * p := by ring
    have IH := ih (p ^ e * c) (dvd_mul_right _ _)
    rw [hN, sum_range_mul_blocks]
    have hpN : (p:ℤ)^(e+1) ∣ ((p * (p ^ e * c) : ℕ) : ℤ) := by
      push_cast; exact ⟨c, by ring⟩
    have key : ∀ t j, (p:ℤ)^(e+1) ∣ (if p ∣ p * (p ^ e * c) * t + j then 0 else ((p * (p ^ e * c) * t + j : ℕ) : ℤ) ^ m)
        - (if p ∣ j then 0 else (j : ℤ) ^ m) := by
      intro t j
      have hdiv : p ∣ p * (p ^ e * c) * t + j ↔ p ∣ j := by
        rw [mul_assoc, Nat.dvd_add_right (dvd_mul_right _ _)]
      rw [if_congr hdiv rfl rfl]
      split_ifs
      · simp
      · refine dvd_trans hpN (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ m))
        push_cast; exact ⟨t, by ring⟩
    have hsplit : ∀ F G : ℕ → ℕ → ℤ, (∀ t j, F t j = (F t j - G t j) + G t j) →
        ∑ t ∈ range p, ∑ j ∈ range (p * (p ^ e * c)), F t j
        = ∑ t ∈ range p, ∑ j ∈ range (p * (p ^ e * c)), (F t j - G t j)
          + ∑ t ∈ range p, ∑ j ∈ range (p * (p ^ e * c)), G t j := by
      intro F G _
      rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by rw [← sum_add_distrib]; simp
    rw [hsplit _ (fun _ j => if p ∣ j then 0 else (j : ℤ) ^ m) (fun _ _ => by ring)]
    refine dvd_add (dvd_sum fun t _ => dvd_sum fun j _ => ?_) ?_
    · push_cast at key ⊢; exact key t j
    · rw [sum_const, card_range, nsmul_eq_mul, pow_succ, mul_comm ((p:ℤ)^e)]
      exact mul_dvd_mul_left _ IH

theorem coeff_erase_formula {R : Type*} [CommRing R] (Φ Q : R[X]) (w v : R) (hwv : w * v = 1)
    (h : Φ = (X + C w) * Q) :
    ∀ m, Q.coeff m = ∑ j ∈ range (m+1), (-1) ^ j * v ^ (j+1) * Φ.coeff (m - j) := by
  intro m
  induction m with
  | zero =>
    have h0 : Φ.coeff 0 = w * Q.coeff 0 := by rw [h, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul, zero_add]
    simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one, one_mul, Nat.sub_zero, h0]
    linear_combination (-(Q.coeff 0)) * hwv
  | succ m ih =>
    have h1 : Φ.coeff (m+1) = Q.coeff m + w * Q.coeff (m+1) := by
      rw [h, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [sum_range_succ']
    have e1 : ∑ j ∈ range (m+1), (-1:R) ^ (j+1) * v ^ (j+1+1) * Φ.coeff (m + 1 - (j+1)) = -v * Q.coeff m := by
      rw [ih, mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [Nat.add_sub_add_right]; ring
    rw [e1]
    simp only [pow_zero, zero_add, pow_one, one_mul, Nat.sub_zero, h1]
    linear_combination (-(Q.coeff (m+1))) * hwv

theorem deriv_prod_zero {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (s : Finset ι) (w v : ι → R)
    (hwv : ∀ i ∈ s, w i * v i = 1) (hP : ∀ j, ∑ i ∈ s, v i ^ (j+1) = 0) :
    derivative (∏ i ∈ s, (X + C (w i))) = 0 := by
  ext m
  rw [derivative_prod_finset, finsetSum_coeff, coeff_zero]
  have hform : ∀ i ∈ s, ((∏ b ∈ s.erase i, (X + C (w b))) * derivative (X + C (w i))).coeff m
      = ∑ j ∈ range (m+1), (-1) ^ j * v i ^ (j+1) * (∏ b ∈ s, (X + C (w b))).coeff (m - j) := by
    intro i hi
    rw [derivative_add, derivative_X, derivative_C, add_zero, mul_one]
    exact coeff_erase_formula _ _ (w i) (v i) (hwv i hi) (mul_prod_erase s (fun b => X + C (w b)) hi).symm m
  rw [sum_congr rfl hform, sum_comm]
  apply sum_eq_zero
  intro j _
  have : ∑ i ∈ s, (-1:R) ^ j * v i ^ (j+1) * (∏ b ∈ s, (X + C (w b))).coeff (m - j)
      = (-1) ^ j * (∏ b ∈ s, (X + C (w b))).coeff (m - j) * ∑ i ∈ s, v i ^ (j+1) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this, hP, mul_zero]

lemma half_reflect (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (U : Finset ℕ)
    (hU : U = (range (p * b)).filter (fun i => ¬ p ∣ i)) (f : ℕ → ℤ) :
    ∑ i ∈ U.filter (fun i => ¬ 2 * i < p * b), f i =
      ∑ i ∈ U.filter (fun i => 2 * i < p * b), f (p * b - i) := by
  have hpb : p ∣ p * b := dvd_mul_right p b
  have h2 : ∀ i, ¬ p ∣ i → 2 * i ≠ p * b := by
    intro i hi h
    have : p ∣ 2 * i := h ▸ hpb
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'; omega
    · exact hi h'
  have hsub : ∀ i, i < p * b → ¬ p ∣ i → ¬ p ∣ p * b - i := by
    intro i hi hpi hd
    have := Nat.dvd_sub hpb hd
    rw [Nat.sub_sub_self hi.le] at this
    exact hpi this
  have hpos : ∀ i, ¬ p ∣ i → 0 < i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (dvd_zero p) hi
    · exact h
  have key1 : ∀ i ∈ U.filter (fun i => ¬ 2 * i < p * b),
      p * b - i ∈ U.filter (fun i => 2 * i < p * b) := by
    intro i hi
    simp only [hU, mem_filter, mem_range] at hi ⊢
    have := h2 i hi.1.2
    have := hpos i hi.1.2
    refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
  have key2 : ∀ i ∈ U.filter (fun i => 2 * i < p * b),
      p * b - i ∈ U.filter (fun i => ¬ 2 * i < p * b) := by
    intro i hi
    simp only [hU, mem_filter, mem_range] at hi ⊢
    have := hpos i hi.1.2
    refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
  refine sum_nbij' (fun i => p * b - i) (fun i => p * b - i) key1 key2 ?_ ?_ ?_
  · intro i hi
    simp only [hU, mem_filter, mem_range] at hi
    show p * b - (p * b - i) = i
    omega
  · intro i hi
    simp only [hU, mem_filter, mem_range] at hi
    show p * b - (p * b - i) = i
    omega
  · intro i hi
    simp only [hU, mem_filter, mem_range] at hi
    show f i = f (p * b - (p * b - i))
    congr 1; omega

theorem half_pow_dvd (p b e : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hb : p ^ e ∣ b) (M : ℕ) :
    (p : ℤ) ^ e ∣ ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (((i * (p * b - i) : ℕ) : ℤ)) ^ M := by
  obtain ⟨U, hU⟩ : ∃ U, U = (range (p * b)).filter (fun i => ¬ p ∣ i) := ⟨_, rfl⟩
  have e2 : (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b) =
      U.filter (fun i => 2 * i < p * b) := by rw [hU, filter_filter]
  rw [e2]
  have hpe : (p : ℤ) ^ e ∣ ((p * b : ℕ) : ℤ) := by
    obtain ⟨c, rfl⟩ := hb; push_cast; exact ⟨p * c, by ring⟩
  have hfull := psum_dvd p (2 * M) e b hb
  have hfull' : ∑ i ∈ range (p * b), (if p ∣ i then 0 else (i : ℤ) ^ (2 * M)) = ∑ i ∈ U, (i : ℤ) ^ (2 * M) := by
    rw [hU, sum_filter]; apply sum_congr rfl; intro i _; by_cases h : p ∣ i <;> simp [h]
  rw [hfull', ← sum_filter_add_sum_filter_not U (fun i => 2 * i < p * b),
    half_reflect p b hp h5 U hU (fun i => (i : ℤ) ^ (2 * M))] at hfull
  have hmem : ∀ i ∈ U.filter (fun i => 2 * i < p * b), i ≤ p * b := by
    intro i hi; simp only [hU, mem_filter, mem_range] at hi; omega
  have hA : ∀ i ∈ U.filter (fun i => 2 * i < p * b),
      (p : ℤ) ^ e ∣ (((p * b - i : ℕ) : ℤ)) ^ (2 * M) - (i : ℤ) ^ (2 * M) := by
    intro i hi
    have : (((p * b - i : ℕ) : ℤ)) ^ (2 * M) = (-(((p * b - i : ℕ) : ℤ))) ^ (2 * M) := by
      rw [pow_mul, pow_mul, neg_sq]
    rw [this]
    refine dvd_trans hpe (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _))
    rw [Nat.cast_sub (hmem i hi)]; exact ⟨-1, by ring⟩
  have hB : ∀ i ∈ U.filter (fun i => 2 * i < p * b),
      (p : ℤ) ^ e ∣ (((i * (p * b - i) : ℕ) : ℤ)) ^ M - (-1) ^ M * (i : ℤ) ^ (2 * M) := by
    intro i hi
    have : (-1 : ℤ) ^ M * (i : ℤ) ^ (2 * M) = (-((i : ℤ) ^ 2)) ^ M := by rw [neg_pow ((i : ℤ) ^ 2), pow_mul]
    rw [this]
    refine dvd_trans hpe (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _))
    push_cast [Nat.cast_sub (hmem i hi)]; exact ⟨i, by ring⟩
  have h2S : (p : ℤ) ^ e ∣ 2 * ∑ i ∈ U.filter (fun i => 2 * i < p * b), (i : ℤ) ^ (2 * M) := by
    have : 2 * ∑ i ∈ U.filter (fun i => 2 * i < p * b), (i : ℤ) ^ (2 * M) =
        (∑ i ∈ U.filter (fun i => 2 * i < p * b), (i : ℤ) ^ (2 * M) +
          ∑ i ∈ U.filter (fun i => 2 * i < p * b), (((p * b - i : ℕ) : ℤ)) ^ (2 * M)) -
        ∑ i ∈ U.filter (fun i => 2 * i < p * b), ((((p * b - i : ℕ) : ℤ)) ^ (2 * M) - (i : ℤ) ^ (2 * M)) := by
      rw [sum_sub_distrib]; ring
    rw [this]; exact dvd_sub hfull (dvd_sum hA)
  have hS : (p : ℤ) ^ e ∣ ∑ i ∈ U.filter (fun i => 2 * i < p * b), (i : ℤ) ^ (2 * M) := by
    have hc : IsCoprime ((p : ℤ) ^ e) 2 := by
      apply IsCoprime.pow_left
      have := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
      exact_mod_cast this
    exact hc.dvd_of_dvd_mul_left h2S
  have : ∑ i ∈ U.filter (fun i => 2 * i < p * b), (((i * (p * b - i) : ℕ) : ℤ)) ^ M =
      ∑ i ∈ U.filter (fun i => 2 * i < p * b), ((((i * (p * b - i) : ℕ) : ℤ)) ^ M - (-1) ^ M * (i : ℤ) ^ (2 * M)) +
        (-1) ^ M * ∑ i ∈ U.filter (fun i => 2 * i < p * b), (i : ℤ) ^ (2 * M) := by
    rw [sum_sub_distrib, mul_sum]; ring
  rw [this]; exact dvd_add (dvd_sum hB) (dvd_mul_of_dvd_right hS _)

theorem tail (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (b e k : ℕ) (hb : p ^ e ∣ b) (hk : 3 ≤ k) :
    (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (C ((i * (p * b - i) : ℕ) : ℤ) + C ((p : ℤ) ^ 2) * X)).coeff k := by
  have hcomp : ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (C ((i * (p * b - i) : ℕ) : ℤ) + C ((p : ℤ) ^ 2) * X) =
      (∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        (X + C ((i * (p * b - i) : ℕ) : ℤ))).comp (C ((p : ℤ) ^ 2) * X) := by
    rw [Polynomial.prod_comp]; apply prod_congr rfl; intro i _
    rw [add_comp, X_comp, C_comp, add_comm]
  rw [hcomp, comp_C_mul_X_coeff]
  set φ := ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        (X + C ((i * (p * b - i) : ℕ) : ℤ)) with hφ
  -- p^e divides k * coefficient k
  have hkφ : (p : ℤ) ^ e ∣ φ.coeff k * k := by
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have ht : 0 < Nat.totient (p ^ e) := Nat.totient_pos.2 (pow_pos hp.pos _)
    have hcop : ∀ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        Nat.Coprime (i * (p * b - i)) (p ^ e) := by
      intro i hi
      simp only [mem_filter, mem_range] at hi
      have hs : ¬ p ∣ p * b - i := by
        intro hd
        have := Nat.dvd_sub (dvd_mul_right p b) hd
        rw [Nat.sub_sub_self hi.1.le] at this
        exact hi.2.1 this
      apply Nat.Coprime.pow_right
      exact Nat.Coprime.mul (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).2 hi.2.1))
        (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).2 hs))
    have hwv : ∀ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        ((i * (p * b - i) : ℕ) : ZMod (p ^ e)) * ((i * (p * b - i) : ℕ) : ZMod (p ^ e)) ^ (Nat.totient (p ^ e) - 1) = 1 := by
      intro i hi
      rw [← pow_succ', Nat.sub_add_cancel ht]
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient (hcop i hi))
      rw [Nat.cast_pow, Nat.cast_one] at this
      exact this
    have hP : ∀ j, ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        (((i * (p * b - i) : ℕ) : ZMod (p ^ e)) ^ (Nat.totient (p ^ e) - 1)) ^ (j + 1) = 0 := by
      intro j
      have h := half_pow_dvd p b e hp h5 hb ((Nat.totient (p ^ e) - 1) * (j + 1))
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        (((i * (p * b - i) : ℕ) : ℤ)) ^ ((Nat.totient (p ^ e) - 1) * (j + 1))) (p ^ e)).2 (by rw [Nat.cast_pow]; exact h)
      simp_rw [← pow_mul]
      push_cast at h' ⊢
      exact h'
    have hD := deriv_prod_zero ((range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b))
      (fun i => ((i * (p * b - i) : ℕ) : ZMod (p ^ e)))
      (fun i => ((i * (p * b - i) : ℕ) : ZMod (p ^ e)) ^ (Nat.totient (p ^ e) - 1)) hwv hP
    have hmap : map (Int.castRingHom (ZMod (p ^ e))) φ =
        ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (X + C (((i * (p * b - i) : ℕ) : ZMod (p ^ e)))) := by
      rw [hφ, Polynomial.map_prod]; apply prod_congr rfl; intro i _; simp
    have hc := congrArg (fun P => P.coeff (k - 1)) hD
    simp only [← hmap, coeff_derivative, coeff_map, coeff_zero] at hc
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hc
    have : ((φ.coeff k * k : ℤ) : ZMod (p ^ e)) = 0 := by
      push_cast
      have hk1 : ((k - 1 : ℕ) : ZMod (p ^ e)) + 1 = (k : ZMod (p ^ e)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
      rw [← hk1]; simpa using hc
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).1 this
    exact_mod_cast this
  obtain ⟨v, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) p hp.ne_one
  have hcop2 : IsCoprime ((p : ℤ) ^ e) (k' : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left e ((hp.coprime_iff_not_dvd).2 hk'))
    exact_mod_cast this
  have h1 : (p : ℤ) ^ e ∣ φ.coeff k * (p : ℤ) ^ v := by
    have : φ.coeff k * (k : ℤ) = (φ.coeff k * (p : ℤ) ^ v) * k' := by rw [hkk]; push_cast; ring
    rw [this] at hkφ; exact hcop2.dvd_of_dvd_mul_right hkφ
  have hv : v + 6 ≤ 2 * k := by
    have hk0 : k' ≠ 0 := by rintro rfl; simp at hkk; omega
    have hpv : p ^ v ≤ k := by rw [hkk]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
    rcases Nat.eq_zero_or_pos v with h0 | hvpos
    · omega
    · have h1 : v < p ^ v := Nat.lt_pow_self (by omega)
      have h2 : p ≤ p ^ v := Nat.le_self_pow (by omega) p
      omega
  have hpow : ((p : ℤ) ^ 2) ^ k = (p : ℤ) ^ v * (p : ℤ) ^ (2 * k - v) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow, ← mul_assoc]
  have : (p : ℤ) ^ (e + 6) ∣ (p : ℤ) ^ e * (p : ℤ) ^ (2 * k - v) := by
    rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  exact dvd_trans this (mul_dvd_mul_right h1 _)

/- H2 of the block-lemma reduction (BlockLemma_R1 / BlockLemma_R1HP), word for word. -/
theorem H2_holds : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e k : ℕ, p ^ e ∣ b → 3 ≤ k →
    (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff k :=
  fun p hp h5 b e k hb hk => tail p hp h5 b e k hb hk

theorem pair_prod (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (x : ℤ) :
    ∏ m ∈ range (p * b), (if p ∣ m then (1 : ℤ) else x + m) =
      ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
        (((i * (p * b - i) : ℕ) : ℤ) + x * (x + ((p * b : ℕ) : ℤ))) := by
  set U := (range (p * b)).filter (fun i => ¬ p ∣ i) with hU
  have e1 : ∏ m ∈ range (p * b), (if p ∣ m then (1 : ℤ) else x + m) = ∏ i ∈ U, (x + i) := by
    rw [hU, prod_filter]
    apply prod_congr rfl
    intro m _
    by_cases h : p ∣ m <;> simp [h]
  have e2 : (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b) =
      U.filter (fun i => 2 * i < p * b) := by
    rw [hU, filter_filter]
  rw [e1, e2, ← prod_filter_mul_prod_filter_not U (fun i => 2 * i < p * b)]
  have hpb : p ∣ p * b := dvd_mul_right p b
  have h2 : ∀ i, ¬ p ∣ i → 2 * i ≠ p * b := by
    intro i hi h
    have : p ∣ 2 * i := h ▸ hpb
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'; omega
    · exact hi h'
  have hsub : ∀ i, i < p * b → ¬ p ∣ i → ¬ p ∣ p * b - i := by
    intro i hi hpi hd
    have := Nat.dvd_sub hpb hd
    rw [Nat.sub_sub_self hi.le] at this
    exact hpi this
  have hpos : ∀ i, ¬ p ∣ i → 0 < i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (dvd_zero p) hi
    · exact h
  have hrefl : ∏ i ∈ U.filter (fun i => ¬ 2 * i < p * b), (x + i) =
      ∏ i ∈ U.filter (fun i => 2 * i < p * b), (x + ((p * b - i : ℕ) : ℤ)) := by
    have key1 : ∀ i ∈ U.filter (fun i => ¬ 2 * i < p * b),
        p * b - i ∈ U.filter (fun i => 2 * i < p * b) := by
      intro i hi
      simp only [hU, mem_filter, mem_range] at hi ⊢
      have := h2 i hi.1.2
      have := hpos i hi.1.2
      refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
    have key2 : ∀ i ∈ U.filter (fun i => 2 * i < p * b),
        p * b - i ∈ U.filter (fun i => ¬ 2 * i < p * b) := by
      intro i hi
      simp only [hU, mem_filter, mem_range] at hi ⊢
      have := hpos i hi.1.2
      refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
    refine prod_nbij' (fun i => p * b - i) (fun i => p * b - i) key1 key2 ?_ ?_ ?_
    · intro i hi
      simp only [hU, mem_filter, mem_range] at hi
      show p * b - (p * b - i) = i
      omega
    · intro i hi
      simp only [hU, mem_filter, mem_range] at hi
      show p * b - (p * b - i) = i
      omega
    · intro i hi
      simp only [hU, mem_filter, mem_range] at hi
      have : p * b - (p * b - i) = i := by omega
      simp only [this]
  rw [hrefl, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [hU, mem_filter, mem_range] at hi
  have hi' : i ≤ p * b := hi.1.1.le
  push_cast [Nat.cast_sub hi']
  ring

theorem F_split (p a b : ℕ) :
    ((∏ m ∈ range (p * (a + b)), (if p ∣ m then 1 else m) : ℕ) : ℤ) =
      ((∏ m ∈ range (p * a), (if p ∣ m then 1 else m) : ℕ) : ℤ) *
        ∏ m ∈ range (p * b), (if p ∣ m then (1 : ℤ) else ((p * a : ℕ) : ℤ) + m) := by
  rw [Nat.mul_add, prod_range_add, Nat.cast_mul]
  congr 1
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro m _
  have e : p ∣ p * a + m ↔ p ∣ m := (Nat.dvd_add_right (dvd_mul_right p a))
  by_cases h : p ∣ m <;> simp [h, e]

theorem F_cast (p b : ℕ) :
    ((∏ m ∈ range (p * b), (if p ∣ m then 1 else m) : ℕ) : ℤ) =
      ∏ m ∈ range (p * b), (if p ∣ m then (1 : ℤ) else 0 + m) := by
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro m _
  by_cases h : p ∣ m <;> simp [h]

theorem eval_psi (p b : ℕ) (z : ℤ) :
    (∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).eval z =
    ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (((i * (p * b - i) : ℕ) : ℤ) + (p : ℤ) ^ 2 * z) := by
  rw [Polynomial.eval_prod]
  apply prod_congr rfl
  intro i _
  simp

theorem eval_split (P : Polynomial ℤ) (z : ℤ) :
    P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 +
      ∑ x ∈ range P.natDegree, P.coeff (3 + x) * z ^ (3 + x) := by
  rw [Polynomial.eval_eq_sum_range' (n := 3 + P.natDegree) (by omega), sum_range_add]
  simp [sum_range_succ]

theorem split_pow (p e m n : ℕ) (hp : p.Prime) (h : p ^ e ∣ m * n) :
    ∃ e1 e2, e1 + e2 = e ∧ p ^ e1 ∣ m ∧ p ^ e2 ∣ n := by
  obtain ⟨y, w, hy, hw, hyw⟩ := Nat.dvd_mul.1 h
  obtain ⟨e1, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro w hyw)
  obtain ⟨e2, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ hyw)
  refine ⟨e1, e2, ?_, hy, hw⟩
  rw [← pow_add] at hyw
  exact Nat.pow_right_injective hp.two_le hyw


theorem glue (h1 : ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧
    ∀ b e : ℕ, p ^ e ∣ b →
      (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff 1 -
        ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (l * b + u * (b : ℤ) ^ 3) ∧
      (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff 2 -
        ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (u * b))
    (h2 : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e k : ℕ, p ^ e ∣ b → 3 ≤ k →
    (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff k) :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧ ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) → (p : ℤ) ^ (e + 6) ∣ ((∏ i ∈ Finset.range (p * (a + b)), (if p ∣ i then 1 else i) : ℕ) : ℤ) - ((∏ i ∈ Finset.range (p * a), (if p ∣ i then 1 else i) : ℕ) : ℤ) * ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (1 + l * ((a * b * (a + b) : ℕ) : ℤ) + u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ))) := by
  intro p hp h5
  obtain ⟨l, u, hl, hu, hK⟩ := h1 p hp h5
  refine ⟨l, u, hl, hu, ?_⟩
  intro a b e hdiv
  have hdiv' : p ^ e ∣ b * (a * (a + b)) := by
    rwa [show b * (a * (a + b)) = a * b * (a + b) by ring]
  obtain ⟨e1, e2, he, hb, hz⟩ := split_pow p e b (a * (a + b)) hp hdiv'
  set P := ∏ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X) with hP
  set Fa := ((∏ m ∈ range (p * a), (if p ∣ m then 1 else m) : ℕ) : ℤ) with hFa
  set Fb := ((∏ m ∈ range (p * b), (if p ∣ m then 1 else m) : ℕ) : ℤ) with hFb
  set z : ℤ := ((a * (a + b) : ℕ) : ℤ) with hzdef
  have hFab : ((∏ m ∈ range (p * (a + b)), (if p ∣ m then 1 else m) : ℕ) : ℤ) = Fa * P.eval z := by
    rw [F_split, hP, eval_psi, pair_prod p b hp h5]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [hzdef]
    push_cast
    ring
  have hP0 : P.coeff 0 = Fb := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP, eval_psi, hFb, F_cast, pair_prod p b hp h5]
    apply prod_congr rfl
    intro i _
    ring
  obtain ⟨k1, k2⟩ := hK b e1 hb
  have hz' : (p : ℤ) ^ e2 ∣ z := by
    rw [hzdef]; exact_mod_cast Int.natCast_dvd_natCast.2 hz
  have hpow : (p : ℤ) ^ (e + 6) = (p : ℤ) ^ (e1 + 6) * (p : ℤ) ^ e2 := by
    rw [← pow_add]; congr 1; omega
  have hA : ((a * b * (a + b) : ℕ) : ℤ) = (b : ℤ) * z := by rw [hzdef]; push_cast; ring
  have hs : ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ) = z + (b : ℤ) ^ 2 := by rw [hzdef]; push_cast; ring
  rw [hFab, hA, hs, eval_split P z, hP0]
  have e3 : Fa * (Fb + P.coeff 1 * z + P.coeff 2 * z ^ 2 +
        ∑ x ∈ range P.natDegree, P.coeff (3 + x) * z ^ (3 + x)) -
      Fa * Fb * (1 + l * ((b : ℤ) * z) + u * ((b : ℤ) * z) * (z + (b : ℤ) ^ 2)) =
      Fa * ((P.coeff 1 - Fb * (l * b + u * (b : ℤ) ^ 3)) * z +
        (P.coeff 2 - Fb * (u * b)) * z * z +
        ∑ x ∈ range P.natDegree, P.coeff (3 + x) * z ^ (3 + x)) := by ring
  rw [e3, hpow]
  apply Dvd.dvd.mul_left
  refine dvd_add (dvd_add (mul_dvd_mul k1 hz') (Dvd.dvd.mul_right (mul_dvd_mul k2 hz') _)) ?_
  apply Finset.dvd_sum
  intro x _
  exact mul_dvd_mul (h2 p hp h5 b e1 (3 + x) hb (by omega)) (dvd_pow hz' (by omega))


theorem refl_sum {M : Type*} [AddCommMonoid M] (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (f : ℕ → M) :
    ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), f i =
      ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), (f i + f (p * b - i)) := by
  set U := (range (p * b)).filter (fun i => ¬ p ∣ i) with hU
  have e2 : (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b) =
      U.filter (fun i => 2 * i < p * b) := by
    rw [hU, filter_filter]
  rw [e2, ← sum_filter_add_sum_filter_not U (fun i => 2 * i < p * b), sum_add_distrib]
  congr 1
  have hpb : p ∣ p * b := dvd_mul_right p b
  have h2 : ∀ i, ¬ p ∣ i → 2 * i ≠ p * b := by
    intro i hi h
    have : p ∣ 2 * i := h ▸ hpb
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'; omega
    · exact hi h'
  have hsub : ∀ i, i < p * b → ¬ p ∣ i → ¬ p ∣ p * b - i := by
    intro i hi hpi hd
    have := Nat.dvd_sub hpb hd
    rw [Nat.sub_sub_self hi.le] at this
    exact hpi this
  have hpos : ∀ i, ¬ p ∣ i → 0 < i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact absurd (dvd_zero p) hi
    · exact h
  have key1 : ∀ i ∈ U.filter (fun i => ¬ 2 * i < p * b),
      p * b - i ∈ U.filter (fun i => 2 * i < p * b) := by
    intro i hi
    simp only [hU, mem_filter, mem_range] at hi ⊢
    have := h2 i hi.1.2
    have := hpos i hi.1.2
    refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
  have key2 : ∀ i ∈ U.filter (fun i => 2 * i < p * b),
      p * b - i ∈ U.filter (fun i => ¬ 2 * i < p * b) := by
    intro i hi
    simp only [hU, mem_filter, mem_range] at hi ⊢
    have := hpos i hi.1.2
    refine ⟨⟨by omega, hsub i hi.1.1 hi.1.2⟩, by omega⟩
  symm
  refine sum_nbij' (fun i => p * b - i) (fun i => p * b - i) key2 key1 ?_ ?_ ?_
  · intro i hi
    simp only [hU, mem_filter, mem_range] at hi
    show p * b - (p * b - i) = i
    omega
  · intro i hi
    simp only [hU, mem_filter, mem_range] at hi
    show p * b - (p * b - i) = i
    omega
  · intro i hi
    rfl

theorem coef_ind {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (w v : ι → R) (r : R)
    (hwv : ∀ i ∈ s, w i * v i = 1) :
    (∏ i ∈ s, (C (w i) + C r * X)).coeff 0 = ∏ i ∈ s, w i ∧
    (∏ i ∈ s, (C (w i) + C r * X)).coeff 1 = r * (∏ i ∈ s, w i) * ∑ i ∈ s, v i ∧
    2 * (∏ i ∈ s, (C (w i) + C r * X)).coeff 2 =
      r ^ 2 * (∏ i ∈ s, w i) * ((∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun i hi => hwv i (mem_insert_of_mem hi))
    have hw := hwv a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, sum_insert ha]
    generalize hQ : ∏ i ∈ s, (C (w i) + C r * X) = Q at h0 h1 h2
    have cn : ∀ n, ((C (w a) + C r * X) * Q).coeff (n + 1) =
        w a * Q.coeff (n + 1) + r * Q.coeff n := by
      intro n
      rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    have c0 : ((C (w a) + C r * X) * Q).coeff 0 = w a * Q.coeff 0 := by
      rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [c0, h0]
    · rw [cn 0, h1, h0]
      linear_combination (-(r * ∏ i ∈ s, w i)) * hw
    · rw [cn 1, show (1 + 1 : ℕ) = 2 by norm_num]
      linear_combination (w a) * h2 + (2 * r) * h1 +
        (-(2 * r ^ 2 * (∏ i ∈ s, w i) * ∑ i ∈ s, v i)) * hw

theorem cast_inv {m n : ℕ} (h : m ∣ n) (i : ℕ) (hc : Nat.Coprime i n) :
    ZMod.castHom h (ZMod m) ((i : ZMod n)⁻¹) = ((i : ZMod m))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one i hc
  have h2 := congrArg (ZMod.castHom h (ZMod m)) h1
  rw [map_mul, map_natCast, map_one] at h2
  exact (ZMod.inv_eq_of_mul_eq_one m _ _ h2).symm

theorem cast_S {m n : ℕ} (h : m ∣ n) (s : Finset ℕ) (hs : ∀ i ∈ s, Nat.Coprime i n) (k : ℕ) :
    ZMod.castHom h (ZMod m) (∑ i ∈ s, ((i : ZMod n)⁻¹) ^ k) = ∑ i ∈ s, ((i : ZMod m)⁻¹) ^ k := by
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_pow, cast_inv h i (hs i hi)]

theorem cop (p n i : ℕ) (hp : p.Prime) (hi : ¬ p ∣ i) : Nat.Coprime i (p ^ n) :=
  Nat.Coprime.pow_right n (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hi))

theorem cancel (n c : ℕ) (hc : Nat.Coprime c n) (x : ZMod n) (h : (c : ZMod n) * x = 0) :
    x = 0 := by
  have h1 := ZMod.coe_mul_inv_eq_one c hc
  calc x = ((c : ZMod n)⁻¹ * c) * x := by rw [mul_comm ((c : ZMod n)⁻¹), h1, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

theorem s2p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  rw [sum_filter]
  have : ∀ i ∈ range p, (if ¬ p ∣ i then ((i : ZMod p)⁻¹) ^ 2 else 0) =
      ((i : ZMod p)⁻¹) ^ 2 := by
    intro i _
    by_cases h : p ∣ i
    · rw [if_neg (not_not.2 h), (ZMod.natCast_eq_zero_iff i p).2 h]
      simp
    · rw [if_pos h]
  rw [sum_congr rfl this, rsum p (fun x => x⁻¹ ^ 2)]
  rw [show (∑ x : ZMod p, x⁻¹ ^ 2) = ∑ x : ZMod p, (Equiv.inv (ZMod p) x) ^ 2 from rfl,
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ 2)]
  exact psum p 2 (by norm_num) (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)

theorem pair_id {R : Type*} [CommRing R] (a c i j N : R) (h1 : a * i = 1) (h2 : c * j = 1)
    (h3 : i + j = N) :
    a ^ 2 + c ^ 2 = N ^ 2 * (a * c) ^ 2 - 2 * (a * c) ∧
    a ^ 4 + c ^ 4 = N ^ 4 * (a * c) ^ 4 - 4 * N ^ 2 * (a * c) ^ 3 + 2 * (a * c) ^ 2 := by
  have hs : a + c = N * (a * c) := by
    linear_combination (-c) * h1 + (-a) * h2 + (a * c) * h3
  have hsq : a ^ 2 + c ^ 2 = N ^ 2 * (a * c) ^ 2 - 2 * (a * c) := by
    linear_combination (a + c + N * (a * c)) * hs
  refine ⟨hsq, ?_⟩
  linear_combination (a ^ 2 + c ^ 2 + N ^ 2 * (a * c) ^ 2 - 2 * (a * c)) * hsq

theorem alg {R : Type*} [CommRing R] (q Q β P1 P2 P3 P4 S2b S4b s2 s4 t L U cA cB cL cU : R)
    (hq : Q * q ^ 6 = 0) (e1 : 2 * P1 = (Q * q * β) ^ 2 * P2 - S2b)
    (e2 : S4b = 2 * P2 - 4 * (Q * q * β) ^ 2 * P3 + (Q * q * β) ^ 4 * P4)
    (hA : S2b = Q * β * s2 + q ^ 2 * s4 * ((Q * β) ^ 3 - Q * β) + Q * q ^ 4 * cA)
    (hB : S4b = Q * β * s4 + Q * q ^ 2 * cB)
    (hL : 2 * L + s2 - q ^ 2 * s4 = q ^ 4 * cL) (hU : 4 * U + s4 = q ^ 2 * cU)
    (hs2 : s2 = q * t) :
    4 * (q ^ 2 * P1 - (q ^ 2 * L * (Q * β) + q ^ 4 * U * (Q * β) ^ 3)) = 0 ∧
    16 * (q ^ 4 * (P1 ^ 2 - P2) - 2 * (q ^ 4 * U * (Q * β))) = 0 := by
  have hP1 : 4 * q ^ 2 * P1 = -q ^ 4 * Q ^ 3 * β ^ 3 * s4 - 2 * q ^ 2 * Q * β * (s2 - q ^ 2 * s4) := by
    linear_combination (2 * q ^ 2) * e1 - (q ^ 2 * (Q * q * β) ^ 2) * e2 +
      (q ^ 2 * (Q * q * β) ^ 2) * hB - (2 * q ^ 2) * hA +
      (Q ^ 2 * β ^ 2 * cB + 4 * Q ^ 3 * β ^ 4 * P3 - q ^ 2 * Q ^ 5 * β ^ 6 * P4 - 2 * cA) * hq
  constructor
  · linear_combination hP1 - (2 * q ^ 2 * Q * β) * hL - (q ^ 4 * Q ^ 3 * β ^ 3) * hU -
      (2 * β * cL + Q ^ 2 * β ^ 3 * cU) * hq
  · set E := -q * Q ^ 2 * β ^ 2 * s4 - 2 * (t - q * s4) with hE
    have hP1' : 4 * q ^ 2 * P1 = q ^ 3 * Q * β * E := by
      rw [hE]; linear_combination hP1 - (2 * q ^ 2 * Q * β) * hs2
    linear_combination (4 * q ^ 2 * P1 + q ^ 3 * Q * β * E) * hP1' + (8 * q ^ 4) * e2 -
      (8 * q ^ 4) * hB - (8 * q ^ 4 * Q * β) * hU +
      (Q * β ^ 2 * E ^ 2 - 8 * cB - 32 * Q * β ^ 2 * P3 + 8 * Q ^ 3 * q ^ 2 * β ^ 4 * P4 -
        8 * β * cU) * hq

theorem sum_ids (p b n : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (v : ℕ → ZMod (p ^ n))
    (hv : ∀ i, v i = (i : ZMod (p ^ n))⁻¹ * ((p * b - i : ℕ) : ZMod (p ^ n))⁻¹) :
    2 * ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), v i =
      ((p * b : ℕ) : ZMod (p ^ n)) ^ 2 *
        ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), v i ^ 2 -
      ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ n))⁻¹) ^ 2 ∧
    ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ n))⁻¹) ^ 4 =
      2 * ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), v i ^ 2 -
      4 * ((p * b : ℕ) : ZMod (p ^ n)) ^ 2 *
        ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), v i ^ 3 +
      ((p * b : ℕ) : ZMod (p ^ n)) ^ 4 *
        ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b), v i ^ 4 ∧
    ∀ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      ((i * (p * b - i) : ℕ) : ZMod (p ^ n)) * v i = 1 := by
  have hpb : p ∣ p * b := dvd_mul_right p b
  have key : ∀ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
      (i : ZMod (p ^ n))⁻¹ * (i : ZMod (p ^ n)) = 1 ∧
      ((p * b - i : ℕ) : ZMod (p ^ n))⁻¹ * ((p * b - i : ℕ) : ZMod (p ^ n)) = 1 ∧
      (i : ZMod (p ^ n)) + ((p * b - i : ℕ) : ZMod (p ^ n)) = ((p * b : ℕ) : ZMod (p ^ n)) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi
    have hsub : ¬ p ∣ p * b - i := by
      intro hd
      have := Nat.dvd_sub hpb hd
      rw [Nat.sub_sub_self hi.1.le] at this
      exact hi.2.1 this
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one i (cop p n i hp hi.2.1)
    · rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ (cop p n _ hp hsub)
    · rw [← Nat.cast_add, Nat.add_sub_cancel' hi.1.le]
  rw [refl_sum p b hp h5 (fun i => ((i : ZMod (p ^ n))⁻¹) ^ 2),
    refl_sum p b hp h5 (fun i => ((i : ZMod (p ^ n))⁻¹) ^ 4)]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨k1, k2, k3⟩ := key i hi
    have := (pair_id _ _ _ _ _ k1 k2 k3).1
    rw [hv]
    linear_combination this
  · rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨k1, k2, k3⟩ := key i hi
    have := (pair_id _ _ _ _ _ k1 k2 k3).2
    rw [hv]
    linear_combination this
  · intro i hi
    obtain ⟨k1, k2, k3⟩ := key i hi
    rw [hv, Nat.cast_mul]
    linear_combination (i : ZMod (p ^ n))⁻¹ * (i : ZMod (p ^ n)) * k2 + k1


theorem coef_of_AB (hA : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e : ℕ, p ^ e ∣ b →
  ∑ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 2 =
    (b : ZMod (p ^ (e + 4))) *
      ∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 2 +
    (p : ZMod (p ^ (e + 4))) ^ 2 *
      (∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 4) *
      ((b : ZMod (p ^ (e + 4))) ^ 3 - b))
    (hB : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e : ℕ, p ^ e ∣ b →
  ∑ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 2)))⁻¹) ^ 4 =
    (b : ZMod (p ^ (e + 2))) *
      ∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 2)))⁻¹) ^ 4) : ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧
    ∀ b e : ℕ, p ^ e ∣ b →
      (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff 1 -
        ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (l * b + u * (b : ℤ) ^ 3) ∧
      (p : ℤ) ^ (e + 6) ∣ (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff 2 -
        ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (u * b) := by
  intro p hp h5
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c2 : ∀ k n, Nat.Coprime (2 ^ k) (p ^ n) := fun k n => Nat.Coprime.pow k n h2p
  have hS : ∀ n m, ∀ i ∈ (range m).filter (fun i => ¬ p ∣ i), Nat.Coprime i (p ^ n) :=
    fun n m i hi => cop p n i hp (mem_filter.1 hi).2
  have : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set s4p : ZMod (p ^ 2) :=
    ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 2))⁻¹) ^ 4 with hs4p
  set s2q : ZMod (p ^ 4) :=
    ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 4))⁻¹) ^ 2 with hs2q
  set s4q : ZMod (p ^ 4) :=
    ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 4))⁻¹) ^ 4 with hs4q
  set y : ZMod (p ^ 4) :=
    -(s2q - (p : ZMod (p ^ 4)) ^ 2 * s4q) * ((2 ^ 1 : ℕ) : ZMod (p ^ 4))⁻¹ with hy
  set z : ZMod (p ^ 2) := -s4p * ((2 ^ 2 : ℕ) : ZMod (p ^ 2))⁻¹ with hz
  have hy2 : ((2 ^ 1 : ℕ) : ZMod (p ^ 4)) * y = -(s2q - (p : ZMod (p ^ 4)) ^ 2 * s4q) := by
    have := ZMod.coe_mul_inv_eq_one _ (c2 1 4)
    rw [hy]
    linear_combination (-(s2q - (p : ZMod (p ^ 4)) ^ 2 * s4q)) * this
  have hz4 : ((2 ^ 2 : ℕ) : ZMod (p ^ 2)) * z = -s4p := by
    have := ZMod.coe_mul_inv_eq_one _ (c2 2 2)
    rw [hz]
    linear_combination (-s4p) * this
  refine ⟨(p : ℤ) ^ 2 * (y.val : ℤ), (p : ℤ) ^ 4 * (z.val : ℤ), ?_, dvd_mul_right _ _, ?_⟩
  · rw [pow_succ]
    apply mul_dvd_mul_left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    have h1 : (((y.val : ℕ) : ℤ) : ZMod p) =
        ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p) y := by
      rw [Int.cast_natCast, ← map_natCast (ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0))
        (ZMod p)), ZMod.natCast_zmod_val]
    rw [h1]
    apply cancel p (2 ^ 1) (Nat.Coprime.pow_left 1 h2p)
    rw [← map_natCast (ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p)) (2 ^ 1),
      ← map_mul, hy2, map_neg, map_sub, map_mul, map_pow, map_natCast, ZMod.natCast_self, hs2q,
      cast_S _ _ (hS 4 p) 2, s2p p hp h5]
    simp
  · intro b e hbe
    obtain ⟨β, hβ⟩ := hbe
    have : NeZero (p ^ (e + 6)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have key : ∀ x : ℤ, ((x : ZMod (p ^ (e + 6))) = 0) → (p : ℤ) ^ (e + 6) ∣ x := by
      intro x hx
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd x (p ^ (e + 6))).1 hx
      rwa [Nat.cast_pow] at this
    have hq : (p : ZMod (p ^ (e + 6))) ^ e * (p : ZMod (p ^ (e + 6))) ^ 6 = 0 := by
      rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
    have hbR : ((b : ℕ) : ZMod (p ^ (e + 6))) = (p : ZMod (p ^ (e + 6))) ^ e * β := by
      rw [hβ]; push_cast; ring
    have hNR : ((p * b : ℕ) : ZMod (p ^ (e + 6))) =
        (p : ZMod (p ^ (e + 6))) ^ e * (p : ZMod (p ^ (e + 6))) * β := by
      rw [hβ]; push_cast; ring
    obtain ⟨e1, e2, hwv⟩ := sum_ids p b (e + 6) hp h5
      (fun i => (i : ZMod (p ^ (e + 6)))⁻¹ * ((p * b - i : ℕ) : ZMod (p ^ (e + 6)))⁻¹)
      (fun i => rfl)
    rw [hNR] at e1 e2
    -- HA lifted
    obtain ⟨cA, hcA⟩ := liftk p (e + 4) (e + 6) hp (by omega)
      (∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 2 -
        ((b : ZMod (p ^ (e + 6))) *
          ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 2 +
        (p : ZMod (p ^ (e + 6))) ^ 2 *
          (∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4) *
          ((b : ZMod (p ^ (e + 6))) ^ 3 - b)))
      (by
        simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
        rw [cast_S _ _ (hS (e + 6) (p * b)), cast_S _ _ (hS (e + 6) p),
          cast_S _ _ (hS (e + 6) p), sub_eq_zero]
        exact hA p hp h5 b e ⟨β, hβ⟩)
    obtain ⟨cB, hcB⟩ := liftk p (e + 2) (e + 6) hp (by omega)
      (∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4 -
        (b : ZMod (p ^ (e + 6))) *
          ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4)
      (by
        simp only [map_sub, map_mul, map_natCast]
        rw [cast_S _ _ (hS (e + 6) (p * b)), cast_S _ _ (hS (e + 6) p), sub_eq_zero]
        exact hB p hp h5 b e ⟨β, hβ⟩)
    obtain ⟨cL, hcL⟩ := liftk p 4 (e + 6) hp (by omega)
      (((2 ^ 1 : ℕ) : ZMod (p ^ (e + 6))) * ((y.val : ℕ) : ZMod (p ^ (e + 6))) +
        ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 2 -
        (p : ZMod (p ^ (e + 6))) ^ 2 *
          ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4)
      (by
        simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
        rw [cast_S _ _ (hS (e + 6) p), cast_S _ _ (hS (e + 6) p), ZMod.natCast_zmod_val, hy2,
          hs2q, hs4q]
        ring)
    obtain ⟨cU, hcU⟩ := liftk p 2 (e + 6) hp (by omega)
      (((2 ^ 2 : ℕ) : ZMod (p ^ (e + 6))) * ((z.val : ℕ) : ZMod (p ^ (e + 6))) +
        ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4)
      (by
        simp only [map_add, map_mul, map_natCast]
        rw [cast_S _ _ (hS (e + 6) p), ZMod.natCast_zmod_val, hz4, hs4p]
        ring)
    obtain ⟨t, ht⟩ := lift1 p (e + 6) hp (by omega)
      (∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 2)
      (by rw [cast_S _ _ (hS (e + 6) p)]; exact s2p p hp h5)
    rw [hbR, pow_add (p : ZMod (p ^ (e + 6))) e 4] at hcA
    rw [hbR, pow_add (p : ZMod (p ^ (e + 6))) e 2] at hcB
    push_cast at hcL hcU
    obtain ⟨g1, g2⟩ := alg (p : ZMod (p ^ (e + 6))) ((p : ZMod (p ^ (e + 6))) ^ e) (β : ZMod (p ^ (e + 6)))
      _ _ _ _ _ _
      (∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 2)
      (∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 6)))⁻¹) ^ 4) t
      ((y.val : ℕ) : ZMod (p ^ (e + 6))) ((z.val : ℕ) : ZMod (p ^ (e + 6))) cA cB cL cU hq e1 e2 (by linear_combination hcA) (by linear_combination hcB)
      (by linear_combination hcL) (by linear_combination hcU) ht
    -- the polynomial, cast to ZMod
    have hmap : ∀ k, (((∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ℤ) + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X)).coeff k
          : ℤ) : ZMod (p ^ (e + 6))) =
        (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          (Polynomial.C ((i * (p * b - i) : ℕ) : ZMod (p ^ (e + 6))) +
            Polynomial.C ((p : ZMod (p ^ (e + 6))) ^ 2) * Polynomial.X)).coeff k := by
      intro k
      rw [show ∀ P : Polynomial ℤ, ((P.coeff k : ℤ) : ZMod (p ^ (e + 6))) =
          (P.map (Int.castRingHom (ZMod (p ^ (e + 6))))).coeff k from fun P => by rw [coeff_map]; rfl,
        Polynomial.map_prod]
      congr 1
      apply prod_congr rfl
      intro i _
      simp
    obtain ⟨d0, d1, d2⟩ := coef_ind _ _ _ ((p : ZMod (p ^ (e + 6))) ^ 2) hwv
    have hFZ : ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) =
        ∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          ((i * (p * b - i) : ℕ) : ℤ) := by
      rw [F_cast,
        pair_prod p b hp h5 0]
      apply prod_congr rfl
      intro i _
      ring
    have hFR : ((((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ)) :
        ZMod (p ^ (e + 6))) = ∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          ((i * (p * b - i) : ℕ) : ZMod (p ^ (e + 6))) := by
      rw [hFZ, Int.cast_prod]
      simp only [Int.cast_natCast]
    refine ⟨key _ ?_, key _ ?_⟩
    · rw [Int.cast_sub, Int.cast_mul, hFR, hmap, d1]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [hbR]
      apply cancel _ (2 ^ 2) (c2 2 (e + 6))
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      linear_combination (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          ((i * (p * b - i) : ℕ) : ZMod (p ^ (e + 6)))) * g1
    · rw [Int.cast_sub, Int.cast_mul, hFR, hmap]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [hbR]
      apply cancel _ (2 ^ 5) (c2 5 (e + 6))
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      linear_combination 16 * d2 + (∏ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i ∧ 2 * i < p * b),
          ((i * (p * b - i) : ℕ) : ZMod (p ^ (e + 6)))) * g2


theorem sum_blocks {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N T : ℕ) :
    ∑ i ∈ range (N * T), g i = ∑ t ∈ range T, ∑ j ∈ range N, g (N * t + j) := by
  induction T with
  | zero => simp
  | succ T ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

theorem pn_zero (p n : ℕ) : (p : ZMod (p ^ n)) ^ n = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem skp (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) (hd : ¬ (p - 1) ∣ k) :
    ∑ i ∈ (range p).filter (fun i => ¬ p ∣ i), ((i : ZMod p)⁻¹) ^ k = 0 := by
  have := Fact.mk hp
  rw [sum_filter]
  have : ∀ i ∈ range p, (if ¬ p ∣ i then ((i : ZMod p)⁻¹) ^ k else 0) =
      ((i : ZMod p)⁻¹) ^ k := by
    intro i _
    by_cases h : p ∣ i
    · rw [if_neg (not_not.2 h), (ZMod.natCast_eq_zero_iff i p).2 h]
      simp [hk]
    · rw [if_pos h]
  rw [sum_congr rfl this, rsum p (fun x => x⁻¹ ^ k)]
  rw [show (∑ x : ZMod p, x⁻¹ ^ k) = ∑ x : ZMod p, (Equiv.inv (ZMod p) x) ^ k from rfl,
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ k)]
  exact psum p k hk hd

theorem tsum_p (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) (hd : ¬ (p - 1) ∣ k) :
    ∑ t ∈ range p, ((t : ℕ) : ZMod p) ^ k = 0 := by
  have := Fact.mk hp
  rw [rsum p (fun x => x ^ k)]
  exact psum p k hk hd

theorem s5zero (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod p)⁻¹) ^ 5 = 0 := by
  have := Fact.mk hp
  rw [refl_sum p b hp h5 (fun i => ((i : ZMod p)⁻¹) ^ 5)]
  apply sum_eq_zero
  intro i hi
  simp only [mem_filter, mem_range] at hi
  have e : ((p * b - i : ℕ) : ZMod p) = -(i : ZMod p) := by
    rw [Nat.cast_sub hi.1.le, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
  rw [e, inv_neg, Odd.neg_pow (by decide), add_neg_cancel]

theorem inv_exp {R : Type*} [CommRing R] (a c j x : R) (hj : a * j = 1) (hc : c * (j + x) = 1)
    (hx : x ^ 3 = 0) : c ^ 4 = a ^ 4 - 4 * x * a ^ 5 + 10 * x ^ 2 * a ^ 6 := by
  have h1 : c = a - a ^ 2 * x + a ^ 3 * x ^ 2 := by
    linear_combination (-c * (1 - a * x + a ^ 2 * x ^ 2)) * hj +
      (a - a ^ 2 * x + a ^ 3 * x ^ 2) * hc + (-c * a ^ 3) * hx
  rw [h1]
  linear_combination (a ^ 4 * (-12 * a ^ 3 + 6 * a ^ 4 * x) +
    a ^ 4 * (4 + (-a * x + a ^ 2 * x ^ 2)) * (-a + a ^ 2 * x) ^ 3) * hx

theorem block4 (p n N T : ℕ) (hp : p.Prime) (hN : p ∣ N) (hN3 : (N : ZMod (p ^ n)) ^ 3 = 0) :
    ∑ i ∈ (range (N * T)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ n))⁻¹) ^ 4 =
      (T : ZMod (p ^ n)) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 -
      4 * (N : ZMod (p ^ n)) * (∑ t ∈ range T, (t : ZMod (p ^ n))) *
        ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 +
      10 * (N : ZMod (p ^ n)) ^ 2 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 2) *
        ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
  rw [sum_filter, sum_blocks]
  have hd : ∀ t j, (p ∣ N * t + j ↔ p ∣ j) := fun t j =>
    Nat.dvd_add_right (dvd_mul_of_dvd_left hN t)
  have inner : ∀ t ∈ range T, (∑ j ∈ range N, if ¬ p ∣ N * t + j then
      (((N * t + j : ℕ) : ZMod (p ^ n))⁻¹) ^ 4 else 0) =
      ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 -
      4 * ((N : ZMod (p ^ n)) * t) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 +
      10 * ((N : ZMod (p ^ n)) * t) ^ 2 *
        ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
    intro t _
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : p ∣ j
    · rw [if_neg (by rw [hd]; exact not_not.2 hj), if_neg (not_not.2 hj)]
    · rw [if_pos (by rw [hd]; exact hj), if_pos hj]
      have hj1 : (j : ZMod (p ^ n))⁻¹ * (j : ZMod (p ^ n)) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one j (cop p n j hp hj)
      have hc1 : ((N * t + j : ℕ) : ZMod (p ^ n))⁻¹ * ((j : ZMod (p ^ n)) + (N : ZMod (p ^ n)) * t) = 1 := by
        have := ZMod.coe_mul_inv_eq_one (N * t + j) (cop p n _ hp (by rw [hd]; exact hj))
        rw [mul_comm]
        push_cast at this ⊢
        linear_combination this
      have hx : ((N : ZMod (p ^ n)) * t) ^ 3 = 0 := by rw [mul_pow, hN3, zero_mul]
      rw [inv_exp _ _ _ _ hj1 hc1 hx]
  rw [sum_congr rfl inner]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have e1 : ∑ t ∈ range T, 4 * ((N : ZMod (p ^ n)) * t) *
      ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 =
      4 * (N : ZMod (p ^ n)) * (∑ t ∈ range T, (t : ZMod (p ^ n))) *
        ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  have e2 : ∑ t ∈ range T, 10 * ((N : ZMod (p ^ n)) * t) ^ 2 *
      ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 =
      10 * (N : ZMod (p ^ n)) ^ 2 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 2) *
        ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  rw [e1, e2]

theorem HB_holds : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e : ℕ, p ^ e ∣ b →
  ∑ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 2)))⁻¹) ^ 4 =
    (b : ZMod (p ^ (e + 2))) *
      ∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 2)))⁻¹) ^ 4 := by
  intro p hp h5 b e hbe
  have hd1 : ¬ (p - 1) ∣ 1 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hd2 : ¬ (p - 1) ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hd5 : ¬ (p - 1) ∣ 5 := fun h => by
    rcases (Nat.dvd_prime (by norm_num)).1 h with hq | hq
    · omega
    · have h6 : p = 6 := by omega
      subst h6; norm_num at hp
  induction e generalizing b with
  | zero =>
    have hp3 : (p : ZMod (p ^ (0 + 2))) ^ 3 = 0 := by
      linear_combination (p : ZMod (p ^ (0 + 2))) * pn_zero p (0 + 2)
    rw [block4 p (0 + 2) p b hp (dvd_refl p) hp3]
    obtain ⟨c, hc⟩ := lift1 p (0 + 2) hp (by omega)
      (∑ j ∈ (range p).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 2)))⁻¹) ^ 5)
      (by rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2)]; exact skp p hp 5 (by norm_num) hd5)
    rw [hc]
    linear_combination (-4 * (∑ t ∈ range b, (t : ZMod (p ^ (0 + 2)))) * c +
      10 * (∑ t ∈ range b, (t : ZMod (p ^ (0 + 2))) ^ 2) *
        ∑ j ∈ (range p).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 2)))⁻¹) ^ 6) * pn_zero p (0 + 2)
  | succ e ih =>
    obtain ⟨β, rfl⟩ := hbe
    have hpn := pn_zero p (e + 1 + 2)
    have hbb : p * (p ^ (e + 1) * β) = (p * (p ^ e * β)) * p := by ring
    have hN3 : ((p * (p ^ e * β) : ℕ) : ZMod (p ^ (e + 1 + 2))) ^ 3 = 0 := by
      push_cast
      linear_combination ((p : ZMod (p ^ (e + 1 + 2))) ^ (2 * e) * (β : ZMod (p ^ (e + 1 + 2))) ^ 3) * hpn
    rw [hbb, block4 p (e + 1 + 2) (p * (p ^ e * β)) p hp (dvd_mul_right _ _) hN3]
    obtain ⟨c1, hc1⟩ := lift1 p (e + 1 + 2) hp (by omega) (∑ t ∈ range p, (t : ZMod (p ^ (e + 1 + 2))))
      (by
        rw [map_sum]
        simp only [map_natCast]
        have := tsum_p p hp 1 (by norm_num) hd1
        simpa using this)
    obtain ⟨c3, hc3⟩ := lift1 p (e + 1 + 2) hp (by omega) (∑ t ∈ range p, (t : ZMod (p ^ (e + 1 + 2))) ^ 2)
      (by
        rw [map_sum]
        simp only [map_pow, map_natCast]
        exact tsum_p p hp 2 (by norm_num) hd2)
    obtain ⟨c2, hc2⟩ := lift1 p (e + 1 + 2) hp (by omega)
      (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 2)))⁻¹) ^ 5)
      (by rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2)]; exact s5zero p _ hp h5)
    obtain ⟨c4, hc4⟩ := liftk p (e + 2) (e + 1 + 2) hp (by omega)
      (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 2)))⁻¹) ^ 4 -
        ((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 2))) *
          ∑ j ∈ (range p).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 2)))⁻¹) ^ 4)
      (by
        rw [map_sub, map_mul, map_natCast, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2),
          cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2), sub_eq_zero]
        exact ih (p ^ e * β) ⟨β, rfl⟩)
    rw [hc1, hc2, hc3]
    push_cast at hc4 ⊢
    linear_combination (p : ZMod (p ^ (e + 1 + 2))) * hc4 +
      (c4 - 4 * (β : ZMod (p ^ (e + 1 + 2))) * c1 * c2 +
        10 * (p : ZMod (p ^ (e + 1 + 2))) ^ e * (β : ZMod (p ^ (e + 1 + 2))) ^ 2 * c3 *
          ∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 2)))⁻¹) ^ 6) * hpn

theorem inv_exp2 {R : Type*} [CommRing R] (a c j x : R) (hj : a * j = 1) (hc : c * (j + x) = 1)
    (hx : x ^ 5 = 0) :
    c ^ 2 = a ^ 2 - 2 * x * a ^ 3 + 3 * x ^ 2 * a ^ 4 - 4 * x ^ 3 * a ^ 5 + 5 * x ^ 4 * a ^ 6 := by
  have h0 : c = a - a * c * x := by linear_combination (-c) * hj + a * hc
  have h1 : c = a - a ^ 2 * x + a ^ 3 * x ^ 2 - a ^ 4 * x ^ 3 + a ^ 5 * x ^ 4 := by
    linear_combination (1 - a * x + a ^ 2 * x ^ 2 - a ^ 3 * x ^ 3 + a ^ 4 * x ^ 4) * h0 +
      (-c * a ^ 5) * hx
  rw [h1]
  linear_combination (-4 * a ^ 7 + 3 * a ^ 8 * x - 2 * a ^ 9 * x ^ 2 + a ^ 10 * x ^ 3) * hx

theorem inv_exp3 {R : Type*} [CommRing R] (a c j x : R) (hj : a * j = 1) (hc : c * (j + x) = 1)
    (hx : x ^ 3 = 0) : c ^ 3 = a ^ 3 - 3 * x * a ^ 4 + 6 * x ^ 2 * a ^ 5 := by
  have h0 : c = a - a * c * x := by linear_combination (-c) * hj + a * hc
  have h1 : c = a - a ^ 2 * x + a ^ 3 * x ^ 2 := by
    linear_combination (1 - a * x + a ^ 2 * x ^ 2) * h0 + (-c * a ^ 3) * hx
  rw [h1]
  linear_combination (a ^ 6 * (-7 + 6 * a * x - 3 * a ^ 2 * x ^ 2 + a ^ 3 * x ^ 3)) * hx

theorem refl_full {M : Type*} [AddCommMonoid M] (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (f : ℕ → M) :
    ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), f (p * b - i) =
      ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), f i := by
  rw [refl_sum p b hp h5 (fun i => f (p * b - i)), refl_sum p b hp h5 f]
  apply sum_congr rfl
  intro i hi
  simp only [mem_filter, mem_range] at hi
  rw [Nat.sub_sub_self hi.1.le, add_comm]

theorem two_sum {R : Type*} [CommRing R] (T : ℕ) :
    2 * ∑ t ∈ range T, (t : R) = (T : R) * ((T : R) - 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem six_sum {R : Type*} [CommRing R] (T : ℕ) :
    6 * ∑ t ∈ range T, (t : R) ^ 2 = (T : R) * ((T : R) - 1) * (2 * (T : R) - 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem t4lem (p n : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    ∃ c : ZMod (p ^ n), 5 * ∑ t ∈ range p, (t : ZMod (p ^ n)) ^ 4 = (p : ZMod (p ^ n)) * c := by
  rcases eq_or_ne p 5 with h | h
  · subst h
    exact ⟨∑ t ∈ range 5, (t : ZMod (5 ^ n)) ^ 4, by push_cast; ring⟩
  · have hd4 : ¬ (p - 1) ∣ 4 := fun hd => by
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact lift1 p n hp hn _ (by
      rw [map_mul, map_sum]
      simp only [map_pow, map_natCast, map_ofNat]
      rw [tsum_p p hp 4 (by norm_num) hd4, mul_zero])

theorem s3rel (p b : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 3 +
      3 * (p : ZMod (p ^ 3)) * (b : ZMod (p ^ 3)) ^ 2 *
        ∑ i ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 4 = 0 := by
  have hr := refl_full p b hp h5 (fun i => ((i : ZMod (p ^ 3))⁻¹) ^ 3)
  have h2 : 2 * ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 3 =
      ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 3 +
        ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), (((p * b - i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 := by
    rw [hr, two_mul]
  have key : 2 * ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 3 =
      ∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i),
        (-(3 * ((p : ZMod (p ^ 3)) * b)) * ((i : ZMod (p ^ 3))⁻¹) ^ 4 -
          6 * ((p : ZMod (p ^ 3)) * b) ^ 2 * ((i : ZMod (p ^ 3))⁻¹) ^ 5) := by
    rw [h2, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [mem_filter, mem_range] at hi
    have hsub : ¬ p ∣ p * b - i := by
      intro hd
      have := Nat.dvd_sub (dvd_mul_right p b) hd
      rw [Nat.sub_sub_self hi.1.le] at this
      exact hi.2 this
    have e : ((p * b - i : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * b - i := by
      rw [Nat.cast_sub hi.1.le]; push_cast; ring
    have hinv := ZMod.coe_mul_inv_eq_one (p * b - i) (cop p 3 _ hp hsub)
    rw [e] at hinv ⊢
    have hj1 : ((i : ZMod (p ^ 3)))⁻¹ * (i : ZMod (p ^ 3)) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one i (cop p 3 i hp hi.2)
    have hc1 : (-(((p : ZMod (p ^ 3)) * b - i))⁻¹) * ((i : ZMod (p ^ 3)) + -((p : ZMod (p ^ 3)) * b)) = 1 := by
      linear_combination hinv
    have hx : (-((p : ZMod (p ^ 3)) * b)) ^ 3 = 0 := by
      linear_combination (-(b : ZMod (p ^ 3)) ^ 3) * pn_zero p 3
    have h3 := inv_exp3 _ _ _ _ hj1 hc1 hx
    linear_combination (-1 : ZMod (p ^ 3)) * h3
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at key
  obtain ⟨c4, hc4⟩ := liftk p 2 3 hp (by norm_num)
    (∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 4 - (b : ZMod (p ^ 3)) * ∑ i ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 4)
    (by
      rw [map_sub, map_mul, map_natCast, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2),
        cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2), sub_eq_zero]
      exact HB_holds p hp h5 b 0 (by simp))
  obtain ⟨c5, hc5⟩ := lift1 p 3 hp (by norm_num) (∑ i ∈ (range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ 3))⁻¹) ^ 5)
    (by rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2)]; exact s5zero p b hp h5)
  linear_combination key + (-3 * (p : ZMod (p ^ 3)) * b) * hc4 +
    (-6 * (p : ZMod (p ^ 3)) ^ 2 * (b : ZMod (p ^ 3)) ^ 2) * hc5 +
    (-3 * (b : ZMod (p ^ 3)) * c4 - 6 * (b : ZMod (p ^ 3)) ^ 2 * c5) * pn_zero p 3

theorem block2 (p n N T : ℕ) (hp : p.Prime) (hN : p ∣ N) (hN5 : (N : ZMod (p ^ n)) ^ 5 = 0) :
    ∑ i ∈ (range (N * T)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ n))⁻¹) ^ 2 =
      (T : ZMod (p ^ n)) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 2 -
      2 * (N : ZMod (p ^ n)) * (∑ t ∈ range T, (t : ZMod (p ^ n))) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 3 +
      3 * (N : ZMod (p ^ n)) ^ 2 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 2) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 -
      4 * (N : ZMod (p ^ n)) ^ 3 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 3) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 +
      5 * (N : ZMod (p ^ n)) ^ 4 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 4) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
  rw [sum_filter, sum_blocks]
  have hd : ∀ t j, (p ∣ N * t + j ↔ p ∣ j) := fun t j =>
    Nat.dvd_add_right (dvd_mul_of_dvd_left hN t)
  have inner : ∀ t ∈ range T, (∑ j ∈ range N, if ¬ p ∣ N * t + j then
      (((N * t + j : ℕ) : ZMod (p ^ n))⁻¹) ^ 2 else 0) =
      ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 2 -
      2 * ((N : ZMod (p ^ n)) * t) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 3 +
      3 * ((N : ZMod (p ^ n)) * t) ^ 2 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 -
      4 * ((N : ZMod (p ^ n)) * t) ^ 3 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 +
      5 * ((N : ZMod (p ^ n)) * t) ^ 4 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
    intro t _
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : p ∣ j
    · rw [if_neg (by rw [hd]; exact not_not.2 hj), if_neg (not_not.2 hj)]
    · rw [if_pos (by rw [hd]; exact hj), if_pos hj]
      have hj1 : (j : ZMod (p ^ n))⁻¹ * (j : ZMod (p ^ n)) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one j (cop p n j hp hj)
      have hc1 : ((N * t + j : ℕ) : ZMod (p ^ n))⁻¹ * ((j : ZMod (p ^ n)) + (N : ZMod (p ^ n)) * t) = 1 := by
        have := ZMod.coe_mul_inv_eq_one (N * t + j) (cop p n _ hp (by rw [hd]; exact hj))
        rw [mul_comm]
        push_cast at this ⊢
        linear_combination this
      have hx : ((N : ZMod (p ^ n)) * t) ^ 5 = 0 := by rw [mul_pow, hN5, zero_mul]
      rw [inv_exp2 _ _ _ _ hj1 hc1 hx]
  rw [sum_congr rfl inner]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul]
  have e1 : ∑ t ∈ range T, 2 * ((N : ZMod (p ^ n)) * t) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 3 =
      2 * (N : ZMod (p ^ n)) * (∑ t ∈ range T, (t : ZMod (p ^ n))) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 3 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  have e2 : ∑ t ∈ range T, 3 * ((N : ZMod (p ^ n)) * t) ^ 2 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 =
      3 * (N : ZMod (p ^ n)) ^ 2 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 2) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 4 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  have e3 : ∑ t ∈ range T, 4 * ((N : ZMod (p ^ n)) * t) ^ 3 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 =
      4 * (N : ZMod (p ^ n)) ^ 3 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 3) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 5 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  have e4 : ∑ t ∈ range T, 5 * ((N : ZMod (p ^ n)) * t) ^ 4 * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 =
      5 * (N : ZMod (p ^ n)) ^ 4 * (∑ t ∈ range T, (t : ZMod (p ^ n)) ^ 4) * ∑ j ∈ (range N).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ n))⁻¹) ^ 6 := by
    rw [← sum_mul]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
  rw [e1, e2, e3, e4]

theorem HA_holds : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b e : ℕ, p ^ e ∣ b →
  ∑ i ∈ (Finset.range (p * b)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 2 =
    (b : ZMod (p ^ (e + 4))) *
      ∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 2 +
    (p : ZMod (p ^ (e + 4))) ^ 2 *
      (∑ i ∈ (Finset.range p).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ (e + 4)))⁻¹) ^ 4) *
      ((b : ZMod (p ^ (e + 4))) ^ 3 - b) := by
  intro p hp h5 b e hbe
  have hd3 : ¬ (p - 1) ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hd5 : ¬ (p - 1) ∣ 5 := fun h => by
    rcases (Nat.dvd_prime (by norm_num)).1 h with hq | hq
    · omega
    · have h6 : p = 6 := by omega
      subst h6; norm_num at hp
  have h12 : ∀ n, Nat.Coprime 12 (p ^ n) := by
    intro n
    apply Nat.Coprime.pow_right n
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | norm_num at hp
  induction e generalizing b with
  | zero =>
    have hq4 := pn_zero p (0 + 4)
    have hp5 : (p : ZMod (p ^ (0 + 4))) ^ 5 = 0 := by linear_combination (p : ZMod (p ^ (0 + 4))) * hq4
    rw [block2 p (0 + 4) p b hp (dvd_refl p) hp5]
    have hs3 := s3rel p 1 hp h5
    rw [mul_one, Nat.cast_one, one_pow, mul_one] at hs3
    obtain ⟨c3, hc3⟩ := liftk p 3 (0 + 4) hp (by omega) (2 * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 3) + 3 * (p : ZMod (p ^ (0 + 4))) * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 4))
      (by
        simp only [map_add, map_mul, map_natCast, map_ofNat]
        rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 3, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 4]
        exact hs3)
    obtain ⟨c5, hc5⟩ := lift1 p (0 + 4) hp (by omega) (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 5)
      (by rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2)]; exact skp p hp 5 (by norm_num) hd5)
    have hT1 := two_sum (R := ZMod (p ^ (0 + 4))) b
    have hT2 := six_sum (R := ZMod (p ^ (0 + 4))) b
    rw [← sub_eq_zero]
    apply cancel _ 12 (h12 _)
    rw [Nat.cast_ofNat]
    linear_combination (-12 * (p : ZMod (p ^ (0 + 4))) * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 3)) * hT1 + (6 * (p : ZMod (p ^ (0 + 4))) ^ 2 * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 4)) * hT2 +
      (-6 * (p : ZMod (p ^ (0 + 4))) * (b : ZMod (p ^ (0 + 4))) * ((b : ZMod (p ^ (0 + 4))) - 1)) * hc3 + (-48 * (p : ZMod (p ^ (0 + 4))) ^ 3 * (∑ t ∈ range b, (t : ZMod (p ^ (0 + 4))) ^ 3)) * hc5 +
      (-6 * (b : ZMod (p ^ (0 + 4))) * ((b : ZMod (p ^ (0 + 4))) - 1) * c3 - 48 * (∑ t ∈ range b, (t : ZMod (p ^ (0 + 4))) ^ 3) * c5 + 60 * (∑ t ∈ range b, (t : ZMod (p ^ (0 + 4))) ^ 4) * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (0 + 4)))⁻¹) ^ 6)) * hq4
  | succ e ih =>
    obtain ⟨β, rfl⟩ := hbe
    have hpn := pn_zero p (e + 1 + 4)
    have hbb : p * (p ^ (e + 1) * β) = (p * (p ^ e * β)) * p := by ring
    have hN5 : ((p * (p ^ e * β) : ℕ) : ZMod (p ^ (e + 1 + 4))) ^ 5 = 0 := by
      push_cast
      linear_combination ((p : ZMod (p ^ (e + 1 + 4))) ^ (4 * e) * (β : ZMod (p ^ (e + 1 + 4))) ^ 5) * hpn
    rw [hbb, block2 p (e + 1 + 4) (p * (p ^ e * β)) p hp (dvd_mul_right _ _) hN5]
    obtain ⟨cih, hih⟩ := liftk p (e + 4) (e + 1 + 4) hp (by omega)
      ((∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 2) - (((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 4))) * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 2) + (p : ZMod (p ^ (e + 1 + 4))) ^ 2 * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 4) * (((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 4))) ^ 3 - ((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 4))))))
      (by
        simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
        rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 2, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 2, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 4, sub_eq_zero]
        exact ih (p ^ e * β) ⟨β, rfl⟩)
    obtain ⟨c4, hc4⟩ := liftk p (e + 2) (e + 1 + 4) hp (by omega) ((∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 4) - ((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 4))) * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 4))
      (by
        rw [map_sub, map_mul, map_natCast, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2), cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2), sub_eq_zero]
        exact HB_holds p hp h5 (p ^ e * β) e ⟨β, rfl⟩)
    obtain ⟨c3, hc3⟩ := liftk p 3 (e + 1 + 4) hp (by omega)
      (2 * (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 3) + 3 * (p : ZMod (p ^ (e + 1 + 4))) * ((p ^ e * β : ℕ) : ZMod (p ^ (e + 1 + 4))) ^ 2 * (∑ j ∈ (range (p)).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 4))
      (by
        simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat]
        rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 3, cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2) 4]
        exact s3rel p (p ^ e * β) hp h5)
    obtain ⟨c5, hc5⟩ := lift1 p (e + 1 + 4) hp (by omega) (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 5)
      (by rw [cast_S _ _ (fun i hi => cop p _ i hp (mem_filter.1 hi).2)]; exact s5zero p _ hp h5)
    obtain ⟨ct3, ht3⟩ := lift1 p (e + 1 + 4) hp (by omega) (∑ t ∈ range p, (t : ZMod (p ^ (e + 1 + 4))) ^ 3)
      (by
        rw [map_sum]
        simp only [map_pow, map_natCast]
        exact tsum_p p hp 3 (by norm_num) hd3)
    obtain ⟨ct4, ht4⟩ := t4lem p (e + 1 + 4) hp h5 (by omega)
    have hT1 := two_sum (R := ZMod (p ^ (e + 1 + 4))) p
    have hT2 := six_sum (R := ZMod (p ^ (e + 1 + 4))) p
    rw [← sub_eq_zero]
    apply cancel _ 12 (h12 _)
    rw [Nat.cast_ofNat]
    push_cast at hih hc4 hc3 ⊢
    linear_combination (12 * (p : ZMod (p ^ (e + 1 + 4)))) * hih + (-12 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) * (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 3)) * hT1 +
      (-6 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) * (p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) - 1)) * hc3 + (6 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) ^ 2 * (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 4)) * hT2 +
      (6 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) ^ 2 * (p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) - 1) * (2 * (p : ZMod (p ^ (e + 1 + 4))) - 1)) * hc4 +
      (-48 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) ^ 3 * (∑ t ∈ range p, (t : ZMod (p ^ (e + 1 + 4))) ^ 3)) * hc5 + (-48 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) ^ 3 * (p : ZMod (p ^ (e + 1 + 4))) * c5) * ht3 +
      (12 * ((p : ZMod (p ^ (e + 1 + 4))) * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4))))) ^ 4 * (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 6)) * ht4 +
      (12 * cih - 6 * ((p : ZMod (p ^ (e + 1 + 4))) - 1) * (β : ZMod (p ^ (e + 1 + 4))) * c3 + 6 * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4)))) ^ 2 * ((p : ZMod (p ^ (e + 1 + 4))) - 1) * (2 * (p : ZMod (p ^ (e + 1 + 4))) - 1) * c4 -
        48 * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4)))) ^ 2 * (β : ZMod (p ^ (e + 1 + 4))) * c5 * ct3 + 12 * ((p : ZMod (p ^ (e + 1 + 4))) ^ e * (β : ZMod (p ^ (e + 1 + 4)))) ^ 3 * (β : ZMod (p ^ (e + 1 + 4))) * (∑ j ∈ (range (p * (p ^ e * β))).filter (fun i => ¬ p ∣ i), ((j : ZMod (p ^ (e + 1 + 4)))⁻¹) ^ 6) * ct4) * hpn


end OMA.A357506Steps.BlockLemmaFull

theorem OMA.A357506Full.stepBlock : (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧ ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) → (p : ℤ) ^ (e + 6) ∣ ((∏ i ∈ Finset.range (p * (a + b)), (if p ∣ i then 1 else i) : ℕ) : ℤ) - ((∏ i ∈ Finset.range (p * a), (if p ∣ i then 1 else i) : ℕ) : ℤ) * ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (1 + l * ((a * b * (a + b) : ℕ) : ℤ) + u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ))) :=
  OMA.A357506Steps.BlockLemmaFull.glue (OMA.A357506Steps.BlockLemmaFull.coef_of_AB OMA.A357506Steps.BlockLemmaFull.HA_holds OMA.A357506Steps.BlockLemmaFull.HB_holds) OMA.A357506Steps.BlockLemmaFull.H2_holds

-- ===== Moment =====
-- Step oeis-a357506.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 (the moment bound) of reduction oeis-a357506.R1.H2.R1.H1.R1.H2.R1
-- Credit: @adammcarter

/-!
Proof sketch. Put n = p^s (s ≥ 1), T(k) = C(n,k)^2 C(n+k,k), U(k) = C(n,k)^2 C(n+k-1,k).
Both satisfy first-order recurrences, so sums of telescoping differences vanish. A fixed
certificate turns D * G into a combination of B = sum T and P = sum U, with D = (n-1)(n-2)(n-3):
D * G = n^3 * ((-2 + ...) * B + (3 - ...) * P). Mod p only the end terms of B and P survive,
giving B = 1 + C(2n,n) and P = 1 + C(2n-1,n), and Lucas gives C(2n,n) = 2 mod p. So p divides
3P - 2B, hence p^(3s+1) divides D * G, and D = -6 mod p is a unit.
-/

namespace OMA.A357506Steps.CosterSBmoment

open Finset

theorem telescope (N : ℕ) (f ρ g : ℕ → ℤ)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 1) ^ 3 * f (k + 1) = ρ k * f k) (hN : f (N + 1) = 0) :
    ∑ k ∈ range (N + 1), (g (k + 1) * ρ k - g k * (k : ℤ) ^ 3) * f k = 0 := by
  have h : ∀ k ∈ range (N + 1), (g (k + 1) * ρ k - g k * (k : ℤ) ^ 3) * f k =
      g (k + 1) * ((k + 1 : ℕ) : ℤ) ^ 3 * f (k + 1) - g k * (k : ℤ) ^ 3 * f k := by
    intro k _
    have := hrec k
    push_cast
    linear_combination (-g (k + 1)) * this
  rw [sum_congr rfl h]
  have := sum_range_sub (fun k => g k * (k : ℤ) ^ 3 * f k) (N + 1)
  rw [this, hN]
  simp

theorem core (n : ℕ) (x : ℤ) (hx : x ≠ 0) (T U : ℕ → ℤ)
    (hTr : ∀ k : ℕ, ((k : ℤ) + 1) ^ 3 * T (k + 1) = (x - k) ^ 2 * (x + k + 1) * T k)
    (hT0 : T (n + 1) = 0)
    (hUr : ∀ k : ℕ, ((k : ℤ) + 1) ^ 3 * U (k + 1) = (x - k) ^ 2 * (x + k) * U k)
    (hU0 : U (n + 1) = 0)
    (hTU : ∀ k : ℕ, x * T k = (x + k) * U k) :
    (x - 1) * (x - 2) * (x - 3) * ∑ k ∈ range (n + 1),
        T k * (3 * x ^ 3 * k - 2 * x ^ 2 * k ^ 2 + 6 * x * k ^ 3 - (k : ℤ) ^ 4) =
      x ^ 3 * ((-2 + 19 * x + 34 * x ^ 2 + 3 * x ^ 3 - 10 * x ^ 4) * ∑ k ∈ range (n + 1), T k +
        (3 - 42 * x - 20 * x ^ 2 - 27 * x ^ 3 + 20 * x ^ 4) * ∑ k ∈ range (n + 1), U k) := by
  have h1 := telescope n T (fun k => (x - k) ^ 2 * (x + k + 1))
    (fun k => (1 + 16 * x - 43 * x ^ 2 - 6 * x ^ 3 + 10 * x ^ 4) +
      (-3 - 11 * x + 21 * x ^ 2 - 7 * x ^ 3) * (k : ℤ) + (2 - 3 * x + x ^ 2) * (k : ℤ) ^ 2)
    hTr hT0
  have h2 := telescope n U (fun k => (x - k) ^ 2 * (x + k)) (fun _ => 1) hUr hU0
  -- m1 = x * P
  have e3 : x ^ 2 * (x * ∑ k ∈ range (n + 1), U k - ∑ k ∈ range (n + 1), T k * k) =
      ∑ k ∈ range (n + 1), (1 * ((x - k) ^ 2 * (x + k)) - 1 * (k : ℤ) ^ 3) * U k := by
    have : ∀ k ∈ range (n + 1), (1 * ((x - k) ^ 2 * (x + k)) - 1 * (k : ℤ) ^ 3) * U k =
        x ^ 3 * U k - x ^ 2 * (T k * k) := by
      intro k _
      linear_combination (x * k) * hTU k
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  rw [h2] at e3
  have hm : ∑ k ∈ range (n + 1), T k * k = x * ∑ k ∈ range (n + 1), U k := by
    rcases mul_eq_zero.mp e3 with h | h
    · exact absurd h (pow_ne_zero 2 hx)
    · linear_combination -h
  have hA : (x - 1) * (x - 2) * (x - 3) * ∑ k ∈ range (n + 1),
        T k * (3 * x ^ 3 * k - 2 * x ^ 2 * k ^ 2 + 6 * x * k ^ 3 - (k : ℤ) ^ 4) =
      x ^ 3 * (-2 + 19 * x + 34 * x ^ 2 + 3 * x ^ 3 - 10 * x ^ 4) * ∑ k ∈ range (n + 1), T k +
        x ^ 2 * (3 - 42 * x - 20 * x ^ 2 - 27 * x ^ 3 + 20 * x ^ 4) *
          ∑ k ∈ range (n + 1), T k * k +
        ∑ k ∈ range (n + 1), (((1 + 16 * x - 43 * x ^ 2 - 6 * x ^ 3 + 10 * x ^ 4) +
          (-3 - 11 * x + 21 * x ^ 2 - 7 * x ^ 3) * ((k + 1 : ℕ) : ℤ) +
          (2 - 3 * x + x ^ 2) * ((k + 1 : ℕ) : ℤ) ^ 2) * ((x - k) ^ 2 * (x + k + 1)) -
          ((1 + 16 * x - 43 * x ^ 2 - 6 * x ^ 3 + 10 * x ^ 4) +
          (-3 - 11 * x + 21 * x ^ 2 - 7 * x ^ 3) * (k : ℤ) +
          (2 - 3 * x + x ^ 2) * (k : ℤ) ^ 2) * (k : ℤ) ^ 3) * T k := by
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hA, h1, hm]
  ring

theorem ch1 (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at this
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]

theorem ch2 (m k : ℕ) :
    (((m + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = (m.choose k : ℤ) * ((m : ℤ) + 1) := by
  have := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq m k)
  push_cast at this
  linear_combination -this

theorem recT (n k : ℕ) :
    ((k : ℤ) + 1) ^ 3 * (((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) : ℕ)) : ℤ) =
      ((n : ℤ) - k) ^ 2 * ((n : ℤ) + k + 1) * ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) := by
  have h1 := ch1 n k
  have h2 := ch2 (n + k) k
  rw [show n + (k + 1) = n + k + 1 by ring]
  push_cast at h2 ⊢
  linear_combination
    (((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1)) ^ 2 * h2 +
    (((n + k).choose k : ℕ) : ℤ) * ((n : ℤ) + k + 1) *
      (((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) + (n.choose k : ℤ) * ((n : ℤ) - k)) * h1

theorem recU (m k : ℕ) :
    ((k : ℤ) + 1) ^ 3 *
        ((((m + 1).choose (k + 1) ^ 2 * (m + 1 + (k + 1) - 1).choose (k + 1) : ℕ)) : ℤ) =
      (((m + 1 : ℕ) : ℤ) - k) ^ 2 * (((m + 1 : ℕ) : ℤ) + k) *
        (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) := by
  have h1 := ch1 (m + 1) k
  have h2 := ch2 (m + k) k
  rw [show m + 1 + (k + 1) - 1 = m + k + 1 by omega, show m + 1 + k - 1 = m + k by omega]
  push_cast at h1 h2 ⊢
  linear_combination
    (((m + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) ^ 2 * h2 +
    (((m + k).choose k : ℕ) : ℤ) * ((m : ℤ) + k + 1) *
      (((m + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) + ((m + 1).choose k : ℤ) * ((m : ℤ) + 1 - k)) * h1

theorem TU (m k : ℕ) :
    ((m + 1 : ℕ) : ℤ) * (((m + 1).choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) =
      (((m + 1 : ℕ) : ℤ) + k) * (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) := by
  have := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (m + k) k)
  rw [show m + k + 1 - k = m + 1 by omega, show m + k + 1 = m + 1 + k by ring] at this
  rw [show m + 1 + k - 1 = m + k by omega]
  push_cast at this ⊢
  linear_combination (-((m + 1).choose k : ℤ) ^ 2) * this

theorem mid (p n : ℕ) (f : ℕ → ℤ) (hn : 1 ≤ n) (h : ∀ k, 0 < k → k < n → (p : ℤ) ∣ f k) :
    (p : ℤ) ∣ ∑ k ∈ range (n + 1), f k - f 0 - f n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ']
  have : (p : ℤ) ∣ ∑ k ∈ range N, f (k + 1) :=
    dvd_sum fun k hk => h _ (by omega) (by simp at hk; omega)
  convert this using 1
  ring

theorem lucas2 (p s : ℕ) (hp : p.Prime) : (2 * p ^ s).choose (p ^ s) ≡ 2 [MOD p] := by
  have := Fact.mk hp
  induction s with
  | zero => norm_num; exact Nat.ModEq.refl _
  | succ s ih =>
    have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p ^ (s + 1))
      (k := p ^ (s + 1))
    have hp0 : 0 < p := hp.pos
    have e1 : 2 * p ^ (s + 1) % p = 0 := by
      rw [pow_succ, ← mul_assoc]; simp
    have e2 : p ^ (s + 1) % p = 0 := by rw [pow_succ]; simp
    have e3 : 2 * p ^ (s + 1) / p = 2 * p ^ s := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp0]
    have e4 : p ^ (s + 1) / p = p ^ s := by rw [pow_succ, Nat.mul_div_cancel _ hp0]
    rw [e1, e2, e3, e4, Nat.choose_zero_right, one_mul] at this
    exact this.trans ih

theorem not_dvd_small (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hm : m = 2 ∨ m = 6)
    (h : (p : ℤ) ∣ (m : ℤ)) : False := by
  have h' := Int.natCast_dvd_natCast.mp h
  rcases hm with rfl | rfl
  · have := Nat.le_of_dvd (by norm_num) h'
    omega
  · have h6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) h'
    interval_cases p <;> first | omega | norm_num at hp

theorem main (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) :
    (p : ℤ) ^ (2 * (s + 1)) ∣ ∑ j ∈ Finset.range (p ^ s + 1),
      (((p ^ s).choose j ^ 2 * (p ^ s + j).choose j : ℕ) : ℤ) *
        (3 * ((p ^ s : ℕ) : ℤ) ^ 3 * j - 2 * ((p ^ s : ℕ) : ℤ) ^ 2 * j ^ 2 +
          6 * ((p ^ s : ℕ) : ℤ) * j ^ 3 - (j : ℤ) ^ 4) := by
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  obtain ⟨m, hm⟩ : ∃ m, p ^ s = m + 1 := ⟨p ^ s - 1, by omega⟩
  have hx : ((p ^ s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hpx : (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ (by omega)
  have hc := core (p ^ s) ((p ^ s : ℕ) : ℤ) hx
    (fun k => (((p ^ s).choose k ^ 2 * (p ^ s + k).choose k : ℕ) : ℤ))
    (fun k => (((p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) : ℤ))
    (fun k => by rw [hm]; exact recT (m + 1) k)
    (by simp)
    (fun k => by rw [hm]; exact recU m k)
    (by simp)
    (fun k => by rw [hm]; exact TU m k)
  set x : ℤ := ((p ^ s : ℕ) : ℤ) with hxdef
  set G := ∑ j ∈ Finset.range (p ^ s + 1),
      (((p ^ s).choose j ^ 2 * (p ^ s + j).choose j : ℕ) : ℤ) *
        (3 * x ^ 3 * j - 2 * x ^ 2 * j ^ 2 + 6 * x * j ^ 3 - (j : ℤ) ^ 4) with hG
  set B := ∑ k ∈ range (p ^ s + 1), (((p ^ s).choose k ^ 2 * (p ^ s + k).choose k : ℕ) : ℤ)
    with hB
  set P := ∑ k ∈ range (p ^ s + 1), (((p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) : ℤ)
    with hP
  -- the end terms mod p
  have hmidT : ∀ k, 0 < k → k < p ^ s → (p : ℤ) ∣ ((p ^ s).choose k : ℤ) := fun k hk hk' => by
    exact_mod_cast hp.dvd_choose_pow (by omega) (by omega)
  have hB1 : (p : ℤ) ∣ B - 1 - (((p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ) := by
    have := mid p (p ^ s) (fun k => (((p ^ s).choose k ^ 2 * (p ^ s + k).choose k : ℕ) : ℤ))
      (by omega) (fun k hk hk' => by
        push_cast; exact Dvd.dvd.mul_right (Dvd.dvd.pow (hmidT k hk hk') two_ne_zero) _)
    beta_reduce at this
    have e0 : (((p ^ s).choose 0 ^ 2 * (p ^ s + 0).choose 0 : ℕ) : ℤ) = 1 := by simp
    have e1 : (((p ^ s).choose (p ^ s) ^ 2 * (p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ) =
        (((p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ) := by simp
    rw [e0, e1] at this
    exact this
  have hP1 : (p : ℤ) ∣ P - 1 - (((p ^ s + p ^ s - 1).choose (p ^ s) : ℕ) : ℤ) := by
    have := mid p (p ^ s) (fun k => (((p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k : ℕ) : ℤ))
      (by omega) (fun k hk hk' => by
        push_cast; exact Dvd.dvd.mul_right (Dvd.dvd.pow (hmidT k hk hk') two_ne_zero) _)
    beta_reduce at this
    have e0 : (((p ^ s).choose 0 ^ 2 * (p ^ s + 0 - 1).choose 0 : ℕ) : ℤ) = 1 := by simp
    have e1 : (((p ^ s).choose (p ^ s) ^ 2 * (p ^ s + p ^ s - 1).choose (p ^ s) : ℕ) : ℤ) =
        (((p ^ s + p ^ s - 1).choose (p ^ s) : ℕ) : ℤ) := by simp
    rw [e0, e1] at this
    exact this
  have hcc : (p ^ s + p ^ s).choose (p ^ s) = 2 * (p ^ s + p ^ s - 1).choose (p ^ s) := by
    rw [hm, show m + 1 + (m + 1) = (2 * m + 1) + 1 by ring,
      show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  have hl : (p : ℤ) ∣ 2 - (((p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ) := by
    have := (Nat.modEq_iff_dvd.mp (lucas2 p s hp))
    rw [show p ^ s + p ^ s = 2 * p ^ s by ring]
    exact_mod_cast this
  have h2PB : (p : ℤ) ∣ 2 * (3 * P - 2 * B) := by
    have e : 2 * (3 * P - 2 * B) =
        6 * (P - 1 - (((p ^ s + p ^ s - 1).choose (p ^ s) : ℕ) : ℤ)) -
          4 * (B - 1 - (((p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ)) +
          (2 - (((p ^ s + p ^ s).choose (p ^ s) : ℕ) : ℤ)) := by
      rw [hcc]; push_cast; ring
    rw [e]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hP1 _) (dvd_mul_of_dvd_right hB1 _)) hl
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPB : (p : ℤ) ∣ 3 * P - 2 * B := by
    rcases hpZ.dvd_or_dvd h2PB with h | h
    · exact (not_dvd_small p 2 hp h5 (Or.inl rfl) (by exact_mod_cast h)).elim
    · exact h
  have hY : (p : ℤ) ∣ (-2 + 19 * x + 34 * x ^ 2 + 3 * x ^ 3 - 10 * x ^ 4) * B +
      (3 - 42 * x - 20 * x ^ 2 - 27 * x ^ 3 + 20 * x ^ 4) * P := by
    have e : (-2 + 19 * x + 34 * x ^ 2 + 3 * x ^ 3 - 10 * x ^ 4) * B +
        (3 - 42 * x - 20 * x ^ 2 - 27 * x ^ 3 + 20 * x ^ 4) * P = (3 * P - 2 * B) +
        x * ((19 + 34 * x + 3 * x ^ 2 - 10 * x ^ 3) * B +
          (-42 - 20 * x - 27 * x ^ 2 + 20 * x ^ 3) * P) := by ring
    rw [e]
    exact dvd_add hPB (dvd_mul_of_dvd_left hpx _)
  have hDG : (p : ℤ) ^ (3 * s + 1) ∣ G * ((x - 1) * (x - 2) * (x - 3)) := by
    rw [mul_comm G, hc, pow_succ]
    have hx3 : x ^ 3 = (p : ℤ) ^ (3 * s) := by
      rw [hxdef]; push_cast; ring
    rw [← hx3]
    exact mul_dvd_mul_left _ hY
  have hnd : ¬ (p : ℤ) ∣ (x - 1) * (x - 2) * (x - 3) := by
    intro h
    have e : (6 : ℤ) = x * (x ^ 2 - 6 * x + 11) - (x - 1) * (x - 2) * (x - 3) := by ring
    have h6 : (p : ℤ) ∣ ((6 : ℕ) : ℤ) := by
      push_cast; rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hpx _) h
    exact not_dvd_small p 6 hp h5 (Or.inr rfl) h6
  have hcop : IsCoprime ((p : ℤ) ^ (3 * s + 1)) ((x - 1) * (x - 2) * (x - 3)) :=
    ((hpZ.coprime_iff_not_dvd).mpr hnd).pow_left
  have hG3 := hcop.dvd_of_dvd_mul_right hDG
  exact (pow_dvd_pow _ (by omega)).trans hG3

end OMA.A357506Steps.CosterSBmoment

theorem OMA.A357506Full.stepMoment : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (p : ℤ) ^ (2 * r) ∣ ∑ j ∈ Finset.range (p ^ (r - 1) + 1), (((p ^ (r - 1)).choose j ^ 2 * (p ^ (r - 1) + j).choose j : ℕ) : ℤ) * (3 * ((p ^ (r - 1) : ℕ) : ℤ) ^ 3 * j - 2 * ((p ^ (r - 1) : ℕ) : ℤ) ^ 2 * j ^ 2 + 6 * ((p ^ (r - 1) : ℕ) : ℤ) * j ^ 3 - (j : ℤ) ^ 4)) := by
  intro p r hp h5 hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact OMA.A357506Steps.CosterSBmoment.main p s hp h5 (by omega)

-- ===== SharpH2 =====
-- Reduction oeis-a357506.R1.H2.R1.H2.R1 of step oeis-a357506.R1.H2.R1.H2
-- Credit: @adammcarter

/-!
# The sharp Beukers congruence for B(p^r - 1) from the sharp Coster congruence for two sums

Reduces step H2 of oeis-a357506.R1.H2.R1 (B the Apery numbers, K(s) = C(2 p^s, p^s)):
2 B(p^r - 1) K(r-1) + 5 B(p^(r-1) - 1) K(r) = 7 B(p^(r-1) - 1) K(r-1) mod p^(3r+3).

Key fact, proved here: with P(n) = sum_k C(n,k)^2 C(n+k-1,k), the exact identity
B(n-1) + 3 B(n) = 5 P(n) holds for n at least 1 (termwise it telescopes, with
certificate g(k) = C(n-1,k)^2 C(n+k,k)). So B(N - 1) is a fixed combination of B(N) and P(N),
and the statement follows from:

* H1: the sibling step H1 (sharp Coster congruence for B), restated verbatim;
* H2: the same kind of congruence for P: 2 P(p^r) K(r-1) = P(p^(r-1)) (K(r-1) + K(r)) mod p^(3r+3),
  that is P(p^r)/P(p^(r-1)) = 1 + (K(r)/K(r-1) - 1)/2;
* H3: 3 P(p^s) = 2 B(p^s) mod p^3 for s at least 1 (both sides are 6 mod p^3; exact at s = 0).

Jacobsthal's congruence K(r) = K(r-1) mod p^(3r) is proved here (as in step H3), and the error
term is 10 (K(r-1) - K(r)) (2 B(p^(r-1)) - 3 P(p^(r-1))), a multiple of p^(3r) p^3.
All three statements were checked numerically with exact integers (primes 5..37 at r = 2,
p = 5, 7, 11, 13 at r = 3, p = 5, 7 at r = 4; H3 for primes below 60 and p^s below 2500).
-/

namespace OMA.R_oeis_a357506_R1_H2_R1_H2_R1
open OMA.A357506Steps.JacobsthalProof (fact_split prod_add_sq units_inv_sq_sum coprime_of_not_dvd filter_inv_sq_sum lift_inv_sq_sum reflect_prod core central_identity jacobsthal_central)

open OMA.S_oeis_a357506







open Finset Nat


theorem term_id (m k : ℕ) :
    ((m.choose k ^ 2 * (m + k).choose k : ℕ) : ℤ) + 3 * (((m + 1).choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ)
      - 5 * (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ) =
      (if k = 0 then 0 else (((m.choose (k - 1)) ^ 2 * (m + k).choose (k - 1) : ℕ) : ℤ)) -
        ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) := by
  rw [show m + 1 + k - 1 = m + k by omega]
  rcases k with _ | j
  · simp
  · rw [if_neg (by omega), show j + 1 - 1 = j by omega]
    rcases Nat.lt_or_ge m j with hlt | hle
    · have e1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e2 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e3 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [e1, e2, e3]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
      have r1 := Nat.choose_succ_right_eq (j + a) j
      have r2 := Nat.add_one_mul_choose_eq (j + a) j
      have r3 := Nat.choose_succ_right_eq (j + a + (j + 1)) j
      have r4 := Nat.add_one_mul_choose_eq (j + a + (j + 1)) j
      rw [show j + a - j = a by omega] at r1
      rw [show j + a + (j + 1) - j = j + a + 1 by omega] at r3
      rw [show j + a + 1 + (j + 1) = j + a + (j + 1) + 1 by omega]
      set c := (j + a).choose j
      set d := (j + a + (j + 1)).choose j
      have q1 : (((j + a).choose (j + 1) : ℕ) : ℚ) = c * a / (j + 1) := by
        rw [eq_div_iff (by positivity)]; exact_mod_cast r1
      have q2 : (((j + a + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + 1) * c / (j + 1) := by
        rw [eq_div_iff (by positivity)]; exact_mod_cast r2.symm
      have q3 : (((j + a + (j + 1)).choose (j + 1) : ℕ) : ℚ) = d * (j + a + 1) / (j + 1) := by
        rw [eq_div_iff (by positivity)]; exact_mod_cast r3
      have q4 : (((j + a + (j + 1) + 1).choose (j + 1) : ℕ) : ℚ) = (j + a + (j + 1) + 1) * d / (j + 1) := by
        rw [eq_div_iff (by positivity)]; exact_mod_cast r4.symm
      have key : (((j + a).choose (j + 1) ^ 2 * (j + a + (j + 1)).choose (j + 1) : ℕ) : ℚ) +
          3 * (((j + a + 1).choose (j + 1) ^ 2 * (j + a + (j + 1) + 1).choose (j + 1) : ℕ) : ℚ) -
          5 * (((j + a + 1).choose (j + 1) ^ 2 * (j + a + (j + 1)).choose (j + 1) : ℕ) : ℚ) =
          ((c ^ 2 * d : ℕ) : ℚ) - (((j + a).choose (j + 1) ^ 2 * (j + a + (j + 1) + 1).choose (j + 1) : ℕ) : ℚ) := by
        push_cast
        rw [q1, q2, q3, q4]
        field_simp
        ring
      exact_mod_cast key

theorem apery_shift (n : ℕ) (hn : 1 ≤ n) :
    ((aperyB (n - 1) : ℕ) : ℤ) + 3 * (aperyB n : ℤ) =
      5 * ∑ k ∈ range (n + 1), ((n.choose k ^ 2 * (n + k - 1).choose k : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hB : (aperyB m : ℤ) = ∑ k ∈ range (m + 1 + 1), ((m.choose k ^ 2 * (m + k).choose k : ℕ) : ℤ) := by
    unfold aperyB
    rw [sum_range_succ _ (m + 1), Nat.choose_eq_zero_of_lt (by omega : m < m + 1)]
    push_cast; simp
  have hB' : (aperyB (m + 1) : ℤ) = ∑ k ∈ range (m + 1 + 1), (((m + 1).choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) := by
    unfold aperyB; push_cast; rfl
  have tel := Finset.sum_range_sub' (fun k => (if k = 0 then (0:ℤ) else (((m.choose (k - 1)) ^ 2 * (m + k).choose (k - 1) : ℕ) : ℤ))) (m + 1 + 1)
  have hsum : ∑ k ∈ range (m + 1 + 1), (((m.choose k ^ 2 * (m + k).choose k : ℕ) : ℤ) + 3 * (((m + 1).choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ)
      - 5 * (((m + 1).choose k ^ 2 * (m + 1 + k - 1).choose k : ℕ) : ℤ)) = 0 := by
    rw [sum_congr rfl (fun k _ => term_id m k)]
    have : ∀ k, ((m.choose k ^ 2 * (m + 1 + k).choose k : ℕ) : ℤ) =
        (if k + 1 = 0 then (0:ℤ) else (((m.choose (k + 1 - 1)) ^ 2 * (m + (k + 1)).choose (k + 1 - 1) : ℕ) : ℤ)) := by
      intro k
      rw [if_neg (by omega), show k + 1 - 1 = k by omega, show m + (k + 1) = m + 1 + k by omega]
    simp_rw [this]
    rw [tel]
    simp
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  rw [hB, hB']
  have e : ∀ k, (m + 1 + k - 1) = m + k := fun k => by omega
  simp only [e] at hsum ⊢
  linarith


theorem main : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 6 * OMA.S_oeis_a357506.aperyB (p ^ r) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 2 * (∑ k ∈ Finset.range (p ^ r + 1), (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ (∑ k ∈ Finset.range (p ^ (r - 1) + 1), (p ^ (r - 1)).choose k ^ 2 * (p ^ (r - 1) + k - 1).choose k) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) → (∀ p s : ℕ, p.Prime → 5 ≤ p → 1 ≤ s → 3 * (∑ k ∈ Finset.range (p ^ s + 1), (p ^ s).choose k ^ 2 * (p ^ s + k - 1).choose k) ≡ 2 * OMA.S_oeis_a357506.aperyB (p ^ s) [MOD p ^ 3]) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 2 * OMA.S_oeis_a357506.aperyB (p ^ r - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ r).choose (p ^ r) ≡ 7 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]) := by
  intro h1 h2 h3
  intro p r hp h5 hr
  have hpos : 0 < p := hp.pos
  have e1 := (Nat.modEq_iff_dvd.1 (h1 p r hp h5 hr))
  have e2 := (Nat.modEq_iff_dvd.1 (h2 p r hp h5 hr))
  have e3 := (Nat.modEq_iff_dvd.1 (jacobsthal_central p r hp h5 (by omega)))
  have e4 := (Nat.modEq_iff_dvd.1 (h3 p (r - 1) hp h5 (by omega)))
  have s1 := apery_shift (p ^ r) (Nat.one_le_pow _ _ hpos)
  have s2 := apery_shift (p ^ (r - 1)) (Nat.one_le_pow _ _ hpos)
  rw [Nat.modEq_iff_dvd]
  push_cast at e1 e2 e3 e4 s1 s2 ⊢
  obtain ⟨u1, hu1⟩ := e1
  obtain ⟨u2, hu2⟩ := e2
  obtain ⟨u3, hu3⟩ := e3
  obtain ⟨u4, hu4⟩ := e4
  have hpow : ((p : ℤ) ^ (3 * r + 3)) = (p : ℤ) ^ (3 * r) * (p : ℤ) ^ 3 := by rw [pow_add]
  refine ⟨5 * u2 - u1 - 10 * u3 * u4, ?_⟩
  rw [hpow]
  linear_combination (-1 : ℤ) * hu1 + 5 * hu2 - 10 * ((p : ℤ) ^ (3 * r) * u3) * hu4
    - 10 * (2 * ((aperyB (p ^ (r - 1)) : ℕ) : ℤ) - 3 * ∑ k ∈ range (p ^ (r - 1) + 1),
        (((p ^ (r - 1)).choose k : ℕ) : ℤ) ^ 2 * (((p ^ (r - 1) + k - 1).choose k : ℕ) : ℤ)) * hu3
    + (7 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) - 5 * (((2 * p ^ r).choose (p ^ r) : ℕ) : ℤ)) * s2
    - 2 * (((2 * p ^ (r - 1)).choose (p ^ (r - 1)) : ℕ) : ℤ) * s1

end OMA.R_oeis_a357506_R1_H2_R1_H2_R1

-- ===== HP =====
-- Reduction oeis-a357506.R1.H2.R1.H2.R1.H2.R1 of step oeis-a357506.R1.H2.R1.H2.R1.H2
-- Credit: @adammcarter

/-!
# The P-version of the sharp Coster congruence: the same block lemma plus two proved facts

Target (step H2 of oeis-a357506.R1.H2.R1.H2.R1): with P(n) = sum_k C(n,k)^2 C(n+k-1,k),
K(s) = C(2p^s, p^s), N = p^r, M = p^(r-1):
2 P(N) K(r-1) = P(M) (K(r-1) + K(r)) mod p^(3r+3).

* H1 (sharp fifth-order block lemma), restated verbatim from step H1 of the sibling reduction
  oeis-a357506.R1.H2.R1.H1.R1.H2.R1: for p at least 5 there are integers l, u with p^3 | l, p^4 | u
  and, whenever p^e divides A = a b (a+b), F(a+b) = F(a) F(b) (1 + l A + u A (a^2+ab+b^2)) mod p^(e+6),
  F(c) the product of the integers below p c prime to p.
* H2: the terms of P(N) with p not dividing k add up to 0 mod p^(3r+3).
* (proved here, not a hypothesis) 3 P(p^s) = 2 B(p^s) mod p^3 for s at least 1 (B the Apery numbers):
  the statement of the parent's H3; its proof (namespace CosterMod3b below) is copied in.

Glue (proved here): with U_n(k) = C(n,k)^2 C(n+k-1,k) and T_n(k) = C(n,k)^2 C(n+k,k),
(n+k) U_n(k) = n T_n(k), so dividing the sibling term congruence by M + j (which p divides at most
p^(r-1) times) gives U_N(pj) = U_M(j) (1 + l M j (3M - j) + u M q(j)) mod p^(3r+3),
q(j) = 3M^3 j - 2M^2 j^2 + 6M j^3 - j^4. The U-recurrence gives exactly
sum_j U_M(j) j (3M-j) - M^2 P(M) = 2 M^2 (2B(M) - 3P(M)) (a multiple of p^(2r+1) by the mod p^3 fact) and
(M-1)(M-2) sum_j U_M(j) q(j) = M^4 ((-17+59M-30M^2) P(M) + (12-40M+20M^2) B(M)),
a multiple of p^(4r-4). Together with K(r) = K(r-1)(1 + 2 l M^3) mod p^(3r+3) (from H1) this
closes the step.
-/

namespace OMA.A357506Steps.CosterMod3b
open OMA.A357506Steps.JacobsthalProof (fact_split prod_add_sq units_inv_sq_sum coprime_of_not_dvd filter_inv_sq_sum lift_inv_sq_sum reflect_prod)
open OMA.A357506Steps.CosterMod3a (CP block blocks fac_mul fac_mul_sub choose_id1 choose_id2 cancel3 jac1 jac2 pow_dvd_choose pow_dvd_choose' offP_zero offB_zero offB_one descB descP valB valP main_b)
open OMA.R_oeis_a357506_R1_H2_R1_H1_R1 (split_sum)

open Finset Nat
open OMA.S_oeis_a357506

end OMA.A357506Steps.CosterMod3b

namespace OMA.R_oeis_a357506_R1_H2_R1_H2_R1_H2_R1
open OMA.A357506Steps.JacobsthalProof (fact_split)
open OMA.A357506Steps.CosterMod3a (fac_mul choose_id1)
open OMA.R_oeis_a357506_R1_H2_R1_H1_R1_H2_R1 (F_cop cancel_int alg val_j term kr)
open OMA.A357506Steps.CosterSBmoment (telescope ch1 ch2 recU TU not_dvd_small)
open OMA.R_oeis_a357506_R1_H2_R1_H1_R1 (split_sum)

open OMA.S_oeis_a357506





open Finset Nat

theorem termU (p r M : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 2 ≤ r) (hM : M = p ^ (r - 1))
    (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c) (hcop : ∀ c, Nat.Coprime (F c) p)
    (l u : ℤ) (hl : (p : ℤ) ^ 3 ∣ l) (hu : (p : ℤ) ^ 4 ∣ u)
    (hK : ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) →
      (p : ℤ) ^ (e + 6) ∣ (F (a + b) : ℤ) - (F a : ℤ) * (F b : ℤ) *
        (1 + l * ((a * b * (a + b) : ℕ) : ℤ) +
          u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ)))
    (j : ℕ) (hj : j ≤ M) :
    (p : ℤ) ^ (3 * r + 3) ∣ (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4))) := by
  have ht := term p r M hp hr hM F hF hcop l u hl hu hK j hj
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ hp.pos
  have hN : p ^ r = p * M := by rw [hM, ← pow_succ']; congr 1; omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, p ^ r = n + 1 := ⟨p ^ r - 1, by have := Nat.one_le_pow r p hp.pos; omega⟩
  have e1 := TU n (p * j)
  rw [← hn] at e1
  have e2 := TU m j
  rw [← hm] at e2
  set TN := (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j).choose (p * j) : ℕ) : ℤ)
  set UN := (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ)
  set TM := ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ)
  set UM := ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ)
  set δ := (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4))) with hδ
  have hNz : ((p ^ r : ℕ) : ℤ) = (p : ℤ) * M := by rw [hN]; push_cast; ring
  have e3 : (M : ℤ) * TN = ((M : ℤ) + j) * UN := by
    rw [hNz] at e1
    push_cast at e1
    apply mul_left_cancel₀ hp0
    linear_combination e1
  have key : (M : ℤ) * (TN - TM * δ) = ((M : ℤ) + j) * (UN - UM * δ) := by
    linear_combination e3 - δ * e2
  have hMz : (M : ℤ) = (p : ℤ) ^ (r - 1) := by rw [hM]; push_cast; ring
  have hd : (p : ℤ) ^ (r - 1) * (p : ℤ) ^ (3 * r + 3) ∣ ((M : ℤ) + j) * (UN - UM * δ) := by
    rw [← key, hMz]
    exact mul_dvd_mul_left _ ht
  obtain ⟨t, w, hw, hMj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show M + j ≠ 0 by omega) p
    hp.one_lt.ne'
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
  have ht' : t ≤ r - 1 := by
    by_contra hcon
    have h1 : p ^ r ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ t ≤ M + j := by rw [hMj]; exact Nat.le_mul_of_pos_right _ hw0
    have h3 : 5 * M ≤ p * M := Nat.mul_le_mul_right M h5
    omega
  have hMjz : ((M : ℤ) + j) = (p : ℤ) ^ t * w := by exact_mod_cast hMj
  rw [hMjz] at hd
  have e4 : (p : ℤ) ^ (r - 1) * (p : ℤ) ^ (3 * r + 3) =
      (p : ℤ) ^ t * (p : ℤ) ^ (r - 1 - t + (3 * r + 3)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e4, mul_assoc] at hd
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero t hp0)).1 hd
  have hd3 := cancel_int p _ w _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hw).symm hd2
  exact (pow_dvd_pow _ (by omega)).trans hd3

theorem coreU (n : ℕ) (x : ℤ) (hx : x ≠ 0) (T U : ℕ → ℤ)
    (hUr : ∀ k : ℕ, ((k : ℤ) + 1) ^ 3 * U (k + 1) = (x - k) ^ 2 * (x + k) * U k)
    (hU0 : U (n + 1) = 0)
    (hTU : ∀ k : ℕ, x * T k = (x + k) * U k) :
    ∑ k ∈ range (n + 1), U k * ((k : ℤ) * (3 * x - k)) - x ^ 2 * ∑ k ∈ range (n + 1), U k =
        2 * x ^ 2 * (2 * ∑ k ∈ range (n + 1), T k - 3 * ∑ k ∈ range (n + 1), U k) ∧
      (x - 1) * (x - 2) * ∑ k ∈ range (n + 1),
        U k * (3 * x ^ 3 * k - 2 * x ^ 2 * k ^ 2 + 6 * x * k ^ 3 - (k : ℤ) ^ 4) =
      x ^ 4 * ((-17 + 59 * x - 30 * x ^ 2) * ∑ k ∈ range (n + 1), U k +
        (12 - 40 * x + 20 * x ^ 2) * ∑ k ∈ range (n + 1), T k) := by
  have m1 : ∑ k ∈ range (n + 1), U k * k =
      x * (∑ k ∈ range (n + 1), T k - ∑ k ∈ range (n + 1), U k) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    linear_combination (-1 : ℤ) * hTU k
  have h2 := telescope n U (fun k => (x - k) ^ 2 * (x + k)) (fun _ => 1) hUr hU0
  have e2 : x * (x ^ 2 * ∑ k ∈ range (n + 1), U k - x * ∑ k ∈ range (n + 1), U k * k -
      ∑ k ∈ range (n + 1), U k * (k : ℤ) ^ 2) =
      ∑ k ∈ range (n + 1), (1 * ((x - k) ^ 2 * (x + k)) - 1 * (k : ℤ) ^ 3) * U k := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [h2] at e2
  have m2 : ∑ k ∈ range (n + 1), U k * (k : ℤ) ^ 2 =
      x ^ 2 * ∑ k ∈ range (n + 1), U k - x * ∑ k ∈ range (n + 1), U k * k := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h hx
    · linear_combination -h
  constructor
  · have eA : ∑ k ∈ range (n + 1), U k * ((k : ℤ) * (3 * x - k)) =
        3 * x * ∑ k ∈ range (n + 1), U k * k - ∑ k ∈ range (n + 1), U k * (k : ℤ) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [eA, m2, m1]
    ring
  · have h3 := telescope n U (fun k => (x - k) ^ 2 * (x + k))
      (fun k => (-6 * x - 12 * x ^ 2 + 10 * x ^ 3) + (1 + 10 * x - 7 * x ^ 2) * (k : ℤ) +
        (-1 + x) * (k : ℤ) ^ 2) hUr hU0
    have hq : (x - 1) * (x - 2) * ∑ k ∈ range (n + 1),
          U k * (3 * x ^ 3 * k - 2 * x ^ 2 * k ^ 2 + 6 * x * k ^ 3 - (k : ℤ) ^ 4) =
        x ^ 4 * (-5 + 19 * x - 10 * x ^ 2) * ∑ k ∈ range (n + 1), U k +
          x ^ 3 * (12 - 40 * x + 20 * x ^ 2) * ∑ k ∈ range (n + 1), U k * k +
          ∑ k ∈ range (n + 1), (((-6 * x - 12 * x ^ 2 + 10 * x ^ 3) +
            (1 + 10 * x - 7 * x ^ 2) * ((k + 1 : ℕ) : ℤ) +
            (-1 + x) * ((k + 1 : ℕ) : ℤ) ^ 2) * ((x - k) ^ 2 * (x + k)) -
            ((-6 * x - 12 * x ^ 2 + 10 * x ^ 3) + (1 + 10 * x - 7 * x ^ 2) * (k : ℤ) +
            (-1 + x) * (k : ℤ) ^ 2) * (k : ℤ) ^ 3) * U k := by
      simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hq, h3, m1]
    ring

theorem momU (p s M : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : M = p ^ s) :
    ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) * ((j : ℤ) * (3 * M - j)) -
        (M : ℤ) ^ 2 * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) =
      2 * (M : ℤ) ^ 2 * (2 * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) -
        3 * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ)) ∧
    (p : ℤ) ^ (4 * s) ∣ ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
      (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4) := by
  have hpos : 0 < M := by rw [hM]; exact pow_pos hp.pos s
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hx : (M : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc := coreU M (M : ℤ) hx
    (fun k => ((M.choose k ^ 2 * (M + k).choose k : ℕ) : ℤ))
    (fun k => ((M.choose k ^ 2 * (M + k - 1).choose k : ℕ) : ℤ))
    (fun k => by rw [hm]; exact recU m k)
    (by simp)
    (fun k => by rw [hm]; exact TU m k)
  refine ⟨hc.1, ?_⟩
  have h2 := hc.2
  set x : ℤ := (M : ℤ) with hxdef
  have hpx : (p : ℤ) ∣ x := by
    rw [hxdef, hM]; push_cast; exact dvd_pow_self _ (by omega)
  set G := ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
      (3 * x ^ 3 * j - 2 * x ^ 2 * j ^ 2 + 6 * x * j ^ 3 - (j : ℤ) ^ 4) with hG
  have hx4 : x ^ 4 = (p : ℤ) ^ (4 * s) := by rw [hxdef, hM]; push_cast; ring
  have hDG : (p : ℤ) ^ (4 * s) ∣ G * ((x - 1) * (x - 2)) := by
    rw [mul_comm G, h2, ← hx4]
    exact dvd_mul_right _ _
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p : ℤ) ∣ (x - 1) * (x - 2) := by
    intro h
    have e : (2 : ℤ) = (x - 1) * (x - 2) - x * (x - 3) := by ring
    have h2' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by
      push_cast; rw [e]; exact dvd_sub h (dvd_mul_of_dvd_left hpx _)
    exact not_dvd_small p 2 hp h5 (Or.inl rfl) h2'
  have hcop : IsCoprime ((p : ℤ) ^ (4 * s)) ((x - 1) * (x - 2)) :=
    ((hpZ.coprime_iff_not_dvd).mpr hnd).pow_left
  exact hcop.dvd_of_dvd_mul_right hDG

theorem main : (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ l u : ℤ, (p : ℤ) ^ 3 ∣ l ∧ (p : ℤ) ^ 4 ∣ u ∧ ∀ a b e : ℕ, p ^ e ∣ a * b * (a + b) → (p : ℤ) ^ (e + 6) ∣ ((∏ i ∈ Finset.range (p * (a + b)), (if p ∣ i then 1 else i) : ℕ) : ℤ) - ((∏ i ∈ Finset.range (p * a), (if p ∣ i then 1 else i) : ℕ) : ℤ) * ((∏ i ∈ Finset.range (p * b), (if p ∣ i then 1 else i) : ℕ) : ℤ) * (1 + l * ((a * b * (a + b) : ℕ) : ℤ) + u * ((a * b * (a + b) : ℕ) : ℤ) * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ))) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k) → (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 2 * (∑ k ∈ Finset.range (p ^ r + 1), (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ (∑ k ∈ Finset.range (p ^ (r - 1) + 1), (p ^ (r - 1)).choose k ^ 2 * (p ^ (r - 1) + k - 1).choose k) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) := by
  intro h1 h2 p r hp h5 hr
  obtain ⟨l, u, hl, hu, hK⟩ := h1 p hp h5
  have hoff := h2 p r hp h5 hr
  have hm3 := OMA.A357506Steps.CosterMod3a.main_b p (r - 1) hp h5 (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = p ^ (r - 1) := ⟨_, rfl⟩
  rw [← hM] at hm3 ⊢
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ hp.pos
  have hN : p ^ r = p * M := by rw [hM, ← pow_succ']; congr 1; omega
  have hF : ∀ c, (p * c)! = p ^ c * c ! * ∏ m ∈ range (p * c), (if p ∣ m then 1 else m) :=
    fun c => fac_mul p c hp
  have hcop : ∀ c, Nat.Coprime (∏ m ∈ range (p * c), (if p ∣ m then 1 else m)) p :=
    fun c => F_cop p (p * c) hp
  have hsum : (p : ℤ) ^ (3 * r + 3) ∣ ∑ j ∈ range (M + 1),
      ((((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4)))) :=
    Finset.dvd_sum fun j hj => termU p r M hp h5 hr hM _ hF hcop l u hl hu hK j
      (by rw [mem_range] at hj; omega)
  have hsplit : ∑ j ∈ range (M + 1),
      ((((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ) -
      ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        (1 + l * ((M : ℤ) * (j * (3 * M - j))) +
          u * ((M : ℤ) * (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 -
            (j : ℤ) ^ 4)))) =
      ∑ j ∈ range (M + 1), (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ) -
      ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) -
      l * M * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        ((j : ℤ) * (3 * M - j)) -
      u * M * ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit] at hsum
  have hkr := kr p r M hp hr hM _ hF hcop l u hu hK
  have hmom := momU p (r - 1) M hp h5 (by omega) hM
  have hsp := split_sum p M hp.pos (fun k => (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k)
  rw [← hN] at hsp
  have hB : (aperyB M : ℤ) = ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j).choose j : ℕ) : ℤ) := by
    simp only [aperyB, Nat.cast_sum]
  have h3z := Nat.modEq_iff_dvd.1 hm3
  set PM := ∑ k ∈ range (M + 1), M.choose k ^ 2 * (M + k - 1).choose k with hPM
  have hPMz : (PM : ℤ) = ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) := by
    rw [hPM, Nat.cast_sum]
  rw [← hPMz] at hsum hmom
  rw [← hB] at hmom
  set Off := ∑ k ∈ (range (p ^ r + 1)).filter (fun k => ¬ p ∣ k),
    (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k with hOff
  set PN := ∑ k ∈ range (p ^ r + 1), (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k with hPN
  have hPNz : (PN : ℤ) = (Off : ℤ) + ∑ j ∈ range (M + 1),
      (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ) := by
    rw [hsp, Nat.cast_add]
    congr 1
    exact Nat.cast_sum _ _
  have hoffz : (p : ℤ) ^ (3 * r + 3) ∣ (Off : ℤ) := by exact_mod_cast hoff
  have hH3 : (p : ℤ) ^ 3 ∣ 2 * (aperyB M : ℤ) - 3 * (PM : ℤ) := by
    push_cast at h3z; exact h3z
  set S1 := ∑ j ∈ range (M + 1),
      (((p ^ r).choose (p * j) ^ 2 * (p ^ r + p * j - 1).choose (p * j) : ℕ) : ℤ)
  set A := ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        ((j : ℤ) * (3 * M - j))
  set G := ∑ j ∈ range (M + 1), ((M.choose j ^ 2 * (M + j - 1).choose j : ℕ) : ℤ) *
        (3 * (M : ℤ) ^ 3 * j - 2 * (M : ℤ) ^ 2 * j ^ 2 + 6 * (M : ℤ) * j ^ 3 - (j : ℤ) ^ 4)
  set K1 := (2 * M).choose M with hK1
  set Kr := (2 * p ^ r).choose (p ^ r) with hKr
  rw [Nat.modEq_iff_dvd]
  push_cast
  have hMz : (M : ℤ) = (p : ℤ) ^ (r - 1) := by rw [hM]; push_cast; ring
  have d4 : (p : ℤ) ^ (3 * r + 3) ∣ l * (M : ℤ) * ((M : ℤ) ^ 2 * (2 * (aperyB M : ℤ) - 3 * (PM : ℤ))) := by
    have e : (p : ℤ) ^ (3 * r + 3) = (p : ℤ) ^ 3 * (p : ℤ) ^ (r - 1) * (((p : ℤ) ^ (r - 1)) ^ 2 * (p : ℤ) ^ 3) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [e, hMz]
    exact mul_dvd_mul (mul_dvd_mul hl dvd_rfl) (mul_dvd_mul dvd_rfl hH3)
  have d5 : (p : ℤ) ^ (3 * r + 3) ∣ u * M * G := by
    have e : (p : ℤ) ^ (3 * r + 3) = (p : ℤ) ^ 4 * (p : ℤ) ^ (r - 1) * (p : ℤ) ^ (2 * r) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    exact mul_dvd_mul (mul_dvd_mul hu (by rw [hMz])) ((pow_dvd_pow _ (by omega)).trans hmom.2)
  have e : (PM : ℤ) * ((K1 : ℤ) + (Kr : ℤ)) - 2 * (PN : ℤ) * (K1 : ℤ) =
      (PM : ℤ) * ((Kr : ℤ) - (K1 : ℤ) - 2 * l * (M : ℤ) ^ 3 * (K1 : ℤ)) - 2 * (K1 : ℤ) * (Off : ℤ) -
        2 * (K1 : ℤ) * (S1 - PM - l * M * A - u * M * G) -
        4 * (K1 : ℤ) * (l * (M : ℤ) * ((M : ℤ) ^ 2 * (2 * (aperyB M : ℤ) - 3 * (PM : ℤ)))) -
        2 * (K1 : ℤ) * (u * M * G) := by
    rw [hPNz]
    linear_combination (-2 * (K1 : ℤ) * l * (M : ℤ)) * hmom.1
  rw [e]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_sub (Dvd.dvd.mul_left hkr _) (Dvd.dvd.mul_left hoffz _))
    (Dvd.dvd.mul_left hsum _)) (Dvd.dvd.mul_left d4 _)) (Dvd.dvd.mul_left d5 _)

end OMA.R_oeis_a357506_R1_H2_R1_H2_R1_H2_R1

-- ===== HP2 =====
theorem OMA.A357506Full.stepHP2 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → p ^ (3 * r + 3) ∣ ∑ k ∈ (Finset.range (p ^ r + 1)).filter (fun k => ¬ p ∣ k), (p ^ r).choose k ^ 2 * (p ^ r + k - 1).choose k) := by
  intro p r hp h5 hr
  exact OMA.A357506Steps.CosterSPA.SPA p r hp h5 hr

namespace OMA.A357506Full

theorem stepH1 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 6 * OMA.S_oeis_a357506.aperyB (p ^ r) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) ≡ OMA.S_oeis_a357506.aperyB (p ^ (r - 1)) * ((2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * (2 * p ^ r).choose (p ^ r)) [MOD p ^ (3 * r + 3)]) :=
  OMA.R_oeis_a357506_R1_H2_R1_H1_R1.main stepSA
    (OMA.R_oeis_a357506_R1_H2_R1_H1_R1_H2_R1.main stepBlock stepMoment)
    OMA.A357506Steps.CosterMod3a.main_a

theorem stepH2 : (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → 2 * OMA.S_oeis_a357506.aperyB (p ^ r - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) + 5 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ r).choose (p ^ r) ≡ 7 * OMA.S_oeis_a357506.aperyB (p ^ (r - 1) - 1) * (2 * p ^ (r - 1)).choose (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]) :=
  OMA.R_oeis_a357506_R1_H2_R1_H2_R1.main stepH1
    (OMA.R_oeis_a357506_R1_H2_R1_H2_R1_H2_R1.main stepBlock stepHP2)
    OMA.A357506Steps.CosterMod3a.main_b

end OMA.A357506Full

theorem oeis_a357506_case2Proof : OMA.R_oeis_a357506_R1.H2 :=
  OMA.R_oeis_a357506_R1_H2_R1.main OMA.A357506Full.stepH1 OMA.A357506Full.stepH2 OMA.A357506Full.jacobsthal


theorem OMA.solution : type_of% @OMA.S_oeis_a357506.main :=
  OMA.R_oeis_a357506_R1.main oeis_a357506_case1Proof oeis_a357506_case2Proof

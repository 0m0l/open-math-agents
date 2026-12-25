import OMAReductions.R_mo_490792_R2_H2_R1

/-!
Euler's theorem transfers an earlier divisor. No fixed sieve covers
the residual class, even after all perfect powers are removed.
The seed is 35 times the square of a product of primes. A fresh
prime factor preserves both congruences and occurs exactly once.
-/

open OMA.R_mo_490792_R2_H2_R1

namespace LeylandRough

def F (n : ℕ) := n ^ 6 + 6 ^ n

def Passes (B n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ B →
    ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p ≠ 0

def PrimitiveIndex (n : ℕ) : Prop := ∀ a k : ℕ, 2 ≤ k → n ≠ a ^ k

def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, m % 42 = 35 ∧ F m < n ∧ n ≡ m [MOD F m] ∧ n ≡ m [MOD (F m).totient]

private lemma prime_square {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p ^ 2 % 6 = 1 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with q | q <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with q | q <;> omega
  have h : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rw [Nat.pow_mod]
  rcases h with e|e <;> rw [e]

private lemma prod_squares (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) :
    (∏ p ∈ s, p ^ 2) % 6 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have t := hs p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert h, Nat.mul_mod, prime_square t.1 t.2,
      ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]

theorem seed (B : ℕ) : ∃ m : ℕ, m % 42 = 35 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ B → p ∣ m := by
  let s := (Finset.Icc 5 B).filter Nat.Prime
  let a := ∏ p ∈ s, p ^ 2
  have ha : a % 6 = 1 := prod_squares s fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  refine ⟨35 * a, by omega, ?_⟩
  intro p hp h5 hb
  have hm : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h5,hb⟩,hp⟩
  exact dvd_mul_of_dvd_right ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
    (Finset.dvd_prod_of_mem (fun t : ℕ => t ^ 2) hm)) _

theorem passes_of_divisors {B n : ℕ}
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ B → p ∣ n) : Passes B n := by
  intro p hp h5 hb
  rw [Nat.mod_eq_zero_of_dvd (h p hp h5 hb), zero_pow (by decide : 6 ≠ 0), zero_add]
  intro hz
  have hd := hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz)
  have h6 := Nat.le_of_dvd (by decide : 0 < 6) hd
  have : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
  have : p = 5 := by omega
  subst p
  exact (by decide : ¬ 5 ∣ 6) hd

theorem primitive_mul {m r : ℕ} (hm : 0 < m) (hr : r.Prime) (h : m < r) :
    PrimitiveIndex (m * r) := by
  intro a k hk he
  have hd : r ∣ a := hr.dvd_of_dvd_pow (he ▸ dvd_mul_left r m : r ∣ a ^ k)
  have h2 : r ^ 2 ∣ m * r := by
    rw [he]
    exact (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow a hk)
  rw [sq] at h2
  have hd' := Nat.dvd_of_mul_dvd_mul_right hr.pos h2
  exact (Nat.not_le_of_gt h) (Nat.le_of_dvd hm hd')

theorem coprime_F {m : ℕ} (hm : m % 42 = 35) : Nat.Coprime 6 (F m) := by
  have h0 : 0 < m := by omega
  have he : m % 6 = 5 := by omega
  have hc : Nat.Coprime 6 m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, he]
    decide
  exact (Nat.coprime_add_iff_left (dvd_pow_self 6 h0.ne')).mpr (hc.pow_right 6)

/-- An old value itself divides every member of this infinite progression. -/
theorem lift_factor {m n : ℕ} (hm : m % 42 = 35) (hle : m ≤ n)
    (hn : n ≡ m [MOD F m]) (he : n ≡ m [MOD (F m).totient]) : F m ∣ F n := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he.symm
  have hp : 6 ^ n ≡ 6 ^ m [MOD F m] := by
    rw [ht, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      ((Nat.ModEq.pow_totient (coprime_F hm)).pow t).mul_left (6 ^ m)
  exact Nat.modEq_zero_iff_dvd.mp (((hn.pow 6).add hp).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (F m))))


theorem F_large {m : ℕ} (_hm : 0 < m) : m < F m := by
  exact lt_of_le_of_lt (Nat.le_self_pow (by decide : 6 ≠ 0) m)
    (Nat.lt_add_of_pos_right (by positivity))

theorem earlier_composite {n : ℕ} (h : Earlier n) : ¬ (F n).Prime := by
  obtain ⟨m,hm,hlt,hn,he⟩ := h
  have hb := F_large (m := m) (by omega)
  have hbn := F_large (m := n) (by omega)
  exact Nat.not_prime_of_dvd_of_lt (lift_factor hm (by omega) hn he) (by omega) (by omega)

/-- No finite list of test primes suffices, even if perfect powers are first excluded.
The proper factor can be taken to be the entire value at an earlier index. -/
theorem primitive_composites (B C : ℕ) :
    ∃ n : ℕ, C < n ∧ n % 42 = 35 ∧ Passes B n ∧ PrimitiveIndex n ∧
      Earlier n ∧ ¬ (F n).Prime := by
  obtain ⟨m,hm,hs⟩ := seed B
  have hmpos : 0 < m := by omega
  have hmF := F_large hmpos
  have hF : 0 < F m := by omega
  have hT := Nat.totient_pos.mpr hF
  let D := 42 * F m * (F m).totient
  have hD : D ≠ 0 := by unfold D; positivity
  obtain ⟨r,hr,hb,hr1⟩ := Nat.exists_prime_gt_modEq_one (C + F m) hD
  have hrn : r ≤ m * r := Nat.le_mul_of_pos_left r hmpos
  have hx : m * r ≡ m [MOD D] := by simpa only [mul_one] using hr1.mul_left m
  have h42 : m * r ≡ m [MOD 42] :=
    hx.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h1 : m * r ≡ m [MOD F m] :=
    hx.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h2 : m * r ≡ m [MOD (F m).totient] := hx.of_dvd (dvd_mul_left _ _)
  have hpre : Earlier (m * r) := ⟨m,hm,by omega,h1,h2⟩
  have hc := primitive_mul hmpos hr (by omega)
  refine ⟨m*r, by omega, Eq.trans h42 hm, ?_, hc, hpre, earlier_composite hpre⟩
  exact passes_of_divisors fun p hp h5 hb' => dvd_mul_of_dvd_left (hs p hp h5 hb') _

end LeylandRough

theorem OMA.solution : OMA.R_mo_490792_R2_H2_R1.H1 := by
  intro n h
  exact LeylandRough.earlier_composite h

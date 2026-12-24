import OMAReductions.R_oeis_a047363_R1
import Mathlib

/-!
# Local prime progressions and a Liouville criterion for cubic pairs
Credit: @connoranderson

The choice between residues one and two is inspired by @perturbedmuffin,
reductions/oeis-a047363.R2.lean. Here it is used simultaneously over a finite set.
-/

open Finset ArithmeticFunction Filter
namespace OMA.R_oeis_a047363_R1_H1_R1

/-- Simultaneous avoidance of both signs at each prime, including 2, 3 and 7. -/
theorem local_pair {m : ℕ} (hm : m % 7 = 0) {q : ℕ} (hq : Nat.Prime q) :
    ∃ r : ℕ, ¬q ∣ r ∧ ¬(r^3 ≡ 6*m [MOD q]) ∧ ¬q ∣ r^3+6*m := by
  by_cases h : q ∣ 6*m
  · refine ⟨1, hq.not_dvd_one, ?_, ?_⟩
    · intro he
      exact hq.not_dvd_one (by simpa using (he.dvd_iff (dvd_refl q)).mpr h)
    · simpa using (show ¬q ∣ 1+6*m by
        rw [Nat.dvd_add_left h]
        exact hq.not_dvd_one)
  have h2 : q ≠ 2 := by rintro rfl; exact h (dvd_mul_of_dvd_left (by decide) m)
  have h3 : q ≠ 3 := by rintro rfl; exact h (dvd_mul_of_dvd_left (by decide) m)
  have h7 : q ≠ 7 := by
    rintro rfl
    exact h (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hm) 6)
  have hnd : ¬q ∣ 7 := fun hd =>
    h7 (((show Nat.Prime 7 by decide).eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
  have hn9 : ¬q ∣ 9 := by
    intro hd
    have hq3 : q ∣ 3 := (hq.dvd_mul.mp (show q ∣ 3*3 from hd)).elim id id
    exact h3 ((Nat.prime_three.eq_one_or_self_of_dvd q hq3).resolve_left hq.ne_one)
  by_cases hb : (1 ≡ 6*m [MOD q]) ∨ q ∣ 1+6*m
  · refine ⟨2, fun hd => h2 ((Nat.prime_two.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one),
      ?_, ?_⟩
    · intro he
      rcases hb with h1|h1
      · have he' : 8 ≡ 1 [MOD q] := he.trans h1.symm
        exact hnd ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 8)).mp he'.symm)
      · exact hn9 (((he.add_left 1).dvd_iff (dvd_refl q)).mpr h1)
    · intro hd
      rcases hb with h1|h1
      · exact hn9 (((h1.add_left 8).dvd_iff (dvd_refl q)).mpr hd)
      · have h' : q ∣ (8+6*m)-(1+6*m) := Nat.dvd_sub hd h1
        rw [Nat.add_sub_add_right] at h'
        exact hnd h'
  · exact ⟨1, hq.not_dvd_one, by simpa using (not_or.mp hb).1, by simpa using (not_or.mp hb).2⟩


/-- For each fixed sieve there are arbitrarily large prime inputs surviving
both translates, even without assuming that the shift is a noncube. -/
theorem fixed_sieve {m : ℕ} (hm : m % 7 = 0) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    Set.Infinite {p : ℕ | p.Prime ∧ 6*m+1 < p ∧
      ∀ q ∈ s, ¬q ∣ p^3-6*m ∧ ¬q ∣ p^3+6*m} := by
  classical
  have ha : ∀ q : ℕ, ∃ r : ℕ, q ∈ s →
      ¬q ∣ r ∧ ¬(r^3 ≡ 6*m [MOD q]) ∧ ¬q ∣ r^3+6*m := by
    intro q
    by_cases hq : q ∈ s
    · obtain ⟨r,h⟩ := local_pair hm (hs q hq)
      exact ⟨r, fun _ => h⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose a ha using ha
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset a (fun q => q) s
    (fun q h => (hs q h).ne_zero) (fun p hp q hq h => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr h)
  have hcop : Nat.Coprime r (∏ q ∈ s, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    exact ((hs q hq).coprime_iff_not_dvd.mpr fun h =>
      (ha q hq).1 (((hr q hq).dvd_iff (dvd_refl q)).mp h)).symm
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p,hp,hp',he⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (6*m+1))
    (prod_ne_zero_iff.mpr fun q h => (hs q h).ne_zero) hcop
  have hm' := lt_of_le_of_lt (le_max_right _ _) hp
  refine ⟨p, ⟨hp', hm', ?_⟩, lt_of_le_of_lt (le_max_left _ _) hp⟩
  intro q hq
  have hx := ((he.of_dvd (dvd_prod_of_mem (fun q => q) hq)).trans (hr q hq)).pow 3
  refine ⟨fun h => (ha q hq).2.1 (hx.symm.trans ?_), fun h =>
    (ha q hq).2.2 (((hx.add_right (6*m)).dvd_iff (dvd_refl q)).mp h)⟩
  have hle : 6*m ≤ p^3 :=
    (show 6*m ≤ p by omega).trans (Nat.le_self_pow (by decide) _)
  exact ((Nat.modEq_iff_dvd' hle).mpr h).symm


theorem prime_sign {p : ℕ} (hp : Nat.Prime p) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

/-- With every prime divisor above p, a number below the next cube is
either prime or a product of exactly two primes, counting multiplicity. -/
theorem rough_sign {p n : ℕ} (hn : 2 ≤ n) (hb : n < (p+1)^3)
    (hr : p < n.minFac) :
    liouville n = if n.Prime then -1 else 1 := by
  split_ifs with h
  · exact prime_sign h
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  let r := n / n.minFac
  have he : n.minFac * r = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hqr : n.minFac ≤ r := Nat.minFac_le_div (by omega) h
  have hr2 := hq.two_le.trans hqr
  have hpr : r.Prime := by
    by_contra hnp
    have hdiv : r ∣ n := ⟨n.minFac, by rw [mul_comm, he]⟩
    have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime
      (show r ≠ 1 by omega)).two_le ((Nat.minFac_dvd r).trans hdiv)
    have hsq := Nat.minFac_sq_le_self (show 0 < r by omega) hnp
    apply hb.not_ge
    calc
      (p+1)^3 = (p+1)*(p+1)^2 := by ring
      _ ≤ n.minFac*r := Nat.mul_le_mul hr
        ((Nat.pow_le_pow_left (le_trans hr hmin) 2).trans hsq)
      _ = n := he
  calc
    liouville n = liouville (n.minFac * r) := congrArg _ he.symm
    _ = 1 := by rw [liouville_apply_mul, prime_sign hq, prime_sign hpr]; norm_num


/-- Exact two-sign transform at a single surviving input. -/
theorem cubic_indicator {c p : ℕ} (hc : c+1 < p^2)
    (hl : p < (p^3-c).minFac) (hu : p < (p^3+c).minFac) :
    (if Nat.Prime (p^3-c) ∧ Nat.Prime (p^3+c) then (4 : ℤ) else 0) =
      1 - (liouville (p^3-c) + liouville (p^3+c)) +
        liouville (p^3-c) * liouville (p^3+c) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have h : p^2 ≤ p^3 := Nat.pow_le_pow_right hp (by decide)
  have hb : p^3+c < (p+1)^3 := by nlinarith
  rw [rough_sign (by omega : 2 ≤ p^3-c) (by omega) hl,
      rough_sign (by omega : 2 ≤ p^3+c) hb hu]
  by_cases hm : Nat.Prime (p^3-c) <;> by_cases hp : Nat.Prime (p^3+c) <;>
    norm_num [hm, hp]

theorem exact_count {c : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, c+1 < p^2 ∧ p < (p^3-c).minFac ∧ p < (p^3+c).minFac) :
    4 * (((s.filter fun p => Nat.Prime (p^3-c) ∧ Nat.Prime (p^3+c)).card) : ℤ) =
      (s.card : ℤ) - (∑ p ∈ s, (liouville (p^3-c) + liouville (p^3+c))) +
        ∑ p ∈ s, liouville (p^3-c) * liouville (p^3+c) := by
  have hh := sum_congr (s₁ := s) rfl (fun p h =>
    cubic_indicator (hs p h).1 (hs p h).2.1 (hs p h).2.2)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hh
  exact hh

/-- Separate bounds for the first moment and two-point correlation force
a positive proportion among all survivors. -/
theorem density_transfer {c : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, c+1 < p^2 ∧ p < (p^3-c).minFac ∧ p < (p^3+c).minFac)
    (h₁ : 6 * (∑ p ∈ s, (liouville (p^3-c) + liouville (p^3+c))) ≤ (s.card : ℤ))
    (h₂ : -(s.card : ℤ) ≤ 3 * ∑ p ∈ s, liouville (p^3-c) * liouville (p^3+c)) :
    s.card ≤ 8 * (s.filter fun p => Nat.Prime (p^3-c) ∧ Nat.Prime (p^3+c)).card := by
  have h := exact_count hs
  omega

/-- A moving sieve estimate. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    Tendsto (fun X : ℕ => ((range (X+1)).filter fun p =>
      p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac).card)
      atTop atTop

/-- An upper bound on the sum of the first Liouville moments. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    ∀ᶠ X : ℕ in atTop,
      let s := (range (X+1)).filter fun p =>
        p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac
      6 * (∑ p ∈ s, (liouville (p^3-6*m) + liouville (p^3+6*m))) ≤ (s.card : ℤ)

/-- A lower bound on the two-point Liouville correlation. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    ∀ᶠ X : ℕ in atTop,
      let s := (range (X+1)).filter fun p =>
        p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac
      (-(s.card : ℤ)) ≤ 3 * ∑ p ∈ s, liouville (p^3-6*m) * liouville (p^3+6*m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a047363_R1.H1 := by
  intro h₁ h₂ h₃ m hm hn h7
  apply Set.infinite_iff_exists_gt.mpr
  intro L
  have hx := (h₁ m hm hn h7).eventually_gt_atTop (8*(L+1))
  obtain ⟨X,hx',hs',ht'⟩ := (hx.and ((h₂ m hm hn h7).and (h₃ m hm hn h7))).exists
  let s := (range (X+1)).filter fun p =>
    p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac
  let a := s.filter fun p => Nat.Prime (p^3-6*m) ∧ Nat.Prime (p^3+6*m)
  have hd : s.card ≤ 8*a.card :=
    density_transfer (c := 6*m) (s := s) (fun p h => (mem_filter.mp h).2.2) hs' ht'
  change 8*(L+1) < s.card at hx'
  have hout : ¬a ⊆ range (L+1) := by
    intro h
    have hu := card_le_card h
    rw [card_range] at hu
    omega
  obtain ⟨p,hp,hL⟩ := not_subset.mp hout
  obtain ⟨hs, hpair⟩ := mem_filter.mp hp
  obtain ⟨_, hp', hl, _⟩ := mem_filter.mp hs
  have hcube : p^2 ≤ p^3 := Nat.pow_le_pow_right hp'.pos (by decide)
  exact ⟨p, ⟨hp', by omega, hpair⟩, by rw [mem_range, not_lt] at hL; exact hL⟩

end OMA.R_oeis_a047363_R1_H1_R1

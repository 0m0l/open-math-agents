import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R2

/-!
A harmonic criterion for a cubic Wieferich congruence. The key integral identity is
`∏ (p + j) = 2^(p-1) * ∏ j` over odd `0 < j < p`. The polynomial `(x-1)*(3-x)`
is additive under multiplication on `1 + p R` in characteristic `p^3`.

Credit: @connoranderson
-/

open Finset
namespace OMA.R_OeisA2326_conjecture2_R1_H2_R2_H2_R1

private lemma split_pairs {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ i ∈ range (2*m), f i =
      (∏ i ∈ range m, f (2*i)) * ∏ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, prod_range_succ, prod_range_succ,
      ih, prod_range_succ, prod_range_succ]
    ac_rfl

private lemma odd_product (m : ℕ) :
    ∏ i ∈ range m, (2*m+1+(2*i+1)) = 2^(2*m) * ∏ i ∈ range m, (2*i+1) := by
  have h := split_pairs (fun i => i+1) m
  rw [two_mul m, prod_range_add] at h
  have he : ∏ i ∈ range m, (2*i+1+1) = 2^m * ∏ i ∈ range m, (i+1) := by
    simp_rw [show ∀ i : ℕ, 2*i+1+1 = 2*(i+1) from fun i => by omega, prod_mul_distrib,
      prod_const, card_range]
  rw [he] at h
  have hc : 0 < ∏ i ∈ range m, (i+1) := prod_pos (fun i _ => by omega)
  have h' : ∏ i ∈ range m, (m+i+1) = 2^m * ∏ i ∈ range m, (2*i+1) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [h]
    ac_rfl
  simp_rw [show ∀ i : ℕ, 2*m+1+(2*i+1) = 2*(m+i+1) from fun i => by omega,
    prod_mul_distrib, prod_const, card_range, h', two_mul, pow_add, mul_assoc]

private lemma odd_unit {p m i : ℕ} (hp : p.Prime) (hm : 2*m+1 = p)
    (hi : i ∈ range m) (k : ℕ) : IsUnit (↑(2*i+1 : ℕ) : ZMod (p^k)) := by
  rw [ZMod.isUnit_iff_coprime]
  rw [mem_range] at hi
  exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right k

private lemma shifted {p m : ℕ} (hp : p.Prime) (hm : 2*m+1 = p) :
    ∏ i ∈ range m, (1 + (p : ZMod (p^3)) * (↑(2*i+1 : ℕ))⁻¹) =
      (2 : ZMod (p^3))^(2*m) := by
  have hu : IsUnit (∏ i ∈ range m, (↑(2*i+1 : ℕ) : ZMod (p^3))) :=
    IsUnit.prod_iff.mpr (fun i hi => odd_unit hp hm hi 3)
  apply hu.mul_right_cancel
  rw [← prod_mul_distrib]
  have hh := congrArg (fun n : ℕ => (n : ZMod (p^3))) (odd_product m)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] at hh
  refine Eq.trans ?_ hh
  refine prod_congr rfl fun i hi => ?_
  rw [hm, Nat.cast_add p, add_mul, one_mul, mul_assoc, mul_comm _ (↑(2*i+1 : ℕ) : ZMod (p^3)),
    ZMod.mul_inv_of_unit _ (odd_unit hp hm hi 3), mul_one, add_comm]

private lemma near_one {R : Type*} [CommRing R] (t : R) (f : ℕ → R) (k : ℕ) :
    ∃ u, ∏ i ∈ range k, (1 + t * f i) = 1 + t*u := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u + f k + t*u*f k, by rw [prod_range_succ, hu]; ring⟩

private lemma log_prod {R : Type*} [CommRing R] {t : R} (ht : t^3 = 0)
    (f : ℕ → R) (m : ℕ) :
    let x := ∏ i ∈ range m, (1 + t * f i)
    (x - 1) * (3 - x) =
      2 * t * (∑ i ∈ range m, f i) - t^2 * ∑ i ∈ range m, (f i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨u, hu⟩ := near_one t f m
    dsimp only at ih ⊢
    rw [prod_range_succ, hu, sum_range_succ, sum_range_succ]
    rw [hu] at ih
    linear_combination ih - (2*u^2*f m + 2*u*(f m)^2 + t*u^2*(f m)^2) * ht

private lemma square_sum {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ i ∈ range p, ((i : ZMod p)⁻¹)^2 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have he : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^2 = ∑ x : ZMod p, (x⁻¹)^2 := by
    refine sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
    · exact fun x _ => ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [he]
  have h := Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2))
    (fun x => (x⁻¹)^2)
  change ∑ x : ZMod p, (((2 : ZMod p)⁻¹ * x)⁻¹)^2 = _ at h
  simp only [mul_inv, inv_inv, mul_pow, ← mul_sum] at h
  apply (mul_eq_zero.mp (show (3 : ZMod p) * (∑ x : ZMod p, (x⁻¹)^2) = 0 from
    by linear_combination h)).resolve_left h3

private lemma odd_square_sum {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2*m+1 = p) :
    ∑ i ∈ range m, ((↑(2*i+1 : ℕ) : ZMod p)⁻¹)^2 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := fun i : ℕ => ((i : ZMod p)⁻¹)^2
  have he : ∑ i ∈ range m, f (2*i+1+1) = ∑ i ∈ range m, f (2*i+1) := by
    rw [← sum_range_reflect (fun i => f (2*i+1)) m]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : (↑(2*i+1+1 : ℕ) : ZMod p) = -↑(2*(m-1-i)+1 : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show 2*i+1+1+(2*(m-1-i)+1) = p by omega,
        ZMod.natCast_self]
    dsimp only [f]
    rw [ht, inv_neg, neg_sq]
  have split : ∀ n : ℕ, ∑ i ∈ range (2*n), f (i+1) =
      (∑ i ∈ range n, f (2*i+1)) + ∑ i ∈ range n, f (2*i+1+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
        ih, sum_range_succ, sum_range_succ]
      abel
  have hz : ∑ i ∈ range (2*m+1), f i = 0 := by rw [hm]; exact square_sum hp h5
  have hf : f 0 = 0 := by simp [f]
  rw [sum_range_succ', split, he, hf, add_zero, ← two_mul] at hz
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (mul_eq_zero.mp hz).resolve_left h2

private lemma lower {a b c : ℕ} [NeZero c] (ha : 0 < a) (hc : a*b = c) (x : ZMod c)
    (d : b ∣ c) :
    (a : ZMod c) * x = 0 ↔ ZMod.castHom d (ZMod b) x = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  exact (show c ∣ a * x.val ↔ b ∣ x.val from by
    conv => lhs; lhs; rw [← hc]
    exact Nat.mul_dvd_mul_iff_left ha)

private lemma lower_sum {p m k : ℕ} (hp : p.Prime) (hm : 2*m+1 = p) (d : k ∣ p^3)
    (e : ℕ) : ZMod.castHom d (ZMod k)
      (∑ i ∈ range m, ((↑(2*i+1 : ℕ) : ZMod (p^3))⁻¹)^e) =
        ∑ i ∈ range m, ((↑(2*i+1 : ℕ) : ZMod k)⁻¹)^e := by
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_pow]
  congr 1
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have h := congrArg (ZMod.castHom d (ZMod k)) (ZMod.mul_inv_of_unit _ (odd_unit hp hm hi 3))
  rwa [map_mul, map_natCast, map_one] at h

private lemma log_zero {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {x : R} (hx : (x-1)^3 = 0) : (x-1)*(3-x) = 0 ↔ x = 1 := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (h2.mul h2).mul_left_cancel
    linear_combination (x+1)*h + hx
  · rintro rfl
    simp

/-- A base-two Fermat congruence modulo the cube is equivalent to a purely additive
test modulo the square. This also holds outside the two classes used in the reduction. -/
theorem harmonic_criterion {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2*m+1 = p) :
    (2 : ZMod (p^3))^(2*m) = 1 ↔
      ∑ i ∈ range m, (↑(2*i+1 : ℕ) : ZMod (p^2))⁻¹ = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := fun i : ℕ => (↑(2*i+1 : ℕ) : ZMod (p^3))⁻¹
  have h2 : IsUnit (2 : ZMod (p^3)) := by
    change IsUnit (↑(2 : ℕ) : ZMod (p^3))
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm.pow_right 3)
  have h3 : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnil : ((2 : ZMod (p^3))^(2*m)-1)^3 = 0 := by
    obtain ⟨u, hu⟩ := near_one (p : ZMod (p^3)) f m
    rw [← shifted hp hm, hu, add_sub_cancel_left, mul_pow, h3, zero_mul]
  have ds : p ∣ p^3 := dvd_pow_self p (by decide)
  have dt : p^2 ∣ p^3 := pow_dvd_pow p (by decide)
  have hs : (p : ZMod (p^3))^2 * (∑ i ∈ range m, (f i)^2) = 0 := by
    rw [← Nat.cast_pow, lower (pow_pos hp.pos 2) (pow_succ p 2).symm _ ds,
      lower_sum hp hm ds 2]
    exact odd_square_sum hp h5 hm
  have hl := log_prod h3 f m
  dsimp only at hl
  rw [shifted hp hm, hs, sub_zero, mul_assoc] at hl
  rw [← log_zero h2 hnil, hl, show ∀ y : ZMod (p^3), 2*y = 0 ↔ y = 0 from
    fun y => ⟨fun hy => h2.mul_left_cancel (hy.trans (mul_zero _).symm),
      fun hy => by rw [hy, mul_zero]⟩, lower hp.pos (by ring) _ dt]
  have ht := lower_sum hp hm dt 1
  simp only [pow_one] at ht
  rw [ht]

/-- For primes in the two nonresidue classes the additive test picks out precisely
the plus factor, even without assuming divisibility by the square. -/
theorem plus_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : p % 8 = 3 ∨ p % 8 = 5) :
    p^3 ∣ 2^(p/2) + 1 ↔ ∑ i ∈ range (p/2), (↑(2*i+1 : ℕ) : ZMod (p^2))⁻¹ = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : p ≠ 2 := by omega
  have ho : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hn
  have hm : 2*(p/2)+1 = p := by omega
  have hs : (2 : ZMod p)^(p/2) = -1 := by
    have h := (legendreSym.eq_pow p 2).symm
    rw [legendreSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight, ho] at h
    have hres : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    simpa [hres] using h
  have hminus : ¬ p ∣ 2^(p/2)-1 := by
    rw [← OMA.R_OeisA2326_conjecture2_R1.two_pow_eq_one_iff, hs]
    intro h
    have : (↑(2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp this)
  rw [← harmonic_criterion hp h5 hm, OMA.R_OeisA2326_conjecture2_R1.two_pow_eq_one_iff,
    mul_comm 2 (p/2), pow_mul, show (2^(p/2))^2 - 1 =
      (2^(p/2)+1)*(2^(p/2)-1) from Nat.sq_sub_sq _ 1]
  exact ⟨fun h => dvd_mul_of_dvd_left h _, hp.prime.pow_dvd_of_dvd_mul_right 3 hminus⟩

/-- Odd harmonic sums of length congruent to one modulo four. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 8 = 3 →
  ∑ i ∈ range (p/2), (↑(2*i+1 : ℕ) : ZMod (p^2))⁻¹ ≠ 0

/-- Odd harmonic sums of length congruent to two modulo four. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 8 = 5 →
  ∑ i ∈ range (p/2), (↑(2*i+1 : ℕ) : ZMod (p^2))⁻¹ ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1_H2_R2.H2 := by
  intro h₁ h₂ p hp hr _ h
  by_cases h5 : 5 ≤ p
  · have hz := (plus_criterion hp h5 hr).mp h
    rcases hr with h3 | h5'
    · exact h₁ p hp h5 h3 hz
    · exact h₂ p hp h5 h5' hz
  · have : p = 3 := by omega
    subst p
    norm_num at h

end OMA.R_OeisA2326_conjecture2_R1_H2_R2_H2_R1

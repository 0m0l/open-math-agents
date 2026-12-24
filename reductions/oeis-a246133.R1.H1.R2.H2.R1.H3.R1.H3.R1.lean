import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1

-- Reduction oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H3.R1 of step oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H3
-- Credit: @Pampasgras

/-!
# The range below 2457600 for the product congruence of A246133 (port of a proved range step)

The parent step asks that no prime p ≥ 101 other than 16843 and 2124679, with a list of Bernoulli and
harmonic conditions, has F(p² + p⁴) ≡ F(p²) modulo p⁸, where F(X) = ∏ (k(p-k) + X) over 1 ≤ k ≤ p/2.

The product congruence alone already forces a short sum to vanish, with no Bernoulli number involved:
`crit2`: the congruence gives ∑ k⁻³ ≡ 0 modulo p, the sum over 1 ≤ k ≤ p/2;
`six`: ∑ k⁻³ over 1 ≤ k ≤ p/6 is 15 times that sum modulo p.
Both lemmas and their helpers are copied from the reduction oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1
(the same question on the other route of the tree), because a reduction can only import its own parents.

H1 is the finite search of that reduction, with the same text: the short sum is nonzero for every prime
7 ≤ p < 2457600 other than 16843 and 2124679. H2 is the parent statement with its lower bound raised
from 101 to 2457600. H2 stays open: it is the converse of Wolstenholme's theorem for prime powers.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1

open Finset

-- The three lemmas below are copied from reductions/oeis-a246133.R1.H1.R1.H2.R1.lean on main.
lemma isUnit_natCast_zmod (n a : ℕ) (hcop : Nat.Coprime a n) :
    IsUnit ((a : ℕ) : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).2 hcop

lemma zmod_mul_inv_of_coprime (n a : ℕ) (hcop : Nat.Coprime a n) :
    (a : ZMod n) * ((a : ZMod n))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_natCast_zmod n a hcop)

lemma castHom_inv_of_coprime (m n : ℕ) (hmn : m ∣ n) (a : ℕ) (hcop : Nat.Coprime a n) :
    ZMod.castHom hmn (ZMod m) (((a : ZMod n))⁻¹) = ((a : ZMod m))⁻¹ := by
  have hcopm : Nat.Coprime a m := hcop.coprime_dvd_right hmn
  have hu : IsUnit ((a : ZMod m)) := isUnit_natCast_zmod m a hcopm
  have h1 : ZMod.castHom hmn (ZMod m) ((a : ZMod n) * ((a : ZMod n))⁻¹) =
      ZMod.castHom hmn (ZMod m) 1 := by
    rw [zmod_mul_inv_of_coprime n a hcop]
  rw [map_mul, map_one, map_natCast] at h1
  have h2 : (a : ZMod m) * ((a : ZMod m))⁻¹ = 1 := zmod_mul_inv_of_coprime m a hcopm
  exact hu.mul_left_cancel (h1.trans h2.symm)

-- The lemmas pair2, reidx, descend, crit2, six_dil, six_refl, six_d2, six_d3 and six are copied from
-- reductions/oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.lean on main.
/-- Pairing identities modulo P⁸ for the reciprocals a = 1/x and b = 1/(P-x). -/
lemma pair2 {R : Type*} [CommRing R] (P x y a b : R)
    (h : x + y = P) (ha : x * a = 1) (hb : y * b = 1) (hn : P ^ 8 = 0) :
    (x * y + P ^ 2 + P ^ 4 =
        (x * y + P ^ 2) * (1 - (-P ^ 4) * (a * b - P ^ 2 * (a * b) ^ 2)) ∧
      P ^ 6 * (a * b - P ^ 2 * (a * b) ^ 2) = -(P ^ 6 * a ^ 2 + P ^ 7 * a ^ 3)) ∧
    P ^ 6 * (a ^ 2 + b ^ 2) = 2 * P ^ 6 * a ^ 2 + 2 * P ^ 7 * a ^ 3 := by
  have hs : a + b = P * (a * b) := by
    linear_combination a * b * h - b * ha - a * hb
  have he : x * y * (a * b) = 1 := by rw [mul_mul_mul_comm, ha, hb, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination (P ^ 6 * (a * b) - P ^ 4) * he + (a * b) ^ 2 * hn
  · linear_combination (P ^ 6 * a + P ^ 7 * a ^ 2) * hs + (a ^ 3 * b - (a * b) ^ 2) * hn
  · linear_combination (P ^ 6 * (b - a) + P ^ 7 * a * b - 2 * P ^ 7 * a ^ 2) * hs +
      (a ^ 2 * b ^ 2 - 2 * a ^ 3 * b) * hn

/-- Re-index a sum over 1..p-1 (p odd) by k ↦ d*k and k ↦ p - d*k for d = 1 or d = 2. -/
lemma reidx {M : Type*} [AddCommMonoid M] (u : ℕ → M) (p d : ℕ) (ho : p % 2 = 1)
    (hd : d = 1 ∨ d = 2) :
    ∑ j ∈ Ico 1 p, u j = ∑ k ∈ Ico 1 (p / 2 + 1), (u (d * k) + u (p - d * k)) := by
  rw [sum_add_distrib,
    ← sum_filter_add_sum_filter_not (Ico 1 p) (fun j => j % d = 0 ∧ j / d ≤ p / 2)]
  refine congrArg₂ (· + ·)
    (sum_nbij' (fun k => d * k) (fun j => j / d) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
    (sum_nbij' (fun k => p - d * k) (fun j => (p - j) / d) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
  (intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; rcases hd with rfl | rfl <;> omega)

/-- If p⁷x = 0 in ZMod (p⁸), then x reduces to 0 modulo p. -/
lemma descend {p : ℕ} (h : p.Prime) (x : ZMod (p ^ 8)) (hx : (p : ZMod (p ^ 8)) ^ 7 * x = 0) :
    ZMod.castHom (dvd_pow_self p (by decide) : p ∣ p ^ 8) (ZMod p) x = 0 := by
  have : NeZero (p ^ 8) := ⟨(pow_pos h.pos _).ne'⟩
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos h.pos 7)).mp
    ((dvd_of_eq (show p ^ 7 * p = p ^ 8 by ring)).trans hx)

lemma crit2 (p : ℕ) (hp : p.Prime) (hl : 7 ≤ p)
    (hc : (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2 + p^4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2) [MOD p^8]) :
    ∑ k ∈ Ico 1 (p / 2 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 := by
  let R := ZMod (p ^ 8)
  let P : R := p
  let a := fun k : ℕ => (k : R)⁻¹
  let S := Ico 1 (p / 2 + 1)
  let g := fun k : ℕ => a k * a (p-k) - P^2 * (a k * a (p-k))^2
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have cop (k : ℕ) (hk : k ∈ Ico 1 p) : k.Coprime (p ^ 8) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    exact ((Nat.coprime_of_lt_prime (by omega) h2 hp).symm).pow_right _
  have inv (k : ℕ) (hk : k ∈ Ico 1 p) : (k : R) * a k = 1 :=
    ZMod.coe_mul_inv_eq_one k (cop k hk)
  have nil : P ^ 8 = 0 := by
    change (p : ZMod (p ^ 8)) ^ 8 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have fact (k : ℕ) (hk : k ∈ S) := (pair2 P k ((p-k : ℕ) : R) (a k) (a (p-k))
    (by rw [← Nat.cast_add, Nat.add_sub_of_le (by have := mem_Ico.mp hk; omega)])
    (inv k (mem_Ico.mpr (by have := mem_Ico.mp hk; omega)))
    (inv (p-k) (mem_Ico.mpr (by have := mem_Ico.mp hk; omega))) nil).1
  have hN : IsUnit ((∏ k ∈ S, (k * (p-k) + p^2) : ℕ) : R) := by
    refine isUnit_natCast_zmod _ _ (Nat.Coprime.prod_left fun k hk => Nat.Coprime.pow_right 8 ?_)
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [sq, Nat.coprime_add_mul_right_left]
    exact Nat.Coprime.mul_left (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have h2 : ((∏ k ∈ S, (k * (p-k) + p^2) : ℕ) : R) * (1 - (-P^4) * ∑ k ∈ S, g k) =
      ((∏ k ∈ S, (k * (p-k) + p^2 + p^4) : ℕ) : R) := by
    rw [← OMA.R_oeis_a246133_R1.prod_one_sub_of_sq_zero _ (by linear_combination nil),
      Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact (fact k hk).1.symm
  have h3 := hN.mul_left_cancel
    ((h2.trans ((ZMod.natCast_eq_natCast_iff ..).mpr hc)).trans (mul_one _).symm)
  have e6 : P^6 * ∑ k ∈ S, g k = -(P^6 * ∑ k ∈ S, a k ^ 2 + P^7 * ∑ k ∈ S, a k ^ 3) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun k hk => (fact k hk).2
  have key (d : ℕ) (hd : d = 1 ∨ d = 2) (c : R) (hdc : (d : R) * c = 1) :
      P^6 * ∑ j ∈ Ico 1 p, a j ^ 2 =
        2 * c^2 * (P^6 * ∑ k ∈ S, a k ^ 2) + 2 * c^3 * (P^7 * ∑ k ∈ S, a k ^ 3) := by
    rw [reidx (fun j => a j ^ 2) p d ho hd, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    obtain ⟨l1, u1⟩ : 1 ≤ d * k ∧ d * k < p := by rcases hd with rfl | rfl <;> omega
    have i1 := inv _ (mem_Ico.mpr ⟨l1, u1⟩)
    have t := (pair2 P _ _ _ _ (by rw [← Nat.cast_add, Nat.add_sub_of_le u1.le]) i1
      (inv (p - d * k) (mem_Ico.mpr (by omega))) nil).2
    rw [Nat.cast_mul] at i1
    have ac : a (d * k) = c * a k := by
      linear_combination c * a k * i1 - a (d * k) * (k : R) * a k * hdc -
        a (d * k) * inv k (mem_Ico.mpr ⟨lo, by omega⟩)
    rw [ac] at t ⊢
    linear_combination t
  have i2 : (2 : R) * a 2 = 1 := inv 2 (mem_Ico.mpr (by omega))
  have fin0 : P^7 * ∑ k ∈ S, a k ^ 3 = 0 := by
    linear_combination 4 * key 2 (.inr rfl) (a 2) i2 - 4 * key 1 (.inl rfl) 1 (by simp) -
      6 * e6 + 6 * P^2 * h3 + (2 * (P^6 * ∑ k ∈ S, a k ^ 2) * (2 * a 2 + 1) +
        P^7 * (∑ k ∈ S, a k ^ 3) * (4 * a 2 ^ 2 + 2 * a 2 + 1)) * i2
  have fin := descend hp _ fin0
  rw [map_sum] at fin
  refine Eq.trans (sum_congr rfl fun k hk => ?_) fin
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  dsimp only [a, R]
  rw [map_pow, castHom_inv_of_coprime _ _ _ _ (cop k (mem_Ico.mpr (by omega)))]


lemma six_dil (p : ℕ) (hp : p.Prime) (d k n i : ℕ) (h : 0 < d ∧ d < p ∧ d * k = n + i * p) :
    ((k : ZMod p))⁻¹ ^ 3 = (d : ZMod p) ^ 3 * ((n : ZMod p))⁻¹ ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := (ZMod.natCast_eq_zero_iff d p).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 h.2.1)
  have e : (d : ZMod p) * k = n := by simpa using congrArg (Nat.cast : ℕ → ZMod p) h.2.2
  rw [← e, mul_inv, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_mul]

lemma six_refl (p : ℕ) (hp : p.Prime) (g : ℕ → ZMod p)
    (hg : ∀ m, g (m + 1) = g m + ((m + 1 : ℕ) : ZMod p)⁻¹ ^ 3) (n : ℕ) :
    ∀ a, a + (a + 2 * n) + 1 = p → g (a + 2 * n) = g a := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro a h
    have e := congrArg (Nat.cast : ℕ → ZMod p) (show a + 1 + 2 * n + 1 + (a + 1) = p by omega)
    rw [Nat.cast_add, ZMod.natCast_self, ← eq_neg_iff_add_eq_zero] at e
    rw [show a + 2 * (n + 1) = a + 1 + 2 * n + 1 by omega, hg, ih (a + 1) (by omega), hg, e,
      inv_neg]
    ring

lemma six_d2 (p : ℕ) (hp : p.Prime) (hl : 7 ≤ p) (h2 : p % 2 = 1) (g : ℕ → ZMod p)
    (h0 : g 0 = 0) (hg : ∀ m, g (m + 1) = g m + ((m + 1 : ℕ) : ZMod p)⁻¹ ^ 3) (m : ℕ) :
    8 * g m = g (m / 2) + (g ((m + p) / 2) - g (p / 2)) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1 + p) / 2 = (m + p) / 2 by omega,
        hg m, hg (m / 2), six_dil p hp 2 (m / 2 + 1) (m + 1) 0 (by omega)]
      linear_combination ih
    · rw [show (m + 1) / 2 = m / 2 by omega, show (m + 1 + p) / 2 = (m + p) / 2 + 1 by omega,
        hg m, hg ((m + p) / 2), six_dil p hp 2 ((m + p) / 2 + 1) (m + 1) 1 (by omega)]
      linear_combination ih

lemma six_d3 (p : ℕ) (hp : p.Prime) (hl : 7 ≤ p) (h3 : p % 3 = 1 ∨ p % 3 = 2) (g : ℕ → ZMod p)
    (h0 : g 0 = 0) (hg : ∀ m, g (m + 1) = g m + ((m + 1 : ℕ) : ZMod p)⁻¹ ^ 3) (m : ℕ) :
    27 * g m = g (m / 3) + (g ((m + p) / 3) - g (p / 3)) +
      (g ((m + 2 * p) / 3) - g (2 * p / 3)) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    obtain h | h | h : (m + 1) % 3 = 0 ∨ (m + 1 + p) % 3 = 0 ∨ (m + 1 + 2 * p) % 3 = 0 := by
      have : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
      omega
    · rw [show (m + 1) / 3 = m / 3 + 1 by omega, show (m + 1 + p) / 3 = (m + p) / 3 by omega,
        show (m + 1 + 2 * p) / 3 = (m + 2 * p) / 3 by omega, hg m, hg (m / 3),
        six_dil p hp 3 (m / 3 + 1) (m + 1) 0 (by omega)]
      linear_combination ih
    · rw [show (m + 1) / 3 = m / 3 by omega, show (m + 1 + p) / 3 = (m + p) / 3 + 1 by omega,
        show (m + 1 + 2 * p) / 3 = (m + 2 * p) / 3 by omega, hg m, hg ((m + p) / 3),
        six_dil p hp 3 ((m + p) / 3 + 1) (m + 1) 1 (by omega)]
      linear_combination ih
    · rw [show (m + 1) / 3 = m / 3 by omega, show (m + 1 + p) / 3 = (m + p) / 3 by omega,
        show (m + 1 + 2 * p) / 3 = (m + 2 * p) / 3 + 1 by omega, hg m, hg ((m + 2 * p) / 3),
        six_dil p hp 3 ((m + 2 * p) / 3 + 1) (m + 1) 2 (by omega)]
      linear_combination ih

lemma six (p : ℕ) (hp : p.Prime) (hl : 7 ≤ p) :
    ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 =
      15 * ∑ k ∈ Ico 1 (p / 2 + 1), ((k : ZMod p))⁻¹ ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p % 2 = 1 := by have := hp.eq_one_or_self_of_dvd 2; omega
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by have := hp.eq_one_or_self_of_dvd 3; omega
  have h12 : ((12 : ℕ) : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 12 p).not.mpr fun h => by
    have := (hp.dvd_factorial (n := 4)).mp (h.trans (by decide)); omega
  suffices H : ∀ g : ℕ → ZMod p, g 0 = 0 →
      (∀ m, g (m + 1) = g m + ((m + 1 : ℕ) : ZMod p)⁻¹ ^ 3) → g (p / 6) = 15 * g (p / 2) from
    H (fun m => ∑ k ∈ Ico 1 (m + 1), ((k : ZMod p))⁻¹ ^ 3) (by simp)
      (fun m => Finset.sum_Ico_succ_top (by omega) _)
  intro g h0 hg
  have A := six_d3 p hp hl h3 g h0 hg (p / 2)
  have B := six_d2 p hp hl h2 g h0 hg (p / 3)
  have R1 := six_refl p hp g hg (p / 2 - p / 6) (p / 6) (by omega)
  have R2 := six_refl p hp g hg (p / 2 - p / 3) (p / 3) (by omega)
  rw [show p / 2 / 3 = p / 6 by omega, show (p / 2 + p) / 3 = p / 2 by omega,
    show (p / 2 + 2 * p) / 3 = p / 6 + 2 * (p / 2 - p / 6) by omega, R1,
    show 2 * p / 3 = p / 3 + 2 * (p / 2 - p / 3) by omega, R2] at A
  rw [show p / 3 / 2 = p / 6 by omega,
    show (p / 3 + p) / 2 = p / 3 + 2 * (p / 2 - p / 3) by omega, R2] at B
  exact mul_left_cancel₀ h12 (by linear_combination (-7 : ZMod p) * A + 2 * B)

/-- A finite search: the short sum of inverse cubes does not vanish below 2457600. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p < 2457600 → p ≠ 16843 → p ≠ 2124679 →
    (∑ k ∈ Finset.Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3) ≠ 0

/-- The parent statement for the primes p ≥ 2457600. Open. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    p ≠ 16843 → p ≠ 2124679 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ≠ 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 ≠ 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2 + p ^ 4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p - k) + p ^ 2) [MOD p ^ 8]

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.H3 := by
  intro f g p hp hlo a0 a1 a2 a3 a4 a5 a6 a7 hc
  by_cases hlt : p < 2457600
  · exact f p hp (by omega) hlt (by assumption) (by assumption)
      (by rw [six p hp (by omega), crit2 p hp (by omega) hc, mul_zero])
  · exact g p hp (by omega) a0 a1 a2 a3 a4 a5 a6 a7 hc

end OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1

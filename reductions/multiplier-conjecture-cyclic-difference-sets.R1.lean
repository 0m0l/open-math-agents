import OMAStatements.S_multiplier_conjecture_cyclic_difference_sets
import Mathlib

-- Reduction multiplier-conjecture-cyclic-difference-sets.R1 (Hall-Ryser multiplier conjecture,
-- cyclic case: a prime p dividing n = k - lam and not dividing v is a multiplier of every
-- (v, k, lam) difference set D in ZMod v).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: Hall's First Multiplier Theorem, the case p > lam
-- (theorem hall). The proof works in the group ring Z[ZMod v] (AddMonoidAlgebra).
-- * Write X for D, X' for -D and u = p as a unit of ZMod v. Counting differences gives
--   X X' = n + lam G, where G is the sum of all group elements (theorem unit_pair), and the same
--   for uX (uX)'.
-- * Modulo p, (uX) = X^p by the Frobenius map (theorem frob), so S = (uX) X' = X^(p-1) X X'
--   = lam k^(p-1) G = lam G mod p. Each coefficient s(x) of S is a count, so s(x) = lam + p t(x)
--   with t(x) >= 0, because lam < p.
-- * S S' = (uX (uX)')(X X') = (n + lam G)^2. Comparing coefficients gives p * sum t = n and
--   sum_g t(g) t(g - h) = 0 for h /= 0, so t is supported on one point g0.
-- * Then S X = n (uX) + lam k G gives n (uX)(y) = n X(y - g0), so pD = D + g0.
-- What is left, p <= lam:
-- H1: p odd.
-- H2: p = 2.

namespace OMA.R_multiplier_conjecture_cyclic_difference_sets_R1

open OMA.S_multiplier_conjecture_cyclic_difference_sets
open Finset AddMonoidAlgebra

/-- The conjecture for odd primes p with p at most lam. -/
def H1 : Prop :=
  ∀ (v k lam : ℕ), lam < k → k < v →
    ∀ D : Finset (ZMod v), IsDifferenceSet v k lam D →
      ∀ p : ℕ, p.Prime → p ∣ k - lam → ¬ p ∣ v → p ≤ lam → p ≠ 2 → IsMultiplier D (p : ℤ)

/-- The conjecture for p = 2 with 2 at most lam. -/
def H2 : Prop :=
  ∀ (v k lam : ℕ), lam < k → k < v →
    ∀ D : Finset (ZMod v), IsDifferenceSet v k lam D →
      2 ∣ k - lam → ¬ 2 ∣ v → 2 ≤ lam → IsMultiplier D (2 : ℤ)

theorem ind_coeff {R G ι : Type*} [CommRing R] [AddCommGroup G] [DecidableEq G]
    (S : Finset ι) (f : ι → G) (x : G) :
    (∑ d ∈ S, single (f d) (1 : R)).coeff x = ((S.filter (fun d => f d = x)).card : R) := by
  rw [coeff_sum]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem prod_ind {R G ι κ : Type*} [CommRing R] [AddCommGroup G] (A : Finset ι) (B : Finset κ)
    (f : ι → G) (g : κ → G) :
    (∑ a ∈ A, single (f a) (1 : R)) * (∑ b ∈ B, single (g b) (1 : R)) =
      ∑ ab ∈ A ×ˢ B, single (f ab.1 + g ab.2) (1 : R) := by
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp [single_mul_single]

theorem alg_ext {R G : Type*} [CommRing R] [AddCommGroup G] (x y : AddMonoidAlgebra R G)
    (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  coeff_injective (Finsupp.ext h)

theorem univ_coeff {R : Type*} [CommRing R] {v : ℕ} [NeZero v] (x : ZMod v) :
    (∑ g : ZMod v, single g (1 : R)).coeff x = 1 := by
  rw [ind_coeff]
  simp [Finset.filter_eq']

theorem single_mul_univ {R : Type*} [CommRing R] {v : ℕ} [NeZero v] (a : ZMod v) :
    single a (1 : R) * (∑ g : ZMod v, single g (1 : R)) = ∑ g : ZMod v, single g (1 : R) := by
  apply alg_ext
  intro x
  rw [coeff_single_mul_apply, univ_coeff, univ_coeff, one_mul]

theorem ind_mul_univ {R ι : Type*} [CommRing R] {v : ℕ} [NeZero v] (A : Finset ι)
    (f : ι → ZMod v) :
    (∑ i ∈ A, single (f i) (1 : R)) * (∑ g : ZMod v, single g (1 : R)) =
      (A.card : R) • ∑ g : ZMod v, single g (1 : R) := by
  rw [Finset.sum_mul]
  simp only [single_mul_univ, Finset.sum_const]
  rw [Nat.cast_smul_eq_nsmul]

theorem diff_count {v k lam : ℕ} (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D)
    (x : ZMod v) :
    ((D ×ˢ D).filter (fun ab => ab.1 + -ab.2 = x)).card = if x = 0 then k else lam := by
  split_ifs with hx
  · subst hx
    have e : (D ×ˢ D).filter (fun ab => ab.1 + -ab.2 = 0) = D.diag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag, add_neg_eq_zero]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩
        exact ⟨ha, rfl⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨⟨ha, ha⟩, rfl⟩
    rw [e, Finset.diag_card, hD.1]
  · rw [← hD.2 x hx]
    congr 1
    exact Finset.filter_congr (fun ab _ => by rw [sub_eq_add_neg])

theorem unit_count {v k lam : ℕ} (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D)
    (u : (ZMod v)ˣ) (x : ZMod v) :
    ((D ×ˢ D).filter (fun ab => (u : ZMod v) * ab.1 + -((u : ZMod v) * ab.2) = x)).card =
      if x = 0 then k else lam := by
  have e : (D ×ˢ D).filter (fun ab => (u : ZMod v) * ab.1 + -((u : ZMod v) * ab.2) = x) =
      (D ×ˢ D).filter (fun ab => ab.1 + -ab.2 = ((u⁻¹ : (ZMod v)ˣ) : ZMod v) * x) := by
    apply Finset.filter_congr
    intro ab _
    rw [show (u : ZMod v) * ab.1 + -((u : ZMod v) * ab.2) = (u : ZMod v) * (ab.1 + -ab.2) by ring,
      Units.eq_inv_mul_iff_mul_eq]
  rw [e, diff_count D hD]
  simp [Units.mul_right_eq_zero]

theorem unit_pair {R : Type*} [CommRing R] {v k lam : ℕ} [NeZero v] (hlk : lam < k)
    (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D) (u : (ZMod v)ˣ) :
    (∑ a ∈ D, single ((u : ZMod v) * a) (1 : R)) * (∑ b ∈ D, single (-((u : ZMod v) * b)) (1 : R)) =
      ((k - lam : ℕ) : R) • single 0 (1 : R) + (lam : R) • ∑ g : ZMod v, single g (1 : R) := by
  rw [prod_ind]
  apply alg_ext
  intro x
  rw [ind_coeff, unit_count D hD u x, coeff_add, Finsupp.add_apply, coeff_smul_apply,
    coeff_smul_apply, univ_coeff, coeff_single, Finsupp.single_apply]
  by_cases hx : x = 0
  · subst hx
    simp only [if_true, smul_eq_mul, mul_one]
    rw [Nat.cast_sub hlk.le]
    ring
  · simp [hx, Ne.symm hx]

theorem frob {v : ℕ} (p : ℕ) [Fact p.Prime] (D : Finset (ZMod v)) :
    (∑ d ∈ D, single d (1 : ZMod p)) ^ p = ∑ d ∈ D, single ((p : ZMod v) * d) (1 : ZMod p) := by
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod v)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : ExpChar (AddMonoidAlgebra (ZMod p) (ZMod v)) p := ExpChar.prime Fact.out
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro d _
  rw [single_pow, one_pow, nsmul_eq_mul]

theorem pow_mul_univ {R : Type*} [CommRing R] {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (m : ℕ) :
    (∑ d ∈ D, single d (1 : R)) ^ m * (∑ g : ZMod v, single g (1 : R)) =
      ((D.card : R) ^ m) • ∑ g : ZMod v, single g (1 : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, ind_mul_univ D (fun d => d), mul_smul_comm, ih, smul_smul, pow_succ,
      mul_comm]

theorem hall (v k lam : ℕ) (hlk : lam < k) (hkv : k < v) (D : Finset (ZMod v))
    (hD : IsDifferenceSet v k lam D) (p : ℕ) (hp : p.Prime) (hpn : p ∣ k - lam) (hpv : ¬ p ∣ v)
    (hlp : lam < p) : IsMultiplier D (p : ℤ) := by
  have : NeZero v := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p v := (Nat.Prime.coprime_iff_not_dvd hp).2 hpv
  set u : (ZMod v)ˣ := ZMod.unitOfCoprime p hcop with hu_def
  have hu : (u : ZMod v) = p := ZMod.coe_unitOfCoprime p hcop
  set n := k - lam with hn
  have hnk : k = n + lam := by omega
  have hn0 : 0 < n := by omega
  set s : ZMod v → ℕ := fun x =>
    ((D ×ˢ D).filter (fun ab => (u : ZMod v) * ab.1 + -ab.2 = x)).card with hs_def
  -- the total count
  have hsum : ∑ x, s x = k * k := by
    rw [← hD.1, ← Finset.card_product]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hkk : k * k = n + v * lam := by
    have h1 : ∑ x : ZMod v, ((D ×ˢ D).filter (fun ab => ab.1 + -ab.2 = x)).card = k * k := by
      rw [← hD.1, ← Finset.card_product]
      exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
    simp only [diff_count D hD] at h1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq', Finset.filter_ne',
      if_pos (Finset.mem_univ _), Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, smul_eq_mul, smul_eq_mul] at h1
    have hv1 : 1 ≤ v := by omega
    rw [← h1, hnk]
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  -- reduction mod p: every count is lam modulo p
  have hmod : ∀ x, ((s x : ℕ) : ZMod p) = lam := by
    intro x
    have e1 := prod_ind (R := ZMod p) D D (fun a => (u : ZMod v) * a) (fun b => -b)
    rw [hu, ← frob p D] at e1
    have e2 := unit_pair (R := ZMod p) hlk D hD 1
    simp only [Units.val_one, one_mul] at e2
    have hn0p : ((k - lam : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
    rw [hn0p, zero_smul, zero_add] at e2
    have e3 : (∑ ab ∈ D ×ˢ D, single ((p : ZMod v) * ab.1 + -ab.2) (1 : ZMod p)) =
        ((lam : ZMod p) * (k : ZMod p) ^ (p - 1)) • ∑ g : ZMod v, single g (1 : ZMod p) := by
      rw [← e1, ← pow_sub_one_mul hp.ne_zero, mul_assoc, e2, mul_smul_comm, pow_mul_univ,
        smul_smul, hD.1]
    have e4 : (∑ ab ∈ D ×ˢ D, single ((p : ZMod v) * ab.1 + -ab.2) (1 : ZMod p)).coeff x =
        (((lam : ZMod p) * (k : ZMod p) ^ (p - 1)) • ∑ g : ZMod v, single g (1 : ZMod p)).coeff x := by
      rw [e3]
    rw [ind_coeff, coeff_smul_apply, univ_coeff, smul_eq_mul, mul_one, ← hu] at e4
    rw [show (s x : ZMod p) = _ from e4]
    by_cases hk : (k : ZMod p) = 0
    · have hl : (lam : ZMod p) = 0 := by
        have : (k : ZMod p) = ((k - lam : ℕ) : ZMod p) + lam := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hlk.le]
        rw [hn0p, zero_add] at this
        rw [← this, hk]
      rw [hl, zero_mul]
    · rw [ZMod.pow_card_sub_one_eq_one hk, mul_one]
  -- each count is lam plus a multiple of p
  set t : ZMod v → ℕ := fun x => s x / p with ht_def
  have hst : ∀ x, s x = lam + p * t x := by
    intro x
    have h := hmod x
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlp] at h
    have h2 := Nat.div_add_mod (s x) p
    rw [h] at h2
    simp only [ht_def]
    linarith
  have hT : p * ∑ x, t x = n := by
    have h1 : ∑ x, s x = v * lam + p * ∑ x, t x := by
      rw [Finset.sum_congr rfl (fun x _ => hst x), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, smul_eq_mul, Finset.mul_sum]
    linarith
  -- the group ring identity S S' = Q Q
  have eS : (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) * (∑ b ∈ D, single (-b) (1 : ℤ)) =
      ∑ ab ∈ D ×ˢ D, single ((u : ZMod v) * ab.1 + -ab.2) (1 : ℤ) := prod_ind _ _ _ _
  have eS' : (∑ a ∈ D, single (-((u : ZMod v) * a)) (1 : ℤ)) * (∑ b ∈ D, single b (1 : ℤ)) =
      ∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1) + ab.2) (1 : ℤ) := prod_ind _ _ _ _
  have hPP := unit_pair (R := ℤ) hlk D hD u
  have hXX := unit_pair (R := ℤ) hlk D hD 1
  simp only [Units.val_one, one_mul] at hXX
  have hGG : (∑ g : ZMod v, single g (1 : ℤ)) * (∑ g : ZMod v, single g (1 : ℤ)) =
      (v : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
    have := ind_mul_univ (R := ℤ) (Finset.univ : Finset (ZMod v)) (fun g => g)
    rw [Finset.card_univ, ZMod.card] at this
    exact this
  have hG1 : (∑ g : ZMod v, single g (1 : ℤ)) * single 0 1 = ∑ g : ZMod v, single g (1 : ℤ) := by
    rw [mul_comm]
    exact single_mul_univ 0
  have h11 : (single (0 : ZMod v) (1 : ℤ)) * single 0 1 = single 0 1 := by
    rw [single_mul_single, add_zero, mul_one]
  have hSS : (∑ ab ∈ D ×ˢ D, single ((u : ZMod v) * ab.1 + -ab.2) (1 : ℤ)) *
      (∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1) + ab.2) (1 : ℤ)) =
      ((n : ℤ) ^ 2) • single 0 1 + ((2 * n * lam + lam ^ 2 * v : ℕ) : ℤ) •
        ∑ g : ZMod v, single g (1 : ℤ) := by
    rw [← eS, ← eS']
    rw [show ∀ P Xi Pi X : AddMonoidAlgebra ℤ (ZMod v), P * Xi * (Pi * X) = (P * Pi) * (X * Xi)
      from fun _ _ _ _ => by ring, hPP, hXX]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hGG, hG1, h11, single_mul_univ,
      smul_smul]
    push_cast
    module
  -- coefficient form
  have hcoefS : ∀ g, (∑ ab ∈ D ×ˢ D, single ((u : ZMod v) * ab.1 + -ab.2) (1 : ℤ)).coeff g =
      (s g : ℤ) := fun g => ind_coeff _ _ g
  have hcoefS' : ∀ g, (∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1) + ab.2) (1 : ℤ)).coeff g =
      (s (-g) : ℤ) := by
    intro g
    rw [ind_coeff]
    congr 2
    apply Finset.filter_congr
    intro ab _
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      rw [← neg_neg g, ← h]
      ring
  have hcorr : ∀ h, ∑ g, (s g : ℤ) * (s (g - h) : ℤ) =
      (if h = 0 then (n : ℤ) ^ 2 else 0) + ((2 * n * lam + lam ^ 2 * v : ℕ) : ℤ) := by
    intro h
    have e := congrArg (fun y : AddMonoidAlgebra ℤ (ZMod v) => y.coeff h) hSS
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at e
    simp only [hcoefS, hcoefS'] at e
    rw [coeff_add, Finsupp.add_apply, coeff_smul_apply, coeff_smul_apply, univ_coeff, coeff_single,
      Finsupp.single_apply] at e
    simp only [show ∀ g : ZMod v, -(-g + h) = g - h from fun g => by ring] at e
    rw [e]
    by_cases h0 : h = 0
    · subst h0
      simp
    · simp [h0, Ne.symm h0]
  -- the excess t is supported on one point
  have hC : ∀ h, h ≠ 0 → ∑ g, t g * t (g - h) = 0 := by
    intro h h0
    have hc := hcorr h
    rw [if_neg h0, zero_add] at hc
    have hshift : ∑ g, (t (g - h) : ℤ) = ∑ g, (t g : ℤ) :=
      Fintype.sum_equiv (Equiv.subRight h) _ _ (fun _ => rfl)
    have E : ∑ g, (s g : ℤ) * (s (g - h) : ℤ) = (v : ℤ) * lam ^ 2 + 2 * lam * (p * ∑ g, (t g : ℤ)) +
        (p : ℤ) ^ 2 * ∑ g, ((t g * t (g - h) : ℕ) : ℤ) := by
      have hx : ∀ g, (s g : ℤ) * (s (g - h) : ℤ) = (lam : ℤ) ^ 2 + lam * p * t g +
          lam * p * t (g - h) + p ^ 2 * ((t g * t (g - h) : ℕ) : ℤ) := by
        intro g
        rw [hst g, hst (g - h)]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun g _ => hx g)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        ← Finset.mul_sum, hshift, nsmul_eq_mul]
      ring
    have hTz : (p : ℤ) * ∑ g, (t g : ℤ) = n := by exact_mod_cast hT
    have hp2 : (p : ℤ) ^ 2 * ∑ g, ((t g * t (g - h) : ℕ) : ℤ) = 0 := by
      push_cast at hc E ⊢
      linear_combination hc - E - 2 * (lam : ℤ) * hTz
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
    have := (mul_eq_zero.1 hp2).resolve_left hp0
    exact_mod_cast this
  have hTne : ∑ x, t x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hT
    omega
  obtain ⟨g0, -, hg0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTne
  have htz : ∀ g, g ≠ g0 → t g = 0 := by
    intro g hg
    have h1 := hC (g - g0) (sub_ne_zero.2 hg)
    have h2 := (Finset.sum_eq_zero_iff.1 h1) g (Finset.mem_univ _)
    rw [show g - (g - g0) = g0 by ring] at h2
    exact (mul_eq_zero.1 h2).resolve_right hg0
  have htg0 : p * t g0 = n := by
    rw [← hT, Finset.sum_eq_single g0 (fun g _ hg => htz g hg) (fun h => absurd (Finset.mem_univ _) h)]
  have hs' : ∀ g, (s g : ℤ) = lam + if g = g0 then (n : ℤ) else 0 := by
    intro g
    rw [hst g]
    by_cases hg : g = g0
    · subst hg
      rw [if_pos rfl, ← htg0]
      push_cast
      ring
    · rw [if_neg hg, htz g hg]
      simp
  -- compare S X with P Q
  have hSX : (∑ ab ∈ D ×ˢ D, single ((u : ZMod v) * ab.1 + -ab.2) (1 : ℤ)) *
      (∑ d ∈ D, single d (1 : ℤ)) =
      (n : ℤ) • (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) +
        ((lam * k : ℕ) : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
    rw [← eS, mul_assoc, mul_comm (∑ b ∈ D, single (-b) (1 : ℤ)), hXX, mul_add, mul_smul_comm,
      mul_smul_comm, ← one_def, mul_one, ind_mul_univ D (fun a => (u : ZMod v) * a), smul_smul,
      hD.1]
    push_cast
    rfl
  have hX : ∀ z, (∑ d ∈ D, single d (1 : ℤ)).coeff z = ((D.filter (fun d => d = z)).card : ℤ) :=
    fun z => ind_coeff D (fun d => d) z
  have hXsum : ∀ y, ∑ g : ZMod v, ((D.filter (fun d => d = -g + y)).card : ℤ) = k := by
    intro y
    have e1 : ∀ g : ZMod v, D.filter (fun d => d = -g + y) = D.filter (fun d => y - d = g) := by
      intro g
      apply Finset.filter_congr
      intro d _
      constructor
      · intro h
        rw [h]
        ring
      · intro h
        rw [← h]
        ring
    simp only [e1]
    rw [← hD.1]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hPy : ∀ y, ((D.filter (fun d => (u : ZMod v) * d = y)).card : ℤ) =
      ((D.filter (fun d => d = -g0 + y)).card : ℤ) := by
    intro y
    have e := congrArg (fun z : AddMonoidAlgebra ℤ (ZMod v) => z.coeff y) hSX
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at e
    simp only [hcoefS, hs', hX, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hXsum,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [coeff_add, Finsupp.add_apply, coeff_smul_apply, coeff_smul_apply, univ_coeff, ind_coeff,
      smul_eq_mul, smul_eq_mul, mul_one] at e
    have hn0' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    apply mul_left_cancel₀ hn0'
    push_cast at e
    linarith
  refine ⟨?_, g0, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact hcop
  · ext y
    simp only [Finset.mem_image]
    rw [Int.cast_natCast, ← hu]
    have h1 : (∃ a ∈ D, (u : ZMod v) * a = y) ↔ 0 < (D.filter (fun d => (u : ZMod v) * d = y)).card := by
      rw [Finset.card_pos, Finset.filter_nonempty_iff]
    have h2 : (∃ a ∈ D, a + g0 = y) ↔ 0 < (D.filter (fun d => d = -g0 + y)).card := by
      rw [Finset.card_pos, Finset.filter_nonempty_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by ring⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨-g0 + y, ha, by ring⟩
    rw [h1, h2]
    have := hPy y
    constructor <;> intro h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_multiplier_conjecture_cyclic_difference_sets.main := by
  intro h1 h2 v k lam hlk hkv D hD p hp hpn hpv
  by_cases hlp : lam < p
  · exact hall v k lam hlk hkv D hD p hp hpn hpv hlp
  · push Not at hlp
    by_cases hp2 : p = 2
    · subst hp2
      simpa using h2 v k lam hlk hkv D hD hpn hpv hlp
    · exact h1 v k lam hlk hkv D hD p hp hpn hpv hlp hp2

end OMA.R_multiplier_conjecture_cyclic_difference_sets_R1

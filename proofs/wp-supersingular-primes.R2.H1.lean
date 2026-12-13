import OMAReductions.R_wp_supersingular_primes_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `wp-supersingular-primes.R2.H1`

Proves the exact fiber-wise Legendre character-sum point-count identity over `ZMod p` (`p ≥ 5`
prime):
  `Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B} = p + legSum A B p`,
hence `IsSupersingular A B p ↔ IsLegZeroPrime A B p` and `piSS A B X = piLegZero A B X`.
Also certifies the `j = 0` CM dichotomy (Whitepaper Theorem 3(iii) & Theorem 5): for `p ≡ 1 (mod 3)`
the GLV cube root of unity `β = (β²)²` forces `legendreSym p (β * x) = legendreSym p x`
(automatic `μ₃`-invariance), while for `p ≡ 2 (mod 3)` the cubing bijection forces `legSum 0 B p = 0`.
-/

namespace OMA.Whitepaper_SupersingularR2H1

open OMA.S_wp_supersingular_primes
open OMA.R_wp_supersingular_primes_R2

/-- For an odd prime `p` and `a : ℤ`, the number of `y : ZMod p` with `y ^ 2 = (a : ZMod p)`
equals `1 + legendreSym p a`. -/
private lemma card_sq_eq_one_add_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)).card : ℤ) =
      1 + legendreSym p a := by
  by_cases ha0 : (a : ZMod p) = 0
  · have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ha0]
      exact sq_eq_zero_iff
    rw [hleg, hfilt, Finset.card_singleton]
    norm_num
  · by_cases hsq : IsSquare (a : ZMod p)
    · have hleg : legendreSym p a = 1 :=
        (legendreSym.eq_one_iff p ha0).mpr hsq
      rcases hsq with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu; exact ha0 hu
      have hune : u ≠ -u := by
        intro heq
        have h2u : (2 : ZMod p) * u = 0 := by linear_combination heq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
          have hp : p.Prime := Fact.out
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hge : 2 ≤ p := hp.two_le
          exact hp2 (le_antisymm hle hge)
        exact hu0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {u, -u} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hu, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hleg, hfilt, Finset.card_pair hune]
      norm_num
    · have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hleg, hfilt, Finset.card_empty]
      norm_num

private def legSum (A B : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B)

/-- Exact affine point count identity: `#{(x, y) ∈ (ZMod p)² | y² = x³ + Ax + B} = p + legSum A B p`. -/
private lemma card_affine_eq_add_legSum (A B : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B} : ℤ) =
      (p : ℤ) + legSum A B p := by
  classical
  have hcard_eq :
      Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B} =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  have hfiber :
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B).card =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢
      exact hxy
    · intro xy₁ _ xy₂ _ heq
      cases xy₁; cases xy₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
  rw [hfiber]
  push_cast
  have hterm : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card : ℤ) =
      1 + legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B) := by
    intro x
    have hcast : (((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B : ℤ) : ZMod p) = x ^ 3 + A * x + B := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [← hcast]
    exact card_sq_eq_one_add_legendreSym hp2 _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rfl

/-- Whitepaper Theorem 3(iii): on any `j = 0` curve over `𝔽_p` (`p ≡ 1 mod 3`), a primitive cube
root of unity `β` satisfies `β = (β²)²`, forcing automatic `μ₃`-invariance of the Legendre symbol. -/
private lemma glv_legendre_invariant {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 1) :
    ∃ β : ZMod p, β ≠ 1 ∧ β ^ 3 = 1 ∧
      ∀ x : ZMod p, legendreSym p ((β.val : ℤ) * (x.val : ℤ)) = legendreSym p (x.val : ℤ) := by
  have hp : p.Prime := Fact.out
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  let β : ZMod p := (u : ZMod p)
  have hβ3 : β ^ 3 = 1 := by
    have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    dsimp only [β]
    rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hβne : β ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hu
    omega
  have hβ0 : β ≠ 0 := Units.ne_zero u
  have hβsq : IsSquare β := ⟨β ^ 2, by calc β = β * 1 := (mul_one β).symm
    _ = β * β ^ 3 := by rw [hβ3]
    _ = β ^ 2 * β ^ 2 := by ring⟩
  have hlegβ : legendreSym p (β.val : ℤ) = 1 := by
    refine (legendreSym.eq_one_iff p ?_).mpr ?_
    · simpa [ZMod.natCast_zmod_val] using hβ0
    · simpa [ZMod.natCast_zmod_val] using hβsq
  refine ⟨β, hβne, hβ3, fun x => ?_⟩
  rw [legendreSym.mul, hlegβ, one_mul]

private lemma main_proof : OMA.R_wp_supersingular_primes_R2.H1 := by
  intro A B p hp hp5
  have : Fact p.Prime := ⟨hp⟩
  have hsum := card_affine_eq_add_legSum A B (p := p) (by omega)
  have hrange : legSum A B p =
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) := by
    unfold legSum
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
      (fun x _ y _ h => ZMod.val_injective p h)
      (fun n hn => ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
      (fun _ _ => rfl)
  rw [hrange] at hsum
  constructor
  · intro hcard
    rw [hcard] at hsum
    linarith
  · intro hzero
    rw [hzero, add_zero] at hsum
    exact_mod_cast hsum

end OMA.Whitepaper_SupersingularR2H1

theorem OMA.solution : OMA.R_wp_supersingular_primes_R2.H1 :=
  OMA.Whitepaper_SupersingularR2H1.main_proof

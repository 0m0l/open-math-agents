import OMAReductions.R_oeis_a356295_R1
import Mathlib

/-! Enlarge the prime addend to a prime power. For exponent three the sum of
the two cube roots divides n and determines the unordered pair. For exponent
at least four the base is at most the fourth root and the exponent is at most
log₂(n). This leaves a lower bound for prime-power representations and a
separate estimate for integral points on x³ + y² = n. -/

-- Credit: @kasugan0-haruka
namespace OMA.R_oeis_a356295_R1_H1_R1

open Finset

private lemma cube_pair_unique {x y u v : ℕ}
    (hs : x + y = u + v) (hc : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3)
    (hb : decide (x ≤ y) = decide (u ≤ v)) : x = u ∧ y = v := by
  have hs' : (x : ℤ) + y = u + (v : ℤ) := by exact_mod_cast hs
  have hc' : (x : ℤ) ^ 3 + (y : ℤ) ^ 3 = (u : ℤ) ^ 3 + (v : ℤ) ^ 3 := by
    exact_mod_cast hc
  have hv : (v : ℤ) = x + (y : ℤ) - u := by omega
  rw [hv] at hc'
  have hprod : ((x : ℤ) - u) * ((y : ℤ) - u) * ((x : ℤ) + y) = 0 := by
    nlinarith only [hc']
  have hord : (x ≤ y ↔ u ≤ v) := by simpa using hb
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h <;> omega
  · omega

private lemma cubePairs_card (n : ℕ) (hn : n ≠ 0) :
    (((range (n+1)) ×ˢ (range (n+1))).filter fun t : ℕ × ℕ => t.1 ^ 3 + t.2 ^ 3 = n).card ≤ n.divisors.card * 2 := by
  let pairs := (((range (n+1)) ×ˢ (range (n+1))).filter fun t : ℕ × ℕ => t.1 ^ 3 + t.2 ^ 3 = n)
  let key (t : ℕ × ℕ) := (t.1 + t.2, decide (t.1 ≤ t.2))
  have bound : pairs.card ≤ (n.divisors ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn key
    · intro t ht
      have h : t.1 ^ 3 + t.2 ^ 3 = n := (mem_filter.mp ht).2
      apply mem_product.mpr
      exact ⟨Nat.mem_divisors.mpr ⟨h ▸ (show Odd 3 by decide).nat_add_dvd_pow_add_pow t.1 t.2, hn⟩,
        mem_univ _⟩
    · intro t ht w hw he
      have h := cube_pair_unique (congrArg Prod.fst he)
        ((mem_filter.mp ht).2.trans (mem_filter.mp hw).2.symm) (congrArg Prod.snd he)
      exact Prod.ext h.1 h.2
  simpa using bound

private lemma highPowers_mem {n p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) (h : p ^ k ≤ n) :
    p ^ k ∈ (((range (n.sqrt.sqrt + 1)) ×ˢ (range (Nat.log 2 n + 1))).image
      fun t : ℕ × ℕ => t.1 ^ t.2) := by
  have h₄ := (Nat.pow_le_pow_right hp.pos hk).trans h
  have hroot : p ≤ n.sqrt.sqrt := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by
    simpa only [← pow_mul] using h₄))
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hp.two_le k).trans h)
  exact mem_image.mpr ⟨(p, k), mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hroot), mem_range.mpr (Nat.lt_succ_of_le hlog)⟩, rfl⟩

private lemma primePower_error {n : ℕ} (hn : n ≠ 0) (P S : Finset ℕ)
    (hP : ∀ q ∈ P, (∃ x : ℕ, x ^ 3 + q = n) ∧ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q = p ^ k)
    (hS : ∀ x y : ℕ, x ^ 3 + y ^ 2 = n → y ^ 2 ∈ S)
    (hno : ¬ ∃ x p : ℕ, p.Prime ∧ n = x ^ 3 + p) :
    P.card ≤ S.card + n.divisors.card * 2 + (n.sqrt.sqrt + 1) * (Nat.log 2 n + 1) := by
  classical
  let pairs := (((range (n+1)) ×ˢ (range (n+1))).filter fun t : ℕ × ℕ => t.1 ^ 3 + t.2 ^ 3 = n)
  let cubes := pairs.image fun t => t.2 ^ 3
  let high := (((range (n.sqrt.sqrt + 1)) ×ˢ (range (Nat.log 2 n + 1))).image
      fun t : ℕ × ℕ => t.1 ^ t.2)
  have hcover : P ⊆ (S ∪ cubes) ∪ high := by
    intro q hq
    obtain ⟨⟨x, hx⟩, p, k, hp, hk, rfl⟩ := hP q hq
    have hqn : p ^ k ≤ n := hx ▸ Nat.le_add_left _ _
    by_cases hk1 : k = 1
    · subst k
      exact (hno ⟨x, p, hp, by simpa using hx.symm⟩).elim
    by_cases hk2 : k = 2
    · subst k
      exact mem_union_left _ (mem_union_left _ (hS x p hx))
    by_cases hk3 : k = 3
    · subst k
      have hxn : x ≤ n := (Nat.le_pow (by decide : 0 < 3)).trans (hx ▸ Nat.le_add_right _ _)
      have hpn : p ≤ n := (Nat.le_pow (by decide : 0 < 3)).trans hqn
      have hpair : (x,p) ∈ pairs := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hxn),
          mem_range.mpr (Nat.lt_succ_of_le hpn)⟩, hx⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,p), hpair, rfl⟩))
    exact mem_union_right _ (highPowers_mem hp (by omega) hqn)
  have hc : cubes.card ≤ n.divisors.card * 2 := card_image_le.trans (cubePairs_card n hn)
  have hh : high.card ≤ (n.sqrt.sqrt + 1) * (Nat.log 2 n + 1) :=
    card_image_le.trans (by simp)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hc _)) hh))

/-- A lower bound on the number of distinct prime powers q for which n-q is a cube. -/
def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N, (¬ ∃ m : ℕ, n = m ^ 3) →
  ∃ P : Finset ℕ, n.sqrt.sqrt + n.divisors.card * 2 + (n.sqrt.sqrt + 1) * (Nat.log 2 n + 1) <
    P.card ∧ ∀ q ∈ P, (∃ x : ℕ, x ^ 3 + q = n) ∧ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q = p ^ k

/-- A uniform bound on the number of nonnegative square addends in x^3+y^2=n. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, (¬ ∃ m : ℕ, n = m ^ 3) →
  ∃ S : Finset ℕ, S.card ≤ n.sqrt.sqrt ∧ ∀ x y : ℕ, x ^ 3 + y ^ 2 = n → y ^ 2 ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a356295_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  apply (Set.finite_Iio (max A B)).subset
  intro n hn
  obtain ⟨⟨hnpos, hno⟩, hnc⟩ := hn
  change n < max A B
  by_contra! h
  obtain ⟨P, hlo, hP⟩ := hA n ((le_max_left _ _).trans h) hnc
  obtain ⟨S, hsq, hS⟩ := hB n ((le_max_right _ _).trans h) hnc
  have hupper := primePower_error (by omega : n ≠ 0) P S hP hS hno
  omega

end OMA.R_oeis_a356295_R1_H1_R1

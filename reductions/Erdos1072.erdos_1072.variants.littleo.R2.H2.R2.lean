import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2
import Mathlib.NumberTheory.Wilson

-- Credit: @Falcury

/-
Put p = 2a+1. A shift t is a square hit if the odd product W(t)
satisfies W(t)^2 = (-1)^(a+1) 4^t modulo p. This uses only ordinary
prime divisors of explicit integers and the prime class modulo four.
It detects (a-t)! = ±1. We omit indices 0 and 1, which give 1 trivially.

The first hypothesis concerns primes without a square hit. The second
concerns orientation: there are square hits, but every hit has odd
index a-t and the signed products all point to the same midpoint
factorial. In the latter estimate we need only count primes with a hit at
zero or beyond a growing window. The discarded positive shifts up to T
cost at most 4T² primes unconditionally. Both estimates remain open.
-/

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R2

open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/reductions/Erdos1072.erdos_1072.variants.littleo.R1.lean#L28-L121 (via LTS Wiki)
private theorem factorial_reflection {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (k ! : ZMod p) * ((p - 1 - k)! : ZMod p) = (-1) ^ (k + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := by omega
    have he : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    have hsum : (p - 1 - k) + (k + 1) = p := by omega
    have hcast : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    have hfac : ((p - 1 - k)! : ZMod p) =
        -((k + 1 : ℕ) : ZMod p) * ((p - 1 - (k + 1))! : ZMod p) := by
      nth_rewrite 1 [he, Nat.factorial_succ]
      rw [Nat.cast_mul, ← he, hcast]
    calc
      ((k + 1)! : ZMod p) * ((p - 1 - (k + 1))! : ZMod p) =
          -((k ! : ZMod p) * ((p - 1 - k)! : ZMod p)) := by
            rw [Nat.factorial_succ, Nat.cast_mul, hfac]
            ring
      _ = (-1) ^ (k + 1 + 1) := by rw [ih hk', pow_succ]; ring

private theorem congruence_iff {p n : ℕ} :
    n ! + 1 ≡ 0 [MOD p] ↔ (n ! : ZMod p) = -1 := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
  exact eq_neg_iff_add_eq_zero.symm

private theorem endpoint_iff {p : ℕ} (hp : p.Prime) :
    Erdos1072.f p = p - 1 ↔ ∀ n < p - 1, (n ! : ZMod p) ≠ -1 := by
  have hW : p - 1 ∈ {n | n ! + 1 ≡ 0 [MOD p]} := by
    let : Fact p.Prime := ⟨hp⟩
    exact congruence_iff.mpr (ZMod.wilsons_lemma p)
  have hne : {n | n ! + 1 ≡ 0 [MOD p]}.Nonempty := ⟨p-1, hW⟩
  change sInf {n | n ! + 1 ≡ 0 [MOD p]} = p - 1 ↔ _
  constructor
  · intro h n hn hfac
    have hmem : n ∈ {n | n ! + 1 ≡ 0 [MOD p]} := congruence_iff.mpr hfac
    have hle := Nat.sInf_le hmem
    exact (not_le_of_gt hn) (h ▸ hle)
  · intro h
    apply le_antisymm (Nat.sInf_le hW)
    refine le_csInf hne fun n hn => ?_
    by_contra! hlt
    exact h n hlt (congruence_iff.mp hn)

private theorem reflection_iff {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ((p - 1 - k)! : ZMod p) = -1 ↔ (k ! : ZMod p) = (-1) ^ k := by
  have h := factorial_reflection hp k hk
  rw [pow_succ] at h
  constructor
  · intro he
    rw [he] at h
    simpa using h
  · intro he
    rw [he] at h
    have hk0 : (-1 : ZMod p) ^ k ≠ 0 := by
      let : Fact p.Prime := ⟨hp⟩
      exact pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
    let : Fact p.Prime := ⟨hp⟩
    exact mul_left_cancel₀ hk0 h

theorem endpoint_lower_half {p : ℕ} (hp : p.Prime) :
    Erdos1072.f p = p - 1 ↔ 2 < p ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 →
        (k ! : ZMod p) ≠ -1 ∧ (k ! : ZMod p) ≠ (-1) ^ k := by
  rw [endpoint_iff hp]
  constructor
  · intro h
    have hp' : 2 < p := by
      by_contra! hle
      have he : p = 2 := by have := hp.two_le; omega
      subst p
      exact h 0 (by decide) (by decide)
    refine ⟨hp', fun k hk hkle => ⟨h k (by omega), ?_⟩⟩
    exact fun he => h (p - 1 - k) (by omega) ((reflection_iff hp (by omega)).mpr he)
  · rintro ⟨hp', h⟩ n hn he
    by_cases hlow : 2 * n ≤ p - 1
    · by_cases hn0 : n = 0
      · subst n
        have hz : (2 : ZMod p) = 0 := by
          calc
            (2 : ZMod p) = 1 + 1 := by ring
            _ = -1 + 1 := (congrArg (fun z : ZMod p => z + 1) (by simpa using he : (1 : ZMod p) = -1))
            _ = 0 := neg_add_cancel 1
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact hz)
        exact (not_le_of_gt hp') (Nat.le_of_dvd (by decide) hd)
      · exact (h n (Nat.pos_of_ne_zero hn0) hlow).1 he
    · let k := p - 1 - n
      have hk : 0 < k := by dsimp [k]; omega
      have hkl : 2 * k ≤ p - 1 := by dsimp [k]; omega
      have hre : p - 1 - k = n := by dsimp [k]; omega
      have hs : ((p - 1 - k)! : ZMod p) = -1 := hre ▸ he
      exact (h k hk hkl).2 ((reflection_iff hp (by omega)).mp hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe85fe0a757731705957084d5dfae1be0f1c563/reductions/Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H2.R2.lean#L53-L77 (via LTS Wiki)
private theorem scaled_factorial_reflect (p a : ℕ) (hpa : p = 2 * a + 1)
    (t : ℕ) (ht : t ≤ a) :
    2 ^ t * (a ! : ZMod p) =
      (-1) ^ t * (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p) * ((a - t)! : ZMod p) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hdown : ((a-t)! : ZMod p) = (↑(a-t) : ZMod p) * ((a-(t+1))! : ZMod p) := by
        have eq : a-t = a-(t+1)+1 := by omega
        nth_rewrite 1 [eq]
        rw [Nat.factorial_succ, Nat.cast_mul, ← eq]
      have hsum : (2 : ZMod p) * (↑(a - t) : ZMod p) +
          ((2 * t + 1 : ℕ) : ZMod p) = 0 := by
        calc
          _ = ((2 * (a - t) + (2 * t + 1) : ℕ) : ZMod p) := by push_cast; ring
          _ = 0 := by rw [show 2 * (a - t) + (2 * t + 1) = p by omega, ZMod.natCast_self]
      have hneg : (2 : ZMod p) * (↑(a - t) : ZMod p) = -((2 * t + 1 : ℕ) : ZMod p) := by
        linear_combination hsum
      have hprod : (↑(∏ i ∈ Finset.range (t+1), (2*i+1 : ℕ)) : ZMod p) =
          (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p) * ((2 * t + 1 : ℕ) : ZMod p) := by
        simp only [ Finset.prod_range_succ, Nat.cast_mul]
      calc
        _ = 2 * (2 ^ t * (a ! : ZMod p)) := by rw [pow_succ (2 : ZMod p) t]; ring
        _ = (-1 : ZMod p) ^ t * (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p) *
            ((2 : ZMod p) * (↑(a - t) : ZMod p)) * ((a - (t + 1))! : ZMod p) := by
          rw [ih (by omega), hdown]
          ring
        _ = _ := by rw [hneg, hprod, pow_succ (-1 : ZMod p) t]; ring


theorem square_test {p a t : ℕ} (hp : p.Prime) (hpa : p = 2*a+1) (ht : t ≤ a) :
    let W := (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    W^2 = (-1 : ZMod p)^(a+1) * 4^t ↔ ((a-t)! : ZMod p)^2 = 1 := by
  intro W
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have h := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have mid := factorial_reflection hp a (by omega)
  rw [show p-1-a = a by omega, ← sq] at mid
  have midne : (a ! : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at mid
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) mid.symm
  have h := congrArg (fun z : ZMod p => z^2) (scaled_factorial_reflect p a hpa t ht)
  change (2^t * (a ! : ZMod p))^2 = ((-1)^t * W * ((a-t)! : ZMod p))^2 at h
  have eq : (-1 : ZMod p)^(a+1) * 4^t = W^2 * ((a-t)! : ZMod p)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mid, ← pow_mul, Nat.mul_comm t 2, pow_mul,
      show (2 : ZMod p)^2 = 4 by norm_num] at h
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm (4^t)] at h
    exact h
  have wne : W^2 ≠ 0 := by
    have k : 2^t * (a ! : ZMod p) ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) midne
    rw [scaled_factorial_reflect p a hpa t ht] at k
    exact pow_ne_zero _ (right_ne_zero_of_mul (left_ne_zero_of_mul k))
  rw [eq]
  constructor
  · intro test
    exact mul_left_cancel₀ wne (test.symm.trans (mul_one _).symm)
  · intro hit
    rw [hit,mul_one]


private theorem odd_gap (t : ℕ) (ht : 1 ≤ t) :
    (∏ i ∈ Finset.range t, (2*i+1 : ℕ))^4 ≠ 16^t := by
  let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
  change w^4 ≠ 16^t
  have ho : ∀ k : ℕ, Odd (∏ i ∈ Finset.range k, (2*i+1 : ℕ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul ⟨k,rfl⟩
  have o : Odd (w^4) := (ho t).pow
  have e : Even (16^t) := (show Even (16 : ℕ) by decide).pow_of_ne_zero (by omega)
  rw [Nat.odd_iff] at o
  rw [Nat.even_iff] at e
  omega

/-- For each nonzero offset t, at most 4t primes larger than twice t
can see the square congruence, irrespective of the sign. -/
theorem short_bound (t : ℕ) (ht : 1 ≤ t) :
    let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
    let d := Nat.dist (w^4) (16^t)
    (d.primeFactors.filter fun p => 2*t < p).card ≤ 4*t := by
  intro w d
  have hw : w ≤ (2*t)^t := by
    calc
      _ ≤ ∏ _i ∈ Finset.range t, 2*t := Finset.prod_le_prod (by intros; omega)
        (fun i hi => by have := Finset.mem_range.mp hi; omega)
      _ = _ := by simp
  have pos : 0 < d := Nat.dist_pos_of_ne (odd_gap t ht)
  have hd : d ≤ (2*t)^(4*t) := by
    have h1 : w^4 ≤ (2*t)^(4*t) := by
      rw [Nat.mul_comm 4, pow_mul]
      exact Nat.pow_le_pow_left hw _
    have h2 : 16^t ≤ (2*t)^(4*t) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (show 2^4 ≤ (2*t)^4 from Nat.pow_le_pow_left (by omega) _) _
    change Nat.dist (w^4) (16^t) ≤ _
    rcases le_total (w^4) (16^t) with le | le
    · rw [Nat.dist_eq_sub_of_le le]
      exact (Nat.sub_le _ _).trans h2
    · rw [Nat.dist_eq_sub_of_le_right le]
      exact (Nat.sub_le _ _).trans h1
  let S := d.primeFactors.filter fun p => 2*t < p
  have hprod : (2*t)^S.card ≤ (2*t)^(4*t) := by
    calc
      _ = ∏ _p ∈ S, 2*t := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (by intros; omega)
        (fun p hp => (Finset.mem_filter.mp hp).2.le)
      _ ≤ d := Nat.le_of_dvd pos ((Finset.prod_dvd_prod_of_subset _ _ _
        (show S ⊆ d.primeFactors from Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d))
      _ ≤ _ := hd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2*t)).mp hprod

theorem window (T : ℕ) :
    ((Finset.Icc 1 T).biUnion fun t =>
      let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
      (Nat.dist (w^4) (16^t)).primeFactors.filter fun p => 2*t < p).card ≤ 4*T^2 := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, 4*T := by
      refine Finset.sum_le_sum fun t ht => ?_
      exact (short_bound t (Finset.mem_Icc.mp ht).1).trans
        (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp ht).2)
    _ = _ := by simp [Nat.card_Icc]; ring

theorem in_window {p a t T : ℕ} (hp : p.Prime) (eq : p = 2*a+1)
    (ht : t+2 ≤ a) (ht0 : 0 < t) (htT : t ≤ T)
    (hit : (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)^2 =
      (-1 : ZMod p)^(a+1) * 4^t) :
    p ∈ ((Finset.Icc 1 T).biUnion fun t =>
      let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
      (Nat.dist (w^4) (16^t)).primeFactors.filter fun p => 2*t < p) := by
  refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht0,htT⟩, ?_⟩
  let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
  have he : w^4 ≡ 16^t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change (w : ZMod p)^2 = _ at hit
    push_cast
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hit, mul_pow, ← pow_mul,
      Nat.mul_comm (a+1) 2, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul,
      Nat.mul_comm t 2, pow_mul, show (4 : ZMod p)^2 = 16 by norm_num]
  have hne : w^4 ≠ 16^t := odd_gap t ht0
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, dvd_add he.symm.dvd' he.dvd', (Nat.dist_pos_of_ne hne).ne'⟩, by omega⟩

def H1 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    M * ({p : ℕ | p.Prime ∧ 2 < p ∧
    let a := (p-1)/2
    let W := fun t : ℕ => (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    let hit := fun t : ℕ => t+2 ≤ a ∧
      W t ^ 2 = (-1 : ZMod p) ^ (a+1) * 4 ^ t
    ¬ ∃ t, hit t} ∩ Set.Icc 0 x).ncard * (Nat.log 2 x + 1) ≤ x

def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    let T := (x / (4*M*(Nat.log 2 x+1))).sqrt
    M * ({p : ℕ | p.Prime ∧ 2 < p ∧
    let a := (p-1)/2
    let W := fun t : ℕ => (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    let hit := fun t : ℕ => t+2 ≤ a ∧
      W t ^ 2 = (-1 : ZMod p) ^ (a+1) * 4 ^ t
    (∃ t, hit t ∧ (t = 0 ∨ T < t)) ∧ ∀ t, hit t →
      (a-t) % 2 = 1 ∧ (-1 : ZMod p)^t * W t = 2^t * (a ! : ZMod p)} ∩ Set.Icc 0 x).ncard * (Nat.log 2 x + 1) ≤ x

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H2 := by
  intro h1 h2 M
  obtain ⟨N1, u⟩ := h1 (3*M)
  obtain ⟨N2, v⟩ := h2 (3*M)
  refine ⟨max N1 N2, fun x hx => ?_⟩
  let T := (x / (4*(3*M)*(Nat.log 2 x+1))).sqrt
  let E := ((Finset.Icc 1 T).biUnion fun t =>
      let w := ∏ i ∈ Finset.range t, (2*i+1 : ℕ)
      (Nat.dist (w^4) (16^t)).primeFactors.filter fun p => 2*t < p)
  let A := {p : ℕ | p.Prime ∧ 2 < p ∧
    let a := (p-1)/2
    let W := fun t : ℕ => (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    let hit := fun t : ℕ => t+2 ≤ a ∧
      W t ^ 2 = (-1 : ZMod p) ^ (a+1) * 4 ^ t
    ¬ ∃ t, hit t}
  let B := {p : ℕ | p.Prime ∧ 2 < p ∧
    let a := (p-1)/2
    let W := fun t : ℕ => (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    let hit := fun t : ℕ => t+2 ≤ a ∧
      W t ^ 2 = (-1 : ZMod p) ^ (a+1) * 4 ^ t
    (∃ t, hit t ∧ (t = 0 ∨ T < t)) ∧ ∀ t, hit t →
      (a-t) % 2 = 1 ∧ (-1 : ZMod p)^t * W t = 2^t * (a ! : ZMod p)}
  have sub : {p : ℕ | p.Prime ∧ Erdos1072.f p = p-1} ∩ Set.Icc 0 x ⊆
      ((A ∩ Set.Icc 0 x) ∪ (B ∩ Set.Icc 0 x)) ∪ (E : Set ℕ) := by
    rintro p ⟨⟨hp,hf⟩,hx'⟩
    obtain ⟨gt,low⟩ := (endpoint_lower_half hp).mp hf
    let : Fact p.Prime := ⟨hp⟩
    let a := (p-1)/2
    let W := fun t : ℕ => (↑(∏ i ∈ Finset.range t, (2*i+1 : ℕ)) : ZMod p)
    let hit := fun t : ℕ => t+2 ≤ a ∧
      W t ^ 2 = (-1 : ZMod p) ^ (a+1) * 4 ^ t
    have eq : p = 2*a+1 := by have := hp.eq_two_or_odd; dsimp [a]; omega
    by_cases test : ∃ t, hit t
    · by_cases far : ∃ t, hit t ∧ (t = 0 ∨ T < t)
      · left; right
        refine ⟨⟨hp,gt,far,?_⟩,hx'⟩
        intro t ht
        change hit t at ht
        have ht' : t+2 ≤ a := ht.1
        have sqh := (square_test (t := t) hp eq (by omega)).mp ht.2
        have avoid := low (a-t) (by omega) (by omega)
        have good : ((a-t)! : ZMod p) = 1 := (sq_eq_one_iff.mp sqh).resolve_right avoid.1
        have odd : (a-t) % 2 = 1 := by
          by_contra h
          have e : Even (a-t) := Nat.even_iff.mpr (by omega)
          exact avoid.2 (good.trans (e.neg_one_pow (α := ZMod p)).symm)
        refine ⟨odd, ?_⟩
        have S := scaled_factorial_reflect p a eq t (by omega)
        rw [good, mul_one] at S
        exact S.symm
      · obtain ⟨t,ht⟩ := test
        have small : ¬ (t = 0 ∨ T < t) := fun h => far ⟨t,ht,h⟩
        exact Or.inr (in_window hp eq ht.1 (by omega) (by omega : t ≤ T) ht.2)
    · exact Or.inl (Or.inl ⟨⟨hp,gt,test⟩,hx'⟩)
  have fa : (A ∩ Set.Icc 0 x).Finite := (Set.finite_Icc 0 x).subset Set.inter_subset_right
  have fb : (B ∩ Set.Icc 0 x).Finite := (Set.finite_Icc 0 x).subset Set.inter_subset_right
  have sc := (Set.ncard_le_ncard sub ((fa.union fb).union E.finite_toSet)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  rw [Set.ncard_coe_finset] at sc
  have bound : 3*M * E.card * (Nat.log 2 x+1) ≤ x := by
    calc
      _ ≤ 3*M * (4*T^2) * (Nat.log 2 x+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (window T))
      _ = T^2 * (4*(3*M)*(Nat.log 2 x+1)) := by ring
      _ ≤ x := (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have both := Nat.add_le_add (Nat.add_le_add (u x (by omega)) (v x (by omega))) bound
  change 3*M * (A ∩ Set.Icc 0 x).ncard * (Nat.log 2 x+1) +
    3*M * (B ∩ Set.Icc 0 x).ncard * (Nat.log 2 x+1) +
    3*M * E.card * (Nat.log 2 x+1) ≤ x+x+x at both
  have h := Nat.mul_le_mul_right (Nat.log 2 x+1) (Nat.mul_le_mul_left M sc)
  linarith only [h, both]

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R2

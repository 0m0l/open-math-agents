import OMAStatements.S_oeis_a054906

/-!
# Competing composite solutions for the three least-start sequences

Credit: @rongou

A common prime pair satisfies both arithmetic-function equations. If a
smaller composite start competes, the two endpoints instead have equal
sums of proper divisors or equal cototients. Neither endpoint can divide
the other. Writing the larger composite as its least prime factor times
its complementary divisor gives the two explicit square bounds below.

The factorial progression supplies infinite common prime values. The
numerical bound 3307 comes from the published record search for A020483;
the reduction does not assume that record. Its separate second step
only requires an actual prime pair for the index under consideration.

The totient multiple inequality also appears in the project proof for
the parent reduction of A066426 by thehalvo. Sources: https://oeis.org/A054906
and https://oeis.org/A020483
-/

namespace OMA.R_oeis_a054906_R2

open OMA.S_oeis_a054906

theorem sigma_eq_sum_add (x : ℕ) :
    ArithmeticFunction.sigma 1 x = (∑ d ∈ x.properDivisors, d) + x := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

theorem aliquot_strict {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hd : x ∣ y) :
    (∑ d ∈ x.properDivisors, d) < ∑ d ∈ y.properDivisors, d := by
  have hsub : insert x x.properDivisors ⊆ y.properDivisors := by
    intro d h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Nat.mem_properDivisors.mpr ⟨hd, hxy⟩
    · obtain ⟨hd', hlt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, hlt.trans hxy⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  have hn : x ∉ x.properDivisors := fun h => (Nat.lt_irrefl x) (Nat.mem_properDivisors.mp h).2
  rw [Finset.sum_insert hn] at hle
  omega

theorem totient_multiple_le (d m : ℕ) : (m * d).totient ≤ m * d.totient := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a * d
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem cototient_strict {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hd : x ∣ y) :
    x - x.totient < y - y.totient := by
  by_cases hx1 : x = 1
  · subst x
    have hy := Nat.totient_lt y hxy
    simp only [Nat.totient_one, Nat.sub_self]
    omega
  obtain ⟨a, ha⟩ := hd
  have ha1 : 1 < a := by
    by_contra! hh
    interval_cases a <;> simp_all
  have hx' := Nat.totient_lt x (by omega)
  have hlt : x - x.totient < a * (x - x.totient) := by
    exact lt_mul_of_one_lt_left (Nat.sub_pos_of_lt hx') ha1
  have hle := totient_multiple_le x a
  rw [Nat.mul_sub_left_distrib, Nat.mul_comm a x, ← ha] at hlt
  rw [Nat.mul_comm a x, ← ha] at hle
  omega

theorem prime_pair_values {p n : ℕ} (hp : p.Prime) (hq : (p + 2 * n).Prime) :
    ArithmeticFunction.sigma 1 (p + 2 * n) = ArithmeticFunction.sigma 1 p + 2 * n ∧
    (p + 2 * n).totient = p.totient + 2 * n := by
  have hp1 := hp.pos
  have hs := Nat.sum_properDivisors_eq_one_iff_prime.mpr hp
  have hs' := Nat.sum_properDivisors_eq_one_iff_prime.mpr hq
  rw [sigma_eq_sum_add, sigma_eq_sum_add, hs, hs', Nat.totient_prime hq, Nat.totient_prime hp]
  omega

theorem prime_of_cototient_one {x : ℕ} (hx : 0 < x) :
    x - x.totient = 1 ↔ x.Prime := by
  rw [← Nat.totient_eq_iff_prime hx]
  have he := Nat.totient_le x
  omega

/-- If a solution is composite at the larger endpoint, its large divisor
bounds that endpoint by a square in both versions of the problem. -/
theorem composite_bounds {y : ℕ} (hy : 1 < y) (hcomp : ¬y.Prime) :
    y ≤ ((∑ d ∈ y.properDivisors, d) - 1) ^ 2 ∧ y ≤ (y - y.totient) ^ 2 := by
  let p := y.minFac
  let b := y / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have hpy : p < y := (Nat.not_prime_iff_minFac_lt hy).mp hcomp
  have hd : p ∣ y := Nat.minFac_dvd y
  have hform : p * b = y := Nat.mul_div_cancel' hd
  have hb2 : 1 < b := by
    by_contra! hh
    interval_cases b <;> simp_all
    omega
  have hbdiv : b ∣ y := hform ▸ dvd_mul_left _ _
  have hbp : p ≤ b := Nat.minFac_le_of_dvd hb2 hbdiv
  have hbsmall : b < y := by rw [← hform]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
  have hs : {1,b} ⊆ y.properDivisors := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr hy
    · exact Nat.mem_properDivisors.mpr ⟨hbdiv, hbsmall⟩
  have hsle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsle
  have ht := totient_multiple_le p b
  rw [Nat.mul_comm b p, hform, Nat.totient_prime hp] at ht
  have hp' : p - 1 + 1 = p := by omega
  have hpb : b * (p - 1) + b = y := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp', Nat.mul_comm b p, hform]
  have hbnd : y ≤ b ^ 2 := by rw [← hform, pow_two]; exact Nat.mul_le_mul_right _ hbp
  exact ⟨hbnd.trans (Nat.pow_le_pow_left (by omega) 2), hbnd.trans (Nat.pow_le_pow_left (by omega) 2)⟩

/-- A prime in the factorial progression is the common minimum. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → (p + 2*n).Prime → (p - 1).factorial ∣ 2*n →
    aSigma n = p ∧ aPhi n = p ∧ aPrime n = p

/-- Beyond the explicit cutoff a prime pair beginning at most at 3307
excludes all competing composite starts. -/
def H2 : Prop :=
  ∀ n : ℕ, 29251980 < n → (∃ p ≤ 3307, p.Prime ∧ (p + 2*n).Prime) →
    aSigma n = aPrime n ∧ aPhi n = aPrime n

/-- A pair of composites with equal proper-divisor sum, each outside
the certified regions, admits a prime pair with a smaller first member. -/
def H3 : Prop :=
  ∀ n x : ℕ, 0 < n → 1 < x → ¬x.Prime → ¬(x + 2*n).Prime → ¬x ∣ x + 2*n →
    (∀ p : ℕ, p.Prime → (p + 2*n).Prime → ¬(p - 1).factorial ∣ 2*n) →
    (n ≤ 29251980 ∨ ∀ p ≤ 3307, p.Prime → ¬(p + 2*n).Prime) →
    x + 2*n ≤ ((∑ d ∈ x.properDivisors, d) - 1) ^ 2 →
    (∑ d ∈ (x + 2*n).properDivisors, d) = (∑ d ∈ x.properDivisors, d) →
    ∃ p < x, p.Prime ∧ (p + 2*n).Prime

/-- The same bounded collision problem for equal cototients. -/
def H4 : Prop :=
  ∀ n x : ℕ, 0 < n → 1 < x → ¬x.Prime → ¬(x + 2*n).Prime → ¬x ∣ x + 2*n →
    (∀ p : ℕ, p.Prime → (p + 2*n).Prime → ¬(p - 1).factorial ∣ 2*n) →
    (n ≤ 29251980 ∨ ∀ p ≤ 3307, p.Prime → ¬(p + 2*n).Prime) →
    x + 2*n ≤ (x - x.totient) ^ 2 →
    x + 2*n - (x + 2*n).totient = x - x.totient →
    ∃ p < x, p.Prime ∧ (p + 2*n).Prime

theorem shared_minimum {s t : Set ℕ} (hsub : t ⊆ s)
    (hdom : ∀ x ∈ s, ∃ p ∈ t, p ≤ x) : sInf s = sInf t := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨p, hp, _⟩ := hdom x hx
    have hls := isLeast_csInf (show s.Nonempty from ⟨x, hx⟩)
    have hlt := isLeast_csInf (show t.Nonempty from ⟨p, hp⟩)
    obtain ⟨p', hp', hle⟩ := hdom _ hls.1
    exact le_antisymm (hls.2 (hsub hlt.1)) ((hlt.2 hp').trans hle)
  · have he := Set.not_nonempty_iff_eq_empty.mp hs
    have ht : t = ∅ := Set.eq_empty_of_subset_empty (he ▸ hsub)
    rw [he, ht]

/-- It suffices to dominate each composite collision separately. The empty
prime-pair set is also allowed in the natural infimum convention. -/
theorem from_collisions {n : ℕ} (hn : 0 < n)
    (hs : ∀ x : ℕ, 1 < x → ¬x.Prime → ¬(x+2*n).Prime → ¬x ∣ x+2*n →
      x+2*n ≤ ((∑ d ∈ x.properDivisors, d) - 1)^2 →
      (∑ d ∈ (x+2*n).properDivisors, d) = (∑ d ∈ x.properDivisors, d) →
      ∃ p < x, p.Prime ∧ (p+2*n).Prime)
    (hf : ∀ x : ℕ, 1 < x → ¬x.Prime → ¬(x+2*n).Prime → ¬x ∣ x+2*n →
      x+2*n ≤ (x-x.totient)^2 → x+2*n - (x+2*n).totient = x - x.totient →
      ∃ p < x, p.Prime ∧ (p+2*n).Prime) :
    aSigma n = aPrime n ∧ aPhi n = aPrime n := by
  constructor
  · unfold aSigma aPrime
    apply shared_minimum
    · intro p h
      exact ⟨h.1.pos, (prime_pair_values h.1 h.2).1⟩
    rintro x ⟨hx, h⟩
    rw [sigma_eq_sum_add, sigma_eq_sum_add] at h
    have he : (∑ d ∈ (x+2*n).properDivisors, d) = ∑ d ∈ x.properDivisors, d := by omega
    have hpr : (x + 2*n).Prime ↔ x.Prime := by rw [← Nat.sum_properDivisors_eq_one_iff_prime,
      ← Nat.sum_properDivisors_eq_one_iff_prime, he]
    by_cases hp : x.Prime
    · exact ⟨x, ⟨hp, hpr.mpr hp⟩, le_rfl⟩
    have hy := hpr.not.mpr hp
    have hnd : ¬x ∣ x+2*n := fun hd => (aliquot_strict hx (by omega) hd).ne he.symm
    have hx1 : 1 < x := by
      by_contra! hh
      obtain rfl : x = 1 := by omega
      exact hnd (one_dvd _)
    have hb := (composite_bounds (y := x+2*n) (by omega) hy).1
    rw [he] at hb
    obtain ⟨p, hlt, hp, hq⟩ := hs x hx1 hp hy hnd hb he
    exact ⟨p, ⟨hp, hq⟩, hlt.le⟩
  · unfold aPhi aPrime
    apply shared_minimum
    · intro p h
      exact ⟨h.1.pos, (prime_pair_values h.1 h.2).2⟩
    rintro x ⟨hx, h⟩
    have he : x+2*n-(x+2*n).totient = x-x.totient := by omega
    have hpr : (x+2*n).Prime ↔ x.Prime := by rw [← prime_of_cototient_one (by omega : 0 < x+2*n),
      ← prime_of_cototient_one hx, he]
    by_cases hp : x.Prime
    · exact ⟨x, ⟨hp, hpr.mpr hp⟩, le_rfl⟩
    have hy := hpr.not.mpr hp
    have hnd : ¬x ∣ x+2*n := fun hd => (cototient_strict hx (by omega) hd).ne he.symm
    have hx1 : 1 < x := by
      by_contra! hh
      obtain rfl : x = 1 := by omega
      exact hnd (one_dvd _)
    have hb := (composite_bounds (y := x+2*n) (by omega) hy).2
    rw [he] at hb
    obtain ⟨p, hlt, hp, hq⟩ := hf x hx1 hp hy hnd hb he
    exact ⟨p, ⟨hp, hq⟩, hlt.le⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a054906.main := by
  intro h1 h2 h3 h4 n hn
  by_cases hh : ∃ p : ℕ, p.Prime ∧ (p + 2*n).Prime ∧ (p - 1).factorial ∣ 2*n
  · obtain ⟨p, hp, hq, hd⟩ := hh
    obtain ⟨hs, hf, hr⟩ := h1 n p hn hp hq hd
    exact ⟨hs.trans hf.symm, hs.trans hr.symm⟩
  have hnf : ∀ p : ℕ, p.Prime → (p + 2*n).Prime → ¬(p-1).factorial ∣ 2*n :=
    fun p hp hq hd => hh ⟨p, hp, hq, hd⟩
  by_cases hlarge : 29251980 < n ∧ ∃ p ≤ 3307, p.Prime ∧ (p + 2*n).Prime
  · obtain ⟨hs, hf⟩ := h2 n hlarge.1 hlarge.2
    exact ⟨hs.trans hf.symm, hs⟩
  have hsmall : n ≤ 29251980 ∨ ∀ p ≤ 3307, p.Prime → ¬(p + 2*n).Prime := by
    by_cases hs : n ≤ 29251980
    · exact Or.inl hs
    · exact Or.inr (fun p hp hpr hq => hlarge ⟨by omega, p, hp, hpr, hq⟩)
  obtain ⟨hs, hf⟩ := from_collisions hn
    (fun x hx hp hq hd => h3 n x hn hx hp hq hd hnf hsmall)
    (fun x hx hp hq hd => h4 n x hn hx hp hq hd hnf hsmall)
  exact ⟨hs.trans hf.symm, hs⟩

end OMA.R_oeis_a054906_R2

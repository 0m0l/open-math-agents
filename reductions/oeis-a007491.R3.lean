import OMAStatements.S_oeis_a007491

-- Reduction oeis-a007491.R3 of A007491: Smallest prime > n^2.
-- Credit: @BlackCatAndWhiteRabbit
-- The least exponent in the support of the Mangoldt sum is odd.
-- Prime cubes and higher odd powers need only be considered at their own
-- square-root indices. The latter allow descent to any smaller exponent.

namespace OMA.R_oeis_a007491_R3

open ArithmeticFunction

/-- The open interval has positive Mangoldt mass. The upper square is excluded. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Chebyshev.psi ((n^2 : ℕ) : ℝ) < Chebyshev.psi (((n+1)^2-1 : ℕ) : ℝ)

/-- The sparse family indexed by prime cubes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let m := Nat.sqrt (p^3)
    ∃ q : ℕ, q.Prime ∧ m^2 < q ∧ q < (m+1)^2

/-- Descent at higher odd powers only. A smaller positive exponent suffices. -/
def H3 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → Odd k →
    let m := Nat.sqrt (p^k)
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ j < k ∧ m^2 < q^j ∧ q^j < (m+1)^2

lemma power_witness (n : ℕ) (hn : 1 ≤ n) (mass : H1) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ, p.Prime ∧ n^2 < p^k ∧ p^k < (n+1)^2 := by
  classical
  have h := mass n hn
  let I := Finset.Ioo (n^2) ((n+1)^2)
  have hu : Finset.Ioc 0 ((n+1)^2-1) = Finset.Ioc 0 (n^2) ∪ I := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union, I, Finset.mem_Ioo]
    have : n^2 < (n+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)
    omega
  have hd : Disjoint (Finset.Ioc 0 (n^2)) I := by
    rw [Finset.disjoint_left]
    intro x hx hi
    exact (Finset.mem_Ioo.mp hi).1.not_ge (Finset.mem_Ioc.mp hx).2
  simp only [Chebyshev.psi, Nat.floor_natCast, hu, Finset.sum_union hd,
    lt_add_iff_pos_right] at h
  have support : ∃ x ∈ I, 0 < vonMangoldt x := by
    by_contra! hzero
    exact h.not_ge (Finset.sum_nonpos hzero)
  obtain ⟨x, hx, hpos⟩ := support
  have hpp : IsPrimePow x := by
    by_contra he
    simp [vonMangoldt_apply, he] at hpos
  obtain ⟨k, _, hk, p, _, rfl, hp⟩ := (isPrimePow_nat_iff_bounded_log x).mp hpp
  exact ⟨k, hk, p, hp, Finset.mem_Ioo.mp hx⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007491.main := by
  classical
  intro mass cubes descend n hn
  have hex := power_witness n hn mass
  let k := Nat.find hex
  obtain ⟨hk, p, hp, hl, hu⟩ := Nat.find_spec hex
  change n^2 < p^k at hl
  change p^k < (n+1)^2 at hu
  have idx : Nat.sqrt (p^k) = n := (Nat.eq_sqrt'.mpr ⟨hl.le, hu⟩).symm
  have ho : Odd k := by
    by_contra he
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp he
    have hs : p^k = (p^a)^2 := by rw [ha, pow_add, sq]
    rw [hs, Nat.sqrt_eq'] at idx
    rw [hs, idx] at hl
    exact lt_irrefl _ hl
  change 0 < k at hk
  by_cases h1 : k = 1
  · rw [h1, pow_one] at hl hu
    exact ⟨p, hl, hu, hp⟩
  by_cases h3 : k = 3
  · rw [h3] at idx
    obtain ⟨q, hq, hlow, hhigh⟩ := cubes p hp
    rw [idx] at hlow hhigh
    exact ⟨q, hlow, hhigh, hq⟩
  have h5 : 5 ≤ k := by
    obtain ⟨a, ha⟩ := ho
    omega
  obtain ⟨q, j, hq, hj, hjk, hlow, hhigh⟩ := descend p k hp h5 ho
  rw [idx] at hlow hhigh
  exact False.elim (Nat.find_min hex hjk ⟨hj, q, hq, hlow, hhigh⟩)

end OMA.R_oeis_a007491_R3

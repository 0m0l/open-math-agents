import OMAStatements.S_oeis_a027854

/-!
Assume that the open interval from each semiprime to its shift contains two primes.
The same assertion follows for every longer product of primes. In the induction
step, two primes inside the interval for the tail allow a semiprime interval to
fit inside the interval for the entire product.

The elementary facts about successorPrime and mutinous below are adapted from
the first reduction of this conjecture in pull request 64117.
-/

namespace OMA.R_oeis_a027854_R2

open OMA.S_oeis_a027854

private theorem successor_spec {p : ℕ} (hp : 0 < p) :
    (successorPrime p).Prime ∧ p < successorPrime p ∧
      ∀ q, q.Prime → p<q → successorPrime p ≤ q := by
  obtain ⟨q,hq,hpq,hqb⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne'
  have ex : ∃ k : ℕ, p<k ∧ k.Prime := ⟨q,hpq,hq⟩
  let s := Nat.find ex
  have hs : p<s ∧ s.Prime := Nat.find_spec ex
  have bound : s≤q := Nat.find_min' ex ⟨hpq,hq⟩
  have he : ((List.range (2*p+1)).find? fun r => p<r && r.Prime) = some s := by
    apply List.find?_range_eq_some.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq,List.mem_range,Bool.not_eq_true',
      Bool.and_eq_false_iff,decide_eq_false_iff_not,not_lt]
    refine ⟨hs,by omega,?_⟩
    intro j hj
    by_cases hjp : p<j
    · exact Or.inr (fun h => (Nat.find_min ex hj) ⟨hjp,h⟩)
    · exact Or.inl (by omega)
  unfold successorPrime
  rw [he]
  exact ⟨hs.2,hs.1,fun _ hq' hp' => Nat.find_min' ex ⟨hp',hq'⟩⟩

private theorem successor_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p<q) :
    successorPrime p < successorPrime q :=
  lt_of_le_of_lt ((successor_spec hp.pos).2.2 q hq h) (successor_spec hq.pos).2.1

private theorem factors_perm (l : List ℕ) (prime : ∀ q∈l, Nat.Prime q) :
    l.Perm l.prod.primeFactorsList := Nat.primeFactorsList_unique rfl prime

private theorem shift_prod (l : List ℕ) (prime : ∀ q∈l, Nat.Prime q) :
    shift l.prod = (l.map successorPrime).prod := by
  exact ((factors_perm l prime).map successorPrime).prod_eq.symm

private theorem test (l : List ℕ) {p : ℕ} (mem : p∈l) (prime : ∀ q∈l, Nat.Prime q)
    (maxi : ∀ q∈l, q≤p) :
    mutinous l.prod ↔ p < (l.filter fun q => q != p).prod := by
  let perm := factors_perm l prime
  have mem' := perm.mem_iff.mp mem
  have nz := List.ne_nil_of_mem mem'
  have max' : l.prod.primeFactorsList.max nz=p :=
    (List.max_eq_iff nz).2 ⟨mem',fun q hq => maxi q (perm.mem_iff.mpr hq)⟩
  have one := (prime p mem).one_le
  have pos : 1<l.prod := (Nat.primeFactorsList_ne_nil _).mp nz
  simp only [mutinous,List.foldl_max_eq_max nz,max',max_eq_right one,Bool.and_eq_true,
    decide_eq_true_eq,pos,true_and]
  rw [(perm.filter (fun q => q != p)).prod_eq]

private theorem filtered_shift (l : List ℕ) {p : ℕ} (hp : p.Prime)
    (prime : ∀ q∈l, Nat.Prime q) (maxi : ∀ q∈l, q≤p) :
    (l.map successorPrime).filter (fun q => q != successorPrime p) =
      (l.filter fun q => q != p).map successorPrime := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ip := ih (fun q hq => prime q (by simp [hq])) (fun q hq => maxi q (by simp [hq]))
    by_cases eq : a=p
    · simp [eq,ip]
    · have ne : successorPrime a ≠ successorPrime p :=
        ne_of_lt (successor_lt (prime a (by simp)) hp (lt_of_le_of_ne (maxi a (by simp)) eq))
      simp [eq,ne,ip]

private theorem shifted_test (l : List ℕ) {p : ℕ} (mem : p∈l) (prime : ∀ q∈l, Nat.Prime q)
    (maxi : ∀ q∈l, q≤p) :
    mutinous (shift l.prod) ↔ successorPrime p < shift ((l.filter fun q => q != p).prod) := by
  have hp := prime p mem
  rw [shift_prod l prime, test (l.map successorPrime) (List.mem_map.mpr ⟨p,mem,rfl⟩) (by
    rintro _ hq
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hq
    exact (successor_spec (prime q member).pos).1) (by
    rintro _ hq
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hq
    rcases (maxi q member).eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (successor_lt (prime q member) hp lt).le),filtered_shift l hp prime maxi]
  rw [shift_prod _ (fun q hq => prime q (List.mem_filter.mp hq).1)]

/-- The open interval between the squares of consecutive primes contains two primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p ^ 2 < r ∧ r < s ∧ s < (successorPrime p) ^ 2

/-- The corresponding interval for a product of distinct primes contains two primes. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p * q < r ∧ r < s ∧ s < successorPrime p * successorPrime q

theorem semiprime_interval (squares : H1) (mixed : H2) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p * q < r ∧ r < s ∧ s < successorPrime p * successorPrime q := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact mixed p q hp hq h
  · simpa only [pow_two] using squares p hp
  · simpa only [mul_comm q p, mul_comm (successorPrime q) (successorPrime p)]
      using mixed q p hq hp h

theorem product_interval (squares : H1) (mixed : H2) (factors : List ℕ)
    (prime : ∀ p ∈ factors, Nat.Prime p) (length : 2 ≤ factors.length) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ factors.prod < r ∧ r < s ∧
      s < (factors.map successorPrime).prod := by
  induction factors with
  | nil => simp at length
  | cons p tail ih =>
    have hp := prime p List.mem_cons_self
    have tailPrime : ∀ q ∈ tail, Nat.Prime q := fun q hq => prime q (List.mem_cons_of_mem p hq)
    by_cases long : 2 ≤ tail.length
    · obtain ⟨r, s, hr, hs, lower, between, upper⟩ := ih tailPrime long
      obtain ⟨u, v, hu, hv, left, uv, right⟩ := semiprime_interval squares mixed hp hr
      have nextBound := (successor_spec hr.pos).2.2 s hs between
      refine ⟨u, v, hu, hv, ?_, uv, ?_⟩
      · exact (Nat.mul_lt_mul_of_pos_left lower hp.pos).trans left
      · exact right.trans_le (Nat.mul_le_mul_left _ (nextBound.trans upper.le))
    · have one : tail.length = 1 := by
        simp only [List.length_cons] at length
        omega
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp one
      simpa using semiprime_interval squares mixed hp (tailPrime q (by simp))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027854.main := by
  intro squares mixed m hm
  have mpos : 1 < m := by
    simp only [mutinous, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1
  let factors := m.primeFactorsList
  have nonempty : factors ≠ [] := (Nat.primeFactorsList_ne_nil _).mpr mpos
  let p := factors.max nonempty
  have member : p ∈ factors := List.max_mem nonempty
  have prime : ∀ q ∈ factors, Nat.Prime q := fun _ => Nat.prime_of_mem_primeFactorsList
  have hp := prime p member
  have maximal : ∀ q ∈ factors, q ≤ p := fun _ => List.le_max_of_mem
  have product : factors.prod = m := Nat.prod_primeFactorsList (by omega)
  rw [← product] at hm ⊢
  let smaller := factors.filter fun q => q != p
  have large : p < smaller.prod := (test factors member prime maximal).1 hm
  have smallerPrime : ∀ q ∈ smaller, Nat.Prime q :=
    fun q hq => prime q (List.mem_filter.mp hq).1
  have length : 2 ≤ smaller.length := by
    by_contra! short
    have cases' : smaller.length = 0 ∨ smaller.length = 1 := by omega
    rcases cases' with zero | one
    · have empty := List.length_eq_zero_iff.mp zero
      exact hp.one_le.not_gt (by simpa [empty] using large)
    · obtain ⟨q, singleton⟩ := List.length_eq_one_iff.mp one
      have hq : q ∈ smaller := by simp [singleton]
      exact (maximal q (List.mem_filter.mp hq).1).not_gt (by simpa [singleton] using large)
  obtain ⟨r, s, hr, _, lower, between, upper⟩ := product_interval squares mixed smaller smallerPrime length
  apply (shifted_test factors member prime maximal).2
  change successorPrime p < shift smaller.prod
  rw [shift_prod smaller smallerPrime]
  exact lt_of_le_of_lt ((successor_spec hp.pos).2.2 r hr (large.trans lower)) (between.trans upper)

end OMA.R_oeis_a027854_R2

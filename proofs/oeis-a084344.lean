import OMAStatements.S_oeis_a084344

open OMA.S_oeis_a084344

private abbrev tau (n : ℕ) := n.divisors.card

private theorem power_cost {p : ℕ} (hp : p.Prime) (k : ℕ) : tau (p ^ k) = k + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

private theorem prime_cost {p : ℕ} (hp : p.Prime) : tau p = 2 := by
  simpa using power_cost hp 1

private theorem product_cost {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    tau (p * q) ≤ 4 := by
  rw [tau, Nat.divisors_mul]
  simpa [prime_cost hp, prime_cost hq] using Finset.card_mul_le (s := p.divisors) (t := q.divisors)

private theorem part_info {x : ℕ} (hx : 2 ≤ x) (hc : tau x ≤ 4) :
    (x.Prime ∧ tau x = 2) ∨ (∃ p, p.Prime ∧ x = p ^ 2 ∧ tau x = 3) ∨
    (∃ p, p.Prime ∧ x = p ^ 3 ∧ tau x = 4) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ x = p * q ∧ tau x = 4) := by
  by_cases power : IsPrimePow x
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 power
    rw [power_cost hp] at hc ⊢
    have hk' : k ≤ 3 := by omega
    interval_cases k
    · exact Or.inl ⟨by simpa using hp, rfl⟩
    · exact Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩))
  · obtain ⟨p, hp, q, hq, hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hx).1 power
    obtain ⟨hpd, hpx, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqd, hqx, _⟩ := Nat.mem_primeFactors.mp hq
    have cop := (Nat.coprime_primes hpd hqd).2 hne
    have sub := Nat.divisors_subset_of_dvd (by omega : x ≠ 0) (cop.mul_dvd_of_dvd_of_dvd hpx hqx)
    have four : tau (p * q) = 4 := by simpa [prime_cost hpd, prime_cost hqd] using cop.card_divisors_mul
    have eq := Nat.divisors_injective (Finset.eq_of_subset_of_card_le sub (hc.trans four.ge))
    exact Or.inr (Or.inr (Or.inr ⟨p, q, hpd, hqd, eq.symm, eq ▸ four⟩))

private theorem cost_two {x : ℕ} (hx : 2 ≤ x) (hc : tau x ≤ 4) :
    2 ≤ tau x ∧ (tau x = 2 → x.Prime) := by
  rcases part_info hx hc with h | ⟨p, hp, h, hw⟩ | ⟨p, hp, h, hw⟩ | ⟨p, q, hp, hq, h, hw⟩
  · exact ⟨h.2.ge, fun _ => h.1⟩
  all_goals omega

private abbrev cost (s : Multiset ℕ) := (s.map tau).sum

/-- Up to cost four, the parts are units, units and one larger part, or two primes. -/
private theorem cheap (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) (hc : cost s ≤ 4) :
    s.sum = cost s ∨ (∃ k x, 2 ≤ x ∧ s.sum = k + x ∧ cost s = k + tau x) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ s.sum = p + q ∧ cost s = 4) := by
  induction s using Multiset.induction_on with
  | empty => simp [cost]
  | cons x s ih =>
    have hcost : cost (x ::ₘ s) = tau x + cost s := by simp [cost]
    rw [hcost] at hc ⊢
    simp only [Multiset.sum_cons]
    have tx : 0 < x := hpos _ (by simp)
    have tail := ih (fun y hy => hpos y (by simp [hy])) (by omega)
    by_cases one : x = 1
    · subst x
      have t1 : tau 1 = 1 := by decide
      rcases tail with h | ⟨k,y,hy,hs,hw⟩ | ⟨p,q,hp,hq,hs,hw⟩
      · left; omega
      · exact Or.inr (Or.inl ⟨k+1,y,hy,by omega,by omega⟩)
      · omega
    · have hx : 2 ≤ x := by omega
      have htx := cost_two hx (by omega)
      rcases tail with h | ⟨k,y,hy,hs,hw⟩ | ⟨p,q,hp,hq,hs,hw⟩
      · exact Or.inr (Or.inl ⟨cost s,x,hx,by omega,by omega⟩)
      · have hty := cost_two hy (by omega)
        exact Or.inr (Or.inr ⟨x,y,htx.2 (by omega),hty.2 (by omega),by omega,by omega⟩)
      · omega

private theorem cheap_odd {n : ℕ} (hn : Odd n) (hc : a077982 n ≤ 4) : exceptional n := by
  obtain ⟨P, he⟩ := csInf_mem (Set.range_nonempty (fun P : Nat.Partition n => cost P.parts))
  change cost P.parts = a077982 n at he
  have h := cheap P.parts (fun _ hx => P.parts_pos hx) (he.trans_le hc)
  rw [P.parts_sum, he] at h
  have modn := Nat.odd_iff.mp hn
  unfold exceptional
  rcases h with h | ⟨k,x,hx,hs,hw⟩ | ⟨p,q,hp,hq,hs,hw⟩
  · obtain rfl | rfl : n = 1 ∨ n = 3 := by omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by decide))
  · rcases part_info hx (by omega) with ⟨hp,ht⟩ | ⟨p,hp,rfl,ht⟩ | ⟨p,hp,rfl,ht⟩ | ⟨p,q,hp,hq,rfl,ht⟩
    · have hxmod := hp.eq_two_or_odd
      have hk : k = 0 ∨ k = 2 ∨ n = 3 := by omega
      rcases hk with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simpa [hs] using hp))
      · exact Or.inr (Or.inr (Or.inl ⟨x,hp,by omega⟩))
      · exact Or.inr (Or.inl (by decide))
    · by_cases hk : k = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,p,hp,hp,by simpa [hk, sq] using hs⟩)))
      · have pp : p = 2 := hp.even_iff.1 ((Nat.even_pow' two_ne_zero).1 (Nat.even_iff.2 (by omega)))
        obtain rfl : n = 5 := by subst p; omega
        exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p,hp,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,hp,hq,by omega⟩)))
  · have pm := hp.eq_two_or_odd
    have qm := hq.eq_two_or_odd
    obtain h | h : p = 2 ∨ q = 2 := by omega
    · exact Or.inr (Or.inr (Or.inl ⟨q,hq,by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨p,hp,by omega⟩))

private theorem via (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : a077982 s.sum ≤ cost s :=
  ciInf_le (OrderBot.bddBelow _) (⟨s, hs _, rfl⟩ : Nat.Partition s.sum)

private theorem single {n : ℕ} (hn : 0 < n) : a077982 n ≤ tau n := by
  simpa [cost] using via {n} (by simpa using hn)

private theorem pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a077982 (p + q) ≤ 4 ∧ a077982 (1 + (p + q)) ≤ 5 := by
  constructor
  · simpa [cost, prime_cost hp, prime_cost hq] using
      via (p ::ₘ {q}) (by simp [hp.pos, hq.pos])
  · simpa [cost, prime_cost hp, prime_cost hq, tau] using
      via (1 ::ₘ p ::ₘ {q}) (by simp [hp.pos, hq.pos])

private theorem exceptional_cheap {n : ℕ} (h : exceptional n) : a077982 n ≤ 4 := by
  rcases h with rfl | hp | ⟨p,hp,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩
  · exact (single (by decide)).trans (by decide)
  · exact (single hp.pos).trans (by simp [prime_cost hp])
  · exact (pair hp Nat.prime_two).1
  · exact (single (Nat.mul_pos hp.pos hq.pos)).trans (product_cost hp hq)
  · exact (single (pow_pos hp.pos 3)).trans (by rw [power_cost hp])

theorem OMA.solution : type_of% @OMA.S_oeis_a084344.main := by
  intro goldbach
  have evenBound (m : ℕ) (hm : Even m) : a077982 m ≤ 4 ∧ a077982 (1 + m) ≤ 5 := by
    rcases lt_or_ge 2 m with h | h
    · obtain ⟨p,q,hp,hq,rfl⟩ := goldbach m h hm
      exact pair hp hq
    · interval_cases m
      · exact ⟨(via 0 (by simp)).trans (by decide),
          (single one_pos).trans (by decide)⟩
      · simp at hm
      · exact ⟨(single two_pos).trans (by decide), (single (by decide)).trans (by decide)⟩
  intro n
  rcases Nat.even_or_odd n with he | ho
  · have := (evenBound n he).1
    exact ⟨by omega, by omega, fun h => (Nat.not_odd_iff_even.2 he h.1).elim⟩
  · obtain ⟨k, rfl⟩ := ho
    have hu := (evenBound (2*k) (even_two_mul k)).2
    rw [add_comm] at hu
    exact ⟨hu, fun h => ⟨odd_two_mul_add_one k, fun ex => by have := exceptional_cheap ex; omega⟩,
      fun h => by_contra fun _ => h.2 (cheap_odd h.1 (by omega))⟩

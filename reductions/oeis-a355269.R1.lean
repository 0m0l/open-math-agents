import OMAStatements.S_oeis_a355269

/-!
The permutation and prime-order conjectures hold without any assumption on
the square terms. While a prime p is unused, every term chosen so far is below
p. Its number of divisors therefore positive and below p, so p remains
admissible at the next step. This forces p to occur before any larger term.
Prime predecessors make every odd number admissible arbitrarily late. Large
odd prime powers then make every even number admissible arbitrarily late.

It remains to show that every square is followed by an even term and that an
even square cannot be followed immediately by another square.
-/

namespace OMA.R_oeis_a355269_R1

open OMA.S_oeis_a355269

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare (a n) → Even (a (n + 1))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare (a n) → Even (a n) →
  IsSquare (a (n + 1)) → ¬ Even (a (n + 1))

lemma next_spec (l : List ℕ) (h : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ Nat.Coprime (next l) (l.headD 0).divisors.card := by
  let d := (l.headD 0).divisors.card
  have hd : 0 < d := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne'⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l.sum + d + 1)
  have hfree : p ∉ l := by
    intro hpMem
    have := List.le_sum_of_mem hpMem
    omega
  have hc := hprime.coprime_iff_not_dvd.mpr (fun hdiv => by
    have := Nat.le_of_dvd hd hdiv
    omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m d})
    ⟨p, hprime.pos, hfree, hc⟩

lemma s_zero : a 1 = 1 := rfl

lemma s_pos (n : ℕ) : 0 < a (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec (terms n) ih).1

lemma s_novel (n : ℕ) : a (n + 2) ∉ terms n :=
  (next_spec (terms n) (s_pos n)).2.1

lemma mem_terms {n x : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a (i + 1) = x := by
  induction n with
  | zero => simp [terms, s_zero, eq_comm]
  | succ n ih =>
    change x ∈ a (n + 2) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

lemma s_inj : Function.Injective (fun n : ℕ => a (n + 1)) := by
  suffices h : ∀ i j, i < j → a (i + 1) ≠ a (j + 1) by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact (h _ _ hlt he).elim
    · exact heq
    · exact (h _ _ hlt he.symm).elim
  intro i j hi he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact s_novel j (mem_terms.mpr ⟨i, by omega, he⟩)

lemma s_le {n m : ℕ} (hm : 0 < m) (hfree : m ∉ terms n)
    (hc : Nat.Coprime m (a (n + 1)).divisors.card) : a (n + 2) ≤ m :=
  Nat.sInf_le ⟨hm, hfree, hc⟩

lemma before_prime {p : ℕ} (hp : p.Prime) (n : ℕ) (hf : p ∉ terms n) : a (n + 1) < p := by
  induction n with
  | zero => exact hp.one_lt
  | succ n ih =>
    have hprev : p ∉ terms n := fun h => hf (by simp [terms, h])
    have hn := ih hprev
    have hd : 0 < (a (n + 1)).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (s_pos n).ne'⟩
    have hc : Nat.Coprime p (a (n + 1)).divisors.card :=
      hp.coprime_iff_not_dvd.mpr (fun hdiv => by
        have := Nat.le_of_dvd hd hdiv
        have := Nat.card_divisors_le_self (a (n + 1))
        omega)
    have hl := s_le hp.pos hprev hc
    have hne : a (n + 2) ≠ p := fun e => hf (mem_terms.mpr ⟨_, le_rfl, e⟩)
    exact lt_of_le_of_ne hl hne

lemma grows (b : ℕ) : ∃ N, ∀ n ≥ N, b < a (n + 1) :=
  Filter.eventually_atTop.mp (s_inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop b))

lemma prime_covered {p : ℕ} (hp : p.Prime) : ∃ n, a (n + 1) = p := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows p
  exact (before_prime hp N (fun h => by
    obtain ⟨n, _, hn⟩ := mem_terms.mp h
    exact habs n hn)).not_gt (hN N le_rfl)

lemma prime_order_s {i j : ℕ} (hp : (a (i + 1)).Prime) (hlt : a (i + 1) < a (j + 1)) : i < j := by
  by_contra! hij
  have hne : i ≠ j := fun h => by subst j; omega
  have hj : a (i + 1) ∉ terms j := by
    intro h
    obtain ⟨k, hk, he⟩ := mem_terms.mp h
    have := s_inj he
    omega
  exact (before_prime hp j hj).not_gt hlt

lemma covered_of_triggers {m : ℕ} (hm : 0 < m)
    (triggers : ∀ B, ∃ x > B, (∃ n, a (n + 1) = x) ∧ Nat.Coprime m x.divisors.card) :
    ∃ n, a (n + 1) = m := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows m
  obtain ⟨x, hx, ⟨n, hn⟩, hc⟩ := triggers (terms N).sum
  have hlate : N ≤ n := by
    by_contra! he
    have hxmem := mem_terms.mpr ⟨n, he.le, hn⟩
    exact (List.le_sum_of_mem hxmem).not_gt hx
  have hfree : m ∉ terms n := by
    intro h
    obtain ⟨k, _, hk⟩ := mem_terms.mp h
    exact habs k hk
  have hchoose := s_le hm hfree (hn.symm ▸ hc)
  exact hchoose.not_gt (hN (n+1) (by omega))

lemma odd_covered {m : ℕ} (hm : Odd m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers (show 0 < m from hm.pos)
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨p, by omega, prime_covered hp, ?_⟩
  have hd : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  simpa [hd] using hm.coprime_two_right

lemma covered {m : ℕ} (hm : 0 < m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers hm
  intro B
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (max m B + 1)
  let x := 3 ^ (r - 1)
  have hx : B < x := by
    have hlt : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    have hle : 2 ^ (r - 1) ≤ x := Nat.pow_le_pow_left (by decide) _
    omega
  have hd : x.divisors.card = r := by
    dsimp [x]
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 3)]
    simp only [Finset.card_map, Finset.card_range]
    have := hr.two_le
    omega
  have ho : Odd x := (by decide : Odd (3 : ℕ)).pow
  refine ⟨x, hx, odd_covered ho, ?_⟩
  rw [hd, Nat.coprime_comm, hr.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd hm h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355269.main := by
  intro h1 h2
  refine ⟨h1, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn hs ht he
    have heNext := h1 n hn hs
    exact h2 n hn hs (he.mpr heNext) ht heNext
  · intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact s_pos i
  · intro n hn m hm he
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact congrArg Nat.succ (s_inj he)
  · intro m hm
    obtain ⟨n, hn⟩ := covered (show 0 < m from hm)
    exact ⟨n + 1, by simp, hn⟩
  · intro n m hn hm hp _ hlt
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact Nat.succ_lt_succ (prime_order_s hp hlt)

end OMA.R_oeis_a355269_R1

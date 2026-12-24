import OMAReductions.R_oeis_a374351_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a374351

namespace A374351Proof

private theorem fresh (l : List ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ k ∉ l ∧ k.Coprime a ∧ IsPrimorialNum (rad (a*b*k)) := by
  classical
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max (max a b) l.sum + 1)
  have haq : a < q := by omega
  have hbq : b ≤ q := by omega
  have hlq : l.sum < q := by omega
  let s := (Nat.primesLE q) \ a.primeFactors
  let k := ∏ p ∈ s, p
  have hs (p : ℕ) (h : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp h).1
  have hqs : q ∈ s := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩, ?_⟩
    intro h
    have := Nat.le_of_mem_primeFactors h
    omega
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hs p h).ne_zero)
  have hqk : q ∣ k := Finset.dvd_prod_of_mem (fun p : ℕ => p) hqs
  have hkq : q ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hqk
  have hc : k.Coprime a := by
    apply Nat.Coprime.prod_left
    intro p h
    apply (hs p h).coprime_iff_not_dvd.mpr
    intro hd
    have : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hs p h, hd, ha.ne'⟩
    exact (Finset.mem_sdiff.mp h).2 this
  have hpf : k.primeFactors = s := Nat.primeFactors_prod hs
  have hab (c : ℕ) (hc : 0 < c) (hcq : c ≤ q) : c.primeFactors ⊆ Nat.primesLE q := by
    intro p hp'
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp').trans hcq,
      Nat.prime_of_mem_primeFactors hp'⟩
  have hr : (a*b*k).primeFactors = Nat.primesLE q := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne' hb.ne') hk,
      Nat.primeFactors_mul ha.ne' hb.ne', hpf]
    ext p
    simp only [Finset.mem_union, s, Finset.mem_sdiff]
    have h1 := hab a ha haq.le
    have h2 := hab b hb hbq
    constructor
    · rintro ((hp | hp) | hp)
      · exact h1 hp
      · exact h2 hp
      · exact hp.1
    · intro hp
      by_cases hpa : p ∈ a.primeFactors
      · exact Or.inl (Or.inl hpa)
      · exact Or.inr ⟨hp, hpa⟩
  refine ⟨k, Nat.pos_of_ne_zero hk, ?_, hc, q, ?_⟩
  · intro h
    have := List.le_sum_of_mem h
    omega
  · unfold rad
    rw [hr, ← primorial_eq_prod_primesLE]

private theorem next_spec (l : List ℕ) (h₁ : 0 < l.getD 1 0)
    (h₂ : 0 < l.getD 0 0) : 0 < nextTerm l ∧ nextTerm l ∉ l := by
  obtain ⟨k, hk, hkl, hc, hr⟩ := fresh l h₁ h₂
  have h : {k : ℕ | 0 < k ∧ k ∉ l ∧ k.Coprime (l.getD 1 0) ∧
      IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}.Nonempty := ⟨k, hk, hkl, hc, hr⟩
  exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩

private theorem length_st (n : ℕ) : (st n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [st, List.length_cons, ih]

private theorem pos_heads (n : ℕ) : 0 < (st n).getD 1 0 ∧ 0 < (st n).getD 0 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (st n).getD 0 0 ∧ 0 < nextTerm (st n)
    exact ⟨ih.2, (next_spec _ ih.1 ih.2).1⟩

private theorem fresh_head (n : ℕ) : nextTerm (st n) ∉ st n :=
  (next_spec _ (pos_heads n).1 (pos_heads n).2).2

private theorem mem_mono {i j : ℕ} (h : i ≤ j) {x : ℕ} : x ∈ st i → x ∈ st j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j h ih =>
    intro hx
    exact List.mem_cons_of_mem _ (ih hx)

private theorem head_mem (n : ℕ) : (st n).headD 0 ∈ st n := by
  cases n with
  | zero => decide
  | succ n => simp [st]

private theorem head_ne {i j : ℕ} (h : i < j) :
    (st i).headD 0 ≠ (st j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_mono (show i ≤ j by omega) (head_mem i)
    rw [he, st] at hm
    exact fresh_head j hm

private theorem head_ne_one (n : ℕ) : (st n).headD 0 ≠ 1 := by
  cases n with
  | zero => decide
  | succ n =>
    change nextTerm (st n) ≠ 1
    intro he
    apply fresh_head n
    rw [he]
    exact mem_mono (Nat.zero_le n) (by decide : 1 ∈ st 0)

private theorem a_shift (n : ℕ) : a (n + 2) = (st n).headD 0 := by
  unfold a
  have hl : n + 2 - 1 < (st (n + 2)).length := by rw [length_st]; omega
  rw [List.getD_reverse _ hl, length_st]
  have hi : n + 2 + 2 - 1 - (n + 2 - 1) = 2 := by omega
  rw [hi, show n + 2 = (n + 1) + 1 by omega, st, st]
  change (st n).getD 0 0 = (st n).headD 0
  cases st n <;> rfl

end A374351Proof

open A374351Proof

theorem OMA.solution : OMA.R_oeis_a374351_R1.H2 := by
  intro x hx y hy he
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have forward (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    intro eq
    by_cases h1 : i = 1
    · subst i
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [a_shift] at eq
      have : a 1 = 1 := rfl
      rw [this] at eq
      exact head_ne_one k eq.symm
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
      rw [a_shift, a_shift] at eq
      exact head_ne (show k < l by omega) eq
  rcases lt_trichotomy x y with h | h | h
  · exact (forward x y hx h he).elim
  · exact h
  · exact (forward y x hy h he.symm).elim

import OMAReductions.R_oeis_a216231_R1

-- Reduction oeis-a216231.R1.H1.R1 of step oeis-a216231.R1.H1
-- Credit: @Wineondili

namespace OMA.R_oeis_a216231_R1_H1_R1

open OMA.S_oeis_a216231

theorem length_prefix (j : ℕ) : (seqList j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [seqList, ih, Nat.add_assoc]

theorem prefix_entry {i j : ℕ} (hi : i < j + 2) : (seqList j).getD i 0 = a i := by
  have stable : ∀ k : ℕ, i < k + 2 → (seqList (k + 1)).getD i 0 = (seqList k).getD i 0 := by
    intro k h
    simp only [seqList, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (seqList k).length by rwa [length_prefix])]
  induction j with
  | zero =>
    interval_cases i <;> rfl
  | succ j ih =>
    by_cases h : i < j + 2
    · exact (stable j h).trans (ih h)
    · have e : i = j + 2 := by omega
      subst i
      exact (stable (j + 1) (by omega)).symm

theorem append_value (j : ℕ) : a (j+2) = step (seqList j) := by
  rw [← prefix_entry (i := j+2) (j := j+1) (by omega), seqList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (length_prefix j).le, length_prefix]
  simp

theorem recurrence (j : ℕ) :
    (a (j+2) = a (j+1) + a j ∧
      ∀ k, 0 < k → k ≤ j → ¬ (a (j+1) + a k).Prime) ∨
      ∃ k, 0 < k ∧ k ≤ j ∧ a (j+2) = a (j+1) + a k ∧ (a (j+2)).Prime := by
  rw [append_value, step]
  simp only [length_prefix, show j+2-1 = j+1 by omega, show j+2-2 = j by omega,
    prefix_entry (i := j+1) (j := j) (by omega), prefix_entry (i := j) (j := j) (by omega)]
  split
  next k hk =>
    obtain ⟨hr, hp⟩ := List.mem_filter.mp (List.mem_of_getLast? hk)
    have hkj : k ≤ j := by have := List.mem_range.mp hr; omega
    have he := prefix_entry (i := k) (j := j) (by omega)
    change decide (0 < k ∧ (a (j+1) + (seqList j).getD k 0).Prime) = true at hp
    have hp' := of_decide_eq_true hp
    rw [he] at hp' ⊢
    exact Or.inr ⟨k, hp'.1, hkj, rfl, hp'.2⟩
  next hn =>
    refine Or.inl ⟨rfl, ?_⟩
    intro k hk hkj hp
    have hem := List.getLast?_eq_none_iff.mp hn
    have mem : k ∈ (List.range (j+1)).filter (fun t => decide (0 < t ∧ (a (j+1) + (seqList j).getD t 0).Prime)) := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk, by rwa [prefix_entry (by omega : k < j+2)]⟩⟩
    rw [hem] at mem
    simp at mem

theorem has_addend (j : ℕ) : ∃ k ≤ j, (0 < j → 0 < k) ∧ a (j+2) = a (j+1) + a k := by
  rcases recurrence j with h | ⟨k, hp, hk, h, _⟩
  · exact ⟨j, le_rfl, id, h.1⟩
  · exact ⟨k, hk, fun _ => hp, h⟩

theorem mono_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide
  | succ j =>
    change a (j+1) ≤ a (j+2)
    obtain ⟨k, _, _, h⟩ := has_addend j
    omega

theorem odd_step (n : ℕ) (h : Odd (a n)) (h' : Odd (a (n+1))) :
    ∃ k < n, Even (a k) ∧ a (n+1) = a n + a k := by
  cases n with
  | zero => change Odd 0 at h; simp at h
  | succ j =>
    obtain ⟨k, hk, _, he⟩ := has_addend j
    refine ⟨k, by omega, ?_, he⟩
    rw [he] at h'
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at h h'
    omega

theorem odd_increment_bound {b t : ℕ} (h : ∀ i ≤ t+1, Odd (a (b+i))) :
    a (b+t+1) ≤ a (b+t) + a b := by
  have cur := h t (by omega)
  have nxt : Odd (a (b+t+1)) := by simpa [Nat.add_assoc] using h (t+1) le_rfl
  obtain ⟨k, hk, even_k, he⟩ := odd_step _ cur nxt
  have before : k < b := by
    by_contra! hb
    have odd_k := h (k-b) (by omega)
    rw [show b + (k-b) = k by omega] at odd_k
    exact (Nat.not_odd_iff_even.mpr even_k) odd_k
  rw [he]
  exact Nat.add_le_add_left (mono_a before.le) _

theorem odd_segment_bound {b t u : ℕ} (h : ∀ i ≤ t+u, Odd (a (b+i))) :
    a (b+t+u) ≤ a (b+t) + u * a b := by
  induction u with
  | zero => simp
  | succ u ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step_bound := odd_increment_bound (b := b) (t := t+u) (fun i hi => h i (by omega))
    simp only [Nat.add_assoc] at step_bound prev ⊢
    rw [Nat.succ_mul]
    omega

theorem window_of_odd_block (L b : ℕ) (h : ∀ i ≤ L*L+L, Odd (a (b+i))) :
    ∃ n, b ≤ n ∧ n+L ≤ b+(L*L+L) ∧ a (n+L) < 2*a n := by
  by_contra! bad
  have room {j : ℕ} (hj : j ≤ L) : b+j*L+L ≤ b+(L*L+L) := by
    have := Nat.mul_le_mul_right L hj
    omega
  have gains : ∀ j ≤ L, (j+1) * a b ≤ a (b+j*L) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have hb := mono_a (show b ≤ b+j*L by omega)
      have dbl := bad (b+j*L) (by omega) (room (by omega))
      rw [Nat.succ_mul j L, ← Nat.add_assoc, Nat.succ_mul (j+1)]
      omega
  have lower := gains L le_rfl
  rw [Nat.succ_mul] at lower
  have pos : 0 < a b := by obtain ⟨k, hk⟩ := h 0 (by omega); simpa using (show 0 < a (b+0) by omega)
  have upper := odd_segment_bound (b := b) (t := L*L) (u := L) h
  have dbl := bad (b+L*L) (by omega) (room le_rfl)
  omega

theorem prime_or_balanced_product {x : ℕ} (hx : 2 ≤ x) (hs : x < 2 * x.minFac ^ 2) :
    x.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 2*p ∧ x = p*q := by
  by_cases prime_x : x.Prime
  · exact Or.inl prime_x
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have eqn : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) prime_x
  have cutoff : q < 2*p := by
    by_contra! contrary
    have prod := Nat.mul_le_mul_left p contrary
    change x < 2 * p^2 at hs
    nlinarith only [prod, hs, eqn]
  have hq : q.Prime := by
    by_contra composite
    have hr := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have qdvd : q ∣ x := ⟨p, by rw [← eqn, Nat.mul_comm]⟩
    have hpr : p ≤ q.minFac := Nat.minFac_le_of_dvd hr ((Nat.minFac_dvd q).trans qdvd)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) composite
    have squares := Nat.pow_le_pow_left hpr 2
    have twice := Nat.mul_le_mul_right p hp2
    nlinarith only [cutoff, hsq, squares, twice]
  exact Or.inr ⟨p, q, hp, hq, hpq, cutoff, eqn.symm⟩

-- Every search in the block has an eligible sum surviving trial division
-- through the square root of half the sum.
def H1 : Prop := ∀ w : ℕ, ∃ b : ℕ, ∀ j, b ≤ j → j < b+w →
  ∃ k, 0 < k ∧ k ≤ j ∧ 2 ≤ a (j+1) + a k ∧
    a (j+1) + a k < 2 * (a (j+1) + a k).minFac ^ 2

-- For each width, intervals avoiding all eligible balanced semiprime sums
-- have bounded gaps between their starting indices.
def H2 : Prop := ∀ w : ℕ, ∃ D : ℕ, ∀ b : ℕ, ∃ s : ℕ, b ≤ s ∧ s ≤ b+D ∧
  ∀ j, s ≤ j → j < s+w → ∀ k, 0 < k → k ≤ j → ∀ p q : ℕ,
    p.Prime → q.Prime → p ≤ q → q < 2*p → a (j+1) + a k ≠ p*q

theorem main : H1 → H2 → OMA.R_oeis_a216231_R1.H1 := by
  intro sifted clear L
  let w := L*L+L+3
  obtain ⟨D, hD⟩ := clear w
  obtain ⟨b, hb⟩ := sifted (D+w)
  obtain ⟨s, hbs, hsb, hclear⟩ := hD b
  have odd_block : ∀ i ≤ L*L+L, Odd (a ((s+4)+i)) := by
    intro i hi
    let j := s+2+i
    have hsj : s ≤ j := by dsimp [j]; omega
    have hjw : j < s+w := by dsimp [j,w]; omega
    obtain ⟨k, hk0, hkj, hsum, hrough⟩ := hb j (by omega) (by omega)
    have cand : (a (j+1) + a k).Prime := by
      rcases prime_or_balanced_product hsum hrough with h | ⟨p, q, hp, hq, hpq, hq2, he⟩
      · exact h
      · exact (hclear j hsj hjw k hk0 hkj p q hp hq hpq hq2 he).elim
    have success : (a (j+2)).Prime := by
      rcases recurrence j with ⟨_, empty⟩ | ⟨_, _, _, _, hp⟩
      · exact (empty k hk0 hkj cand).elim
      · exact hp
    have four : 2 < a 4 := by decide
    have large := mono_a (show 4 ≤ j+2 by dsimp [j]; omega)
    rw [show s+4+i = j+2 by dsimp [j]; omega]
    exact success.odd_of_ne_two (by omega)
  obtain ⟨n, _, _, win⟩ := window_of_odd_block L (s+4) odd_block
  exact ⟨n, win⟩

end OMA.R_oeis_a216231_R1_H1_R1

import OMAStatements.S_oeis_a048718

-- Paul D. Hanna's identities, previously verified in Walnut by Sebastian Karlsson.
-- First Lean proof #28514. The carry into the first product is always zero.
-- The other two products share a single carry, bounded by 0, 1, or 2.
open OMA.S_oeis_a048718

private abbrev blocks : List (ℕ × ℕ) := [(1,0), (4,1)]

private lemma block {x : ℕ} (hs : Sparse x) :
    ∃ v ∈ blocks, x % 2 ^ v.1 = v.2 := by
  by_cases he : x % 2 = 0
  · exact ⟨(1,0), by decide, he⟩
  have noBit (i : ℕ) (hi : 0 < i) (hl : i < 4) : x / 2^i % 2 ≠ 1 := by
    intro h
    have := hs 0 i hi (by simp [Nat.testBit_zero]; omega)
      (by simp [Nat.testBit_eq_decide_div_mod_eq, h])
    omega
  have h₁ := noBit 1 (by decide) (by decide)
  have h₂ := noBit 2 (by decide) (by decide)
  have h₃ := noBit 3 (by decide) (by decide)
  exact ⟨(4,1), by decide, by norm_num at *; omega⟩

private abbrev transitions (a b c cap : ℕ) :=
  ∀ t : Fin (cap+1), ∀ v ∈ blocks,
    let m := 2 ^ v.1
    let u := a * v.2
    let s := b * v.2 + t.val
    let r := c * v.2 + t.val
    u / m = 0 ∧ s / m = r / m ∧ s / m ≤ cap ∧ (u % m ^^^ s % m) = r % m

private lemma products {a b c cap : ℕ} (ht : transitions a b c cap)
    (x : ℕ) (hs : Sparse x) (t : Fin (cap+1)) :
    (a*x ^^^ (b*x+t.val)) = c*x+t.val := by
  induction x using Nat.strong_induction_on generalizing t with
  | h x ih =>
    rcases x.eq_zero_or_pos with rfl | hx
    · simp
    obtain ⟨v,hv,hd⟩ := block hs
    let m := 2 ^ v.1
    have hm : 1 < m := by
      have hb : v = (1,0) ∨ v = (4,1) := by simpa [blocks] using hv
      rcases hb with rfl | rfl <;> decide
    obtain ⟨ha,he,hcap,lo⟩ := ht t v hv
    let y := x / m
    have hy : Sparse y := by
      intro i j hij hi hj
      rw [Nat.testBit_div_two_pow] at hi hj
      have := hs _ _ (Nat.add_lt_add_right hij _) hi hj
      omega
    have high := ih y (Nat.div_lt_self hx hm) hy ⟨_, Nat.lt_succ_of_le hcap⟩
    have expand (d s : ℕ) : d*x+s = (d*v.2+s) + m*(d*y) := by
      have eq : x = v.2 + m*y := by rw [← hd]; exact (Nat.mod_add_div x m).symm
      calc d*x+s = d*(v.2+m*y)+s := by rw [← eq]
           _ = _ := by ring
    have hmpos : 0 < m := by omega
    suffices X : ((a*x) ^^^ (b*x+t.val)) % m = (c*x+t.val) % m ∧
        ((a*x) ^^^ (b*x+t.val)) / m = (c*x+t.val) / m by
      calc _ = _ := (Nat.mod_add_div _ m).symm
           _ = _ := by rw [X.1,X.2,Nat.mod_add_div]
    rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, ← Nat.add_zero (a*x),
      expand a 0, expand b, expand c]
    dsimp only [m] at hmpos ⊢
    simp only [Nat.add_zero, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hmpos,
      ha, Nat.zero_add]
    refine ⟨lo, ?_⟩
    rw [← he]
    simpa [Nat.add_comm] using high

theorem OMA.solution : type_of% @OMA.S_oeis_a048718.main := by
  intro n
  have hs : Sparse (a n) := by
    apply Nat.nth_mem_of_infinite
    apply Set.infinite_of_forall_exists_gt
    refine fun m => ⟨2^m, ?_, Nat.lt_two_pow_self⟩
    intro i j hij hi hj
    simp [Nat.testBit_two_pow] at hi hj
    omega
  have rule (u v w cap : ℕ) (h : transitions u v w cap) :=
    products h (a n) hs (0 : Fin (cap+1))
  exact ⟨by simpa using rule 1 14 15 0 (by decide),
    rule 3 9 10 0 (by decide), rule 3 13 14 0 (by decide),
    rule 5 9 12 0 (by decide), rule 5 11 14 0 (by decide),
    rule 6 11 13 0 (by decide), rule 7 9 14 0 (by decide),
    rule 7 10 13 0 (by decide), rule 7 11 12 0 (by decide),
    rule 12 21 25 1 (by decide), rule 12 37 41 2 (by decide)⟩

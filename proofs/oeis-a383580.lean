import OMAStatements.S_oeis_a383580

/-!
Zachary Barbanell's four-weight conjecture, https://oeis.org/A383580.
The counterexample and the shifted-bitset computation are due to the original
Lean disproof in PR #172898. Label each move by its four coefficients. A set
bit in layer n then yields a representation of cost at most n directly by
adding the label to the coefficients recovered from the preceding layer.
-/

namespace FourWeights

private abbrev Coeff := ℤ × ℤ × ℤ × ℤ

private def value (c : Coeff) : ℤ :=
  c.1 * 40 + c.2.1 * 53 + c.2.2.1 * 3465 + c.2.2.2 * 3767

private def cost (c : Coeff) : ℤ := |c.1| + |c.2.1| + |c.2.2.1| + |c.2.2.2|

private def moves : List Coeff :=
  [(0,0,0,0), (1,0,0,0), (-1,0,0,0), (0,1,0,0), (0,-1,0,0),
   (0,0,1,0), (0,0,-1,0), (0,0,0,1), (0,0,0,-1)]

private def shift (c : Coeff) := (3767 + value c).toNat

private def extend (bits : ℕ) : List Coeff → ℕ
  | [] => 0
  | c :: cs => (bits <<< shift c) ||| extend bits cs

private def layer : ℕ → ℕ
  | 0 => 1
  | n + 1 => extend (layer n) moves

private lemma predecessor (bits j : ℕ) (cs : List Coeff)
    (h : (extend bits cs).testBit j = true) :
    ∃ c ∈ cs, ∃ i, bits.testBit i = true ∧ i + shift c = j := by
  induction cs with
  | nil => simp [extend] at h
  | cons c cs ih =>
    simp only [extend, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hb⟩ | hs
    · exact ⟨c, List.mem_cons_self, j - shift c, hb, by omega⟩
    · obtain ⟨d, hd, i, hb, he⟩ := ih hs
      exact ⟨d, List.mem_cons_of_mem c hd, i, hb, he⟩

private lemma decode (n j : ℕ) (h : (layer n).testBit j = true) :
    ∃ c : Coeff, value c = (j : ℤ) - n * 3767 ∧ cost c ≤ n := by
  induction n generalizing j with
  | zero =>
    have hj : j = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst j
    exact ⟨(0,0,0,0), by decide, by decide⟩
  | succ n ih =>
    obtain ⟨d, hd, i, hb, hij⟩ := predecessor _ _ _ h
    obtain ⟨c, hv, hc⟩ := ih i hb
    have legal : ∀ a ∈ moves, (shift a : ℤ) = 3767 + value a ∧ cost a ≤ 1 := by decide
    obtain ⟨hs, hcost⟩ := legal d hd
    refine ⟨c + d, ?_, ?_⟩
    · have he := congrArg (fun t : ℕ => (t : ℤ)) hij
      push_cast at he ⊢
      change (c.1+d.1)*40 + (c.2.1+d.2.1)*53 + (c.2.2.1+d.2.2.1)*3465 +
        (c.2.2.2+d.2.2.2)*3767 = _
      unfold value at hs hv
      omega
    · change |c.1+d.1| + |c.2.1+d.2.1| + |c.2.2.1+d.2.2.1| + |c.2.2.2+d.2.2.2| ≤ _
      unfold cost at hc hcost
      push_cast
      linarith [abs_add_le c.1 d.1, abs_add_le c.2.1 d.2.1,
        abs_add_le c.2.2.1 d.2.2.1, abs_add_le c.2.2.2 d.2.2.2]

open OMA.S_oeis_a383580

private lemma covers : 37913 ∈ S 22 := by
  refine ⟨40,53,3465,3767, ?_⟩
  intro m hm
  have allBits : (layer 22 >>> 82874) % 2^37914 = 2^37914 - 1 := by decide +kernel
  have hb := congrArg (fun t : ℕ => t.testBit m) allBits
  have bit : (layer 22).testBit (82874 + m) = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
      show m < 37914 by omega, decide_true, Bool.true_and] using hb
  obtain ⟨c, hv, hc⟩ := decode 22 _ bit
  refine ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, ?_, hc⟩
  simpa [value] using hv

end FourWeights

open OMA.S_oeis_a383580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383580.main) := by
  intro conjecture
  have maximum : (Finset.range 22).sup (fun m => (P 22 m).toNat) = 37895 := by decide +kernel
  have claimed : sSup (S 22) = 37895 := (conjecture 22 (by decide)).trans maximum
  by_cases bounded : BddAbove (S 22)
  · have := le_csSup bounded FourWeights.covers
    omega
  · rw [Nat.sSup_of_not_bddAbove bounded] at claimed
    contradiction

import OMAStatements.S_oeis_a046040

/-! Reduction of OEIS A046040. The exact bounded count and the last listed member
are checked by kernel computation. The break at 10^16 is the upper limit of
the five-cube computation in Deshouillers, Hennecart and Landreau,
“7 373 170 279 850”, Mathematics of Computation 69 (2000), DOI 10.1090/S0025-5718-99-01116-3.
Credit: @speech115
-/

namespace OMA.R_oeis_a046040_R1
open OMA.S_oeis_a046040

theorem split_cube (k n : ℕ) :
    IsSumOfPosCubes (k+1) n ↔
      ∃ x, 0 < x ∧ x^3 ≤ n ∧ IsSumOfPosCubes k (n-x^3) := by
  constructor
  · rintro ⟨f, hp, hs⟩
    rw [Fin.sum_univ_succ] at hs
    exact ⟨f 0, hp 0, by omega, fun i => f i.succ, fun i => hp i.succ, by simp only [← hs, Nat.add_sub_cancel_left]⟩
  · rintro ⟨x, hx, hn, f, hp, hs⟩
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      exact Fin.cases hx hp i
    · rw [Fin.sum_univ_succ]
      simpa using (show x^3 + ∑ i, (f i)^3 = n by omega)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Every layer marks exactly the sums of its stated number of positive cubes.
The mask discards bits shared with earlier layers, then truncates at the bound. -/
theorem bounded_certificate :
    {n : ℕ | n ≤ 1290740 ∧ n ∈ reqSixCubes}.ncard = 3922 ∧ 1290740 ∈ reqSixCubes := by
  let step (R bits : ℕ) : ℕ := R.fold (fun r _ prev => prev ||| (bits <<< ((r+1)^3))) 0
  let layer (R k : ℕ) : ℕ := k.fold (fun _ _ prev => step R prev) 1
  have step_spec (R bits n : ℕ) :
      (step R bits).testBit n = true ↔
        ∃ x, 0 < x ∧ x ≤ R ∧ x^3 ≤ n ∧ bits.testBit (n-x^3) = true := by
    induction R with
    | zero => simp [step]
    | succ R ih =>
      change ((step R bits ||| (bits <<< ((R+1)^3))).testBit n = true) ↔ _
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨x, hx, hR, hn, h⟩ | ⟨hn, h⟩)
        · exact ⟨x, hx, by omega, hn, h⟩
        · exact ⟨R+1, by omega, le_rfl, hn, h⟩
      · rintro ⟨x, hx, hR, hn, h⟩
        by_cases he : x = R+1
        · subst x; exact Or.inr ⟨hn, h⟩
        · exact Or.inl ⟨x, hx, by omega, hn, h⟩
  have layer_spec (R k n : ℕ) (hn : n < (R+1)^3) :
      (layer R k).testBit n = true ↔ IsSumOfPosCubes k n := by
    induction k generalizing n with
    | zero =>
      change (1 : ℕ).testBit n = true ↔ IsSumOfPosCubes 0 n
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, IsSumOfPosCubes,
        Finset.univ_eq_empty, Finset.sum_empty]
      constructor
      · rintro rfl; exact ⟨Fin.elim0, by simp, rfl⟩
      · rintro ⟨_, _, rfl⟩; rfl
    | succ k ih =>
      change (step R (layer R k)).testBit n = true ↔ IsSumOfPosCubes (k+1) n
      rw [step_spec, split_cube]
      constructor
      · rintro ⟨x, hx, _, hxn, h⟩
        exact ⟨x, hx, hxn, (ih _ (by omega)).mp h⟩
      · rintro ⟨x, hx, hxn, h⟩
        have hR : x ≤ R := by
          by_contra! hneg
          have hpow : (R+1)^3 ≤ x^3 := Nat.pow_le_pow_left hneg 3
          omega
        exact ⟨x, hx, hR, hxn, (ih _ (by omega)).mpr h⟩
  let belowSix (R k : ℕ) : ℕ := k.fold (fun j _ prev => prev ||| layer R j) 0
  have lower_spec (R k n : ℕ) (hn : n < (R+1)^3) :
      (belowSix R k).testBit n = true ↔ ∃ j < k, IsSumOfPosCubes j n := by
    induction k with
    | zero => simp [belowSix]
    | succ k ih =>
      change ((belowSix R k ||| layer R k).testBit n = true) ↔ _
      simp only [Nat.testBit_or, Bool.or_eq_true, ih, layer_spec R k n hn,
        Nat.exists_lt_succ_right]
  let mask (R B : ℕ) :=
    let six := layer R 6
    (six ^^^ (six &&& belowSix R 6)) % 2^(B+1)
  have mask_spec (R B n : ℕ) (hB : B < (R+1)^3) :
      (mask R B).testBit n = true ↔ n ≤ B ∧ n ∈ reqSixCubes := by
    by_cases hn : n ≤ B
    · have h := hn.trans_lt hB
      simp only [mask, Nat.testBit_mod_two_pow, show n < B+1 by omega, decide_true,
        Bool.true_and, Nat.testBit_xor, Nat.testBit_and, hn, true_and]
      change _ ↔ IsSumOfPosCubes 6 n ∧ ∀ j < 6, ¬ IsSumOfPosCubes j n
      rw [← layer_spec R 6 n h, show (∀ j < 6, ¬ IsSumOfPosCubes j n) ↔
        ¬ ∃ j < 6, IsSumOfPosCubes j n by simp, ← lower_spec R 6 n h]
      cases (layer R 6).testBit n <;> cases (belowSix R 6).testBit n <;> decide
    · simp [mask, Nat.testBit_mod_two_pow, hn, show ¬ n < B+1 by omega]
  -- Count the low 2^d bits by splitting into two halves. Skip empty blocks.
  let countBits (d : ℕ) : ℕ → ℕ := d.fold (α := ℕ → ℕ) (fun j _ prev b => if b = 0 then 0 else
      prev (b % 2^(2^j)) + prev (b >>> (2^j))) (fun b => if b.testBit 0 then 1 else 0)
  have count_spec (d b : ℕ) : countBits d b =
      ∑ i ∈ Finset.range (2^d), (if b.testBit i then 1 else 0 : ℕ) := by
    induction d generalizing b with
    | zero =>
      change (if b.testBit 0 then 1 else 0) = _
      simp only [pow_zero, Finset.sum_range_one]
    | succ d ih =>
      change (if b = 0 then 0 else countBits d (b % 2^(2^d)) + countBits d (b >>> (2^d))) = _
      by_cases hb : b = 0
      · simp [hb]
      · rw [if_neg hb, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
        · simp
  have number : countBits 21 (mask 108 1290740) = 3922 := by
    decide +kernel
  have last : (mask 108 1290740).testBit 1290740 = true := by
    decide +kernel
  refine ⟨?_, ((mask_spec 108 1290740 1290740 (by decide)).mp last).2⟩
  let b := mask 108 1290740
  let s := (Finset.range (2^21)).filter (fun n => b.testBit n = true)
  have hs : {n : ℕ | n ≤ 1290740 ∧ n ∈ reqSixCubes} = (s : Set ℕ) := by
    ext n
    change (n ≤ 1290740 ∧ n ∈ reqSixCubes) ↔ n ∈ s
    simp only [s, Finset.mem_filter, Finset.mem_range]
    rw [show b.testBit n = true ↔ _ from mask_spec 108 1290740 n (by decide)]
    constructor
    · intro h; exact ⟨lt_of_le_of_lt h.1 (by decide), h⟩
    · exact And.right
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]
  exact (count_spec 21 b).symm.trans number

/-- The interval covered by the published five-nonnegative-cubes computation;
deleting zero summands leaves at most five positive cubes. -/
def H1 : Prop := ∀ n : ℕ, 1290740 < n → n ≤ 10^16 → ∃ k < 6, IsSumOfPosCubes k n

/-- Above the published interval, a six-cube representation cannot be minimal. -/
def H2 : Prop := ∀ n : ℕ, 10^16 < n → IsSumOfPosCubes 6 n → ∃ k < 6, IsSumOfPosCubes k n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046040.main := by
  intro h1 h2
  have bound : ∀ n ∈ reqSixCubes, n ≤ 1290740 := by
    intro n hn
    by_contra! h
    obtain ⟨k, hk, rep⟩ := (le_or_gt n (10^16)).elim (h1 n h) (fun hn' => h2 n hn' hn.1)
    exact hn.2 k hk rep
  have allTerms : {n : ℕ | n ≤ 1290740 ∧ n ∈ reqSixCubes} = reqSixCubes := by
    ext n
    exact ⟨And.right, fun hn => ⟨bound n hn, hn⟩⟩
  obtain ⟨count, endpoint⟩ := bounded_certificate
  exact ⟨(Set.finite_le_nat 1290740).subset (fun n hn => bound n hn),
    allTerms ▸ count, endpoint, bound⟩

end OMA.R_oeis_a046040_R1

import OMAReductions.R_oeis_a292764_R1

/-!
Encode the disk positions as base-four digits. Sets of configurations are
represented by bits indexed by those encodings. Each move is a shift
intersected with the mask for its legal destinations.
-/
-- Credit: @DTitovAI

open OMA.S_oeis_a292764
open scoped BigOperators SetRel

private abbrev Config (n : ℕ) := Fin n → Fin 4

private def code : (n : ℕ) → Config n → ℕ
  | 0, _ => 0
  | n + 1, c => code n (fun i => c i.castSucc) + (c (Fin.last n)).val * 4 ^ n

private def bitUnion : List ℕ → ℕ := List.foldr (fun x y => x ||| y) 0

private def mask : (n : ℕ) → (Fin n → Fin 4 → Bool) → ℕ
  | 0, _ => 1
  | n + 1, ok =>
      let low := mask n (fun i => ok i.castSucc)
      bitUnion ((List.finRange 4).map fun p =>
        if ok (Fin.last n) p then low <<< (p.val * 4 ^ n) else 0)

private def legalDest {n : ℕ} (j : Fin n) (p : Fin 4) (i : Fin n) (q : Fin 4) : Bool :=
  if i < j then decide (q ≠ p ∧ q ≠ p + 1)
  else if i = j then decide (q = p + 1)
  else true

private def moves (n : ℕ) : List (Bool × ℕ × ℕ) :=
  (List.finRange n).flatMap fun j =>
    (List.finRange 4).map fun p =>
      (p == 3, 4 ^ j.val, mask n (legalDest j p))

private def propagate (edges : List (Bool × ℕ × ℕ)) (s : ℕ) : ℕ :=
  s ||| bitUnion (edges.map fun (wrap, d, allowed) =>
    (if wrap then s >>> (3 * d) else s <<< d) &&& allowed)

private def reachableBits (edges : List (Bool × ℕ × ℕ)) : ℕ → ℕ
  | 0 => 1
  | k + 1 => propagate edges (reachableBits edges k)

private def rendered (n k : ℕ) : Bool :=
  (reachableBits (moves n) k).testBit (code n (fun _ => 2))

private theorem code_lt (n : ℕ) (c : Config n) : code n c < 4 ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
      have hlo := ih (fun i => c i.castSucc)
      have hmul := Nat.mul_le_mul_right (4 ^ n)
        (show (c (Fin.last n)).val + 1 ≤ 4 from (c (Fin.last n)).isLt)
      rw [Nat.add_mul, one_mul] at hmul
      rw [code, pow_succ']
      omega

private theorem code_injective (n : ℕ) : Function.Injective (code n) := by
  induction n with
  | zero =>
      intro a b _
      exact funext (fun i => i.elim0)
  | succ n ih =>
      intro a b heq
      have hdiv (c : Config (n + 1)) :
          code (n + 1) c / 4 ^ n = (c (Fin.last n)).val := by
        rw [code, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (code_lt n _), zero_add]
      have hlast : a (Fin.last n) = b (Fin.last n) := by
        apply Fin.ext
        rw [← hdiv a, ← hdiv b, heq]
      have hlow : (fun i : Fin n => a i.castSucc) = (fun i : Fin n => b i.castSucc) := by
        apply ih
        rw [code, code, hlast] at heq
        exact Nat.add_right_cancel heq
      funext i
      refine Fin.lastCases hlast (fun j => congrFun hlow j) i

private theorem code_zero (n : ℕ) : code n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [code, ih]

private theorem code_sum (n : ℕ) (c : Config n) :
    code n c = ∑ i : Fin n, (c i).val * 4 ^ i.val := by
  induction n with
  | zero => simp [code]
  | succ n ih => simp [code, ih, Fin.sum_univ_castSucc]

private theorem union_test (xs : List ℕ) (i : ℕ) :
    (bitUnion xs).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [bitUnion]
  | cons x xs ih =>
      change (x ||| bitUnion xs).testBit i = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true_iff, ih]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem mask_test (n : ℕ) (ok : Fin n → Fin 4 → Bool) (idx : ℕ) :
    (mask n ok).testBit idx = true ↔
      ∃ c : Config n, code n c = idx ∧ ∀ j : Fin n, ok j (c j) = true := by
  induction n generalizing idx with
  | zero =>
      rw [mask, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h
        exact ⟨fun i => i.elim0, h.symm, fun j => j.elim0⟩
      · rintro ⟨_, h, _⟩
        exact h.symm
  | succ n ih =>
      rw [mask, union_test]
      constructor
      · rintro ⟨a, ha, hbit⟩
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
        by_cases hp : ok (Fin.last n) p = true
        · rw [if_pos hp, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq] at hbit
          obtain ⟨hc, hcode, hok⟩ := (ih _ _).mp hbit.2
          refine ⟨Fin.snoc hc p, ?_, ?_⟩
          · simp only [code, Fin.snoc_castSucc, Fin.snoc_last]
            change code n hc + p.val * 4 ^ n = idx
            rw [hcode]
            exact Nat.sub_add_cancel hbit.1
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa only [Fin.snoc_last] using hp
            · simpa only [Fin.snoc_castSucc] using hok i
        · rw [if_neg hp, Nat.zero_testBit] at hbit
          contradiction
      · rintro ⟨c, rfl, hc⟩
        let p := c (Fin.last n)
        refine ⟨_, List.mem_map.mpr ⟨p, by simp, rfl⟩, ?_⟩
        rw [if_pos (hc (Fin.last n)), Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq]
        have hcode : code (n + 1) c =
            code n (fun i => c i.castSucc) + p.val * 4 ^ n := rfl
        refine ⟨by omega, (ih _ _).mpr ⟨fun i => c i.castSucc, by omega, ?_⟩⟩
        exact fun i => hc i.castSucc

private theorem mask_test_code (n : ℕ) (ok : Fin n → Fin 4 → Bool) (c : Config n) :
    (mask n ok).testBit (code n c) = true ↔ ∀ j : Fin n, ok j (c j) = true := by
  rw [mask_test]
  constructor
  · rintro ⟨d, heq, hd⟩
    exact (code_injective n heq) ▸ hd
  · intro h
    exact ⟨c, rfl, h⟩

private theorem dest_spec {n : ℕ} (j : Fin n) (p : Fin 4) (c : Config n) :
    (∀ i, legalDest j p i (c i) = true) ↔
      c j = p + 1 ∧ ∀ i < j, c i ≠ p ∧ c i ≠ p + 1 := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [legalDest] using h j
    · simpa [legalDest, hi] using h i
  · rintro ⟨hj, hsmall⟩ i
    by_cases hi : i < j
    · simpa [legalDest, hi] using hsmall i hi
    · by_cases hij : i = j
      · subst i
        simp [legalDest, hj]
      · simp [legalDest, hi, hij]

private theorem code_balance {n : ℕ} (a b : Config n) (j : Fin n)
    (h : ∀ i, i ≠ j → b i = a i) :
    code n a + (b j).val * 4 ^ j.val = code n b + (a j).val * 4 ^ j.val := by
  have ha := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => (a i).val * 4 ^ i.val) (Finset.mem_univ j)
  have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => (b i).val * 4 ^ i.val) (Finset.mem_univ j)
  rw [code_sum n a, code_sum n b, ← ha, ← hb]
  have hs : (∑ i ∈ Finset.univ.erase j, (b i).val * 4 ^ i.val) =
      ∑ i ∈ Finset.univ.erase j, (a i).val * 4 ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_erase.mp hi).1]
  rw [hs]
  ac_rfl

private theorem shift_test {n : ℕ} (s : ℕ) (a b : Config n) (j : Fin n) (p : Fin 4)
    (ha : a j = p) (hb : b j = p + 1) (h : ∀ i, i ≠ j → b i = a i) :
    (if p == 3 then s >>> (3 * 4 ^ j.val) else s <<< (4 ^ j.val)).testBit (code n b) =
      s.testBit (code n a) := by
  have hd := code_balance a b j h
  rw [ha, hb] at hd
  by_cases hp : p = 3
  · rw [hp] at hd ⊢
    rw [show ((3 : Fin 4) + 1).val = 0 by decide, show (3 : Fin 4).val = 3 by decide,
      zero_mul, add_zero] at hd
    rw [hd]
    simp [Nat.testBit_shiftRight, Nat.add_comm]
  · have hinc : (p + 1).val = p.val + 1 :=
      (show ∀ x : Fin 4, x ≠ 3 → (x + 1).val = x.val + 1 by decide) p hp
    rw [hinc, Nat.add_mul, one_mul] at hd
    have hcode : code n b = code n a + 4 ^ j.val := by omega
    have hs : (p == 3) = false := beq_eq_false_iff_ne.mpr hp
    simp [hs, Nat.testBit_shiftLeft, hcode]

private theorem propagate_spec {n : ℕ} (s : ℕ) (c : Config n) :
    (propagate (moves n) s).testBit (code n c) = true ↔
      s.testBit (code n c) = true ∨ ∃ a : Config n, s.testBit (code n a) = true ∧ Move a c := by
  rw [propagate, Nat.testBit_or, Bool.or_eq_true_iff, union_test]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨bits, hbits, ht⟩
    obtain ⟨edge, he, rfl⟩ := List.mem_map.mp hbits
    unfold moves at he
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
    simp only [Nat.testBit_and, Bool.and_eq_true_iff] at ht
    obtain ⟨hb, hmask⟩ := ht
    obtain ⟨hcj, hsmall⟩ := (dest_spec j p c).mp ((mask_test_code _ _ _).mp hmask)
    let a := Function.update c j p
    have ha : a j = p := by simp [a]
    have hother (i : Fin n) (hi : i ≠ j) : c i = a i := by
      simp [a, Function.update_of_ne hi]
    refine ⟨a, ?_, ⟨j, hcj.trans (congrArg (· + 1) ha).symm, hother, ?_⟩⟩
    · exact (shift_test s a c j p ha hcj hother).symm ▸ hb
    · intro i hi
      rw [← hother i hi.ne, ha, hcj]
      exact hsmall i hi
  · rintro ⟨a, ha, j, hstep, hother, hsmall⟩
    let p := a j
    have hmask : (mask n (legalDest j p)).testBit (code n c) = true := by
      apply (mask_test_code _ _ _).mpr
      apply (dest_spec j p c).mpr
      refine ⟨hstep, ?_⟩
      intro i hi
      rw [hother i hi.ne]
      change a i ≠ a j ∧ a i ≠ a j + 1
      rw [← hstep]
      exact hsmall i hi
    have hbit := (shift_test s a c j p rfl hstep hother).trans ha
    refine ⟨_, List.mem_map.mpr ⟨(p == 3, 4 ^ j.val, mask n (legalDest j p)), ?_, rfl⟩, ?_⟩
    · unfold moves
      exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨p, by simp, rfl⟩⟩
    · rw [Nat.testBit_and, Bool.and_eq_true_iff]
      exact ⟨hbit, hmask⟩

private def moveRel (n : ℕ) : SetRel (Config n) (Config n) :=
  {pair | Move pair.1 pair.2}

private def within (n k : ℕ) (c : Config n) : Prop :=
  ∃ p : RelSeries (moveRel n), p.length ≤ k ∧ p.head = (fun _ => 0) ∧ p.last = c

private theorem within_zero (n : ℕ) (c : Config n) :
    within n 0 c ↔ c = (fun _ => 0) := by
  constructor
  · rintro ⟨p, hlen, hstart, hfinish⟩
    have hl : p.length = 0 := by omega
    have heq : p.last = p.head := by
      unfold RelSeries.last RelSeries.head
      congr 1
      exact Fin.ext (by simpa using hl)
    exact hfinish.symm.trans (heq.trans hstart)
  · rintro rfl
    exact ⟨RelSeries.singleton _ _, le_rfl, rfl, rfl⟩

private theorem within_succ (n k : ℕ) (c : Config n) :
    within n (k + 1) c ↔ within n k c ∨ ∃ a : Config n, within n k a ∧ Move a c := by
  constructor
  · rintro ⟨p, hlen, hstart, hfinish⟩
    by_cases h : p.length ≤ k
    · exact Or.inl ⟨p, h, hstart, hfinish⟩
    · have he := p.eraseLast_last_rel_last (by omega)
      rw [hfinish] at he
      exact Or.inr ⟨p.eraseLast.last,
        ⟨p.eraseLast, by simp only [RelSeries.eraseLast_length]; omega,
          p.head_eraseLast.trans hstart, rfl⟩, he⟩
  · rintro (⟨p, hlen, ha, hb⟩ | ⟨a, ⟨p, hlen, ha, hb⟩, hm⟩)
    · exact ⟨p, by omega, ha, hb⟩
    · have hrel : p.last ~[moveRel n] c := hb.symm ▸ hm
      exact ⟨p.snoc c hrel, by simp [RelSeries.snoc_length, hlen], by simpa using ha, by simp⟩

private theorem bits_spec (n k : ℕ) (c : Config n) :
    (reachableBits (moves n) k).testBit (code n c) = true ↔ within n k c := by
  induction k generalizing c with
  | zero =>
      rw [reachableBits, Nat.testBit_one_eq_true_iff_self_eq_zero, within_zero, ← code_zero n]
      exact (code_injective n).eq_iff
  | succ k ih =>
      rw [reachableBits, propagate_spec, within_succ, ih]
      simp_rw [ih]

private theorem minimum {n m : ℕ} (hhit : rendered n m = true)
    (hprev : m = 0 ∨ rendered n (m - 1) = false) :
    IsLeast {k | CanTransfer n k} m := by
  have bound (p : RelSeries (moveRel n)) (h0 : p.head = (fun _ => 0))
      (h2 : p.last = (fun _ => 2)) : m ≤ p.length := by
    rcases hprev with rfl | hno
    · exact Nat.zero_le _
    · by_contra! hl
      have hr : within n (m - 1) (fun _ => 2) := ⟨p, by omega, h0, h2⟩
      have ht : rendered n (m - 1) = true := (bits_spec n _ _).mpr hr
      rw [hno] at ht
      contradiction
  obtain ⟨p, hp, h0, h2⟩ := (bits_spec n m (fun _ => 2)).mp hhit
  refine ⟨?_, ?_⟩
  · have heq : p.length = m := le_antisymm hp (bound p h0 h2)
    have hcan : CanTransfer n p.length := ⟨p.toFun, h0, h2, p.step⟩
    exact heq ▸ hcan
  · rintro k ⟨q, hq0, hq2, hqm⟩
    exact bound ⟨k, q, hqm⟩ hq0 hq2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65000 in
theorem OMA.solution : OMA.R_oeis_a292764_R1.H2 := by
  refine ⟨minimum (n := 0) (m := 0) (by decide +kernel) (Or.inl rfl),
    minimum (n := 1) (m := 2) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 2) (m := 8) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 3) (m := 18) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 4) (m := 36) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 5) (m := 66) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 6) (m := 120) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 7) (m := 210) (by decide +kernel) (Or.inr (by decide +kernel)),
    minimum (n := 8) (m := 360) (by decide +kernel) (Or.inr (by decide +kernel))⟩
